-- Self-contained Peanis certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace Peanis
-- The default constructor .injEq helpers use propositional extensionality.
set_option genInjectivity false

inductive Term where
  | var (i : Nat)
  | zero
  | succ (a : Term)
  | add (a b : Term)
  | mul (a b : Term)
  deriving DecidableEq, Repr

inductive Form where
  | bot
  | eq (a b : Term)
  | mem (a : Term) (i : Nat)
  | imp (a b : Form)
  | allN (body : Form)
  | allS (body : Form)
  deriving DecidableEq, Repr

def push {α : Type} (x : α) (xs : Nat → α) : Nat → α
  | 0 => x
  | n+1 => xs n

def Term.sub (σ : Nat → Term) : Term → Term
  | .var i => σ i
  | .zero => .zero
  | .succ t => .succ (t.sub σ)
  | .add t u => .add (t.sub σ) (u.sub σ)
  | .mul t u => .mul (t.sub σ) (u.sub σ)

def Term.up (t : Term) := t.sub (fun i => .var (i+1))

structure Sub where
  num : Nat → Term := Term.var
  set : Nat → Nat := id

def Sub.liftN (σ : Sub) : Sub :=
  { σ with num := push (.var 0) (fun i => (σ.num i).up) }

def Sub.liftS (σ : Sub) : Sub :=
  { σ with set := push 0 (fun i => σ.set i + 1) }

def Form.sub (σ : Sub) : Form → Form
  | .bot => .bot
  | .eq a b => .eq (a.sub σ.num) (b.sub σ.num)
  | .mem a i => .mem (a.sub σ.num) (σ.set i)
  | .imp a b => .imp (a.sub σ) (b.sub σ)
  | .allN p => .allN (p.sub σ.liftN)
  | .allS p => .allS (p.sub σ.liftS)

namespace Form
def upN (p : Form) := p.sub { num := fun i => .var (i+1) }
def upS (p : Form) := p.sub { set := Nat.succ }
def atN (p : Form) (t : Term) := p.sub { num := push t Term.var }
def atS (p : Form) (i : Nat) := p.sub { set := push i id }
def step (p : Form) := p.sub { num := push (.succ (.var 0)) (fun i => .var (i+1)) }

def neg (a : Form) := imp a bot
def conj (a b : Form) := (imp a b.neg).neg
def iff (a b : Form) := conj (imp a b) (imp b a)
def exN (p : Form) := (allN p.neg).neg
def exS (p : Form) := (allS p.neg).neg

/-- Set parameters are legal. Bound set variables are not. -/
def arith : Form → Bool
  | .imp a b => a.arith && b.arith
  | .allN p => p.arith
  | .allS _ => false
  | .eq .. | .bot | .mem .. => true

/-- The smaller signature of first-order PA also excludes membership. -/
def firstOrder : Form → Bool
  | .imp a b => a.firstOrder && b.firstOrder
  | .allN p => p.firstOrder
  | .allS _ | .mem .. => false
  | .eq .. | .bot => true

def inductionAx (p : Form) :=
  imp (p.atN .zero) (imp (allN (imp p p.step)) (allN p))

/-- The new set cannot occur in its defining formula. -/
def comprehension (p : Form) :=
  exS (allN (iff (mem (.var 0) 0) p.upS))
end Form

def Term.scoped (n : Nat) : Term → Bool
  | .var i => decide (i < n)
  | .zero => true
  | .succ a => a.scoped n
  | .add a b | .mul a b => a.scoped n && b.scoped n

def Form.scoped (n s : Nat) : Form → Bool
  | .bot => true
  | .eq a b => a.scoped n && b.scoped n
  | .mem a i => a.scoped n && decide (i < s)
  | .imp a b => a.scoped n s && b.scoped n s
  | .allN p => p.scoped (n+1) s
  | .allS p => p.scoped n (s+1)

end Peanis



namespace Peanis
set_option genInjectivity false

inductive Theory where
  | pa
  | aca0
  deriving DecidableEq, Repr

def Theory.permits (m : Theory) (p : Form) : Bool :=
  match m with
  | .pa => p.firstOrder
  | .aca0 => true

inductive Law where
  | refl (t : Term)
  | injective (a b : Term)
  | nonzero (a : Term)
  | addZero (a : Term)
  | addSucc (a b : Term)
  | mulZero (a : Term)
  | mulSucc (a b : Term)
  deriving Repr

def Law.claim : Law → Form
  | .refl a => .eq a a
  | .injective a b => .imp (.eq a.succ b.succ) (.eq a b)
  | .nonzero a => .neg (.eq a.succ .zero)
  | .addZero a => .eq (.add a .zero) a
  | .addSucc a b => .eq (.add a b.succ) (.succ (.add a b))
  | .mulZero a => .eq (.mul a .zero) .zero
  | .mulSucc a b => .eq (.mul a b.succ) (.add (.mul a b) a)

/-- Declarative calculus. A fresh variable is introduced by shifting all
    hypotheses. The extra slot in a rewrite motive is a number variable. -/
inductive Derives (m : Theory) : List Form → Form → Prop where
  | hyp : p ∈ Γ → Derives m Γ p
  | law (l : Law) : Derives m Γ l.claim
  | intro : m.permits a → Derives m (a :: Γ) b → Derives m Γ (.imp a b)
  | app : m.permits a → Derives m Γ (.imp a b) → Derives m Γ a → Derives m Γ b
  | dne : Derives m Γ p.neg.neg → Derives m Γ p
  | genN : Derives m (Γ.map Form.upN) p → Derives m Γ (.allN p)
  | genS : m = .aca0 → Derives m (Γ.map Form.upS) p → Derives m Γ (.allS p)
  | specN (t : Term) : m.permits p → Derives m Γ (.allN p) → Derives m Γ (p.atN t)
  | specS (i : Nat) : m = .aca0 → Derives m Γ (.allS p) → Derives m Γ (p.atS i)
  | subst (p : Form) : m.permits p → Derives m Γ (.eq a b) →
      Derives m Γ (p.atN a) → Derives m Γ (p.atN b)
  | ind (p : Form) : m.permits p → p.arith → Derives m Γ p.inductionAx
  | comp (p : Form) : m = .aca0 → p.arith → Derives m Γ p.comprehension

/-- Finite certificates with no embedded Lean proofs, functions or oracles. -/
inductive Proof where
  | hole
  | hyp
  | law (l : Law)
  | intro (body : Proof)
  | app (a : Form) (f x : Proof)
  | dne (d : Proof)
  | genN (d : Proof)
  | genS (d : Proof)
  | specN (p : Form) (t : Term) (d : Proof)
  | specS (p : Form) (i : Nat) (d : Proof)
  | subst (p : Form) (a b : Term) (e d : Proof)
  | ind (p : Form)
  | comp (p : Form)
  deriving Repr

/-- Keep membership computational without the axioms of the generic instance. -/
def decHyp (p : Form) : (l : List Form) → Decidable (p ∈ l)
  | [] => isFalse (fun h => nomatch h)
  | q :: qs =>
    if e : p = q then isTrue (e.symm ▸ List.Mem.head _)
    else match decHyp p qs with
      | isTrue h => isTrue (.tail _ h)
      | isFalse h => isFalse (fun mem => by
          cases mem with
          | head => exact e rfl
          | tail _ ht => exact h ht)

def check (m : Theory) (Γ : List Form) (goal : Form) : Proof → Bool
  | .hole => false
  | .hyp => @decide _ (decHyp goal Γ)
  | .law l => decide (goal = l.claim)
  | .intro d => match goal with
    | .imp a b => m.permits a && check m (a :: Γ) b d
    | .bot | .eq .. | .mem .. | .allN .. | .allS .. => false
  | .app a f x => m.permits a && check m Γ (.imp a goal) f && check m Γ a x
  | .dne d => check m Γ goal.neg.neg d
  | .genN d => match goal with
    | .allN p => check m (Γ.map Form.upN) p d
    | .bot | .eq .. | .mem .. | .imp .. | .allS .. => false
  | .genS d => match goal with
    | .allS p => decide (m = .aca0) && check m (Γ.map Form.upS) p d
    | .bot | .eq .. | .mem .. | .imp .. | .allN .. => false
  | .specN p t d => m.permits p && decide (goal = p.atN t) && check m Γ (.allN p) d
  | .specS p i d => decide (m = .aca0) && decide (goal = p.atS i) && check m Γ (.allS p) d
  | .subst p a b e d => m.permits p && decide (goal = p.atN b) &&
      check m Γ (.eq a b) e && check m Γ (p.atN a) d
  | .ind p => m.permits p && p.arith && decide (goal = p.inductionAx)
  | .comp p => decide (m = .aca0) && p.arith && decide (goal = p.comprehension)

/-- Only closed sentences with no outstanding hypotheses are theorems. -/
def accept (m : Theory) (goal : Form) (d : Proof) : Bool :=
  goal.scoped 0 0 && m.permits goal && check m [] goal d

end Peanis



namespace Peanis
set_option genInjectivity false

structure Env where
  num : Nat → Nat
  set : Nat → Nat → Prop

def Env.withN (ρ : Env) (n : Nat) : Env := { ρ with num := push n ρ.num }
def Env.withS (ρ : Env) (X : Nat → Prop) : Env := { ρ with set := push X ρ.set }

def Term.eval (ρ : Env) : Term → Nat
  | .var i => ρ.num i
  | .zero => 0
  | .succ a => (a.eval ρ).succ
  | .add a b => a.eval ρ + b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ

/-- Negative interpretation of classical logic. Equality on naturals is
    decidable. Membership in an arbitrary Lean predicate need not be. -/
def Holds (ρ : Env) : Form → Prop
  | .bot => False
  | .eq a b => a.eval ρ = b.eval ρ
  | .mem a i => ¬¬ρ.set i (a.eval ρ)
  | .imp a b => Holds ρ a → Holds ρ b
  | .allN p => ∀ n, Holds (ρ.withN n) p
  | .allS p => ∀ X, Holds (ρ.withS X) p

theorem stable (ρ : Env) (p : Form) : (¬¬Holds ρ p) → Holds ρ p := by
  induction p generalizing ρ with
  | bot => exact fun h => h id
  | eq a b => unfold Holds; exact fun h => Decidable.byContradiction h
  | mem a i => exact fun h k => h (fun m => m k)
  | imp a b _ ih => exact fun h x => ih ρ (fun k => h (fun f => k (f x)))
  | allN a ih => exact fun h n => ih _ (fun k => h (fun f => k (f n)))
  | allS a ih => exact fun h X => ih _ (fun k => h (fun f => k (f X)))

theorem Term.eval_sub (t : Term) (σ : Nat → Term) (ρ δ : Env)
    (h : ∀ i, (σ i).eval ρ = δ.num i) : (t.sub σ).eval ρ = t.eval δ := by
  induction t with
  | var i => exact h i
  | zero => rfl
  | succ a ih => exact congrArg Nat.succ ih
  | add a b ih ik => exact (congr (congrArg Nat.add ih) ik : Nat.add _ _ = Nat.add _ _)
  | mul a b ih ik => exact (congr (congrArg Nat.mul ih) ik : Nat.mul _ _ = Nat.mul _ _)

theorem Term.eval_withS (t : Term) (ρ : Env) (X : Nat → Prop) :
    t.eval (ρ.withS X) = t.eval ρ := by
  induction t with
  | var | zero => rfl
  | succ a ih => exact congrArg Nat.succ ih
  | add a b ih ik => exact (congr (congrArg Nat.add ih) ik : Nat.add _ _ = Nat.add _ _)
  | mul a b ih ik => exact (congr (congrArg Nat.mul ih) ik : Nat.mul _ _ = Nat.mul _ _)

/-- Pointwise agreement avoids any need to identify environments as functions. -/
theorem holds_sub (p : Form) (σ : Sub) (ρ δ : Env)
    (hn : ∀ i, (σ.num i).eval ρ = δ.num i)
    (hs : ∀ i, ρ.set (σ.set i) = δ.set i) :
    Holds ρ (p.sub σ) ↔ Holds δ p := by
  induction p generalizing σ ρ δ with
  | bot => exact Iff.rfl
  | eq a b =>
    change ((a.sub _).eval _ = (b.sub _).eval _) ↔ (a.eval _ = b.eval _)
    rw [a.eval_sub σ.num ρ δ hn, b.eval_sub σ.num ρ δ hn]
  | mem a i =>
    change (¬¬ρ.set _ ((a.sub _).eval _)) ↔ (¬¬δ.set _ (a.eval _))
    rw [a.eval_sub σ.num ρ δ hn, hs i]
  | imp a b ia ib =>
    exact imp_congr (ia σ ρ δ hn hs) (ib σ ρ δ hn hs)
  | allN p ih =>
    apply forall_congr'
    intro n
    apply ih σ.liftN (ρ.withN n) (δ.withN n) _ hs
    intro i
    cases i with
    | zero => rfl
    | succ j =>
      exact ((σ.num j).eval_sub (fun k => .var (k+1)) (ρ.withN n) ρ
        (fun _ => rfl)).trans (hn j)
  | allS p ih =>
    apply forall_congr'
    intro X
    apply ih σ.liftS (ρ.withS X) (δ.withS X)
    · exact fun i => ((σ.num i).eval_withS ρ X).trans (hn i)
    · intro i
      cases i with
      | zero => rfl
      | succ j => exact hs j

theorem holds_upN (ρ : Env) (n : Nat) (p : Form) :
    Holds (ρ.withN n) p.upN ↔ Holds ρ p :=
  holds_sub p { num := fun i => .var (i+1) } _ _ (fun _ => rfl) (fun _ => rfl)

theorem holds_upS (ρ : Env) (X : Nat → Prop) (p : Form) :
    Holds (ρ.withS X) p.upS ↔ Holds ρ p :=
  holds_sub p { set := Nat.succ } _ _ (fun _ => rfl) (fun _ => rfl)

theorem holds_atN (ρ : Env) (t : Term) (p : Form) :
    Holds ρ (p.atN t) ↔ Holds (ρ.withN (t.eval ρ)) p := by
  apply holds_sub p { num := push t Term.var } ρ (ρ.withN (t.eval ρ)) _ (fun _ => rfl)
  intro i
  cases i <;> rfl

theorem holds_atS (ρ : Env) (j : Nat) (p : Form) :
    Holds ρ (p.atS j) ↔ Holds (ρ.withS (ρ.set j)) p := by
  apply holds_sub p { set := push j id } ρ (ρ.withS (ρ.set j)) (fun _ => rfl)
  intro i
  cases i <;> rfl

theorem holds_step (ρ : Env) (n : Nat) (p : Form) :
    Holds (ρ.withN n) p.step ↔ Holds (ρ.withN (n+1)) p := by
  apply holds_sub p { num := push (.succ (.var 0)) (fun i => .var (i+1)) }
    (ρ.withN n) (ρ.withN (n+1)) _ (fun _ => rfl)
  intro i
  cases i <;> rfl

theorem induction_valid (ρ : Env) (p : Form) : Holds ρ p.inductionAx := by
  intro base step n
  induction n with
  | zero => exact (holds_atN ρ .zero p).mp base
  | succ n ih => exact (holds_step ρ n p).mp (step n ih)

theorem comprehension_valid (ρ : Env) (p : Form) : Holds ρ p.comprehension := by
  let X := fun n => Holds (ρ.withN n) p
  intro reject
  apply reject X
  intro n k
  have h := holds_upS (ρ.withN n) X p
  exact k (fun m => h.mpr (stable _ _ m)) (fun b c => c (h.mp b))

end Peanis



namespace Peanis

variable {m : Theory} {Γ : List Form} {p : Form} {d : Proof}

private theorem splitAnd {a b : Bool} (h : (a && b) = true) : a ∧ b := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | contradiction

private theorem joinAnd {a b : Bool} (ha : a) (hb : b) : (a && b) = true :=
  ha.symm ▸ hb.symm ▸ (show (true && true) = true from rfl)

theorem check_correct (h : check m Γ p d) : Derives m Γ p := by
  induction d generalizing Γ p with
  | hole => exact nomatch h
  | hyp => exact .hyp (@of_decide_eq_true _ (decHyp p Γ) h)
  | law l =>
    have e : p = l.claim := of_decide_eq_true h
    exact e.symm ▸ Derives.law l
  | intro d ih =>
    cases p <;> try (change false = true at h; contradiction)
    obtain ⟨ha, hb⟩ := splitAnd h
    exact .intro ha (ih hb)
  | app a f x ih ik =>
    obtain ⟨hfx, hx⟩ := splitAnd h
    obtain ⟨ha, hf⟩ := splitAnd hfx
    exact .app ha (ih hf) (ik hx)
  | dne d ih => exact .dne (ih h)
  | genN d ih =>
    cases p <;> try (change false = true at h; contradiction)
    exact .genN (ih h)
  | genS d ih =>
    cases p <;> try (change false = true at h; contradiction)
    obtain ⟨ok, hd⟩ := splitAnd h
    exact .genS (of_decide_eq_true ok) (ih hd)
  | specN a t d ih =>
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨ok, eq⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .specN t ok (ih hd)
  | specS a i d ih =>
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨ok, eq⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .specS i (of_decide_eq_true ok) (ih hd)
  | subst a t u e d ih ik =>
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨okEq, he⟩ := splitAnd guard
    obtain ⟨ok, eq⟩ := splitAnd okEq
    rw [of_decide_eq_true eq]
    exact .subst a ok (ih he) (ik hd)
  | ind a =>
    obtain ⟨guard, eq⟩ := splitAnd h
    obtain ⟨ok, ar⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .ind a ok ar
  | comp a =>
    obtain ⟨guard, eq⟩ := splitAnd h
    obtain ⟨ok, ar⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .comp a (of_decide_eq_true ok) ar

theorem check_complete (h : Derives m Γ p) : ∃ d, check m Γ p d := by
  induction h with
  | hyp h => exact ⟨.hyp, @decide_eq_true _ (decHyp _ _) h⟩
  | law l => exact ⟨.law l, decide_eq_true rfl⟩
  | intro ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.intro d, joinAnd ok h⟩
  | @app a b Γ ok _ _ ih ik =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨x, hx⟩ := ik
    exact ⟨.app a f x, joinAnd (joinAnd ok hf) hx⟩
  | dne _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.dne d, h⟩
  | genN _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.genN d, h⟩
  | genS ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.genS d, joinAnd (decide_eq_true ok) h⟩
  | @specN a Γ t ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.specN a t d, joinAnd (joinAnd ok (decide_eq_true rfl)) h⟩
  | @specS Γ a i ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.specS a i d, joinAnd (joinAnd (decide_eq_true ok) (decide_eq_true rfl)) h⟩
  | @subst Γ t u a ok _ _ ih ik =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨d, hd⟩ := ik
    exact ⟨.subst a t u e d, joinAnd (joinAnd (joinAnd ok (decide_eq_true rfl)) he) hd⟩
  | ind a ok ar => exact ⟨.ind a, joinAnd (joinAnd ok ar) (decide_eq_true rfl)⟩
  | comp a ok ar => exact ⟨.comp a, joinAnd (joinAnd (decide_eq_true ok) ar) (decide_eq_true rfl)⟩

theorem accept_iff :
    (∃ d, accept m p d) ↔ p.scoped 0 0 ∧ m.permits p ∧ Derives m [] p := by
  constructor
  · rintro ⟨d, h⟩
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨sc, ok⟩ := splitAnd guard
    exact ⟨sc, ok, check_correct hd⟩
  · rintro ⟨sc, ok, der⟩
    obtain ⟨d, h⟩ := check_complete der
    exact ⟨d, joinAnd (joinAnd sc ok) h⟩

theorem Law.valid (ρ : Env) (l : Law) : Holds ρ l.claim := by
  cases l with
  | injective a b => exact fun e => Nat.succ.inj e
  | nonzero a => exact fun e => nomatch e
  | _ => rfl

private theorem mapOrigin {a : Form} {f : Form → Form} (h : a ∈ Γ.map f) :
    ∃ b ∈ Γ, f b = a := by
  induction Γ with
  | nil => exact nomatch h
  | cons x xs ih =>
    change a ∈ f x :: xs.map f at h
    cases h with
    | head => exact ⟨x, .head _, rfl⟩
    | tail _ ht =>
      obtain ⟨b, hb, eq⟩ := ih ht
      exact ⟨b, .tail _ hb, eq⟩

theorem sound (h : Derives m Γ p) (ρ : Env)
    (ctx : ∀ a ∈ Γ, Holds ρ a) : Holds ρ p := by
  induction h generalizing ρ with
  | hyp h => exact ctx _ h
  | law l => exact l.valid ρ
  | intro _ _ ih =>
    intro ha
    apply ih
    intro c hc
    cases hc with
    | head => exact ha
    | tail _ mem => exact ctx _ mem
  | app _ _ _ ih ik => exact ih ρ ctx (ik ρ ctx)
  | dne _ ih => exact stable _ _ (ih ρ ctx)
  | genN _ ih =>
    intro n
    apply ih
    intro c hc
    obtain ⟨a, ha, rfl⟩ := mapOrigin hc
    exact (holds_upN ρ n a).mpr (ctx _ ha)
  | genS _ _ ih =>
    intro X
    apply ih
    intro c hc
    obtain ⟨a, ha, rfl⟩ := mapOrigin hc
    exact (holds_upS ρ X a).mpr (ctx _ ha)
  | specN t _ _ ih => exact (holds_atN ρ t _).mpr (ih ρ ctx (t.eval ρ))
  | specS i _ _ ih => exact (holds_atS ρ i _).mpr (ih ρ ctx (ρ.set i))
  | @subst Γ a b q _ _ _ ih ik =>
    have eq : a.eval ρ = b.eval ρ := ih ρ ctx
    apply (holds_atN ρ b q).mpr
    rw [← eq]
    exact (holds_atN ρ a q).mp (ik ρ ctx)
  | ind a _ _ => exact induction_valid ρ a
  | comp a _ _ => exact comprehension_valid ρ a

theorem accept_sound (h : accept m p d) (ρ : Env) : Holds ρ p :=
  sound (accept_iff.mp ⟨d, h⟩).2.2 ρ (fun _ mem => nomatch mem)

def emptyEnv : Env := ⟨fun _ => 0, fun _ _ => False⟩

theorem consistent (m : Theory) : ¬ Derives m [] .bot :=
  fun h => sound h emptyEnv (fun _ mem => nomatch mem)

theorem rejectsFalse (m : Theory) (d : Proof) : ¬ accept m .bot d :=
  fun h => accept_sound h emptyEnv

end Peanis



namespace Peanis
set_option genInjectivity false

-- Avoid axiom dependencies introduced by optimized sparse matchers.
set_option backward.match.sparseCases false

/-- Readable connectives for Lean. The core stores conjunction and existence
    via negation, so a proof of the recovered statement uses classical logic. -/
inductive Surface where
  | bot
  | eq (a b : Term)
  | mem (a : Term) (i : Nat)
  | imp (a b : Surface)
  | allN (p : Surface)
  | allS (p : Surface)
  | conj (a b : Surface)
  | exN (p : Surface)
  | exS (p : Surface)

def Surface.lower : Surface → Form
  | .bot => .bot
  | .eq a b => .eq a b
  | .mem t i => .mem t i
  | .imp a b => .imp a.lower b.lower
  | .allN p => .allN p.lower
  | .allS p => .allS p.lower
  | .conj a b => .conj a.lower b.lower
  | .exN p => .exN p.lower
  | .exS p => .exS p.lower

/-- Recover connectives only when they encode exactly the same core syntax. -/
def Surface.arrow : Surface → Surface → Surface
  | .allN (.imp a .bot), .bot => .exN a
  | .allS (.imp a .bot), .bot => .exS a
  | .imp a (.imp b .bot), .bot => .conj a b
  | a, b => .imp a b

def translate : Form → Surface
  | .bot => .bot
  | .eq a b => .eq a b
  | .mem t i => .mem t i
  | .imp a b => .arrow (translate a) (translate b)
  | .allN p => .allN (translate p)
  | .allS p => .allS (translate p)

theorem roundtrip (p : Form) : (translate p).lower = p := by
  induction p with
  | bot | eq | mem => rfl
  | imp a b ha hb =>
    have arrow (x y : Surface) : (x.arrow y).lower = .imp x.lower y.lower := by
      unfold Surface.arrow
      split <;> rfl
    exact (arrow (translate a) (translate b)).trans
      (congr (congrArg Form.imp ha) hb)
  | allN p h => exact congrArg Form.allN h
  | allS p h => exact congrArg Form.allS h

def Surface.denote (ρ : Env) : Surface → Prop
  | .bot => False
  | .eq a b => a.eval ρ = b.eval ρ
  | .mem t i => ρ.set i (t.eval ρ)
  | .imp a b => a.denote ρ → b.denote ρ
  | .allN p => ∀ n, p.denote (ρ.withN n)
  | .allS p => ∀ X, p.denote (ρ.withS X)
  | .conj a b => a.denote ρ ∧ b.denote ρ
  | .exN p => ∃ n, p.denote (ρ.withN n)
  | .exS p => ∃ X, p.denote (ρ.withS X)

/-- The unconditional export preserves the negative interpretation of
    membership. This translation is also used by the standalone printer. -/
def negative : Form → Surface
  | .bot => .bot
  | .eq a b => .eq a b
  | .mem t i => .imp (.imp (.mem t i) .bot) .bot
  | .imp a b => .imp (negative a) (negative b)
  | .allN p => .allN (negative p)
  | .allS p => .allS (negative p)

theorem negative_iff (p : Form) (ρ : Env) :
    Holds ρ p ↔ (negative p).denote ρ := by
  induction p generalizing ρ with
  | bot | eq | mem => exact Iff.rfl
  | imp a b ha hb => exact imp_congr (ha ρ) (hb ρ)
  | allN p h => exact forall_congr' (fun n => h (ρ.withN n))
  | allS p h => exact forall_congr' (fun X => h (ρ.withS X))

theorem export_negative {m : Theory} {p : Form} {d : Proof}
    (accepted : accept m p d) (ρ : Env) : (negative p).denote ρ :=
  (negative_iff p ρ).mp (accept_sound accepted ρ)

private theorem recover {P : Prop} (em : ∀ Q : Prop, Q ∨ ¬Q) (h : ¬¬P) : P :=
  (em P).elim id (fun no => False.elim (h no))

theorem Surface.equivalent (em : ∀ Q : Prop, Q ∨ ¬Q) (p : Surface) (ρ : Env) :
    Holds ρ p.lower ↔ p.denote ρ := by
  induction p generalizing ρ with
  | bot | eq => exact Iff.rfl
  | mem t i => exact ⟨recover em, fun h k => k h⟩
  | imp a b ha hb => exact imp_congr (ha ρ) (hb ρ)
  | allN p h => exact forall_congr' (fun n => h (ρ.withN n))
  | allS p h => exact forall_congr' (fun X => h (ρ.withS X))
  | conj a b ha hb =>
    constructor
    · intro hyp
      exact recover em (fun k => hyp (fun x y => k ⟨(ha ρ).mp x, (hb ρ).mp y⟩))
    · intro h k
      exact k ((ha ρ).mpr h.1) ((hb ρ).mpr h.2)
  | exN p h =>
    constructor
    · intro hyp
      exact recover em (fun k => hyp (fun n hn => k ⟨n, (h _).mp hn⟩))
    · rintro ⟨n, hn⟩ k
      exact k n ((h _).mpr hn)
  | exS p h =>
    constructor
    · intro hyp
      exact recover em (fun k => hyp (fun X hx => k ⟨X, (h _).mp hx⟩))
    · rintro ⟨X, hx⟩ k
      exact k X ((h _).mpr hx)

theorem translation_iff (em : ∀ Q : Prop, Q ∨ ¬Q) (p : Form) (ρ : Env) :
    Holds ρ p ↔ (translate p).denote ρ := by
  have h := (translate p).equivalent em ρ
  rw [roundtrip] at h
  exact h

theorem export_correct {m : Theory} {p : Form} {d : Proof}
    (accepted : accept m p d) (ρ : Env) (em : ∀ Q : Prop, Q ∨ ¬Q) :
    (translate p).denote ρ :=
  (translation_iff em p ρ).mp (accept_sound accepted ρ)

end Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``Peanis.Term.var
  | "z" => some ``Peanis.Term.zero
  | "s" => some ``Peanis.Term.succ
  | "+" => some ``Peanis.Term.add
  | "*" => some ``Peanis.Term.mul
  | "bot" => some ``Peanis.Form.bot
  | "=" => some ``Peanis.Form.eq
  | "in" => some ``Peanis.Form.mem
  | "imp" => some ``Peanis.Form.imp
  | "all" => some ``Peanis.Form.allN
  | "allS" => some ``Peanis.Form.allS
  | "refl" => some ``Peanis.Law.refl
  | "inj" => some ``Peanis.Law.injective
  | "nz" => some ``Peanis.Law.nonzero
  | "add0" => some ``Peanis.Law.addZero
  | "addS" => some ``Peanis.Law.addSucc
  | "mul0" => some ``Peanis.Law.mulZero
  | "mulS" => some ``Peanis.Law.mulSucc
  | "?" => some ``Peanis.Proof.hole
  | "hyp" => some ``Peanis.Proof.hyp
  | "law" => some ``Peanis.Proof.law
  | "intro" => some ``Peanis.Proof.intro
  | "mp" => some ``Peanis.Proof.app
  | "dne" => some ``Peanis.Proof.dne
  | "gen" => some ``Peanis.Proof.genN
  | "genS" => some ``Peanis.Proof.genS
  | "spec" => some ``Peanis.Proof.specN
  | "specS" => some ``Peanis.Proof.specS
  | "subst" => some ``Peanis.Proof.subst
  | "ind" => some ``Peanis.Proof.ind
  | "comp" => some ``Peanis.Proof.comp
  | _ => none

def readTable (resolve : String → Option Name) (table : String) : Elab.Term.TermElabM Expr := do
  let mut nodes : Array Expr := #[]
  for line in table.splitOn "\n" do
    let op :: args := line.splitOn " " | throwError "missing constructor"
    let some name := resolve op | throwError "unknown constructor {op}"
    let mut e := mkConst name
    for arg in args do
      if arg.startsWith "n" then
        let some n := (arg.drop 1).toString.toNat? | throwError "bad index literal"
        e := mkApp e (mkRawNatLit n)
      else
        let some i := arg.toNat? | throwError "bad reference"
        let some a := nodes[i]? | throwError "forward reference"
        e := mkApp e a
    nodes := nodes.push e
  let some result := nodes.back? | throwError "empty table"
  return result

elab "peanis_table% " table:str : term => readTable constructorName table.getString

end Peanis.Export


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n1
z
= 0 1
v n0
s 1
= 3 4
imp 2 5
+ 4 3
v n2
= 7 8
bot
imp 9 10
all 11
imp 12 10
= 3 0
imp 13 14
imp 15 10
imp 6 16
imp 17 10
imp 2 10
imp 19 14
imp 20 10
imp 6 21
imp 22 10
imp 18 23
all 24
all 25"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
v n0
+ 0 1
= 2 1
all 3
v n1
s 5
+ 6 1
+ 5 1
s 8
= 7 9
all 10
all 11
+ 1 5
= 8 13
all 14
all 15
v n2
+ 17 5
+ 18 1
+ 17 8
= 19 20
all 21
all 22
all 23
+ 17 1
+ 25 5
= 19 26
all 27
all 28
all 29
+ 5 25
= 20 31
all 32
all 33
all 34
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
= 2 5
bot
imp 76 77
all 78
imp 79 77
all 80
= 1 0
imp 82 77
s 1
= 5 84
imp 85 77
all 86
imp 87 77
imp 83 88
all 89
= 25 5
imp 91 77
all 92
imp 93 77
= 5 1
imp 95 77
s 17
+ 97 1
= 98 5
imp 99 77
all 100
imp 101 77
imp 96 102
imp 94 103
all 104
all 105
= 5 0
imp 107 77
= 1 5
imp 108 109
= 1 39
imp 107 111
hyp
+ 39 1
= 114 17
imp 115 77
all 116
imp 117 77
imp 118 109
imp 119 77
imp 112 120
mp 112 113 113
intro 122
intro 123
mp 121 113 124
intro 125
dne 126
mp 112 113 127
mp 119 113 113
intro 129
intro 130
mp 121 113 131
intro 132
dne 133
= 0 5
imp 135 77
= 2 17
imp 137 77
all 138
imp 139 77
= 0 1
imp 141 77
= 114 5
imp 143 77
all 144
imp 145 77
imp 142 146
imp 80 147
spec 105 0 113
spec 148 5 149
spec 80 5 113
mp 140 150 151
refl 0
law 153
subst 82 0 5 113 154
mp 107 113 155
intro 156
mp 136 152 157
mp 118 134 158
intro 159
mp 110 128 160
intro 161
intro 162
gen 163
gen 164
intro 165
v n3
s 167
+ 168 1
= 169 17
imp 170 77
all 171
imp 172 77
spec 89 1 113
mp 83 174 113
v n4
s 176
+ 177 1
= 178 167
imp 179 77
all 180
imp 181 77
spec 180 1 113
+ 177 5
= 184 1
+ 167 5
= 1 167
+ 176 17
= 1 188
refl 186
law 190
subst 189 186 17 113 191
refl 17
law 193
subst 187 17 186 192 194
+ 176 1
= 184 196
= 1 17
refl 5
law 199
subst 198 5 84 113 200
+ 1 167
+ 39 202
+ 167 84
+ 176 6
= 1 205
= 205 1
+ 167 114
+ 39 5
+ 176 209
= 210 1
+ 167 1
+ 39 212
+ 176 5
+ 39 214
= 215 114
+ 1 176
= 196 217
spec 15 167 113
spec 218 1 219
refl 213
law 221
subst 216 212 202 220 222
+ 176 114
+ 39 196
= 224 225
v n5
+ 227 8
+ 227 1
+ 5 229
= 228 230
all 231
spec 34 167 113
spec 232 39 233
spec 226 1 234
subst 211 213 203 223 235
= 205 196
= 6 1
+ 1 39
spec 15 1 113
spec 14 39 240
+ 5 39
= 1 242
= 242 1
+ 1 0
s 245
+ 5 0
s 247
= 248 84
add0 1
law 250
refl 246
law 252
subst 249 245 1 251 253
addS 1 0
law 255
subst 244 246 84 254 256
refl 239
law 258
subst 243 239 84 257 259
subst 238 239 114 241 260
refl 204
law 262
subst 237 84 114 261 263
subst 207 208 203 236 264
subst 206 204 203 265 263
+ 39 167
+ 267 1
+ 39 176
+ 269 5
= 270 1
+ 269 1
= 272 225
+ 209 1
+ 39 8
= 274 275
all 276
spec 23 39 113
spec 277 167 278
spec 273 1 279
subst 271 213 203 223 280
= 184 13
= 177 1
+ 167 39
spec 218 39 219
+ 176 39
= 1 286
= 286 1
+ 167 0
s 289
+ 176 0
s 291
= 292 84
add0 167
law 294
refl 290
law 296
subst 293 289 167 295 297
addS 167 0
law 299
subst 288 290 168 298 300
refl 284
law 302
subst 287 284 168 301 303
subst 283 284 267 285 304
refl 169
law 306
subst 282 168 267 305 307
subst 185 268 203 281 308
subst 185 203 204 266 309
subst 197 84 5 201 310
subst 185 186 17 195 311
mp 170 183 312
intro 313
mp 182 113 314
intro 315
gen 316
mp 87 175 317
intro 318
dne 319
mp 173 113 320
intro 321
= 17 5
= 167 1
= 167 212
refl 1
law 326
subst 109 1 0 113 327
= 1 289
+ 17 0
add0 17
law 331
refl 330
law 333
subst 329 330 17 332 334
subst 325 0 1 328 335
subst 324 25 5 113 336
mp 323 113 337
intro 338
dne 339
mp 173 113 340
intro 341
mp 83 322 342
intro 343
dne 344
mp 173 113 345
intro 346
gen 347
mp 93 113 348
intro 349
dne 350
intro 351
intro 352
gen 353
gen 354
mp 106 166 355
intro 356
= 84 0
imp 358 77
= 6 84
imp 360 77
all 361
imp 362 77
imp 359 363
imp 89 364
all 365
= 0 0
imp 367 77
= 0 84
imp 369 77
all 370
imp 371 77
imp 368 372
ind 89
mp 367 113 154
intro 375
dne 376
intro 377
mp 373 374 378
= 84 84
spec 361 1 113
refl 84
law 382
mp 380 381 383
intro 384
intro 385
intro 386
gen 387
mp 366 379 388
mp 90 357 389
intro 390
spec 78 1 113
spec 3 1 113
mp 3 392 393
intro 394
gen 395
mp 81 391 396
intro 397
* 57 84
* 5 84
* 17 400
= 399 401
imp 72 402
all 403
* 47 0
* 1 0
* 5 406
= 405 407
ind 72
* 57 0
= 410 1
* 5 0
* 17 0
= 413 58
= 1 412
mul0 1
law 416
refl 406
law 418
subst 415 406 0 417 419
refl 412
law 421
subst 414 0 406 420 422
= 1 413
mul0 5
law 425
subst 424 412 0 426 422
subst 141 412 407 423 427
mul0 47
law 429
subst 411 0 407 428 430
mp 408 409 431
* 167 17
* 433 6
= 434 1
+ 70 57
* 433 5
+ 437 433
= 438 1
+ 71 57
* 167 57
+ 441 433
= 442 1
+ 47 5
* 17 444
+ 57 17
* 167 446
* 167 1
= 447 448
* 17 6
= 1 450
mulS 5 1
law 452
refl 400
law 454
subst 451 400 444 453 455
refl 445
law 457
subst 449 444 400 456 458
= 1 447
+ 57 1
* 167 461
+ 441 448
= 462 463
* 176 8
* 176 5
* 176 1
+ 466 467
= 465 468
all 469
spec 62 17 113
spec 470 47 471
spec 464 5 472
subst 460 445 440 473 458
subst 443 445 401 459 474
+ 1 433
= 438 476
refl 436
law 478
subst 477 70 71 113 479
subst 439 440 401 475 480
mulS 57 1
law 482
subst 435 436 401 481 483
intro 484
gen 485
mp 404 432 486
gen 487
gen 488
mp 75 398 489
intro 490
+ 167 17
* 492 5
= 493 1
* 1 18
* 5 492
= 496 1
* 1 17
+ 498 52
* 5 167
* 5 17
+ 500 501
= 502 1
+ 58 52
* 167 5
+ 505 501
+ 505 1
= 506 507
spec 54 1 113
spec 53 5 509
refl 504
law 511
subst 508 52 47 510 512
+ 1 501
= 502 514
spec 53 17 509
refl 499
law 517
subst 515 498 58 516 518
subst 503 504 65 513 519
* 5 212
+ 500 47
= 521 522
spec 62 1 113
spec 61 17 524
spec 523 5 525
subst 497 499 65 520 526
* 492 1
* 1 492
= 528 529
spec 54 18 113
spec 530 1 531
subst 494 495 65 527 532
gen 533
gen 534
gen 535
mp 69 491 536
intro 537
+ 5 84
* 17 539
* 17 84
+ 57 541
= 540 542
imp 60 543
all 544
* 5 245
+ 47 412
= 546 547
ind 60
* 17 247
= 550 1
= 57 1
+ 47 0
+ 57 0
= 554 461
refl 553
law 556
subst 555 0 412 427 557
= 1 554
add0 47
law 560
subst 559 553 47 561 557
subst 552 553 547 558 562
= 550 58
refl 546
law 565
subst 564 245 1 251 566
subst 551 47 547 563 567
mp 548 549 568
+ 17 6
* 167 570
= 571 1
* 17 9
s 18
* 167 574
= 575 1
+ 56 17
* 167 18
+ 578 167
= 579 1
+ 59 17
+ 433 505
+ 582 167
= 583 1
+ 58 17
+ 57 585
+ 505 167
+ 433 587
+ 433 1
= 588 589
* 167 6
= 1 591
mulS 17 1
law 593
refl 541
law 595
subst 592 541 585 594 596
refl 586
law 598
subst 590 585 541 597 599
+ 582 1
+ 433 507
= 601 602
* 176 167
+ 604 5
+ 605 1
+ 604 8
= 606 607
all 608
spec 23 57 113
spec 609 58 610
spec 603 17 611
subst 584 586 542 600 612
= 579 202
refl 577
law 615
subst 614 56 59 113 616
subst 580 581 542 613 617
mulS 17 8
law 619
subst 576 577 542 618 620
= 571 448
addS 5 1
law 623
refl 540
law 625
subst 622 539 9 624 626
subst 572 573 542 621 627
intro 628
gen 629
mp 545 569 630
gen 631
gen 632
mp 63 538 633
intro 634
* 84 5
= 400 636
imp 53 637
all 638
= 406 36
ind 53
= 412 1
* 0 5
= 1 643
spec 37 1 113
refl 36
law 646
subst 644 36 0 645 647
subst 642 0 36 648 417
mp 640 641 649
= 450 1
= 446 1
+ 52 5
* 6 17
= 1 654
spec 50 1 113
spec 49 5 656
refl 636
law 658
subst 655 636 653 657 659
+ 1 17
= 446 661
refl 444
law 663
subst 662 47 52 113 664
subst 652 653 636 660 665
subst 651 444 636 666 453
intro 667
gen 668
mp 639 650 669
gen 670
mp 55 635 671
intro 672
* 6 84
+ 400 84
= 674 675
imp 49 676
all 677
* 84 0
+ 406 0
= 679 680
ind 49
* 6 0
= 683 1
+ 412 0
= 1 685
add0 406
law 687
refl 680
law 689
subst 686 680 406 688 690
subst 141 406 680 691 420
mul0 84
law 693
subst 684 0 680 692 694
mp 681 682 695
* 97 6
= 697 1
+ 46 6
* 97 5
+ 700 97
= 701 1
+ 48 6
+ 57 5
+ 704 97
= 705 1
+ 48 5
s 707
+ 704 17
s 709
= 710 1
+ 444 1
s 712
+ 446 5
s 714
= 715 1
+ 444 84
+ 446 6
+ 1 6
= 718 719
refl 717
law 721
subst 720 444 400 456 722
= 1 718
addS 444 1
law 725
subst 724 717 713 726 722
subst 716 717 675 723 727
= 710 84
+ 704 1
+ 461 5
= 730 731
+ 433 5
+ 733 1
+ 589 5
= 734 735
all 736
spec 29 47 113
spec 737 1 738
spec 732 5 739
refl 708
law 741
subst 729 707 712 740 742
subst 711 713 675 728 743
addS 48 5
law 745
subst 706 708 675 744 746
+ 1 97
= 701 748
refl 699
law 750
subst 749 46 48 113 751
subst 702 703 675 747 752
mulS 6 1
law 754
subst 698 699 675 753 755
intro 756
gen 757
mp 678 696 758
gen 759
mp 51 673 760
intro 761
* 39 84
= 763 84
imp 44 764
all 765
* 39 0
= 767 0
ind 44
mul0 39
law 770
mp 768 769 771
* 39 6
= 773 1
+ 43 39
* 39 5
+ 776 39
= 777 1
+ 43 0
s 779
+ 776 0
s 781
= 782 1
s 43
s 776
= 785 84
refl 784
law 787
subst 786 43 1 113 788
= 782 84
add0 43
law 791
refl 780
law 793
subst 790 779 43 792 794
subst 783 784 84 789 795
addS 43 0
law 797
subst 778 780 84 796 798
mulS 39 1
law 800
subst 774 775 84 799 801
intro 802
gen 803
mp 766 772 804
mp 45 762 805
intro 806
* 5 39
= 808 1
+ 406 1
+ 412 5
= 811 1
= 811 13
refl 810
law 814
subst 813 406 0 417 815
subst 812 2 1 393 816
mulS 1 0
law 818
subst 809 810 1 817 819
gen 820
mp 42 807 821
intro 822
* 0 84
= 824 0
imp 37 825
all 826
* 0 0
= 828 0
ind 37
mul0 0
law 831
mp 829 830 832
* 0 6
= 834 1
+ 36 0
+ 643 0
= 837 1
add0 36
law 839
subst 838 36 0 113 840
mulS 0 1
law 842
subst 835 836 0 841 843
intro 844
gen 845
mp 827 833 846
mp 38 823 847
intro 848
+ 167 18
= 850 1
+ 492 5
= 852 1
+ 5 17
+ 854 1
+ 17 167
+ 856 1
+ 17 212
= 857 858
+ 186 1
+ 167 8
= 860 861
all 862
spec 23 5 113
spec 863 17 864
spec 859 1 865
= 852 13
= 212 202
spec 15 17 113
spec 868 5 869
refl 19
law 871
subst 867 18 854 870 872
subst 853 855 31 866 873
= 1 852
+ 492 1
+ 167 25
= 876 877
+ 214 1
+ 176 8
= 879 880
all 881
spec 23 17 113
spec 882 5 883
spec 878 1 884
subst 875 19 20 885 872
subst 851 19 31 874 886
gen 887
gen 888
gen 889
mp 35 849 890
intro 891
+ 17 13
+ 186 17
= 1 894
spec 882 1 883
spec 862 5 896
refl 26
law 898
subst 895 26 893 897 899
= 850 212
= 25 661
spec 15 5 113
spec 902 1 903
refl 20
law 905
subst 901 8 13 904 906
subst 851 893 26 900 907
subst 853 20 26 908 885
gen 909
gen 910
gen 911
mp 30 892 912
intro 913
+ 18 84
+ 17 539
= 915 916
imp 21 917
all 918
+ 8 0
+ 5 245
= 920 921
ind 21
+ 18 0
= 924 1
= 18 25
= 1 247
refl 245
law 928
subst 927 245 1 251 929
refl 8
law 931
subst 926 1 245 930 932
add0 8
law 934
subst 925 8 921 933 935
mp 922 923 936
+ 492 6
= 938 1
s 19
s 852
= 941 1
s 20
s 850
= 944 1
+ 17 9
+ 167 574
= 947 212
= 1 570
refl 539
law 950
subst 949 539 9 624 951
refl 946
law 953
subst 948 9 539 952 954
= 1 947
addS 17 8
law 957
subst 956 946 943 958 954
subst 945 946 916 955 959
= 941 84
refl 940
law 962
subst 961 19 20 113 963
subst 942 943 916 960 964
addS 18 1
law 966
subst 939 940 916 965 967
intro 968
gen 969
mp 919 937 970
gen 971
gen 972
mp 24 914 973
intro 974
+ 84 5
= 539 976
imp 14 977
all 978
= 245 2
ind 14
= 247 1
+ 0 5
= 1 983
refl 2
law 985
subst 984 2 1 393 986
subst 982 1 2 987 251
mp 980 981 988
= 570 1
= 574 1
s 13
+ 6 17
= 1 993
spec 11 1 113
spec 10 5 995
refl 976
law 997
subst 994 976 992 996 998
= 574 84
refl 9
law 1001
subst 1000 8 13 113 1002
subst 991 992 976 999 1003
subst 990 9 976 1004 624
intro 1005
gen 1006
mp 979 989 1007
gen 1008
mp 16 975 1009
intro 1010
+ 6 84
s 539
= 1012 1013
imp 10 1014
all 1015
+ 84 0
= 1017 246
ind 10
+ 6 0
= 1020 1
subst 360 1 245 930 383
add0 84
law 1023
subst 1021 84 246 1022 1024
mp 1018 1019 1025
+ 97 6
= 1027 1
s 7
+ 97 5
s 1030
= 1031 1
s 9
s 574
= 1034 84
refl 1033
law 1036
subst 1035 9 539 952 1037
= 1031 84
refl 1029
law 1040
subst 1039 7 9 113 1041
subst 1032 1033 1013 1038 1042
addS 6 1
law 1044
subst 1028 1029 1013 1043 1045
intro 1046
gen 1047
mp 1016 1026 1048
gen 1049
mp 12 1011 1050
intro 1051
+ 0 84
= 1053 84
imp 3 1054
all 1055
+ 0 0
= 1057 0
ind 3
add0 0
law 1060
mp 1058 1059 1061
+ 0 6
= 1063 1
s 2
s 983
= 1066 84
refl 1065
law 1068
subst 1067 2 1 113 1069
addS 0 1
law 1071
subst 1064 1065 84 1070 1072
intro 1073
gen 1074
mp 1056 1062 1075
mp 4 1052 1076"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((n0 = 0) → (n1 = (Nat.succ 0))) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (n1 = n0)) → False)) → False) → ((((n0 = 0) → (n1 = (Nat.succ 0))) → ((((n0 = 0) → False) → (n1 = n0)) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((n0 = 0) → (n1 = (Nat.succ 0))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (n1 = n0))) → (((n0 = 0) → (n1 = (Nat.succ 0))) ∧ (((n0 = 0) → False) → (n1 = n0)))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace Replay
open Peanis

theorem paProof :
    target.scoped 0 0 ∧ target.firstOrder ∧ Derives .pa [] target :=
  (accept_iff (m := .pa) (p := target)).mp ⟨certificate, verified⟩

theorem paSound (ρ : Env) : Holds ρ target :=
  accept_sound verified ρ

theorem paConsistent : ¬ Derives .pa [] .bot :=
  consistent .pa

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent

open Lean in
run_cmd do
  for n in [``verified, ``paProof, ``paSound, ``paConsistent] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"

end Replay
