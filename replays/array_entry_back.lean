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



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace Peanis.ReplayBlock
set_option genInjectivity false
set_option backward.match.sparseCases false

structure State where
  ctx : List Form
  cert : Proof

structure Block where
  rest : State
  passed : Bool

def start (d : Proof) : State := ⟨[],d⟩
def done (m : Theory) (p : Form) (s : State) : Bool := check m s.ctx p s.cert
def allowed (m : Theory) (p : Form) : Bool := p.scoped 0 0 && m.permits p

def take (m : Theory) (s : State) : Nat → Block
  | 0 => ⟨s,true⟩
  | k+1 => match s.cert with
    | .app q (.intro body) arg =>
      let next := take m ⟨q :: s.ctx,body⟩ k
      ⟨next.rest, m.permits q && check m s.ctx q arg && next.passed⟩
    | _ => ⟨s,true⟩

private theorem both {a b : Bool} (h : a) (g : b) : (a && b) = true :=
  h.symm ▸ g.symm ▸ (show (true && true) = true from rfl)

private theorem parts {a b : Bool} (e : (a && b) = true) : a ∧ b := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | contradiction

/-- Exact for every theory, context, proof, target and block length. -/
theorem exactness (m : Theory) (p : Form) (s : State) (k : Nat) :
    done m p s ↔ (take m s k).passed ∧ done m p (take m s k).rest := by
  induction k generalizing s with
  | zero => exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
  | succ k ih =>
    obtain ⟨Γ,d⟩ := s
    cases d <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
    case app q f arg =>
      cases f <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
      case intro body =>
        let next : State := ⟨q :: Γ,body⟩
        constructor
        · intro h
          have h₁ := parts (parts h).1
          have h₂ := (ih next).mp (parts h₁.2).2
          exact ⟨both (both h₁.1 (parts h).2) h₂.1,h₂.2⟩
        · intro h
          have hs := parts h.1
          obtain ⟨permitted,argOk⟩ := parts hs.1
          have bodyOk := (ih next).mpr ⟨hs.2,h.2⟩
          exact both (both permitted (both permitted bodyOk)) argOk

theorem link (m : Theory) (p : Form) (s : State) (k : Nat)
    (h : (take m s k).passed) (tail : done m p (take m s k).rest) : done m p s :=
  (exactness m p s k).mpr ⟨h,tail⟩

theorem finish (m : Theory) (p : Form) (d : Proof)
    (goal : allowed m p) (last : done m p (start d)) : accept m p d :=
  both goal last

end Peanis.ReplayBlock


namespace Replay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
s 10
+ 11 2
v n8
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n9
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
v n6
* 1 30
s 31
= 12 32
imp 33 6
all 34
imp 35 6
v n7
* 2 32
+ 38 10
= 37 39
imp 40 6
all 41
imp 42 6
imp 43 6
imp 36 44
imp 45 6
imp 29 46
imp 9 47
all 48
all 49
v n3
= 3 51
imp 52 6
all 53
imp 54 6
v n4
* 1 56
s 57
= 12 58
imp 59 6
all 60
imp 61 6
* 2 58
+ 63 10
= 4 64
imp 65 6
all 66
imp 67 6
imp 68 6
imp 62 69
imp 70 6
imp 71 46
imp 55 72
imp 50 73
all 74
all 75
all 76
all 77
all 78
all 79
all 80"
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
= 25 8
= 17 5
imp 36 37
all 38
all 39
all 40
+ 1 17
= 42 13
imp 43 37
all 44
all 45
all 46
* 0 1
= 48 0
all 49
s 0
* 1 51
= 52 1
all 53
* 51 1
= 55 1
all 56
* 6 1
* 5 1
+ 59 1
= 58 60
all 61
all 62
* 1 5
= 59 64
all 65
all 66
* 17 8
* 17 5
* 17 1
+ 69 70
= 68 71
all 72
all 73
all 74
* 18 1
+ 70 59
= 76 77
all 78
all 79
all 80
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
+ 122 17
+ 128 1
+ 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 89
all 157
imp 158 89
imp 103 159
all 160
all 161
= 7 5
imp 163 89
all 164
imp 165 89
imp 166 89
all 167
= 1 0
imp 169 89
s 1
= 5 171
imp 172 89
all 173
imp 174 89
imp 170 175
all 176
imp 103 89
= 8 17
imp 179 89
all 180
imp 181 89
imp 178 182
all 183
all 184
imp 99 89
= 155 5
imp 187 89
all 188
imp 189 89
imp 186 190
imp 103 191
all 192
all 193
imp 182 99
imp 103 195
all 196
all 197
+ 51 1
= 199 6
imp 200 89
all 201
imp 202 89
all 203
s 107
= 7 205
imp 206 89
all 207
imp 208 89
* 205 1
+ 210 5
= 211 17
imp 212 89
all 213
imp 214 89
imp 215 89
imp 209 216
imp 217 89
imp 218 89
all 219
imp 220 89
all 221
all 222
* 154 107
s 224
= 7 225
imp 226 89
all 227
imp 228 89
* 225 1
+ 230 5
= 231 122
imp 232 89
all 233
imp 234 89
imp 235 89
imp 229 236
imp 237 89
* 1 225
+ 239 5
= 122 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 229 245
imp 246 89
imp 238 247
all 248
all 249
all 250
all 251
imp 247 89
all 253
imp 254 89
all 255
all 256
all 257
= 7 17
imp 259 89
all 260
imp 261 89
imp 178 262
all 263
all 264
s 122
+ 266 1
v n5
s 268
= 267 269
imp 270 89
all 271
imp 272 89
* 266 5
+ 274 107
= 275 268
* 266 1
+ 277 17
= 278 268
imp 279 182
imp 276 280
imp 273 281
all 282
all 283
all 284
all 285
all 286
all 287
= 155 205
imp 289 89
all 290
imp 291 89
+ 210 17
= 293 122
imp 294 89
all 295
imp 296 89
imp 297 89
imp 292 298
imp 299 89
= 211 122
imp 301 89
all 302
imp 303 89
imp 304 89
imp 209 305
imp 306 89
imp 307 99
imp 300 308
all 309
all 310
all 311
all 312
imp 247 238
all 314
all 315
all 316
all 317
* 205 122
s 319
= 155 320
imp 321 89
all 322
imp 323 89
* 1 320
+ 325 17
= 268 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 324 331
imp 332 89
= 7 320
imp 334 89
all 335
imp 336 89
+ 325 5
= 268 338
imp 339 89
all 340
imp 341 89
imp 342 89
imp 337 343
imp 344 89
imp 345 99
imp 333 346
all 347
all 348
all 349
all 350
all 351
v n7
* 205 353
s 354
= 7 355
imp 356 89
all 357
imp 358 89
v n8
* 1 355
+ 361 5
= 360 362
imp 363 89
all 364
imp 365 89
imp 366 89
imp 359 367
imp 368 89
imp 369 89
all 370
* 154 360
s 372
= 7 373
imp 374 89
all 375
imp 376 89
v n9
* 1 373
+ 379 5
= 378 380
imp 381 89
all 382
imp 383 89
imp 384 89
imp 377 385
imp 386 89
imp 387 89
all 388
imp 389 89
v n10
= 391 240
imp 392 89
all 393
imp 394 89
imp 395 89
imp 229 396
imp 397 89
imp 398 89
all 399
imp 400 89
all 401
v n6
hyp
spec 257 403 404
spec 402 268 405
spec 390 5 406
= 155 355
imp 408 89
all 409
imp 410 89
+ 361 17
= 360 412
imp 413 89
all 414
imp 415 89
imp 416 89
imp 411 417
imp 418 89
* 266 360
s 420
= 7 421
imp 422 89
all 423
imp 424 89
* 1 421
+ 426 5
= 378 427
imp 428 89
all 429
imp 430 89
imp 431 89
imp 425 432
imp 433 89
* 205 268
s 435
= 155 436
imp 437 89
all 438
imp 439 89
* 1 436
+ 441 17
= 403 442
imp 443 89
all 444
imp 445 89
imp 446 89
imp 440 447
imp 448 89
= 7 436
imp 450 89
all 451
imp 452 89
+ 441 5
= 403 454
imp 455 89
all 456
imp 457 89
imp 458 89
imp 453 459
imp 460 89
* 266 403
s 462
= 155 463
imp 464 89
all 465
imp 466 89
* 1 463
+ 468 17
= 353 469
imp 470 89
all 471
imp 472 89
imp 473 89
imp 467 474
imp 475 89
= 7 463
imp 477 89
all 478
imp 479 89
+ 468 5
= 353 481
imp 482 89
all 483
imp 484 89
imp 485 89
imp 480 486
imp 487 89
imp 488 99
imp 476 489
* 269 353
s 491
= 155 492
imp 493 89
all 494
imp 495 89
* 1 492
+ 497 17
= 360 498
imp 499 89
all 500
imp 501 89
imp 502 89
imp 496 503
imp 504 89
= 7 492
imp 506 89
all 507
imp 508 89
+ 497 5
= 360 510
imp 511 89
all 512
imp 513 89
imp 514 89
imp 509 515
imp 516 89
imp 517 99
imp 505 518
all 519
* 205 360
s 521
= 155 522
imp 523 89
all 524
imp 525 89
* 1 522
+ 527 17
= 378 528
imp 529 89
all 530
imp 531 89
imp 532 89
imp 526 533
imp 534 89
= 7 522
imp 536 89
all 537
imp 538 89
+ 527 5
= 378 540
imp 541 89
all 542
imp 543 89
imp 544 89
imp 539 545
imp 546 89
imp 547 99
imp 535 548
all 549
all 550
= 391 326
imp 552 89
all 553
imp 554 89
imp 555 89
imp 324 556
imp 557 89
= 391 338
imp 559 89
all 560
imp 561 89
imp 562 89
imp 337 563
imp 564 89
imp 565 99
imp 558 566
all 567
all 568
all 569
spec 351 268 404
spec 570 122 571
spec 551 17 572
spec 520 1 573
spec 490 5 574
+ 205 1
= 576 122
imp 577 89
all 578
imp 579 89
= 267 268
imp 581 89
all 582
imp 583 89
imp 434 488
imp 584 585
= 155 403
imp 587 89
all 588
imp 589 89
* 154 378
s 591
= 7 592
imp 593 89
all 594
imp 595 89
* 1 592
+ 597 5
= 391 598
imp 599 89
all 600
imp 601 89
imp 602 89
imp 596 603
imp 604 89
* 154 353
s 606
= 7 607
imp 608 89
all 609
imp 610 89
* 1 607
+ 612 5
= 360 613
imp 614 89
all 615
imp 616 89
imp 617 89
imp 611 618
imp 619 89
imp 605 620
imp 590 621
all 622
spec 623 17 404
spec 586 1 624
mp 580 625 404
mp 369 626 404
mp 461 575 627
mp 449 628 404
subst 434 1 5 629 404
mp 419 404 630
intro 631
gen 632
mp 371 407 633
intro 634
dne 635
intro 636
intro 637
intro 638
gen 639
gen 640
gen 641
gen 642
gen 643
gen 644
gen 645
intro 646
* 320 1
+ 648 5
= 649 268
imp 650 89
all 651
imp 652 89
imp 653 89
imp 337 654
imp 655 89
+ 648 17
= 657 268
imp 658 89
all 659
imp 660 89
imp 661 89
imp 324 662
imp 663 89
* 266 268
s 665
= 576 666
imp 667 89
all 668
imp 669 89
* 666 1
+ 671 107
= 672 403
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 7 666
imp 680 89
all 681
imp 682 89
+ 671 5
= 684 403
imp 685 89
all 686
imp 687 89
imp 688 89
imp 683 689
imp 690 89
= 17 1
imp 691 692
imp 679 693
* 269 403
s 695
= 155 696
imp 697 89
all 698
imp 699 89
* 696 1
+ 701 17
= 702 353
imp 703 89
all 704
imp 705 89
imp 706 89
imp 700 707
imp 708 89
= 7 696
imp 710 89
all 711
imp 712 89
+ 701 5
= 714 353
imp 715 89
all 716
imp 717 89
imp 718 89
imp 713 719
imp 720 89
imp 721 99
imp 709 722
all 723
= 293 360
imp 725 89
all 726
imp 727 89
imp 728 89
imp 292 729
imp 730 89
= 211 360
imp 732 89
all 733
imp 734 89
imp 735 89
imp 209 736
imp 737 89
imp 738 99
imp 731 739
all 740
all 741
spec 312 122 404
spec 742 224 743
spec 724 5 744
spec 694 1 745
* 1 666
+ 747 5
= 403 748
imp 749 89
all 750
imp 751 89
imp 752 89
imp 683 753
imp 754 89
imp 755 691
* 154 403
s 757
= 7 758
imp 759 89
all 760
imp 761 89
* 1 758
+ 763 5
= 353 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 762 769
imp 770 89
* 758 1
+ 772 5
= 773 353
imp 774 89
all 775
imp 776 89
imp 777 89
imp 762 778
imp 779 89
imp 771 780
all 781
= 360 240
imp 783 89
all 784
imp 785 89
imp 786 89
imp 229 787
imp 788 89
= 231 360
imp 790 89
all 791
imp 792 89
imp 793 89
imp 229 794
imp 795 89
imp 789 796
all 797
all 798
spec 317 122 404
spec 799 107 800
spec 782 17 801
spec 756 5 802
mp 333 803 404
mp 664 746 804
spec 756 1 802
mp 345 806 404
mp 656 805 807
intro 808
intro 809
gen 810
gen 811
gen 812
gen 813
gen 814
mp 352 647 815
intro 816
mp 229 404 404
intro 818
intro 819
mp 246 404 820
intro 821
dne 822
mp 229 404 823
mp 244 404 404
intro 825
intro 826
mp 246 404 827
intro 828
dne 829
spec 659 1 404
* 320 5
+ 832 17
= 833 1
= 1 268
refl 122
law 836
subst 835 122 240 404 837
= 833 42
= 648 325
spec 66 225 404
spec 840 1 841
refl 231
law 843
subst 839 230 239 842 844
subst 834 240 122 838 845
mp 232 831 846
intro 847
mp 661 404 848
intro 849
gen 850
mp 243 830 851
intro 852
dne 853
mp 235 824 854
intro 855
intro 856
gen 857
gen 858
gen 859
gen 860
mp 318 817 861
intro 862
imp 279 89
all 864
= 107 17
+ 274 17
= 275 867
+ 1 122
+ 1 107
= 869 870
= 122 107
imp 871 872
+ 1 268
= 874 13
= 268 5
imp 875 876
all 877
spec 46 107 404
spec 878 17 879
spec 873 274 880
* 269 17
+ 882 122
= 883 1
= 403 1
* 269 1
+ 886 107
+ 882 107
= 887 888
= 1 5
= 1 17
= 8 107
imp 892 89
all 893
imp 894 89
imp 895 692
imp 116 896
spec 197 5 404
spec 897 1 898
= 576 269
imp 900 89
all 901
imp 902 89
s 403
= 267 904
imp 905 89
all 906
imp 907 89
* 269 5
+ 909 107
= 910 403
+ 886 122
= 912 403
imp 913 182
imp 911 914
imp 908 915
+ 269 1
s 353
= 917 918
imp 919 89
all 920
imp 921 89
* 904 5
+ 923 122
= 924 353
* 904 1
+ 926 268
= 927 353
imp 928 182
imp 925 929
imp 922 930
all 931
+ 904 1
s 360
= 933 934
imp 935 89
all 936
imp 937 89
* 918 5
+ 939 268
= 940 360
* 918 1
+ 942 17
= 943 360
imp 944 182
imp 941 945
imp 938 946
all 947
all 948
s 378
= 267 950
imp 951 89
all 952
imp 953 89
* 934 5
+ 955 107
= 956 378
* 934 1
+ 958 17
= 959 378
imp 960 182
imp 957 961
imp 954 962
all 963
all 964
all 965
= 275 391
= 278 391
imp 968 182
imp 967 969
imp 273 970
all 971
all 972
all 973
all 974
spec 287 268 404
spec 975 122 976
spec 966 17 977
spec 949 107 978
spec 932 1 979
spec 916 5 980
mp 903 981 404
mp 279 982 404
mp 276 983 404
mp 103 899 984
= 917 904
imp 986 89
all 987
imp 988 89
= 883 403
= 887 403
imp 991 895
imp 990 992
imp 989 993
= 933 918
imp 995 89
all 996
imp 997 89
+ 923 268
= 999 353
+ 926 122
= 1001 353
imp 1002 182
imp 1000 1003
imp 998 1004
all 1005
+ 918 1
= 1007 934
imp 1008 89
all 1009
imp 1010 89
+ 939 403
= 1012 360
imp 1013 945
imp 1011 1014
all 1015
all 1016
spec 966 107 977
spec 1017 17 1018
spec 1006 5 1019
spec 994 1 1020
mp 273 1021 404
mp 276 1022 404
mp 279 1023 404
mp 182 985 1024
refl 5
law 1026
subst 891 5 1 1025 1027
refl 1
law 1029
subst 890 1 5 1028 1030
refl 867
law 1032
subst 889 5 1 1031 1033
= 1 910
refl 278
law 1036
subst 1035 278 268 404 1037
subst 885 278 867 1034 1038
subst 884 268 867 1039 404
mp 868 881 1040
mp 866 404 1041
intro 1042
gen 1043
mp 865 404 1044
intro 1045
dne 1046
mp 37 404 1047
intro 1048
gen 1049
mp 296 404 1050
intro 1051
dne 1052
intro 1053
mp 304 404 404
intro 1055
intro 1056
mp 306 404 1057
intro 1058
dne 1059
mp 304 1054 1060
intro 1061
mp 209 404 404
intro 1063
intro 1064
mp 306 404 1065
intro 1066
dne 1067
mp 209 1062 1068
intro 1069
mp 307 1070 404
intro 1071
mp 297 404 404
intro 1073
intro 1074
mp 299 404 1075
intro 1076
dne 1077
mp 297 1072 1078
intro 1079
mp 292 404 404
intro 1081
intro 1082
mp 299 404 1083
intro 1084
dne 1085
mp 292 1080 1086
intro 1087
mp 300 1088 404
intro 1089
intro 1090
gen 1091
gen 1092
gen 1093
gen 1094
mp 313 863 1095
intro 1096
s 883
+ 1098 1
= 1099 883
imp 1100 89
all 1101
imp 1102 89
spec 167 275 404
+ 910 1
= 1105 883
imp 1106 89
all 1107
imp 1108 89
= 1099 910
imp 1110 89
all 1111
imp 1112 89
* 904 107
+ 1114 268
s 1115
+ 1116 1
* 904 17
+ 1118 122
= 1117 1119
imp 1120 89
all 1121
imp 1122 89
+ 1119 1
= 1124 5
imp 1125 89
all 1126
imp 1127 89
= 1117 5
imp 1129 89
all 1130
imp 1131 89
imp 1128 1132
imp 1123 1133
* 918 122
+ 1135 403
s 1136
+ 1137 1
= 1138 17
imp 1139 89
all 1140
imp 1141 89
= 1138 5
imp 1143 89
all 1144
imp 1145 89
imp 103 1146
imp 1142 1147
all 1148
s 275
spec 120 1150 404
spec 1149 278 1151
spec 1134 275 1152
+ 882 269
+ 1154 1
= 1155 910
imp 1156 89
all 1157
imp 1158 89
= 1099 1154
imp 1160 89
all 1161
imp 1162 89
+ 1114 904
= 1117 1164
imp 1165 89
all 1166
imp 1167 89
+ 1164 1
= 1169 5
imp 1170 89
all 1171
imp 1172 89
imp 1173 1132
imp 1168 1174
+ 274 266
spec 1149 1176 1151
spec 1175 278 1177
+ 882 266
+ 1179 1
= 1180 1154
imp 1181 89
all 1182
imp 1183 89
= 1099 1179
imp 1185 89
all 1186
imp 1187 89
+ 1114 269
= 1117 1189
imp 1190 89
all 1191
imp 1192 89
+ 1189 1
= 1194 5
imp 1195 89
all 1196
imp 1197 89
imp 1198 1132
imp 1193 1199
+ 274 205
spec 1149 1201 1151
spec 1200 1176 1202
= 1150 1201
= 1098 1
imp 1205 1132
spec 105 1150 404
spec 1206 1201 1207
= 1 1179
addS 274 107
law 1210
refl 1201
law 1212
subst 1209 1201 1150 1211 1213
mp 1204 1208 1214
mp 1188 1203 1215
+ 882 1
= 1217 882
imp 1218 89
all 1219
imp 1220 89
+ 1114 1
= 1222 1114
imp 1223 89
all 1224
imp 1225 89
= 917 5
imp 1227 89
all 1228
imp 1229 89
+ 1114 5
= 1194 1231
imp 1232 89
all 1233
imp 1234 89
imp 1230 1235
imp 1226 1236
+ 1135 1
= 1238 1135
imp 1239 89
all 1240
imp 1241 89
+ 1135 17
+ 1243 1
+ 1135 5
= 1244 1245
imp 1246 89
all 1247
imp 1248 89
imp 103 1249
imp 1242 1250
all 1251
* 934 268
+ 1253 1
= 1254 107
imp 1255 89
all 1256
imp 1257 89
+ 1253 17
+ 1259 1
= 1260 130
imp 1261 89
all 1262
imp 1263 89
imp 103 1264
imp 1258 1265
all 1266
all 1267
spec 139 274 404
spec 1268 274 1269
spec 1252 205 1270
spec 1237 266 1271
spec 92 274 404
mp 1221 1272 1273
mp 273 1274 404
mp 1184 1216 1275
mp 1163 1178 1276
+ 909 1
= 1278 910
imp 1279 89
all 1280
imp 1281 89
= 1155 909
imp 1283 89
all 1284
imp 1285 89
= 1169 1118
imp 1287 89
all 1288
imp 1289 89
+ 1118 1
= 1291 5
imp 1292 89
all 1293
imp 1294 89
imp 1295 1173
imp 1290 1296
+ 1135 918
+ 1298 1
= 1299 17
imp 1300 89
all 1301
imp 1302 89
= 1299 5
imp 1304 89
all 1305
imp 1306 89
imp 103 1307
imp 1303 1308
all 1309
spec 120 1176 404
spec 1310 277 1311
spec 1297 278 1312
* 269 154
+ 1314 1
= 1315 909
imp 1316 89
all 1317
imp 1318 89
= 1155 1314
imp 1320 89
all 1321
imp 1322 89
* 904 205
= 1169 1324
imp 1325 89
all 1326
imp 1327 89
+ 1324 1
= 1329 5
imp 1330 89
all 1331
imp 1332 89
imp 1333 1173
imp 1328 1334
* 266 6
spec 1310 1336 1311
spec 1335 277 1337
= 1176 1336
= 1154 1
imp 1340 1173
spec 105 1176 404
spec 1341 1336 1342
= 1 1314
mulS 266 5
law 1345
refl 1336
law 1347
subst 1344 1336 1176 1346 1348
mp 1339 1343 1349
mp 1323 1338 1350
= 917 269
imp 1352 89
all 1353
imp 1354 89
= 933 904
imp 1356 89
all 1357
imp 1358 89
= 576 5
imp 1360 89
all 1361
imp 1362 89
= 1329 923
imp 1364 89
all 1365
imp 1366 89
imp 1363 1367
imp 1359 1368
= 1007 918
imp 1370 89
all 1371
imp 1372 89
* 918 17
+ 1374 1
= 1375 939
imp 1376 89
all 1377
imp 1378 89
imp 103 1379
imp 1373 1380
all 1381
+ 934 1
= 1383 107
imp 1384 89
all 1385
imp 1386 89
* 934 17
+ 1388 1
= 1389 143
imp 1390 89
all 1391
imp 1392 89
imp 103 1393
imp 1387 1394
all 1395
all 1396
spec 152 266 404
spec 1397 266 1398
spec 1382 6 1399
spec 1369 1 1400
spec 92 266 404
mp 1355 1401 1402
mp 190 1403 404
mp 1319 1351 1404
mp 1286 1313 1405
= 278 278
spec 1280 17 404
mp 1407 1408 1037
intro 1409
mp 1282 1406 1410
mp 1159 1277 1411
mp 1113 1153 1412
= 278 275
= 910 1
imp 1415 1128
spec 105 278 404
spec 1416 275 1417
= 1 883
refl 275
law 1420
subst 1419 275 268 404 1421
subst 1415 268 275 1422 404
mp 1414 1418 1423
mp 1109 1413 1424
mp 1103 1104 1425
intro 1426
imp 182 89
spec 264 1 404
spec 263 5 1429
mp 1428 1430 404
mp 190 1427 1431
intro 1432
dne 1433
intro 1434
intro 1435
intro 1436
gen 1437
gen 1438
gen 1439
gen 1440
gen 1441
gen 1442
mp 288 1097 1443
intro 1444
imp 890 89
spec 193 1 404
spec 192 5 1447
imp 116 89
imp 1449 895
spec 184 5 404
spec 1450 1 1451
mp 178 1452 404
mp 182 1448 1453
imp 692 116
spec 105 5 404
spec 1455 1 1456
subst 890 1 5 404 1030
mp 99 1457 1458
mp 103 404 1459
intro 1460
mp 1446 1454 1461
intro 1462
gen 1463
gen 1464
mp 265 1445 1465
intro 1466
imp 238 89
all 1468
= 649 17
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
imp 337 1474
imp 1475 89
imp 1476 89
all 1477
imp 1478 89
* 171 5
spec 222 1480 404
spec 1479 17 1481
imp 345 89
all 1483
imp 1484 89
spec 1483 1 404
imp 656 345
* 154 268
s 1488
= 7 1489
imp 1490 89
all 1491
imp 1492 89
* 1489 1
+ 1494 5
= 1495 403
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
imp 1493 1500
imp 1501 89
* 1 1489
+ 1503 5
= 403 1504
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
imp 1493 1509
imp 1510 89
imp 1502 1511
all 1512
= 231 353
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
imp 229 1518
imp 1519 89
= 353 240
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
imp 229 1525
imp 1526 89
imp 1520 1527
all 1528
all 1529
spec 251 107 404
spec 1530 17 1531
spec 1513 5 1532
spec 1487 1 1533
mp 238 1534 404
mp 247 1486 1535
intro 1536
mp 1485 404 1537
intro 1538
gen 1539
mp 1469 1482 1540
intro 1541
dne 1542
gen 1543
gen 1544
gen 1545
mp 258 1467 1546
intro 1547
mp 237 404 820
intro 1549
dne 1550
mp 229 404 1551
mp 235 404 404
intro 1553
intro 1554
mp 237 404 1555
intro 1556
dne 1557
spec 328 1 404
= 268 1
= 1 833
subst 1561 231 122 404 844
subst 1560 231 240 845 1562
mp 241 1559 1563
intro 1564
mp 330 404 1565
intro 1566
gen 1567
mp 234 1558 1568
intro 1569
dne 1570
mp 244 1552 1571
intro 1572
intro 1573
gen 1574
gen 1575
gen 1576
gen 1577
mp 252 1548 1578
intro 1579
= 211 154
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
imp 209 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
imp 221 1590
all 1591
= 7 154
imp 1593 89
all 1594
imp 1595 89
* 154 1
+ 1597 5
= 1598 0
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
imp 1596 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
ind 221
+ 58 0
= 1610 0
imp 1611 89
all 1612
imp 1613 89
imp 1614 89
imp 203 1615
imp 1616 89
spec 1606 0 404
spec 203 1 404
mp 203 404 1619
* 171 0
+ 1621 0
= 1622 0
spec 1612 0 404
* 6 0
+ 1625 0
= 1626 1
mul0 171
law 1628
add0 1621
law 1630
subst 1627 1621 0 1629 1631
mp 1623 1624 1632
intro 1633
mp 1614 1620 1634
intro 1635
mp 1617 1618 1636
intro 1637
mp 1608 1609 1638
= 7 266
imp 1640 89
all 1641
imp 1642 89
+ 277 5
= 1644 205
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
imp 1643 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
mp 215 404 404
intro 1655
intro 1656
mp 217 404 1657
intro 1658
dne 1659
= 7 269
imp 1661 89
all 1662
imp 1663 89
+ 886 5
= 1665 266
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
imp 1664 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
= 6 205
imp 1676 89
s 154
+ 1678 1
= 1679 266
imp 1680 89
all 1681
imp 1682 89
+ 277 154
= 1684 205
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
imp 1683 1689
imp 1690 89
spec 1673 6 404
= 155 266
imp 1693 89
all 1694
imp 1695 89
= 154 1
imp 1697 89
s 205
+ 1699 1
= 1700 5
imp 1701 89
all 1702
imp 1703 89
imp 1698 1704
imp 1363 1705
spec 193 6 404
spec 1706 205 1707
mp 1696 1708 404
mp 1677 1709 404
mp 1683 404 1710
+ 210 6
= 1712 154
spec 1686 1 404
+ 274 154
= 1715 1
s 211
s 867
= 1718 171
refl 1717
law 1720
subst 1719 211 17 404 1721
addS 210 5
law 1723
subst 1716 1717 154 1722 1724
mp 1713 1714 1725
intro 1726
mp 1688 1711 1727
intro 1728
mp 1691 1692 1729
intro 1730
mp 1675 404 1731
intro 1732
= 199 266
imp 1734 89
all 1735
imp 1736 89
+ 277 0
= 1738 205
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
imp 1737 1743
imp 1744 89
spec 1673 0 404
spec 203 107 404
mp 1737 404 1747
* 205 171
+ 1749 0
= 1750 154
spec 1740 171 404
+ 1336 0
= 1753 1
+ 210 205
= 1176 1
+ 64 1
+ 64 154
= 1757 1758
= 1 266
= 1 154
refl 6
law 1762
subst 1761 6 205 404 1763
refl 205
law 1765
subst 1760 205 6 1764 1766
+ 58 6
refl 1768
law 1769
subst 1759 6 205 1767 1770
subst 1756 1712 154 1725 1771
mulS 205 1
law 1773
add0 1749
law 1775
subst 1754 1749 1755 1774 1776
subst 1754 1755 154 1772 1777
mp 1751 1752 1778
intro 1779
mp 1742 1748 1780
intro 1781
mp 1745 1746 1782
intro 1783
mp 1675 404 1784
intro 1785
mp 1677 1733 1786
intro 1787
dne 1788
mp 1675 404 1789
intro 1790
gen 1791
mp 214 1660 1792
intro 1793
dne 1794
intro 1795
mp 217 404 1065
intro 1797
dne 1798
mp 209 1796 1799
mp 1654 404 1800
intro 1801
gen 1802
mp 220 404 1803
intro 1804
dne 1805
intro 1806
gen 1807
mp 1592 1639 1808
gen 1809
mp 223 1580 1810
intro 1811
imp 97 203
spec 161 0 404
spec 1813 1 1814
spec 97 1 404
mp 97 1815 1816
gen 1817
mp 204 1812 1818
intro 1819
= 155 17
imp 1821 89
all 1822
imp 1823 89
spec 167 5 404
= 576 17
imp 1826 89
all 1827
imp 1828 89
imp 103 1363
imp 1829 1830
= 267 17
imp 1832 89
all 1833
imp 1834 89
= 267 5
imp 1836 89
all 1837
imp 1838 89
imp 103 1839
imp 1835 1840
all 1841
spec 120 6 404
spec 1842 1 1843
spec 1831 5 1844
imp 692 89
imp 1846 1363
imp 116 1847
spec 193 5 404
spec 1848 1 1849
mp 103 1850 404
mp 186 1851 404
mp 190 1845 1852
mp 182 1853 404
mp 1824 1825 1854
intro 1855
dne 1856
intro 1857
intro 1858
gen 1859
gen 1860
mp 198 1820 1861
intro 1862
spec 176 1 404
mp 170 1864 404
= 267 107
imp 1866 89
all 1867
imp 1868 89
spec 1867 1 404
+ 266 5
= 1871 1
= 1 107
= 1 128
refl 130
law 1875
subst 1874 130 17 404 1876
refl 17
law 1878
subst 1873 17 130 1877 1879
= 1871 123
subst 891 5 171 404 1027
+ 51 870
+ 107 171
+ 122 6
= 1 1885
= 1885 1
+ 107 199
+ 51 5
+ 122 1889
= 1890 1
+ 51 108
+ 122 5
+ 51 1893
= 1894 199
= 123 869
spec 15 107 404
spec 1896 1 1897
refl 1892
law 1899
subst 1895 108 870 1898 1900
+ 122 199
+ 51 123
= 1902 1903
+ 268 8
+ 268 1
+ 5 1906
= 1905 1907
all 1908
spec 34 107 404
spec 1909 51 1910
spec 1904 1 1911
subst 1891 1892 1883 1901 1912
= 1885 123
= 6 1
+ 1 51
spec 15 1 404
spec 14 51 1917
+ 5 51
= 1 1919
= 1919 1
+ 1 0
s 1922
+ 5 0
s 1924
= 1925 171
add0 1
law 1927
refl 1923
law 1929
subst 1926 1922 1 1928 1930
addS 1 0
law 1932
subst 1921 1923 171 1931 1933
refl 1916
law 1935
subst 1920 1916 171 1934 1936
subst 1915 1916 199 1918 1937
refl 1884
law 1939
subst 1914 171 199 1938 1940
subst 1887 1888 1883 1913 1941
subst 1886 1884 1883 1942 1940
+ 51 107
+ 1944 1
+ 51 122
+ 1946 5
= 1947 1
+ 1946 1
= 1949 1903
+ 1889 1
+ 51 8
= 1951 1952
all 1953
spec 23 51 404
spec 1954 107 1955
spec 1950 1 1956
subst 1948 1892 1883 1901 1957
= 1871 13
= 266 1
+ 107 51
spec 1896 51 1897
+ 122 51
= 1 1963
= 1963 1
+ 107 0
s 1966
+ 122 0
s 1968
= 1969 171
add0 107
law 1971
refl 1967
law 1973
subst 1970 1966 107 1972 1974
addS 107 0
law 1976
subst 1965 1967 205 1975 1977
refl 1961
law 1979
subst 1964 1961 205 1978 1980
subst 1960 1961 1944 1962 1981
refl 576
law 1983
subst 1959 205 1944 1982 1984
subst 1872 1945 1883 1958 1985
subst 1872 1883 1884 1943 1986
subst 1881 171 5 1882 1987
subst 1872 130 17 1880 1988
mp 1826 1870 1989
intro 1990
mp 1869 404 1991
intro 1992
gen 1993
mp 174 1865 1994
intro 1995
dne 1996
mp 1829 404 1997
intro 1998
= 107 1
= 107 108
subst 890 1 0 404 1030
= 1 1966
+ 17 0
add0 17
law 2005
refl 2004
law 2007
subst 2003 2004 17 2006 2008
subst 2001 0 1 2002 2009
subst 2000 25 5 404 2010
mp 37 404 2011
intro 2012
dne 2013
mp 1829 404 2014
intro 2015
mp 170 1999 2016
intro 2017
dne 2018
mp 1829 404 2019
intro 2020
gen 2021
mp 102 404 2022
intro 2023
dne 2024
intro 2025
intro 2026
gen 2027
gen 2028
mp 194 1863 2029
intro 2030
imp 190 89
= 8 154
imp 2033 89
all 2034
imp 2035 89
imp 2032 2036
all 2037
imp 184 2038
all 2039
imp 97 89
= 8 0
imp 2042 89
all 2043
imp 2044 89
imp 2041 2045
all 2046
ind 184
mp 97 404 1816
intro 2049
dne 2050
intro 2051
gen 2052
mp 2047 2048 2053
= 25 205
imp 2055 89
all 2056
imp 2057 89
= 8 266
imp 2059 89
all 2060
imp 2061 89
spec 161 1 404
spec 160 17 2063
= 123 5
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
= 8 122
imp 2070 89
all 2071
imp 2072 89
imp 2069 2073
spec 2074 1 404
= 267 6
imp 2076 89
all 2077
imp 2078 89
imp 2068 2079
spec 161 17 404
spec 2080 1 2081
mp 116 2082 404
subst 1839 171 5 1882 2083
mp 1829 404 2084
intro 2085
mp 1449 2075 2086
mp 895 2064 2087
subst 2062 171 5 1882 2088
mp 2058 404 2089
intro 2090
gen 2091
mp 174 1865 2092
intro 2093
dne 2094
mp 2036 404 2095
intro 2096
= 8 205
imp 2098 89
all 2099
imp 2100 89
spec 97 6 404
subst 2101 0 1 2002 2102
mp 2036 404 2103
intro 2104
mp 170 2097 2105
intro 2106
dne 2107
intro 2108
gen 2109
intro 2110
gen 2111
mp 2040 2054 2112
mp 185 2031 2113
intro 2114
= 171 0
imp 2116 89
= 6 171
imp 2118 89
all 2119
imp 2120 89
imp 2117 2121
imp 176 2122
all 2123
= 0 0
imp 2125 89
= 0 171
imp 2127 89
all 2128
imp 2129 89
imp 2126 2130
ind 176
refl 0
law 2133
mp 2125 404 2134
intro 2135
dne 2136
intro 2137
mp 2131 2132 2138
= 171 171
spec 2119 1 404
refl 171
law 2142
mp 2140 2141 2143
intro 2144
intro 2145
intro 2146
gen 2147
mp 2124 2139 2148
mp 177 2115 2149
intro 2150
nz 1
law 2152
+ 5 171
= 2154 1924
+ 1 6
= 2156 1922
= 6 0
imp 2157 2158
+ 1 154
= 2160 13
= 154 5
imp 2161 2162
all 2163
spec 46 171 404
spec 2164 0 2165
spec 2159 5 2166
+ 17 6
= 2168 1
+ 154 5
= 2170 1
= 1 2004
add0 5
law 2173
refl 1924
law 2175
subst 2172 1924 5 2174 2176
subst 2171 5 1924 2177 404
+ 51 13
= 1 2170
+ 51 17
+ 2181 5
= 2182 1
+ 51 18
= 2184 199
= 25 42
spec 15 5 404
spec 2186 1 2187
refl 1952
law 2189
subst 2185 8 13 2188 2190
+ 2181 1
+ 51 25
= 2192 2193
spec 1954 5 1955
spec 2194 1 2195
subst 2183 1952 2179 2191 2196
= 2170 13
spec 2186 51 2187
+ 17 51
= 1 2200
= 2200 1
s 2004
= 2203 171
refl 1925
law 2205
subst 2204 1924 5 2174 2206
addS 5 0
law 2208
subst 2202 1925 6 2207 2209
refl 1919
law 2211
subst 2201 1919 6 2210 2212
subst 1697 1919 1889 2199 2213
refl 7
law 2215
subst 2198 6 1889 2214 2216
subst 2171 1951 2179 2197 2217
subst 2180 7 2179 2218 2216
+ 5 199
+ 17 1889
= 2221 1
+ 17 199
= 2223 2193
+ 107 8
+ 5 108
= 2225 2226
all 2227
spec 34 5 404
spec 2228 51 2229
spec 2224 1 2230
subst 2222 1952 2179 2191 2231
= 2168 25
refl 2154
law 2234
subst 2233 171 199 1938 2235
subst 2169 2220 2179 2232 2236
subst 2169 2179 7 2219 2237
subst 2169 7 1924 2178 2238
mp 2155 2167 2239
mp 2116 2153 2240
mp 89 404 2241
intro 2242
gen 2243
mp 165 404 2244
intro 2245
dne 2246
intro 2247
gen 2248
mp 168 2151 2249
intro 2250
= 576 154
imp 2252 89
all 2253
imp 2254 89
spec 2253 1 404
+ 205 5
= 2257 171
= 1 130
refl 25
law 2260
subst 2259 25 5 404 2261
subst 891 5 25 2262 1027
= 2257 1
+ 51 42
s 25
s 130
= 1 2267
= 2267 1
+ 42 51
+ 5 107
+ 2271 51
= 2272 1
+ 1 2181
= 2220 1952
spec 34 1 404
spec 33 51 2276
spec 2275 17 2277
+ 1 2200
+ 5 1961
= 2280 8
= 108 870
spec 15 17 404
spec 2282 51 2283
refl 2279
law 2285
subst 2281 2200 2181 2284 2286
+ 2271 1
= 2288 2226
spec 23 1 404
spec 22 17 2290
spec 2289 51 2291
subst 2273 2279 2274 2287 2292
subst 2273 2274 2265 2278 2293
s 42
= 1 2272
+ 42 0
s 2297
+ 2271 0
s 2299
= 2300 171
add0 42
law 2302
refl 2298
law 2304
subst 2301 2297 42 2303 2305
addS 42 0
law 2307
subst 2273 2298 2295 2306 2308
refl 2270
law 2310
subst 2296 2270 2295 2309 2311
= 2267 171
spec 2282 1 2283
refl 2266
law 2315
subst 2313 25 42 2314 2316
subst 2269 2295 2270 2312 2317
subst 2269 2270 2265 2294 2318
subst 2268 2266 2265 2319 2316
+ 1944 5
= 2321 1
+ 51 130
= 2323 199
refl 2193
law 2325
subst 2324 25 42 2314 2326
= 1945 1892
spec 1954 17 1955
spec 2328 1 2329
subst 2322 2193 2265 2327 2330
= 2257 13
= 205 1
= 1 1961
= 1961 1
= 1967 171
refl 2203
law 2337
subst 2336 2004 17 2006 2338
addS 17 0
law 2340
subst 2335 2203 154 2339 2341
refl 2200
law 2343
subst 2334 2200 154 2342 2344
subst 2333 2200 2181 2284 2345
refl 155
law 2347
subst 2332 154 2181 2346 2348
subst 2264 2192 2265 2331 2349
subst 2264 2265 2266 2320 2350
subst 2258 25 5 2263 2351
mp 156 2256 2352
intro 2353
mp 2255 404 2354
intro 2355
gen 2356
mp 102 404 2357
intro 2358
dne 2359
intro 2360
gen 2361
gen 2362
mp 162 2251 2363
intro 2364
* 268 107
+ 2366 1
= 2367 141
imp 2368 89
all 2369
imp 2370 89
* 403 122
+ 2372 1
= 2373 2366
imp 2374 89
all 2375
imp 2376 89
* 5 107
* 122 1
+ 2378 2379
+ 2366 2380
= 2381 141
spec 2375 2380 404
* 17 122
+ 2384 64
+ 2372 2385
* 1 107
= 2386 2387
+ 268 5
+ 403 17
= 1 2390
refl 2389
law 2392
subst 2391 2389 122 404 2393
subst 835 122 2389 2394 837
* 2390 5
+ 2384 2396
+ 2372 2397
* 2390 1
= 2398 2399
= 1 1893
refl 108
law 2402
subst 2401 108 17 404 2403
subst 1873 17 108 2404 1879
= 2398 1
* 1 268
* 107 268
+ 2378 2408
+ 2407 2409
+ 64 2410
* 2389 108
* 2390 1893
= 1 2413
= 2413 1
+ 5 268
* 2416 870
+ 17 403
+ 5 122
* 2418 2419
= 2420 1
+ 64 2378
+ 2407 2408
+ 2422 2423
* 5 17
+ 2425 2384
* 5 403
* 122 403
+ 2427 2428
+ 2426 2429
= 2430 1
+ 2378 2423
+ 64 2432
+ 2384 2429
+ 2425 2434
+ 2425 1
= 2435 2436
+ 2427 1
+ 2384 2438
+ 2384 1
+ 2427 2440
= 2439 2441
+ 2408 8
+ 2408 1
+ 5 2444
= 2443 2445
all 2446
spec 34 2378 404
spec 2447 2407 2448
spec 2442 2408 2449
refl 2433
law 2451
subst 2437 2432 2410 2450 2452
+ 2426 1
+ 2425 2440
= 2454 2455
* 17 107
+ 2457 5
+ 2458 1
+ 2457 8
= 2459 2460
all 2461
spec 23 64 404
spec 2462 2378 2463
spec 2456 2423 2464
subst 2431 2433 2411 2453 2465
* 5 870
* 268 870
+ 2467 2468
* 17 2419
* 403 2419
+ 2470 2471
= 2472 1
+ 2422 2468
+ 2426 2471
= 2475 2454
= 2471 1
* 268 1
+ 2478 2366
* 403 5
+ 2480 2372
= 2481 1
+ 2407 2366
+ 2427 2372
= 2484 2438
* 403 1
* 1 403
= 2486 2487
spec 66 268 404
spec 2488 107 2489
refl 2483
law 2491
subst 2485 2366 2408 2490 2492
+ 1 2372
= 2481 2494
spec 2488 1 2489
refl 2479
law 2497
subst 2495 2478 2407 2496 2498
subst 2482 2483 2423 2493 2499
* 403 8
+ 2480 2486
= 2501 2502
* 353 8
* 353 5
* 353 1
+ 2505 2506
= 2504 2507
all 2508
spec 74 268 404
spec 2509 1 2510
spec 2503 107 2511
subst 2477 2479 2423 2500 2512
refl 2474
law 2514
subst 2476 2468 2423 2513 2515
+ 1 2471
= 2472 2517
= 2470 1
+ 59 2378
+ 69 2384
+ 1 2384
= 2521 2522
* 1 17
= 70 2524
spec 66 5 404
spec 2525 1 2526
refl 2520
law 2528
subst 2523 59 64 2527 2529
* 107 8
* 107 1
+ 143 2532
= 2531 2533
all 2534
spec 74 5 404
spec 2535 1 2536
spec 72 107 2537
subst 2519 2520 2422 2530 2538
refl 2469
law 2540
subst 2518 2467 2422 2539 2541
subst 2473 2474 2424 2516 2542
* 2418 1
+ 70 2486
= 2544 2545
* 130 1
+ 2532 59
= 2547 2548
all 2549
spec 80 5 404
spec 2550 268 2551
spec 2546 870 2552
subst 2421 2469 2424 2543 2553
subst 2421 2424 2411 2466 2554
* 2416 108
* 2418 1893
= 2557 2544
refl 2556
law 2559
subst 2558 108 870 1898 2560
* 1 1893
= 2413 2562
+ 403 1
+ 1 403
= 2564 2565
spec 15 268 404
spec 2566 5 2567
refl 2412
law 2569
subst 2563 2389 2416 2568 2570
subst 2415 2556 2417 2561 2571
subst 2415 2417 2411 2555 2572
subst 2414 2412 2411 2573 2570
+ 2407 2378
+ 64 2575
+ 2408 2576
+ 2427 2384
+ 2425 2578
+ 2428 2579
= 2580 1
+ 2408 2575
+ 64 2582
+ 2428 2578
+ 2425 2584
= 2585 2436
= 2584 1
+ 2408 2378
+ 2407 2588
+ 2428 2384
+ 2427 2590
= 2591 2438
+ 2428 1
+ 1 2428
= 2593 2594
spec 15 2408 404
spec 2595 2378 2596
refl 2589
law 2598
subst 2592 2588 2409 2597 2599
+ 2428 2438
+ 2427 2593
= 2601 2602
* 268 353
+ 2604 8
+ 2604 1
+ 5 2606
= 2605 2607
all 2608
spec 34 2408 404
spec 2609 2407 2610
spec 2603 2378 2611
subst 2587 2589 2410 2600 2612
refl 2583
law 2614
subst 2586 2582 2410 2613 2615
+ 2428 2436
+ 2425 2593
= 2617 2618
spec 2609 64 2610
spec 2619 2575 2620
subst 2581 2583 2411 2616 2621
* 2389 1
+ 2378 2623
+ 2408 2624
+ 2428 2397
= 2626 2593
= 2397 1
+ 64 2407
+ 2378 2629
+ 2425 2427
+ 2384 2631
= 2632 1
+ 2378 2407
+ 64 2634
+ 2384 2427
+ 2425 2636
= 2637 2436
= 2440 2522
spec 15 2378 404
spec 2639 2407 2640
refl 2635
law 2642
subst 2638 2634 2575 2641 2643
+ 2384 2436
= 2645 2455
spec 2447 64 2448
spec 2646 2407 2647
subst 2633 2635 2576 2644 2648
= 2397 2440
= 2396 1
* 2416 1
* 2418 5
= 2653 1
+ 59 2478
+ 69 2480
= 2656 1
+ 64 2478
+ 2425 2480
= 2659 2436
refl 2658
law 2661
subst 2660 2478 2407 2496 2662
+ 1 2480
= 2656 2664
refl 2655
law 2666
subst 2665 59 64 2527 2667
subst 2657 2658 2629 2663 2668
spec 2546 1 2552
subst 2654 2655 2629 2669 2670
= 2396 64
refl 2623
law 2673
subst 2672 2389 2416 2568 2674
subst 2651 2652 2629 2671 2675
refl 2624
law 2677
subst 2650 2623 2629 2676 2678
subst 2628 2630 2576 2649 2679
refl 2625
law 2681
subst 2627 2624 2576 2680 2682
+ 1 2397
= 2398 2684
+ 2366 2624
refl 2686
law 2687
subst 2685 2366 2408 2490 2688
subst 2406 2625 2577 2683 2689
subst 2406 2577 2411 2622 2690
subst 2406 2411 2412 2574 2691
subst 2400 108 17 2405 2692
subst 2388 2389 122 2395 2693
mp 2382 2383 2694
intro 2695
mp 2377 404 2696
intro 2697
gen 2698
mp 111 404 2699
intro 2700
dne 2701
mp 2371 404 2702
intro 2703
gen 2704
mp 126 404 2705
intro 2706
dne 2707
intro 2708
intro 2709
gen 2710
gen 2711
gen 2712
gen 2713
mp 153 2365 2714
intro 2715
+ 268 107
+ 2717 1
= 2718 128
imp 2719 89
all 2720
imp 2721 89
+ 403 122
+ 2723 1
= 2724 2717
imp 2725 89
all 2726
imp 2727 89
+ 2717 8
= 2729 128
spec 2726 8 404
+ 2723 18
= 2732 870
+ 2390 1
= 2732 2734
= 2732 1
+ 107 268
+ 5 2737
+ 1 2738
+ 2389 108
+ 2390 1893
= 1 2741
= 2741 1
+ 2416 870
+ 2418 2419
= 2745 1
+ 1 2737
+ 5 2747
spec 2228 1 2229
spec 32 2737 2749
+ 268 870
+ 5 2751
+ 403 2419
+ 17 2753
= 2754 25
= 2753 1
+ 1 2717
+ 5 2723
= 2758 8
spec 2566 107 2567
refl 2757
law 2761
subst 2759 2717 2737 2760 2762
+ 403 8
+ 5 2564
= 2764 2765
+ 353 8
+ 353 1
+ 5 2768
= 2767 2769
all 2770
spec 34 268 404
spec 2771 1 2772
spec 2766 107 2773
subst 2756 2757 2747 2763 2774
refl 2752
law 2776
subst 2755 2751 2747 2775 2777
+ 2418 1
+ 17 2564
= 2779 2780
+ 130 1
= 2782 2225
all 2783
spec 23 5 404
spec 2784 268 2785
spec 2781 870 2786
subst 2746 2752 2748 2778 2787
subst 2746 2748 2739 2750 2788
+ 2416 108
+ 2418 1893
= 2791 2779
refl 2790
law 2793
subst 2792 108 870 1898 2794
+ 1 1893
= 2741 2796
refl 2740
law 2798
subst 2797 2389 2416 2568 2799
subst 2743 2790 2744 2795 2800
subst 2743 2744 2739 2789 2801
subst 2742 2740 2739 2802 2799
+ 2737 13
+ 122 403
+ 5 17
+ 2805 2806
= 2807 1
+ 1 2416
+ 107 2809
+ 5 2418
+ 122 2811
= 2812 1
+ 107 2416
+ 1 2814
+ 122 2418
+ 5 2816
= 2817 8
+ 122 25
+ 17 123
= 2819 2820
spec 1909 5 1910
spec 2821 268 2822
refl 2815
law 2824
subst 2818 2814 2738 2823 2825
+ 122 8
+ 5 123
= 2827 2828
spec 1909 1 1910
spec 2829 2416 2830
subst 2813 2815 2739 2826 2831
+ 268 13
+ 107 2833
+ 403 2806
+ 122 2835
= 2836 123
= 2835 1
+ 1 2389
+ 5 2390
= 2840 8
refl 2839
law 2842
subst 2841 2389 2416 2568 2843
spec 2766 5 2773
subst 2838 2839 2809 2844 2845
refl 2834
law 2847
subst 2837 2833 2809 2846 2848
+ 2805 1
+ 122 2564
= 2850 2851
+ 2389 1
= 2853 1905
all 2854
spec 23 107 404
spec 2855 268 2856
spec 2852 13 2857
subst 2808 2834 2810 2849 2858
subst 2808 2810 2739 2832 2859
+ 2737 8
+ 2805 18
= 2862 2850
refl 2861
law 2864
subst 2863 8 13 2188 2865
+ 1 18
= 2732 2867
refl 2729
law 2869
subst 2868 2717 2737 2760 2870
subst 2736 2861 2804 2866 2871
subst 2736 2804 2739 2860 2872
subst 2736 2739 2740 2803 2873
subst 2735 108 17 2405 2874
subst 2733 2389 122 2395 2875
mp 2730 2731 2876
intro 2877
mp 2728 404 2878
intro 2879
gen 2880
mp 111 404 2881
intro 2882
dne 2883
mp 2722 404 2884
intro 2885
gen 2886
mp 126 404 2887
intro 2888
dne 2889
intro 2890
intro 2891
gen 2892
gen 2893
gen 2894
gen 2895
mp 140 2716 2896
intro 2897
= 123 17
imp 2899 89
all 2900
imp 2901 89
= 1906 107
imp 2903 89
all 2904
imp 2905 89
= 2827 17
spec 2904 8 404
+ 268 18
= 2909 1
= 2909 13
= 1 122
+ 268 17
= 1 2913
refl 1893
law 2915
subst 2914 1893 107 404 2916
refl 107
law 2918
subst 2912 107 1893 2917 2919
+ 1 2419
+ 1893 1
+ 2913 5
= 1 2923
= 2923 1
+ 2419 1
+ 17 268
+ 2927 5
= 2928 1
+ 5 869
spec 32 122 2749
+ 17 2389
= 2932 25
= 1906 874
spec 15 122 404
spec 2934 1 2935
refl 2828
law 2937
subst 2933 123 869 2936 2938
+ 2927 1
+ 17 1906
= 2940 2941
spec 2784 122 2785
spec 2942 1 2943
subst 2929 2828 2930 2939 2944
subst 2929 2930 2921 2931 2945
= 2923 13
spec 2934 5 2935
refl 2922
law 2949
subst 2947 1893 2419 2948 2950
subst 2925 2926 2921 2946 2951
subst 2924 2922 2921 2952 2950
+ 122 13
+ 268 2806
= 2955 1
+ 5 2913
= 2957 8
refl 2796
law 2959
subst 2958 1893 2419 2948 2960
all 2766
spec 34 122 404
spec 2962 1 2963
spec 1908 5 2964
subst 2956 2796 2921 2961 2965
= 2909 1906
refl 2827
law 2968
subst 2967 8 13 2188 2969
subst 2910 2954 2921 2966 2970
subst 2910 2921 2922 2953 2971
subst 2911 1893 107 2920 2972
subst 2910 108 17 2405 2973
mp 2907 2908 2974
intro 2975
mp 2906 404 2976
intro 2977
gen 2978
mp 111 404 2979
intro 2980
dne 2981
mp 2902 404 2982
intro 2983
gen 2984
mp 111 404 2985
intro 2986
dne 2987
intro 2988
intro 2989
gen 2990
gen 2991
gen 2992
mp 121 2898 2993
intro 2994
= 1924 1
spec 101 0 404
= 2004 1
subst 2998 5 1 404 2174
mp 2996 2997 2999
intro 3000
intro 3001
gen 3002
gen 3003
mp 106 2995 3004
intro 3005
spec 95 1 404
spec 3 1 404
mp 3 3007 3008
intro 3009
gen 3010
mp 98 3006 3011
intro 3012
= 1922 1
spec 90 0 404
mp 3014 3015 1928
intro 3016
gen 3017
mp 93 3013 3018
intro 3019
* 69 171
* 5 171
* 17 3022
= 3021 3023
imp 84 3024
all 3025
* 59 0
* 1 0
* 5 3028
= 3027 3029
ind 84
* 69 0
= 3032 1
= 0 1
* 5 0
* 17 0
= 3036 70
= 1 3035
mul0 1
law 3039
refl 3028
law 3041
subst 3038 3028 0 3040 3042
refl 3035
law 3044
subst 3037 0 3028 3043 3045
= 1 3036
mul0 5
law 3048
subst 3047 3035 0 3049 3045
subst 3034 3035 3029 3046 3050
mul0 59
law 3052
subst 3033 0 3029 3051 3053
mp 3030 3031 3054
* 107 17
* 3056 6
= 3057 1
+ 82 69
* 3056 5
+ 3060 3056
= 3061 1
+ 83 69
* 107 69
+ 3064 3056
= 3065 1
+ 59 5
* 17 3067
+ 69 17
* 107 3069
= 3070 2532
* 17 6
= 1 3072
mulS 5 1
law 3074
refl 3022
law 3076
subst 3073 3022 3067 3075 3077
refl 3068
law 3079
subst 3071 3067 3022 3078 3080
= 1 3070
+ 69 1
* 107 3083
+ 3064 2532
= 3084 3085
* 122 8
* 122 5
+ 3088 2379
= 3087 3089
all 3090
spec 74 17 404
spec 3091 59 3092
spec 3086 5 3093
subst 3082 3068 3063 3094 3080
subst 3066 3068 3023 3081 3095
+ 1 3056
= 3061 3097
refl 3059
law 3099
subst 3098 82 83 404 3100
subst 3062 3063 3023 3096 3101
mulS 69 1
law 3103
subst 3058 3059 3023 3102 3104
intro 3105
gen 3106
mp 3026 3055 3107
gen 3108
gen 3109
mp 87 3020 3110
intro 3111
+ 107 17
* 3113 5
= 3114 1
* 1 18
* 5 3113
= 3117 1
+ 2524 64
+ 2378 2425
= 3120 1
+ 70 64
+ 143 2425
+ 143 1
= 3123 3124
spec 66 1 404
spec 65 5 3126
refl 3122
law 3128
subst 3125 64 59 3127 3129
+ 1 2425
= 3120 3131
spec 65 17 3126
refl 3119
law 3134
subst 3132 2524 70 3133 3135
subst 3121 3122 77 3130 3136
* 5 108
+ 2378 59
= 3138 3139
spec 74 1 404
spec 73 17 3141
spec 3140 5 3142
subst 3118 3119 77 3137 3143
* 3113 1
* 1 3113
= 3145 3146
spec 66 18 404
spec 3147 1 3148
subst 3115 3116 77 3144 3149
gen 3150
gen 3151
gen 3152
mp 81 3112 3153
intro 3154
* 17 2154
* 17 171
+ 69 3157
= 3156 3158
imp 72 3159
all 3160
* 5 1922
+ 59 3035
= 3162 3163
ind 72
* 17 1924
= 3166 1
= 69 1
+ 59 0
+ 69 0
= 3170 3083
refl 3169
law 3172
subst 3171 0 3035 3050 3173
= 1 3170
add0 59
law 3176
subst 3175 3169 59 3177 3173
subst 3168 3169 3163 3174 3178
= 3166 70
refl 3162
law 3181
subst 3180 1922 1 1928 3182
subst 3167 59 3163 3179 3183
mp 3164 3165 3184
* 107 2168
= 3186 1
* 17 9
s 18
* 107 3189
= 3190 1
+ 68 17
* 107 18
+ 3193 107
= 3194 1
+ 71 17
+ 3056 143
+ 3197 107
= 3198 1
+ 70 17
+ 69 3200
+ 143 107
+ 3056 3202
+ 3056 1
= 3203 3204
* 107 6
= 1 3206
mulS 17 1
law 3208
refl 3157
law 3210
subst 3207 3157 3200 3209 3211
refl 3201
law 3213
subst 3205 3200 3157 3212 3214
+ 3197 1
+ 3056 3124
= 3216 3217
* 122 107
+ 3219 5
+ 3220 1
+ 3219 8
= 3221 3222
all 3223
spec 23 69 404
spec 3224 70 3225
spec 3218 17 3226
subst 3199 3201 3158 3215 3227
= 3194 870
refl 3192
law 3230
subst 3229 68 71 404 3231
subst 3195 3196 3158 3228 3232
mulS 17 8
law 3234
subst 3191 3192 3158 3233 3235
= 3186 2532
addS 5 1
law 3238
refl 3156
law 3240
subst 3237 2154 9 3239 3241
subst 3187 3188 3158 3236 3242
intro 3243
gen 3244
mp 3161 3185 3245
gen 3246
gen 3247
mp 75 3155 3248
intro 3249
= 3022 1480
imp 65 3251
all 3252
= 3028 48
ind 65
= 3035 1
* 0 5
= 1 3257
spec 49 1 404
refl 48
law 3260
subst 3258 48 0 3259 3261
subst 3256 0 48 3262 3040
mp 3254 3255 3263
= 3072 1
= 3069 1
+ 64 5
* 6 17
= 1 3268
spec 62 1 404
spec 61 5 3270
refl 1480
law 3272
subst 3269 1480 3267 3271 3273
= 3069 42
refl 3067
law 3276
subst 3275 59 64 404 3277
subst 3266 3267 1480 3274 3278
subst 3265 3067 1480 3279 3075
intro 3280
gen 3281
mp 3253 3264 3282
gen 3283
mp 67 3250 3284
intro 3285
* 6 171
+ 3022 171
= 3287 3288
imp 61 3289
all 3290
+ 3028 0
= 1621 3292
ind 61
= 1625 1
+ 3035 0
= 1 3296
add0 3028
law 3298
refl 3292
law 3300
subst 3297 3292 3028 3299 3301
subst 3034 3028 3292 3302 3043
subst 3295 0 3292 3303 1629
mp 3293 3294 3304
* 154 6
= 3306 1
* 154 5
+ 3308 154
= 3309 1
+ 60 6
+ 69 5
+ 3312 154
= 3313 1
+ 60 5
s 3315
+ 3312 17
s 3317
= 3318 1
+ 3067 1
s 3320
+ 3069 5
s 3322
= 3323 1
+ 3067 171
+ 3069 6
= 3326 2156
refl 3325
law 3328
subst 3327 3067 3022 3078 3329
= 1 3326
addS 3067 1
law 3332
subst 3331 3325 3321 3333 3329
subst 3324 3325 3288 3330 3334
= 3318 171
+ 3312 1
+ 3083 5
= 3337 3338
+ 3056 5
+ 3340 1
+ 3204 5
= 3341 3342
all 3343
spec 29 59 404
spec 3344 1 3345
spec 3339 5 3346
refl 3316
law 3348
subst 3336 3315 3320 3347 3349
subst 3319 3321 3288 3335 3350
addS 60 5
law 3352
subst 3314 3316 3288 3351 3353
= 3309 2160
subst 3355 58 60 404 1770
subst 3310 3311 3288 3354 3356
mulS 6 1
law 3358
subst 3307 1768 3288 3357 3359
intro 3360
gen 3361
mp 3291 3305 3362
gen 3363
mp 63 3286 3364
intro 3365
* 51 171
= 3367 171
imp 56 3368
all 3369
* 51 0
= 3371 0
ind 56
mul0 51
law 3374
mp 3372 3373 3375
* 51 6
= 3377 1
+ 55 51
* 51 5
+ 3380 51
= 3381 1
+ 55 0
s 3383
+ 3380 0
s 3385
= 3386 1
s 55
s 3380
= 3389 171
refl 3388
law 3391
subst 3390 55 1 404 3392
= 3386 171
add0 55
law 3395
refl 3384
law 3397
subst 3394 3383 55 3396 3398
subst 3387 3388 171 3393 3399
addS 55 0
law 3401
subst 3382 3384 171 3400 3402
mulS 51 1
law 3404
subst 3378 3379 171 3403 3405
intro 3406
gen 3407
mp 3370 3376 3408
mp 57 3366 3409
intro 3410
* 5 51
= 3412 1
+ 3028 1
+ 3035 5
= 3415 1
= 3415 13
refl 3414
law 3418
subst 3417 3028 0 3040 3419
subst 3416 2 1 3008 3420
mulS 1 0
law 3422
subst 3413 3414 1 3421 3423
gen 3424
mp 54 3411 3425
intro 3426
* 0 171
= 3428 0
imp 49 3429
all 3430
* 0 0
= 3432 0
ind 49
mul0 0
law 3435
mp 3433 3434 3436
* 0 6
= 3438 1
+ 48 0
+ 3257 0
= 3441 1
add0 48
law 3443
subst 3442 48 0 404 3444
mulS 0 1
law 3446
subst 3439 3440 0 3445 3447
intro 3448
gen 3449
mp 3431 3437 3450
mp 50 3427 3451
intro 3452
= 108 25
imp 3454 866
= 123 8
= 122 5
imp 3456 3457
all 3458
spec 40 17 404
spec 3459 5 3460
spec 3455 1 3461
= 130 1
= 2271 1
spec 14 5 1917
subst 3464 13 8 3465 404
subst 3463 42 8 3466 2314
mp 36 3462 3467
intro 3468
gen 3469
gen 3470
gen 3471
mp 47 3453 3472
intro 3473
+ 17 171
= 3475 2154
imp 3476 37
imp 38 3477
all 3478
= 1924 1922
imp 3480 99
ind 38
subst 2998 1922 1 1928 404
subst 692 1924 1 3483 2177
intro 3484
mp 3481 3482 3485
= 2266 9
inj 25 8
law 3488
+ 107 6
= 3490 1
subst 3491 2154 9 3239 404
= 1 3490
addS 17 1
law 3494
refl 3475
law 3496
subst 3493 3475 2266 3495 3497
subst 2269 3475 9 3492 3498
mp 3487 3489 3499
mp 36 404 3500
intro 3501
intro 3502
gen 3503
mp 3479 3486 3504
gen 3505
gen 3506
mp 41 3474 3507
intro 3508
+ 107 18
= 3510 1
+ 3113 5
= 3512 1
+ 2806 1
+ 17 107
+ 3515 1
+ 17 108
= 3516 3517
spec 2784 17 2785
spec 3518 1 3519
= 3512 13
spec 2282 5 2283
refl 19
law 3523
subst 3521 18 2806 3522 3524
subst 3513 3514 31 3520 3525
= 1 3512
+ 3113 1
+ 107 25
= 3528 3529
= 2922 2827
all 3531
spec 23 17 404
spec 3532 5 3533
spec 3530 1 3534
subst 3527 19 20 3535 3524
subst 3511 19 31 3526 3536
gen 3537
gen 3538
gen 3539
mp 35 3509 3540
intro 3541
+ 17 13
+ 130 17
= 1 3544
spec 3532 1 3533
spec 2783 5 3546
refl 26
law 3548
subst 3545 26 3543 3547 3549
= 3510 108
refl 20
law 3552
subst 3551 8 13 2188 3553
subst 3511 3543 26 3550 3554
subst 3513 20 26 3555 3535
gen 3556
gen 3557
gen 3558
mp 30 3542 3559
intro 3560
+ 18 171
+ 17 2154
= 3562 3563
imp 21 3564
all 3565
+ 8 0
+ 5 1922
= 3567 3568
ind 21
+ 18 0
= 3571 1
= 18 25
= 1 1924
refl 1922
law 3575
subst 3574 1922 1 1928 3576
refl 8
law 3578
subst 3573 1 1922 3577 3579
add0 8
law 3581
subst 3572 8 3568 3580 3582
mp 3569 3570 3583
+ 3113 6
= 3585 1
s 19
s 3512
= 3588 1
s 20
s 3510
= 3591 1
+ 17 9
+ 107 3189
= 3594 108
= 1 2168
subst 3596 2154 9 3239 2235
refl 3593
law 3598
subst 3595 9 2154 3597 3599
= 1 3594
addS 17 8
law 3602
subst 3601 3593 3590 3603 3599
subst 3592 3593 3563 3600 3604
= 3588 171
refl 3587
law 3607
subst 3606 19 20 404 3608
subst 3589 3590 3563 3605 3609
addS 18 1
law 3611
subst 3586 3587 3563 3610 3612
intro 3613
gen 3614
mp 3566 3584 3615
gen 3616
gen 3617
mp 24 3561 3618
intro 3619
+ 171 5
= 2154 3621
imp 14 3622
all 3623
= 1922 2
ind 14
+ 0 5
= 1 3627
refl 2
law 3629
subst 3628 2 1 3008 3630
subst 2996 1 2 3631 1928
mp 3625 3626 3632
= 3189 1
s 13
+ 6 17
= 1 3636
spec 11 1 404
spec 10 5 3638
refl 3621
law 3640
subst 3637 3621 3635 3639 3641
= 3189 171
refl 9
law 3644
subst 3643 8 13 404 3645
subst 3634 3635 3621 3642 3646
subst 2169 9 3621 3647 3239
intro 3648
gen 3649
mp 3624 3633 3650
gen 3651
mp 16 3620 3652
intro 3653
+ 6 171
s 2154
= 3655 3656
imp 10 3657
all 3658
+ 171 0
= 3660 1923
ind 10
+ 6 0
= 3663 1
subst 2118 1 1922 3577 2143
add0 171
law 3666
subst 3664 171 1923 3665 3667
mp 3661 3662 3668
+ 154 6
= 3670 1
s 7
s 2170
= 3673 1
s 9
s 3189
= 3676 171
refl 3675
law 3678
subst 3677 9 2154 3597 3679
= 3673 171
refl 3672
law 3682
subst 3681 7 9 404 3683
subst 3674 3675 3656 3680 3684
addS 6 1
law 3686
subst 3671 3672 3656 3685 3687
intro 3688
gen 3689
mp 3659 3669 3690
gen 3691
mp 12 3654 3692
intro 3693
+ 0 171
= 3695 171
imp 3 3696
all 3697
+ 0 0
= 3699 0
ind 3
add0 0
law 3702
mp 3700 3701 3703
+ 0 6
= 3705 1
s 2
s 3627
= 3708 171
refl 3707
law 3710
subst 3709 2 1 404 3711
addS 0 1
law 3713
subst 3706 3707 171 3712 3714
intro 3715
gen 3716
mp 3698 3704 3717
mp 4 3694 3718"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 3 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False))))) → (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))))))) → ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n4)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))))))))))))) :=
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
