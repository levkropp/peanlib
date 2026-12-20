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
v n3
s 4
v n4
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n5
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
v n1
s 24
+ 25 2
= 26 8
imp 27 10
all 28
imp 29 10
+ 15 24
= 14 31
imp 32 10
all 33
imp 34 10
imp 35 10
imp 30 36
imp 37 10
= 24 2
imp 38 39
imp 23 40
all 41
all 42
all 43
all 44
all 45"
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
= 7 17
imp 199 89
all 200
imp 201 89
imp 178 202
all 203
all 204
s 122
+ 206 1
v n5
s 208
= 207 209
imp 210 89
all 211
imp 212 89
* 206 5
+ 214 107
= 215 208
* 206 1
+ 217 17
= 218 208
imp 219 182
imp 216 220
imp 213 221
all 222
all 223
all 224
all 225
all 226
all 227
s 107
= 155 229
imp 230 89
all 231
imp 232 89
* 229 1
+ 234 17
= 235 122
imp 236 89
all 237
imp 238 89
imp 239 89
imp 233 240
imp 241 89
= 7 229
imp 243 89
all 244
imp 245 89
+ 234 5
= 247 122
imp 248 89
all 249
imp 250 89
imp 251 89
imp 246 252
imp 253 89
imp 254 99
imp 242 255
all 256
all 257
all 258
all 259
* 154 107
s 261
= 7 262
imp 263 89
all 264
imp 265 89
* 1 262
+ 267 5
= 122 268
imp 269 89
all 270
imp 271 89
imp 272 89
imp 266 273
imp 274 89
* 262 1
+ 276 5
= 277 122
imp 278 89
all 279
imp 280 89
imp 281 89
imp 266 282
imp 283 89
imp 275 284
all 285
all 286
all 287
all 288
* 229 122
s 290
= 155 291
imp 292 89
all 293
imp 294 89
* 1 291
+ 296 17
= 208 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
= 7 291
imp 305 89
all 306
imp 307 89
+ 296 5
= 208 309
imp 310 89
all 311
imp 312 89
imp 313 89
imp 308 314
imp 315 89
imp 316 99
imp 304 317
all 318
all 319
all 320
all 321
all 322
+ 229 1
* 206 208
s 325
= 324 326
imp 327 89
all 328
imp 329 89
v n6
* 1 326
+ 332 107
= 331 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 330 338
imp 339 89
= 7 326
imp 341 89
all 342
imp 343 89
+ 332 5
= 331 345
imp 346 89
all 347
imp 348 89
imp 349 89
imp 344 350
imp 351 89
= 17 1
imp 352 353
imp 340 354
* 209 331
s 356
= 155 357
imp 358 89
all 359
imp 360 89
v n7
* 1 357
+ 363 17
= 362 364
imp 365 89
all 366
imp 367 89
imp 368 89
imp 361 369
imp 370 89
= 7 357
imp 372 89
all 373
imp 374 89
+ 363 5
= 362 376
imp 377 89
all 378
imp 379 89
imp 380 89
imp 375 381
imp 382 89
imp 383 99
imp 371 384
all 385
* 229 362
s 387
= 155 388
imp 389 89
all 390
imp 391 89
v n8
* 1 388
+ 394 17
= 393 395
imp 396 89
all 397
imp 398 89
imp 399 89
imp 392 400
imp 401 89
= 7 388
imp 403 89
all 404
imp 405 89
+ 394 5
= 393 407
imp 408 89
all 409
imp 410 89
imp 411 89
imp 406 412
imp 413 89
imp 414 99
imp 402 415
all 416
all 417
v n9
= 419 297
imp 420 89
all 421
imp 422 89
imp 423 89
imp 295 424
imp 425 89
= 419 309
imp 427 89
all 428
imp 429 89
imp 430 89
imp 308 431
imp 432 89
imp 433 99
imp 426 434
all 435
all 436
all 437
hyp
spec 322 122 439
spec 438 107 440
spec 418 17 441
spec 386 5 442
spec 355 1 443
mp 304 444 439
mp 316 445 439
intro 446
intro 447
gen 448
gen 449
gen 450
gen 451
gen 452
intro 453
* 291 1
+ 455 5
= 456 208
imp 457 89
all 458
imp 459 89
imp 460 89
imp 308 461
imp 462 89
+ 455 17
= 464 208
imp 465 89
all 466
imp 467 89
imp 468 89
imp 295 469
imp 470 89
* 326 1
+ 472 107
= 473 331
imp 474 89
all 475
imp 476 89
imp 477 89
imp 330 478
imp 479 89
+ 472 5
= 481 331
imp 482 89
all 483
imp 484 89
imp 485 89
imp 344 486
imp 487 89
imp 488 353
imp 480 489
* 357 1
+ 491 17
= 492 362
imp 493 89
all 494
imp 495 89
imp 496 89
imp 361 497
imp 498 89
+ 491 5
= 500 362
imp 501 89
all 502
imp 503 89
imp 504 89
imp 375 505
imp 506 89
imp 507 99
imp 499 508
all 509
= 235 393
imp 511 89
all 512
imp 513 89
imp 514 89
imp 233 515
imp 516 89
= 247 393
imp 518 89
all 519
imp 520 89
imp 521 89
imp 246 522
imp 523 89
imp 524 99
imp 517 525
all 526
all 527
spec 259 122 439
spec 528 261 529
spec 510 5 530
spec 490 1 531
imp 352 488
* 154 331
s 534
= 7 535
imp 536 89
all 537
imp 538 89
* 1 535
+ 540 5
= 362 541
imp 542 89
all 543
imp 544 89
imp 545 89
imp 539 546
imp 547 89
* 535 1
+ 549 5
= 550 362
imp 551 89
all 552
imp 553 89
imp 554 89
imp 539 555
imp 556 89
imp 548 557
all 558
= 393 268
imp 560 89
all 561
imp 562 89
imp 563 89
imp 266 564
imp 565 89
= 277 393
imp 567 89
all 568
imp 569 89
imp 570 89
imp 266 571
imp 572 89
imp 566 573
all 574
all 575
spec 288 122 439
spec 576 107 577
spec 559 17 578
spec 533 5 579
mp 304 580 439
mp 471 532 581
spec 533 1 579
mp 316 583 439
mp 463 582 584
intro 585
intro 586
gen 587
gen 588
gen 589
gen 590
gen 591
mp 323 454 592
intro 593
mp 266 439 439
intro 595
intro 596
mp 274 439 597
intro 598
dne 599
mp 266 439 600
mp 272 439 439
intro 602
intro 603
mp 274 439 604
intro 605
dne 606
spec 466 1 439
* 291 5
+ 609 17
= 610 1
= 1 208
refl 122
law 613
subst 612 122 268 439 614
= 610 42
= 455 296
spec 66 262 439
spec 617 1 618
refl 277
law 620
subst 616 276 267 619 621
subst 611 268 122 615 622
mp 278 608 623
intro 624
mp 468 439 625
intro 626
gen 627
mp 271 607 628
intro 629
dne 630
mp 281 601 631
intro 632
intro 633
gen 634
gen 635
gen 636
gen 637
mp 289 594 638
intro 639
imp 219 89
all 641
= 107 17
+ 214 17
= 215 644
+ 1 122
+ 1 107
= 646 647
= 122 107
imp 648 649
+ 1 208
= 651 13
= 208 5
imp 652 653
all 654
spec 46 107 439
spec 655 17 656
spec 650 214 657
* 209 17
+ 659 122
= 660 1
= 331 1
* 209 1
+ 663 107
+ 659 107
= 664 665
= 1 5
= 1 17
= 8 107
imp 669 89
all 670
imp 671 89
imp 672 353
imp 116 673
spec 197 5 439
spec 674 1 675
= 324 209
imp 677 89
all 678
imp 679 89
s 331
= 207 681
imp 682 89
all 683
imp 684 89
* 209 5
+ 686 107
= 687 331
+ 663 122
= 689 331
imp 690 182
imp 688 691
imp 685 692
+ 209 1
s 362
= 694 695
imp 696 89
all 697
imp 698 89
* 681 5
+ 700 122
= 701 362
* 681 1
+ 703 208
= 704 362
imp 705 182
imp 702 706
imp 699 707
all 708
+ 681 1
s 393
= 710 711
imp 712 89
all 713
imp 714 89
* 695 5
+ 716 208
= 717 393
* 695 1
+ 719 17
= 720 393
imp 721 182
imp 718 722
imp 715 723
all 724
all 725
s 419
= 207 727
imp 728 89
all 729
imp 730 89
* 711 5
+ 732 107
= 733 419
* 711 1
+ 735 17
= 736 419
imp 737 182
imp 734 738
imp 731 739
all 740
all 741
all 742
v n10
= 215 744
= 218 744
imp 746 182
imp 745 747
imp 213 748
all 749
all 750
all 751
all 752
spec 227 208 439
spec 753 122 754
spec 743 17 755
spec 726 107 756
spec 709 1 757
spec 693 5 758
mp 680 759 439
mp 219 760 439
mp 216 761 439
mp 103 676 762
= 694 681
imp 764 89
all 765
imp 766 89
= 660 331
= 664 331
imp 769 672
imp 768 770
imp 767 771
= 710 695
imp 773 89
all 774
imp 775 89
+ 700 208
= 777 362
+ 703 122
= 779 362
imp 780 182
imp 778 781
imp 776 782
all 783
+ 695 1
= 785 711
imp 786 89
all 787
imp 788 89
+ 716 331
= 790 393
imp 791 722
imp 789 792
all 793
all 794
spec 743 107 755
spec 795 17 796
spec 784 5 797
spec 772 1 798
mp 213 799 439
mp 216 800 439
mp 219 801 439
mp 182 763 802
refl 5
law 804
subst 668 5 1 803 805
refl 1
law 807
subst 667 1 5 806 808
refl 644
law 810
subst 666 5 1 809 811
= 1 687
refl 218
law 814
subst 813 218 208 439 815
subst 662 218 644 812 816
subst 661 208 644 817 439
mp 645 658 818
mp 643 439 819
intro 820
gen 821
mp 642 439 822
intro 823
dne 824
mp 37 439 825
intro 826
gen 827
mp 238 439 828
intro 829
dne 830
intro 831
mp 251 439 439
intro 833
intro 834
mp 253 439 835
intro 836
dne 837
mp 251 832 838
intro 839
mp 246 439 439
intro 841
intro 842
mp 253 439 843
intro 844
dne 845
mp 246 840 846
intro 847
mp 254 848 439
intro 849
mp 239 439 439
intro 851
intro 852
mp 241 439 853
intro 854
dne 855
mp 239 850 856
intro 857
mp 233 439 439
intro 859
intro 860
mp 241 439 861
intro 862
dne 863
mp 233 858 864
intro 865
mp 242 866 439
intro 867
intro 868
gen 869
gen 870
gen 871
gen 872
mp 260 640 873
intro 874
s 660
+ 876 1
= 877 660
imp 878 89
all 879
imp 880 89
spec 167 215 439
+ 687 1
= 883 660
imp 884 89
all 885
imp 886 89
= 877 687
imp 888 89
all 889
imp 890 89
* 681 107
+ 892 208
s 893
+ 894 1
* 681 17
+ 896 122
= 895 897
imp 898 89
all 899
imp 900 89
+ 897 1
= 902 5
imp 903 89
all 904
imp 905 89
= 895 5
imp 907 89
all 908
imp 909 89
imp 906 910
imp 901 911
* 695 122
+ 913 331
s 914
+ 915 1
= 916 17
imp 917 89
all 918
imp 919 89
= 916 5
imp 921 89
all 922
imp 923 89
imp 103 924
imp 920 925
all 926
s 215
spec 120 928 439
spec 927 218 929
spec 912 215 930
+ 659 209
+ 932 1
= 933 687
imp 934 89
all 935
imp 936 89
= 877 932
imp 938 89
all 939
imp 940 89
+ 892 681
= 895 942
imp 943 89
all 944
imp 945 89
+ 942 1
= 947 5
imp 948 89
all 949
imp 950 89
imp 951 910
imp 946 952
+ 214 206
spec 927 954 929
spec 953 218 955
+ 659 206
+ 957 1
= 958 932
imp 959 89
all 960
imp 961 89
= 877 957
imp 963 89
all 964
imp 965 89
+ 892 209
= 895 967
imp 968 89
all 969
imp 970 89
+ 967 1
= 972 5
imp 973 89
all 974
imp 975 89
imp 976 910
imp 971 977
+ 214 229
spec 927 979 929
spec 978 954 980
= 928 979
= 876 1
imp 983 910
spec 105 928 439
spec 984 979 985
= 1 957
addS 214 107
law 988
refl 979
law 990
subst 987 979 928 989 991
mp 982 986 992
mp 966 981 993
+ 659 1
= 995 659
imp 996 89
all 997
imp 998 89
+ 892 1
= 1000 892
imp 1001 89
all 1002
imp 1003 89
= 694 5
imp 1005 89
all 1006
imp 1007 89
+ 892 5
= 972 1009
imp 1010 89
all 1011
imp 1012 89
imp 1008 1013
imp 1004 1014
+ 913 1
= 1016 913
imp 1017 89
all 1018
imp 1019 89
+ 913 17
+ 1021 1
+ 913 5
= 1022 1023
imp 1024 89
all 1025
imp 1026 89
imp 103 1027
imp 1020 1028
all 1029
* 711 208
+ 1031 1
= 1032 107
imp 1033 89
all 1034
imp 1035 89
+ 1031 17
+ 1037 1
= 1038 130
imp 1039 89
all 1040
imp 1041 89
imp 103 1042
imp 1036 1043
all 1044
all 1045
spec 139 214 439
spec 1046 214 1047
spec 1030 229 1048
spec 1015 206 1049
spec 92 214 439
mp 999 1050 1051
mp 213 1052 439
mp 962 994 1053
mp 941 956 1054
+ 686 1
= 1056 687
imp 1057 89
all 1058
imp 1059 89
= 933 686
imp 1061 89
all 1062
imp 1063 89
= 947 896
imp 1065 89
all 1066
imp 1067 89
+ 896 1
= 1069 5
imp 1070 89
all 1071
imp 1072 89
imp 1073 951
imp 1068 1074
+ 913 695
+ 1076 1
= 1077 17
imp 1078 89
all 1079
imp 1080 89
= 1077 5
imp 1082 89
all 1083
imp 1084 89
imp 103 1085
imp 1081 1086
all 1087
spec 120 954 439
spec 1088 217 1089
spec 1075 218 1090
* 209 154
+ 1092 1
= 1093 686
imp 1094 89
all 1095
imp 1096 89
= 933 1092
imp 1098 89
all 1099
imp 1100 89
* 681 229
= 947 1102
imp 1103 89
all 1104
imp 1105 89
+ 1102 1
= 1107 5
imp 1108 89
all 1109
imp 1110 89
imp 1111 951
imp 1106 1112
* 206 6
spec 1088 1114 1089
spec 1113 217 1115
= 954 1114
= 932 1
imp 1118 951
spec 105 954 439
spec 1119 1114 1120
= 1 1092
mulS 206 5
law 1123
refl 1114
law 1125
subst 1122 1114 954 1124 1126
mp 1117 1121 1127
mp 1101 1116 1128
= 694 209
imp 1130 89
all 1131
imp 1132 89
= 710 681
imp 1134 89
all 1135
imp 1136 89
= 324 5
imp 1138 89
all 1139
imp 1140 89
= 1107 700
imp 1142 89
all 1143
imp 1144 89
imp 1141 1145
imp 1137 1146
= 785 695
imp 1148 89
all 1149
imp 1150 89
* 695 17
+ 1152 1
= 1153 716
imp 1154 89
all 1155
imp 1156 89
imp 103 1157
imp 1151 1158
all 1159
+ 711 1
= 1161 107
imp 1162 89
all 1163
imp 1164 89
* 711 17
+ 1166 1
= 1167 143
imp 1168 89
all 1169
imp 1170 89
imp 103 1171
imp 1165 1172
all 1173
all 1174
spec 152 206 439
spec 1175 206 1176
spec 1160 6 1177
spec 1147 1 1178
spec 92 206 439
mp 1133 1179 1180
mp 190 1181 439
mp 1097 1129 1182
mp 1064 1091 1183
= 218 218
spec 1058 17 439
mp 1185 1186 815
intro 1187
mp 1060 1184 1188
mp 937 1055 1189
mp 891 931 1190
= 218 215
= 687 1
imp 1193 906
spec 105 218 439
spec 1194 215 1195
= 1 660
refl 215
law 1198
subst 1197 215 208 439 1199
subst 1193 208 215 1200 439
mp 1192 1196 1201
mp 887 1191 1202
mp 881 882 1203
intro 1204
imp 182 89
spec 204 1 439
spec 203 5 1207
mp 1206 1208 439
mp 190 1205 1209
intro 1210
dne 1211
intro 1212
intro 1213
intro 1214
gen 1215
gen 1216
gen 1217
gen 1218
gen 1219
gen 1220
mp 228 875 1221
intro 1222
imp 667 89
spec 193 1 439
spec 192 5 1225
imp 116 89
imp 1227 672
spec 184 5 439
spec 1228 1 1229
mp 178 1230 439
mp 182 1226 1231
imp 353 116
spec 105 5 439
spec 1233 1 1234
subst 667 1 5 439 808
mp 99 1235 1236
mp 103 439 1237
intro 1238
mp 1224 1232 1239
intro 1240
gen 1241
gen 1242
mp 205 1223 1243
intro 1244
= 155 17
imp 1246 89
all 1247
imp 1248 89
spec 167 5 439
= 324 17
imp 1251 89
all 1252
imp 1253 89
imp 103 1141
imp 1254 1255
= 207 17
imp 1257 89
all 1258
imp 1259 89
= 207 5
imp 1261 89
all 1262
imp 1263 89
imp 103 1264
imp 1260 1265
all 1266
spec 120 6 439
spec 1267 1 1268
spec 1256 5 1269
imp 353 89
imp 1271 1141
imp 116 1272
spec 193 5 439
spec 1273 1 1274
mp 103 1275 439
mp 186 1276 439
mp 190 1270 1277
mp 182 1278 439
mp 1249 1250 1279
intro 1280
dne 1281
intro 1282
intro 1283
gen 1284
gen 1285
mp 198 1245 1286
intro 1287
spec 176 1 439
mp 170 1289 439
= 207 107
imp 1291 89
all 1292
imp 1293 89
spec 1292 1 439
+ 206 5
= 1296 1
= 1 107
= 1 128
refl 130
law 1300
subst 1299 130 17 439 1301
refl 17
law 1303
subst 1298 17 130 1302 1304
= 1296 123
subst 668 5 171 439 805
+ 51 647
+ 107 171
+ 122 6
= 1 1310
= 1310 1
+ 51 1
+ 107 1313
+ 51 5
+ 122 1315
= 1316 1
+ 51 108
+ 122 5
+ 51 1319
= 1320 1313
= 123 646
spec 15 107 439
spec 1322 1 1323
refl 1318
law 1325
subst 1321 108 647 1324 1326
+ 122 1313
+ 51 123
= 1328 1329
+ 208 8
+ 208 1
+ 5 1332
= 1331 1333
all 1334
spec 34 107 439
spec 1335 51 1336
spec 1330 1 1337
subst 1317 1318 1308 1327 1338
= 1310 123
= 6 1
+ 1 51
spec 15 1 439
spec 14 51 1343
+ 5 51
= 1 1345
= 1345 1
+ 1 0
s 1348
+ 5 0
s 1350
= 1351 171
add0 1
law 1353
refl 1349
law 1355
subst 1352 1348 1 1354 1356
addS 1 0
law 1358
subst 1347 1349 171 1357 1359
refl 1342
law 1361
subst 1346 1342 171 1360 1362
subst 1341 1342 1313 1344 1363
refl 1309
law 1365
subst 1340 171 1313 1364 1366
subst 1312 1314 1308 1339 1367
subst 1311 1309 1308 1368 1366
+ 51 107
+ 1370 1
+ 51 122
+ 1372 5
= 1373 1
+ 1372 1
= 1375 1329
+ 1315 1
+ 51 8
= 1377 1378
all 1379
spec 23 51 439
spec 1380 107 1381
spec 1376 1 1382
subst 1374 1318 1308 1327 1383
= 1296 13
= 206 1
+ 107 51
spec 1322 51 1323
+ 122 51
= 1 1389
= 1389 1
+ 107 0
s 1392
+ 122 0
s 1394
= 1395 171
add0 107
law 1397
refl 1393
law 1399
subst 1396 1392 107 1398 1400
addS 107 0
law 1402
subst 1391 1393 229 1401 1403
refl 1387
law 1405
subst 1390 1387 229 1404 1406
subst 1386 1387 1370 1388 1407
refl 324
law 1409
subst 1385 229 1370 1408 1410
subst 1297 1371 1308 1384 1411
subst 1297 1308 1309 1369 1412
subst 1306 171 5 1307 1413
subst 1297 130 17 1305 1414
mp 1251 1295 1415
intro 1416
mp 1294 439 1417
intro 1418
gen 1419
mp 174 1290 1420
intro 1421
dne 1422
mp 1254 439 1423
intro 1424
= 107 1
= 107 108
subst 667 1 0 439 808
= 1 1392
+ 17 0
add0 17
law 1431
refl 1430
law 1433
subst 1429 1430 17 1432 1434
subst 1427 0 1 1428 1435
subst 1426 25 5 439 1436
mp 37 439 1437
intro 1438
dne 1439
mp 1254 439 1440
intro 1441
mp 170 1425 1442
intro 1443
dne 1444
mp 1254 439 1445
intro 1446
gen 1447
mp 102 439 1448
intro 1449
dne 1450
intro 1451
intro 1452
gen 1453
gen 1454
mp 194 1288 1455
intro 1456
imp 190 89
= 8 154
imp 1459 89
all 1460
imp 1461 89
imp 1458 1462
all 1463
imp 184 1464
all 1465
imp 97 89
= 8 0
imp 1468 89
all 1469
imp 1470 89
imp 1467 1471
all 1472
ind 184
spec 97 1 439
mp 97 439 1475
intro 1476
dne 1477
intro 1478
gen 1479
mp 1473 1474 1480
= 25 229
imp 1482 89
all 1483
imp 1484 89
= 8 206
imp 1486 89
all 1487
imp 1488 89
spec 161 1 439
spec 160 17 1490
= 123 5
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
= 8 122
imp 1497 89
all 1498
imp 1499 89
imp 1496 1500
spec 1501 1 439
= 207 6
imp 1503 89
all 1504
imp 1505 89
imp 1495 1506
spec 161 17 439
spec 1507 1 1508
mp 116 1509 439
subst 1264 171 5 1307 1510
mp 1254 439 1511
intro 1512
mp 1227 1502 1513
mp 672 1491 1514
subst 1489 171 5 1307 1515
mp 1485 439 1516
intro 1517
gen 1518
mp 174 1290 1519
intro 1520
dne 1521
mp 1462 439 1522
intro 1523
= 8 229
imp 1525 89
all 1526
imp 1527 89
spec 97 6 439
subst 1528 0 1 1428 1529
mp 1462 439 1530
intro 1531
mp 170 1524 1532
intro 1533
dne 1534
intro 1535
gen 1536
intro 1537
gen 1538
mp 1466 1481 1539
mp 185 1457 1540
intro 1541
= 171 0
imp 1543 89
= 6 171
imp 1545 89
all 1546
imp 1547 89
imp 1544 1548
imp 176 1549
all 1550
= 0 0
imp 1552 89
= 0 171
imp 1554 89
all 1555
imp 1556 89
imp 1553 1557
ind 176
refl 0
law 1560
mp 1552 439 1561
intro 1562
dne 1563
intro 1564
mp 1558 1559 1565
= 171 171
spec 1546 1 439
refl 171
law 1569
mp 1567 1568 1570
intro 1571
intro 1572
intro 1573
gen 1574
mp 1551 1566 1575
mp 177 1542 1576
intro 1577
nz 1
law 1579
+ 5 171
= 1581 1350
+ 1 6
= 1583 1348
= 6 0
imp 1584 1585
+ 1 154
= 1587 13
= 154 5
imp 1588 1589
all 1590
spec 46 171 439
spec 1591 0 1592
spec 1586 5 1593
+ 17 6
= 1595 1
+ 154 5
= 1597 1
= 1 1430
add0 5
law 1600
refl 1350
law 1602
subst 1599 1350 5 1601 1603
subst 1598 5 1350 1604 439
+ 51 13
= 1 1597
+ 51 17
+ 1608 5
= 1609 1
+ 51 18
= 1611 1313
= 25 42
spec 15 5 439
spec 1613 1 1614
refl 1378
law 1616
subst 1612 8 13 1615 1617
+ 1608 1
+ 51 25
= 1619 1620
spec 1380 5 1381
spec 1621 1 1622
subst 1610 1378 1606 1618 1623
= 1597 13
= 154 1
spec 1613 51 1614
+ 17 51
= 1 1628
= 1628 1
s 1430
= 1631 171
refl 1351
law 1633
subst 1632 1350 5 1601 1634
addS 5 0
law 1636
subst 1630 1351 6 1635 1637
refl 1345
law 1639
subst 1629 1345 6 1638 1640
subst 1626 1345 1315 1627 1641
refl 7
law 1643
subst 1625 6 1315 1642 1644
subst 1598 1377 1606 1624 1645
subst 1607 7 1606 1646 1644
+ 5 1313
+ 17 1315
= 1649 1
+ 17 1313
= 1651 1620
+ 107 8
+ 5 108
= 1653 1654
all 1655
spec 34 5 439
spec 1656 51 1657
spec 1652 1 1658
subst 1650 1378 1606 1618 1659
= 1595 25
refl 1581
law 1662
subst 1661 171 1313 1364 1663
subst 1596 1648 1606 1660 1664
subst 1596 1606 7 1647 1665
subst 1596 7 1350 1605 1666
mp 1582 1594 1667
mp 1543 1580 1668
mp 89 439 1669
intro 1670
gen 1671
mp 165 439 1672
intro 1673
dne 1674
intro 1675
gen 1676
mp 168 1578 1677
intro 1678
= 324 154
imp 1680 89
all 1681
imp 1682 89
spec 1681 1 439
+ 229 5
= 1685 171
= 1 130
refl 25
law 1688
subst 1687 25 5 439 1689
subst 668 5 25 1690 805
= 1685 1
+ 51 42
s 25
s 130
= 1 1695
= 1695 1
+ 42 51
+ 5 107
+ 1699 51
= 1700 1
+ 1 1608
= 1648 1378
spec 34 1 439
spec 33 51 1704
spec 1703 17 1705
+ 1 1628
+ 5 1387
= 1708 8
= 108 647
spec 15 17 439
spec 1710 51 1711
refl 1707
law 1713
subst 1709 1628 1608 1712 1714
+ 1699 1
= 1716 1654
spec 23 1 439
spec 22 17 1718
spec 1717 51 1719
subst 1701 1707 1702 1715 1720
subst 1701 1702 1693 1706 1721
s 42
= 1 1700
+ 42 0
s 1725
+ 1699 0
s 1727
= 1728 171
add0 42
law 1730
refl 1726
law 1732
subst 1729 1725 42 1731 1733
addS 42 0
law 1735
subst 1701 1726 1723 1734 1736
refl 1698
law 1738
subst 1724 1698 1723 1737 1739
= 1695 171
spec 1710 1 1711
refl 1694
law 1743
subst 1741 25 42 1742 1744
subst 1697 1723 1698 1740 1745
subst 1697 1698 1693 1722 1746
subst 1696 1694 1693 1747 1744
+ 1370 5
= 1749 1
+ 51 130
= 1751 1313
refl 1620
law 1753
subst 1752 25 42 1742 1754
= 1371 1318
spec 1380 17 1381
spec 1756 1 1757
subst 1750 1620 1693 1755 1758
= 1685 13
= 229 1
= 1 1387
= 1387 1
= 1393 171
refl 1631
law 1765
subst 1764 1430 17 1432 1766
addS 17 0
law 1768
subst 1763 1631 154 1767 1769
refl 1628
law 1771
subst 1762 1628 154 1770 1772
subst 1761 1628 1608 1712 1773
refl 155
law 1775
subst 1760 154 1608 1774 1776
subst 1692 1619 1693 1759 1777
subst 1692 1693 1694 1748 1778
subst 1686 25 5 1691 1779
mp 156 1684 1780
intro 1781
mp 1683 439 1782
intro 1783
gen 1784
mp 102 439 1785
intro 1786
dne 1787
intro 1788
gen 1789
gen 1790
mp 162 1679 1791
intro 1792
* 208 107
+ 1794 1
= 1795 141
imp 1796 89
all 1797
imp 1798 89
* 331 122
+ 1800 1
= 1801 1794
imp 1802 89
all 1803
imp 1804 89
* 5 107
* 122 1
+ 1806 1807
+ 1794 1808
= 1809 141
spec 1803 1808 439
* 17 122
+ 1812 64
+ 1800 1813
* 1 107
= 1814 1815
+ 208 5
+ 331 17
= 1 1818
refl 1817
law 1820
subst 1819 1817 122 439 1821
subst 612 122 1817 1822 614
* 1818 5
+ 1812 1824
+ 1800 1825
* 1818 1
= 1826 1827
= 1 1319
refl 108
law 1830
subst 1829 108 17 439 1831
subst 1298 17 108 1832 1304
= 1826 1
* 1 208
* 107 208
+ 1806 1836
+ 1835 1837
+ 64 1838
* 1817 108
* 1818 1319
= 1 1841
= 1841 1
+ 5 208
* 1844 647
+ 17 331
+ 5 122
* 1846 1847
= 1848 1
+ 64 1806
+ 1835 1836
+ 1850 1851
* 5 17
+ 1853 1812
* 5 331
* 122 331
+ 1855 1856
+ 1854 1857
= 1858 1
+ 1806 1851
+ 64 1860
+ 1812 1857
+ 1853 1862
+ 1853 1
= 1863 1864
+ 1855 1
+ 1812 1866
+ 1812 1
+ 1855 1868
= 1867 1869
+ 1836 8
+ 1836 1
+ 5 1872
= 1871 1873
all 1874
spec 34 1806 439
spec 1875 1835 1876
spec 1870 1836 1877
refl 1861
law 1879
subst 1865 1860 1838 1878 1880
+ 1854 1
+ 1853 1868
= 1882 1883
* 17 107
+ 1885 5
+ 1886 1
+ 1885 8
= 1887 1888
all 1889
spec 23 64 439
spec 1890 1806 1891
spec 1884 1851 1892
subst 1859 1861 1839 1881 1893
* 5 647
* 208 647
+ 1895 1896
* 17 1847
* 331 1847
+ 1898 1899
= 1900 1
+ 1850 1896
+ 1854 1899
= 1903 1882
= 1899 1
* 208 1
+ 1906 1794
* 331 5
+ 1908 1800
= 1909 1
+ 1835 1794
+ 1855 1800
= 1912 1866
* 331 1
* 1 331
= 1914 1915
spec 66 208 439
spec 1916 107 1917
refl 1911
law 1919
subst 1913 1794 1836 1918 1920
+ 1 1800
= 1909 1922
spec 1916 1 1917
refl 1907
law 1925
subst 1923 1906 1835 1924 1926
subst 1910 1911 1851 1921 1927
* 331 8
+ 1908 1914
= 1929 1930
* 362 8
* 362 5
* 362 1
+ 1933 1934
= 1932 1935
all 1936
spec 74 208 439
spec 1937 1 1938
spec 1931 107 1939
subst 1905 1907 1851 1928 1940
refl 1902
law 1942
subst 1904 1896 1851 1941 1943
+ 1 1899
= 1900 1945
= 1898 1
+ 59 1806
+ 69 1812
+ 1 1812
= 1949 1950
* 1 17
= 70 1952
spec 66 5 439
spec 1953 1 1954
refl 1948
law 1956
subst 1951 59 64 1955 1957
* 107 8
* 107 1
+ 143 1960
= 1959 1961
all 1962
spec 74 5 439
spec 1963 1 1964
spec 72 107 1965
subst 1947 1948 1850 1958 1966
refl 1897
law 1968
subst 1946 1895 1850 1967 1969
subst 1901 1902 1852 1944 1970
* 1846 1
+ 70 1914
= 1972 1973
* 130 1
+ 1960 59
= 1975 1976
all 1977
spec 80 5 439
spec 1978 208 1979
spec 1974 647 1980
subst 1849 1897 1852 1971 1981
subst 1849 1852 1839 1894 1982
* 1844 108
* 1846 1319
= 1985 1972
refl 1984
law 1987
subst 1986 108 647 1324 1988
* 1 1319
= 1841 1990
+ 331 1
+ 1 331
= 1992 1993
spec 15 208 439
spec 1994 5 1995
refl 1840
law 1997
subst 1991 1817 1844 1996 1998
subst 1843 1984 1845 1989 1999
subst 1843 1845 1839 1983 2000
subst 1842 1840 1839 2001 1998
+ 1835 1806
+ 64 2003
+ 1836 2004
+ 1855 1812
+ 1853 2006
+ 1856 2007
= 2008 1
+ 1836 2003
+ 64 2010
+ 1856 2006
+ 1853 2012
= 2013 1864
= 2012 1
+ 1836 1806
+ 1835 2016
+ 1856 1812
+ 1855 2018
= 2019 1866
+ 1856 1
+ 1 1856
= 2021 2022
spec 15 1836 439
spec 2023 1806 2024
refl 2017
law 2026
subst 2020 2016 1837 2025 2027
+ 1856 1866
+ 1855 2021
= 2029 2030
* 208 362
+ 2032 8
+ 2032 1
+ 5 2034
= 2033 2035
all 2036
spec 34 1836 439
spec 2037 1835 2038
spec 2031 1806 2039
subst 2015 2017 1838 2028 2040
refl 2011
law 2042
subst 2014 2010 1838 2041 2043
+ 1856 1864
+ 1853 2021
= 2045 2046
spec 2037 64 2038
spec 2047 2003 2048
subst 2009 2011 1839 2044 2049
* 1817 1
+ 1806 2051
+ 1836 2052
+ 1856 1825
= 2054 2021
= 1825 1
+ 64 1835
+ 1806 2057
+ 1853 1855
+ 1812 2059
= 2060 1
+ 1806 1835
+ 64 2062
+ 1812 1855
+ 1853 2064
= 2065 1864
= 1868 1950
spec 15 1806 439
spec 2067 1835 2068
refl 2063
law 2070
subst 2066 2062 2003 2069 2071
+ 1812 1864
= 2073 1883
spec 1875 64 1876
spec 2074 1835 2075
subst 2061 2063 2004 2072 2076
= 1825 1868
= 1824 1
* 1844 1
* 1846 5
= 2081 1
+ 59 1906
+ 69 1908
= 2084 1
+ 64 1906
+ 1853 1908
= 2087 1864
refl 2086
law 2089
subst 2088 1906 1835 1924 2090
+ 1 1908
= 2084 2092
refl 2083
law 2094
subst 2093 59 64 1955 2095
subst 2085 2086 2057 2091 2096
spec 1974 1 1980
subst 2082 2083 2057 2097 2098
= 1824 64
refl 2051
law 2101
subst 2100 1817 1844 1996 2102
subst 2079 2080 2057 2099 2103
refl 2052
law 2105
subst 2078 2051 2057 2104 2106
subst 2056 2058 2004 2077 2107
refl 2053
law 2109
subst 2055 2052 2004 2108 2110
+ 1 1825
= 1826 2112
+ 1794 2052
refl 2114
law 2115
subst 2113 1794 1836 1918 2116
subst 1834 2053 2005 2111 2117
subst 1834 2005 1839 2050 2118
subst 1834 1839 1840 2002 2119
subst 1828 108 17 1833 2120
subst 1816 1817 122 1823 2121
mp 1810 1811 2122
intro 2123
mp 1805 439 2124
intro 2125
gen 2126
mp 111 439 2127
intro 2128
dne 2129
mp 1799 439 2130
intro 2131
gen 2132
mp 126 439 2133
intro 2134
dne 2135
intro 2136
intro 2137
gen 2138
gen 2139
gen 2140
gen 2141
mp 153 1793 2142
intro 2143
+ 208 107
+ 2145 1
= 2146 128
imp 2147 89
all 2148
imp 2149 89
+ 331 122
+ 2151 1
= 2152 2145
imp 2153 89
all 2154
imp 2155 89
+ 2145 8
= 2157 128
spec 2154 8 439
+ 2151 18
= 2160 647
+ 1818 1
= 2160 2162
= 2160 1
+ 107 208
+ 5 2165
+ 1 2166
+ 1817 108
+ 1818 1319
= 1 2169
= 2169 1
+ 1844 647
+ 1846 1847
= 2173 1
+ 1 2165
+ 5 2175
spec 1656 1 1657
spec 32 2165 2177
+ 208 647
+ 5 2179
+ 331 1847
+ 17 2181
= 2182 25
= 2181 1
+ 1 2145
+ 5 2151
= 2186 8
spec 1994 107 1995
refl 2185
law 2189
subst 2187 2145 2165 2188 2190
+ 331 8
+ 5 1992
= 2192 2193
+ 362 8
+ 362 1
+ 5 2196
= 2195 2197
all 2198
spec 34 208 439
spec 2199 1 2200
spec 2194 107 2201
subst 2184 2185 2175 2191 2202
refl 2180
law 2204
subst 2183 2179 2175 2203 2205
+ 1846 1
+ 17 1992
= 2207 2208
+ 130 1
= 2210 1653
all 2211
spec 23 5 439
spec 2212 208 2213
spec 2209 647 2214
subst 2174 2180 2176 2206 2215
subst 2174 2176 2167 2178 2216
+ 1844 108
+ 1846 1319
= 2219 2207
refl 2218
law 2221
subst 2220 108 647 1324 2222
+ 1 1319
= 2169 2224
refl 2168
law 2226
subst 2225 1817 1844 1996 2227
subst 2171 2218 2172 2223 2228
subst 2171 2172 2167 2217 2229
subst 2170 2168 2167 2230 2227
+ 2165 13
+ 122 331
+ 5 17
+ 2233 2234
= 2235 1
+ 1 1844
+ 107 2237
+ 5 1846
+ 122 2239
= 2240 1
+ 107 1844
+ 1 2242
+ 122 1846
+ 5 2244
= 2245 8
+ 122 25
+ 17 123
= 2247 2248
spec 1335 5 1336
spec 2249 208 2250
refl 2243
law 2252
subst 2246 2242 2166 2251 2253
+ 122 8
+ 5 123
= 2255 2256
spec 1335 1 1336
spec 2257 1844 2258
subst 2241 2243 2167 2254 2259
+ 208 13
+ 107 2261
+ 331 2234
+ 122 2263
= 2264 123
= 2263 1
+ 1 1817
+ 5 1818
= 2268 8
refl 2267
law 2270
subst 2269 1817 1844 1996 2271
spec 2194 5 2201
subst 2266 2267 2237 2272 2273
refl 2262
law 2275
subst 2265 2261 2237 2274 2276
+ 2233 1
+ 122 1992
= 2278 2279
+ 1817 1
= 2281 1331
all 2282
spec 23 107 439
spec 2283 208 2284
spec 2280 13 2285
subst 2236 2262 2238 2277 2286
subst 2236 2238 2167 2260 2287
+ 2165 8
+ 2233 18
= 2290 2278
refl 2289
law 2292
subst 2291 8 13 1615 2293
+ 1 18
= 2160 2295
refl 2157
law 2297
subst 2296 2145 2165 2188 2298
subst 2164 2289 2232 2294 2299
subst 2164 2232 2167 2288 2300
subst 2164 2167 2168 2231 2301
subst 2163 108 17 1833 2302
subst 2161 1817 122 1823 2303
mp 2158 2159 2304
intro 2305
mp 2156 439 2306
intro 2307
gen 2308
mp 111 439 2309
intro 2310
dne 2311
mp 2150 439 2312
intro 2313
gen 2314
mp 126 439 2315
intro 2316
dne 2317
intro 2318
intro 2319
gen 2320
gen 2321
gen 2322
gen 2323
mp 140 2144 2324
intro 2325
= 123 17
imp 2327 89
all 2328
imp 2329 89
= 1332 107
imp 2331 89
all 2332
imp 2333 89
= 2255 17
spec 2332 8 439
+ 208 18
= 2337 1
= 2337 13
= 1 122
+ 208 17
= 1 2341
refl 1319
law 2343
subst 2342 1319 107 439 2344
refl 107
law 2346
subst 2340 107 1319 2345 2347
+ 1 1847
+ 1319 1
+ 2341 5
= 1 2351
= 2351 1
+ 1847 1
+ 17 208
+ 2355 5
= 2356 1
+ 5 646
spec 32 122 2177
+ 17 1817
= 2360 25
= 1332 651
spec 15 122 439
spec 2362 1 2363
refl 2256
law 2365
subst 2361 123 646 2364 2366
+ 2355 1
+ 17 1332
= 2368 2369
spec 2212 122 2213
spec 2370 1 2371
subst 2357 2256 2358 2367 2372
subst 2357 2358 2349 2359 2373
= 2351 13
spec 2362 5 2363
refl 2350
law 2377
subst 2375 1319 1847 2376 2378
subst 2353 2354 2349 2374 2379
subst 2352 2350 2349 2380 2378
+ 122 13
+ 208 2234
= 2383 1
+ 5 2341
= 2385 8
refl 2224
law 2387
subst 2386 1319 1847 2376 2388
all 2194
spec 34 122 439
spec 2390 1 2391
spec 1334 5 2392
subst 2384 2224 2349 2389 2393
= 2337 1332
refl 2255
law 2396
subst 2395 8 13 1615 2397
subst 2338 2382 2349 2394 2398
subst 2338 2349 2350 2381 2399
subst 2339 1319 107 2348 2400
subst 2338 108 17 1833 2401
mp 2335 2336 2402
intro 2403
mp 2334 439 2404
intro 2405
gen 2406
mp 111 439 2407
intro 2408
dne 2409
mp 2330 439 2410
intro 2411
gen 2412
mp 111 439 2413
intro 2414
dne 2415
intro 2416
intro 2417
gen 2418
gen 2419
gen 2420
mp 121 2326 2421
intro 2422
= 1350 1
spec 101 0 439
= 1430 1
subst 2426 5 1 439 1601
mp 2424 2425 2427
intro 2428
intro 2429
gen 2430
gen 2431
mp 106 2423 2432
intro 2433
spec 95 1 439
spec 3 1 439
mp 3 2435 2436
intro 2437
gen 2438
mp 98 2434 2439
intro 2440
= 1348 1
spec 90 0 439
mp 2442 2443 1354
intro 2444
gen 2445
mp 93 2441 2446
intro 2447
* 69 171
* 5 171
* 17 2450
= 2449 2451
imp 84 2452
all 2453
* 59 0
* 1 0
* 5 2456
= 2455 2457
ind 84
* 69 0
= 2460 1
= 0 1
* 5 0
* 17 0
= 2464 70
= 1 2463
mul0 1
law 2467
refl 2456
law 2469
subst 2466 2456 0 2468 2470
refl 2463
law 2472
subst 2465 0 2456 2471 2473
= 1 2464
mul0 5
law 2476
subst 2475 2463 0 2477 2473
subst 2462 2463 2457 2474 2478
mul0 59
law 2480
subst 2461 0 2457 2479 2481
mp 2458 2459 2482
* 107 17
* 2484 6
= 2485 1
+ 82 69
* 2484 5
+ 2488 2484
= 2489 1
+ 83 69
* 107 69
+ 2492 2484
= 2493 1
+ 59 5
* 17 2495
+ 69 17
* 107 2497
= 2498 1960
* 17 6
= 1 2500
mulS 5 1
law 2502
refl 2450
law 2504
subst 2501 2450 2495 2503 2505
refl 2496
law 2507
subst 2499 2495 2450 2506 2508
= 1 2498
+ 69 1
* 107 2511
+ 2492 1960
= 2512 2513
* 122 8
* 122 5
+ 2516 1807
= 2515 2517
all 2518
spec 74 17 439
spec 2519 59 2520
spec 2514 5 2521
subst 2510 2496 2491 2522 2508
subst 2494 2496 2451 2509 2523
+ 1 2484
= 2489 2525
refl 2487
law 2527
subst 2526 82 83 439 2528
subst 2490 2491 2451 2524 2529
mulS 69 1
law 2531
subst 2486 2487 2451 2530 2532
intro 2533
gen 2534
mp 2454 2483 2535
gen 2536
gen 2537
mp 87 2448 2538
intro 2539
+ 107 17
* 2541 5
= 2542 1
* 1 18
* 5 2541
= 2545 1
+ 1952 64
+ 1806 1853
= 2548 1
+ 70 64
+ 143 1853
+ 143 1
= 2551 2552
spec 66 1 439
spec 65 5 2554
refl 2550
law 2556
subst 2553 64 59 2555 2557
+ 1 1853
= 2548 2559
spec 65 17 2554
refl 2547
law 2562
subst 2560 1952 70 2561 2563
subst 2549 2550 77 2558 2564
* 5 108
+ 1806 59
= 2566 2567
spec 74 1 439
spec 73 17 2569
spec 2568 5 2570
subst 2546 2547 77 2565 2571
* 2541 1
* 1 2541
= 2573 2574
spec 66 18 439
spec 2575 1 2576
subst 2543 2544 77 2572 2577
gen 2578
gen 2579
gen 2580
mp 81 2540 2581
intro 2582
* 17 1581
* 17 171
+ 69 2585
= 2584 2586
imp 72 2587
all 2588
* 5 1348
+ 59 2463
= 2590 2591
ind 72
* 17 1350
= 2594 1
= 69 1
+ 59 0
+ 69 0
= 2598 2511
refl 2597
law 2600
subst 2599 0 2463 2478 2601
= 1 2598
add0 59
law 2604
subst 2603 2597 59 2605 2601
subst 2596 2597 2591 2602 2606
= 2594 70
refl 2590
law 2609
subst 2608 1348 1 1354 2610
subst 2595 59 2591 2607 2611
mp 2592 2593 2612
* 107 1595
= 2614 1
* 17 9
s 18
* 107 2617
= 2618 1
+ 68 17
* 107 18
+ 2621 107
= 2622 1
+ 71 17
+ 2484 143
+ 2625 107
= 2626 1
+ 70 17
+ 69 2628
+ 143 107
+ 2484 2630
+ 2484 1
= 2631 2632
* 107 6
= 1 2634
mulS 17 1
law 2636
refl 2585
law 2638
subst 2635 2585 2628 2637 2639
refl 2629
law 2641
subst 2633 2628 2585 2640 2642
+ 2625 1
+ 2484 2552
= 2644 2645
* 122 107
+ 2647 5
+ 2648 1
+ 2647 8
= 2649 2650
all 2651
spec 23 69 439
spec 2652 70 2653
spec 2646 17 2654
subst 2627 2629 2586 2643 2655
= 2622 647
refl 2620
law 2658
subst 2657 68 71 439 2659
subst 2623 2624 2586 2656 2660
mulS 17 8
law 2662
subst 2619 2620 2586 2661 2663
= 2614 1960
addS 5 1
law 2666
refl 2584
law 2668
subst 2665 1581 9 2667 2669
subst 2615 2616 2586 2664 2670
intro 2671
gen 2672
mp 2589 2613 2673
gen 2674
gen 2675
mp 75 2583 2676
intro 2677
* 171 5
= 2450 2679
imp 65 2680
all 2681
= 2456 48
ind 65
= 2463 1
* 0 5
= 1 2686
spec 49 1 439
refl 48
law 2689
subst 2687 48 0 2688 2690
subst 2685 0 48 2691 2468
mp 2683 2684 2692
= 2500 1
= 2497 1
+ 64 5
* 6 17
= 1 2697
spec 62 1 439
spec 61 5 2699
refl 2679
law 2701
subst 2698 2679 2696 2700 2702
= 2497 42
refl 2495
law 2705
subst 2704 59 64 439 2706
subst 2695 2696 2679 2703 2707
subst 2694 2495 2679 2708 2503
intro 2709
gen 2710
mp 2682 2693 2711
gen 2712
mp 67 2678 2713
intro 2714
* 6 171
+ 2450 171
= 2716 2717
imp 61 2718
all 2719
* 171 0
+ 2456 0
= 2721 2722
ind 61
* 6 0
= 2725 1
+ 2463 0
= 1 2727
add0 2456
law 2729
refl 2722
law 2731
subst 2728 2722 2456 2730 2732
subst 2462 2456 2722 2733 2471
mul0 171
law 2735
subst 2726 0 2722 2734 2736
mp 2723 2724 2737
* 154 6
= 2739 1
+ 58 6
* 154 5
+ 2742 154
= 2743 1
+ 60 6
+ 69 5
+ 2746 154
= 2747 1
+ 60 5
s 2749
+ 2746 17
s 2751
= 2752 1
+ 2495 1
s 2754
+ 2497 5
s 2756
= 2757 1
+ 2495 171
+ 2497 6
= 2760 1583
refl 2759
law 2762
subst 2761 2495 2450 2506 2763
= 1 2760
addS 2495 1
law 2766
subst 2765 2759 2755 2767 2763
subst 2758 2759 2717 2764 2768
= 2752 171
+ 2746 1
+ 2511 5
= 2771 2772
+ 2484 5
+ 2774 1
+ 2632 5
= 2775 2776
all 2777
spec 29 59 439
spec 2778 1 2779
spec 2773 5 2780
refl 2750
law 2782
subst 2770 2749 2754 2781 2783
subst 2753 2755 2717 2769 2784
addS 60 5
law 2786
subst 2748 2750 2717 2785 2787
= 2743 1587
refl 2741
law 2790
subst 2789 58 60 439 2791
subst 2744 2745 2717 2788 2792
mulS 6 1
law 2794
subst 2740 2741 2717 2793 2795
intro 2796
gen 2797
mp 2720 2738 2798
gen 2799
mp 63 2715 2800
intro 2801
* 51 171
= 2803 171
imp 56 2804
all 2805
* 51 0
= 2807 0
ind 56
mul0 51
law 2810
mp 2808 2809 2811
* 51 6
= 2813 1
+ 55 51
* 51 5
+ 2816 51
= 2817 1
+ 55 0
s 2819
+ 2816 0
s 2821
= 2822 1
s 55
s 2816
= 2825 171
refl 2824
law 2827
subst 2826 55 1 439 2828
= 2822 171
add0 55
law 2831
refl 2820
law 2833
subst 2830 2819 55 2832 2834
subst 2823 2824 171 2829 2835
addS 55 0
law 2837
subst 2818 2820 171 2836 2838
mulS 51 1
law 2840
subst 2814 2815 171 2839 2841
intro 2842
gen 2843
mp 2806 2812 2844
mp 57 2802 2845
intro 2846
* 5 51
= 2848 1
+ 2456 1
+ 2463 5
= 2851 1
= 2851 13
refl 2850
law 2854
subst 2853 2456 0 2468 2855
subst 2852 2 1 2436 2856
mulS 1 0
law 2858
subst 2849 2850 1 2857 2859
gen 2860
mp 54 2847 2861
intro 2862
* 0 171
= 2864 0
imp 49 2865
all 2866
* 0 0
= 2868 0
ind 49
mul0 0
law 2871
mp 2869 2870 2872
* 0 6
= 2874 1
+ 48 0
+ 2686 0
= 2877 1
add0 48
law 2879
subst 2878 48 0 439 2880
mulS 0 1
law 2882
subst 2875 2876 0 2881 2883
intro 2884
gen 2885
mp 2867 2873 2886
mp 50 2863 2887
intro 2888
= 108 25
imp 2890 643
= 123 8
= 122 5
imp 2892 2893
all 2894
spec 40 17 439
spec 2895 5 2896
spec 2891 1 2897
= 130 1
= 1699 1
spec 14 5 1343
subst 2900 13 8 2901 439
subst 2899 42 8 2902 1742
mp 36 2898 2903
intro 2904
gen 2905
gen 2906
gen 2907
mp 47 2889 2908
intro 2909
+ 17 171
= 2911 1581
imp 2912 37
imp 38 2913
all 2914
= 1350 1348
imp 2916 99
ind 38
subst 2426 1348 1 1354 439
subst 353 1350 1 2919 1604
intro 2920
mp 2917 2918 2921
= 1694 9
inj 25 8
law 2924
+ 107 6
= 2926 1
subst 2927 1581 9 2667 439
= 1 2926
addS 17 1
law 2930
refl 2911
law 2932
subst 2929 2911 1694 2931 2933
subst 1697 2911 9 2928 2934
mp 2923 2925 2935
mp 36 439 2936
intro 2937
intro 2938
gen 2939
mp 2915 2922 2940
gen 2941
gen 2942
mp 41 2910 2943
intro 2944
+ 107 18
= 2946 1
+ 2541 5
= 2948 1
+ 2234 1
+ 17 107
+ 2951 1
+ 17 108
= 2952 2953
spec 2212 17 2213
spec 2954 1 2955
= 2948 13
spec 1710 5 1711
refl 19
law 2959
subst 2957 18 2234 2958 2960
subst 2949 2950 31 2956 2961
= 1 2948
+ 2541 1
+ 107 25
= 2964 2965
= 2350 2255
all 2967
spec 23 17 439
spec 2968 5 2969
spec 2966 1 2970
subst 2963 19 20 2971 2960
subst 2947 19 31 2962 2972
gen 2973
gen 2974
gen 2975
mp 35 2945 2976
intro 2977
+ 17 13
+ 130 17
= 1 2980
spec 2968 1 2969
spec 2211 5 2982
refl 26
law 2984
subst 2981 26 2979 2983 2985
= 2946 108
refl 20
law 2988
subst 2987 8 13 1615 2989
subst 2947 2979 26 2986 2990
subst 2949 20 26 2991 2971
gen 2992
gen 2993
gen 2994
mp 30 2978 2995
intro 2996
+ 18 171
+ 17 1581
= 2998 2999
imp 21 3000
all 3001
+ 8 0
+ 5 1348
= 3003 3004
ind 21
+ 18 0
= 3007 1
= 18 25
= 1 1350
refl 1348
law 3011
subst 3010 1348 1 1354 3012
refl 8
law 3014
subst 3009 1 1348 3013 3015
add0 8
law 3017
subst 3008 8 3004 3016 3018
mp 3005 3006 3019
+ 2541 6
= 3021 1
s 19
s 2948
= 3024 1
s 20
s 2946
= 3027 1
+ 17 9
+ 107 2617
= 3030 108
= 1 1595
subst 3032 1581 9 2667 1663
refl 3029
law 3034
subst 3031 9 1581 3033 3035
= 1 3030
addS 17 8
law 3038
subst 3037 3029 3026 3039 3035
subst 3028 3029 2999 3036 3040
= 3024 171
refl 3023
law 3043
subst 3042 19 20 439 3044
subst 3025 3026 2999 3041 3045
addS 18 1
law 3047
subst 3022 3023 2999 3046 3048
intro 3049
gen 3050
mp 3002 3020 3051
gen 3052
gen 3053
mp 24 2997 3054
intro 3055
+ 171 5
= 1581 3057
imp 14 3058
all 3059
= 1348 2
ind 14
+ 0 5
= 1 3063
refl 2
law 3065
subst 3064 2 1 2436 3066
subst 2424 1 2 3067 1354
mp 3061 3062 3068
= 2617 1
s 13
+ 6 17
= 1 3072
spec 11 1 439
spec 10 5 3074
refl 3057
law 3076
subst 3073 3057 3071 3075 3077
= 2617 171
refl 9
law 3080
subst 3079 8 13 439 3081
subst 3070 3071 3057 3078 3082
subst 1596 9 3057 3083 2667
intro 3084
gen 3085
mp 3060 3069 3086
gen 3087
mp 16 3056 3088
intro 3089
+ 6 171
s 1581
= 3091 3092
imp 10 3093
all 3094
+ 171 0
= 3096 1349
ind 10
+ 6 0
= 3099 1
subst 1545 1 1348 3013 1570
add0 171
law 3102
subst 3100 171 1349 3101 3103
mp 3097 3098 3104
+ 154 6
= 3106 1
s 7
s 1597
= 3109 1
s 9
s 2617
= 3112 171
refl 3111
law 3114
subst 3113 9 1581 3033 3115
= 3109 171
refl 3108
law 3118
subst 3117 7 9 439 3119
subst 3110 3111 3092 3116 3120
addS 6 1
law 3122
subst 3107 3108 3092 3121 3123
intro 3124
gen 3125
mp 3095 3105 3126
gen 3127
mp 12 3090 3128
intro 3129
+ 0 171
= 3131 171
imp 3 3132
all 3133
+ 0 0
= 3135 0
ind 3
add0 0
law 3138
mp 3136 3137 3139
+ 0 6
= 3141 1
s 2
s 3063
= 3144 171
refl 3143
law 3146
subst 3145 2 1 439 3147
addS 0 1
law 3149
subst 3142 3143 171 3148 3150
intro 3151
gen 3152
mp 3134 3140 3153
mp 4 3130 3154"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n4)) → False)) → False) → False)) → False) → (n3 = n4)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n4)))) → (n3 = n4)))))))) :=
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
