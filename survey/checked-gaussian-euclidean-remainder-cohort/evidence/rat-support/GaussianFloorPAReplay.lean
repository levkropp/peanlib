-- Self-contained GaussianFloorPA.Peanis certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace GaussianFloorPA.Peanis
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

end GaussianFloorPA.Peanis



namespace GaussianFloorPA.Peanis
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

end GaussianFloorPA.Peanis



namespace GaussianFloorPA.Peanis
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

end GaussianFloorPA.Peanis



namespace GaussianFloorPA.Peanis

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

end GaussianFloorPA.Peanis



namespace GaussianFloorPA.Peanis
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

end GaussianFloorPA.Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace GaussianFloorPA.Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``GaussianFloorPA.Peanis.Term.var
  | "z" => some ``GaussianFloorPA.Peanis.Term.zero
  | "s" => some ``GaussianFloorPA.Peanis.Term.succ
  | "+" => some ``GaussianFloorPA.Peanis.Term.add
  | "*" => some ``GaussianFloorPA.Peanis.Term.mul
  | "bot" => some ``GaussianFloorPA.Peanis.Form.bot
  | "=" => some ``GaussianFloorPA.Peanis.Form.eq
  | "in" => some ``GaussianFloorPA.Peanis.Form.mem
  | "imp" => some ``GaussianFloorPA.Peanis.Form.imp
  | "all" => some ``GaussianFloorPA.Peanis.Form.allN
  | "allS" => some ``GaussianFloorPA.Peanis.Form.allS
  | "refl" => some ``GaussianFloorPA.Peanis.Law.refl
  | "inj" => some ``GaussianFloorPA.Peanis.Law.injective
  | "nz" => some ``GaussianFloorPA.Peanis.Law.nonzero
  | "add0" => some ``GaussianFloorPA.Peanis.Law.addZero
  | "addS" => some ``GaussianFloorPA.Peanis.Law.addSucc
  | "mul0" => some ``GaussianFloorPA.Peanis.Law.mulZero
  | "mulS" => some ``GaussianFloorPA.Peanis.Law.mulSucc
  | "?" => some ``GaussianFloorPA.Peanis.Proof.hole
  | "hyp" => some ``GaussianFloorPA.Peanis.Proof.hyp
  | "law" => some ``GaussianFloorPA.Peanis.Proof.law
  | "intro" => some ``GaussianFloorPA.Peanis.Proof.intro
  | "mp" => some ``GaussianFloorPA.Peanis.Proof.app
  | "dne" => some ``GaussianFloorPA.Peanis.Proof.dne
  | "gen" => some ``GaussianFloorPA.Peanis.Proof.genN
  | "genS" => some ``GaussianFloorPA.Peanis.Proof.genS
  | "spec" => some ``GaussianFloorPA.Peanis.Proof.specN
  | "specS" => some ``GaussianFloorPA.Peanis.Proof.specS
  | "subst" => some ``GaussianFloorPA.Peanis.Proof.subst
  | "ind" => some ``GaussianFloorPA.Peanis.Proof.ind
  | "comp" => some ``GaussianFloorPA.Peanis.Proof.comp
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

elab "gaussianfloorpa_table% " table:str : term => readTable constructorName table.getString

end GaussianFloorPA.Peanis.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace GaussianFloorPA.Peanis.ReplayBlock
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

end GaussianFloorPA.Peanis.ReplayBlock


namespace GaussianFloorPAReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : GaussianFloorPA.Peanis.Form :=
  gaussianfloorpa_table% "v n1
v n0
* 0 1
v n11
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n9
= 2 9
imp 10 5
all 11
imp 12 5
z
s 14
= 1 15
imp 13 16
imp 8 17
all 18
v n10
= 2 20
imp 21 5
all 22
imp 23 5
v n8
= 2 25
imp 26 5
all 27
imp 28 5
imp 29 16
imp 24 30
all 31
v n6
* 33 1
= 34 20
imp 35 5
all 36
imp 37 5
v n7
= 34 39
imp 40 5
all 41
imp 42 5
= 2 39
imp 44 5
all 45
imp 46 5
imp 29 47
imp 8 48
all 49
imp 50 5
imp 43 51
imp 52 5
imp 53 5
imp 38 54
imp 55 5
v n5
* 57 1
= 58 9
imp 59 5
all 60
imp 61 5
= 58 25
imp 63 5
all 64
imp 65 5
= 2 33
imp 67 5
all 68
imp 69 5
imp 13 70
imp 24 71
all 72
imp 73 5
imp 66 74
imp 75 5
imp 76 5
imp 62 77
imp 78 5
+ 15 1
= 80 33
imp 81 5
all 82
imp 83 5
= 80 57
imp 85 5
all 86
imp 87 5
v n3
* 57 89
= 90 9
v n4
v n2
* 92 93
= 94 25
* 92 0
= 96 39
= 58 33
* 57 92
= 2 99
imp 100 5
all 101
imp 102 5
* 89 93
= 2 104
imp 105 5
all 106
imp 107 5
imp 108 16
imp 103 109
all 110
* 33 57
* 112 1
* 20 9
= 113 114
imp 115 5
all 116
imp 117 5
* 25 39
= 113 119
imp 120 5
all 121
imp 122 5
* 3 20
= 2 124
imp 125 5
all 126
imp 127 5
* 9 25
= 2 129
imp 130 5
all 131
imp 132 5
* 39 33
= 2 134
imp 135 5
all 136
imp 137 5
imp 133 138
imp 128 139
all 140
imp 141 5
imp 123 142
imp 143 5
imp 144 5
imp 118 145
imp 146 5
imp 147 5
imp 111 148
imp 149 5
imp 98 150
imp 97 151
imp 95 152
imp 91 153
imp 88 154
imp 84 155
imp 79 156
imp 56 157
imp 32 158
imp 19 159
all 160
all 161
all 162
all 163
all 164
all 165
all 166
all 167
all 168
all 169
= 0 14
= 1 14
imp 171 172
= 80 93
imp 174 5
all 175
imp 176 5
s 0
+ 178 1
= 179 89
imp 180 5
all 181
imp 182 5
* 93 0
+ 184 1
= 185 89
imp 186 5
imp 183 187
imp 188 5
imp 189 5
all 190
imp 191 5
imp 177 192
imp 193 5
imp 173 194
imp 195 5
= 0 15
= 1 93
imp 197 198
imp 196 199
all 200
all 201
all 202
s 89
+ 204 1
= 205 93
imp 206 5
all 207
imp 208 5
= 80 0
imp 210 5
all 211
imp 212 5
* 89 0
s 214
+ 215 1
= 216 184
imp 217 5
all 218
imp 219 5
imp 213 220
imp 209 221
all 222
all 223
all 224
s 93
+ 226 1
= 227 0
imp 228 5
all 229
imp 230 5
+ 93 92
+ 89 14
+ 232 233
s 234
+ 235 1
+ 14 89
+ 92 0
+ 237 238
= 236 239
imp 240 5
all 241
imp 242 5
imp 231 243
all 244
all 245
all 246
all 247
imp 248 5
imp 225 249
imp 250 5
imp 251 5
imp 203 252
imp 253 5
imp 254 5
imp 170 255
imp 256 5"
noncomputable def certificate : GaussianFloorPA.Peanis.Proof :=
  gaussianfloorpa_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 1 0
= 51 1
all 52
s 1
* 0 54
= 55 0
all 56
* 54 0
= 58 0
all 59
* 9 0
* 8 0
+ 62 0
= 61 63
all 64
all 65
* 0 8
= 62 67
all 68
all 69
* 20 11
* 20 8
* 20 0
+ 72 73
= 71 74
all 75
all 76
all 77
* 21 0
+ 73 62
= 79 80
all 81
all 82
all 83
* 72 0
* 20 62
= 85 86
all 87
all 88
all 89
= 62 8
bot
imp 91 92
all 93
imp 94 92
all 95
= 58 8
imp 97 92
all 98
imp 99 92
all 100
= 62 1
imp 102 92
all 103
imp 104 92
all 105
= 11 8
imp 107 92
all 108
imp 109 92
all 110
= 5 8
imp 112 92
all 113
imp 114 92
all 115
= 8 0
= 28 8
imp 118 92
all 119
imp 120 92
imp 117 121
all 122
all 123
v n3
+ 125 0
= 126 20
imp 127 92
all 128
imp 129 92
= 126 8
imp 131 92
all 132
imp 133 92
imp 121 134
imp 130 135
all 136
all 137
all 138
v n4
+ 140 0
= 141 125
imp 142 92
all 143
imp 144 92
+ 140 20
+ 146 0
+ 125 8
= 147 148
imp 149 92
all 150
imp 151 92
imp 121 152
imp 145 153
all 154
all 155
all 156
all 157
* 140 20
+ 159 0
* 125 8
= 160 161
imp 162 92
all 163
imp 164 92
imp 121 165
imp 145 166
all 167
all 168
all 169
all 170
+ 148 0
= 172 21
imp 173 92
all 174
imp 175 92
imp 176 130
all 177
all 178
all 179
s 20
+ 181 0
= 182 9
imp 183 92
all 184
imp 185 92
imp 121 186
all 187
all 188
= 10 8
imp 190 92
all 191
imp 192 92
imp 193 92
all 194
= 182 8
imp 196 92
all 197
imp 198 92
imp 117 92
imp 199 200
all 201
all 202
= 0 1
imp 204 92
s 0
= 8 206
imp 207 92
all 208
imp 209 92
imp 205 210
all 211
imp 121 92
= 11 20
imp 214 92
all 215
imp 216 92
imp 213 217
all 218
all 219
imp 200 199
imp 121 221
all 222
all 223
imp 217 117
imp 121 225
all 226
all 227
= 11 1
imp 229 204
all 230
all 231
* 20 206
* 8 206
= 233 234
imp 235 40
imp 130 236
all 237
all 238
all 239
all 236
all 241
all 242
imp 229 92
all 244
imp 245 92
imp 246 204
all 247
= 62 20
imp 249 92
all 250
imp 251 92
imp 252 252
imp 105 253
all 254
imp 255 92
imp 95 256
imp 257 92
imp 258 92
imp 105 259
imp 260 92
all 261
+ 54 0
= 263 8
imp 264 92
all 265
imp 266 92
imp 267 210
all 268
= 263 9
imp 270 92
all 271
imp 272 92
all 273
s 125
= 10 275
imp 276 92
all 277
imp 278 92
* 275 0
+ 280 8
= 281 20
imp 282 92
all 283
imp 284 92
imp 285 92
imp 279 286
imp 287 92
imp 288 92
all 289
imp 290 92
all 291
all 292
= 10 125
imp 294 92
all 295
imp 296 92
+ 72 0
= 298 125
imp 299 92
imp 297 300
imp 301 92
imp 302 92
all 303
imp 304 92
imp 305 92
all 306
imp 307 92
imp 267 308
all 309
all 310
= 20 1
= 0 125
imp 312 313
= 263 125
imp 315 92
all 316
imp 317 92
* 125 0
+ 319 8
= 320 140
imp 321 92
all 322
imp 323 92
imp 324 92
imp 297 325
imp 326 92
imp 318 327
imp 328 92
imp 314 329
imp 330 92
imp 302 331
all 332
all 333
all 334
all 335
= 8 1
= 0 20
imp 337 338
= 263 20
imp 340 92
all 341
imp 342 92
= 10 20
imp 344 92
all 345
imp 346 92
+ 73 8
= 348 125
imp 349 92
all 350
imp 351 92
imp 352 92
imp 347 353
imp 354 92
imp 343 355
imp 356 92
imp 339 357
imp 358 92
imp 359 92
all 360
imp 361 92
all 362
all 363
imp 186 121
all 365
all 366
= 62 125
imp 368 92
all 369
imp 370 92
= 62 140
imp 372 92
all 373
imp 374 92
imp 371 252
imp 375 376
all 377
imp 378 92
imp 252 379
imp 380 92
imp 381 92
imp 371 382
imp 383 92
imp 375 252
imp 371 385
all 386
imp 387 92
imp 371 388
imp 389 92
imp 390 92
imp 252 391
imp 392 92
imp 384 393
all 394
all 395
all 396
= 319 20
imp 398 92
all 399
imp 400 92
= 319 21
imp 402 92
all 403
imp 404 92
= 319 8
imp 406 92
all 407
imp 408 92
imp 405 409
imp 401 410
all 411
all 412
all 413
imp 405 401
imp 409 415
all 416
all 417
all 418
+ 20 161
+ 1 319
= 420 421
imp 422 92
all 423
imp 424 92
imp 425 92
all 426
imp 427 92
= 73 8
imp 429 92
all 430
imp 431 92
imp 428 432
all 433
all 434
v n5
* 436 8
+ 140 437
* 436 0
+ 125 439
= 438 440
imp 441 92
all 442
imp 443 92
imp 444 92
all 445
imp 446 92
+ 125 437
+ 20 439
= 448 449
imp 450 92
all 451
imp 452 92
imp 453 92
all 454
imp 455 92
= 438 449
imp 457 92
all 458
imp 459 92
imp 460 92
all 461
imp 462 92
imp 456 463
imp 447 464
all 465
all 466
all 467
all 468
* 140 8
+ 125 470
* 140 0
+ 20 472
= 471 473
imp 474 92
all 475
imp 476 92
imp 477 92
all 478
imp 479 92
+ 20 470
+ 125 472
= 481 482
imp 483 92
all 484
imp 485 92
imp 486 92
all 487
imp 488 92
imp 480 489
all 490
all 491
all 492
= 472 125
imp 494 92
all 495
imp 496 92
imp 480 456
imp 497 498
all 499
all 500
all 501
all 502
imp 432 428
all 504
all 505
= 62 436
imp 507 92
all 508
imp 509 92
imp 510 252
imp 375 511
all 512
imp 513 92
imp 375 514
imp 515 92
imp 516 92
imp 371 517
imp 518 92
imp 371 511
all 520
imp 521 92
imp 375 522
imp 523 92
imp 524 92
imp 252 525
imp 526 92
imp 519 527
imp 447 528
all 529
all 530
all 531
all 532
imp 312 337
= 10 140
imp 535 92
all 536
imp 537 92
* 125 20
+ 539 0
= 540 140
imp 541 92
imp 538 542
imp 543 92
imp 544 92
all 545
imp 546 92
imp 318 547
imp 548 92
imp 534 549
imp 550 92
imp 302 551
all 552
all 553
all 554
all 555
imp 337 204
imp 343 305
imp 558 92
imp 557 559
imp 560 92
imp 561 92
all 562
imp 563 92
all 564
all 565
imp 213 347
all 567
all 568
s 140
+ 570 0
s 436
= 571 572
imp 573 92
all 574
imp 575 92
* 570 8
+ 577 125
= 578 436
* 570 0
+ 580 20
= 581 436
imp 582 217
imp 579 583
imp 576 584
all 585
all 586
all 587
all 588
all 589
all 590
+ 275 0
= 592 436
imp 593 92
all 594
imp 595 92
* 140 125
+ 597 20
= 598 436
imp 599 92
imp 596 600
imp 601 92
= 10 436
imp 603 92
all 604
imp 605 92
+ 470 0
= 607 436
imp 608 92
imp 606 609
imp 610 92
= 125 8
= 20 0
imp 613 92
imp 612 614
imp 615 92
imp 611 616
imp 602 617
all 618
all 619
all 620
all 621
all 622
all 623
imp 331 302
imp 551 625
imp 318 626
all 627
all 628
all 629
all 630
imp 331 299
imp 551 632
all 633
all 634
all 635
all 636
+ 140 319
= 420 638
imp 639 92
all 640
imp 641 92
imp 642 92
all 643
imp 644 92
imp 359 645
all 646
all 647
all 648
= 125 1
= 8 20
imp 650 651
= 263 140
imp 653 92
all 654
imp 655 92
= 182 140
imp 657 92
all 658
imp 659 92
+ 472 20
= 661 125
imp 662 92
all 663
imp 664 92
imp 665 92
imp 660 666
imp 667 92
imp 656 668
imp 669 92
imp 652 670
imp 671 92
imp 510 385
all 673
imp 674 92
imp 371 675
imp 676 92
imp 677 92
imp 375 678
imp 679 92
imp 527 680
imp 672 681
all 682
all 683
all 684
all 685
= 28 125
imp 687 92
all 688
imp 689 92
imp 384 92
all 691
imp 692 92
imp 690 693
all 694
all 695
all 696
all 693
all 698
imp 432 409
imp 401 700
all 701
all 702
all 703
* 539 0
= 705 161
imp 706 92
all 707
imp 708 92
imp 432 709
all 710
all 711
all 712
imp 312 92
imp 709 432
imp 714 715
all 716
all 717
all 718
= 319 436
imp 720 92
all 721
imp 722 92
= 319 140
imp 724 92
all 725
imp 726 92
v n6
= 62 728
imp 729 92
all 730
imp 731 92
imp 510 375
imp 732 733
all 734
imp 735 92
imp 727 736
imp 737 92
imp 738 92
imp 723 739
imp 740 92
* 20 436
= 62 742
imp 743 92
all 744
imp 745 92
* 20 140
= 62 747
imp 748 92
all 749
imp 750 92
* 20 125
= 62 752
imp 753 92
all 754
imp 755 92
imp 751 756
imp 746 757
imp 741 758
all 759
all 760
all 761
all 762
all 763
imp 117 432
all 765
all 766
= 0 54
imp 252 768
imp 371 769
all 770
= 58 20
imp 772 92
all 773
imp 774 92
= 62 54
imp 776 92
all 777
imp 778 92
imp 252 779
imp 371 780
all 781
imp 782 92
imp 100 783
imp 784 92
imp 785 92
imp 775 786
imp 787 92
imp 771 788
all 789
all 790
= 319 72
imp 792 92
all 793
imp 794 92
imp 401 795
all 796
all 797
all 798
imp 371 768
imp 252 800
all 801
= 62 539
imp 803 92
all 804
imp 805 92
imp 806 371
imp 371 806
imp 808 92
imp 807 809
imp 810 92
imp 802 811
all 812
all 813
all 814
imp 375 768
imp 252 816
all 817
imp 806 252
imp 252 806
imp 820 92
imp 819 821
imp 822 92
imp 818 823
all 824
all 825
all 826
imp 375 769
all 828
imp 771 829
imp 401 830
all 831
all 832
all 833
imp 771 802
all 835
all 836
= 28 72
imp 838 92
all 839
imp 840 92
imp 267 841
all 842
all 843
imp 205 121
imp 432 845
all 846
all 847
= 51 8
imp 849 92
all 850
imp 851 92
imp 852 204
all 853
imp 252 117
imp 432 855
all 856
all 857
imp 779 768
all 859
imp 510 800
all 861
imp 829 862
imp 432 863
imp 497 864
all 865
all 866
all 867
all 868
= 73 140
imp 870 92
all 871
imp 872 92
= 73 125
imp 874 92
all 875
imp 876 92
imp 375 371
imp 510 878
all 879
imp 880 92
imp 877 881
imp 882 92
imp 883 92
imp 873 884
imp 885 92
* 8 20
* 887 0
* 8 140
= 888 889
imp 890 92
all 891
imp 892 92
* 8 125
= 888 894
imp 895 92
all 896
imp 897 92
all 758
imp 899 92
imp 898 900
imp 901 92
imp 902 92
imp 893 903
imp 904 92
imp 886 905
all 906
all 907
all 908
all 909
+ 125 20
= 911 11
imp 613 912
imp 612 913
all 914
all 915
all 916
all 917
= 206 263
all 919
* 1 20
+ 921 0
= 8 922
imp 117 923
all 924
all 925
all 926
+ 728 436
= 928 20
+ 140 125
= 930 8
* 728 0
+ 932 140
+ 439 125
+ 933 934
= 935 348
imp 931 936
imp 929 937
all 938
all 939
all 940
all 941
all 942
all 943
all 944
all 300
imp 946 92
imp 561 947
all 948
all 949
all 950
= 571 125
imp 952 92
all 953
imp 954 92
s 146
+ 956 0
= 957 148
imp 958 92
all 959
imp 960 92
imp 121 961
imp 955 962
all 963
all 964
all 965
all 966
* 20 9
= 592 968
imp 969 92
all 970
imp 971 92
imp 561 972
imp 343 973
all 974
all 975
all 976
imp 199 92
imp 978 217
all 979
all 980
s 159
+ 982 0
= 983 161
imp 984 92
all 985
imp 986 92
imp 121 987
imp 343 988
imp 955 989
all 990
all 991
all 992
all 993
= 62 597
imp 995 92
all 996
imp 997 92
imp 998 769
all 999
imp 771 1000
imp 829 1001
all 1002
all 1003
all 1004
imp 375 800
all 1006
imp 510 769
all 1008
* 436 140
= 62 1010
imp 1011 92
all 1012
imp 1013 92
imp 806 768
imp 1014 1015
all 1016
imp 829 1017
imp 1009 1018
imp 1007 1019
imp 862 1020
all 1021
all 1022
all 1023
all 1024
= 72 140
imp 874 771
imp 1026 1027
imp 318 1028
imp 741 1029
all 1030
all 1031
all 1032
all 1033
all 1034
= 8 54
imp 1036 338
imp 561 1037
all 1038
all 1039
all 1040
= 592 20
imp 1042 92
all 1043
imp 1044 92
s 161
+ 1046 0
= 1047 72
imp 1048 92
all 1049
imp 1050 92
imp 267 1051
imp 1045 1052
all 1053
all 1054
all 1055
+ 20 140
+ 125 1
+ 1057 1058
s 1059
+ 1060 0
+ 1 125
+ 140 8
+ 1062 1063
= 1061 1064
imp 1065 92
all 1066
imp 1067 92
imp 199 1068
all 1069
all 1070
all 1071
all 1072
imp 1073 92
imp 1056 1074
imp 1075 92
imp 1076 92
imp 1041 1077
imp 1078 92
v n11
= 62 1080
imp 1081 92
all 1082
imp 1083 92
v n9
= 62 1085
imp 1086 92
all 1087
imp 1088 92
imp 1089 768
imp 1084 1090
all 1091
v n10
= 62 1093
imp 1094 92
all 1095
imp 1096 92
v n8
= 62 1098
imp 1099 92
all 1100
imp 1101 92
imp 1102 768
imp 1097 1103
all 1104
= 932 1093
imp 1106 92
all 1107
imp 1108 92
v n7
= 932 1110
imp 1111 92
all 1112
imp 1113 92
= 62 1110
imp 1115 92
all 1116
imp 1117 92
imp 1102 1118
imp 1084 1119
all 1120
imp 1121 92
imp 1114 1122
imp 1123 92
imp 1124 92
imp 1109 1125
imp 1126 92
= 439 1085
imp 1128 92
all 1129
imp 1130 92
= 439 1098
imp 1132 92
all 1133
imp 1134 92
imp 1089 732
imp 1097 1136
all 1137
imp 1138 92
imp 1135 1139
imp 1140 92
imp 1141 92
imp 1131 1142
imp 1143 92
= 263 728
imp 1145 92
all 1146
imp 1147 92
= 263 436
imp 1149 92
all 1150
imp 1151 92
* 436 125
= 1153 1085
= 159 1098
= 470 1110
= 439 728
* 728 436
* 1158 0
* 1093 1085
= 1159 1160
imp 1161 92
all 1162
imp 1163 92
* 1098 1110
= 1159 1165
imp 1166 92
all 1167
imp 1168 92
* 1080 1093
= 62 1170
imp 1171 92
all 1172
imp 1173 92
* 1085 1098
= 62 1175
imp 1176 92
all 1177
imp 1178 92
* 1110 728
= 62 1180
imp 1181 92
all 1182
imp 1183 92
imp 1179 1184
imp 1174 1185
all 1186
imp 1187 92
imp 1169 1188
imp 1189 92
imp 1190 92
imp 1164 1191
imp 1192 92
imp 1193 92
imp 1017 1194
imp 1195 92
imp 1157 1196
imp 1156 1197
imp 1155 1198
imp 1154 1199
imp 1152 1200
imp 1148 1201
imp 1144 1202
imp 1127 1203
imp 1105 1204
imp 1092 1205
all 1206
all 1207
all 1208
all 1209
all 1210
all 1211
all 1212
all 1213
all 1214
all 1215
hyp
imp 732 816
all 1218
imp 510 816
all 1220
imp 732 769
all 1222
= 62 1158
imp 1224 92
all 1225
imp 1226 92
= 62 159
imp 1228 92
all 1229
imp 1230 92
imp 1231 768
imp 1227 1232
all 1233
imp 1009 1234
imp 1223 1235
imp 1221 1236
imp 1219 1237
imp 1118 800
all 1239
imp 732 800
all 1241
imp 1118 769
all 1243
imp 1184 1015
all 1245
imp 1223 1246
imp 1244 1247
imp 1242 1248
imp 1240 1249
all 1250
imp 1102 800
all 1252
imp 1102 769
all 1254
* 1098 140
= 62 1256
imp 1257 92
all 1258
imp 1259 92
imp 1260 1015
all 1261
imp 829 1262
imp 1255 1263
imp 1007 1264
imp 1253 1265
all 1266
all 1267
spec 1024 125 1217
spec 1268 20 1269
spec 1251 8 1270
spec 1238 0 1271
= 73 1098
imp 1273 92
all 1274
imp 1275 92
= 472 1093
imp 1277 92
all 1278
imp 1279 92
= 439 1080
imp 1281 92
all 1282
imp 1283 92
v n12
= 62 1285
imp 1286 92
all 1287
imp 1288 92
imp 1289 769
all 1290
imp 1291 1219
imp 409 1292
imp 1284 1293
= 932 1285
imp 1295 92
all 1296
imp 1297 92
v n13
= 62 1299
imp 1300 92
all 1301
imp 1302 92
imp 1303 769
all 1304
imp 1305 1240
imp 432 1306
imp 1298 1307
all 1308
* 1110 0
= 1310 125
imp 1311 92
all 1312
imp 1313 92
imp 829 1253
imp 432 1315
imp 1314 1316
all 1317
all 1318
spec 868 125 1217
spec 1319 1085 1320
spec 1309 8 1321
spec 1294 1110 1322
* 125 436
= 1324 1085
spec 1278 436 1217
* 140 728
= 1327 0
* 728 140
= 0 1329
* 0 728
= 932 1331
spec 69 436 1217
spec 1332 125 1333
refl 1153
law 1335
subst 1330 1153 1324 1334 1336
subst 1328 1153 1085 1217 1337
mp 1325 1326 1338
intro 1339
mp 1280 1323 1340
= 889 1110
spec 1274 140 1217
= 742 0
* 436 20
= 0 1345
* 0 436
= 439 1347
spec 69 140 1217
spec 1348 8 1349
refl 470
law 1351
subst 1346 470 889 1350 1352
subst 1344 470 1110 1217 1353
mp 1342 1343 1354
intro 1355
mp 1276 1341 1356
mp 1092 1357 1217
mp 862 1272 1358
= 932 1085
imp 1360 92
all 1361
imp 1362 92
imp 1097 1118
imp 1084 1364
all 1365
imp 1366 92
imp 1363 1367
imp 1368 92
imp 1369 92
imp 1109 1370
imp 1371 92
imp 1132 1009
imp 1154 1373
imp 1148 1374
imp 1372 1375
= 1310 1080
imp 1377 92
all 1378
imp 1379 92
= 1310 1093
imp 1381 92
all 1382
imp 1383 92
imp 1084 1102
imp 1289 1385
all 1386
imp 1387 92
imp 1384 1388
imp 1389 92
imp 1390 92
imp 1380 1391
imp 1392 92
= 263 1110
imp 1394 92
all 1395
imp 1396 92
* 728 8
= 1398 1093
imp 1360 771
imp 1399 1400
imp 1397 1401
imp 1393 1402
all 1403
= 319 1285
imp 1405 92
all 1406
imp 1407 92
= 319 1080
imp 1409 92
all 1410
imp 1411 92
imp 1289 375
imp 1303 1413
all 1414
imp 1415 92
imp 1412 1416
imp 1417 92
imp 1418 92
imp 1408 1419
imp 1420 92
= 72 1080
= 73 1093
imp 1423 771
imp 1422 1424
imp 318 1425
imp 1421 1426
all 1427
all 1428
= 319 1299
imp 1430 92
all 1431
imp 1432 92
v n14
= 62 1434
imp 1435 92
all 1436
imp 1437 92
imp 1438 733
all 1439
imp 1440 92
imp 727 1441
imp 1442 92
imp 1443 92
imp 1433 1444
imp 1445 92
= 72 1285
imp 1447 1027
imp 318 1448
imp 1446 1449
all 1450
all 1451
all 1452
spec 1034 1098 1217
spec 1453 1110 1454
spec 1429 140 1455
spec 1404 20 1456
spec 1376 8 1457
mp 1144 1458 1217
mp 1152 1459 1217
mp 1155 1460 1217
mp 1156 1461 1217
mp 1007 1359 1462
= 1310 1098
imp 1464 92
all 1465
imp 1466 92
imp 1089 1102
imp 1289 1468
all 1469
imp 1470 92
imp 1467 1471
imp 1472 92
imp 1473 92
imp 1380 1474
imp 1475 92
= 1329 1093
imp 1111 1223
imp 1477 1478
imp 1397 1479
imp 1476 1480
* 1098 0
= 1482 1285
imp 1483 92
all 1484
imp 1485 92
= 1482 1085
imp 1487 92
all 1488
imp 1489 92
imp 1097 1089
imp 1303 1491
all 1492
imp 1493 92
imp 1490 1494
imp 1495 92
imp 1496 92
imp 1486 1497
imp 1498 92
= 263 1098
imp 1500 92
all 1501
imp 1502 92
* 1110 8
= 1504 1080
imp 1464 771
imp 1505 1506
imp 1503 1507
imp 1499 1508
all 1509
= 319 1093
imp 1511 92
all 1512
imp 1513 92
imp 1084 375
imp 1438 1515
all 1516
imp 1517 92
imp 1514 1518
imp 1519 92
imp 1520 92
imp 1433 1521
imp 1522 92
= 73 1085
imp 1524 771
imp 1447 1525
imp 318 1526
imp 1523 1527
all 1528
all 1529
= 319 1434
imp 1531 92
all 1532
imp 1533 92
v n15
= 62 1535
imp 1536 92
all 1537
imp 1538 92
imp 1539 733
all 1540
imp 1541 92
imp 727 1542
imp 1543 92
imp 1544 92
imp 1534 1545
imp 1546 92
= 72 1299
imp 1548 1027
imp 318 1549
imp 1547 1550
all 1551
all 1552
all 1553
spec 1034 1085 1217
spec 1554 728 1555
spec 1530 436 1556
spec 1510 125 1557
spec 1481 0 1558
mp 1127 1559 1217
mp 1148 1560 1217
mp 1154 1561 1217
mp 1157 1562 1217
mp 1009 1463 1563
= 319 1085
imp 1565 92
all 1566
imp 1567 92
imp 1084 769
all 1569
imp 1570 862
imp 432 1571
imp 1280 1572
imp 1291 1242
imp 432 1574
imp 1284 1575
all 1576
= 932 125
imp 1578 92
all 1579
imp 1580 92
imp 829 1240
imp 432 1582
imp 1581 1583
all 1584
all 1585
spec 868 20 1217
spec 1586 1098 1587
spec 1577 0 1588
spec 1573 728 1589
= 747 1098
spec 1566 140 1217
= 1324 0
= 0 1153
spec 1348 20 1349
refl 159
law 1596
subst 1594 159 747 1595 1597
subst 1593 159 1098 1217 1598
mp 1591 1592 1599
intro 1600
mp 1568 1590 1601
= 1347 728
spec 1116 436 1217
* 8 728
= 1605 0
= 0 1398
spec 1332 0 1333
refl 439
law 1609
subst 1607 439 1347 1608 1610
subst 1606 439 728 1217 1611
mp 1603 1604 1612
intro 1613
mp 1118 1602 1614
mp 1105 1615 1217
mp 829 1564 1616
mp 1017 1217 1617
* 1285 1080
= 62 1619
imp 1620 92
all 1621
imp 1622 92
= 62 1160
imp 1624 92
all 1625
imp 1626 92
imp 1627 252
imp 1623 1628
all 1629
imp 1630 92
imp 1179 1631
imp 1632 92
imp 1633 92
imp 1174 1634
imp 1635 92
* 1010 54
* 1158 54
= 1638 0
* 140 436
= 0 1158
spec 1332 140 1333
refl 1010
law 1643
subst 1641 1010 1640 1642 1644
* 1640 54
spec 56 1640 1217
= 1638 55
refl 1637
law 1649
subst 1648 1010 1640 1642 1650
subst 1639 1646 1640 1647 1651
subst 1639 1640 1010 1645 1652
* 1180 54
* 1654 0
= 1655 1170
imp 1656 92
all 1657
imp 1658 92
= 1655 8
imp 1660 92
all 1661
imp 1662 92
* 1165 54
= 62 1664
imp 1665 92
all 1666
imp 1667 92
imp 252 1668
imp 1623 1669
all 1670
imp 1671 92
imp 1663 1672
imp 1673 92
imp 1674 92
imp 1659 1675
imp 1676 92
* 1010 62
* 1158 72
= 1679 0
* 470 439
* 1345 1398
= 1682 0
* 1110 439
* 1098 1398
= 1685 1482
refl 1684
law 1687
subst 1686 439 728 1217 1688
* 0 1398
= 1682 1690
refl 1681
law 1692
subst 1691 470 1110 1217 1693
subst 1683 1684 1180 1689 1694
* 8 1640
* 0 1696
= 0 1682
* 889 1347
* 742 1605
= 1700 0
* 0 1640
* 8 1702
* 436 728
* 8 1704
* 20 1705
= 1706 0
* 67 1640
* 8 73
= 888 1709
spec 89 0 1217
spec 88 8 1711
spec 1710 1640 1712
* 62 1640
* 72 1704
* 0 1704
= 1715 1716
* 0 20
= 73 1718
spec 69 8 1217
spec 1719 0 1720
refl 1714
law 1722
subst 1717 62 67 1721 1723
= 0 1715
* 161 0
* 125 62
= 1726 1727
all 1728
spec 89 8 1217
spec 1729 0 1730
spec 87 1640 1731
subst 1725 1714 1703 1732 1723
subst 1707 1714 1708 1724 1733
subst 1707 1708 1697 1713 1734
* 140 1347
* 8 1736
* 436 1605
* 20 1738
= 1739 73
= 1738 0
* 0 140
* 1742 436
* 8 436
* 1744 0
* 8 439
= 1745 1746
spec 88 140 1711
spec 1747 436 1748
* 472 436
* 437 728
= 1751 1331
spec 1348 0 1349
refl 1750
law 1754
subst 1752 472 1742 1753 1755
= 0 1751
* 437 0
* 436 62
= 1758 1759
* 1398 0
* 728 62
= 1761 1762
all 1763
spec 89 140 1217
spec 1764 0 1765
spec 1760 436 1766
subst 1757 1750 1736 1767 1755
subst 1741 1750 1743 1756 1768
subst 1741 1743 1702 1749 1769
refl 1737
law 1771
subst 1740 1736 1702 1770 1772
* 742 0
* 20 439
= 1774 1775
spec 1729 140 1730
spec 1776 1347 1777
subst 1701 1737 1703 1773 1778
subst 1701 1703 1697 1735 1779
* 889 439
* 742 1398
= 1782 1774
refl 1781
law 1784
subst 1783 439 1347 1608 1785
subst 1691 470 889 1350 1693
subst 1683 1781 1699 1786 1787
subst 1683 1699 1697 1780 1788
subst 1698 1681 1697 1789 1693
* 1640 67
* 1704 887
= 1792 0
* 0 1744
* 140 1794
* 20 728
* 8 1796
* 436 1797
= 1798 0
* 140 1744
* 0 1800
* 436 1796
* 8 1802
= 1803 62
= 1802 0
* 889 436
spec 1776 436 1777
* 470 436
* 1345 728
= 1809 1331
refl 1808
law 1811
subst 1810 470 889 1350 1812
= 0 1809
* 1345 0
* 436 73
= 1815 1816
spec 1764 8 1765
spec 1817 436 1818
subst 1814 1808 1800 1819 1812
subst 1805 1808 1806 1813 1820
subst 1805 1806 1696 1807 1821
refl 1801
law 1823
subst 1804 1800 1696 1822 1824
* 1742 1744
spec 1747 1744 1748
* 472 1744
* 437 1796
* 0 1796
= 1829 1830
refl 1828
law 1832
subst 1831 472 1742 1753 1833
= 0 1829
spec 1760 1744 1766
subst 1835 1828 1795 1836 1833
subst 1799 1828 1826 1834 1837
subst 1799 1826 1801 1827 1838
subst 1799 1801 1697 1825 1839
* 436 67
* 140 1841
* 728 887
* 436 1843
= 1844 439
= 1843 0
* 0 437
* 728 20
* 8 1848
= 1849 62
spec 1332 8 1333
refl 1847
law 1852
subst 1850 437 1744 1851 1853
* 1347 8
* 1605 0
* 8 932
= 1856 1857
spec 88 436 1711
spec 1858 8 1859
* 439 8
* 1398 20
= 1862 1718
refl 1861
law 1864
subst 1863 439 1347 1608 1865
= 0 1862
* 1504 0
* 1110 62
= 1868 1869
all 1870
spec 89 436 1217
spec 1871 0 1872
spec 1763 8 1873
subst 1867 1861 1841 1874 1865
subst 1846 1861 1855 1866 1875
subst 1846 1855 1847 1860 1876
subst 1846 1847 1794 1854 1877
refl 1842
law 1879
subst 1845 1841 1794 1878 1880
* 1704 0
* 436 932
= 1882 1883
spec 1764 436 1765
spec 1884 67 1885
subst 1793 1842 1795 1881 1886
subst 1793 1795 1697 1840 1887
* 1640 62
* 1704 72
= 1890 1882
refl 1889
law 1892
subst 1891 62 67 1721 1893
* 0 72
= 1679 1895
refl 1678
law 1897
subst 1896 1010 1640 1642 1898
subst 1680 1889 1791 1894 1899
subst 1680 1791 1697 1888 1900
subst 1680 1697 1681 1790 1901
subst 1680 1681 1180 1695 1902
* 1180 539
= 1655 1904
imp 1905 92
all 1906
imp 1907 92
* 1165 597
= 62 1909
imp 1910 92
all 1911
imp 1912 92
imp 1913 1668
imp 252 1914
all 1915
imp 1916 92
imp 1908 1917
imp 1918 92
imp 1919 92
imp 1663 1920
imp 1921 92
* 1010 539
* 1158 597
= 1924 0
* 1153 159
* 1329 1153
= 1927 0
* 1085 159
* 1093 1153
* 1093 0
= 1930 1931
refl 1929
law 1933
subst 1932 159 1098 1217 1934
* 0 1153
= 1927 1936
refl 1926
law 1938
subst 1937 1153 1085 1217 1939
subst 1928 1929 1175 1935 1940
* 125 1640
* 20 1942
= 0 1927
* 1324 747
* 1327 1324
= 1946 0
* 20 1640
* 125 1948
* 125 1704
* 140 1950
= 1951 0
* 752 1640
* 125 140
* 1954 0
* 125 472
= 1955 1956
* 470 0
* 140 62
= 1958 1959
all 1960
spec 89 20 1217
spec 1961 125 1962
spec 1957 1640 1963
* 539 1640
* 597 1704
= 1966 1716
= 472 1742
spec 69 125 1217
spec 1968 20 1969
refl 1965
law 1971
subst 1967 539 752 1970 1972
= 0 1966
* 597 0
* 140 319
= 1975 1976
all 1760
spec 89 125 1217
spec 1978 20 1979
spec 1977 1640 1980
subst 1974 1965 1949 1981 1972
subst 1952 1965 1953 1973 1982
subst 1952 1953 1943 1964 1983
* 436 747
* 125 1985
* 728 1324
* 140 1987
= 1988 472
= 1987 0
* 20 1010
* 125 1158
= 1992 319
refl 1991
law 1994
subst 1993 1010 1640 1642 1995
* 742 140
* 125 728
* 1998 0
* 125 932
= 1999 2000
spec 1961 436 1962
spec 2001 140 2002
* 1345 140
* 728 125
* 2005 436
= 2006 1347
spec 1332 20 1333
refl 2004
law 2009
subst 2007 1345 742 2008 2010
= 0 2006
* 2005 0
* 728 319
= 2013 2014
spec 1871 20 1872
spec 2015 140 2016
subst 2012 2004 1985 2017 2010
subst 1990 2004 1997 2011 2018
subst 1990 1997 1991 2003 2019
subst 1990 1991 1948 1996 2020
refl 1986
law 2022
subst 1989 1985 1948 2021 2023
* 1327 0
* 140 932
= 2025 2026
spec 1978 436 1979
spec 2027 747 2028
subst 1947 1986 1949 2024 2029
subst 1947 1949 1943 1984 2030
* 1324 159
* 1327 1153
= 2033 2025
refl 2032
law 2035
subst 2034 159 747 1595 2036
subst 1937 1153 1324 1334 1939
subst 1928 2032 1945 2037 2038
subst 1928 1945 1943 2031 2039
subst 1944 1926 1943 2040 1939
* 1640 752
* 1704 1954
= 2043 0
* 20 1324
* 140 2045
* 125 1327
* 436 2047
= 2048 0
* 140 1324
* 20 2050
* 436 1327
* 125 2052
= 2053 319
= 2052 0
* 1954 436
* 1640 0
* 140 439
= 2057 2058
spec 1978 140 1979
spec 2059 436 2060
* 597 436
* 1010 728
= 2063 1331
spec 1348 125 1349
refl 2062
law 2066
subst 2064 597 1954 2065 2067
= 0 2063
* 1010 0
* 436 472
= 2070 2071
spec 1764 125 1765
spec 2072 436 2073
subst 2069 2062 2050 2074 2067
subst 2055 2062 2056 2068 2075
subst 2055 2056 1942 2061 2076
refl 2051
law 2078
subst 2054 2050 1942 2077 2079
* 747 1324
* 1324 0
* 125 439
= 2082 2083
spec 1961 140 1962
spec 2084 1324 2085
* 159 1324
* 1153 1327
* 0 1327
= 2088 2089
refl 2087
law 2091
subst 2090 159 747 1595 2092
= 0 2088
* 1153 0
* 436 319
= 2095 2096
spec 1764 20 1765
spec 2097 1324 2098
subst 2094 2087 2046 2099 2092
subst 2049 2087 2081 2093 2100
subst 2049 2081 2051 2086 2101
subst 2049 2051 1943 2080 2102
* 436 752
* 140 2104
* 728 1954
* 436 2106
= 2107 439
= 2106 0
* 20 1153
* 125 1329
= 2111 319
refl 2110
law 2113
subst 2112 1153 1324 1334 2114
* 742 125
spec 2001 125 2002
* 1345 125
* 2005 140
= 2119 1742
refl 2118
law 2121
subst 2120 1345 742 2008 2122
= 0 2119
spec 2015 125 2016
subst 2124 2118 2104 2125 2122
subst 2109 2118 2116 2123 2126
subst 2109 2116 2110 2117 2127
subst 2109 2110 2045 2115 2128
refl 2105
law 2130
subst 2108 2104 2045 2129 2131
spec 1884 752 1885
subst 2044 2105 2046 2132 2133
subst 2044 2046 1943 2103 2134
* 1640 539
* 1704 597
= 2137 1882
refl 2136
law 2139
subst 2138 539 752 1970 2140
* 0 597
= 1924 2142
refl 1923
law 2144
subst 2143 1010 1640 1642 2145
subst 1925 2136 2042 2141 2146
subst 1925 2042 1943 2135 2147
subst 1925 1943 1926 2041 2148
subst 1925 1926 1175 1941 2149
= 58 597
imp 2151 92
all 2152
imp 2153 92
= 58 72
imp 2155 92
all 2156
imp 2157 92
imp 806 779
imp 1014 2159
all 2160
imp 2161 92
imp 2158 2162
imp 2163 92
imp 2164 92
imp 2154 2165
imp 2166 92
= 58 1010
imp 2168 92
all 2169
imp 2170 92
= 58 539
imp 2172 92
all 2173
imp 2174 92
imp 998 779
imp 1227 2176
all 2177
imp 2178 92
imp 2175 2179
imp 2180 92
imp 2181 92
imp 2171 2182
imp 2183 92
* 8 54
* 2185 0
* 8 1010
= 2186 2187
imp 2188 92
all 2189
imp 2190 92
* 8 539
= 2186 2192
imp 2193 92
all 2194
imp 2195 92
* 20 1158
= 62 2197
imp 2198 92
all 2199
imp 2200 92
* 20 597
= 62 2202
imp 2203 92
all 2204
imp 2205 92
* 20 54
= 62 2207
imp 2208 92
all 2209
imp 2210 92
imp 2206 2211
imp 2201 2212
all 2213
imp 2214 92
imp 2196 2215
imp 2216 92
imp 2217 92
imp 2191 2218
imp 2219 92
imp 2184 2220
= 73 1158
imp 2222 92
all 2223
imp 2224 92
= 73 597
imp 2226 92
all 2227
imp 2228 92
imp 1014 371
imp 1184 2230
all 2231
imp 2232 92
imp 2229 2233
imp 2234 92
imp 2235 92
imp 2225 2236
imp 2237 92
* 8 1158
= 888 2239
imp 2240 92
all 2241
imp 2242 92
* 8 597
= 888 2244
imp 2245 92
all 2246
imp 2247 92
* 20 1180
= 62 2249
imp 2250 92
all 2251
imp 2252 92
= 62 1991
imp 2254 92
all 2255
imp 2256 92
imp 2257 756
imp 2253 2258
all 2259
imp 2260 92
imp 2248 2261
imp 2262 92
imp 2263 92
imp 2243 2264
imp 2265 92
imp 2238 2266
all 2267
= 73 1180
imp 2269 92
all 2270
imp 2271 92
= 62 1165
imp 2273 92
all 2274
imp 2275 92
imp 2276 878
all 2277
imp 2278 92
imp 877 2279
imp 2280 92
imp 2281 92
imp 2272 2282
imp 2283 92
* 8 1180
= 888 2285
imp 2286 92
all 2287
imp 2288 92
* 20 1165
= 62 2290
imp 2291 92
all 2292
imp 2293 92
imp 2294 757
all 2295
imp 2296 92
imp 898 2297
imp 2298 92
imp 2299 92
imp 2289 2300
imp 2301 92
imp 2284 2302
all 2303
all 2304
spec 909 539 1217
spec 2305 62 2306
spec 2268 54 2307
spec 2221 1010 2308
imp 1227 769
all 2310
imp 1227 780
all 2312
imp 2313 92
imp 100 2314
imp 2315 92
imp 2316 92
imp 2171 2317
imp 2318 92
imp 2311 2319
spec 790 539 1217
spec 2320 62 2321
mp 1017 2322 1617
mp 2167 2309 2323
subst 1922 1923 1175 2150 2324
subst 1677 1678 1180 1903 2325
subst 1636 1637 1010 1653 2326
mp 1193 1618 2327
intro 2328
intro 2329
intro 2330
intro 2331
intro 2332
intro 2333
intro 2334
intro 2335
intro 2336
intro 2337
intro 2338
gen 2339
gen 2340
gen 2341
gen 2342
gen 2343
gen 2344
gen 2345
gen 2346
gen 2347
gen 2348
mp 1216 1217 2349
= 62 58
* 54 206
= 234 2352
= 2352 206
= 11 140
imp 2355 92
all 2356
imp 2357 92
* 125 181
= 571 2359
imp 2360 92
all 2361
imp 2362 92
* 54 8
= 0 2364
* 54 9
= 968 2366
= 2364 8
= 2366 9
= 8 125
imp 2369 2370
imp 2368 2371
imp 2367 2372
imp 2365 2373
imp 2363 2374
imp 2358 2375
* 140 275
= 182 2377
imp 2378 92
all 2379
imp 2380 92
* 54 20
= 0 2382
* 54 181
= 2359 2384
= 2382 20
= 2384 181
imp 2387 40
imp 2386 2388
imp 2385 2389
imp 2383 2390
imp 2381 2391
imp 217 2392
all 2393
= 182 125
imp 2395 92
all 2396
imp 2397 92
* 54 125
= 0 2399
* 54 275
= 20 2401
= 2399 125
= 2401 275
imp 2404 612
imp 2403 2405
imp 2402 2406
imp 2400 2407
imp 2398 2408
imp 217 2409
all 2410
all 2411
* 54 570
= 20 2413
= 125 140
= 2413 570
= 140 8
imp 2416 2417
imp 2415 2418
imp 2414 2419
imp 313 2420
imp 2398 2421
imp 217 2422
all 2423
all 2424
all 2425
= 20 140
= 125 436
= 140 572
= 436 8
imp 2429 2430
imp 2428 2431
imp 2427 2432
imp 313 2433
imp 2398 2434
imp 217 2435
all 2436
all 2437
all 2438
all 2439
all 2440
= 28 728
imp 2442 92
all 2443
imp 2444 92
+ 728 0
= 2446 20
imp 2447 92
all 2448
imp 2449 92
+ 1110 0
= 2451 8
imp 2452 92
all 2453
imp 2454 92
= 11 1110
imp 2456 92
all 2457
imp 2458 92
= 728 0
imp 2459 2460
imp 2455 2461
spec 227 436 1217
spec 2462 8 2463
= 182 728
imp 2465 92
all 2466
imp 2467 92
imp 2468 92
= 592 8
imp 2470 92
all 2471
imp 2472 92
imp 2473 92
= 11 125
imp 2475 92
all 2476
imp 2477 92
imp 2474 2478
spec 980 8 1217
spec 2479 436 2480
+ 21 140
+ 2482 728
s 2483
+ 2484 0
= 2485 2483
imp 2486 92
all 2487
imp 2488 92
+ 11 125
+ 2490 436
spec 194 2491 1217
+ 8 140
+ 2493 728
+ 2494 181
+ 2495 0
= 2496 2483
imp 2497 92
all 2498
imp 2499 92
= 2485 2495
imp 2501 92
all 2502
imp 2503 92
+ 911 436
+ 2505 1110
s 2506
+ 2507 0
+ 20 436
+ 2509 1110
+ 2510 275
= 2508 2511
imp 2512 92
all 2513
imp 2514 92
+ 2511 0
= 2516 8
imp 2517 92
all 2518
imp 2519 92
= 2508 8
imp 2521 92
all 2522
imp 2523 92
imp 2520 2524
imp 2515 2525
+ 930 728
+ 2527 1098
s 2528
+ 2529 0
= 2530 20
imp 2531 92
all 2532
imp 2533 92
= 2530 8
imp 2535 92
all 2536
imp 2537 92
imp 121 2538
imp 2534 2539
all 2540
+ 0 125
+ 2542 436
+ 2543 9
s 2491
spec 138 2545 1217
spec 2541 2544 2546
spec 2526 2491 2547
+ 2545 1
= 2549 2544
spec 2502 1 1217
+ 2484 1
= 2552 0
* 1 140
* 54 436
+ 2555 54
+ 2554 2556
+ 2399 2557
+ 921 2558
+ 2364 2559
+ 58 2560
= 0 2495
= 2495 0
* 1 8
+ 2555 1
+ 2554 2565
+ 2399 2566
+ 921 2567
+ 2564 2568
+ 58 2569
* 1 125
* 1 436
+ 2572 54
+ 2554 2573
+ 2571 2574
+ 921 2575
+ 2364 2576
+ 51 2577
+ 2570 2578
+ 2569 2577
= 2580 2560
+ 54 1
= 2582 54
* 54 140
* 54 728
+ 2585 1
+ 2572 2586
+ 2584 2587
+ 2571 2588
+ 921 2589
* 1 728
+ 2591 54
+ 2572 2592
+ 2554 2593
+ 2571 2594
+ 2382 2595
+ 2590 2596
+ 2585 54
+ 2572 2598
+ 2584 2599
+ 2571 2600
+ 2382 2601
= 2597 2602
+ 58 2590
+ 51 2596
+ 2604 2605
+ 58 2602
= 2606 2607
imp 2603 2608
imp 2583 2609
* 54 1110
+ 2611 1
+ 2591 2612
+ 2555 2613
+ 2554 2614
+ 2571 2615
* 1 1110
+ 2617 54
+ 2591 2618
+ 2572 2619
+ 2554 2620
+ 2399 2621
+ 2616 2622
= 2623 8
+ 58 2616
+ 51 2622
+ 2625 2626
+ 58 8
= 2627 2628
imp 2624 2629
imp 2583 2630
all 2631
= 2582 20
* 54 1098
+ 2634 1
+ 2617 2635
+ 2585 2636
+ 2572 2637
+ 2554 2638
* 1 1098
+ 2640 54
+ 2617 2641
+ 2591 2642
+ 2572 2643
+ 2584 2644
+ 2639 2645
= 2646 8
+ 58 2639
+ 51 2645
+ 2648 2649
= 2650 348
imp 2647 2651
imp 2633 2652
all 2653
all 2654
* 54 1085
+ 2656 1
+ 2640 2657
+ 2611 2658
+ 2591 2659
+ 2572 2660
+ 2661 125
= 2662 8
+ 58 2661
+ 51 125
+ 2664 2665
= 2666 348
imp 2663 2667
imp 2633 2668
all 2669
all 2670
all 2671
+ 58 140
+ 2673 2665
= 2674 348
imp 931 2675
imp 2633 2676
all 2677
all 2678
all 2679
all 2680
+ 54 436
= 2682 20
+ 2673 934
= 2684 348
imp 931 2685
imp 2683 2686
all 2687
all 2688
all 2689
all 2690
all 2691
spec 944 54 1217
spec 2692 1 2693
spec 2681 2569 2694
spec 2672 2577 2695
spec 2655 54 2696
spec 2632 2560 2697
spec 2610 0 2698
spec 3 54 1217
mp 2583 2699 2700
+ 2568 2576
= 2702 2559
+ 1 54
= 2704 54
+ 2589 2595
= 2706 2601
+ 51 2589
+ 58 2595
+ 2708 2709
+ 58 2601
= 2710 2711
imp 2707 2712
imp 2705 2713
+ 2615 2621
= 2715 8
+ 51 2615
+ 58 2621
+ 2717 2718
= 2719 2628
imp 2716 2720
imp 2705 2721
all 2722
= 2704 20
+ 2638 2644
= 2725 8
+ 51 2638
+ 58 2644
+ 2727 2728
= 2729 348
imp 2726 2730
imp 2724 2731
all 2732
all 2733
+ 2660 125
= 2735 8
+ 51 2660
+ 58 125
+ 2737 2738
= 2739 348
imp 2736 2740
imp 2724 2741
all 2742
all 2743
all 2744
+ 51 140
+ 2746 2738
= 2747 348
imp 931 2748
imp 2724 2749
all 2750
all 2751
all 2752
all 2753
+ 1 436
= 2755 20
+ 2746 934
= 2757 348
imp 931 2758
imp 2756 2759
all 2760
all 2761
all 2762
all 2763
all 2764
spec 944 1 1217
spec 2765 54 2766
spec 2754 2568 2767
spec 2745 2576 2768
spec 2734 54 2769
spec 2723 2559 2770
spec 2714 8 2771
spec 6 54 1217
mp 2705 2772 2773
+ 2567 2575
= 2775 2558
+ 1 1
= 2777 1
+ 2588 2594
= 2779 2600
+ 51 2588
+ 51 2594
+ 2781 2782
+ 51 2600
= 2783 2784
imp 2780 2785
imp 2778 2786
+ 2614 2620
= 2788 8
+ 51 2614
+ 51 2620
+ 2790 2791
+ 51 8
= 2792 2793
imp 2789 2794
imp 2778 2795
all 2796
= 2777 20
+ 2637 2643
= 2799 8
+ 51 2637
+ 51 2643
+ 2801 2802
= 2803 348
imp 2800 2804
imp 2798 2805
all 2806
all 2807
+ 2659 125
= 2809 8
+ 51 2659
+ 2811 2665
= 2812 348
imp 2810 2813
imp 2798 2814
all 2815
all 2816
all 2817
+ 2746 2665
= 2819 348
imp 931 2820
imp 2798 2821
all 2822
all 2823
all 2824
all 2825
spec 2765 1 2766
spec 2826 2567 2827
spec 2818 2575 2828
spec 2808 1 2829
spec 2797 2558 2830
spec 2787 20 2831
spec 3 1 1217
mp 2778 2832 2833
+ 2566 2574
= 2835 2557
+ 2587 2593
= 2837 2599
+ 58 2587
+ 51 2593
+ 2839 2840
+ 58 2599
= 2841 2842
imp 2838 2843
imp 2583 2844
+ 2613 2619
= 2846 8
+ 58 2613
+ 51 2619
+ 2848 2849
= 2850 2628
imp 2847 2851
imp 2583 2852
all 2853
+ 2636 2642
= 2855 8
+ 58 2636
+ 51 2642
+ 2857 2858
= 2859 348
imp 2856 2860
imp 2633 2861
all 2862
all 2863
+ 2658 125
= 2865 8
+ 58 2658
+ 2867 2665
= 2868 348
imp 2866 2869
imp 2633 2870
all 2871
all 2872
all 2873
spec 2681 2566 2694
spec 2874 2574 2875
spec 2864 54 2876
spec 2854 2557 2877
spec 2845 125 2878
mp 2583 2879 2700
+ 2565 2573
= 2881 2556
+ 2586 2592
= 2883 2598
+ 51 2586
+ 51 2592
+ 2885 2886
+ 51 2598
= 2887 2888
imp 2884 2889
imp 2778 2890
+ 2612 2618
= 2892 8
+ 51 2612
+ 51 2618
+ 2894 2895
= 2896 2793
imp 2893 2897
imp 2778 2898
all 2899
+ 2635 2641
= 2901 8
+ 51 2635
+ 51 2641
+ 2903 2904
= 2905 348
imp 2902 2906
imp 2798 2907
all 2908
all 2909
+ 2657 125
= 2911 8
+ 51 2657
+ 2913 2665
= 2914 348
imp 2912 2915
imp 2798 2916
all 2917
all 2918
all 2919
spec 2826 2565 2827
spec 2920 2573 2921
spec 2910 1 2922
spec 2900 2556 2923
spec 2891 140 2924
mp 2778 2925 2833
+ 58 1
+ 51 54
+ 2927 2928
+ 58 54
= 2929 2930
imp 2705 2931
imp 2583 2932
= 2704 8
= 2929 2628
imp 2934 2935
imp 2583 2936
all 2937
= 2929 348
imp 2934 2939
imp 2633 2940
all 2941
all 2942
= 1062 8
+ 2927 2665
= 2945 348
imp 2944 2946
imp 2633 2947
all 2948
all 2949
all 2950
spec 2681 1 2694
spec 2951 54 2952
spec 2943 54 2953
spec 2938 54 2954
spec 2933 436 2955
mp 2583 2956 2700
mp 2705 2957 2773
mp 2882 2926 2958
mp 2836 2880 2959
mp 2776 2834 2960
mp 2703 2774 2961
mp 2581 2701 2962
= 9 2578
= 2543 2570
+ 2364 2590
= 2494 2966
= 181 0
+ 2966 0
= 2495 2969
imp 2968 2970
imp 2967 2971
= 2510 8
= 275 0
= 2511 11
imp 2974 2975
imp 2973 2976
all 2977
+ 125 728
+ 2979 1098
= 2980 8
+ 2980 20
= 2982 11
imp 613 2983
imp 2981 2984
all 2985
all 2986
spec 917 2543 1217
spec 2987 9 2988
spec 2978 2570 2989
spec 2972 2578 2990
= 2494 0
+ 2572 1
+ 2554 2993
+ 2399 2994
+ 921 2995
+ 2564 2996
+ 58 2997
+ 2571 2566
+ 921 2999
+ 2564 3000
+ 51 3001
+ 2998 3002
+ 2997 3001
= 3004 2569
+ 2591 1
+ 2572 3006
+ 2584 3007
+ 2571 3008
+ 921 3009
+ 2554 2587
+ 2571 3011
+ 921 3012
+ 3010 3013
= 3014 2590
+ 58 3010
+ 51 3013
+ 3016 3017
= 3018 2604
imp 3015 3019
imp 2583 3020
+ 2617 1
+ 2591 3022
+ 2555 3023
+ 2554 3024
+ 2571 3025
+ 2572 2613
+ 2554 3027
+ 2571 3028
+ 3026 3029
= 3030 8
+ 58 3026
+ 51 3029
+ 3032 3033
= 3034 2628
imp 3031 3035
imp 2583 3036
all 3037
+ 2640 1
+ 2617 3039
+ 2585 3040
+ 2572 3041
+ 2554 3042
+ 2591 2636
+ 2572 3044
+ 2554 3045
+ 3043 3046
= 3047 8
+ 58 3043
+ 51 3046
+ 3049 3050
= 3051 348
imp 3048 3052
imp 2633 3053
all 3054
all 3055
* 1 1085
+ 3057 1
+ 2640 3058
+ 2611 3059
+ 2591 3060
+ 2572 3061
+ 3062 125
= 3063 8
+ 58 3062
+ 3065 2665
= 3066 348
imp 3064 3067
imp 2633 3068
all 3069
all 3070
all 3071
spec 2681 2997 2694
spec 3072 3001 3073
spec 3056 54 3074
spec 3038 2569 3075
spec 3021 0 3076
mp 2583 3077 2700
+ 2996 3000
= 3079 2568
+ 3009 3012
= 3081 2589
+ 51 3009
+ 51 3012
+ 3083 3084
= 3085 2708
imp 3082 3086
imp 2778 3087
+ 3025 3028
= 3089 8
+ 51 3025
+ 51 3028
+ 3091 3092
= 3093 2793
imp 3090 3094
imp 2778 3095
all 3096
+ 3042 3045
= 3098 8
+ 51 3042
+ 51 3045
+ 3100 3101
= 3102 348
imp 3099 3103
imp 2798 3104
all 3105
all 3106
+ 3061 125
= 3108 8
+ 51 3061
+ 3110 2665
= 3111 348
imp 3109 3112
imp 2798 3113
all 3114
all 3115
all 3116
spec 2826 2996 2827
spec 3117 3000 3118
spec 3107 1 3119
spec 3097 2568 3120
spec 3088 8 3121
mp 2778 3122 2833
+ 2995 2999
= 3124 2567
+ 3008 3011
= 3126 2588
+ 51 3008
+ 51 3011
+ 3128 3129
= 3130 2781
imp 3127 3131
imp 2778 3132
+ 3024 3027
= 3134 8
+ 51 3024
+ 51 3027
+ 3136 3137
= 3138 2793
imp 3135 3139
imp 2778 3140
all 3141
+ 3041 3044
= 3143 8
+ 51 3041
+ 51 3044
+ 3145 3146
= 3147 348
imp 3144 3148
imp 2798 3149
all 3150
all 3151
+ 3060 125
= 3153 8
+ 51 3060
+ 3155 2665
= 3156 348
imp 3154 3157
imp 2798 3158
all 3159
all 3160
all 3161
spec 2826 2995 2827
spec 3162 2999 3163
spec 3152 1 3164
spec 3142 2567 3165
spec 3133 20 3166
mp 2778 3167 2833
+ 2994 2566
= 3169 2566
+ 3007 2587
= 3171 2587
+ 58 3007
+ 51 2587
+ 3173 3174
= 3175 2839
imp 3172 3176
imp 2583 3177
+ 3023 2613
= 3179 8
+ 58 3023
+ 51 2613
+ 3181 3182
= 3183 2628
imp 3180 3184
imp 2583 3185
all 3186
+ 3040 2636
= 3188 8
+ 58 3040
+ 51 2636
+ 3190 3191
= 3192 348
imp 3189 3193
imp 2633 3194
all 3195
all 3196
+ 3059 125
= 3198 8
+ 58 3059
+ 3200 2665
= 3201 348
imp 3199 3202
imp 2633 3203
all 3204
all 3205
all 3206
spec 2681 2994 2694
spec 3207 2566 3208
spec 3197 54 3209
spec 3187 2566 3210
spec 3178 125 3211
mp 2583 3212 2700
+ 2993 2565
= 3214 2565
+ 3006 2586
= 3216 2586
+ 51 3006
+ 3218 2885
= 3219 2885
imp 3217 3220
imp 2778 3221
+ 3022 2612
= 3223 8
+ 51 3022
+ 3225 2894
= 3226 2793
imp 3224 3227
imp 2778 3228
all 3229
+ 3039 2635
= 3231 8
+ 51 3039
+ 3233 2903
= 3234 348
imp 3232 3235
imp 2798 3236
all 3237
all 3238
+ 3058 125
= 3240 8
+ 51 3058
+ 3242 2665
= 3243 348
imp 3241 3244
imp 2798 3245
all 3246
all 3247
all 3248
spec 2826 2993 2827
spec 3249 2565 3250
spec 3239 1 3251
spec 3230 2565 3252
spec 3222 140 3253
mp 2778 3254 2833
+ 51 1
+ 3256 2927
= 3257 2927
imp 2778 3258
imp 2705 3259
= 2777 8
= 3257 2628
imp 3261 3262
imp 2705 3263
all 3264
= 3257 348
imp 3261 3266
imp 2724 3267
all 3268
all 3269
+ 3256 2738
= 3271 348
imp 2944 3272
imp 2724 3273
all 3274
all 3275
all 3276
spec 2754 1 2767
spec 3277 1 3278
spec 3270 54 3279
spec 3265 1 3280
spec 3260 436 3281
mp 2705 3282 2773
mp 2778 3283 2833
mp 3215 3255 3284
mp 3170 3213 3285
mp 3125 3168 3286
mp 3080 3123 3287
mp 3005 3078 3288
= 436 3002
= 2542 2998
+ 2364 3010
= 2493 3292
+ 3292 0
= 2494 3294
imp 2460 3295
imp 3293 3296
= 2509 8
= 1110 0
= 2510 11
imp 3299 3300
imp 3298 3301
all 3302
= 2979 8
+ 2979 20
= 3305 11
imp 613 3306
imp 3304 3307
all 3308
all 3309
spec 917 2542 1217
spec 3310 436 3311
spec 3303 2998 3312
spec 3297 3002 3313
= 2493 0
+ 2571 2994
+ 921 3316
+ 2564 3317
+ 58 3318
+ 51 2997
+ 3319 3320
+ 3318 2997
= 3322 2997
+ 2554 3007
+ 2571 3324
+ 921 3325
+ 3326 3010
= 3327 3010
+ 58 3326
+ 51 3010
+ 3329 3330
= 3331 3016
imp 3328 3332
imp 2583 3333
+ 2572 3023
+ 2554 3335
+ 2571 3336
+ 3337 3026
= 3338 8
+ 58 3337
+ 51 3026
+ 3340 3341
= 3342 2628
imp 3339 3343
imp 2583 3344
all 3345
+ 2591 3040
+ 2572 3347
+ 2554 3348
+ 3349 3043
= 3350 8
+ 58 3349
+ 51 3043
+ 3352 3353
= 3354 348
imp 3351 3355
imp 2633 3356
all 3357
all 3358
+ 2617 3059
+ 2591 3360
+ 2572 3361
+ 3362 125
= 3363 8
+ 58 3362
+ 3365 2665
= 3366 348
imp 3364 3367
imp 2633 3368
all 3369
all 3370
all 3371
spec 2681 3318 2694
spec 3372 2997 3373
spec 3359 54 3374
spec 3346 2997 3375
spec 3334 0 3376
mp 2583 3377 2700
+ 3317 2996
= 3379 2996
+ 3325 3009
= 3381 3009
+ 51 3325
+ 3383 3083
= 3384 3083
imp 3382 3385
imp 2778 3386
+ 3336 3025
= 3388 8
+ 51 3336
+ 3390 3091
= 3391 2793
imp 3389 3392
imp 2778 3393
all 3394
+ 3348 3042
= 3396 8
+ 51 3348
+ 3398 3100
= 3399 348
imp 3397 3400
imp 2798 3401
all 3402
all 3403
+ 3361 125
= 3405 8
+ 51 3361
+ 3407 2665
= 3408 348
imp 3406 3409
imp 2798 3410
all 3411
all 3412
all 3413
spec 2826 3317 2827
spec 3414 2996 3415
spec 3404 1 3416
spec 3395 2996 3417
spec 3387 8 3418
mp 2778 3419 2833
+ 3316 2995
= 3421 2995
+ 3324 3008
= 3423 3008
+ 51 3324
+ 3425 3128
= 3426 3128
imp 3424 3427
imp 2778 3428
+ 3335 3024
= 3430 8
+ 51 3335
+ 3432 3136
= 3433 2793
imp 3431 3434
imp 2778 3435
all 3436
+ 3347 3041
= 3438 8
+ 51 3347
+ 3440 3145
= 3441 348
imp 3439 3442
imp 2798 3443
all 3444
all 3445
+ 3360 125
= 3447 8
+ 51 3360
+ 3449 2665
= 3450 348
imp 3448 3451
imp 2798 3452
all 3453
all 3454
all 3455
spec 2826 3316 2827
spec 3456 2995 3457
spec 3446 1 3458
spec 3437 2995 3459
spec 3429 20 3460
mp 2778 3461 2833
+ 2994 2994
= 3463 2994
+ 3007 3007
= 3465 3007
+ 51 3007
+ 3467 3173
= 3468 3173
imp 3466 3469
imp 2705 3470
+ 3023 3023
= 3472 8
+ 51 3023
+ 3474 3181
= 3475 2628
imp 3473 3476
imp 2705 3477
all 3478
+ 3040 3040
= 3480 8
+ 51 3040
+ 3482 3190
= 3483 348
imp 3481 3484
imp 2724 3485
all 3486
all 3487
+ 51 3059
+ 3489 2738
= 3490 348
imp 3199 3491
imp 2724 3492
all 3493
all 3494
all 3495
spec 2754 2994 2767
spec 3496 2994 3497
spec 3488 54 3498
spec 3479 2994 3499
spec 3471 125 3500
mp 2705 3501 2773
+ 2993 2993
= 3503 2993
+ 3006 3006
= 3505 3006
+ 3218 3218
= 3507 3218
imp 3506 3508
imp 2778 3509
+ 3022 3022
= 3511 8
+ 3225 3225
= 3513 2793
imp 3512 3514
imp 2778 3515
all 3516
+ 3039 3039
= 3518 8
+ 3233 3233
= 3520 348
imp 3519 3521
imp 2798 3522
all 3523
all 3524
spec 3249 2993 3250
spec 3525 1 3526
spec 3517 2993 3527
spec 3510 140 3528
mp 2778 3529 2833
+ 3256 3256
= 3531 3256
imp 2778 3532
imp 2778 3533
= 3531 2793
imp 3261 3535
imp 2778 3536
all 3537
= 3531 348
imp 3261 3539
imp 2798 3540
all 3541
all 3542
+ 3256 2665
= 3544 348
imp 2944 3545
imp 2798 3546
all 3547
all 3548
all 3549
spec 2826 1 2827
spec 3550 1 3551
spec 3543 1 3552
spec 3538 1 3553
spec 3534 436 3554
mp 2778 3555 2833
mp 2778 3556 2833
mp 3504 3530 3557
mp 3464 3502 3558
mp 3422 3462 3559
mp 3380 3420 3560
mp 3323 3378 3561
= 125 3320
= 0 3319
+ 2364 3326
= 8 3565
= 140 0
+ 3565 0
= 2493 3568
imp 3567 3569
imp 3566 3570
= 436 0
= 2509 11
imp 3572 3573
imp 40 3574
all 3575
spec 917 0 1217
spec 916 125 3577
spec 3576 3319 3578
spec 3571 3320 3579
= 0 3565
= 3565 0
add0 0
law 3583
+ 0 3318
+ 8 3326
= 3586 11
= 3326 0
add0 1
law 3589
+ 1 3317
+ 1 3325
= 3592 5
= 3325 0
+ 1 3316
+ 1 3324
= 3596 5
= 3324 0
+ 1 2994
+ 1 3007
= 3600 5
= 3007 0
+ 1 2993
+ 1 3006
= 3604 5
= 3006 0
= 3006 2
spec 52 436 1217
refl 2993
law 3609
subst 3607 2572 1 3608 3610
subst 3606 2777 1 3590 3611
refl 3603
law 3613
subst 3605 2993 1 3612 3614
+ 0 3006
= 3007 3616
spec 52 140 1217
refl 2994
law 3619
subst 3617 2554 1 3618 3620
subst 3602 3603 2777 3615 3621
subst 3602 2777 1 3590 3622
refl 3599
law 3624
subst 3601 2994 1 3623 3625
+ 0 3007
= 3324 3627
spec 52 125 1217
refl 3316
law 3630
subst 3628 2571 1 3629 3631
subst 3598 3599 2777 3626 3632
subst 3598 2777 1 3590 3633
refl 3595
law 3635
subst 3597 3316 1 3634 3636
+ 0 3324
= 3325 3638
spec 52 20 1217
refl 3317
law 3641
subst 3639 921 1 3640 3642
subst 3594 3595 2777 3637 3643
subst 3594 2777 1 3590 3644
refl 3591
law 3646
subst 3593 3317 1 3645 3647
+ 0 3325
= 3326 3649
spec 52 8 1217
refl 3318
law 3652
subst 3650 2564 1 3651 3653
subst 3588 3591 2777 3648 3654
subst 3588 2777 1 3590 3655
refl 3585
law 3657
subst 3587 3318 1 3656 3658
+ 0 3326
= 3565 3660
spec 59 0 1217
refl 3319
law 3663
subst 3661 58 0 3662 3664
subst 3582 3585 2 3659 3665
subst 3582 2 0 3584 3666
subst 3581 3319 0 3667 3664
mp 3564 3580 3668
+ 2564 3010
= 0 3670
= 3670 0
spec 6 125 1217
+ 1 2997
+ 1 3010
= 3675 5
= 3010 0
+ 1 2996
+ 1 3009
= 3679 5
= 3009 0
+ 1 2995
+ 1 3008
= 3683 5
= 3008 0
add0 125
law 3686
+ 125 2994
+ 140 3007
= 3689 141
refl 3688
law 3691
subst 3690 2994 1 3623 3692
= 3008 3627
spec 59 125 1217
refl 2995
law 3696
subst 3694 2399 125 3695 3697
subst 3685 3688 1058 3693 3698
subst 3685 1058 125 3687 3699
refl 3682
law 3701
subst 3684 2995 125 3700 3702
+ 0 3008
= 3009 3704
refl 2996
law 3706
subst 3705 921 1 3640 3707
subst 3681 3682 1062 3703 3708
subst 3681 1062 125 3673 3709
refl 3678
law 3711
subst 3680 2996 125 3710 3712
+ 0 3009
= 3010 3714
refl 2997
law 3716
subst 3715 2564 1 3651 3717
subst 3677 3678 1062 3713 3718
subst 3677 1062 125 3673 3719
refl 3674
law 3721
subst 3676 2997 125 3720 3722
+ 0 3010
= 3670 3724
spec 52 0 1217
refl 3320
law 3727
subst 3725 51 1 3726 3728
subst 3672 3674 1062 3723 3729
subst 3672 1062 125 3673 3730
subst 3671 3320 125 3731 3728
mp 3563 3669 3732
subst 3315 3321 2998 3562 3733
mp 3291 3314 3734
+ 2564 3013
= 0 3736
= 3736 0
spec 6 436 1217
+ 1 3001
+ 1 3013
= 3741 5
= 3013 0
+ 1 3000
+ 1 3012
= 3745 5
= 3012 0
+ 1 2999
+ 1 3011
= 3749 5
= 3011 0
+ 1 2566
+ 1 2587
= 3753 5
= 2587 0
+ 1 2565
+ 1 2586
= 3757 5
= 2586 0
+ 436 1
add0 436
law 3761
= 2586 2
spec 59 436 1217
refl 2565
law 3765
subst 3763 2555 436 3764 3766
subst 3759 3760 436 3762 3767
refl 3756
law 3769
subst 3758 2565 436 3768 3770
+ 0 2586
= 2587 3772
refl 2566
law 3774
subst 3773 2554 1 3618 3775
subst 3755 3756 2755 3771 3776
subst 3755 2755 436 3739 3777
refl 3752
law 3779
subst 3754 2566 436 3778 3780
+ 0 2587
= 3011 3782
refl 2999
law 3784
subst 3783 2571 1 3629 3785
subst 3751 3752 2755 3781 3786
subst 3751 2755 436 3739 3787
refl 3748
law 3789
subst 3750 2999 436 3788 3790
+ 0 3011
= 3012 3792
refl 3000
law 3794
subst 3793 921 1 3640 3795
subst 3747 3748 2755 3791 3796
subst 3747 2755 436 3739 3797
refl 3744
law 3799
subst 3746 3000 436 3798 3800
+ 0 3012
= 3013 3802
refl 3001
law 3804
subst 3803 2564 1 3651 3805
subst 3743 3744 2755 3801 3806
subst 3743 2755 436 3739 3807
refl 3740
law 3809
subst 3742 3001 436 3808 3810
+ 0 3013
= 3736 3812
refl 3002
law 3814
subst 3813 51 1 3726 3815
subst 3738 3740 2755 3811 3816
subst 3738 2755 436 3739 3817
subst 3737 3002 436 3818 3815
mp 3290 3735 3819
subst 2992 3003 2570 3289 3820
mp 2965 2991 3821
+ 54 8
+ 54 20
= 3824 0
+ 2564 2576
+ 51 3826
+ 2364 3317
+ 51 3828
+ 3827 3829
+ 3826 3828
= 3831 2577
+ 921 2595
+ 2382 3325
+ 3833 3834
= 3835 2596
+ 51 3833
+ 51 3834
+ 3837 3838
= 3839 2605
imp 3836 3840
imp 2778 3841
+ 2571 2621
+ 2399 3336
+ 3843 3844
= 3845 8
+ 51 3843
+ 51 3844
+ 3847 3848
= 3849 2793
imp 3846 3850
imp 2778 3851
all 3852
+ 2554 2644
+ 2584 3348
+ 3854 3855
= 3856 8
+ 51 3854
+ 51 3855
+ 3858 3859
= 3860 348
imp 3857 3861
imp 2798 3862
all 3863
all 3864
+ 3057 54
+ 2640 3866
+ 2617 3867
+ 2591 3868
+ 2572 3869
+ 3870 125
= 3871 8
+ 51 3870
+ 3873 2665
= 3874 348
imp 3872 3875
imp 2798 3876
all 3877
all 3878
all 3879
spec 2826 3826 2827
spec 3880 3828 3881
spec 3865 1 3882
spec 3853 2577 3883
spec 3842 0 3884
mp 2778 3885 2833
+ 2576 3317
= 3887 2576
+ 2595 3325
= 3889 2595
+ 51 2595
+ 58 3325
+ 3891 3892
= 3893 2709
imp 3890 3894
imp 2705 3895
+ 2621 3336
= 3897 8
+ 51 2621
+ 58 3336
+ 3899 3900
= 3901 2628
imp 3898 3902
imp 2705 3903
all 3904
+ 2644 3348
= 3906 8
+ 51 2644
+ 58 3348
+ 3908 3909
= 3910 348
imp 3907 3911
imp 2724 3912
all 3913
all 3914
+ 3869 125
= 3916 8
+ 51 3869
+ 3918 2738
= 3919 348
imp 3917 3920
imp 2724 3921
all 3922
all 3923
all 3924
spec 2754 2576 2767
spec 3925 3317 3926
spec 3915 54 3927
spec 3905 2576 3928
spec 3896 8 3929
mp 2705 3930 2773
+ 2575 3316
= 3932 2575
+ 2594 3324
= 3934 2594
+ 2782 3425
= 3936 2782
imp 3935 3937
imp 2778 3938
+ 2620 3335
= 3940 8
+ 2791 3432
= 3942 2793
imp 3941 3943
imp 2778 3944
all 3945
+ 2643 3347
= 3947 8
+ 2802 3440
= 3949 348
imp 3948 3950
imp 2798 3951
all 3952
all 3953
+ 3868 125
= 3955 8
+ 51 3868
+ 3957 2665
= 3958 348
imp 3956 3959
imp 2798 3960
all 3961
all 3962
all 3963
spec 2826 2575 2827
spec 3964 3316 3965
spec 3954 1 3966
spec 3946 2575 3967
spec 3939 20 3968
mp 2778 3969 2833
+ 2574 2994
= 3971 2574
+ 2593 3007
= 3973 2593
+ 2840 3467
= 3975 2840
imp 3974 3976
imp 2778 3977
+ 2619 3023
= 3979 8
+ 2849 3474
= 3981 2793
imp 3980 3982
imp 2778 3983
all 3984
+ 2642 3040
= 3986 8
+ 2858 3482
= 3988 348
imp 3987 3989
imp 2798 3990
all 3991
all 3992
+ 3867 125
= 3994 8
+ 51 3867
+ 3996 2665
= 3997 348
imp 3995 3998
imp 2798 3999
all 4000
all 4001
all 4002
spec 2826 2574 2827
spec 4003 2994 4004
spec 3993 1 4005
spec 3985 2574 4006
spec 3978 125 4007
mp 2778 4008 2833
+ 2573 2993
= 4010 2573
+ 2592 3006
= 4012 2592
+ 2886 3218
= 4014 2886
imp 4013 4015
imp 2778 4016
+ 2618 3022
= 4018 8
+ 2895 3225
= 4020 2793
imp 4019 4021
imp 2778 4022
all 4023
+ 2641 3039
= 4025 8
+ 2904 3233
= 4027 348
imp 4026 4028
imp 2798 4029
all 4030
all 4031
+ 3866 125
= 4033 8
+ 51 3866
+ 4035 2665
= 4036 348
imp 4034 4037
imp 2798 4038
all 4039
all 4040
all 4041
spec 2826 2573 2827
spec 4042 2993 4043
spec 4032 1 4044
spec 4024 2573 4045
spec 4017 140 4046
mp 2778 4047 2833
+ 2928 3256
= 4049 2928
imp 2583 4050
imp 2778 4051
= 2582 8
= 4049 2793
imp 4053 4054
imp 2778 4055
all 4056
= 4049 348
imp 4053 4058
imp 2798 4059
all 4060
all 4061
+ 54 125
= 4063 8
+ 2928 2665
= 4065 348
imp 4064 4066
imp 2798 4067
all 4068
all 4069
all 4070
spec 2826 54 2827
spec 4071 1 4072
spec 4062 1 4073
spec 4057 54 4074
spec 4052 436 4075
mp 2778 4076 2833
mp 2583 4077 2700
mp 4011 4048 4078
mp 3972 4009 4079
mp 3933 3970 4080
mp 3888 3931 4081
mp 3832 3886 4082
= 8 3829
= 54 3827
+ 2564 3833
= 54 4086
+ 4086 0
= 3824 4088
imp 613 4089
imp 4087 4090
= 54 8
= 125 0
= 4063 11
imp 4093 4094
imp 4092 4095
all 4096
= 3824 11
imp 613 4098
imp 4092 4099
all 4100
all 4101
spec 917 54 1217
spec 4102 8 4103
spec 4097 3827 4104
spec 4091 3829 4105
= 54 3826
= 54 0
+ 2564 0
= 54 4109
imp 4108 4110
spec 926 0 1217
spec 925 54 4112
spec 4111 3826 4113
= 54 2576
= 54 922
imp 4108 4116
+ 2571 0
= 8 4118
imp 117 4119
all 4120
spec 926 8 1217
spec 4121 54 4122
spec 4117 2576 4123
= 54 2575
= 54 4118
imp 4108 4126
+ 2554 0
= 8 4128
imp 117 4129
all 4130
spec 926 20 1217
spec 4131 54 4132
spec 4127 2575 4133
= 54 2574
= 54 4128
imp 4108 4136
+ 2572 0
= 8 4138
imp 117 4139
all 4140
spec 926 125 1217
spec 4141 54 4142
spec 4137 2574 4143
= 54 2573
= 54 4138
imp 4108 4146
+ 2591 0
= 8 4148
imp 117 4149
all 4150
spec 926 140 1217
spec 4151 54 4152
spec 4147 2573 4153
= 54 54
= 54 4148
imp 4108 4156
+ 2617 0
= 8 4158
imp 117 4159
all 4160
spec 926 436 1217
spec 4161 54 4162
spec 4157 54 4163
refl 54
law 4165
mp 4155 4164 4166
mp 4145 4154 4167
mp 4135 4144 4168
mp 4125 4134 4169
mp 4115 4124 4170
mp 4107 4114 4171
mp 4085 4106 4172
+ 2564 3834
= 0 4174
= 4174 0
+ 1 8
spec 6 8 1217
+ 1 3828
+ 1 3834
= 4180 5
= 3834 0
+ 8 1
add0 8
law 4184
+ 8 3317
+ 20 3325
= 4187 28
refl 4186
law 4189
subst 4188 3317 1 3645 4190
= 3834 3649
spec 59 8 1217
refl 3828
law 4194
subst 4192 2364 8 4193 4195
subst 4182 4186 4183 4191 4196
subst 4182 4183 8 4185 4197
refl 4179
law 4199
subst 4181 3828 8 4198 4200
+ 0 3834
= 4174 4202
refl 3829
law 4204
subst 4203 51 1 3726 4205
subst 4176 4179 4177 4201 4206
subst 4176 4177 8 4178 4207
subst 4175 3829 8 4208 4205
mp 4084 4173 4209
subst 3825 3830 2578 4083 4210
spec 919 8 1217
subst 2968 3823 2578 4211 4212
mp 2964 3822 4213
subst 2563 2579 2561 2963 4214
refl 2544
law 4216
subst 2562 2544 2561 4215 4217
+ 51 3318
+ 2561 4219
+ 2560 3318
= 4221 2560
+ 2602 3326
= 4223 2602
+ 51 3326
+ 2607 4225
= 4226 2607
imp 4224 4227
imp 2583 4228
+ 2611 54
+ 2591 4230
+ 2555 4231
+ 2554 4232
+ 2399 4233
+ 4234 3337
= 4235 8
+ 58 4234
+ 51 3337
+ 4237 4238
= 4239 2628
imp 4236 4240
imp 2583 4241
all 4242
+ 2634 54
+ 2617 4244
+ 2585 4245
+ 2572 4246
+ 2584 4247
+ 4248 3349
= 4249 8
+ 58 4248
+ 51 3349
+ 4251 4252
= 4253 348
imp 4250 4254
imp 2633 4255
all 4256
all 4257
+ 2656 54
+ 2640 4259
+ 2611 4260
+ 2591 4261
+ 2555 4262
+ 4263 125
= 4264 8
+ 58 4263
+ 4266 2665
= 4267 348
imp 4265 4268
imp 2633 4269
all 4270
all 4271
all 4272
spec 2681 2560 2694
spec 4273 3318 4274
spec 4258 54 4275
spec 4243 2560 4276
spec 4229 0 4277
mp 2583 4278 2700
+ 2559 3317
= 4280 2559
+ 2601 3325
= 4282 2601
+ 2711 3383
= 4284 2711
imp 4283 4285
imp 2583 4286
+ 4233 3336
= 4288 8
+ 58 4233
+ 4290 3390
= 4291 2628
imp 4289 4292
imp 2583 4293
all 4294
+ 4247 3348
= 4296 8
+ 58 4247
+ 4298 3398
= 4299 348
imp 4297 4300
imp 2633 4301
all 4302
all 4303
+ 4262 125
= 4305 8
+ 58 4262
+ 4307 2665
= 4308 348
imp 4306 4309
imp 2633 4310
all 4311
all 4312
all 4313
spec 2681 2559 2694
spec 4314 3317 4315
spec 4304 54 4316
spec 4295 2559 4317
spec 4287 8 4318
mp 2583 4319 2700
+ 2558 3316
= 4321 2558
+ 2600 3324
= 4323 2600
+ 2784 3425
= 4325 2784
imp 4324 4326
imp 2778 4327
+ 4232 3335
= 4329 8
+ 51 4232
+ 4331 3432
= 4332 2793
imp 4330 4333
imp 2778 4334
all 4335
+ 4246 3347
= 4337 8
+ 51 4246
+ 4339 3440
= 4340 348
imp 4338 4341
imp 2798 4342
all 4343
all 4344
+ 4261 125
= 4346 8
+ 51 4261
+ 4348 2665
= 4349 348
imp 4347 4350
imp 2798 4351
all 4352
all 4353
all 4354
spec 2826 2558 2827
spec 4355 3316 4356
spec 4345 1 4357
spec 4336 2558 4358
spec 4328 20 4359
mp 2778 4360 2833
+ 2557 2994
= 4362 2557
+ 2599 3007
= 4364 2599
+ 2842 3467
= 4366 2842
imp 4365 4367
imp 2583 4368
+ 4231 3023
= 4370 8
+ 58 4231
+ 4372 3474
= 4373 2628
imp 4371 4374
imp 2583 4375
all 4376
+ 4245 3040
= 4378 8
+ 58 4245
+ 4380 3482
= 4381 348
imp 4379 4382
imp 2633 4383
all 4384
all 4385
+ 4260 125
= 4387 8
+ 58 4260
+ 4389 2665
= 4390 348
imp 4388 4391
imp 2633 4392
all 4393
all 4394
all 4395
spec 2681 2557 2694
spec 4396 2994 4397
spec 4386 54 4398
spec 4377 2557 4399
spec 4369 125 4400
mp 2583 4401 2700
+ 2556 2993
= 4403 2556
+ 2598 3006
= 4405 2598
+ 2888 3218
= 4407 2888
imp 4406 4408
imp 2778 4409
+ 4230 3022
= 4411 8
+ 51 4230
+ 4413 3225
= 4414 2793
imp 4412 4415
imp 2778 4416
all 4417
+ 4244 3039
= 4419 8
+ 51 4244
+ 4421 3233
= 4422 348
imp 4420 4423
imp 2798 4424
all 4425
all 4426
+ 4259 125
= 4428 8
+ 51 4259
+ 4430 2665
= 4431 348
imp 4429 4432
imp 2798 4433
all 4434
all 4435
all 4436
spec 2826 2556 2827
spec 4437 2993 4438
spec 4427 1 4439
spec 4418 2556 4440
spec 4410 140 4441
mp 2778 4442 2833
+ 2930 3256
= 4444 2930
imp 2583 4445
imp 2583 4446
= 4444 2628
imp 4053 4448
imp 2583 4449
all 4450
= 4444 348
imp 4053 4452
imp 2633 4453
all 4454
all 4455
+ 2930 2665
= 4457 348
imp 4064 4458
imp 2633 4459
all 4460
all 4461
all 4462
spec 2681 54 2694
spec 4463 1 4464
spec 4456 54 4465
spec 4451 54 4466
spec 4447 436 4467
mp 2583 4468 2700
mp 2583 4469 2700
mp 4404 4443 4470
mp 4363 4402 4471
mp 4322 4361 4472
mp 4281 4320 4473
mp 4222 4279 4474
= 1 4219
= 2545 2561
+ 2364 2602
= 2484 4478
= 1 0
+ 4478 0
= 2552 4481
imp 4480 4482
imp 4479 4483
= 2507 8
+ 2507 1
= 4486 11
imp 4480 4487
imp 4485 4488
all 4489
= 2529 8
+ 2529 20
= 4492 11
imp 613 4493
imp 4491 4494
all 4495
all 4496
spec 917 2545 1217
spec 4497 1 4498
spec 4490 2561 4499
spec 4484 4219 4500
= 2484 0
+ 54 2491
+ 54 2483
= 4504 0
+ 2364 2568
+ 58 4506
+ 3827 4507
+ 3826 4506
= 4509 2560
+ 2382 2589
+ 3833 4511
= 4512 2602
+ 58 4511
+ 3837 4514
= 4515 2607
imp 4513 4516
imp 2705 4517
+ 2399 2615
+ 3843 4519
= 4520 8
+ 58 4519
+ 3847 4522
= 4523 2628
imp 4521 4524
imp 2705 4525
all 4526
+ 2584 2638
+ 3854 4528
= 4529 8
+ 58 4528
+ 3858 4531
= 4532 348
imp 4530 4533
imp 2724 4534
all 4535
all 4536
+ 3873 2738
= 4538 348
imp 3872 4539
imp 2724 4540
all 4541
all 4542
all 4543
spec 2754 3826 2767
spec 4544 4506 4545
spec 4537 54 4546
spec 4527 2560 4547
spec 4518 0 4548
mp 2705 4549 2773
+ 2576 2568
= 4551 2559
+ 2595 2589
= 4553 2601
+ 58 2589
+ 3891 4555
= 4556 2711
imp 4554 4557
imp 2705 4558
+ 2621 2615
= 4560 8
+ 58 2615
+ 3899 4562
= 4563 2628
imp 4561 4564
imp 2705 4565
all 4566
+ 2644 2638
= 4568 8
+ 58 2638
+ 3908 4570
= 4571 348
imp 4569 4572
imp 2724 4573
all 4574
all 4575
spec 3925 2568 3926
spec 4576 54 4577
spec 4567 2559 4578
spec 4559 8 4579
mp 2705 4580 2773
+ 2575 2567
= 4582 2558
+ 2594 2588
= 4584 2600
+ 2782 2781
= 4586 2784
imp 4585 4587
imp 2778 4588
+ 2620 2614
= 4590 8
+ 2791 2790
= 4592 2793
imp 4591 4593
imp 2778 4594
all 4595
+ 2643 2637
= 4597 8
+ 2802 2801
= 4599 348
imp 4598 4600
imp 2798 4601
all 4602
all 4603
spec 3964 2567 3965
spec 4604 1 4605
spec 4596 2558 4606
spec 4589 20 4607
mp 2778 4608 2833
+ 2574 2566
= 4610 2557
+ 2593 2587
= 4612 2599
+ 2840 2839
= 4614 2842
imp 4613 4615
imp 2705 4616
+ 2619 2613
= 4618 8
+ 2849 2848
= 4620 2628
imp 4619 4621
imp 2705 4622
all 4623
+ 2642 2636
= 4625 8
+ 2858 2857
= 4627 348
imp 4626 4628
imp 2724 4629
all 4630
all 4631
+ 3996 2738
= 4633 348
imp 3995 4634
imp 2724 4635
all 4636
all 4637
all 4638
spec 2754 2574 2767
spec 4639 2566 4640
spec 4632 54 4641
spec 4624 2557 4642
spec 4617 125 4643
mp 2705 4644 2773
+ 2573 2565
= 4646 2556
+ 2592 2586
= 4648 2598
+ 2886 2885
= 4650 2888
imp 4649 4651
imp 2778 4652
+ 2618 2612
= 4654 8
+ 2895 2894
= 4656 2793
imp 4655 4657
imp 2778 4658
all 4659
+ 2641 2635
= 4661 8
+ 2904 2903
= 4663 348
imp 4662 4664
imp 2798 4665
all 4666
all 4667
spec 4042 2565 4043
spec 4668 1 4669
spec 4660 2556 4670
spec 4653 140 4671
mp 2778 4672 2833
+ 2928 2927
= 4674 2930
imp 2583 4675
imp 2705 4676
= 4674 2628
imp 4053 4678
imp 2705 4679
all 4680
= 4674 348
imp 4053 4682
imp 2724 4683
all 4684
all 4685
+ 2928 2738
= 4687 348
imp 4064 4688
imp 2724 4689
all 4690
all 4691
all 4692
spec 2754 54 2767
spec 4693 1 4694
spec 4686 54 4695
spec 4681 54 4696
spec 4677 436 4697
mp 2705 4698 2773
mp 2583 4699 2700
mp 4647 4673 4700
mp 4611 4645 4701
mp 4583 4609 4702
mp 4552 4581 4703
mp 4510 4550 4704
= 2491 4507
= 2483 0
= 4504 4088
imp 4707 4708
imp 4087 4709
= 2506 0
+ 54 2506
= 4712 11
imp 4711 4713
imp 4092 4714
all 4715
spec 4102 2491 4103
spec 4716 3827 4717
spec 4710 4507 4718
mp 4085 4719 4172
+ 2364 2996
+ 58 4721
+ 4722 3002
+ 4721 3001
= 4724 4506
+ 2382 3009
+ 4726 3013
= 4727 4511
+ 58 4726
+ 4729 3017
= 4730 4514
imp 4728 4731
imp 2583 4732
+ 2399 3025
+ 4734 3029
= 4735 8
+ 58 4734
+ 4737 3033
= 4738 2628
imp 4736 4739
imp 2583 4740
all 4741
+ 2584 3042
+ 4743 3046
= 4744 8
+ 58 4743
+ 4746 3050
= 4747 348
imp 4745 4748
imp 2633 4749
all 4750
all 4751
+ 2555 3061
+ 4753 125
= 4754 8
+ 58 4753
+ 4756 2665
= 4757 348
imp 4755 4758
imp 2633 4759
all 4760
all 4761
all 4762
spec 2681 4721 2694
spec 4763 3001 4764
spec 4752 54 4765
spec 4742 4506 4766
spec 4733 0 4767
mp 2583 4768 2700
+ 58 3009
+ 4770 3084
= 4771 4555
imp 3082 4772
imp 2583 4773
+ 58 3025
+ 4775 3092
= 4776 2628
imp 3090 4777
imp 2583 4778
all 4779
+ 58 3042
+ 4781 3101
= 4782 348
imp 3099 4783
imp 2633 4784
all 4785
all 4786
+ 58 3061
+ 4788 2665
= 4789 348
imp 3109 4790
imp 2633 4791
all 4792
all 4793
all 4794
spec 2681 2996 2694
spec 4795 3000 4796
spec 4787 54 4797
spec 4780 2568 4798
spec 4774 8 4799
mp 2583 4800 2700
mp 3080 4801 3287
mp 4725 4769 4802
= 2490 4722
+ 2364 4726
= 2482 4805
+ 4805 0
= 2483 4807
imp 2460 4808
imp 4806 4809
= 2505 8
= 2506 11
imp 3299 4812
imp 4811 4813
all 4814
= 2527 8
+ 2527 20
= 4817 11
imp 613 4818
imp 4816 4819
all 4820
all 4821
spec 917 2490 1217
spec 4822 436 4823
spec 4815 4722 4824
spec 4810 3002 4825
= 2482 0
+ 58 3828
+ 4828 3320
+ 3828 2997
= 4830 4721
+ 3834 3010
= 4832 4726
+ 58 3834
+ 4834 3330
= 4835 4729
imp 4833 4836
imp 2583 4837
+ 3844 3026
= 4839 8
+ 58 3844
+ 4841 3341
= 4842 2628
imp 4840 4843
imp 2583 4844
all 4845
+ 3855 3043
= 4847 8
+ 58 3855
+ 4849 3353
= 4850 348
imp 4848 4851
imp 2633 4852
all 4853
all 4854
+ 2555 3361
+ 4856 125
= 4857 8
+ 58 4856
+ 4859 2665
= 4860 348
imp 4858 4861
imp 2633 4862
all 4863
all 4864
all 4865
spec 2681 3828 2694
spec 4866 2997 4867
spec 4855 54 4868
spec 4846 4721 4869
spec 4838 0 4870
mp 2583 4871 2700
+ 3892 3083
= 4873 4770
imp 3382 4874
imp 2583 4875
+ 3900 3091
= 4877 2628
imp 3389 4878
imp 2583 4879
all 4880
+ 3909 3100
= 4882 348
imp 3397 4883
imp 2633 4884
all 4885
all 4886
+ 58 3361
+ 4888 2665
= 4889 348
imp 3406 4890
imp 2633 4891
all 4892
all 4893
all 4894
spec 2681 3317 2694
spec 4895 2996 4896
spec 4887 54 4897
spec 4881 2996 4898
spec 4876 8 4899
mp 2583 4900 2700
mp 3380 4901 3560
mp 4831 4872 4902
= 11 4828
+ 2364 3834
= 21 4905
+ 4905 0
= 2482 4907
imp 3567 4908
imp 4906 4909
= 911 8
= 2505 11
imp 3572 4912
imp 4911 4913
all 4914
+ 930 20
= 4916 11
imp 613 4917
imp 931 4918
all 4919
all 4920
spec 917 11 1217
spec 4921 125 4922
spec 4915 4828 4923
spec 4910 3320 4924
= 21 0
+ 3829 3319
+ 3828 3318
= 4928 3828
+ 3834 3326
= 4930 3834
+ 3838 3329
= 4932 4834
imp 4931 4933
imp 2705 4934
+ 3844 3337
= 4936 8
+ 3848 3340
= 4938 2628
imp 4937 4939
imp 2705 4940
all 4941
+ 3855 3349
= 4943 8
+ 3859 3352
= 4945 348
imp 4944 4946
imp 2724 4947
all 4948
all 4949
+ 51 4856
+ 4951 2738
= 4952 348
imp 4858 4953
imp 2724 4954
all 4955
all 4956
all 4957
spec 2754 3828 2767
spec 4958 3318 4959
spec 4950 54 4960
spec 4942 3828 4961
spec 4935 0 4962
mp 2705 4963 2773
+ 3317 3317
= 4965 3317
+ 3325 3325
= 4967 3325
+ 3892 3383
= 4969 3892
imp 4968 4970
imp 2583 4971
+ 3336 3336
= 4973 8
+ 3900 3390
= 4975 2628
imp 4974 4976
imp 2583 4977
all 4978
+ 3348 3348
= 4980 8
+ 3909 3398
= 4982 348
imp 4981 4983
imp 2633 4984
all 4985
all 4986
spec 4895 3317 4896
spec 4987 54 4988
spec 4979 3317 4989
spec 4972 8 4990
mp 2583 4991 2700
+ 3316 3316
= 4993 3316
+ 3324 3324
= 4995 3324
+ 3425 3425
= 4997 3425
imp 4996 4998
imp 2778 4999
+ 3335 3335
= 5001 8
+ 3432 3432
= 5003 2793
imp 5002 5004
imp 2778 5005
all 5006
+ 3347 3347
= 5008 8
+ 3440 3440
= 5010 348
imp 5009 5011
imp 2798 5012
all 5013
all 5014
spec 3456 3316 3457
spec 5015 1 5016
spec 5007 3316 5017
spec 5000 20 5018
mp 2778 5019 2833
+ 3467 3467
= 5021 3467
imp 3466 5022
imp 2778 5023
+ 3474 3474
= 5025 2793
imp 3473 5026
imp 2778 5027
all 5028
+ 3482 3482
= 5030 348
imp 3481 5031
imp 2798 5032
all 5033
all 5034
+ 3489 2665
= 5036 348
imp 3199 5037
imp 2798 5038
all 5039
all 5040
all 5041
spec 2826 2994 2827
spec 5042 2994 5043
spec 5035 1 5044
spec 5029 2994 5045
spec 5024 125 5046
mp 2778 5047 2833
mp 3464 5048 3558
mp 4994 5020 5049
mp 4966 4992 5050
mp 4929 4964 5051
= 20 4174
+ 4174 0
= 21 5054
imp 117 5055
imp 5053 5056
= 146 11
imp 613 5058
imp 2417 5059
all 5060
all 5061
spec 917 8 1217
spec 5062 0 5063
spec 915 3829 5064
spec 5057 3319 5065
mp 4084 5066 4209
mp 3564 5067 3668
subst 4926 4927 4828 5052 5068
mp 4904 4925 5069
mp 3563 5070 3732
subst 4827 4829 4722 4903 5071
mp 4804 4826 5072
mp 3290 5073 3819
subst 4707 4723 4507 4803 5074
mp 4706 4720 5075
subst 4505 4508 2561 4705 5076
spec 919 2491 1217
subst 4502 4503 2561 5077 5078
mp 4477 4501 5079
= 1 3318
= 1 4109
imp 4480 5082
spec 925 1 4112
spec 5083 3318 5084
= 1 3317
= 1 922
imp 4480 5087
spec 4121 1 4122
spec 5088 3317 5089
= 1 3316
= 1 4118
imp 4480 5092
spec 4131 1 4132
spec 5093 3316 5094
= 1 2994
= 1 4128
imp 4480 5097
spec 4141 1 4142
spec 5098 2994 5099
= 1 2993
= 1 4138
imp 4480 5102
spec 4151 1 4152
spec 5103 2993 5104
= 1 1
= 1 4148
imp 4480 5107
spec 4161 1 4162
spec 5108 1 5109
refl 1
law 5111
mp 5106 5110 5112
mp 5101 5105 5113
mp 5096 5100 5114
mp 5091 5095 5115
mp 5086 5090 5116
mp 5081 5085 5117
mp 4476 5080 5118
subst 2553 4220 2561 4475 5119
subst 2553 2561 2544 4218 5120
mp 2550 2551 5121
intro 5122
mp 2504 2548 5123
+ 2494 0
= 5125 2482
imp 5126 92
all 5127
imp 5128 92
+ 2510 0
= 5130 2505
imp 5131 92
all 5132
imp 5133 92
+ 2505 8
= 2516 5135
imp 5136 92
all 5137
imp 5138 92
imp 2473 5139
imp 5134 5140
+ 2980 0
= 5142 2527
imp 5143 92
all 5144
imp 5145 92
+ 2982 0
+ 2527 8
= 5147 5148
imp 5149 92
all 5150
imp 5151 92
imp 121 5152
imp 5146 5153
all 5154
+ 140 1110
+ 5156 1085
+ 5157 0
= 5158 125
imp 5159 92
all 5160
imp 5161 92
+ 5157 20
+ 5163 0
= 5164 148
imp 5165 92
all 5166
imp 5167 92
imp 121 5168
imp 5162 5169
all 5170
all 5171
spec 157 2543 1217
spec 5172 2490 5173
spec 5155 9 5174
spec 5141 436 5175
= 2446 140
imp 5177 92
all 5178
imp 5179 92
+ 2493 0
= 5181 21
imp 5182 92
all 5183
imp 5184 92
+ 2509 0
= 5186 911
imp 5187 92
all 5188
imp 5189 92
+ 911 8
= 5130 5191
imp 5192 92
all 5193
imp 5194 92
imp 2455 5195
imp 5190 5196
+ 2979 0
= 5198 930
imp 5199 92
all 5200
imp 5201 92
+ 3305 0
+ 930 8
= 5203 5204
imp 5205 92
all 5206
imp 5207 92
imp 121 5208
imp 5202 5209
all 5210
+ 5156 0
= 5212 125
imp 5213 92
all 5214
imp 5215 92
+ 5156 20
+ 5217 0
= 5218 148
imp 5219 92
all 5220
imp 5221 92
imp 121 5222
imp 5216 5223
all 5224
all 5225
spec 157 2542 1217
spec 5226 11 5227
spec 5211 436 5228
spec 5197 125 5229
= 141 8
imp 5231 92
all 5232
imp 5233 92
+ 436 0
= 5235 8
imp 5236 92
all 5237
imp 5238 92
= 5186 148
imp 5240 92
all 5241
imp 5242 92
imp 5239 5243
imp 690 5244
= 126 140
imp 5246 92
all 5247
imp 5248 92
+ 911 0
= 5250 1063
imp 5251 92
all 5252
imp 5253 92
imp 121 5254
imp 5249 5255
all 5256
spec 157 0 1217
spec 156 8 5258
spec 5257 125 5259
spec 5245 0 5260
mp 217 5261 1217
imp 3567 5239
spec 123 125 1217
spec 5263 0 5264
= 0 8
refl 0
law 5267
subst 5266 0 125 1217 5268
mp 4093 5265 5269
mp 5234 5262 5270
mp 5185 5230 5271
= 436 125
imp 2460 2455
spec 123 436 1217
spec 5274 125 5275
= 0 140
refl 125
law 5278
subst 5277 125 436 1217 5279
mp 5273 5276 5280
mp 5180 5272 5281
mp 5129 5176 5282
mp 2468 5283 1217
mp 2500 5124 5284
mp 2489 2492 5285
intro 5286
mp 2469 2481 5287
mp 2450 2464 5288
s 728
+ 5290 0
= 5291 20
imp 5292 92
all 5293
imp 5294 92
imp 5295 92
s 1110
+ 5297 0
= 5298 8
imp 5299 92
all 5300
imp 5301 92
imp 5302 92
imp 5303 2459
spec 980 436 1217
spec 5304 8 5305
+ 125 436
+ 5307 5290
+ 5308 20
s 5309
+ 5310 0
= 5311 5309
imp 5312 92
all 5313
imp 5314 92
+ 1057 572
+ 5316 8
spec 194 5317 1217
+ 181 125
+ 5319 436
+ 5320 5290
+ 5321 0
= 5322 5309
imp 5323 92
all 5324
imp 5325 92
= 5311 5321
imp 5327 92
all 5328
imp 5329 92
+ 140 728
+ 5331 5297
+ 5332 125
s 5333
+ 5334 0
+ 275 140
+ 5336 728
+ 5337 5297
= 5335 5338
imp 5339 92
all 5340
imp 5341 92
+ 5338 0
= 5343 8
imp 5344 92
all 5345
imp 5346 92
= 5335 8
imp 5348 92
all 5349
imp 5350 92
imp 5347 5351
imp 5342 5352
+ 436 1110
s 1098
+ 5354 5355
+ 5356 140
s 5357
+ 5358 0
= 5359 20
imp 5360 92
all 5361
imp 5362 92
= 5359 8
imp 5364 92
all 5365
imp 5366 92
imp 121 5367
imp 5363 5368
all 5369
+ 9 20
+ 5371 140
+ 5372 572
s 5317
spec 138 5374 1217
spec 5370 5373 5375
spec 5353 5317 5376
+ 5374 1
= 5378 5373
spec 5328 1 1217
+ 5310 1
= 5381 0
s 54
+ 2555 5383
+ 2584 5384
+ 2571 5385
+ 2382 5386
+ 2364 5387
+ 51 5388
= 0 5321
= 5321 0
+ 2584 2573
+ 2571 5392
+ 2382 5393
+ 2364 5394
+ 51 5395
+ 2571 2557
+ 921 5397
+ 2564 5398
+ 51 5399
+ 5396 5400
+ 5395 5399
= 5402 5388
+ 2555 2592
+ 2554 5404
+ 2399 5405
+ 2382 5406
+ 2554 2599
+ 2571 5408
+ 921 5409
+ 5407 5410
+ 2585 5383
+ 2555 5412
+ 2554 5413
+ 2399 5414
+ 2382 5415
= 5411 5416
+ 51 5407
+ 51 5410
+ 5418 5419
+ 51 5416
= 5420 5421
imp 5417 5422
imp 2778 5423
+ 2585 2618
+ 2572 5425
+ 2584 5426
+ 2399 5427
+ 2572 4231
+ 2554 5429
+ 2571 5430
+ 5428 5431
= 5432 8
+ 51 5428
+ 51 5431
+ 5434 5435
= 5436 2793
imp 5433 5437
imp 2778 5438
all 5439
+ 2611 2641
+ 2591 5441
+ 2555 5442
+ 2584 5443
+ 2591 4245
+ 2572 5445
+ 2554 5446
+ 5444 5447
= 5448 8
+ 51 5444
+ 51 5447
+ 5450 5451
= 5452 348
imp 5449 5453
imp 2798 5454
all 5455
all 5456
+ 2634 3866
+ 2617 5458
+ 2585 5459
+ 2555 5460
+ 5461 125
= 5462 8
+ 51 5461
+ 5464 2665
= 5465 348
imp 5463 5466
imp 2798 5467
all 5468
all 5469
all 5470
spec 2826 5395 2827
spec 5471 5399 5472
spec 5457 1 5473
spec 5440 5388 5474
spec 5424 0 5475
mp 2778 5476 2833
+ 5394 5398
= 5478 5387
+ 5406 5409
= 5480 5415
+ 58 5406
+ 51 5409
+ 5482 5483
+ 58 5415
= 5484 5485
imp 5481 5486
imp 2583 5487
+ 5427 5430
= 5489 8
+ 58 5427
+ 51 5430
+ 5491 5492
= 5493 2628
imp 5490 5494
imp 2583 5495
all 5496
+ 5443 5446
= 5498 8
+ 58 5443
+ 51 5446
+ 5500 5501
= 5502 348
imp 5499 5503
imp 2633 5504
all 5505
all 5506
+ 5460 125
= 5508 8
+ 58 5460
+ 5510 2665
= 5511 348
imp 5509 5512
imp 2633 5513
all 5514
all 5515
all 5516
spec 2681 5394 2694
spec 5517 5398 5518
spec 5507 54 5519
spec 5497 5387 5520
spec 5488 8 5521
mp 2583 5522 2700
+ 5393 5397
= 5524 5386
+ 5405 5408
= 5526 5414
+ 58 5405
+ 51 5408
+ 5528 5529
+ 58 5414
= 5530 5531
imp 5527 5532
imp 2583 5533
+ 5426 5429
= 5535 8
+ 58 5426
+ 51 5429
+ 5537 5538
= 5539 2628
imp 5536 5540
imp 2583 5541
all 5542
+ 5442 5445
= 5544 8
+ 58 5442
+ 51 5445
+ 5546 5547
= 5548 348
imp 5545 5549
imp 2633 5550
all 5551
all 5552
+ 5459 125
= 5554 8
+ 58 5459
+ 5556 2665
= 5557 348
imp 5555 5558
imp 2633 5559
all 5560
all 5561
all 5562
spec 2681 5393 2694
spec 5563 5397 5564
spec 5553 54 5565
spec 5543 5386 5566
spec 5534 20 5567
mp 2583 5568 2700
+ 5392 2557
= 5570 5385
+ 5404 2599
= 5572 5413
+ 51 5404
+ 51 2599
+ 5574 5575
+ 51 5413
= 5576 5577
imp 5573 5578
imp 2778 5579
+ 5425 4231
= 5581 8
+ 51 5425
+ 51 4231
+ 5583 5584
= 5585 2793
imp 5582 5586
imp 2778 5587
all 5588
+ 5441 4245
= 5590 8
+ 51 5441
+ 51 4245
+ 5592 5593
= 5594 348
imp 5591 5595
imp 2798 5596
all 5597
all 5598
+ 5458 125
= 5600 8
+ 51 5458
+ 5602 2665
= 5603 348
imp 5601 5604
imp 2798 5605
all 5606
all 5607
all 5608
spec 2826 5392 2827
spec 5609 2557 5610
spec 5599 1 5611
spec 5589 5385 5612
spec 5580 125 5613
mp 2778 5614 2833
+ 2573 2556
= 5616 5384
+ 2592 2598
= 5618 5412
+ 58 2592
+ 5620 2888
+ 58 5412
= 5621 5622
imp 5619 5623
imp 2583 5624
+ 2618 4230
= 5626 8
+ 58 2618
+ 5628 4413
= 5629 2628
imp 5627 5630
imp 2583 5631
all 5632
+ 2641 4244
= 5634 8
+ 58 2641
+ 5636 4421
= 5637 348
imp 5635 5638
imp 2633 5639
all 5640
all 5641
+ 58 3866
+ 5643 2665
= 5644 348
imp 4034 5645
imp 2633 5646
all 5647
all 5648
all 5649
spec 2681 2573 2694
spec 5650 2556 5651
spec 5642 54 5652
spec 5633 5384 5653
spec 5625 140 5654
mp 2583 5655 2700
+ 54 54
= 5657 5383
+ 2928 2930
+ 58 5383
= 5659 5660
imp 5658 5661
imp 2705 5662
= 5657 8
= 5659 2628
imp 5664 5665
imp 2705 5666
all 5667
= 5659 348
imp 5664 5669
imp 2724 5670
all 5671
all 5672
spec 4693 54 4694
spec 5673 54 5674
spec 5668 5383 5675
spec 5663 436 5676
mp 2705 5677 2773
= 5657 0
s 2582
= 5680 206
refl 5680
law 5682
subst 5681 2582 54 2700 5683
addS 54 1
law 5685
subst 5679 5680 5383 5684 5686
mp 5658 5678 5687
mp 5617 5656 5688
mp 5571 5615 5689
mp 5525 5569 5690
mp 5479 5523 5691
mp 5403 5477 5692
= 572 5400
= 5372 5396
+ 2564 5407
= 5320 5696
= 5290 0
+ 5696 0
= 5321 5699
imp 5698 5700
imp 5697 5701
= 5337 8
= 5297 0
= 5338 11
imp 5704 5705
imp 5703 5706
all 5707
+ 570 436
+ 5709 1110
= 5710 8
+ 5710 20
= 5712 11
imp 613 5713
imp 5711 5714
all 5715
all 5716
spec 917 5372 1217
spec 5717 572 5718
spec 5708 5396 5719
spec 5702 5400 5720
= 5320 0
+ 2382 2575
+ 2364 5723
+ 51 5724
+ 2584 2993
+ 2571 5726
+ 921 5727
+ 2564 5728
+ 51 5729
+ 5725 5730
+ 5724 5729
= 5732 5395
+ 2399 2594
+ 2382 5734
+ 2555 3006
+ 2554 5736
+ 2571 5737
+ 921 5738
+ 5735 5739
= 5740 5407
+ 51 5735
+ 51 5739
+ 5742 5743
= 5744 5418
imp 5741 5745
imp 2778 5746
+ 2584 2620
+ 2399 5748
+ 2585 3022
+ 2572 5750
+ 2554 5751
+ 2571 5752
+ 5749 5753
= 5754 8
+ 51 5749
+ 51 5753
+ 5756 5757
= 5758 2793
imp 5755 5759
imp 2778 5760
all 5761
+ 2555 2643
+ 2584 5763
+ 2611 3039
+ 2591 5765
+ 2572 5766
+ 2554 5767
+ 5764 5768
= 5769 8
+ 51 5764
+ 51 5768
+ 5771 5772
= 5773 348
imp 5770 5774
imp 2798 5775
all 5776
all 5777
+ 2585 3868
+ 2555 5779
+ 5780 125
= 5781 8
+ 51 5780
+ 5783 2665
= 5784 348
imp 5782 5785
imp 2798 5786
all 5787
all 5788
all 5789
spec 2826 5724 2827
spec 5790 5729 5791
spec 5778 1 5792
spec 5762 5395 5793
spec 5747 0 5794
mp 2778 5795 2833
+ 5723 5728
= 5797 5394
+ 5734 5738
= 5799 5406
+ 58 5734
+ 51 5738
+ 5801 5802
= 5803 5482
imp 5800 5804
imp 2583 5805
+ 5748 5752
= 5807 8
+ 58 5748
+ 51 5752
+ 5809 5810
= 5811 2628
imp 5808 5812
imp 2583 5813
all 5814
+ 5763 5767
= 5816 8
+ 58 5763
+ 51 5767
+ 5818 5819
= 5820 348
imp 5817 5821
imp 2633 5822
all 5823
all 5824
+ 5779 125
= 5826 8
+ 58 5779
+ 5828 2665
= 5829 348
imp 5827 5830
imp 2633 5831
all 5832
all 5833
all 5834
spec 2681 5723 2694
spec 5835 5728 5836
spec 5825 54 5837
spec 5815 5394 5838
spec 5806 8 5839
mp 2583 5840 2700
+ 2575 5727
= 5842 5393
+ 2594 5737
= 5844 5405
+ 58 2594
+ 51 5737
+ 5846 5847
= 5848 5528
imp 5845 5849
imp 2583 5850
+ 2620 5751
= 5852 8
+ 58 2620
+ 51 5751
+ 5854 5855
= 5856 2628
imp 5853 5857
imp 2583 5858
all 5859
+ 2643 5766
= 5861 8
+ 58 2643
+ 51 5766
+ 5863 5864
= 5865 348
imp 5862 5866
imp 2633 5867
all 5868
all 5869
+ 58 3868
+ 5871 2665
= 5872 348
imp 3956 5873
imp 2633 5874
all 5875
all 5876
all 5877
spec 2681 2575 2694
spec 5878 5727 5879
spec 5870 54 5880
spec 5860 5393 5881
spec 5851 20 5882
mp 2583 5883 2700
+ 2574 5726
= 5885 5392
+ 2593 5736
= 5887 5404
+ 51 5736
+ 2840 5889
= 5890 5574
imp 5888 5891
imp 2778 5892
+ 2619 5750
= 5894 8
+ 51 5750
+ 2849 5896
= 5897 2793
imp 5895 5898
imp 2778 5899
all 5900
+ 2642 5765
= 5902 8
+ 51 5765
+ 2858 5904
= 5905 348
imp 5903 5906
imp 2798 5907
all 5908
all 5909
spec 4003 5726 4004
spec 5910 1 5911
spec 5901 5392 5912
spec 5893 125 5913
mp 2778 5914 2833
+ 58 3006
+ 2886 5916
= 5917 5620
imp 4013 5918
imp 2705 5919
+ 58 3022
+ 2895 5921
= 5922 2628
imp 4019 5923
imp 2705 5924
all 5925
+ 58 3039
+ 2904 5927
= 5928 348
imp 4026 5929
imp 2724 5930
all 5931
all 5932
+ 4035 2738
= 5934 348
imp 4034 5935
imp 2724 5936
all 5937
all 5938
all 5939
spec 2754 2573 2767
spec 5940 2993 5941
spec 5933 54 5942
spec 5926 2573 5943
spec 5920 140 5944
mp 2705 5945 2773
mp 4011 5946 4078
mp 5886 5915 5947
mp 5843 5884 5948
mp 5798 5841 5949
mp 5733 5796 5950
= 140 5730
= 5371 5725
+ 2564 5735
= 5319 5954
+ 5954 0
= 5320 5956
imp 3572 5957
imp 5955 5958
= 5336 8
= 5337 11
imp 2460 5961
imp 5960 5962
all 5963
= 5709 8
+ 5709 20
= 5966 11
imp 613 5967
imp 5965 5968
all 5969
all 5970
spec 917 5371 1217
spec 5971 140 5972
spec 5964 5725 5973
spec 5959 5730 5974
= 5319 0
+ 2382 3316
+ 2564 5977
+ 51 5978
+ 2578 5979
+ 2577 5978
= 5981 5724
+ 2399 3324
+ 921 5983
+ 2596 5984
= 5985 5735
+ 51 5984
+ 2605 5987
= 5988 5742
imp 5986 5989
imp 2778 5990
+ 2584 3335
+ 2571 5992
+ 2622 5993
= 5994 8
+ 51 5993
+ 2626 5996
= 5997 2793
imp 5995 5998
imp 2778 5999
all 6000
+ 2555 3347
+ 2554 6002
+ 2645 6003
= 6004 8
+ 51 6003
+ 2649 6006
= 6007 348
imp 6005 6008
imp 2798 6009
all 6010
all 6011
+ 2555 3869
+ 6013 125
= 6014 8
+ 51 6013
+ 6016 2665
= 6017 348
imp 6015 6018
imp 2798 6019
all 6020
all 6021
all 6022
spec 2826 2577 2827
spec 6023 5978 6024
spec 6012 1 6025
spec 6001 5724 6026
spec 5991 0 6027
mp 2778 6028 2833
+ 2576 5977
= 6030 5723
+ 2595 5983
= 6032 5734
+ 51 5983
+ 2709 6034
= 6035 5801
imp 6033 6036
imp 2583 6037
+ 2621 5992
= 6039 8
+ 51 5992
+ 2718 6041
= 6042 2628
imp 6040 6043
imp 2583 6044
all 6045
+ 2644 6002
= 6047 8
+ 51 6002
+ 2728 6049
= 6050 348
imp 6048 6051
imp 2633 6052
all 6053
all 6054
+ 58 3869
+ 6056 2665
= 6057 348
imp 3917 6058
imp 2633 6059
all 6060
all 6061
all 6062
spec 2681 2576 2694
spec 6063 5977 6064
spec 6055 54 6065
spec 6046 5723 6066
spec 6038 8 6067
mp 2583 6068 2700
+ 58 3324
+ 2782 6070
= 6071 5846
imp 3935 6072
imp 2705 6073
+ 58 3335
+ 2791 6075
= 6076 2628
imp 3941 6077
imp 2705 6078
all 6079
+ 58 3347
+ 2802 6081
= 6082 348
imp 3948 6083
imp 2724 6084
all 6085
all 6086
+ 3957 2738
= 6088 348
imp 3956 6089
imp 2724 6090
all 6091
all 6092
all 6093
spec 2754 2575 2767
spec 6094 3316 6095
spec 6087 54 6096
spec 6080 2575 6097
spec 6074 20 6098
mp 2705 6099 2773
mp 3933 6100 4080
mp 6031 6069 6101
mp 5982 6029 6102
= 20 5979
+ 2564 2596
= 181 6105
+ 6105 0
= 5319 6107
imp 4093 6108
imp 6106 6109
= 275 8
= 5336 11
imp 3567 6112
imp 6111 6113
all 6114
= 570 8
+ 570 20
= 6117 11
imp 613 6118
imp 6116 6119
all 6120
all 6121
spec 917 9 1217
spec 6122 20 6123
spec 6115 2578 6124
spec 6110 5979 6125
mp 2964 6126 4213
+ 2564 5984
= 0 6128
= 6128 0
+ 1 20
spec 6 20 1217
+ 1 5978
+ 1 5984
= 6134 5
= 5984 0
+ 1 5977
+ 1 5983
= 6138 5
= 5983 0
+ 20 1
add0 20
law 6142
+ 20 3316
+ 125 3324
= 6145 126
refl 6144
law 6147
subst 6146 3316 1 3634 6148
= 5983 3638
spec 59 20 1217
refl 5977
law 6152
subst 6150 2382 20 6151 6153
subst 6140 6144 6141 6149 6154
subst 6140 6141 20 6143 6155
refl 6137
law 6157
subst 6139 5977 20 6156 6158
+ 0 5983
= 5984 6160
refl 5978
law 6162
subst 6161 2564 1 3651 6163
subst 6136 6137 6131 6159 6164
subst 6136 6131 20 6132 6165
refl 6133
law 6167
subst 6135 5978 20 6166 6168
+ 0 5984
= 6128 6170
refl 5979
law 6172
subst 6171 51 1 3726 6173
subst 6130 6133 6131 6169 6174
subst 6130 6131 20 6132 6175
subst 6129 5979 20 6176 6173
mp 6104 6127 6177
subst 5976 5980 5725 6103 6178
mp 5953 5975 6179
+ 2564 5739
= 0 6181
= 6181 0
+ 1 140
spec 6 140 1217
+ 1 5729
+ 1 5739
= 6187 5
= 5739 0
+ 1 5728
+ 1 5738
= 6191 5
= 5738 0
+ 1 5727
+ 1 5737
= 6195 5
= 5737 0
+ 1 5726
+ 1 5736
= 6199 5
= 5736 0
+ 140 1
add0 140
law 6203
+ 140 2993
+ 436 3006
= 6206 5235
refl 6205
law 6208
subst 6207 2993 1 3612 6209
= 5736 3616
spec 59 140 1217
refl 5726
law 6213
subst 6211 2584 140 6212 6214
subst 6201 6205 6202 6210 6215
subst 6201 6202 140 6204 6216
refl 6198
law 6218
subst 6200 5726 140 6217 6219
+ 0 5736
= 5737 6221
refl 5727
law 6223
subst 6222 2571 1 3629 6224
subst 6197 6198 6184 6220 6225
subst 6197 6184 140 6185 6226
refl 6194
law 6228
subst 6196 5727 140 6227 6229
+ 0 5737
= 5738 6231
refl 5728
law 6233
subst 6232 921 1 3640 6234
subst 6193 6194 6184 6230 6235
subst 6193 6184 140 6185 6236
refl 6190
law 6238
subst 6192 5728 140 6237 6239
+ 0 5738
= 5739 6241
refl 5729
law 6243
subst 6242 2564 1 3651 6244
subst 6189 6190 6184 6240 6245
subst 6189 6184 140 6185 6246
refl 6186
law 6248
subst 6188 5729 140 6247 6249
+ 0 5739
= 6181 6251
refl 5730
law 6253
subst 6252 51 1 3726 6254
subst 6183 6186 6184 6250 6255
subst 6183 6184 140 6185 6256
subst 6182 5730 140 6257 6254
mp 5952 6180 6258
subst 5722 5731 5396 5951 6259
mp 5695 5721 6260
+ 54 728
= 6262 0
+ 3827 3002
+ 3826 3001
= 6265 5399
+ 3833 3013
= 6267 5410
+ 3837 3017
= 6269 5419
imp 6268 6270
imp 2778 6271
+ 3843 3029
= 6273 8
+ 3847 3033
= 6275 2793
imp 6274 6276
imp 2778 6277
all 6278
+ 3854 3046
= 6280 8
+ 3858 3050
= 6282 348
imp 6281 6283
imp 2798 6284
all 6285
all 6286
spec 3880 3001 3881
spec 6287 1 6288
spec 6279 5399 6289
spec 6272 0 6290
mp 2778 6291 2833
+ 2576 3000
= 6293 5398
+ 2595 3012
= 6295 5409
+ 3891 3084
= 6297 5483
imp 6296 6298
imp 2778 6299
+ 2621 3028
= 6301 8
+ 3899 3092
= 6303 2793
imp 6302 6304
imp 2778 6305
all 6306
+ 2644 3045
= 6308 8
+ 3908 3101
= 6310 348
imp 6309 6311
imp 2798 6312
all 6313
all 6314
+ 3918 2665
= 6316 348
imp 3917 6317
imp 2798 6318
all 6319
all 6320
all 6321
spec 2826 2576 2827
spec 6322 3000 6323
spec 6315 1 6324
spec 6307 5398 6325
spec 6300 8 6326
mp 2778 6327 2833
+ 2575 2999
= 6329 5397
+ 2594 3011
= 6331 5408
+ 2782 3129
= 6333 5529
imp 6332 6334
imp 2778 6335
+ 2620 3027
= 6337 8
+ 2791 3137
= 6339 2793
imp 6338 6340
imp 2778 6341
all 6342
+ 2643 3044
= 6344 8
+ 2802 3146
= 6346 348
imp 6345 6347
imp 2798 6348
all 6349
all 6350
spec 3964 2999 3965
spec 6351 1 6352
spec 6343 5397 6353
spec 6336 20 6354
mp 2778 6355 2833
+ 2840 3174
= 6357 5575
imp 4613 6358
imp 2778 6359
+ 2849 3182
= 6361 2793
imp 4619 6362
imp 2778 6363
all 6364
+ 2858 3191
= 6366 348
imp 4626 6367
imp 2798 6368
all 6369
all 6370
spec 4003 2566 4004
spec 6371 1 6372
spec 6365 2557 6373
spec 6360 125 6374
mp 2778 6375 2833
mp 4611 6376 4701
mp 6330 6356 6377
mp 6294 6328 6378
mp 6266 6292 6379
= 6262 4088
imp 2460 6381
imp 4087 6382
+ 54 1110
= 6384 11
imp 3299 6385
imp 4092 6386
all 6387
spec 4102 436 4103
spec 6388 3827 6389
spec 6383 3002 6390
mp 4085 6391 4172
mp 3290 6392 3819
subst 6263 6264 5400 6380 6393
spec 919 436 1217
subst 5698 2682 5400 6394 6395
mp 5694 6261 6396
subst 5391 5401 5389 5693 6397
refl 5373
law 6399
subst 5390 5373 5389 6398 6400
+ 5389 4219
+ 5388 3318
= 6403 5388
+ 5416 3326
= 6405 5416
+ 5421 4225
= 6407 5421
imp 6406 6408
imp 2778 6409
+ 2611 5383
+ 2585 6411
+ 2572 6412
+ 2584 6413
+ 2399 6414
+ 6415 3337
= 6416 8
+ 51 6415
+ 6418 4238
= 6419 2793
imp 6417 6420
imp 2778 6421
all 6422
+ 2634 5383
+ 2611 6424
+ 2591 6425
+ 2555 6426
+ 2584 6427
+ 6428 3349
= 6429 8
+ 51 6428
+ 6431 4252
= 6432 348
imp 6430 6433
imp 2798 6434
all 6435
all 6436
+ 2656 5383
+ 2634 6438
+ 2617 6439
+ 2585 6440
+ 2555 6441
+ 6442 125
= 6443 8
+ 51 6442
+ 6445 2665
= 6446 348
imp 6444 6447
imp 2798 6448
all 6449
all 6450
all 6451
spec 2826 5388 2827
spec 6452 3318 6453
spec 6437 1 6454
spec 6423 5388 6455
spec 6410 0 6456
mp 2778 6457 2833
+ 5387 3317
= 6459 5387
+ 5415 3325
= 6461 5415
+ 5485 3383
= 6463 5485
imp 6462 6464
imp 2583 6465
+ 6414 3336
= 6467 8
+ 58 6414
+ 6469 3390
= 6470 2628
imp 6468 6471
imp 2583 6472
all 6473
+ 6427 3348
= 6475 8
+ 58 6427
+ 6477 3398
= 6478 348
imp 6476 6479
imp 2633 6480
all 6481
all 6482
+ 6441 125
= 6484 8
+ 58 6441
+ 6486 2665
= 6487 348
imp 6485 6488
imp 2633 6489
all 6490
all 6491
all 6492
spec 2681 5387 2694
spec 6493 3317 6494
spec 6483 54 6495
spec 6474 5387 6496
spec 6466 8 6497
mp 2583 6498 2700
+ 5386 3316
= 6500 5386
+ 5414 3324
= 6502 5414
+ 5531 3425
= 6504 5531
imp 6503 6505
imp 2583 6506
+ 6413 3335
= 6508 8
+ 58 6413
+ 6510 3432
= 6511 2628
imp 6509 6512
imp 2583 6513
all 6514
+ 6426 3347
= 6516 8
+ 58 6426
+ 6518 3440
= 6519 348
imp 6517 6520
imp 2633 6521
all 6522
all 6523
+ 6440 125
= 6525 8
+ 58 6440
+ 6527 2665
= 6528 348
imp 6526 6529
imp 2633 6530
all 6531
all 6532
all 6533
spec 2681 5386 2694
spec 6534 3316 6535
spec 6524 54 6536
spec 6515 5386 6537
spec 6507 20 6538
mp 2583 6539 2700
+ 5385 2994
= 6541 5385
+ 5413 3007
= 6543 5413
+ 5577 3467
= 6545 5577
imp 6544 6546
imp 2778 6547
+ 6412 3023
= 6549 8
+ 51 6412
+ 6551 3474
= 6552 2793
imp 6550 6553
imp 2778 6554
all 6555
+ 6425 3040
= 6557 8
+ 51 6425
+ 6559 3482
= 6560 348
imp 6558 6561
imp 2798 6562
all 6563
all 6564
+ 6439 125
= 6566 8
+ 51 6439
+ 6568 2665
= 6569 348
imp 6567 6570
imp 2798 6571
all 6572
all 6573
all 6574
spec 2826 5385 2827
spec 6575 2994 6576
spec 6565 1 6577
spec 6556 5385 6578
spec 6548 125 6579
mp 2778 6580 2833
+ 5384 2993
= 6582 5384
+ 5412 3006
= 6584 5412
+ 5622 3218
= 6586 5622
imp 6585 6587
imp 2583 6588
+ 6411 3022
= 6590 8
+ 58 6411
+ 6592 3225
= 6593 2628
imp 6591 6594
imp 2583 6595
all 6596
+ 6424 3039
= 6598 8
+ 58 6424
+ 6600 3233
= 6601 348
imp 6599 6602
imp 2633 6603
all 6604
all 6605
+ 6438 125
= 6607 8
+ 58 6438
+ 6609 2665
= 6610 348
imp 6608 6611
imp 2633 6612
all 6613
all 6614
all 6615
spec 2681 5384 2694
spec 6616 2993 6617
spec 6606 54 6618
spec 6597 5384 6619
spec 6589 140 6620
mp 2583 6621 2700
+ 5383 1
= 6623 5383
+ 5660 3256
= 6625 5660
imp 6624 6626
imp 2583 6627
= 6623 8
= 6625 2628
imp 6629 6630
imp 2583 6631
all 6632
= 6625 348
imp 6629 6634
imp 2633 6635
all 6636
all 6637
+ 5383 125
= 6639 8
+ 5660 2665
= 6641 348
imp 6640 6642
imp 2633 6643
all 6644
all 6645
all 6646
spec 2681 5383 2694
spec 6647 1 6648
spec 6638 54 6649
spec 6633 5383 6650
spec 6628 436 6651
mp 2583 6652 2700
spec 3 5383 1217
mp 6624 6653 6654
mp 6583 6622 6655
mp 6542 6581 6656
mp 6501 6540 6657
mp 6460 6499 6658
mp 6404 6458 6659
= 5374 5389
+ 2564 5416
= 5310 6662
+ 6662 0
= 5381 6664
imp 4480 6665
imp 6663 6666
= 5334 8
+ 5334 1
= 6669 11
imp 4480 6670
imp 6668 6671
all 6672
= 5358 8
+ 5358 20
= 6675 11
imp 613 6676
imp 6674 6677
all 6678
all 6679
spec 917 5374 1217
spec 6680 1 6681
spec 6673 5389 6682
spec 6667 4219 6683
= 5310 0
+ 54 5317
+ 54 5309
= 6687 0
+ 2584 2556
+ 2571 6689
+ 2382 6690
+ 2364 6691
+ 51 6692
+ 3827 6693
+ 3826 6692
= 6695 5388
+ 2555 2598
+ 2554 6697
+ 2399 6698
+ 2382 6699
+ 3833 6700
= 6701 5416
+ 51 6700
+ 3837 6703
= 6704 5421
imp 6702 6705
imp 2778 6706
+ 2585 4230
+ 2572 6708
+ 2584 6709
+ 2399 6710
+ 3843 6711
= 6712 8
+ 51 6711
+ 3847 6714
= 6715 2793
imp 6713 6716
imp 2778 6717
all 6718
+ 2611 4244
+ 2591 6720
+ 2555 6721
+ 2584 6722
+ 3854 6723
= 6724 8
+ 51 6723
+ 3858 6726
= 6727 348
imp 6725 6728
imp 2798 6729
all 6730
all 6731
spec 3880 6692 3881
spec 6732 1 6733
spec 6719 5388 6734
spec 6707 0 6735
mp 2778 6736 2833
+ 2576 6691
= 6738 5387
+ 2595 6699
= 6740 5415
+ 58 6699
+ 3891 6742
= 6743 5485
imp 6741 6744
imp 2705 6745
+ 2621 6710
= 6747 8
+ 58 6710
+ 3899 6749
= 6750 2628
imp 6748 6751
imp 2705 6752
all 6753
+ 2644 6722
= 6755 8
+ 58 6722
+ 3908 6757
= 6758 348
imp 6756 6759
imp 2724 6760
all 6761
all 6762
spec 3925 6691 3926
spec 6763 54 6764
spec 6754 5387 6765
spec 6746 8 6766
mp 2705 6767 2773
+ 2575 6690
= 6769 5386
+ 2594 6698
= 6771 5414
+ 58 6698
+ 2782 6773
= 6774 5531
imp 6772 6775
imp 2705 6776
+ 2620 6709
= 6778 8
+ 58 6709
+ 2791 6780
= 6781 2628
imp 6779 6782
imp 2705 6783
all 6784
+ 2643 6721
= 6786 8
+ 58 6721
+ 2802 6788
= 6789 348
imp 6787 6790
imp 2724 6791
all 6792
all 6793
spec 6094 6690 6095
spec 6794 54 6795
spec 6785 5386 6796
spec 6777 20 6797
mp 2705 6798 2773
+ 2574 6689
= 6800 5385
+ 2593 6697
= 6802 5413
+ 51 6697
+ 2840 6804
= 6805 5577
imp 6803 6806
imp 2778 6807
+ 2619 6708
= 6809 8
+ 51 6708
+ 2849 6811
= 6812 2793
imp 6810 6813
imp 2778 6814
all 6815
+ 2642 6720
= 6817 8
+ 51 6720
+ 2858 6819
= 6820 348
imp 6818 6821
imp 2798 6822
all 6823
all 6824
spec 4003 6689 4004
spec 6825 1 6826
spec 6816 5385 6827
spec 6808 125 6828
mp 2778 6829 2833
+ 58 2598
+ 2886 6831
= 6832 5622
imp 5619 6833
imp 2705 6834
+ 58 4230
+ 2895 6836
= 6837 2628
imp 5627 6838
imp 2705 6839
all 6840
+ 58 4244
+ 2904 6842
= 6843 348
imp 5635 6844
imp 2724 6845
all 6846
all 6847
spec 5940 2556 5941
spec 6848 54 6849
spec 6841 5384 6850
spec 6835 140 6851
mp 2705 6852 2773
mp 5617 6853 5688
mp 6801 6830 6854
mp 6770 6799 6855
mp 6739 6768 6856
mp 6696 6737 6857
= 5317 6693
= 5309 0
= 6687 4088
imp 6860 6861
imp 4087 6862
= 5333 0
+ 54 5333
= 6865 11
imp 6864 6866
imp 4092 6867
all 6868
spec 4102 5317 4103
spec 6869 3827 6870
spec 6863 6693 6871
mp 4085 6872 4172
+ 2564 6691
+ 51 6874
+ 6875 3829
+ 6874 3828
= 6877 6692
+ 921 6699
+ 6879 3834
= 6880 6700
+ 51 6879
+ 6882 3838
= 6883 6703
imp 6881 6884
imp 2778 6885
+ 2571 6710
+ 6887 3844
= 6888 8
+ 51 6887
+ 6890 3848
= 6891 2793
imp 6889 6892
imp 2778 6893
all 6894
+ 2554 6722
+ 6896 3855
= 6897 8
+ 51 6896
+ 6899 3859
= 6900 348
imp 6898 6901
imp 2798 6902
all 6903
all 6904
+ 2634 4259
+ 2617 6906
+ 2585 6907
+ 2572 6908
+ 6909 125
= 6910 8
+ 51 6909
+ 6912 2665
= 6913 348
imp 6911 6914
imp 2798 6915
all 6916
all 6917
all 6918
spec 2826 6874 2827
spec 6919 3828 6920
spec 6905 1 6921
spec 6895 6692 6922
spec 6886 0 6923
mp 2778 6924 2833
+ 6691 3317
= 6926 6691
+ 6699 3325
= 6928 6699
+ 51 6699
+ 6930 3892
= 6931 6742
imp 6929 6932
imp 2705 6933
+ 6710 3336
= 6935 8
+ 51 6710
+ 6937 3900
= 6938 2628
imp 6936 6939
imp 2705 6940
all 6941
+ 6722 3348
= 6943 8
+ 51 6722
+ 6945 3909
= 6946 348
imp 6944 6947
imp 2724 6948
all 6949
all 6950
+ 6908 125
= 6952 8
+ 51 6908
+ 6954 2738
= 6955 348
imp 6953 6956
imp 2724 6957
all 6958
all 6959
all 6960
spec 2754 6691 2767
spec 6961 3317 6962
spec 6951 54 6963
spec 6942 6691 6964
spec 6934 8 6965
mp 2705 6966 2773
+ 6690 3316
= 6968 6690
+ 6698 3324
= 6970 6698
+ 6773 3425
= 6972 6773
imp 6971 6973
imp 2583 6974
+ 6709 3335
= 6976 8
+ 6780 3432
= 6978 2628
imp 6977 6979
imp 2583 6980
all 6981
+ 6721 3347
= 6983 8
+ 6788 3440
= 6985 348
imp 6984 6986
imp 2633 6987
all 6988
all 6989
+ 6907 125
= 6991 8
+ 58 6907
+ 6993 2665
= 6994 348
imp 6992 6995
imp 2633 6996
all 6997
all 6998
all 6999
spec 2681 6690 2694
spec 7000 3316 7001
spec 6990 54 7002
spec 6982 6690 7003
spec 6975 20 7004
mp 2583 7005 2700
+ 6689 2994
= 7007 6689
+ 6697 3007
= 7009 6697
+ 6804 3467
= 7011 6804
imp 7010 7012
imp 2778 7013
+ 6708 3023
= 7015 8
+ 6811 3474
= 7017 2793
imp 7016 7018
imp 2778 7019
all 7020
+ 6720 3040
= 7022 8
+ 6819 3482
= 7024 348
imp 7023 7025
imp 2798 7026
all 7027
all 7028
+ 6906 125
= 7030 8
+ 51 6906
+ 7032 2665
= 7033 348
imp 7031 7034
imp 2798 7035
all 7036
all 7037
all 7038
spec 2826 6689 2827
spec 7039 2994 7040
spec 7029 1 7041
spec 7021 6689 7042
spec 7014 125 7043
mp 2778 7044 2833
+ 6831 3218
= 7046 6831
imp 4406 7047
imp 2583 7048
+ 6836 3225
= 7050 2628
imp 4412 7051
imp 2583 7052
all 7053
+ 6842 3233
= 7055 348
imp 4420 7056
imp 2633 7057
all 7058
all 7059
+ 58 4259
+ 7061 2665
= 7062 348
imp 4429 7063
imp 2633 7064
all 7065
all 7066
all 7067
spec 2681 2556 2694
spec 7068 2993 7069
spec 7060 54 7070
spec 7054 2556 7071
spec 7049 140 7072
mp 2583 7073 2700
mp 4404 7074 4470
mp 7008 7045 7075
mp 6969 7006 7076
mp 6927 6967 7077
mp 6878 6925 7078
= 5316 6875
+ 2564 6879
= 5308 7081
+ 7081 0
= 5309 7083
imp 613 7084
imp 7082 7085
= 5332 8
= 5333 11
imp 4093 7088
imp 7087 7089
all 7090
= 5356 8
+ 5356 20
= 7093 11
imp 613 7094
imp 7092 7095
all 7096
all 7097
spec 917 5316 1217
spec 7098 8 7099
spec 7091 6875 7100
spec 7086 3829 7101
= 5308 0
+ 2382 5727
+ 2564 7104
+ 51 7105
+ 7106 5400
+ 7105 5399
= 7108 6874
+ 2399 5737
+ 921 7110
+ 7111 5410
= 7112 6879
+ 51 7111
+ 7114 5419
= 7115 6882
imp 7113 7116
imp 2778 7117
+ 2584 5751
+ 2571 7119
+ 7120 5431
= 7121 8
+ 51 7120
+ 7123 5435
= 7124 2793
imp 7122 7125
imp 2778 7126
all 7127
+ 2555 5766
+ 2554 7129
+ 7130 5447
= 7131 8
+ 51 7130
+ 7133 5451
= 7134 348
imp 7132 7135
imp 2798 7136
all 7137
all 7138
+ 2634 3058
+ 2617 7140
+ 2585 7141
+ 2572 7142
+ 7143 125
= 7144 8
+ 51 7143
+ 7146 2665
= 7147 348
imp 7145 7148
imp 2798 7149
all 7150
all 7151
all 7152
spec 2826 7105 2827
spec 7153 5399 7154
spec 7139 1 7155
spec 7128 6874 7156
spec 7118 0 7157
mp 2778 7158 2833
+ 7104 5398
= 7160 6691
+ 7110 5409
= 7162 6699
+ 51 7110
+ 7164 5483
= 7165 6930
imp 7163 7166
imp 2778 7167
+ 7119 5430
= 7169 8
+ 51 7119
+ 7171 5492
= 7172 2793
imp 7170 7173
imp 2778 7174
all 7175
+ 7129 5446
= 7177 8
+ 51 7129
+ 7179 5501
= 7180 348
imp 7178 7181
imp 2798 7182
all 7183
all 7184
+ 7142 125
= 7186 8
+ 51 7142
+ 7188 2665
= 7189 348
imp 7187 7190
imp 2798 7191
all 7192
all 7193
all 7194
spec 2826 7104 2827
spec 7195 5398 7196
spec 7185 1 7197
spec 7176 6691 7198
spec 7168 8 7199
mp 2778 7200 2833
+ 5727 5397
= 7202 6690
+ 5737 5408
= 7204 6698
+ 58 5737
+ 7206 5529
= 7207 6773
imp 7205 7208
imp 2583 7209
+ 5751 5429
= 7211 8
+ 58 5751
+ 7213 5538
= 7214 2628
imp 7212 7215
imp 2583 7216
all 7217
+ 5766 5445
= 7219 8
+ 58 5766
+ 7221 5547
= 7222 348
imp 7220 7223
imp 2633 7224
all 7225
all 7226
+ 7141 125
= 7228 8
+ 58 7141
+ 7230 2665
= 7231 348
imp 7229 7232
imp 2633 7233
all 7234
all 7235
all 7236
spec 2681 5727 2694
spec 7237 5397 7238
spec 7227 54 7239
spec 7218 6690 7240
spec 7210 20 7241
mp 2583 7242 2700
+ 5726 2557
= 7244 6689
+ 5736 2599
= 7246 6697
+ 5889 5575
= 7248 6804
imp 7247 7249
imp 2778 7250
+ 5750 4231
= 7252 8
+ 5896 5584
= 7254 2793
imp 7253 7255
imp 2778 7256
all 7257
+ 5765 4245
= 7259 8
+ 5904 5593
= 7261 348
imp 7260 7262
imp 2798 7263
all 7264
all 7265
+ 7140 125
= 7267 8
+ 51 7140
+ 7269 2665
= 7270 348
imp 7268 7271
imp 2798 7272
all 7273
all 7274
all 7275
spec 2826 5726 2827
spec 7276 2557 7277
spec 7266 1 7278
spec 7258 6689 7279
spec 7251 125 7280
mp 2778 7281 2833
+ 2993 2556
= 7283 2556
+ 3006 2598
= 7285 2598
+ 5916 2888
= 7287 6831
imp 7286 7288
imp 2583 7289
+ 3022 4230
= 7291 8
+ 5921 4413
= 7293 2628
imp 7292 7294
imp 2583 7295
all 7296
+ 3039 4244
= 7298 8
+ 5927 4421
= 7300 348
imp 7299 7301
imp 2633 7302
all 7303
all 7304
+ 58 3058
+ 7306 2665
= 7307 348
imp 3241 7308
imp 2633 7309
all 7310
all 7311
all 7312
spec 2681 2993 2694
spec 7313 2556 7314
spec 7305 54 7315
spec 7297 2556 7316
spec 7290 140 7317
mp 2583 7318 2700
+ 3256 2930
= 7320 2930
imp 2705 7321
imp 2705 7322
= 7320 2628
imp 2934 7324
imp 2705 7325
all 7326
= 7320 348
imp 2934 7328
imp 2724 7329
all 7330
all 7331
spec 3277 54 3278
spec 7332 54 7333
spec 7327 54 7334
spec 7323 436 7335
mp 2705 7336 2773
mp 2705 7337 2773
mp 7284 7319 7338
mp 7245 7282 7339
mp 7203 7243 7340
mp 7161 7201 7341
mp 7109 7159 7342
= 1057 7106
+ 2564 7111
= 5307 7345
+ 7345 0
= 5308 7347
imp 5698 7348
imp 7346 7349
= 5331 8
= 5332 11
imp 5704 7352
imp 7351 7353
all 7354
= 5354 8
+ 5354 20
= 7357 11
imp 613 7358
imp 7356 7359
all 7360
all 7361
spec 917 1057 1217
spec 7362 572 7363
spec 7355 7106 7364
spec 7350 5400 7365
= 5307 0
+ 5979 5730
+ 5978 5729
= 7369 7105
+ 5984 5739
= 7371 7111
+ 5987 5743
= 7373 7114
imp 7372 7374
imp 2778 7375
+ 5993 5753
= 7377 8
+ 5996 5757
= 7379 2793
imp 7378 7380
imp 2778 7381
all 7382
+ 6003 5768
= 7384 8
+ 6006 5772
= 7386 348
imp 7385 7387
imp 2798 7388
all 7389
all 7390
+ 2585 3360
+ 2572 7392
+ 7393 125
= 7394 8
+ 51 7393
+ 7396 2665
= 7397 348
imp 7395 7398
imp 2798 7399
all 7400
all 7401
all 7402
spec 2826 5978 2827
spec 7403 5729 7404
spec 7391 1 7405
spec 7383 7105 7406
spec 7376 0 7407
mp 2778 7408 2833
+ 5977 5728
= 7410 7104
+ 5983 5738
= 7412 7110
+ 6034 5802
= 7414 7164
imp 7413 7415
imp 2778 7416
+ 5992 5752
= 7418 8
+ 6041 5810
= 7420 2793
imp 7419 7421
imp 2778 7422
all 7423
+ 6002 5767
= 7425 8
+ 6049 5819
= 7427 348
imp 7426 7428
imp 2798 7429
all 7430
all 7431
+ 7392 125
= 7433 8
+ 51 7392
+ 7435 2665
= 7436 348
imp 7434 7437
imp 2798 7438
all 7439
all 7440
all 7441
spec 2826 5977 2827
spec 7442 5728 7443
spec 7432 1 7444
spec 7424 7104 7445
spec 7417 8 7446
mp 2778 7447 2833
+ 3316 5727
= 7449 5727
+ 3324 5737
= 7451 5737
+ 6070 5847
= 7453 7206
imp 7452 7454
imp 2583 7455
+ 3335 5751
= 7457 8
+ 6075 5855
= 7459 2628
imp 7458 7460
imp 2583 7461
all 7462
+ 3347 5766
= 7464 8
+ 6081 5864
= 7466 348
imp 7465 7467
imp 2633 7468
all 7469
all 7470
+ 58 3360
+ 7472 2665
= 7473 348
imp 3448 7474
imp 2633 7475
all 7476
all 7477
all 7478
spec 2681 3316 2694
spec 7479 5727 7480
spec 7471 54 7481
spec 7463 5727 7482
spec 7456 20 7483
mp 2583 7484 2700
+ 2994 5726
= 7486 5726
+ 3007 5736
= 7488 5736
+ 3467 5889
= 7490 5889
imp 7489 7491
imp 2778 7492
+ 3023 5750
= 7494 8
+ 3474 5896
= 7496 2793
imp 7495 7497
imp 2778 7498
all 7499
+ 3040 5765
= 7501 8
+ 3482 5904
= 7503 348
imp 7502 7504
imp 2798 7505
all 7506
all 7507
spec 5042 5726 5043
spec 7508 1 7509
spec 7500 5726 7510
spec 7493 125 7511
mp 2778 7512 2833
+ 3218 5916
= 7514 5916
imp 3506 7515
imp 2705 7516
+ 3225 5921
= 7518 2628
imp 3512 7519
imp 2705 7520
all 7521
+ 3233 5927
= 7523 348
imp 3519 7524
imp 2724 7525
all 7526
all 7527
+ 3242 2738
= 7529 348
imp 3241 7530
imp 2724 7531
all 7532
all 7533
all 7534
spec 2754 2993 2767
spec 7535 2993 7536
spec 7528 54 7537
spec 7522 2993 7538
spec 7517 140 7539
mp 2705 7540 2773
mp 3504 7541 3557
mp 7487 7513 7542
mp 7450 7485 7543
mp 7411 7448 7544
mp 7370 7409 7545
= 125 6128
+ 6128 0
= 5307 7548
imp 3572 7549
imp 7547 7550
= 5331 11
imp 2460 7552
imp 2417 7553
all 7554
+ 436 20
= 7556 11
imp 613 7557
imp 2430 7558
all 7559
all 7560
spec 917 20 1217
spec 7561 140 7562
spec 7555 5979 7563
spec 7551 5730 7564
mp 6104 7565 6177
mp 5952 7566 6258
subst 7367 7368 7106 7546 7567
mp 7344 7366 7568
mp 5694 7569 6396
subst 7103 7107 6875 7343 7570
mp 7080 7102 7571
mp 4084 7572 4209
subst 6860 6876 6693 7079 7573
mp 6859 6873 7574
subst 6688 6694 5389 6858 7575
spec 919 5317 1217
subst 6685 6686 5389 7576 7577
mp 6661 6684 7578
mp 4476 7579 5118
subst 5382 6402 5389 6660 7580
subst 5382 5389 5373 6401 7581
mp 5379 5380 7582
intro 7583
mp 5330 5377 7584
+ 5320 0
= 7586 5308
imp 7587 92
all 7588
imp 7589 92
+ 5337 0
= 7591 5332
imp 7592 92
all 7593
imp 7594 92
+ 5332 8
= 5343 7596
imp 7597 92
all 7598
imp 7599 92
imp 5302 7600
imp 7595 7601
+ 5710 0
= 7603 5356
imp 7604 92
all 7605
imp 7606 92
+ 5712 0
+ 5356 8
= 7608 7609
imp 7610 92
all 7611
imp 7612 92
imp 121 7613
imp 7607 7614
all 7615
+ 572 728
+ 7617 1098
+ 7618 0
= 7619 125
imp 7620 92
all 7621
imp 7622 92
+ 7618 20
+ 7624 0
= 7625 148
imp 7626 92
all 7627
imp 7628 92
imp 121 7629
imp 7623 7630
all 7631
all 7632
spec 157 5372 1217
spec 7633 5316 7634
spec 7616 572 7635
spec 7602 8 7636
= 5235 5290
imp 7638 92
all 7639
imp 7640 92
+ 5319 0
= 7642 5307
imp 7643 92
all 7644
imp 7645 92
+ 5336 0
= 7647 5331
imp 7648 92
all 7649
imp 7650 92
= 2446 8
imp 7652 92
all 7653
imp 7654 92
+ 5331 8
= 7591 7656
imp 7657 92
all 7658
imp 7659 92
imp 7655 7660
imp 7651 7661
+ 5709 0
= 7663 5354
imp 7664 92
all 7665
imp 7666 92
+ 5966 0
+ 5354 8
= 7668 7669
imp 7670 92
all 7671
imp 7672 92
imp 121 7673
imp 7667 7674
all 7675
+ 7617 0
= 7677 125
imp 7678 92
all 7679
imp 7680 92
+ 7617 20
+ 7682 0
= 7683 148
imp 7684 92
all 7685
imp 7686 92
imp 121 7687
imp 7681 7688
all 7689
all 7690
spec 157 5371 1217
spec 7691 1057 7692
spec 7676 140 7693
spec 7662 572 7694
= 126 436
imp 7696 92
all 7697
imp 7698 92
= 592 140
imp 7700 92
all 7701
imp 7702 92
= 7647 1063
imp 7704 92
all 7705
imp 7706 92
imp 5234 7707
imp 7703 7708
= 571 436
imp 7710 92
all 7711
imp 7712 92
+ 6117 0
+ 436 8
= 7714 7715
imp 7716 92
all 7717
imp 7718 92
imp 121 7719
imp 7713 7720
all 7721
+ 572 0
= 7723 125
imp 7724 92
all 7725
imp 7726 92
+ 572 20
+ 7728 0
= 7729 148
imp 7730 92
all 7731
imp 7732 92
imp 121 7733
imp 7727 7734
all 7735
all 7736
spec 157 9 1217
spec 7737 20 7738
spec 7722 20 7739
spec 7709 140 7740
mp 2398 7741 1217
imp 4093 5234
spec 123 20 1217
spec 7743 140 7744
mp 2427 7745 1217
mp 7699 7742 7746
mp 7646 7695 7747
imp 3572 7655
spec 123 140 1217
spec 7749 572 7750
mp 2429 7751 1217
mp 7641 7748 7752
mp 7590 7637 7753
mp 5295 7754 1217
mp 5326 7585 7755
mp 5315 5318 7756
intro 7757
mp 5296 5306 7758
mp 2445 5289 7759
intro 7760
intro 7761
intro 7762
intro 7763
intro 7764
intro 7765
gen 7766
gen 7767
gen 7768
gen 7769
gen 7770
gen 7771
spec 2441 0 7772
spec 2440 2352 7773
spec 2426 58 7774
spec 2412 234 7775
spec 2394 20 7776
spec 2376 62 7777
mp 947 7778 1217
mp 972 7779 1217
mp 2351 7780 1217
mp 2353 7781 1217
mp 59 7782 1217
mp 2354 7783 1217
intro 7784
= 2366 0
= 0 9
= 9 0
+ 0 54
spec 18 0 1217
spec 17 54 7790
+ 8 54
= 0 7792
= 7792 0
s 2
s 4183
= 7796 206
refl 7795
law 7798
subst 7797 2 0 3584 7799
addS 0 1
law 7801
subst 7794 7795 206 7800 7802
refl 7789
law 7804
subst 7793 7789 206 7803 7805
subst 7788 7789 263 7791 7806
refl 206
law 7808
subst 7787 206 263 7807 7809
* 54 263
* 54 3823
= 7812 0
* 54 54
+ 7814 58
+ 7814 2364
= 7816 0
+ 54 58
+ 54 2364
= 7819 263
refl 7818
law 7821
subst 7820 58 0 3662 7822
+ 0 2364
= 7816 7824
spec 59 54 1217
refl 7815
law 7827
subst 7825 7814 54 7826 7828
subst 7817 7818 263 7823 7829
= 7811 7815
* 54 11
+ 2364 58
= 7832 7833
all 7834
spec 77 54 1217
spec 7835 54 7836
spec 7831 0 7837
subst 7813 7815 263 7830 7838
= 2366 58
refl 2352
law 7841
subst 7840 206 263 7807 7842
subst 7786 7811 263 7839 7843
subst 7786 263 206 7810 7844
mp 2354 7785 7845
intro 7846
mp 59 7847 3662
intro 7848
* 0 9
= 968 7850
refl 234
law 7852
subst 7851 8 54 1217 7853
mp 2353 7849 7854
intro 7855
= 72 67
refl 62
law 7858
subst 7857 8 54 1217 7859
mp 2351 7856 7860
intro 7861
imp 312 204
+ 161 0
= 7864 140
imp 7865 92
imp 538 7866
imp 7867 92
imp 7868 92
all 7869
imp 7870 92
imp 318 7871
imp 7872 92
imp 7863 7873
imp 7874 92
* 125 9
= 571 7876
imp 7877 92
all 7878
imp 7879 92
imp 7875 7880
imp 318 7881
= 298 436
imp 7883 92
imp 297 7884
imp 7885 92
imp 7886 92
all 7887
imp 7888 92
imp 343 7889
imp 7890 92
imp 557 7891
imp 7892 92
= 7723 968
imp 7894 92
all 7895
imp 7896 92
imp 7893 7897
imp 343 7898
all 7899
spec 976 20 1217
spec 7900 8 7901
spec 7882 0 7902
mp 343 7903 1217
mp 561 7904 1217
mp 972 7862 7905
intro 7906
all 7866
imp 7908 92
imp 7875 7909
all 7884
imp 7911 92
imp 7893 7912
all 7913
spec 950 20 1217
spec 7914 8 7915
spec 7910 0 7916
mp 561 7917 1217
mp 947 7907 7918
intro 7919
imp 768 267
imp 246 92
spec 568 0 1217
spec 567 1 7923
+ 7796 0
= 7925 4183
imp 7926 92
all 7927
imp 7928 92
spec 194 2 1217
+ 3823 0
= 7931 4183
imp 7932 92
all 7933
imp 7934 92
= 7925 3823
imp 7936 92
all 7937
imp 7938 92
s 6141
+ 7940 0
= 7941 3824
imp 7942 92
all 7943
imp 7944 92
+ 3824 0
= 7946 8
imp 7947 92
all 7948
imp 7949 92
= 7941 8
imp 7951 92
all 7952
imp 7953 92
imp 7950 7954
imp 7945 7955
s 1058
+ 7957 0
= 7958 20
imp 7959 92
all 7960
imp 7961 92
= 7958 8
imp 7963 92
all 7964
imp 7965 92
imp 121 7966
imp 7962 7967
all 7968
spec 138 7795 1217
spec 7969 263 7970
spec 7956 2 7971
+ 7795 1
= 7973 263
spec 7937 1 1217
+ 7796 1
= 7976 0
= 0 3823
= 3823 0
spec 4677 0 4697
mp 2705 7980 2773
mp 2583 7981 2700
= 0 2927
= 54 2928
+ 2564 54
= 54 7985
+ 7985 0
= 3823 7987
imp 117 7988
imp 7986 7989
spec 4102 0 4103
spec 4101 2928 7991
spec 7990 2927 7992
spec 4111 54 4113
mp 4155 7994 4166
mp 7984 7993 7995
+ 2364 1
= 0 7997
= 7997 0
= 7997 2
refl 2927
law 8001
subst 8000 58 0 3662 8002
subst 7999 2 0 3584 8003
subst 7998 2927 0 8004 8002
mp 7983 7996 8005
subst 7979 4674 2930 7982 8006
refl 263
law 8008
subst 7978 263 2930 8007 8009
spec 4447 0 4467
mp 2583 8011 2700
mp 2583 8012 2700
= 1 3256
= 7795 2930
+ 2364 54
= 7796 8016
+ 8016 0
= 7976 8018
imp 4480 8019
imp 8017 8020
= 7940 8
+ 7940 1
= 8023 11
imp 4480 8024
imp 8022 8025
all 8026
= 7957 8
+ 7957 20
= 8029 11
imp 613 8030
imp 8028 8031
all 8032
all 8033
spec 917 7795 1217
spec 8034 1 8035
spec 8027 2930 8036
spec 8021 3256 8037
= 7796 0
+ 54 2
+ 54 4183
= 8041 0
= 2 2927
= 4183 0
= 8041 7987
imp 8044 8045
imp 7986 8046
= 6141 0
+ 54 6141
= 8049 11
imp 8048 8050
imp 4092 8051
all 8052
spec 4102 2 4103
spec 8053 2928 8054
spec 8047 2927 8055
mp 7984 8056 7995
+ 2927 3256
= 8058 2927
imp 2778 8059
imp 2583 8060
= 8058 2628
imp 3261 8062
imp 2583 8063
all 8064
= 8058 348
imp 3261 8066
imp 2633 8067
all 8068
all 8069
spec 2951 1 2952
spec 8070 54 8071
spec 8065 1 8072
spec 8061 0 8073
mp 2583 8074 2700
mp 2778 8075 2833
= 8 7997
+ 7997 0
= 4183 8078
imp 4480 8079
imp 8077 8080
= 6141 11
imp 4480 8082
imp 40 8083
all 8084
spec 916 1 3577
spec 8085 2927 8086
spec 8081 3256 8087
mp 7983 8088 8005
spec 5083 1 5084
mp 5106 8090 5112
mp 8014 8089 8091
subst 8044 8058 2927 8076 8092
mp 8043 8057 8093
subst 8042 4674 2930 7982 8094
spec 919 2 1217
subst 8039 8040 2930 8095 8096
mp 8015 8038 8097
mp 8014 8098 8091
subst 7977 4444 2930 8013 8099
subst 7977 2930 263 8010 8100
mp 7974 7975 8101
intro 8102
mp 7939 7972 8103
= 7946 21
imp 8105 92
all 8106
imp 8107 92
imp 121 8108
imp 343 8109
= 7946 148
imp 8111 92
all 8112
imp 8113 92
imp 121 8114
imp 318 8115
all 8116
all 8117
spec 157 54 1217
spec 8118 0 8119
spec 8117 0 8120
spec 8110 1 8121
imp 4108 267
spec 123 54 1217
spec 8123 0 8124
subst 5266 0 54 1217 5268
mp 4108 8125 8126
mp 267 8122 8127
mp 246 8128 1217
mp 7935 8104 8129
mp 7929 7930 8130
intro 8131
mp 7922 7924 8132
intro 8133
gen 8134
spec 7921 8 8135
mp 1036 8136 1217
mp 343 7920 8137
intro 8138
intro 8139
gen 8140
gen 8141
gen 8142
mp 1041 1217 8143
= 7723 140
imp 8145 92
all 8146
imp 8147 92
s 1345
+ 8149 0
= 8150 470
imp 8151 92
all 8152
imp 8153 92
imp 121 8154
imp 343 8155
imp 8148 8156
all 8157
= 5291 125
imp 8159 92
all 8160
imp 8161 92
s 1848
+ 8163 0
= 8164 161
imp 8165 92
all 8166
imp 8167 92
imp 121 8168
imp 343 8169
imp 8162 8170
all 8171
all 8172
spec 993 20 1217
spec 8173 8 8174
spec 8158 0 8175
spec 990 0 8176
mp 1045 8177 1217
mp 267 8178 1217
spec 110 0 1217
mp 110 8179 8180
intro 8181
intro 8182
gen 8183
gen 8184
gen 8185
mp 1056 1217 8186
+ 8 436
+ 8188 6202
s 8189
+ 8190 0
+ 6184 7556
= 8191 8192
imp 8193 92
all 8194
imp 8195 92
imp 347 8196
+ 8 728
+ 8198 3760
s 8199
+ 8200 0
+ 728 20
+ 2755 8202
= 8201 8203
imp 8204 92
all 8205
imp 8206 92
imp 347 8207
all 8208
+ 8 125
+ 728 1
+ 8210 8211
s 8212
+ 8213 0
+ 1 728
+ 8215 911
= 8214 8216
imp 8217 92
all 8218
imp 8219 92
imp 347 8220
all 8221
all 8222
+ 8210 6202
s 8224
+ 8225 0
+ 6184 911
= 8226 8227
imp 8228 92
all 8229
imp 8230 92
imp 347 8231
all 8232
all 8233
all 8234
+ 8227 0
= 8236 8224
imp 8237 92
all 8238
imp 8239 92
imp 8240 92
+ 2755 930
+ 8242 0
= 8243 8
imp 8244 92
all 8245
imp 8246 92
imp 8247 92
= 10 8242
imp 8249 92
all 8250
imp 8251 92
imp 8248 8252
+ 45 1058
+ 1062 21
spec 568 8255 1217
spec 8253 8254 8256
+ 20 8224
s 8258
+ 8259 0
= 8260 8258
imp 8261 92
all 8262
imp 8263 92
+ 8 8254
spec 194 8265 1217
+ 9 8227
+ 8267 0
= 8268 8258
imp 8269 92
all 8270
imp 8271 92
= 8260 8267
imp 8273 92
all 8274
imp 8275 92
+ 1057 3760
+ 125 8277
s 8278
+ 8279 0
+ 181 8242
= 8280 8281
imp 8282 92
all 8283
imp 8284 92
+ 8281 0
= 8286 8
imp 8287 92
all 8288
imp 8289 92
= 8280 8
imp 8291 92
all 8292
imp 8293 92
imp 8290 8294
imp 8285 8295
+ 5307 8211
+ 140 8297
s 8298
+ 8299 0
= 8300 20
imp 8301 92
all 8302
imp 8303 92
= 8300 8
imp 8305 92
all 8306
imp 8307 92
imp 121 8308
imp 8304 8309
all 8310
+ 206 8255
s 8265
spec 138 8313 1217
spec 8311 8312 8314
spec 8296 8265 8315
+ 8313 1
= 8317 8312
spec 8274 1 1217
+ 8259 1
= 8320 0
+ 2399 54
+ 2382 8322
+ 2364 8323
+ 58 8324
= 0 8267
= 8267 0
+ 2571 54
+ 921 8328
+ 2564 8329
+ 58 8330
+ 2399 1
+ 2382 8332
+ 2364 8333
+ 51 8334
+ 8331 8335
+ 8330 8334
= 8337 8324
+ 2554 54
+ 2571 8339
+ 921 8340
+ 2584 1
+ 2399 8342
+ 2382 8343
+ 8341 8344
+ 2584 54
+ 2399 8346
+ 2382 8347
= 8345 8348
+ 58 8341
+ 51 8344
+ 8350 8351
+ 58 8348
= 8352 8353
imp 8349 8354
imp 2583 8355
+ 2584 2565
+ 2399 8357
+ 2575 8358
= 8359 8
+ 58 2575
+ 51 8358
+ 8361 8362
= 8363 2628
imp 8360 8364
imp 2583 8365
all 8366
+ 2555 2586
+ 2584 8368
+ 2594 8369
= 8370 8
+ 51 8369
+ 5846 8372
= 8373 348
imp 8371 8374
imp 2633 8375
all 8376
all 8377
+ 2620 125
= 8379 8
+ 5854 2665
= 8381 348
imp 8380 8382
imp 2633 8383
all 8384
all 8385
all 8386
spec 2681 8330 2694
spec 8387 8334 8388
spec 8378 54 8389
spec 8367 8324 8390
spec 8356 0 8391
mp 2583 8392 2700
+ 8329 8333
= 8394 8323
+ 8340 8343
= 8396 8347
+ 51 8340
+ 58 8343
+ 8398 8399
+ 58 8347
= 8400 8401
imp 8397 8402
imp 2705 8403
+ 2574 8357
= 8405 8
+ 51 2574
+ 58 8357
+ 8407 8408
= 8409 2628
imp 8406 8410
imp 2705 8411
all 8412
+ 2593 8368
= 8414 8
+ 58 8368
+ 2840 8416
= 8417 348
imp 8415 8418
imp 2724 8419
all 8420
all 8421
+ 2619 125
= 8423 8
+ 2849 2738
= 8425 348
imp 8424 8426
imp 2724 8427
all 8428
all 8429
all 8430
spec 2754 8329 2767
spec 8431 8333 8432
spec 8422 54 8433
spec 8413 8323 8434
spec 8404 8 8435
mp 2705 8436 2773
+ 8328 8332
= 8438 8322
+ 8339 8342
= 8440 8346
+ 51 8339
+ 58 8342
+ 8442 8443
+ 58 8346
= 8444 8445
imp 8441 8446
imp 2705 8447
= 4646 8
+ 51 2573
+ 58 2565
+ 8450 8451
= 8452 2628
imp 8449 8453
imp 2705 8454
all 8455
= 4648 8
+ 58 2586
+ 2886 8458
= 8459 348
imp 8457 8460
imp 2724 8461
all 8462
all 8463
+ 2618 125
= 8465 8
+ 2895 2738
= 8467 348
imp 8466 8468
imp 2724 8469
all 8470
all 8471
all 8472
spec 2754 8328 2767
spec 8473 8332 8474
spec 8464 54 8475
spec 8456 8322 8476
spec 8448 20 8477
mp 2705 8478 2773
spec 4677 125 4697
mp 2705 8480 2773
mp 2583 8481 2700
mp 8439 8479 8482
mp 8395 8437 8483
mp 8338 8393 8484
= 8255 8335
= 206 8331
+ 2364 8341
= 9 8488
= 8227 0
+ 8488 0
= 8267 8491
imp 8490 8492
imp 8489 8493
= 181 8
= 8242 0
= 8281 11
imp 8496 8497
imp 8495 8498
all 8499
+ 275 20
= 8501 11
imp 613 8502
imp 6111 8503
all 8504
all 8505
spec 917 206 1217
spec 8506 8255 8507
spec 8500 8331 8508
spec 8494 8335 8509
+ 51 8330
+ 2571 1
+ 921 8512
+ 2564 8513
+ 58 8514
+ 8511 8515
+ 8330 8514
= 8517 8330
+ 2554 1
+ 2571 8519
+ 921 8520
+ 8341 8521
= 8522 8341
+ 51 8341
+ 58 8521
+ 8524 8525
= 8526 8350
imp 8523 8527
imp 2705 8528
= 3932 8
+ 51 2575
+ 58 3316
+ 8531 8532
= 8533 2628
imp 8530 8534
imp 2705 8535
all 8536
= 3934 8
= 6071 348
imp 8538 8539
imp 2724 8540
all 8541
all 8542
+ 2791 2738
= 8544 348
imp 8380 8545
imp 2724 8546
all 8547
all 8548
all 8549
spec 2754 8330 2767
spec 8550 8514 8551
spec 8543 54 8552
spec 8537 8330 8553
spec 8529 0 8554
mp 2705 8555 2773
+ 8329 8513
= 8557 8329
+ 8340 8520
= 8559 8340
+ 51 8520
+ 8398 8561
= 8562 8398
imp 8560 8563
imp 2778 8564
= 3971 8
+ 51 2994
+ 8407 8567
= 8568 2793
imp 8566 8569
imp 2778 8570
all 8571
= 3973 8
= 3975 348
imp 8573 8574
imp 2798 8575
all 8576
all 8577
+ 2849 2665
= 8579 348
imp 8424 8580
imp 2798 8581
all 8582
all 8583
all 8584
spec 2826 8329 2827
spec 8585 8513 8586
spec 8578 1 8587
spec 8572 8329 8588
spec 8565 8 8589
mp 2778 8590 2833
+ 8328 8512
= 8592 8328
+ 8339 8519
= 8594 8339
+ 51 8519
+ 8442 8596
= 8597 8442
imp 8595 8598
imp 2778 8599
= 4010 8
+ 51 2993
+ 8450 8602
= 8603 2793
imp 8601 8604
imp 2778 8605
all 8606
= 4012 8
= 4014 348
imp 8608 8609
imp 2798 8610
all 8611
all 8612
+ 2895 2665
= 8614 348
imp 8466 8615
imp 2798 8616
all 8617
all 8618
all 8619
spec 2826 8328 2827
spec 8620 8512 8621
spec 8613 1 8622
spec 8607 8328 8623
spec 8600 20 8624
mp 2778 8625 2833
spec 4052 125 4075
mp 2778 8627 2833
mp 2583 8628 2700
mp 8593 8626 8629
mp 8558 8591 8630
mp 8518 8556 8631
= 0 8515
= 54 8511
+ 2564 8341
= 54 8635
+ 8635 0
= 3823 8637
imp 117 8638
imp 8636 8639
spec 4101 8511 7991
spec 8640 8515 8641
= 54 8330
spec 4111 8330 4113
= 54 8329
spec 4117 8329 4123
= 54 8328
spec 4127 8328 4133
spec 4137 54 4143
mp 4155 8649 4166
mp 8647 8648 8650
mp 8645 8646 8651
mp 8643 8644 8652
mp 8634 8642 8653
+ 2364 8521
= 0 8655
= 8655 0
+ 0 8514
+ 8 8521
= 8659 11
= 8521 0
+ 1 8513
+ 1 8520
= 8663 5
= 8520 0
+ 1 8512
+ 1 8519
= 8667 5
= 8519 0
= 8519 2
refl 8512
law 8671
subst 8670 2571 1 3629 8672
subst 8669 2777 1 3590 8673
refl 8666
law 8675
subst 8668 8512 1 8674 8676
+ 0 8519
= 8520 8678
refl 8513
law 8680
subst 8679 921 1 3640 8681
subst 8665 8666 2777 8677 8682
subst 8665 2777 1 3590 8683
refl 8662
law 8685
subst 8664 8513 1 8684 8686
+ 0 8520
= 8521 8688
refl 8514
law 8690
subst 8689 2564 1 3651 8691
subst 8661 8662 2777 8687 8692
subst 8661 2777 1 3590 8693
refl 8658
law 8695
subst 8660 8514 1 8694 8696
+ 0 8521
= 8655 8698
refl 8515
law 8700
subst 8699 58 0 3662 8701
subst 8657 8658 2 8697 8702
subst 8657 2 0 3584 8703
subst 8656 8515 0 8704 8701
mp 8633 8654 8705
subst 7979 8516 8331 8632 8706
spec 919 0 1217
subst 7788 263 8331 8707 8708
mp 8487 8510 8709
+ 921 8332
+ 2564 8711
+ 51 8712
+ 2382 8512
+ 2364 8714
+ 51 8715
+ 8713 8716
+ 8712 8715
= 8718 8334
+ 2571 8342
+ 921 8720
+ 2399 8519
+ 2382 8722
+ 8721 8723
= 8724 8344
+ 51 8721
+ 51 8723
+ 8726 8727
= 8728 8351
imp 8725 8729
imp 2778 8730
+ 2399 5726
+ 2999 8732
= 8733 8
+ 51 2999
+ 51 8732
+ 8735 8736
= 8737 2793
imp 8734 8738
imp 2778 8739
all 8740
+ 2584 5736
+ 3011 8742
= 8743 8
+ 51 8742
+ 3129 8745
= 8746 348
imp 8744 8747
imp 2798 8748
all 8749
all 8750
+ 3027 125
= 8752 8
+ 3137 2665
= 8754 348
imp 8753 8755
imp 2798 8756
all 8757
all 8758
all 8759
spec 2826 8712 2827
spec 8760 8715 8761
spec 8751 1 8762
spec 8741 8334 8763
spec 8731 0 8764
mp 2778 8765 2833
+ 8711 8714
= 8767 8333
+ 8720 8722
= 8769 8343
+ 51 8720
+ 58 8722
+ 8771 8772
= 8773 8399
imp 8770 8774
imp 2705 8775
+ 2566 5726
= 8777 8
+ 51 2566
+ 58 5726
+ 8779 8780
= 8781 2628
imp 8778 8782
imp 2705 8783
all 8784
+ 2587 5736
= 8786 8
+ 58 5736
+ 3174 8788
= 8789 348
imp 8787 8790
imp 2724 8791
all 8792
all 8793
+ 2613 125
= 8795 8
+ 3182 2738
= 8797 348
imp 8796 8798
imp 2724 8799
all 8800
all 8801
all 8802
spec 2754 8711 2767
spec 8803 8714 8804
spec 8794 54 8805
spec 8785 8333 8806
spec 8776 8 8807
mp 2705 8808 2773
+ 8332 8512
= 8810 8332
+ 8342 8519
= 8812 8342
+ 51 8342
+ 58 8519
+ 8814 8815
= 8816 8443
imp 8813 8817
imp 2705 8818
+ 2565 2993
= 8820 8
+ 51 2565
+ 58 2993
+ 8822 8823
= 8824 2628
imp 8821 8825
imp 2705 8826
all 8827
+ 2586 3006
= 8829 8
+ 2885 5916
= 8831 348
imp 8830 8832
imp 2724 8833
all 8834
all 8835
+ 2612 125
= 8837 8
+ 2894 2738
= 8839 348
imp 8838 8840
imp 2724 8841
all 8842
all 8843
all 8844
spec 2754 8332 2767
spec 8845 8512 8846
spec 8836 54 8847
spec 8828 8332 8848
spec 8819 20 8849
mp 2705 8850 2773
spec 8061 125 8073
mp 2583 8852 2700
mp 2778 8853 2833
mp 8811 8851 8854
mp 8768 8809 8855
mp 8719 8766 8856
= 21 8716
= 1062 8713
+ 2564 8721
= 6184 8860
= 911 0
+ 8860 0
= 8227 8863
imp 8862 8864
imp 8861 8865
= 2755 8
= 930 0
= 8242 11
imp 8868 8869
imp 8867 8870
all 8871
= 8215 8
+ 8215 20
= 8874 11
imp 613 8875
imp 8873 8876
all 8877
all 8878
spec 917 1062 1217
spec 8879 21 8880
spec 8872 8713 8881
spec 8866 8716 8882
= 6184 0
+ 51 8514
+ 8885 8713
+ 8514 8712
= 8887 8712
+ 8521 8721
= 8889 8721
+ 51 8521
+ 8891 8726
= 8892 8726
imp 8890 8893
imp 2778 8894
+ 3316 2999
= 8896 8
+ 51 3316
+ 8898 8735
= 8899 2793
imp 8897 8900
imp 2778 8901
all 8902
+ 3324 3011
= 8904 8
+ 3425 3129
= 8906 348
imp 8905 8907
imp 2798 8908
all 8909
all 8910
+ 3335 125
= 8912 8
+ 3432 2665
= 8914 348
imp 8913 8915
imp 2798 8916
all 8917
all 8918
all 8919
spec 2826 8514 2827
spec 8920 8712 8921
spec 8911 1 8922
spec 8903 8712 8923
spec 8895 0 8924
mp 2778 8925 2833
+ 8513 8711
= 8927 8711
+ 8520 8720
= 8929 8720
+ 8561 8771
= 8931 8771
imp 8930 8932
imp 2778 8933
= 3169 8
+ 8567 8779
= 8936 2793
imp 8935 8937
imp 2778 8938
all 8939
= 3171 8
+ 3467 3174
= 8942 348
imp 8941 8943
imp 2798 8944
all 8945
all 8946
+ 3023 125
= 8948 8
+ 3474 2665
= 8950 348
imp 8949 8951
imp 2798 8952
all 8953
all 8954
all 8955
spec 2826 8513 2827
spec 8956 8711 8957
spec 8947 1 8958
spec 8940 8711 8959
spec 8934 8 8960
mp 2778 8961 2833
+ 8512 8332
= 8963 8332
+ 8519 8342
= 8965 8342
+ 8596 8814
= 8967 8814
imp 8966 8968
imp 2778 8969
= 3214 8
+ 8602 8822
= 8972 2793
imp 8971 8973
imp 2778 8974
all 8975
= 3216 8
= 3219 348
imp 8977 8978
imp 2798 8979
all 8980
all 8981
+ 3022 125
= 8983 8
+ 3225 2665
= 8985 348
imp 8984 8986
imp 2798 8987
all 8988
all 8989
all 8990
spec 2826 8512 2827
spec 8991 8332 8992
spec 8982 1 8993
spec 8976 8332 8994
spec 8970 20 8995
mp 2778 8996 2833
spec 3260 125 3281
mp 2705 8998 2773
mp 2778 8999 2833
mp 8964 8997 9000
mp 8928 8962 9001
mp 8888 8926 9002
= 125 8713
= 1 8885
+ 2564 8521
= 1 9006
+ 9006 0
= 6184 9008
imp 3567 9009
imp 9007 9010
= 1 8
= 2755 11
imp 3572 9013
imp 9012 9014
all 9015
= 6131 11
imp 613 9017
imp 9012 9018
all 9019
all 9020
spec 917 1 1217
spec 9021 125 9022
spec 9016 8885 9023
spec 9011 8713 9024
= 1 8514
spec 5083 8514 5084
= 1 8513
spec 5088 8513 5089
= 1 8512
spec 5093 8512 5094
spec 5098 1 5099
mp 5106 9032 5112
mp 9030 9031 9033
mp 9028 9029 9034
mp 9026 9027 9035
mp 9005 9025 9036
= 0 8860
= 8860 0
+ 1 8712
+ 1 8721
= 9041 5
= 8721 0
+ 1 8711
+ 1 8720
= 9045 5
= 8720 0
+ 1 8332
+ 1 8342
= 9049 5
= 8342 0
= 8342 2
refl 8332
law 9053
subst 9052 2399 125 3695 9054
subst 9051 1058 125 3687 9055
refl 9048
law 9057
subst 9050 8332 125 9056 9058
+ 0 8342
= 8720 9060
refl 8711
law 9062
subst 9061 921 1 3640 9063
subst 9047 9048 1062 9059 9064
subst 9047 1062 125 3673 9065
refl 9044
law 9067
subst 9046 8711 125 9066 9068
+ 0 8720
= 8721 9070
refl 8712
law 9072
subst 9071 2564 1 3651 9073
subst 9043 9044 1062 9069 9074
subst 9043 1062 125 3673 9075
refl 9040
law 9077
subst 9042 8712 125 9076 9078
+ 0 8721
= 8860 9080
refl 8713
law 9082
subst 9081 51 1 3726 9083
subst 9039 9040 1062 9079 9084
subst 9039 1062 125 3673 9085
subst 9038 8713 125 9086 9083
mp 9004 9037 9087
subst 8884 8886 8713 9003 9088
mp 8859 8883 9089
+ 2564 8714
+ 51 9091
+ 2364 8513
+ 51 9093
+ 9092 9094
+ 9091 9093
= 9096 8715
+ 921 8722
+ 2382 8520
+ 9098 9099
= 9100 8723
+ 51 9098
+ 51 9099
+ 9102 9103
= 9104 8727
imp 9101 9105
imp 2778 9106
+ 5727 2995
= 9108 8
+ 51 5727
+ 51 2995
+ 9110 9111
= 9112 2793
imp 9109 9113
imp 2778 9114
all 9115
+ 5737 3008
= 9117 8
+ 5847 3128
= 9119 348
imp 9118 9120
imp 2798 9121
all 9122
all 9123
+ 5751 125
= 9125 8
+ 5855 2665
= 9127 348
imp 9126 9128
imp 2798 9129
all 9130
all 9131
all 9132
spec 2826 9091 2827
spec 9133 9093 9134
spec 9124 1 9135
spec 9116 8715 9136
spec 9107 0 9137
mp 2778 9138 2833
+ 8714 8513
= 9140 8714
+ 8722 8520
= 9142 8722
+ 51 8722
+ 58 8520
+ 9144 9145
= 9146 8772
imp 9143 9147
imp 2705 9148
+ 5726 2994
= 9150 8
+ 51 5726
+ 58 2994
+ 9152 9153
= 9154 2628
imp 9151 9155
imp 2705 9156
all 9157
+ 5736 3007
= 9159 8
+ 5889 3173
= 9161 348
imp 9160 9162
imp 2724 9163
all 9164
all 9165
+ 5750 125
= 9167 8
+ 5896 2738
= 9169 348
imp 9168 9170
imp 2724 9171
all 9172
all 9173
all 9174
spec 2754 8714 2767
spec 9175 8513 9176
spec 9166 54 9177
spec 9158 8714 9178
spec 9149 8 9179
mp 2705 9180 2773
+ 8512 8512
= 9182 8512
+ 8519 8519
= 9184 8519
+ 8815 8596
= 9186 8815
imp 9185 9187
imp 2583 9188
= 3503 8
+ 8823 8602
= 9191 2628
imp 9190 9192
imp 2583 9193
all 9194
= 3505 8
+ 5916 3218
= 9197 348
imp 9196 9198
imp 2633 9199
all 9200
all 9201
+ 5921 2665
= 9203 348
imp 8984 9204
imp 2633 9205
all 9206
all 9207
all 9208
spec 2681 8512 2694
spec 9209 8512 9210
spec 9202 54 9211
spec 9195 8512 9212
spec 9189 20 9213
mp 2583 9214 2700
spec 3534 125 3554
mp 2778 9216 2833
mp 2778 9217 2833
mp 9183 9215 9218
mp 9141 9181 9219
mp 9097 9139 9220
= 8 9094
= 20 9092
+ 2564 9098
= 125 9224
+ 9224 0
= 911 9226
imp 613 9227
imp 9225 9228
= 930 11
imp 4093 9230
imp 2417 9231
all 9232
spec 7561 8 7562
spec 9233 9092 9234
spec 9229 9094 9235
= 0 9224
= 9224 0
+ 1 9091
+ 1 9098
= 9240 5
= 9098 0
+ 1 8714
+ 1 8722
= 9244 5
= 8722 0
+ 20 8512
+ 125 8519
= 9248 126
refl 9247
law 9250
subst 9249 8512 1 8674 9251
= 8722 8678
refl 8714
law 9254
subst 9253 2382 20 6151 9255
subst 9246 9247 6141 9252 9256
subst 9246 6141 20 6143 9257
refl 9243
law 9259
subst 9245 8714 20 9258 9260
+ 0 8722
= 9098 9262
refl 9091
law 9264
subst 9263 2564 1 3651 9265
subst 9242 9243 6131 9261 9266
subst 9242 6131 20 6132 9267
refl 9239
law 9269
subst 9241 9091 20 9268 9270
+ 0 9098
= 9224 9272
refl 9092
law 9274
subst 9273 51 1 3726 9275
subst 9238 9239 6131 9271 9276
subst 9238 6131 20 6132 9277
subst 9237 9092 20 9278 9275
mp 9223 9236 9279
+ 2564 9099
= 0 9281
= 9281 0
+ 1 9093
+ 1 9099
= 9285 5
= 9099 0
+ 8 8513
+ 20 8520
= 9289 28
refl 9288
law 9291
subst 9290 8513 1 8684 9292
= 9099 8688
refl 9093
law 9295
subst 9294 2364 8 4193 9296
subst 9287 9288 4183 9293 9297
subst 9287 4183 8 4185 9298
refl 9284
law 9300
subst 9286 9093 8 9299 9301
+ 0 9099
= 9281 9303
refl 9094
law 9305
subst 9304 51 1 3726 9306
subst 9283 9284 4177 9302 9307
subst 9283 4177 8 4178 9308
subst 9282 9094 8 9309 9306
mp 9222 9280 9310
subst 8862 9095 8716 9221 9311
mp 8858 9090 9312
subst 8490 8717 8335 8857 9313
mp 8486 8710 9314
subst 8327 8336 8325 8485 9315
refl 8312
law 9317
subst 8326 8312 8325 9316 9318
+ 8325 8885
+ 8324 8514
= 9321 8324
+ 8348 8521
= 9323 8348
+ 8353 8891
= 9325 8353
imp 9324 9326
imp 2583 9327
+ 2399 6689
+ 9329 3316
= 9330 8
+ 58 9329
+ 9332 8898
= 9333 2628
imp 9331 9334
imp 2583 9335
all 9336
+ 2584 6697
+ 9338 3324
= 9339 8
+ 58 9338
+ 9341 3425
= 9342 348
imp 9340 9343
imp 2633 9344
all 9345
all 9346
+ 2555 6708
+ 9348 125
= 9349 8
+ 58 9348
+ 9351 2665
= 9352 348
imp 9350 9353
imp 2633 9354
all 9355
all 9356
all 9357
spec 2681 8324 2694
spec 9358 8514 9359
spec 9347 54 9360
spec 9337 8324 9361
spec 9328 0 9362
mp 2583 9363 2700
+ 8323 8513
= 9365 8323
+ 8347 8520
= 9367 8347
+ 8401 8561
= 9369 8401
imp 9368 9370
imp 2583 9371
= 7007 8
+ 58 6689
+ 9374 8567
= 9375 2628
imp 9373 9376
imp 2583 9377
all 9378
= 7009 8
+ 58 6697
+ 9381 3467
= 9382 348
imp 9380 9383
imp 2633 9384
all 9385
all 9386
+ 6708 125
= 9388 8
+ 58 6708
+ 9390 2665
= 9391 348
imp 9389 9392
imp 2633 9393
all 9394
all 9395
all 9396
spec 2681 8323 2694
spec 9397 8513 9398
spec 9387 54 9399
spec 9379 8323 9400
spec 9372 8 9401
mp 2583 9402 2700
+ 8322 8512
= 9404 8322
+ 8346 8519
= 9406 8346
+ 8445 8596
= 9408 8445
imp 9407 9409
imp 2583 9410
= 4403 8
+ 58 2556
+ 9413 8602
= 9414 2628
imp 9412 9415
imp 2583 9416
all 9417
= 4405 8
= 7046 348
imp 9419 9420
imp 2633 9421
all 9422
all 9423
+ 4230 125
= 9425 8
+ 6836 2665
= 9427 348
imp 9426 9428
imp 2633 9429
all 9430
all 9431
all 9432
spec 2681 8322 2694
spec 9433 8512 9434
spec 9424 54 9435
spec 9418 8322 9436
spec 9411 20 9437
mp 2583 9438 2700
spec 4447 125 4467
mp 2583 9440 2700
mp 2583 9441 2700
mp 9405 9439 9442
mp 9366 9403 9443
mp 9322 9364 9444
= 8313 8325
+ 2364 8348
= 8259 9447
+ 9447 0
= 8320 9449
imp 4480 9450
imp 9448 9451
= 8279 8
+ 8279 1
= 9454 11
imp 4480 9455
imp 9453 9456
all 9457
= 8299 8
+ 8299 20
= 9460 11
imp 613 9461
imp 9459 9462
all 9463
all 9464
spec 917 8313 1217
spec 9465 1 9466
spec 9458 8325 9467
spec 9452 8885 9468
= 8259 0
+ 54 8265
+ 54 8258
= 9472 0
+ 58 8334
+ 8511 9474
+ 58 8344
+ 8524 9476
= 9477 8353
imp 8349 9478
imp 2705 9479
+ 58 8358
+ 8531 9481
= 9482 2628
imp 8360 9483
imp 2705 9484
all 9485
+ 58 8369
+ 2782 9487
= 9488 348
imp 8371 9489
imp 2724 9490
all 9491
all 9492
spec 8550 8334 8551
spec 9493 54 9494
spec 9486 8324 9495
spec 9480 0 9496
mp 2705 9497 2773
mp 8338 9498 8484
= 8265 9474
= 8258 0
= 9472 8637
imp 9501 9502
imp 8636 9503
= 8278 0
+ 54 8278
= 9506 11
imp 9505 9507
imp 4092 9508
all 9509
spec 4102 8265 4103
spec 9510 8511 9511
spec 9504 9474 9512
mp 8634 9513 8653
+ 2564 8333
+ 58 9515
+ 9094 9516
+ 9093 9515
= 9518 8334
+ 921 8343
+ 9099 9520
= 9521 8344
+ 58 9520
+ 9103 9523
= 9524 9476
imp 9522 9525
imp 2705 9526
+ 2571 8357
+ 2995 9528
= 9529 8
+ 58 9528
+ 9111 9531
= 9532 2628
imp 9530 9533
imp 2705 9534
all 9535
+ 2554 8368
+ 3008 9537
= 9538 8
+ 58 9537
+ 3128 9540
= 9541 348
imp 9539 9542
imp 2724 9543
all 9544
all 9545
+ 3024 125
= 9547 8
+ 3136 2738
= 9549 348
imp 9548 9550
imp 2724 9551
all 9552
all 9553
all 9554
spec 2754 9093 2767
spec 9555 9515 9556
spec 9546 54 9557
spec 9536 8334 9558
spec 9527 0 9559
mp 2705 9560 2773
+ 8513 8333
= 9562 8333
+ 8520 8343
= 9564 8343
+ 51 8343
+ 9145 9566
= 9567 8399
imp 9565 9568
imp 2583 9569
+ 2994 8357
= 9571 8
+ 51 8357
+ 9153 9573
= 9574 2628
imp 9572 9575
imp 2583 9576
all 9577
+ 3007 8368
= 9579 8
+ 51 8368
+ 3173 9581
= 9582 348
imp 9580 9583
imp 2633 9584
all 9585
all 9586
+ 3181 2665
= 9588 348
imp 8949 9589
imp 2633 9590
all 9591
all 9592
all 9593
spec 2681 8513 2694
spec 9594 8333 9595
spec 9587 54 9596
spec 9578 8333 9597
spec 9570 8 9598
mp 2583 9599 2700
+ 8596 8443
= 9601 8443
imp 8966 9602
imp 2705 9603
+ 8602 8451
= 9605 2628
imp 8971 9606
imp 2705 9607
all 9608
+ 3218 8458
= 9610 348
imp 8977 9611
imp 2724 9612
all 9613
all 9614
+ 3225 2738
= 9616 348
imp 8984 9617
imp 2724 9618
all 9619
all 9620
all 9621
spec 2754 8512 2767
spec 9622 8332 9623
spec 9615 54 9624
spec 9609 8332 9625
spec 9604 20 9626
mp 2705 9627 2773
mp 8964 9628 9000
mp 9563 9600 9629
mp 9519 9561 9630
= 8254 9516
= 20 9281
= 8224 0
+ 9281 0
= 8258 9635
imp 9634 9636
imp 9633 9637
= 8277 0
= 8278 11
imp 9639 9640
imp 612 9641
all 9642
spec 5062 8254 5063
spec 9643 9094 9644
spec 9638 9516 9645
mp 9222 9646 9310
+ 58 9091
+ 9648 8713
+ 9091 8712
= 9650 9515
+ 9098 8721
= 9652 9520
+ 58 9098
+ 9654 8726
= 9655 9523
imp 9653 9656
imp 2583 9657
+ 5727 2999
= 9659 8
+ 58 5727
+ 9661 8735
= 9662 2628
imp 9660 9663
imp 2583 9664
all 9665
+ 5737 3011
= 9667 8
+ 7206 3129
= 9669 348
imp 9668 9670
imp 2633 9671
all 9672
all 9673
+ 7213 2665
= 9675 348
imp 9126 9676
imp 2633 9677
all 9678
all 9679
all 9680
spec 2681 9091 2694
spec 9681 8712 9682
spec 9674 54 9683
spec 9666 9515 9684
spec 9658 0 9685
mp 2583 9686 2700
+ 8714 8711
= 9688 8333
+ 8722 8720
= 9690 8343
+ 9144 8771
= 9692 9566
imp 9691 9693
imp 2778 9694
+ 5726 2566
= 9696 8
+ 9152 8779
= 9698 2793
imp 9697 9699
imp 2778 9700
all 9701
+ 5736 2587
= 9703 8
+ 5889 3174
= 9705 348
imp 9704 9706
imp 2798 9707
all 9708
all 9709
+ 5896 2665
= 9711 348
imp 9168 9712
imp 2798 9713
all 9714
all 9715
all 9716
spec 2826 8714 2827
spec 9717 8711 9718
spec 9710 1 9719
spec 9702 8333 9720
spec 9695 8 9721
mp 2778 9722 2833
+ 8815 8814
= 9724 8443
imp 8966 9725
imp 2583 9726
+ 8823 8822
= 9728 2628
imp 8971 9729
imp 2583 9730
all 9731
+ 5916 2885
= 9733 348
imp 8977 9734
imp 2633 9735
all 9736
all 9737
spec 9209 8332 9210
spec 9738 54 9739
spec 9732 8332 9740
spec 9727 20 9741
mp 2583 9742 2700
mp 8964 9743 9000
mp 9689 9723 9744
mp 9651 9687 9745
= 1058 8713
= 45 9648
+ 2364 9098
= 8210 9749
= 6202 0
+ 9749 0
= 8224 9752
imp 9751 9753
imp 9750 9754
= 1057 8
= 3760 0
= 8277 11
imp 9757 9758
imp 9756 9759
all 9760
= 5307 8
+ 5307 20
= 9763 11
imp 613 9764
imp 9762 9765
all 9766
all 9767
spec 917 45 1217
spec 9768 1058 9769
spec 9761 9648 9770
spec 9755 8713 9771
= 8210 0
+ 8515 9092
+ 8514 9091
= 9775 9091
+ 8521 9098
= 9777 9098
+ 8525 9102
= 9779 9654
imp 9778 9780
imp 2583 9781
= 7449 8
+ 8532 9110
= 9784 2628
imp 9783 9785
imp 2583 9786
all 9787
= 7451 8
= 7453 348
imp 9789 9790
imp 2633 9791
all 9792
all 9793
+ 6075 2665
= 9795 348
imp 8913 9796
imp 2633 9797
all 9798
all 9799
all 9800
spec 2681 8514 2694
spec 9801 9091 9802
spec 9794 54 9803
spec 9788 9091 9804
spec 9782 0 9805
mp 2583 9806 2700
+ 8513 8714
= 9808 8714
+ 8520 8722
= 9810 8722
+ 8561 9144
= 9812 9144
imp 9811 9813
imp 2778 9814
= 7486 8
+ 8567 9152
= 9817 2793
imp 9816 9818
imp 2778 9819
all 9820
= 7488 8
= 7490 348
imp 9822 9823
imp 2798 9824
all 9825
all 9826
spec 8956 8714 8957
spec 9827 1 9828
spec 9821 8714 9829
spec 9815 8 9830
mp 2778 9831 2833
+ 8596 8815
= 9833 8815
imp 9185 9834
imp 2705 9835
+ 8602 8823
= 9837 2628
imp 9190 9838
imp 2705 9839
all 9840
= 7514 348
imp 9196 9842
imp 2724 9843
all 9844
all 9845
spec 9622 8512 9623
spec 9846 54 9847
spec 9841 8512 9848
spec 9836 20 9849
mp 2705 9850 2773
mp 9183 9851 9218
mp 9809 9832 9852
mp 9776 9807 9853
= 8 8655
+ 8655 0
= 8210 9856
imp 4093 9857
imp 9855 9858
= 1057 11
imp 3567 9860
imp 40 9861
all 9862
spec 916 20 3577
spec 9863 8515 9864
spec 9859 9092 9865
mp 8633 9866 8705
mp 9223 9867 9279
subst 9773 9774 9648 9854 9868
mp 9748 9772 9869
+ 8713 8885
+ 8712 8514
= 9872 8712
+ 8721 8521
= 9874 8721
+ 8726 8891
= 9876 8726
imp 9875 9877
imp 2778 9878
+ 2999 3316
= 9880 8
+ 8735 8898
= 9882 2793
imp 9881 9883
imp 2778 9884
all 9885
+ 3011 3324
= 9887 8
+ 3129 3425
= 9889 348
imp 9888 9890
imp 2798 9891
all 9892
all 9893
spec 8760 8514 8761
spec 9894 1 9895
spec 9886 8712 9896
spec 9879 0 9897
mp 2778 9898 2833
+ 8711 8513
= 9900 8711
+ 8720 8520
= 9902 8720
+ 8771 8561
= 9904 8771
imp 9903 9905
imp 2778 9906
+ 2566 2994
= 9908 8
+ 8779 8567
= 9910 2793
imp 9909 9911
imp 2778 9912
all 9913
+ 2587 3007
= 9915 8
+ 3174 3467
= 9917 348
imp 9916 9918
imp 2798 9919
all 9920
all 9921
+ 3182 2665
= 9923 348
imp 8796 9924
imp 2798 9925
all 9926
all 9927
all 9928
spec 2826 8711 2827
spec 9929 8513 9930
spec 9922 1 9931
spec 9914 8711 9932
spec 9907 8 9933
mp 2778 9934 2833
+ 8814 8596
= 9936 8814
imp 8813 9937
imp 2778 9938
+ 8822 8602
= 9940 2793
imp 8821 9941
imp 2778 9942
all 9943
+ 2885 3218
= 9945 348
imp 8830 9946
imp 2798 9947
all 9948
all 9949
+ 2894 2665
= 9951 348
imp 8838 9952
imp 2798 9953
all 9954
all 9955
all 9956
spec 2826 8332 2827
spec 9957 8512 9958
spec 9950 1 9959
spec 9944 8332 9960
spec 9939 20 9961
mp 2778 9962 2833
mp 8811 9963 8854
mp 9901 9935 9964
mp 9873 9899 9965
= 140 8860
= 6202 8863
imp 4480 9968
imp 9967 9969
= 3760 11
imp 4480 9971
imp 2430 9972
all 9973
= 728 8
= 8202 11
imp 613 9976
imp 9975 9977
all 9978
all 9979
spec 917 125 1217
spec 9980 1 9981
spec 9974 8713 9982
spec 9970 8885 9983
mp 9004 9984 9087
mp 9005 9985 9036
subst 9751 9871 8713 9966 9986
mp 9747 9870 9987
subst 9634 9649 9516 9746 9988
mp 9632 9647 9989
subst 9501 9517 9474 9631 9990
mp 9500 9514 9991
subst 9473 9475 8325 9499 9992
spec 919 8265 1217
subst 9470 9471 8325 9993 9994
mp 9446 9469 9995
mp 9005 9996 9036
subst 8321 9320 8325 9445 9997
subst 8321 8325 8312 9319 9998
mp 8318 8319 9999
intro 10000
mp 8276 8316 10001
= 8286 148
imp 10003 92
all 10004
imp 10005 92
imp 8247 10006
imp 2398 10007
+ 8501 0
= 10009 1063
imp 10010 92
all 10011
imp 10012 92
imp 121 10013
imp 7703 10014
all 10015
= 7714 148
imp 10017 92
all 10018
imp 10019 92
imp 121 10020
imp 955 10021
all 10022
all 10023
spec 157 206 1217
spec 10024 8 10025
spec 10016 8255 10026
spec 10008 8254 10027
mp 347 10028 1217
mp 8240 10029 1217
mp 8272 10002 10030
mp 8264 8266 10031
intro 10032
mp 8241 8257 10033
intro 10034
gen 10035
gen 10036
gen 10037
gen 10038
spec 8235 20 10039
spec 8223 125 10040
spec 8209 0 10041
spec 8197 8 10042
mp 199 10043 1217
intro 10044
gen 10045
gen 10046
gen 10047
gen 10048
mp 1073 8187 10049
intro 10050
mp 1076 8144 10051
intro 10052
mp 1079 2350 10053
intro 10054
intro 10055
spec 859 0 1217
* 140 54
= 1958 10058
imp 10059 92
all 10060
imp 10061 92
imp 650 92
= 140 1
imp 10064 92
= 1815 437
imp 10066 92
all 10067
imp 10068 92
imp 10069 432
imp 10065 10070
= 436 1
imp 10072 92
* 1848 0
= 10074 1398
imp 10075 92
all 10076
imp 10077 92
imp 10078 432
imp 10073 10079
all 10080
spec 718 125 1217
spec 10081 0 10082
spec 10071 54 10083
= 1 125
imp 4480 92
imp 267 10086
spec 202 1 1217
spec 10087 125 10088
mp 656 10089 1217
subst 5277 125 1 1217 5279
mp 10085 10090 10091
intro 10092
mp 10063 10084 10093
= 1815 8
imp 10095 92
all 10096
imp 10097 92
* 125 54
= 0 10058
spec 56 125 1217
refl 10099
law 10102
subst 10100 10099 125 10101 10103
= 1958 436
imp 10105 92
all 10106
imp 10107 92
= 1958 728
imp 10109 92
all 10110
imp 10111 92
imp 732 510
imp 1118 10113
= 472 436
imp 10115 92
all 10116
imp 10117 92
all 10114
imp 10119 92
imp 10118 10120
= 472 728
imp 10122 92
all 10123
imp 10124 92
imp 10121 92
imp 10126 92
imp 10125 10127
mp 10126 1217 1217
intro 10129
intro 10130
mp 10128 1217 10131
intro 10132
dne 10133
mp 10119 1217 1217
intro 10135
intro 10136
mp 10121 10134 10137
intro 10138
dne 10139
spec 10114 319 10140
imp 432 10069
imp 432 10078
all 10143
spec 712 125 1217
spec 10144 0 10145
spec 10142 20 10146
mp 371 10147 1217
subst 10098 539 436 1217 10148
mp 10112 10141 10149
spec 10142 8 10146
mp 252 10151 1217
subst 10098 161 140 1217 10152
mp 10108 10150 10153
subst 10098 125 10099 10104 10154
mp 10062 10094 10155
mp 779 10057 10156
intro 10157
intro 10158
gen 10159
intro 10160
intro 10161
intro 10162
intro 10163
gen 10164
gen 10165
gen 10166
gen 10167
gen 10168
mp 1035 10056 10169
intro 10170
imp 1014 768
imp 806 10172
all 10173
imp 998 768
imp 252 10175
all 10176
imp 1000 10177
spec 836 62 1217
spec 10178 539 10179
imp 252 10172
all 10181
imp 371 10172
all 10183
= 62 1153
imp 10185 92
all 10186
imp 10187 92
imp 10188 769
all 10189
imp 771 10190
imp 1009 10191
all 10192
spec 1004 8 1217
spec 10193 0 10194
spec 1002 539 10195
imp 1014 800
all 10197
imp 1227 768
imp 252 10199
all 10200
imp 2311 10201
spec 836 539 1217
spec 10202 8 10203
imp 1009 2311
imp 1223 10205
* 1110 125
= 62 10207
imp 10208 92
all 10209
imp 10210 92
imp 10211 769
all 10212
imp 771 10213
imp 1244 10214
all 10215
spec 1004 125 1217
spec 10216 20 10217
spec 10206 8 10218
mp 862 10219 1217
mp 1007 10220 1217
mp 10198 10204 10221
mp 10184 10196 10222
imp 1014 769
all 10224
spec 10202 0 10203
spec 10206 0 10218
mp 1009 10227 1217
mp 829 10228 1217
mp 10225 10226 10229
mp 10182 10223 10230
mp 10174 10180 10231
intro 10232
intro 10233
intro 10234
intro 10235
gen 10236
gen 10237
gen 10238
gen 10239
mp 1025 10171 10240
intro 10241
spec 1006 0 1217
imp 998 371
imp 371 998
imp 10245 92
imp 10244 10246
imp 510 768
imp 252 10248
all 10249
imp 732 768
imp 252 10251
all 10252
imp 1014 375
imp 375 1014
imp 10255 92
imp 10254 10256
imp 10257 92
imp 10253 10258
imp 1118 768
imp 252 10260
all 10261
= 62 1848
imp 10263 92
all 10264
imp 10265 92
imp 10266 252
imp 252 10266
imp 10268 92
imp 10267 10269
imp 10270 92
imp 10262 10271
all 10272
spec 826 125 1217
spec 10273 20 10274
spec 10259 0 10275
imp 371 10248
all 10277
imp 829 771
imp 877 10279
spec 833 0 1217
spec 832 8 10281
spec 10280 125 10282
mp 252 10283 1217
imp 1223 10253
spec 836 125 1217
spec 10285 8 10286
mp 862 10287 1217
mp 10278 10284 10288
mp 10250 10276 10289
mp 10244 1217 1217
intro 10291
intro 10292
mp 10247 10290 10293
intro 10294
dne 10295
mp 998 10296 1217
mp 371 10243 10297
mp 252 10298 1217
intro 10299
intro 10300
gen 10301
intro 10302
intro 10303
gen 10304
gen 10305
gen 10306
mp 1005 10242 10307
intro 10308
* 570 20
+ 10310 0
= 10311 161
imp 10312 92
all 10313
imp 10314 92
= 983 10310
imp 10316 92
all 10317
imp 10318 92
s 1153
+ 10320 0
* 572 125
= 10321 10322
imp 10323 92
all 10324
imp 10325 92
+ 10322 0
= 10327 8
imp 10328 92
all 10329
imp 10330 92
= 10321 8
imp 10332 92
all 10333
imp 10334 92
imp 10331 10335
imp 10326 10336
s 1329
+ 10338 0
= 10339 20
imp 10340 92
all 10341
imp 10342 92
= 10339 8
imp 10344 92
all 10345
imp 10346 92
imp 121 10347
imp 10343 10348
all 10349
* 275 8
spec 138 1046 1217
spec 10350 10351 10352
spec 10337 73 10353
+ 159 54
+ 10355 0
= 10356 10310
imp 10357 92
all 10358
imp 10359 92
= 983 10355
imp 10361 92
all 10362
imp 10363 92
+ 1153 54
= 10321 10365
imp 10366 92
all 10367
imp 10368 92
+ 10365 0
= 10370 8
imp 10371 92
all 10372
imp 10373 92
imp 10374 10335
imp 10369 10375
+ 161 54
spec 10350 10377 10352
spec 10376 10351 10378
= 1046 10377
= 982 0
imp 10381 10335
spec 123 1046 1217
spec 10382 10377 10383
+ 54 894
= 0 10355
= 10355 0
+ 894 54
+ 747 0
+ 0 747
= 10389 10390
spec 18 894 1217
spec 10391 54 10392
= 10355 7789
spec 1968 8 1969
refl 10377
law 10396
subst 10394 161 894 10395 10397
subst 10387 10388 10385 10393 10398
subst 10386 10377 10385 10399 10397
s 894
+ 747 54
= 0 10402
= 10402 0
+ 894 1
s 10405
+ 747 1
s 10407
= 10408 206
add0 894
law 10410
refl 10406
law 10412
subst 10409 10405 894 10411 10413
addS 894 1
law 10415
subst 10404 10406 10401 10414 10416
refl 10388
law 10418
subst 10403 10388 10401 10417 10419
= 982 206
refl 1046
law 10422
subst 10421 161 894 10395 10423
subst 10381 10401 10388 10420 10424
subst 10381 10388 10385 10393 10425
subst 10381 10385 10377 10400 10426
mp 10380 10384 10427
mp 10364 10379 10428
+ 159 20
+ 10430 0
= 10431 10310
imp 10432 92
all 10433
imp 10434 92
= 10356 10430
imp 10436 92
all 10437
imp 10438 92
+ 1153 125
= 10370 10440
imp 10441 92
all 10442
imp 10443 92
+ 10440 0
= 10445 8
imp 10446 92
all 10447
imp 10448 92
imp 10449 10374
imp 10444 10450
+ 1329 54
+ 10452 0
= 10453 20
imp 10454 92
all 10455
imp 10456 92
= 10453 8
imp 10458 92
all 10459
imp 10460 92
imp 121 10461
imp 10457 10462
all 10463
+ 161 8
spec 138 10377 1217
spec 10464 10465 10466
spec 10451 10351 10467
= 160 159
imp 10469 92
all 10470
imp 10471 92
+ 1153 0
= 10473 1153
imp 10474 92
all 10475
imp 10476 92
+ 1153 8
= 10370 10478
imp 10479 92
all 10480
imp 10481 92
imp 267 10482
imp 10477 10483
+ 1329 0
= 10485 1329
imp 10486 92
all 10487
imp 10488 92
+ 1329 20
+ 10490 0
+ 1329 8
= 10491 10492
imp 10493 92
all 10494
imp 10495 92
imp 121 10496
imp 10489 10497
all 10498
* 1110 436
+ 10500 0
= 10501 125
imp 10502 92
all 10503
imp 10504 92
+ 10500 20
+ 10506 0
= 10507 148
imp 10508 92
all 10509
imp 10510 92
imp 121 10511
imp 10505 10512
all 10513
all 10514
spec 157 161 1217
spec 10515 161 10516
spec 10499 54 10517
spec 10484 8 10518
spec 110 161 1217
mp 10472 10519 10520
mp 343 10521 1217
mp 10439 10468 10522
= 10465 10351
= 10430 0
imp 10525 10449
spec 123 10465 1217
spec 10526 10351 10527
+ 8 894
= 0 10310
= 10310 0
* 4063 8
+ 54 140
* 10533 20
= 10534 0
+ 2364 161
+ 2382 159
= 10537 0
+ 8 161
+ 20 159
= 10540 28
refl 10539
law 10542
subst 10541 161 894 10395 10543
+ 0 159
= 10537 10545
refl 10536
law 10547
subst 10546 2364 8 4193 10548
subst 10538 10539 10529 10544 10549
* 10533 0
+ 58 472
= 10551 10552
* 3823 0
+ 58 62
= 10554 10555
all 10556
spec 83 54 1217
spec 10557 125 10558
spec 10553 8 10559
subst 10535 10536 10529 10550 10560
= 10310 1718
= 570 0
+ 125 54
+ 0 140
= 141 10565
spec 18 125 1217
spec 10566 54 10567
+ 140 54
= 0 10569
= 10569 0
s 6202
= 10572 206
refl 7957
law 10574
subst 10573 1058 125 3687 10575
addS 125 1
law 10577
subst 10571 7957 275 10576 10578
refl 10564
law 10580
subst 10570 10564 275 10579 10581
subst 10563 10564 4063 10568 10582
refl 10351
law 10584
subst 10562 275 4063 10583 10585
subst 10531 10532 10529 10561 10586
subst 10530 10351 10529 10587 10585
+ 894 8
spec 10391 8 10392
= 10430 45
refl 10465
law 10592
subst 10591 161 894 10395 10593
subst 10525 10589 10529 10590 10594
subst 10525 10529 10351 10588 10595
mp 10524 10528 10596
mp 10435 10523 10597
mp 10360 10429 10598
mp 10319 10354 10599
= 10327 470
imp 10601 92
all 10602
imp 10603 92
imp 134 10604
imp 8148 10605
= 5291 436
imp 10607 92
all 10608
imp 10609 92
* 5290 20
+ 10611 0
= 10612 437
imp 10613 92
all 10614
imp 10615 92
imp 121 10616
imp 10610 10617
all 10618
= 5298 125
imp 10620 92
all 10621
imp 10622 92
* 5297 20
+ 10624 0
= 10625 161
imp 10626 92
all 10627
imp 10628 92
imp 121 10629
imp 10623 10630
all 10631
all 10632
spec 170 275 1217
spec 10633 20 10634
spec 10619 8 10635
spec 10606 0 10636
mp 955 10637 1217
mp 121 10638 1217
mp 10315 10600 10639
intro 10640
intro 10641
intro 10642
gen 10643
gen 10644
gen 10645
gen 10646
mp 994 10309 10647
intro 10648
imp 217 92
spec 567 8 7923
mp 10650 10651 1217
mp 199 1217 10652
intro 10653
dne 10654
intro 10655
gen 10656
gen 10657
mp 981 10649 10658
intro 10659
mp 558 1217 1217
intro 10661
intro 10662
mp 560 1217 10663
intro 10664
dne 10665
mp 343 10666 1217
+ 8 539
s 10668
+ 10669 0
= 10670 2359
imp 10671 92
all 10672
imp 10673 92
= 571 10669
imp 10675 92
all 10676
imp 10677 92
+ 20 597
s 10679
= 7723 10680
imp 10681 92
all 10682
imp 10683 92
+ 10680 0
= 10685 8
imp 10686 92
all 10687
imp 10688 92
= 7723 8
imp 10690 92
all 10691
imp 10692 92
imp 10689 10693
imp 10684 10694
= 5291 8
imp 10696 92
all 10697
imp 10698 92
imp 121 10699
imp 5295 10700
all 10701
+ 0 72
s 10703
spec 138 275 1217
spec 10702 10704 10705
spec 10695 968 10706
= 275 10704
imp 10563 10693
spec 123 275 1217
spec 10709 10704 10710
= 570 206
+ 539 8
= 10713 0
+ 0 887
= 0 10668
= 10668 11
* 0 125
= 319 10718
spec 69 20 1217
spec 10719 8 10720
refl 10703
law 10722
subst 10717 72 887 10721 10723
subst 10716 10703 10715 10724 10723
+ 887 0
+ 752 0
+ 0 752
= 10727 10728
spec 18 887 1217
spec 10729 0 10730
= 10713 16
refl 298
law 10733
subst 10732 72 887 10721 10734
subst 10714 10726 10715 10731 10735
subst 10714 10715 10703 10725 10736
= 0 10713
subst 10738 298 125 1217 10734
subst 3567 298 10703 10737 10739
refl 275
law 10741
subst 10712 125 10703 10740 10742
mp 10708 10711 10743
mp 10678 10707 10744
+ 125 539
+ 10746 0
= 10747 2359
imp 10748 92
all 10749
imp 10750 92
= 10670 10746
imp 10752 92
all 10753
imp 10754 92
+ 140 597
= 10685 10756
imp 10757 92
all 10758
imp 10759 92
+ 10756 0
= 10761 8
imp 10762 92
all 10763
imp 10764 92
imp 10765 10689
imp 10760 10766
+ 125 1010
s 10768
+ 10769 0
= 10770 20
imp 10771 92
all 10772
imp 10773 92
= 10770 8
imp 10775 92
all 10776
imp 10777 92
imp 121 10778
imp 10774 10779
all 10780
+ 20 72
spec 138 10704 1217
spec 10781 10782 10783
spec 10767 968 10784
= 540 539
imp 10786 92
all 10787
imp 10788 92
+ 597 0
= 10790 8
imp 10791 92
all 10792
imp 10793 92
= 10685 1063
imp 10795 92
all 10796
imp 10797 92
imp 10794 10798
imp 660 10799
s 911
+ 10801 0
= 10802 7715
imp 10803 92
all 10804
imp 10805 92
imp 121 10806
imp 596 10807
all 10808
spec 966 0 1217
spec 965 20 10810
spec 10809 72 10811
spec 10800 72 10812
mp 297 10813 1217
spec 110 72 1217
mp 10789 10814 10815
mp 10755 10785 10816
= 10782 968
= 10746 0
imp 10819 10765
spec 123 10782 1217
spec 10820 968 10821
+ 887 20
= 0 2359
= 2359 0
* 20 3823
* 125 3824
= 10827 0
+ 20 887
= 126 2542
spec 18 20 1217
spec 10830 887 10831
+ 2207 72
+ 10099 539
= 10834 0
= 10746 126
refl 10782
law 10837
subst 10836 72 887 10721 10838
+ 0 539
= 10834 10840
spec 56 20 1217
refl 10833
law 10843
subst 10841 2207 20 10842 10844
subst 10835 10782 10829 10839 10845
* 125 263
+ 10099 319
= 10847 10848
* 140 11
+ 470 472
= 10850 10851
all 10852
spec 77 20 1217
spec 10853 54 10854
spec 10849 8 10855
subst 10828 10833 10829 10846 10856
subst 10828 10829 10823 10832 10857
= 2359 319
= 28 45
spec 18 8 1217
spec 10860 54 10861
+ 20 54
= 0 10863
= 10863 0
= 7940 206
refl 7796
law 10867
subst 10866 4183 8 4185 10868
addS 8 1
law 10870
subst 10865 7796 9 10869 10871
refl 7792
law 10873
subst 10864 7792 9 10872 10874
subst 2968 7792 3823 10862 10875
refl 968
law 10877
subst 10859 9 3823 10876 10878
subst 10825 10826 10823 10858 10879
subst 10824 968 10823 10880 10878
subst 10819 10829 10823 10832 10839
subst 10819 10823 968 10881 10882
mp 10818 10822 10883
mp 10751 10817 10884
mp 10674 10745 10885
intro 10886
mp 299 1217 1217
intro 10888
intro 10889
mp 301 1217 10890
intro 10891
dne 10892
mp 299 10887 10893
intro 10894
mp 297 1217 1217
intro 10896
intro 10897
mp 301 1217 10898
intro 10899
dne 10900
mp 297 10895 10901
intro 10902
mp 302 10903 1217
mp 2363 1217 10904
intro 10905
gen 10906
mp 304 10667 10907
intro 10908
dne 10909
intro 10910
intro 10911
gen 10912
gen 10913
gen 10914
mp 977 10660 10915
intro 10916
= 957 6117
imp 10918 92
all 10919
imp 10920 92
+ 436 125
s 10922
+ 10923 0
+ 572 125
= 10924 10925
imp 10926 92
all 10927
imp 10928 92
+ 10925 0
= 10930 8
imp 10931 92
all 10932
imp 10933 92
= 10924 8
imp 10935 92
all 10936
imp 10937 92
imp 10934 10938
imp 10929 10939
+ 728 140
s 10941
+ 10942 0
= 10943 20
imp 10944 92
all 10945
imp 10946 92
= 10943 8
imp 10948 92
all 10949
imp 10950 92
imp 121 10951
imp 10947 10952
all 10953
+ 275 8
s 148
spec 138 10956 1217
spec 10954 10955 10957
spec 10940 28 10958
= 10956 10955
= 956 0
imp 10961 10938
spec 123 10956 1217
spec 10962 10955 10963
= 0 6117
s 141
= 571 10966
spec 14 125 1217
spec 10967 8 10968
refl 10955
law 10970
subst 10965 10955 10956 10969 10971
mp 10960 10964 10972
mp 10921 10959 10973
= 10930 1063
imp 10975 92
all 10976
imp 10977 92
imp 134 10978
imp 8148 10979
+ 5290 20
+ 10981 0
= 10982 7715
imp 10983 92
all 10984
imp 10985 92
imp 121 10986
imp 10610 10987
all 10988
+ 5297 20
+ 10990 0
= 10991 148
imp 10992 92
all 10993
imp 10994 92
imp 121 10995
imp 10623 10996
all 10997
all 10998
spec 157 275 1217
spec 10999 20 11000
spec 10989 8 11001
spec 10980 0 11002
mp 955 11003 1217
mp 121 11004 1217
mp 10020 10974 11005
intro 11006
intro 11007
gen 11008
gen 11009
gen 11010
gen 11011
mp 967 10917 11012
intro 11013
imp 331 92
all 11015
imp 337 5277
= 348 436
imp 11018 92
all 11019
imp 11020 92
imp 11021 92
imp 347 11022
imp 11023 92
imp 343 11024
imp 11025 92
imp 11017 11026
imp 11027 92
imp 11028 92
all 11029
imp 11030 92
spec 363 20 1217
spec 11031 8 11032
all 542
imp 11034 92
spec 542 0 1217
imp 650 312
= 10790 436
imp 11038 92
imp 606 11039
imp 11040 92
imp 11041 92
all 11042
imp 11043 92
imp 656 11044
imp 11045 92
imp 11037 11046
imp 11047 92
imp 650 5277
+ 472 8
= 11050 436
imp 11051 92
all 11052
imp 11053 92
imp 11054 92
imp 538 11055
imp 11056 92
imp 656 11057
imp 11058 92
imp 11049 11059
imp 11060 92
imp 11061 541
imp 11048 11062
imp 10064 337
= 10 728
imp 11065 92
all 11066
imp 11067 92
+ 1345 0
= 11069 728
imp 11070 92
imp 11068 11071
imp 11072 92
imp 11073 92
all 11074
imp 11075 92
imp 1152 11076
imp 11077 92
imp 11064 11078
imp 11079 92
= 0 436
imp 10064 11081
+ 439 8
= 11083 728
imp 11084 92
all 11085
imp 11086 92
imp 11087 92
imp 606 11088
imp 11089 92
imp 1152 11090
imp 11091 92
imp 11082 11092
imp 11093 92
imp 11094 608
imp 11080 11095
all 11096
= 540 1110
imp 11098 92
imp 538 11099
imp 11100 92
imp 11101 92
all 11102
imp 11103 92
imp 318 11104
imp 11105 92
imp 534 11106
imp 11107 92
= 0 728
imp 312 11109
= 320 1110
imp 11111 92
all 11112
imp 11113 92
imp 11114 92
imp 297 11115
imp 11116 92
imp 318 11117
imp 11118 92
imp 11110 11119
imp 11120 92
= 298 728
imp 11121 11122
imp 11108 11123
all 11124
all 11125
spec 636 125 1217
spec 11126 20 11127
spec 11097 8 11128
spec 11063 0 11129
mp 551 11130 1217
mp 331 11131 1217
mp 299 11036 11132
intro 11133
mp 11035 1217 11134
intro 11135
gen 11136
mp 11016 11033 11137
intro 11138
dne 11139
intro 11140
gen 11141
gen 11142
gen 11143
mp 951 11014 11144
intro 11145
+ 1504 436
+ 1398 140
+ 11147 11148
= 11149 0
* 928 0
+ 11151 930
+ 1110 728
* 11153 8
+ 436 140
+ 11154 11155
= 11156 0
+ 73 930
+ 161 11155
= 11159 7864
refl 11158
law 11161
subst 11160 930 8 1217 11162
+ 67 11155
= 11156 11164
refl 11152
law 11166
subst 11165 928 20 1217 11167
subst 11157 11158 348 11163 11168
+ 125 140
+ 1331 11170
+ 1347 11171
= 0 11156
+ 1347 1331
+ 11174 11170
* 8 1110
+ 1605 11176
+ 11177 0
+ 11176 0
+ 1605 11179
= 11178 11180
* 20 1110
+ 11182 8
+ 11183 0
+ 11182 11
= 11184 11185
all 11186
spec 26 1347 1217
spec 11187 1331 11188
spec 11181 11170 11189
+ 11174 930
+ 11177 11155
= 11192 11178
+ 0 436
= 5235 11194
spec 18 140 1217
spec 11195 125 11196
refl 11191
law 11198
subst 11193 930 11170 11197 11199
+ 0 11155
= 11156 11201
= 11154 0
+ 436 728
* 11204 0
+ 728 1110
* 11206 8
= 11207 0
+ 439 932
+ 1398 1504
= 11210 0
+ 1347 932
+ 1605 1504
+ 1605 0
= 11213 11214
* 0 1110
= 1310 11216
spec 69 728 1217
spec 11217 0 11218
refl 11212
law 11220
subst 11215 932 1331 11219 11221
+ 0 1504
= 11210 11223
refl 11209
law 11225
subst 11224 439 1347 1608 11226
subst 11211 11212 11174 11222 11227
* 11206 0
+ 932 1310
= 11229 11230
+ 1110 8
* 11232 0
+ 1310 62
= 11233 11234
all 11235
spec 83 436 1217
spec 11236 728 11237
spec 11231 0 11238
subst 11208 11209 11174 11228 11239
= 11154 67
+ 0 1110
= 2451 11242
spec 18 728 1217
spec 11243 436 11244
refl 11151
law 11246
subst 11241 928 11204 11245 11247
subst 11203 11205 11174 11240 11248
subst 11202 11151 11174 11249 11167
subst 11157 11191 11175 11200 11250
subst 11157 11175 11172 11190 11251
subst 11173 11152 11172 11252 11167
+ 1331 140
+ 1347 125
+ 11254 11255
+ 11176 436
+ 1605 140
+ 11257 11258
= 11259 0
+ 1347 11170
+ 1331 11261
+ 11176 11214
= 11263 11180
* 20 1098
+ 11265 11
+ 11265 0
+ 8 11267
= 11266 11268
all 11269
spec 37 1331 1217
spec 11270 1347 11271
spec 11264 11170 11272
+ 140 11255
+ 1331 11274
+ 436 11258
+ 11176 11276
= 11277 11179
= 11276 0
+ 1347 930
+ 1605 11155
= 11281 11214
refl 11280
law 11283
subst 11282 930 11170 11197 11284
+ 436 11214
+ 1605 5235
= 11286 11287
+ 728 11
+ 8 2446
= 11289 11290
all 11291
spec 37 140 1217
spec 11292 1347 11293
spec 11288 125 11294
subst 11279 11280 11261 11285 11295
refl 11275
law 11297
subst 11278 11274 11261 11296 11298
+ 11257 0
+ 11176 5235
= 11300 11301
+ 11265 8
+ 11303 0
= 11304 11266
all 11305
spec 26 1331 1217
spec 11306 140 11307
spec 11302 11255 11308
subst 11260 11275 11262 11299 11309
subst 11260 11262 11172 11273 11310
+ 11254 934
+ 11257 11148
= 11313 11300
= 11148 10565
refl 934
law 11316
subst 11315 439 1347 1608 11317
refl 11312
law 11319
subst 11314 934 11255 11318 11320
+ 0 11148
= 11149 11322
= 11147 11194
refl 933
law 11325
subst 11324 932 1331 11219 11326
refl 935
law 11328
subst 11323 933 11254 11327 11329
subst 11150 11312 11256 11321 11330
subst 11150 11256 11172 11311 11331
subst 11150 11172 11152 11253 11332
subst 11150 11152 348 11169 11333
intro 11334
intro 11335
gen 11336
gen 11337
gen 11338
gen 11339
gen 11340
gen 11341
gen 11342
mp 945 11146 11343
intro 11344
+ 2571 8
= 0 11346
= 11346 0
spec 6 0 1217
= 11346 16
refl 922
law 11351
subst 11350 921 1 3640 11352
subst 11348 5 0 11349 11353
subst 11347 922 0 11354 11352
subst 613 0 922 11355 1217
intro 11356
gen 11357
gen 11358
gen 11359
mp 927 11345 11360
intro 11361
gen 7807
mp 920 11362 11363
intro 11364
+ 8 20
+ 20 125
= 11367 28
refl 11366
law 11369
subst 11368 20 0 1217 11370
= 930 2542
refl 911
law 11373
subst 11372 125 8 1217 11374
subst 8868 11366 11 11371 11375
intro 11376
intro 11377
gen 11378
gen 11379
gen 11380
gen 11381
mp 918 11365 11382
intro 11383
* 752 0
= 11385 72
imp 11386 92
all 11387
imp 11388 92
imp 409 11389
spec 712 0 1217
spec 711 8 11391
spec 11390 125 11392
mp 873 1217 1217
intro 11394
intro 11395
mp 885 1217 11396
intro 11397
dne 11398
mp 873 11393 11399
mp 893 1217 11400
spec 11390 20 11392
mp 883 1217 1217
intro 11403
intro 11404
mp 885 1217 11405
intro 11406
dne 11407
mp 877 1217 1217
intro 11409
intro 11410
mp 882 11408 11411
intro 11412
dne 11413
mp 877 11402 11414
mp 898 1217 11415
imp 10128 92
= 62 1998
imp 11418 92
all 11419
imp 11420 92
= 62 1324
imp 11422 92
all 11423
imp 11424 92
= 62 1954
imp 11426 92
all 11427
imp 11428 92
imp 11425 11429
imp 11421 11430
imp 11417 11431
= 439 1110
imp 11433 92
all 11434
imp 11435 92
imp 1157 92
all 11437
imp 11438 92
imp 1118 732
imp 1102 11440
all 11441
imp 11442 92
imp 11439 11443
imp 11444 92
imp 11445 92
imp 11436 11446
imp 11447 92
= 62 11182
imp 11449 92
all 11450
imp 11451 92
= 62 1796
imp 11453 92
all 11454
imp 11455 92
imp 11456 746
imp 11452 11457
imp 11448 11458
all 11459
= 319 1098
imp 11461 92
all 11462
imp 11463 92
= 319 1110
imp 11465 92
all 11466
imp 11467 92
imp 1102 375
imp 1089 11469
all 11470
imp 11471 92
imp 11468 11472
imp 11473 92
imp 11474 92
imp 11464 11475
imp 11476 92
= 62 11265
imp 11478 92
all 11479
imp 11480 92
imp 11452 756
imp 11481 11482
imp 11477 11483
all 11484
all 11485
imp 1097 733
all 11487
imp 11488 92
imp 727 11489
imp 11490 92
imp 11491 92
imp 1568 11492
imp 11493 92
* 20 1085
= 62 11495
imp 11496 92
all 11497
imp 11498 92
imp 11499 757
imp 11494 11500
all 11501
all 11502
all 11503
spec 763 140 1217
spec 11504 125 11505
spec 11486 20 11506
spec 11460 8 11507
spec 11432 0 11508
mp 741 11509 1217
mp 746 11510 1217
mp 751 11511 1217
intro 11512
intro 11513
gen 11514
mp 899 11416 11515
intro 11516
mp 902 11401 11517
intro 11518
intro 11519
gen 11520
gen 11521
gen 11522
gen 11523
mp 910 11384 11524
intro 11525
spec 861 0 1217
= 439 140
imp 11528 92
all 11529
imp 11530 92
= 73 728
imp 11532 92
all 11533
imp 11534 92
= 932 8
imp 11536 92
all 11537
imp 11538 92
imp 11539 432
imp 11535 11540
spec 703 0 1217
spec 702 140 11542
spec 11541 125 11543
mp 510 11544 1217
mp 11531 11545 1217
mp 375 11527 11546
= 472 8
imp 11548 92
all 11549
imp 11550 92
imp 11551 432
imp 873 11552
spec 702 20 11542
spec 11553 8 11554
mp 371 11555 1217
mp 401 11556 1217
mp 252 11547 11557
intro 11558
intro 11559
gen 11560
intro 11561
intro 11562
intro 11563
gen 11564
gen 11565
gen 11566
gen 11567
mp 869 11526 11568
intro 11569
spec 857 0 1217
spec 856 54 11571
mp 779 11572 1217
spec 100 0 1217
mp 100 11573 11574
intro 11575
gen 11576
mp 860 11570 11577
intro 11578
imp 337 92
imp 2478 613
imp 134 11581
spec 227 8 1217
spec 11582 0 11583
imp 205 134
imp 409 11585
spec 847 8 1217
spec 11586 0 11587
mp 432 11588 1217
mp 205 11589 1217
mp 121 11584 11590
spec 847 0 1217
spec 846 8 11592
mp 252 11593 1217
mp 11580 11594 1217
mp 217 11591 11595
mp 117 1217 11596
intro 11597
refl 8
law 11599
subst 338 8 1 1217 11600
subst 117 1 8 11601 1217
intro 11602
= 51 20
imp 11604 92
all 11605
imp 11606 92
spec 853 8 1217
subst 371 0 1 1217 1217
mp 11607 11608 11609
mp 337 11603 11610
subst 5266 0 8 11611 5268
mp 117 1217 11612
intro 11613
mp 205 11598 11614
intro 11615
dne 11616
mp 117 1217 11617
intro 11618
subst 5266 0 1 1217 5268
subst 613 1 0 11620 1217
intro 11621
spec 853 0 1217
subst 252 8 1 1217 1217
mp 852 11623 11624
mp 204 11622 11625
mp 117 1217 11626
intro 11627
mp 11580 11619 11628
intro 11629
dne 11630
intro 11631
intro 11632
gen 11633
gen 11634
mp 858 11579 11635
intro 11636
= 0 2564
refl 51
law 11639
subst 11638 51 8 1217 11640
subst 613 51 1 3726 11641
mp 337 1217 11642
intro 11643
gen 11644
mp 851 1217 11645
intro 11646
dne 11647
intro 11648
gen 11649
mp 854 11637 11650
intro 11651
= 7864 20
imp 11653 92
all 11654
imp 11655 92
= 126 161
imp 11657 92
all 11658
imp 11659 92
= 141 159
imp 11661 92
all 11662
imp 11663 92
= 160 8
imp 11665 92
all 11666
imp 11667 92
imp 11668 5234
imp 11664 11669
= 5235 20
imp 11671 92
all 11672
imp 11673 92
imp 121 5239
imp 11674 11675
all 11676
spec 138 20 1217
spec 11677 73 11678
spec 11670 8 11679
= 141 470
imp 11681 92
all 11682
imp 11683 92
imp 267 11684
spec 843 20 1217
spec 11685 0 11686
imp 10086 267
imp 115 11688
spec 223 1 1217
spec 11689 0 11690
spec 115 0 1217
mp 115 11691 11692
subst 204 1 0 1217 5112
mp 204 1217 11694
intro 11695
mp 10086 11693 11696
mp 267 11687 11697
mp 11660 11680 11698
= 161 0
imp 11700 11668
spec 123 73 1217
spec 11701 8 11702
mp 429 11703 1217
mp 11656 11699 11704
intro 11705
* 20 1
mul0 20
law 11708
= 161 319
refl 73
law 11711
subst 11710 0 1 1217 11712
subst 11700 11707 1 11709 11713
= 0 161
subst 11715 73 8 1217 11712
subst 613 73 1 11714 11716
mp 337 1217 11717
intro 11718
mp 205 11706 11719
mp 130 1217 11720
intro 11721
gen 11722
mp 431 1217 11723
intro 11724
dne 11725
intro 11726
intro 11727
gen 11728
gen 11729
mp 848 11652 11730
intro 11731
+ 2207 0
= 11733 72
imp 11734 92
all 11735
imp 11736 92
= 28 2207
imp 11738 92
all 11739
imp 11740 92
= 126 10099
imp 11742 92
all 11743
imp 11744 92
+ 10099 0
= 11746 8
imp 11747 92
all 11748
imp 11749 92
imp 11750 134
imp 11745 11751
= 141 20
imp 11753 92
all 11754
imp 11755 92
imp 121 5234
imp 11756 11757
all 11758
spec 138 8 1217
spec 11759 2185 11760
spec 11752 62 11761
= 8 2185
imp 613 134
spec 123 8 1217
spec 11764 2185 11765
= 0 2207
spec 56 8 1217
refl 2185
law 11769
subst 11767 2185 8 11768 11770
mp 11763 11766 11771
mp 11741 11762 11772
= 28 20
imp 11774 92
all 11775
imp 11776 92
= 126 125
imp 11778 92
all 11779
imp 11780 92
= 11746 161
imp 11782 92
all 11783
imp 11784 92
imp 267 11785
imp 11781 11786
= 141 140
imp 11788 92
all 11789
imp 11790 92
= 160 470
imp 11792 92
all 11793
imp 11794 92
imp 121 11795
imp 11791 11796
all 11797
= 5235 125
imp 11799 92
all 11800
imp 11801 92
= 11069 161
imp 11803 92
all 11804
imp 11805 92
imp 121 11806
imp 11802 11807
all 11808
all 11809
spec 170 8 1217
spec 11810 8 11811
spec 11798 54 11812
spec 11787 0 11813
spec 110 8 1217
mp 11777 11814 11815
mp 267 11816 1217
mp 11737 11773 11817
intro 11818
gen 11819
gen 11820
mp 844 11732 11821
intro 11822
mp 371 10243 1217
mp 252 11824 1217
intro 11825
intro 11826
gen 11827
intro 11828
gen 11829
gen 11830
mp 837 11823 11831
intro 11832
= 73 436
imp 11834 92
all 11835
imp 11836 92
= 439 8
imp 11838 92
all 11839
imp 11840 92
imp 11841 432
imp 11837 11842
spec 702 125 11542
spec 11843 20 11844
mp 375 11845 1217
mp 497 11846 1217
mp 371 10243 11847
mp 252 11848 1217
intro 11849
intro 11850
gen 11851
intro 11852
intro 11853
gen 11854
gen 11855
gen 11856
mp 834 11833 11857
intro 11858
imp 756 252
imp 252 756
imp 11861 92
imp 11860 11862
imp 11429 371
imp 371 11429
imp 11865 92
imp 11864 11866
imp 11867 92
imp 10250 11868
imp 1231 375
imp 375 1231
imp 11871 92
imp 11870 11872
imp 11873 92
imp 802 11874
all 11875
spec 814 8 1217
spec 11876 20 11877
spec 11869 0 11878
mp 818 11879 1217
mp 11860 1217 1217
intro 11881
intro 11882
mp 11863 11880 11883
intro 11884
dne 11885
subst 432 72 887 10721 1217
mp 756 11886 11887
intro 11888
mp 819 1217 11889
= 0 539
refl 72
law 11892
subst 11891 72 887 10721 11893
= 73 161
imp 11895 92
all 11896
imp 11897 92
imp 877 11898
spec 798 0 1217
spec 797 8 11900
spec 11899 20 11901
mp 252 11902 1217
subst 432 887 72 11894 11903
intro 11904
mp 820 11890 11905
intro 11906
intro 11907
gen 11908
gen 11909
gen 11910
mp 827 11859 11911
intro 11912
= 62 161
imp 11914 92
all 11915
imp 11916 92
imp 371 779
imp 252 11918
all 11919
imp 11920 92
imp 775 11921
imp 11922 92
imp 11923 92
imp 100 11924
imp 11925 92
= 58 125
imp 11927 92
all 11928
imp 11929 92
imp 375 779
imp 371 11931
all 11932
imp 11933 92
imp 11930 11934
imp 11935 92
imp 11936 92
imp 775 11937
imp 11938 92
= 62 10058
imp 11940 92
all 11941
imp 11942 92
imp 998 11943
imp 1231 11944
imp 11939 11945
= 58 140
imp 11947 92
all 11948
imp 11949 92
imp 510 779
imp 375 11951
all 11952
imp 11953 92
imp 11950 11954
imp 11955 92
imp 11956 92
imp 11930 11957
imp 11958 92
imp 751 2211
imp 756 11960
imp 11959 11961
all 11962
imp 732 375
imp 510 11964
all 11965
imp 11966 92
imp 723 11967
imp 11968 92
imp 11969 92
imp 727 11970
imp 11971 92
imp 746 756
imp 751 11973
imp 11972 11974
all 11975
all 11976
spec 763 0 1217
spec 762 8 11978
spec 11977 54 11979
spec 11963 20 11980
spec 11946 0 11981
spec 790 0 1217
spec 789 8 11983
mp 802 11984 1217
mp 11926 11982 11985
= 1718 73
spec 11915 20 1217
spec 10719 0 10720
subst 11715 73 1718 11989 11712
mp 11987 11988 11990
intro 11991
mp 11917 11986 11992
mp 806 11993 1217
subst 432 2207 20 10842 11994
intro 11995
mp 807 1217 11996
= 73 470
imp 11998 92
all 11999
imp 12000 92
imp 873 12001
spec 797 20 11900
spec 12002 8 12003
mp 371 12004 1217
intro 12005
mp 808 11997 12006
intro 12007
intro 12008
gen 12009
gen 12010
gen 12011
mp 815 11913 12012
intro 12013
= 472 539
imp 12015 92
all 12016
imp 12017 92
* 125 67
= 12019 72
spec 12016 67 1217
* 140 887
= 12022 0
* 319 8
* 470 20
= 12025 1718
refl 12024
law 12027
subst 12026 319 20 1217 12028
= 0 12025
spec 1978 0 1979
spec 1960 8 12031
subst 12030 12024 12019 12032 12028
subst 12023 12024 72 12029 12033
mp 12020 12021 12034
intro 12035
mp 12018 1217 12036
intro 12037
gen 12038
mp 400 1217 12039
intro 12040
dne 12041
intro 12042
gen 12043
gen 12044
gen 12045
mp 799 12014 12046
intro 12047
spec 100 8 1217
mp 775 1217 12049
mp 100 1217 11574
spec 766 0 1217
spec 765 54 12052
mp 768 12053 11825
intro 12054
intro 12055
gen 12056
mp 782 12051 12057
intro 12058
mp 785 12050 12059
intro 12060
intro 12061
gen 12062
gen 12063
mp 791 12048 12064
intro 12065
spec 95 8 1217
subst 409 8 0 1217 12067
intro 12068
gen 12069
gen 12070
mp 767 12066 12071
intro 12072
* 140 1110
= 62 12074
imp 12075 92
all 12076
imp 12077 92
= 62 1327
imp 12079 92
all 12080
imp 12081 92
imp 12082 252
imp 12078 12083
all 12084
imp 12085 92
imp 11425 12086
imp 12087 92
imp 12088 92
imp 11421 12089
imp 12090 92
imp 12091 92
all 12092
* 436 1098
= 62 12094
imp 12095 92
all 12096
imp 12097 92
imp 12098 376
all 12099
imp 12100 92
imp 252 12101
imp 12102 92
imp 12103 92
imp 12078 12104
imp 12105 92
imp 12106 92
all 12107
imp 12108 92
spec 698 889 1217
spec 12109 894 12110
= 73 1954
imp 12112 92
all 12113
imp 12114 92
= 319 1324
imp 12116 92
all 12117
imp 12118 92
= 319 1998
imp 12120 92
all 12121
imp 12122 92
mp 12088 1217 1217
intro 12124
intro 12125
mp 12090 1217 12126
intro 12127
dne 12128
mp 12085 1217 1217
intro 12130
intro 12131
mp 12087 12129 12132
intro 12133
dne 12134
spec 12084 20 12135
= 742 742
spec 12121 436 1217
refl 742
law 12139
mp 12137 12138 12140
intro 12141
mp 12123 12136 12142
= 747 747
spec 12117 140 1217
refl 747
law 12146
mp 12144 12145 12147
intro 12148
mp 12119 12143 12149
= 319 1640
imp 12151 92
all 12152
imp 12153 92
= 73 1640
imp 12155 92
all 12156
imp 12157 92
imp 409 11551
imp 497 12159
= 439 20
imp 12161 92
all 12162
imp 12163 92
imp 432 11841
imp 12164 12165
all 12166
spec 703 20 1217
spec 12167 8 12168
spec 12160 1954 12169
= 319 1327
imp 12171 92
all 12172
imp 12173 92
= 319 12074
imp 12175 92
all 12176
imp 12177 92
* 436 1110
= 62 12179
imp 12180 92
all 12181
imp 12182 92
imp 12183 371
imp 12098 12184
= 73 1327
imp 12186 92
all 12187
imp 12188 92
all 12185
imp 12190 92
imp 12189 12191
= 73 12074
imp 12193 92
all 12194
imp 12195 92
imp 12192 92
imp 12197 92
imp 12196 12198
mp 12197 1217 1217
intro 12200
intro 12201
mp 12199 1217 12202
intro 12203
dne 12204
mp 12190 1217 1217
intro 12206
intro 12207
mp 12192 12205 12208
intro 12209
dne 12210
spec 12185 20 12211
mp 12178 12212 1217
mp 12174 12213 1217
mp 401 12170 12214
= 62 1704
imp 12216 92
all 12217
imp 12218 92
spec 10142 140 10146
mp 11445 1217 1217
intro 12221
intro 12222
mp 11447 1217 12223
intro 12224
dne 12225
mp 11442 1217 1217
intro 12227
intro 12228
mp 11444 12226 12229
intro 12230
dne 12231
spec 11441 0 12232
= 1958 12074
imp 12234 92
all 12235
imp 12236 92
spec 10071 728 10083
mp 10063 12238 1217
= 0 470
refl 319
law 12241
subst 12240 319 8 1217 12242
mp 12196 1217 1217
intro 12244
intro 12245
mp 12199 1217 12246
intro 12247
dne 12248
subst 12098 8 319 12243 12249
mp 12237 12239 12250
mp 1118 12233 12251
= 1958 1327
imp 12253 92
all 12254
imp 12255 92
spec 10071 436 10083
mp 10063 12257 1217
mp 12189 1217 1217
intro 12259
intro 12260
mp 12192 12205 12261
intro 12262
dne 12263
subst 12183 8 319 12243 12264
mp 12256 12258 12265
mp 732 12252 12266
mp 510 12220 12267
subst 12219 319 8 1217 12268
mp 12158 12215 12269
mp 12154 1217 12270
intro 12271
gen 12272
mp 408 12150 12273
intro 12274
dne 12275
mp 12115 1217 12276
intro 12277
gen 12278
mp 12093 12111 12279
intro 12280
dne 12281
mp 756 1217 12282
intro 12283
= 0 752
= 10718 1
subst 12286 1 8 11601 3640
refl 887
law 12288
subst 12285 887 1 12287 12289
spec 105 0 1217
subst 432 1 887 12290 12291
mp 756 1217 12292
intro 12293
mp 11580 12284 12294
intro 12295
dne 12296
intro 12297
intro 12298
intro 12299
gen 12300
gen 12301
gen 12302
gen 12303
gen 12304
mp 764 12073 12305
intro 12306
spec 399 0 1217
= 140 206
imp 12309 92
all 12310
spec 211 125 1217
mp 10063 12312 1217
= 161 20
* 161 206
= 12315 233
* 159 206
* 125 206
= 12317 12318
= 159 125
imp 12319 12320
* 1153 206
= 12322 234
= 1153 8
imp 12323 12324
all 12325
spec 242 161 1217
spec 12326 20 12327
spec 12321 0 12328
* 159 0
= 12330 319
* 159 436
= 12332 0
* 597 8
* 1010 20
= 12335 0
subst 12336 159 747 1595 1217
* 8 1954
= 0 12335
* 1954 8
* 1640 20
= 12341 0
* 125 889
* 140 742
= 12344 0
* 894 140
* 747 0
* 20 472
= 12347 12348
spec 1729 125 1730
spec 12349 140 12350
* 161 140
= 12332 1347
refl 12352
law 12354
subst 12353 161 894 10395 12355
= 0 12332
* 140 73
= 12330 12358
spec 1978 8 1979
spec 12359 140 12360
subst 12357 12352 12343 12361 12355
subst 12345 12352 12346 12356 12362
subst 12345 12346 12338 12351 12363
* 125 470
* 140 1345
= 12366 472
refl 12365
law 12368
subst 12367 470 889 1350 12369
spec 2059 8 2060
subst 12342 12365 12343 12370 12371
subst 12342 12343 12338 12364 12372
= 12335 1718
refl 12334
law 12375
subst 12374 597 1954 2065 12376
subst 12336 12340 12338 12373 12377
subst 12339 12334 12338 12378 12376
subst 12333 12346 12338 12351 12356
subst 12333 12338 12334 12379 12380
subst 12333 12334 747 12337 12381
subst 12331 140 206 1217 12382
mp 12316 12329 12383
mp 12314 1217 12384
intro 12385
gen 12386
mp 12311 12313 12387
intro 12388
dne 12389
mp 429 12308 12390
intro 12391
mp 401 1217 12392
intro 12393
gen 12394
mp 708 1217 12395
intro 12396
dne 12397
intro 12398
intro 12399
gen 12400
gen 12401
gen 12402
mp 719 12307 12403
intro 12404
= 1975 159
imp 12406 92
all 12407
imp 12408 92
spec 12407 0 1217
= 12334 0
* 125 73
* 140 161
= 12413 472
refl 12412
law 12415
subst 12414 73 8 1217 12416
* 0 752
= 0 12413
= 12413 0
* 125 1718
* 140 894
= 12422 0
* 0 539
= 2244 62
refl 12424
law 12426
subst 12425 539 752 1970 12427
* 10718 20
* 889 0
* 8 472
= 12430 12431
spec 88 125 1711
spec 12432 20 12433
* 319 20
* 470 125
= 12436 10718
spec 1968 0 1969
refl 12435
law 12439
subst 12437 319 10718 12438 12440
= 0 12436
spec 1960 20 12031
subst 12442 12435 12421 12443 12440
subst 12423 12435 12429 12441 12444
subst 12423 12429 12424 12434 12445
subst 12423 12424 12418 12428 12446
subst 12414 73 1718 11989 12416
subst 12420 12421 12418 12447 12448
subst 12419 12412 12418 12449 12416
= 12340 0
* 20 10718
= 12343 0
* 1718 125
* 894 0
* 8 319
= 12455 12456
spec 88 20 1711
spec 12457 125 12458
* 73 125
= 12352 1742
refl 12460
law 12462
subst 12461 73 1718 11989 12463
= 0 12352
spec 1961 0 1962
spec 1728 125 12466
subst 12465 12460 12452 12467 12463
subst 12453 12460 12454 12464 12468
subst 12453 12454 12418 12459 12469
* 20 319
= 12365 319
refl 12471
law 12473
subst 12472 319 10718 12438 12474
spec 1957 0 1963
subst 12451 12471 12452 12475 12476
subst 12451 12452 12418 12470 12477
= 12334 67
refl 705
law 12480
subst 12479 539 752 1970 12481
subst 12411 11385 12418 12478 12482
subst 12411 12418 12412 12450 12483
subst 12411 12412 161 12417 12484
mp 706 12410 12485
intro 12486
mp 12409 1217 12487
intro 12488
gen 12489
mp 431 1217 12490
intro 12491
dne 12492
intro 12493
gen 12494
gen 12495
gen 12496
mp 713 12405 12497
intro 12498
= 472 20
imp 12500 92
all 12501
imp 12502 92
= 439 125
imp 12504 92
all 12505
imp 12506 92
= 1959 20
spec 12505 62 1217
* 436 72
= 12510 0
* 1345 8
= 12512 0
= 12512 67
refl 1958
law 12515
subst 12514 470 125 1217 12516
subst 12513 319 20 1217 12517
= 0 12512
spec 1817 0 1818
subst 12519 1958 1959 12520 12516
subst 12511 1958 20 12518 12521
mp 12508 12509 12522
intro 12523
mp 12507 1217 12524
intro 12525
gen 12526
mp 400 1217 12527
intro 12528
dne 12529
mp 12503 1217 12530
intro 12531
gen 12532
mp 400 1217 12533
intro 12534
dne 12535
intro 12536
intro 12537
gen 12538
gen 12539
gen 12540
mp 704 12499 12541
intro 12542
imp 510 376
all 12544
imp 12545 92
imp 252 12546
imp 12547 92
imp 12548 92
imp 375 12549
imp 12550 92
imp 12551 92
all 12552
imp 12553 92
imp 11781 12554
= 28 140
imp 12556 92
all 12557
imp 12558 92
imp 12559 693
all 12560
spec 696 8 1217
spec 12561 8 12562
spec 12555 0 12563
mp 11777 12564 11815
gen 12565
gen 12566
mp 699 12543 12567
intro 12568
= 28 275
imp 12570 92
all 12571
imp 12572 92
imp 12573 693
all 12574
all 12575
imp 696 12576
all 12577
= 28 1
imp 12579 92
all 12580
imp 12581 92
imp 12582 693
all 12583
all 12584
ind 696
imp 371 253
all 12587
imp 12588 92
imp 95 12589
imp 12590 92
imp 12591 92
imp 252 12592
imp 12593 92
spec 691 0 1217
= 73 20
imp 12596 92
all 12597
imp 12598 92
imp 371 371
imp 252 12600
all 12601
imp 12602 92
imp 12599 12603
imp 12604 92
imp 12605 92
imp 432 12606
imp 12607 92
spec 247 8 1217
mp 12582 12609 1217
subst 338 8 1 12610 11600
spec 261 0 1217
subst 12608 1 8 12611 12612
mp 12594 12595 12613
intro 12614
intro 12615
gen 12616
gen 12617
mp 12585 12586 12618
imp 312 5266
= 320 20
imp 12621 92
all 12622
imp 12623 92
imp 12624 92
imp 297 12625
imp 12626 92
imp 318 12627
imp 12628 92
imp 12620 12629
imp 12630 92
imp 12631 92
all 12632
spec 363 0 1217
spec 362 8 12634
imp 680 92
all 12636
imp 12637 92
imp 527 92
all 12639
= 28 436
imp 12641 92
all 12642
imp 12643 92
imp 12644 693
imp 2445 693
all 12646
spec 12647 0 1217
spec 12645 20 12648
= 10 570
imp 12650 92
all 12651
imp 12652 92
spec 366 0 1217
spec 365 125 12654
= 126 570
imp 12656 92
all 12657
imp 12658 92
imp 5234 199
imp 660 12660
imp 121 2473
imp 1045 12662
all 12663
spec 138 206 1217
spec 12664 20 12665
spec 12661 275 12666
mp 12628 1217 1217
intro 12668
intro 12669
mp 12630 1217 12670
intro 12671
dne 12672
= 1 20
imp 12674 92
= 5 125
imp 12676 92
all 12677
imp 12678 92
spec 11689 20 11690
spec 115 20 1217
mp 12679 12680 12681
subst 204 1 20 1217 5112
mp 312 1217 12683
intro 12684
mp 12675 12682 12685
mp 318 12673 12686
mp 12626 12687 10898
intro 12688
dne 12689
mp 297 12667 12690
mp 12659 12691 1217
mp 12653 12655 12692
mp 2358 12649 12693
imp 732 511
all 12695
imp 12696 92
imp 375 12697
imp 12698 92
imp 12699 92
imp 510 12700
imp 12701 92
imp 12702 92
all 12703
imp 12704 92
spec 12703 0 1217
= 20 125
imp 10064 12707
= 934 140
imp 12709 92
all 12710
imp 12711 92
imp 12712 92
imp 596 12713
imp 12714 92
imp 1152 12715
imp 12716 92
imp 12708 12717
imp 12718 92
imp 732 252
imp 375 12720
all 12721
imp 12722 92
imp 510 12723
imp 12724 92
imp 12725 92
imp 371 12726
imp 12727 92
imp 12728 12702
imp 12719 12729
= 8 140
imp 10072 12731
+ 932 20
= 12733 436
imp 12734 92
all 12735
imp 12736 92
imp 12737 92
imp 2468 12738
imp 12739 92
imp 1148 12740
imp 12741 92
imp 12732 12742
imp 12743 92
imp 1118 252
imp 371 12745
all 12746
imp 12747 92
imp 732 12748
imp 12749 92
imp 12750 92
imp 252 12751
imp 12752 92
imp 1118 12720
all 12754
imp 12755 92
imp 510 12756
imp 12757 92
imp 12758 92
imp 732 12759
imp 12760 92
imp 12753 12761
imp 12744 12762
all 12763
= 728 1
imp 12765 651
= 182 1110
imp 12767 92
all 12768
imp 12769 92
+ 1310 20
= 12771 125
imp 12772 92
all 12773
imp 12774 92
imp 12775 92
imp 12770 12776
imp 12777 92
imp 1397 12778
imp 12779 92
imp 12766 12780
imp 12781 92
imp 1102 252
imp 371 12783
all 12784
imp 12785 92
imp 1118 12786
imp 12787 92
imp 12788 92
imp 252 12789
imp 12790 92
imp 1102 385
all 12792
imp 12793 92
imp 371 12794
imp 12795 92
imp 12796 92
imp 1118 12797
imp 12798 92
imp 12791 12799
imp 12782 12800
all 12801
all 12802
spec 685 125 1217
spec 12803 20 12804
spec 12764 8 12805
spec 12730 0 12806
mp 672 12807 1217
mp 527 12808 1217
mp 680 12706 12809
intro 12810
mp 12705 1217 12811
intro 12812
gen 12813
mp 12640 12694 12814
intro 12815
dne 12816
mp 12638 1217 12817
intro 12818
gen 12819
mp 12633 12635 12820
intro 12821
dne 12822
mp 693 1217 12823
intro 12824
subst 12608 1 8 11601 12612
mp 12594 12595 12826
intro 12827
mp 693 1217 12828
intro 12829
mp 11580 12825 12830
intro 12831
dne 12832
intro 12833
gen 12834
gen 12835
intro 12836
gen 12837
mp 12578 12619 12838
mp 697 12569 12839
intro 12840
imp 510 12720
all 12842
imp 12843 92
imp 510 12844
imp 12845 92
imp 12846 92
imp 375 12847
imp 12848 92
imp 12849 12702
imp 732 376
all 12851
imp 12852 92
imp 252 12853
imp 12854 92
imp 12855 92
imp 510 12856
imp 12857 92
imp 371 12720
all 12859
imp 12860 92
imp 510 12861
imp 12862 92
imp 12863 92
imp 252 12864
imp 12865 92
imp 12858 12866
all 12867
spec 396 20 1217
spec 12868 125 12869
spec 12850 0 12870
+ 140 439
= 448 12872
imp 12873 92
all 12874
imp 12875 92
imp 12876 92
all 12877
imp 12878 92
+ 140 1398
+ 436 932
= 12880 12881
imp 12882 92
all 12883
imp 12884 92
imp 12885 92
all 12886
imp 12887 92
imp 12728 12849
imp 12888 12889
+ 436 1504
+ 125 1310
= 12891 12892
imp 12893 92
all 12894
imp 12895 92
imp 12896 92
all 12897
imp 12898 92
imp 510 12745
all 12900
imp 12901 92
imp 732 12902
imp 12903 92
imp 12904 92
imp 375 12905
imp 12906 92
imp 12907 12753
imp 12899 12908
all 12909
* 1098 8
+ 140 12911
+ 125 1482
= 12912 12913
imp 12914 92
all 12915
imp 12916 92
imp 12917 92
all 12918
imp 12919 92
imp 375 12783
all 12921
imp 12922 92
imp 1118 12923
imp 12924 92
imp 12925 92
imp 371 12926
imp 12927 92
imp 12928 12791
imp 12920 12929
all 12930
all 12931
spec 532 125 1217
spec 12932 8 12933
spec 12910 20 12934
spec 12890 0 12935
imp 10064 313
= 11083 140
imp 12938 92
all 12939
imp 12940 92
imp 12941 92
imp 606 12942
imp 12943 92
imp 1152 12944
imp 12945 92
imp 12937 12946
imp 12947 92
+ 20 1398
= 12949 12881
imp 12950 92
all 12951
imp 12952 92
imp 12953 92
all 12954
imp 12955 92
imp 12948 12956
+ 728 319
= 420 12958
imp 12959 92
all 12960
imp 12961 92
imp 12962 92
all 12963
imp 12964 92
imp 11028 12965
all 12966
spec 648 20 1217
spec 12967 125 12968
spec 12957 8 12969
mp 672 12970 1217
mp 12879 12936 12971
mp 527 12972 1217
mp 519 12871 12973
intro 12974
intro 12975
gen 12976
gen 12977
gen 12978
gen 12979
mp 686 12841 12980
intro 12981
imp 7875 92
all 12983
imp 7893 92
all 12985
imp 12986 92
spec 565 20 1217
spec 12987 8 12988
+ 436 472
= 471 12990
imp 12991 92
all 12992
imp 12993 92
imp 12994 92
all 12995
imp 12996 92
spec 12995 0 1217
+ 8 73
+ 125 11707
= 12999 13000
spec 640 1 1217
= 420 0
+ 161 20
= 13004 0
* 125 1
+ 140 13006
= 0 13007
= 13007 0
= 13007 141
refl 13000
law 13011
subst 13010 11707 1 11709 13012
subst 13009 1058 125 3687 13013
subst 13008 13000 125 13014 13012
imp 312 2370
+ 319 20
= 13017 140
imp 13018 92
all 13019
imp 13020 92
imp 13021 92
imp 2398 13022
imp 13023 92
imp 318 13024
imp 13025 92
imp 13016 13026
imp 13027 92
imp 650 337
= 160 436
imp 13030 92
imp 606 13031
imp 13032 92
imp 13033 92
all 13034
imp 13035 92
imp 656 13036
imp 13037 92
imp 13029 13038
imp 13039 92
imp 11061 7865
imp 13040 13041
spec 11097 0 11128
spec 13042 8 13043
mp 7875 13044 1217
mp 13028 13045 1217
subst 13005 125 13000 13015 13046
+ 1718 8
= 0 13004
= 13004 45
refl 348
law 13051
subst 13050 73 1718 11989 13052
subst 13049 348 13048 13053 13052
+ 8 1718
spec 10860 1718 10861
= 420 28
refl 12999
law 13058
subst 13057 73 1718 11989 13059
subst 13003 13055 13048 13056 13060
subst 13003 13048 348 13054 13061
subst 13003 348 13000 13047 13062
mp 13001 13002 13063
intro 13064
mp 642 12998 13065
intro 13066
mp 12997 1217 13067
intro 13068
gen 13069
mp 12984 12989 13070
intro 13071
dne 13072
intro 13073
gen 13074
gen 13075
gen 13076
mp 649 12982 13077
intro 13078
imp 11061 544
imp 11048 13080
imp 656 13081
imp 11094 611
imp 11080 13083
imp 1152 13084
all 13085
imp 11122 92
imp 297 13087
imp 13088 92
imp 11121 13089
imp 11108 13090
imp 318 13091
all 13092
all 13093
spec 630 125 1217
spec 13094 20 13095
spec 13086 8 13096
spec 13082 0 13097
mp 318 13098 12686
mp 551 13099 1217
mp 331 13100 1217
mp 301 13101 10890
intro 13102
dne 13103
mp 299 1217 13104
intro 13105
mp 314 1217 1217
intro 13107
intro 13108
mp 330 1217 13109
intro 13110
dne 13111
mp 312 13112 1217
= 539 0
= 539 1718
subst 13115 20 1 1217 11893
subst 13114 2564 1 3651 13116
subst 10732 72 1 13117 10734
subst 10714 5 0 11349 13118
subst 10714 0 125 13113 13119
mp 299 1217 13120
intro 13121
mp 714 13106 13122
intro 13123
dne 13124
intro 13125
intro 13126
gen 13127
gen 13128
gen 13129
gen 13130
mp 637 13079 13131
intro 13132
mp 548 1217 1217
intro 13134
intro 13135
mp 550 1217 13136
intro 13137
dne 13138
mp 318 13139 1217
= 10713 140
imp 13141 92
imp 660 13142
imp 13143 92
= 661 436
imp 13145 92
all 13146
imp 13147 92
imp 13148 92
imp 660 13149
imp 13150 92
imp 596 13146
imp 13152 92
+ 1010 0
= 13154 728
imp 13155 92
imp 11068 13156
imp 13157 92
imp 651 92
imp 4093 13159
= 182 436
imp 13161 92
all 13162
imp 13163 92
+ 597 8
= 13165 436
imp 13166 92
imp 13164 13167
imp 13168 92
= 592 728
imp 13170 92
all 13171
imp 13172 92
+ 1010 20
= 13174 728
imp 13175 92
imp 13173 13176
imp 13177 92
+ 437 0
= 13179 728
imp 13180 92
imp 11068 13181
imp 13182 92
imp 2417 614
imp 13184 92
imp 13183 13185
imp 13178 13186
= 571 1110
imp 13188 92
all 13189
imp 13190 92
+ 1158 125
= 13192 1110
imp 13193 92
imp 13191 13194
imp 13195 92
= 10 1110
imp 13197 92
all 13198
imp 13199 92
+ 1398 0
= 13201 1110
imp 13202 92
imp 13200 13203
imp 13204 92
imp 4093 92
imp 2430 13206
imp 13207 92
imp 13205 13208
imp 13196 13209
all 13210
= 592 1098
imp 13212 92
all 13213
imp 13214 92
+ 1180 20
= 13216 1098
imp 13217 92
imp 13215 13218
imp 13219 92
= 10 1098
imp 13221 92
all 13222
imp 13223 92
+ 1504 0
= 13225 1098
imp 13226 92
imp 13224 13227
imp 13228 92
imp 9975 614
imp 13230 92
imp 13229 13231
imp 13220 13232
all 13233
all 13234
= 592 1085
imp 13236 92
all 13237
imp 13238 92
* 1098 125
+ 13240 20
= 13241 1085
imp 13242 92
imp 13239 13243
imp 13244 92
= 10 1085
imp 13246 92
all 13247
imp 13248 92
+ 12911 0
= 13250 1085
imp 13251 92
imp 13249 13252
imp 13253 92
imp 13254 616
imp 13245 13255
all 13256
all 13257
all 13258
= 598 1093
imp 13260 92
imp 596 13261
imp 13262 92
= 607 1093
imp 13264 92
imp 606 13265
imp 13266 92
imp 13267 616
imp 13263 13268
all 13269
all 13270
all 13271
all 13272
spec 623 436 1217
spec 13273 140 13274
spec 13259 125 13275
spec 13235 8 13276
spec 13211 0 13277
spec 13187 20 13278
mp 13169 13279 1217
mp 13153 13280 1217
mp 651 1217 1217
intro 13282
intro 13283
mp 13160 13281 13284
intro 13285
dne 13286
subst 13158 8 20 13287 1217
intro 13288
mp 596 1217 1217
mp 13145 13290 1217
intro 13291
mp 13153 13289 13292
mp 602 1217 13293
intro 13294
gen 13295
mp 13147 1217 13296
intro 13297
dne 13298
intro 13299
mp 13148 1217 1217
intro 13301
intro 13302
mp 13150 1217 13303
intro 13304
dne 13305
mp 13148 13300 13306
intro 13307
mp 660 1217 1217
intro 13309
intro 13310
mp 13150 1217 13311
intro 13312
dne 13313
mp 660 13308 13314
intro 13315
imp 650 12731
imp 656 13151
imp 13318 92
imp 13317 13319
mp 13318 1217 1217
intro 13321
intro 13322
mp 13320 1217 13323
intro 13324
dne 13325
mp 656 13326 1217
mp 13151 13316 13327
intro 13328
mp 541 1217 1217
intro 13330
intro 13331
mp 543 1217 13332
intro 13333
dne 13334
mp 541 13329 13335
intro 13336
mp 538 1217 1217
intro 13338
intro 13339
mp 543 1217 13340
intro 13341
dne 13342
mp 538 13337 13343
intro 13344
mp 544 13345 1217
mp 13144 1217 13346
intro 13347
gen 13348
mp 546 13140 13349
intro 13350
dne 13351
intro 13352
intro 13353
intro 13354
gen 13355
gen 13356
gen 13357
gen 13358
mp 631 13133 13359
intro 13360
= 436 206
imp 13362 92
all 13363
spec 268 140 1217
= 263 275
imp 13366 92
all 13367
imp 13368 92
= 263 570
imp 13370 92
all 13371
imp 13372 92
= 571 8
imp 13374 92
all 13375
imp 13376 92
imp 13377 267
imp 13373 13378
imp 121 267
imp 343 13380
all 13381
spec 138 54 1217
spec 13382 181 13383
spec 13379 140 13384
imp 115 273
spec 188 1 1217
spec 13386 20 13387
mp 12679 13388 12681
mp 13369 13385 13389
intro 13290
intro 13391
mp 601 1217 13392
intro 13393
dne 13394
mp 596 13390 13395
mp 1152 13365 13396
= 140 20
imp 612 92
imp 13398 13399
imp 13400 92
= 571 9
imp 13402 92
all 13403
imp 13404 92
* 206 140
+ 13406 125
= 13407 728
imp 13408 92
imp 13405 13409
imp 13410 92
* 206 20
+ 13412 8
= 13413 728
imp 13414 92
imp 186 13415
imp 13416 92
= 11 728
imp 13418 92
all 13419
imp 13420 92
imp 13421 3572
imp 7655 13422
spec 227 140 1217
spec 13423 20 13424
= 592 181
imp 13426 92
all 13427
imp 13428 92
* 9 125
+ 13430 20
= 13431 1110
+ 61 140
= 13433 1110
imp 13434 2358
imp 13432 13435
imp 13429 13436
= 571 275
imp 13438 92
all 13439
imp 13440 92
* 181 8
+ 13442 125
= 13443 1098
* 181 0
+ 13445 436
= 13446 1098
imp 13447 217
imp 13444 13448
imp 13441 13449
all 13450
= 7723 570
imp 13452 92
all 13453
imp 13454 92
+ 10351 140
= 13456 1085
+ 280 20
= 13458 1085
imp 13459 217
imp 13457 13460
imp 13455 13461
all 13462
all 13463
= 578 1093
= 581 1093
imp 13466 217
imp 13465 13467
imp 576 13468
all 13469
all 13470
all 13471
= 578 1080
= 581 1080
imp 13474 217
imp 13473 13475
imp 576 13476
all 13477
all 13478
all 13479
all 13480
spec 590 728 1217
spec 13481 0 13482
spec 13472 8 13483
spec 13464 125 13484
spec 13451 20 13485
spec 13437 140 13486
mp 186 13487 1217
mp 13414 13488 1217
mp 13408 13489 1217
mp 11802 13425 13490
= 7723 181
imp 13492 92
all 13493
imp 13494 92
* 9 436
+ 13496 140
= 13497 1110
+ 61 20
= 13499 1110
imp 13500 13421
imp 13498 13501
imp 13495 13502
= 5291 275
imp 13504 92
all 13505
imp 13506 92
+ 13442 436
= 13508 1098
+ 13445 125
= 13510 1098
imp 13511 217
imp 13509 13512
imp 13507 13513
all 13514
= 5298 570
imp 13516 92
all 13517
imp 13518 92
+ 10351 728
= 13520 1085
imp 13521 13460
imp 13519 13522
all 13523
all 13524
spec 13472 125 13483
spec 13525 8 13526
spec 13515 140 13527
spec 13503 20 13528
mp 13405 13529 1217
mp 13408 13530 1217
mp 13414 13531 1217
mp 7699 13491 13532
mp 13398 1217 13533
+ 13406 8
= 13407 13535
= 10565 45
imp 13537 13398
= 11194 16
imp 13539 2430
all 13540
spec 49 125 1217
spec 13541 8 13542
spec 13538 13406 13543
= 13497 0
= 13431 13499
refl 140
law 13547
subst 11081 140 20 13533 13548
refl 13413
law 13550
subst 13546 20 140 13549 13551
= 0 13431
subst 13553 13413 728 1217 13551
subst 3299 13413 13535 13552 13554
subst 13545 728 13535 13555 1217
mp 13536 13544 13556
mp 612 13534 13557
intro 13558
intro 13559
mp 13414 1217 1217
intro 13561
intro 13562
mp 13416 1217 13563
intro 13564
dne 13565
mp 13414 13560 13566
intro 13567
mp 186 1217 1217
intro 13569
intro 13570
mp 13416 1217 13571
intro 13572
dne 13573
mp 186 13568 13574
intro 13575
+ 10718 20
= 13577 1110
imp 13578 92
imp 2473 13579
imp 13580 92
subst 13581 436 206 1217 1217
mp 13417 13576 13582
intro 13583
mp 13408 1217 1217
intro 13585
intro 13586
mp 13410 1217 13587
intro 13588
dne 13589
mp 13408 13584 13590
intro 13591
mp 13405 1217 1217
intro 13593
intro 13594
mp 13410 1217 13595
intro 13596
dne 13597
mp 13405 13592 13598
intro 13599
+ 1347 140
= 13601 1110
imp 13602 92
imp 10693 13603
imp 13604 92
subst 13605 436 206 1217 1217
mp 13411 13600 13606
mp 13401 1217 13607
intro 13608
gen 13609
mp 13364 13397 13610
intro 13611
dne 13612
intro 13613
intro 13614
gen 13615
gen 13616
gen 13617
gen 13618
gen 13619
gen 13620
mp 624 13361 13621
intro 13622
* 572 20
+ 13624 140
s 13625
+ 13626 0
= 13627 13625
imp 13628 92
all 13629
imp 13630 92
spec 194 578 1217
* 572 8
+ 13633 125
+ 13634 0
= 13635 13625
imp 13636 92
all 13637
imp 13638 92
= 13627 13634
imp 13640 92
all 13641
imp 13642 92
* 5290 125
+ 13644 436
s 13645
+ 13646 0
+ 10611 140
= 13647 13648
imp 13649 92
all 13650
imp 13651 92
+ 13648 0
= 13653 8
imp 13654 92
all 13655
imp 13656 92
= 13647 8
imp 13658 92
all 13659
imp 13660 92
imp 13657 13661
imp 13652 13662
* 5297 140
+ 13664 728
s 13665
+ 13666 0
= 13667 20
imp 13668 92
all 13669
imp 13670 92
= 13667 8
imp 13672 92
all 13673
imp 13674 92
imp 121 13675
imp 13671 13676
all 13677
s 578
spec 138 13679 1217
spec 13678 581 13680
spec 13663 578 13681
+ 13624 572
+ 13683 0
= 13684 13634
imp 13685 92
all 13686
imp 13687 92
= 13627 13683
imp 13689 92
all 13690
imp 13691 92
+ 13644 5290
= 13647 13693
imp 13694 92
all 13695
imp 13696 92
+ 13693 0
= 13698 8
imp 13699 92
all 13700
imp 13701 92
imp 13702 13661
imp 13697 13703
+ 577 570
spec 13678 13705 13680
spec 13704 581 13706
+ 13624 570
+ 13708 0
= 13709 13683
imp 13710 92
all 13711
imp 13712 92
= 13627 13708
imp 13714 92
all 13715
imp 13716 92
+ 13644 572
= 13647 13718
imp 13719 92
all 13720
imp 13721 92
+ 13718 0
= 13723 8
imp 13724 92
all 13725
imp 13726 92
imp 13727 13661
imp 13722 13728
+ 577 275
spec 13678 13730 13680
spec 13729 13705 13731
= 13679 13730
= 13626 0
imp 13734 13661
spec 123 13679 1217
spec 13735 13730 13736
= 0 13708
addS 577 125
law 13739
refl 13730
law 13741
subst 13738 13730 13679 13740 13742
mp 13733 13737 13743
mp 13717 13732 13744
+ 13624 0
= 13746 13624
imp 13747 92
all 13748
imp 13749 92
+ 13644 0
= 13751 13644
imp 13752 92
all 13753
imp 13754 92
+ 13644 8
= 13723 13756
imp 13757 92
all 13758
imp 13759 92
imp 10693 13760
imp 13755 13761
+ 13664 0
= 13763 13664
imp 13764 92
all 13765
imp 13766 92
+ 13664 20
+ 13768 0
+ 13664 8
= 13769 13770
imp 13771 92
all 13772
imp 13773 92
imp 121 13774
imp 13767 13775
all 13776
* 5355 436
+ 13778 0
= 13779 125
imp 13780 92
all 13781
imp 13782 92
+ 13778 20
+ 13784 0
= 13785 148
imp 13786 92
all 13787
imp 13788 92
imp 121 13789
imp 13783 13790
all 13791
all 13792
spec 157 577 1217
spec 13793 577 13794
spec 13777 275 13795
spec 13762 570 13796
spec 110 577 1217
mp 13750 13797 13798
mp 576 13799 1217
mp 13713 13745 13800
mp 13692 13707 13801
+ 13633 0
= 13803 13634
imp 13804 92
all 13805
imp 13806 92
= 13684 13633
imp 13808 92
all 13809
imp 13810 92
= 13698 10611
imp 13812 92
all 13813
imp 13814 92
= 10612 8
imp 13816 92
all 13817
imp 13818 92
imp 13819 13702
imp 13815 13820
+ 13664 5297
+ 13822 0
= 13823 20
imp 13824 92
all 13825
imp 13826 92
= 13823 8
imp 13828 92
all 13829
imp 13830 92
imp 121 13831
imp 13827 13832
all 13833
spec 138 13705 1217
spec 13834 580 13835
spec 13821 581 13836
* 572 181
+ 13838 0
= 13839 13633
imp 13840 92
all 13841
imp 13842 92
= 13684 13838
imp 13844 92
all 13845
imp 13846 92
* 5290 275
= 13698 13848
imp 13849 92
all 13850
imp 13851 92
+ 13848 0
= 13853 8
imp 13854 92
all 13855
imp 13856 92
imp 13857 13702
imp 13852 13858
* 570 9
spec 13834 13860 13835
spec 13859 580 13861
= 13705 13860
= 13683 0
imp 13864 13702
spec 123 13705 1217
spec 13865 13860 13866
= 0 13838
mulS 570 8
law 13869
refl 13860
law 13871
subst 13868 13860 13705 13870 13872
mp 13863 13867 13873
mp 13847 13862 13874
= 7723 572
imp 13876 92
all 13877
imp 13878 92
= 5291 5290
imp 13880 92
all 13881
imp 13882 92
* 5290 8
= 13853 13884
imp 13885 92
all 13886
imp 13887 92
imp 2473 13888
imp 13883 13889
= 5298 5297
imp 13891 92
all 13892
imp 13893 92
* 5297 8
= 10625 13895
imp 13896 92
all 13897
imp 13898 92
imp 121 13899
imp 13894 13900
all 13901
+ 5355 0
= 13903 125
imp 13904 92
all 13905
imp 13906 92
* 5355 20
+ 13908 0
= 13909 161
imp 13910 92
all 13911
imp 13912 92
imp 121 13913
imp 13907 13914
all 13915
all 13916
spec 170 570 1217
spec 13917 570 13918
spec 13902 9 13919
spec 13890 0 13920
spec 110 570 1217
mp 13879 13921 13922
mp 199 13923 1217
mp 13843 13875 13924
mp 13811 13837 13925
= 581 581
spec 13805 20 1217
refl 581
law 13929
mp 13927 13928 13930
intro 13931
mp 13807 13926 13932
mp 13688 13802 13933
mp 13643 13682 13934
= 581 578
= 13634 0
imp 13937 13657
spec 123 581 1217
spec 13938 578 13939
= 0 13625
refl 578
law 13942
subst 13941 578 436 1217 13943
subst 13937 436 578 13944 1217
mp 13936 13940 13945
mp 13639 13935 13946
mp 13631 13632 13947
intro 13948
mp 199 13949 10652
intro 13950
dne 13951
intro 13952
intro 13953
intro 13954
gen 13955
gen 13956
gen 13957
gen 13958
gen 13959
gen 13960
mp 591 13623 13961
intro 13962
imp 5266 92
spec 223 0 1217
spec 222 8 13965
imp 134 92
imp 13967 2478
spec 219 8 1217
spec 13968 0 13969
mp 213 13970 1217
mp 217 13966 13971
spec 11764 0 11765
subst 5266 0 8 1217 5268
mp 117 13973 13974
mp 121 1217 13975
intro 13976
mp 13964 13972 13977
intro 13978
gen 13979
gen 13980
mp 569 13963 13981
intro 13982
= 298 140
imp 13984 92
imp 297 13985
imp 13986 92
imp 13987 92
all 13988
imp 13989 92
imp 13990 92
all 13991
imp 13992 92
imp 267 13993
spec 310 8 1217
spec 13994 0 13995
mp 267 13996 11697
imp 12984 92
imp 650 204
imp 611 92
all 14000
imp 14001 92
imp 656 14002
imp 14003 92
imp 13999 14004
imp 14005 92
imp 14006 92
all 14007
imp 14008 92
spec 14007 8 1217
imp 544 11048
imp 611 11080
all 14012
imp 13089 11108
all 14014
all 14015
spec 555 125 1217
spec 14016 20 14017
spec 14013 8 14018
spec 14011 0 14019
mp 302 14020 1217
mp 551 14010 14021
intro 14022
mp 14009 1217 14023
intro 14024
gen 14025
mp 304 1217 14026
intro 14027
dne 14028
mp 13998 1217 14029
intro 14030
gen 14031
mp 307 13997 14032
intro 14033
dne 14034
mp 564 1217 14035
intro 14036
imp 204 5106
* 8 1
+ 14039 0
= 14040 20
imp 14041 92
imp 347 14042
imp 14043 92
imp 14044 92
all 14045
imp 14046 92
imp 267 14047
imp 14048 92
imp 14038 14049
imp 14050 92
spec 562 1 1217
intro 5112
mp 14038 1217 14053
spec 10087 0 10088
mp 267 14055 1217
mp 4480 14056 11620
intro 14057
dne 14058
intro 14059
mp 14048 14054 14060
intro 14061
mp 14051 14052 14062
intro 14063
mp 564 1217 14064
intro 14065
mp 205 14037 14066
intro 14067
dne 14068
gen 14069
gen 14070
mp 566 13983 14071
intro 14072
spec 10087 20 10088
= 263 181
imp 14075 92
all 14076
imp 14077 92
imp 199 267
imp 14078 14079
spec 13382 206 13383
spec 14080 20 14081
spec 13386 0 13387
mp 115 14083 11692
mp 273 14082 14084
mp 297 14085 10901
mp 318 14074 14086
refl 20
law 14088
subst 313 20 1 1217 14089
mp 12674 14087 14090
intro 14091
dne 14092
intro 14093
mp 534 1217 14094
spec 545 0 1217
mp 302 14096 1217
intro 14097
intro 14098
mp 548 14095 14099
intro 14100
intro 14101
gen 14102
gen 14103
gen 14104
gen 14105
mp 556 14073 14106
intro 14107
+ 125 72
+ 1 73
= 14109 14110
imp 14111 92
all 14112
imp 14113 92
imp 14114 92
all 14115
imp 14116 92
spec 434 0 1217
spec 433 8 14118
+ 140 72
= 14120 14110
imp 14121 92
all 14122
imp 14123 92
imp 14124 92
all 14125
imp 14126 92
+ 140 73
= 14109 14128
imp 14129 92
all 14130
imp 14131 92
imp 14132 92
all 14133
imp 14134 92
+ 140 161
+ 436 319
= 14136 14137
imp 14138 92
all 14139
imp 14140 92
imp 14141 92
all 14142
imp 14143 92
+ 436 161
+ 20 319
= 14145 14146
imp 14147 92
all 14148
imp 14149 92
imp 14150 92
all 14151
imp 14152 92
= 14136 14146
imp 14154 92
all 14155
imp 14156 92
imp 14157 92
all 14158
imp 14159 92
imp 14153 14160
imp 14144 14161
+ 436 470
= 14163 482
imp 14164 92
all 14165
imp 14166 92
imp 14167 92
all 14168
imp 14169 92
= 14163 473
imp 14171 92
all 14172
imp 14173 92
imp 14174 92
all 14175
imp 14176 92
imp 480 14177
imp 14170 14178
all 14179
spec 468 0 1217
spec 467 8 14181
spec 14180 20 14182
spec 14162 1 14183
+ 125 73
= 14120 14185
imp 14186 92
all 14187
imp 14188 92
imp 14189 92
all 14190
imp 14191 92
= 420 14137
imp 14193 92
all 14194
imp 14195 92
imp 14196 92
all 14197
imp 14198 92
imp 14153 14199
spec 492 0 1217
spec 491 20 14201
spec 14200 8 14202
+ 436 1398
+ 20 932
= 14204 14205
imp 14206 92
all 14207
imp 14208 92
imp 14209 92
all 14210
imp 14211 92
imp 14212 14153
imp 11837 14213
= 319 728
imp 14215 92
all 14216
imp 14217 92
+ 125 1504
+ 20 1310
= 14219 14220
imp 14221 92
all 14222
imp 14223 92
imp 14224 92
all 14225
imp 14226 92
imp 14227 480
imp 14218 14228
all 14229
spec 502 0 1217
spec 501 125 14231
spec 14230 20 14232
spec 14214 8 14233
mp 516 1217 1217
intro 14235
intro 14236
mp 518 1217 14237
intro 14238
dne 14239
mp 375 1217 1217
intro 14241
intro 14242
mp 515 14240 14243
intro 14244
dne 14245
mp 375 14234 14246
mp 447 14247 1217
mp 14192 14203 14248
mp 14135 14184 14249
spec 505 0 1217
spec 504 20 14251
mp 371 1217 1217
intro 14253
intro 14254
mp 518 1217 14255
intro 14256
dne 14257
mp 371 14252 14258
mp 14127 14250 14259
mp 14117 14119 14260
mp 252 1217 14261
mp 375 1217 14246
imp 732 371
imp 510 14264
all 14265
imp 14266 92
imp 11837 14267
imp 14268 92
imp 14269 92
imp 873 14270
mp 14269 1217 1217
intro 14272
intro 14273
mp 14271 1217 14274
intro 14275
dne 14276
mp 14266 1217 1217
intro 14278
intro 14279
mp 14268 14277 14280
intro 14281
dne 14282
spec 14265 0 14283
+ 436 72
= 14285 14110
imp 14286 92
all 14287
imp 14288 92
imp 14289 92
all 14290
imp 14291 92
spec 433 125 14118
= 14285 14128
imp 14294 92
all 14295
imp 14296 92
imp 14297 92
all 14298
imp 14299 92
+ 728 161
= 14301 14137
imp 14302 92
all 14303
imp 14304 92
imp 14305 92
all 14306
imp 14307 92
= 14301 14146
imp 14309 92
all 14310
imp 14311 92
imp 14312 92
all 14313
imp 14314 92
imp 14153 14315
imp 14308 14316
+ 1110 470
= 14318 482
imp 14319 92
all 14320
imp 14321 92
imp 14322 92
all 14323
imp 14324 92
= 14318 473
imp 14326 92
all 14327
imp 14328 92
imp 14329 92
all 14330
imp 14331 92
imp 480 14332
imp 14325 14333
all 14334
spec 467 125 14181
spec 14335 20 14336
spec 14317 1 14337
+ 436 73
= 14120 14339
imp 14340 92
all 14341
imp 14342 92
imp 14343 92
all 14344
imp 14345 92
spec 14200 125 14202
= 12891 14220
imp 14348 92
all 14349
imp 14350 92
imp 14351 92
all 14352
imp 14353 92
imp 14354 14153
imp 11535 14355
+ 125 12911
+ 20 1482
= 14357 14358
imp 14359 92
all 14360
imp 14361 92
imp 14362 92
all 14363
imp 14364 92
imp 14365 480
imp 11468 14366
all 14367
spec 501 140 14231
spec 14368 20 14369
spec 14356 125 14370
mp 510 14371 1217
+ 140 932
= 14204 14373
imp 14374 92
all 14375
imp 14376 92
imp 14377 92
all 14378
imp 14379 92
+ 728 1504
= 14381 14220
imp 14382 92
all 14383
imp 14384 92
imp 14385 92
all 14386
imp 14387 92
+ 20 1504
+ 728 1310
= 14389 14390
imp 14391 92
all 14392
imp 14393 92
imp 14394 92
all 14395
imp 14396 92
imp 14388 14397
+ 20 12911
= 14399 12913
imp 14400 92
all 14401
imp 14402 92
imp 14403 92
all 14404
imp 14405 92
imp 14365 14406
all 14407
spec 492 140 1217
spec 14408 125 14409
spec 14398 20 14410
mp 14380 14411 1217
mp 12888 14372 14412
mp 14346 14347 14413
mp 14300 14338 14414
mp 371 14252 1217
mp 14127 14415 14416
mp 14292 14293 14417
mp 375 14284 14418
mp 510 14419 1217
intro 14420
intro 14421
gen 14422
mp 521 14263 14423
intro 14424
mp 524 14262 14425
intro 14426
intro 14427
intro 14428
gen 14429
gen 14430
gen 14431
gen 14432
mp 533 14108 14433
intro 14434
+ 1 472
= 471 14436
imp 14437 92
all 14438
imp 14439 92
imp 14440 92
all 14441
imp 14442 92
+ 20 13006
= 14444 421
imp 14445 92
all 14446
imp 14447 92
spec 14441 1 1217
+ 8 11707
= 14450 14110
spec 14446 0 1217
= 14444 0
+ 1 161
= 0 14454
= 14454 0
+ 1 1718
spec 6 1718 1217
= 14454 5
refl 14110
law 14460
subst 14459 73 1718 11989 14461
subst 14456 14457 1718 14458 14462
subst 14455 14110 1718 14463 14461
subst 11700 1718 14110 14464 11989
subst 613 73 14110 14465 11716
= 14444 28
refl 14450
law 14468
subst 14467 11707 1 11709 14469
subst 14453 4183 8 4185 14470
subst 14453 8 14110 14466 14471
mp 14451 14452 14472
intro 14473
mp 14448 14449 14474
intro 14475
mp 14443 1217 14476
intro 14477
gen 14478
mp 431 1217 14479
intro 14480
dne 14481
intro 14482
gen 14483
gen 14484
mp 506 14435 14485
intro 14486
+ 125 932
= 12880 14488
imp 14489 92
all 14490
imp 14491 92
imp 14492 92
all 14493
imp 14494 92
+ 140 1310
= 12891 14496
imp 14497 92
all 14498
imp 14499 92
imp 14500 92
all 14501
imp 14502 92
+ 728 12911
+ 436 1482
= 14504 14505
imp 14506 92
all 14507
imp 14508 92
imp 14509 92
all 14510
imp 14511 92
* 1110 539
+ 436 14513
= 14514 14496
imp 14515 92
all 14516
imp 14517 92
spec 14510 72 1217
* 728 72
+ 140 14520
* 728 73
+ 125 14522
= 14521 14523
spec 14516 73 1217
= 14514 0
* 1848 8
+ 140 14527
* 10207 20
+ 436 14529
= 14530 0
+ 436 1848
= 14532 0
= 12880 0
+ 125 10074
* 10207 8
+ 140 14536
= 14537 0
+ 1830 125
* 1110 161
+ 140 14540
= 0 14541
= 14541 0
+ 125 1830
spec 10566 1830 10567
= 14541 141
= 14540 0
* 728 1718
* 1110 894
= 14549 0
* 0 1848
* 8 10207
= 14552 62
spec 11217 20 11218
refl 14551
law 14555
subst 14553 1848 1796 14554 14556
* 1331 20
* 11176 0
* 8 1310
= 14559 14560
spec 88 728 1711
spec 14561 20 14562
* 932 20
* 1504 125
= 14565 10718
refl 14564
law 14567
subst 14566 932 1331 11219 14568
= 0 14565
* 12911 0
* 1098 62
= 14571 14572
all 14573
spec 89 728 1217
spec 14574 0 14575
spec 1870 20 14576
subst 14570 14564 14548 14577 14568
subst 14550 14564 14558 14569 14578
subst 14550 14558 14551 14563 14579
subst 14550 14551 1830 14557 14580
= 14540 1310
refl 14522
law 14583
subst 14582 73 1718 11989 14584
subst 14547 14548 1830 14581 14585
refl 14523
law 14587
subst 14546 14522 1830 14586 14588
subst 14543 14544 14539 14545 14589
subst 14542 14523 14539 14590 14588
= 14537 141
= 14536 0
* 1796 0
* 125 1110
* 14595 8
= 14596 0
* 20 1331
* 125 11176
= 14599 0
* 1718 728
spec 12457 728 12458
* 73 728
* 161 1110
= 14604 11216
refl 14603
law 14606
subst 14605 73 1718 11989 14607
= 0 14604
spec 1728 728 12466
subst 14609 14603 14598 14610 14607
subst 14600 14603 14601 14608 14611
subst 14600 14601 1830 14602 14612
* 20 932
* 125 1504
= 14615 319
refl 14614
law 14617
subst 14616 932 1331 11219 14618
* 14595 0
* 125 1310
= 14620 14621
spec 1961 728 1962
spec 14622 0 14623
subst 14597 14614 14598 14619 14624
subst 14597 14598 1830 14613 14625
= 14536 67
refl 10074
law 14628
subst 14627 1848 1796 14554 14629
subst 14593 14594 1830 14626 14630
refl 14535
law 14632
subst 14592 10074 1830 14631 14633
subst 14538 14544 14539 14545 14634
subst 14538 14539 14523 14591 14635
+ 140 67
= 12880 14637
= 0 10207
refl 1848
law 14640
subst 14639 1848 436 1217 14641
refl 440
law 14643
subst 14638 436 1848 14642 14644
subst 14534 14535 14523 14636 14645
subst 14533 440 14523 14646 1217
+ 436 1718
= 14530 14648
refl 14528
law 14650
subst 14649 1848 436 1217 14651
subst 14531 438 14523 14647 14652
+ 1797 140
= 0 14530
+ 140 1797
spec 11195 1797 11196
= 14530 5235
= 14529 0
* 1796 8
* 14595 20
= 14661 0
* 20 1605
* 125 11182
= 14664 0
* 887 728
= 11385 12471
spec 1729 20 1730
spec 14667 728 14668
* 72 728
* 539 1110
= 14671 11216
refl 14670
law 14673
subst 14672 72 887 10721 14674
= 0 14671
= 705 12412
spec 1961 8 1962
spec 14677 728 14678
subst 14676 14670 14663 14679 14674
subst 14665 14670 14666 14675 14680
subst 14665 14666 1797 14669 14681
* 20 1398
* 1110 20
* 125 14684
= 14685 319
spec 11217 8 11218
refl 14683
law 14688
subst 14686 1398 1605 14687 14689
spec 14622 8 14623
subst 14662 14683 14663 14690 14691
subst 14662 14663 1797 14682 14692
= 14529 1718
refl 14527
law 14695
subst 14694 1848 1796 14554 14696
subst 14659 14660 1797 14693 14697
subst 14658 14527 1797 14698 14651
subst 14531 14656 14654 14657 14699
subst 14655 14528 14654 14700 14651
= 14514 5235
= 14513 0
* 1110 752
= 14704 0
* 20 10207
= 14706 73
refl 1849
law 14708
subst 14707 1848 1796 14554 14709
* 1605 20
* 11182 0
* 20 1310
= 14712 14713
spec 1729 728 1730
spec 14714 20 14715
* 14684 125
= 14717 10718
refl 1862
law 14719
subst 14718 1398 1605 14687 14720
= 0 14717
* 14684 0
* 1110 73
= 14723 14724
spec 14574 8 14575
spec 14725 20 14726
subst 14722 1862 1843 14727 14720
subst 14705 1862 14711 14721 14728
subst 14705 14711 1849 14716 14729
subst 14705 1849 1797 14710 14730
= 14513 1310
refl 14520
law 14733
subst 14732 72 887 10721 14734
subst 14703 1843 1797 14731 14735
refl 14521
law 14737
subst 14702 14520 1797 14736 14738
subst 14526 14656 14654 14657 14739
subst 14526 14654 14528 14701 14740
subst 14526 14528 14523 14653 14741
mp 14524 14525 14742
intro 14743
mp 14518 14519 14744
intro 14745
mp 14512 1217 14746
intro 14747
gen 14748
mp 443 1217 14749
intro 14750
dne 14751
mp 14503 1217 14752
intro 14753
gen 14754
mp 446 1217 14755
intro 14756
dne 14757
mp 14495 1217 14758
intro 14759
gen 14760
mp 496 1217 14761
intro 14762
dne 14763
intro 14764
intro 14765
gen 14766
gen 14767
gen 14768
gen 14769
mp 503 14487 14770
intro 14771
spec 12886 0 1217
= 473 471
spec 12874 8 1217
+ 140 1345
= 0 14776
refl 471
law 14778
subst 14777 471 473 1217 14779
mp 14774 14775 14780
intro 14781
mp 12876 14773 14782
intro 14783
mp 12888 1217 14784
intro 14785
gen 14786
mp 476 1217 14787
intro 14788
dne 14789
mp 12879 1217 14790
intro 14791
gen 14792
mp 479 1217 14793
intro 14794
dne 14795
intro 14796
gen 14797
gen 14798
gen 14799
mp 493 14772 14800
intro 14801
= 14204 14488
imp 14803 92
all 14804
imp 14805 92
imp 14806 92
all 14807
imp 14808 92
= 14381 14496
imp 14810 92
all 14811
imp 14812 92
imp 14813 92
all 14814
imp 14815 92
+ 1110 12911
= 14817 14505
imp 14818 92
all 14819
imp 14820 92
imp 14821 92
all 14822
imp 14823 92
* 1085 8
+ 1098 14825
* 1085 0
+ 728 14827
= 14826 14828
imp 14829 92
all 14830
imp 14831 92
imp 14832 92
all 14833
imp 14834 92
* 1098 146
+ 1110 14836
= 14837 14505
imp 14838 92
all 14839
imp 14840 92
spec 14833 148 1217
* 1110 148
+ 728 14843
* 1110 28
+ 140 14845
= 14844 14846
spec 14839 28 1217
= 14837 0
+ 728 10207
+ 14850 1504
+ 1110 1256
* 1098 20
+ 14852 14853
= 14854 0
+ 436 14684
+ 14856 1504
+ 728 13240
+ 14858 14853
= 14859 0
+ 12891 14684
+ 728 14853
+ 14862 13240
= 14863 0
+ 14496 14684
+ 436 12911
+ 14866 13240
= 14867 0
+ 11182 140
+ 11216 14869
* 1098 148
+ 436 14871
= 0 14872
= 14872 0
+ 11216 11182
+ 140 14875
* 8 1098
* 125 1098
+ 14877 14878
+ 436 14879
= 14880 0
+ 140 11182
+ 11216 14882
+ 436 14878
+ 14877 14884
+ 14877 0
= 14885 14886
spec 11195 11182 11196
refl 14883
law 14889
subst 14887 14882 14869 14888 14890
+ 436 14886
+ 14877 5235
= 14892 14893
spec 11292 11216 11293
spec 14894 11182 14895
subst 14881 14883 14870 14891 14896
= 14872 5235
= 14871 0
* 1110 45
* 1098 8210
= 14901 0
+ 1310 14684
+ 12911 13240
= 14904 0
+ 11216 14684
+ 14877 13240
= 14907 14886
* 0 1098
= 1482 14909
spec 69 1110 1217
spec 14910 20 14911
refl 14906
law 14913
subst 14908 14684 11182 14912 14914
+ 0 13240
= 14904 14916
spec 14910 0 14911
refl 14903
law 14919
subst 14917 1310 11216 14918 14920
subst 14905 14906 14875 14915 14921
* 1098 11
+ 12911 1482
= 14923 14924
* 1085 11
+ 14825 14827
= 14926 14927
all 14928
spec 77 1110 1217
spec 14929 0 14930
spec 14925 20 14931
subst 14902 14903 14875 14922 14932
= 14871 1482
spec 10830 0 10831
refl 14845
law 14936
subst 14934 28 45 14935 14937
subst 14899 14900 14875 14933 14938
refl 14846
law 14940
subst 14898 14845 14875 14939 14941
subst 14874 14876 14870 14897 14942
subst 14873 14846 14870 14943 14941
+ 11216 140
+ 14945 11182
+ 14877 436
+ 14947 14878
= 14948 0
+ 14947 0
= 14950 14893
+ 11495 8
+ 14952 0
+ 11495 11
= 14953 14954
all 14955
spec 26 11216 1217
spec 14956 140 14957
spec 14951 11182 14958
subst 14949 14883 14870 14891 14959
+ 14945 14684
+ 14947 13240
= 14962 14950
refl 14961
law 14964
subst 14963 14684 11182 14912 14965
= 14867 14916
= 14866 0
+ 140 11216
spec 11195 11216 11196
= 14866 5235
refl 14496
law 14972
subst 14971 1310 11216 14918 14973
subst 14968 14969 14945 14970 14974
refl 14865
law 14976
subst 14967 14496 14945 14975 14977
subst 14868 14961 14946 14966 14978
subst 14868 14946 14870 14960 14979
subst 14868 14870 14846 14944 14980
= 14863 14916
refl 14861
law 14983
subst 14982 12891 14496 1217 14984
subst 14864 14865 14846 14981 14985
+ 11182 436
+ 11176 14987
= 0 14863
+ 11257 11182
+ 11265 728
+ 14991 14878
= 14992 0
+ 436 11182
+ 11176 14994
+ 728 14878
+ 11265 14996
= 14997 11267
+ 0 728
= 2446 14999
spec 18 436 1217
spec 15000 11182 15001
refl 14995
law 15003
subst 14998 14994 14987 15002 15004
+ 14991 0
+ 11265 2446
= 15006 15007
* 125 1085
+ 15009 8
+ 15010 0
+ 15009 11
= 15011 15012
all 15013
spec 26 11176 1217
spec 15014 436 15015
spec 15008 11182 15016
subst 14993 14995 14988 15005 15017
+ 11257 14684
+ 14991 13240
= 15020 15006
refl 15019
law 15022
subst 15021 14684 11182 14912 15023
= 14862 0
+ 436 11176
spec 15000 11176 15001
= 14862 2446
spec 14910 8 14911
refl 12891
law 15030
subst 15028 1504 11176 15029 15031
subst 15025 15026 11257 15027 15032
subst 14982 12891 11257 15033 14984
subst 14864 15019 14990 15024 15034
subst 14864 14990 14988 15018 15035
subst 14989 14861 14988 15036 14984
+ 14987 11176
+ 14878 728
+ 15039 11265
= 15040 0
+ 11182 11257
+ 14878 11267
+ 14878 0
+ 11265 15044
= 15043 15045
* 140 1085
+ 15047 11
+ 15047 0
+ 8 15049
= 15048 15050
all 15051
spec 37 11182 1217
spec 15052 11176 15053
spec 15046 436 15054
+ 11182 15026
+ 728 11265
+ 14878 15057
= 15058 15044
refl 15056
law 15060
subst 15059 15026 11257 15027 15061
+ 15039 0
+ 14878 2446
= 15063 15064
+ 15047 8
+ 15066 0
= 15067 15048
all 15068
spec 26 11182 1217
spec 15069 436 15070
spec 15065 11176 15071
subst 15041 15056 15042 15062 15072
subst 15041 15042 14988 15055 15073
+ 14987 1504
+ 15039 14853
= 15076 15063
refl 15075
law 15078
subst 15077 1504 11176 15029 15079
+ 0 14853
= 14859 15081
= 14858 0
= 14858 2446
refl 14856
law 15085
subst 15084 14684 11182 14912 15086
subst 15083 14994 14987 15002 15087
refl 14857
law 15089
subst 15082 14856 14987 15088 15090
subst 14860 15075 15038 15080 15091
subst 14860 15038 14988 15074 15092
subst 14860 14988 14861 15037 15093
subst 14860 14861 14846 14986 15094
= 14854 15081
refl 14851
law 15097
subst 15096 14850 14856 1217 15098
subst 14855 14857 14846 15095 15099
+ 14595 728
+ 11176 15101
= 0 14854
+ 15101 11176
* 140 1098
+ 15105 1110
+ 15106 11265
= 15107 0
+ 11176 728
+ 14595 15109
+ 15105 11267
+ 15105 0
+ 11265 15112
= 15111 15113
* 436 1085
+ 15115 11
+ 15115 0
+ 8 15117
= 15116 15118
all 15119
spec 37 14595 1217
spec 15120 11176 15121
spec 15114 728 15122
+ 728 11176
+ 14595 15124
+ 1110 11265
+ 15105 15126
= 15127 15112
spec 11243 11176 11244
refl 15125
law 15130
subst 15128 15124 15109 15129 15131
+ 15106 0
+ 15105 2451
= 15133 15134
+ 15115 8
+ 15136 0
= 15137 15116
all 15138
spec 26 14595 1217
spec 15139 728 15140
spec 15135 11176 15141
subst 15108 15125 15110 15132 15142
subst 15108 15110 15102 15123 15143
+ 15101 1504
+ 15106 14853
= 15146 15133
refl 15145
law 15148
subst 15147 1504 11176 15029 15149
= 14852 0
+ 728 14595
spec 11243 14595 11244
= 14852 2451
spec 14910 125 14911
refl 14850
law 15156
subst 15154 10207 14595 15155 15157
subst 15151 15152 15101 15153 15158
subst 15096 14850 15101 15159 15098
subst 14855 15145 15104 15150 15160
subst 14855 15104 15102 15144 15161
subst 15103 14851 15102 15162 15098
+ 11176 14595
+ 728 15164
+ 11265 15105
+ 1110 15166
= 15167 0
+ 11176 15152
+ 1110 15105
+ 11265 15170
= 15171 11267
refl 15169
law 15173
subst 15172 15152 15101 15153 15174
+ 1110 11267
+ 11265 2451
= 15176 15177
+ 1098 11
+ 1098 0
+ 8 15180
= 15179 15181
all 15182
spec 37 728 1217
spec 15183 11176 15184
spec 15178 14595 15185
subst 15168 15169 15102 15175 15186
= 14837 2451
= 14836 0
* 1110 8210
* 1098 1057
= 15191 0
+ 1504 10207
+ 14853 1256
= 15194 0
+ 11176 10207
+ 11265 1256
= 15197 11267
refl 15196
law 15199
subst 15198 10207 14595 15155 15200
+ 0 1256
= 15194 15202
refl 15193
law 15204
subst 15203 1504 11176 15029 15205
subst 15195 15196 15164 15201 15206
* 1098 28
+ 14853 1482
= 15208 15209
spec 14929 8 14930
spec 15210 125 15211
subst 15192 15193 15164 15207 15212
= 14836 1482
spec 10566 8 10567
refl 14843
law 15216
subst 15214 148 8210 15215 15217
subst 15189 15190 15164 15213 15218
refl 14844
law 15220
subst 15188 14843 15164 15219 15221
subst 14849 15165 15102 15187 15222
subst 14849 15102 14851 15163 15223
subst 14849 14851 14846 15100 15224
mp 14847 14848 15225
intro 15226
mp 14841 14842 15227
intro 15228
mp 14835 1217 15229
intro 15230
gen 15231
mp 14499 1217 15232
intro 15233
dne 15234
mp 14824 1217 15235
intro 15236
gen 15237
mp 14502 1217 15238
intro 15239
dne 15240
mp 14816 1217 15241
intro 15242
gen 15243
mp 443 1217 15244
intro 15245
dne 15246
mp 14809 1217 15247
intro 15248
gen 15249
mp 446 1217 15250
intro 15251
dne 15252
intro 15253
intro 15254
gen 15255
gen 15256
gen 15257
gen 15258
mp 469 14802 15259
intro 15260
+ 125 159
= 472 15262
imp 15263 92
all 15264
imp 15265 92
= 472 159
imp 15267 92
all 15268
imp 15269 92
= 439 1063
imp 15271 92
all 15272
imp 15273 92
imp 15274 11531
imp 11841 15275
= 932 21
imp 15277 92
all 15278
imp 15279 92
= 932 20
imp 15281 92
all 15282
imp 15283 92
imp 15280 15284
imp 11539 15285
all 15286
spec 418 125 1217
spec 15287 20 15288
spec 15276 161 15289
= 161 161
spec 15268 8 1217
refl 161
law 15293
mp 15291 15292 15294
intro 15295
mp 15270 15290 15296
= 319 420
spec 15264 0 1217
= 470 0
= 0 15262
refl 420
law 15302
subst 15301 420 421 1217 15303
+ 1 470
= 0 15305
= 15305 0
+ 1 10718
spec 6 10718 1217
= 15305 5
refl 421
law 15311
subst 15310 319 10718 12438 15312
subst 15307 15308 10718 15309 15313
subst 15306 421 10718 15314 15312
subst 15300 10718 421 15315 12438
subst 15300 421 420 15304 15316
mp 15298 15299 15317
intro 15318
mp 15266 15297 15319
mp 497 1217 15320
intro 15321
gen 15322
mp 424 1217 15323
intro 15324
dne 15325
mp 401 1217 15326
intro 15327
gen 15328
mp 427 1217 15329
intro 15330
dne 15331
intro 15332
gen 15333
gen 15334
mp 435 15261 15335
intro 15336
= 319 11366
imp 15338 92
all 15339
imp 15340 92
= 472 21
imp 15342 92
all 15343
imp 15344 92
imp 15345 11551
imp 12503 15346
= 439 21
imp 15348 92
all 15349
imp 15350 92
imp 15351 11841
imp 12164 15352
all 15353
spec 413 20 1217
spec 15354 0 15355
spec 15347 8 15356
mp 409 15357 1217
spec 10860 0 10861
subst 11551 11 16 15359 1217
mp 15341 15358 15360
intro 15361
intro 15362
gen 15363
gen 15364
gen 15365
mp 419 15337 15366
intro 15367
= 472 911
imp 15369 92
all 15370
+ 930 0
= 15372 140
imp 15373 92
all 15374
imp 15375 92
spec 105 140 1217
subst 11539 1 20 14090 15377
intro 15378
= 126 1
imp 15380 92
all 15381
imp 15382 92
spec 247 20 1217
+ 11170 0
= 15385 6184
imp 15386 92
all 15387
imp 15388 92
+ 1063 0
= 15390 4177
imp 15391 92
all 15392
imp 15393 92
= 141 1
imp 15395 92
all 15396
imp 15397 92
imp 15394 15398
+ 7715 0
= 15400 21
imp 15401 92
all 15402
imp 15403 92
imp 15404 11674
all 15405
spec 179 20 1217
spec 15406 1 15407
spec 15399 125 15408
= 15372 6184
imp 15410 92
all 15411
imp 15412 92
= 15385 930
imp 15414 92
all 15415
imp 15416 92
+ 140 436
+ 15418 0
= 15419 11155
imp 15420 92
all 15421
imp 15422 92
+ 11155 0
= 15424 8
imp 15425 92
all 15426
imp 15427 92
= 15419 8
imp 15429 92
all 15430
imp 15431 92
imp 15428 15432
imp 15423 15433
+ 11204 0
= 15435 20
imp 15436 92
all 15437
imp 15438 92
= 15435 8
imp 15440 92
all 15441
imp 15442 92
imp 121 15443
imp 15439 15444
all 15445
spec 138 11367 1217
spec 15446 911 15447
spec 15434 1062 15448
= 11367 911
= 11170 0
imp 15451 15432
spec 123 11367 1217
spec 15452 911 15453
= 0 930
spec 10566 20 10567
subst 15455 911 11367 15456 11374
mp 15450 15454 15457
mp 15417 15449 15458
= 141 6184
imp 15460 92
all 15461
imp 15462 92
= 15424 436
imp 15464 92
all 15465
imp 15466 92
imp 5239 15428
imp 15467 15468
+ 928 0
= 15470 20
imp 15471 92
all 15472
imp 15473 92
= 15470 8
imp 15475 92
all 15476
imp 15477 92
imp 121 15478
imp 15474 15479
all 15480
spec 138 911 1217
spec 15481 125 15482
spec 15469 1062 15483
mp 15376 15484 1217
= 125 1062
spec 5263 1062 5264
= 0 6184
refl 1062
law 15489
subst 15488 1062 125 3673 15490
mp 15486 15487 15491
mp 15463 15485 15492
mp 15413 15459 15493
mp 15389 15409 15494
mp 15383 15384 15495
mp 312 15379 15496
intro 15497
= 13179 140
imp 15499 92
all 15500
imp 15501 92
= 15372 437
imp 15503 92
all 15504
imp 15505 92
= 15424 1848
imp 15507 92
all 15508
imp 15509 92
+ 1848 0
= 15511 8
imp 15512 92
all 15513
imp 15514 92
imp 15515 15428
imp 15510 15516
spec 15481 472 15482
spec 15517 125 15518
= 911 472
imp 8868 15428
spec 123 911 1217
spec 15521 472 15522
= 0 437
refl 472
law 15525
subst 15524 472 911 1217 15526
mp 15520 15523 15527
mp 15506 15519 15528
= 11069 140
imp 15530 92
all 15531
imp 15532 92
= 13179 1345
imp 15534 92
all 15535
imp 15536 92
= 15511 2005
imp 15538 92
all 15539
imp 15540 92
+ 2005 0
= 15542 8
imp 15543 92
all 15544
imp 15545 92
imp 15546 15515
imp 15541 15547
+ 10207 0
= 15549 20
imp 15550 92
all 15551
imp 15552 92
= 15549 8
imp 15554 92
all 15555
imp 15556 92
imp 121 15557
imp 15553 15558
all 15559
spec 138 472 1217
spec 15560 470 15561
spec 15548 125 15562
= 5235 436
imp 15564 92
all 15565
imp 15566 92
= 2446 728
imp 15568 92
all 15569
imp 15570 92
= 15511 1398
imp 15572 92
all 15573
imp 15574 92
imp 121 15575
imp 15571 15576
= 2451 1110
imp 15578 92
all 15579
imp 15580 92
+ 14684 0
= 15582 1504
imp 15583 92
all 15584
imp 15585 92
imp 121 15586
imp 15581 15587
all 15588
= 15180 125
imp 15590 92
all 15591
imp 15592 92
+ 14853 0
= 15594 161
imp 15595 92
all 15596
imp 15597 92
imp 121 15598
imp 15593 15599
all 15600
all 15601
spec 170 140 1217
spec 15602 140 15603
spec 15589 0 15604
spec 15577 8 15605
spec 110 140 1217
mp 15567 15606 15607
mp 217 15608 13971
mp 15537 15563 15609
= 470 125
= 1345 0
imp 15612 15546
spec 123 470 1217
spec 15613 125 15614
mp 15611 15615 1217
mp 15533 15610 15616
mp 15502 15529 15617
mp 15376 15498 15618
mp 12507 1217 15619
intro 15620
= 932 140
imp 15622 92
all 15623
imp 15624 92
spec 15623 0 1217
= 12872 930
+ 0 1398
= 15628 10565
= 1398 140
imp 15629 15630
+ 0 14684
= 15632 16
= 14684 8
imp 15633 15634
all 15635
spec 49 439 1217
spec 15636 125 15637
spec 15631 140 15638
= 14204 0
+ 1345 439
+ 2005 1398
= 15642 0
* 436 28
* 728 148
= 15645 0
= 15645 932
refl 15644
law 15648
subst 15647 28 8 1217 15649
subst 15646 437 930 1217 15650
= 0 15645
* 728 126
+ 2005 932
= 15653 15654
* 1110 11
+ 1504 1310
= 15656 15657
all 15658
spec 77 436 1217
spec 15659 20 15660
spec 15655 0 15661
subst 15652 15644 15641 15662 15649
subst 15643 15644 930 15651 15663
= 14204 15628
= 0 2005
refl 1345
law 15667
subst 15666 1345 140 1217 15668
refl 12872
law 15670
subst 15665 140 1345 15669 15671
subst 15640 15641 930 15664 15672
mp 15627 15639 15673
mp 12504 15626 15674
intro 15675
mp 15625 1217 15676
intro 15677
gen 15678
mp 120 1217 15679
intro 15680
dne 15681
mp 12507 1217 15682
intro 15683
mp 213 15621 15684
intro 15685
dne 15686
mp 12507 1217 15687
intro 15688
gen 15689
mp 15371 1217 15690
intro 15691
dne 15692
mp 12503 1217 15693
intro 15694
gen 15695
mp 400 1217 15696
intro 15697
dne 15698
intro 15699
intro 15700
gen 15701
gen 15702
gen 15703
mp 414 15368 15704
intro 15705
mp 381 1217 1217
intro 15707
intro 15708
mp 383 1217 15709
intro 15710
dne 15711
mp 252 1217 1217
intro 15713
intro 15714
mp 380 15712 15715
intro 15716
dne 15717
mp 252 1217 15718
mp 383 1217 14255
intro 15720
dne 15721
mp 371 1217 15722
mp 880 1217 1217
intro 15724
intro 15725
mp 882 11408 15726
intro 15727
dne 15728
spec 879 0 15729
mp 375 15730 1217
mp 371 15731 1217
intro 15732
intro 15733
gen 15734
mp 387 15723 15735
intro 15736
mp 390 15719 15737
intro 15738
intro 15739
gen 15740
gen 15741
gen 15742
mp 397 15706 15743
intro 15744
+ 10863 0
= 15746 7792
imp 15747 92
all 15748
imp 15749 92
= 15390 21
imp 15751 92
all 15752
imp 15753 92
imp 15754 11756
all 15755
spec 179 8 1217
spec 15756 0 15757
spec 177 54 15758
= 182 7792
imp 15760 92
all 15761
imp 15762 92
= 15746 181
imp 15764 92
all 15765
imp 15766 92
+ 10564 0
= 15768 275
imp 15769 92
all 15770
imp 15771 92
= 15768 8
imp 15773 92
all 15774
imp 15775 92
imp 2473 15776
imp 15772 15777
+ 10569 0
= 15779 20
imp 15780 92
all 15781
imp 15782 92
= 15779 8
imp 15784 92
all 15785
imp 15786 92
imp 121 15787
imp 15783 15788
all 15789
spec 138 7792 1217
spec 15790 9 15791
spec 15778 7789 15792
= 7792 9
imp 10865 15776
spec 123 7792 1217
spec 15795 9 15796
= 0 181
refl 9
law 15799
subst 15798 9 3823 10876 15800
subst 10865 3823 9 15801 10862
mp 15794 15797 15802
mp 15767 15793 15803
= 10 7792
imp 15805 92
all 15806
imp 15807 92
imp 199 2473
imp 13429 15809
= 571 20
imp 15811 92
all 15812
imp 15813 92
imp 121 13377
imp 15814 15815
all 15816
spec 138 9 1217
spec 15817 206 15818
spec 15810 7789 15819
mp 186 15820 1217
= 206 7789
imp 7788 199
spec 123 206 1217
spec 15823 7789 15824
subst 7793 7789 263 7791 7805
subst 7788 263 7789 15826 7807
mp 15822 15825 15827
mp 15808 15821 15828
mp 15763 15804 15829
mp 15750 15759 15830
intro 15831
gen 15832
gen 15833
mp 367 15745 15834
intro 15835
imp 11016 92
imp 11061 92
all 15838
imp 15839 92
spec 15838 0 1217
imp 544 11061
imp 611 11094
all 15843
imp 13089 11121
all 15845
all 15846
spec 335 125 1217
spec 15847 20 15848
spec 15844 8 15849
spec 15842 0 15850
mp 302 15851 1217
mp 331 15841 15852
intro 15853
mp 15840 1217 15854
intro 15855
gen 15856
mp 304 1217 15857
intro 15858
dne 15859
mp 15837 1217 15860
intro 15861
gen 15862
mp 307 13997 15863
intro 15864
dne 15865
mp 362 1217 15866
intro 15867
= 8 8
imp 204 15869
+ 62 20
= 15871 20
imp 15872 92
all 15873
imp 15874 92
imp 15875 92
imp 199 15876
imp 15877 92
imp 267 15878
imp 15879 92
imp 15870 15880
imp 15881 92
spec 360 8 1217
intro 11600
mp 15870 1217 15884
mp 15879 15885 14060
intro 15886
mp 15882 15883 15887
intro 15888
mp 362 1217 15889
intro 15890
mp 205 15868 15891
intro 15892
dne 15893
gen 15894
gen 15895
mp 364 15836 15896
intro 15897
mp 314 1217 14094
mp 297 1217 10901
spec 322 8 1217
mp 299 15901 10893
intro 15902
mp 324 15900 15903
intro 15904
intro 15905
mp 328 15899 15906
intro 15907
intro 15908
gen 15909
gen 15910
gen 15911
gen 15912
mp 336 15898 15913
intro 15914
spec 268 0 1217
mp 267 15916 1217
imp 7871 92
all 15918
imp 15919 92
imp 7889 92
all 15921
imp 15922 92
subst 338 8 206 1217 11600
= 10 181
imp 15925 92
all 15926
imp 15927 92
+ 13445 8
= 15929 140
imp 15930 92
all 15931
imp 15932 92
imp 15933 92
imp 15928 15934
imp 15935 92
imp 15936 92
all 15937
spec 292 0 1217
spec 291 20 15939
+ 10351 0
= 15941 436
imp 15942 92
imp 12653 15943
imp 15944 92
imp 15945 92
all 15946
imp 15947 92
imp 15948 92
all 15949
imp 15950 92
= 10 572
imp 15952 92
all 15953
imp 15954 92
+ 577 0
= 15956 728
imp 15957 92
imp 15955 15958
imp 15959 92
imp 15960 92
all 15961
imp 15962 92
imp 15963 92
all 15964
imp 15965 92
spec 15964 0 1217
= 182 275
imp 15968 92
all 15969
imp 15970 92
imp 15971 15931
imp 15972 92
spec 15946 8 1217
mp 15971 1217 1217
mp 15930 15975 1217
intro 15976
mp 15973 15974 15977
intro 15978
mp 15948 15967 15979
intro 15980
mp 15966 1217 15981
intro 15982
gen 15983
mp 15932 1217 15984
intro 15985
dne 15986
intro 15987
mp 15933 1217 1217
intro 15989
intro 15990
mp 15935 1217 15991
intro 15992
dne 15993
mp 15933 15988 15994
intro 15995
mp 15928 1217 1217
intro 15997
intro 15998
mp 15935 1217 15999
intro 16000
dne 16001
mp 15928 15996 16002
intro 16003
mp 15936 16004 1217
mp 15951 1217 16005
intro 16006
gen 16007
mp 15938 15940 16008
intro 16009
dne 16010
subst 15923 206 8 15924 16011
mp 15920 1217 16012
intro 16013
gen 16014
mp 209 15917 16015
intro 16016
dne 16017
intro 16018
gen 16019
gen 16020
mp 311 15915 16021
intro 16022
= 281 181
imp 16024 92
all 16025
imp 16026 92
imp 16027 92
imp 279 16028
imp 16029 92
imp 16030 92
all 16031
imp 16032 92
imp 291 16033
all 16034
= 15929 1
imp 16036 92
all 16037
imp 16038 92
imp 16039 92
imp 15928 16040
imp 16041 92
imp 16042 92
all 16043
imp 16044 92
ind 291
+ 61 1
= 16047 1
imp 16048 92
all 16049
imp 16050 92
imp 16051 92
imp 273 16052
imp 16053 92
spec 16043 1 1217
spec 273 0 1217
mp 273 1217 16056
* 206 1
+ 16058 1
= 16059 1
spec 16049 1 1217
* 9 1
+ 16062 1
= 16063 0
mul0 206
law 16065
add0 16058
law 16067
subst 16064 16058 1 16066 16068
mp 16060 16061 16069
intro 16070
mp 16051 16057 16071
intro 16072
mp 16054 16055 16073
intro 16074
mp 16045 16046 16075
+ 580 8
= 16077 275
imp 16078 92
all 16079
imp 16080 92
imp 16081 92
imp 12653 16082
imp 16083 92
imp 16084 92
all 16085
imp 16086 92
mp 285 1217 1217
intro 16088
intro 16089
mp 287 1217 16090
intro 16091
dne 16092
* 572 0
+ 16094 8
= 16095 570
imp 16096 92
all 16097
imp 16098 92
imp 16099 92
imp 15955 16100
imp 16101 92
imp 16102 92
all 16103
imp 16104 92
= 9 275
imp 16106 92
s 181
+ 16108 0
= 16109 570
imp 16110 92
all 16111
imp 16112 92
+ 580 181
= 16114 275
imp 16115 92
all 16116
imp 16117 92
imp 16118 92
imp 16113 16119
imp 16120 92
spec 16103 9 1217
= 182 570
imp 16123 92
all 16124
imp 16125 92
imp 2968 92
s 275
+ 16128 0
= 16129 8
imp 16130 92
all 16131
imp 16132 92
imp 16127 16133
imp 2473 16134
spec 223 9 1217
spec 16135 275 16136
mp 16126 16137 1217
mp 16107 16138 1217
mp 16113 1217 16139
+ 280 9
= 16141 181
spec 16116 0 1217
+ 577 181
= 16144 0
s 281
+ 577 20
s 16147
= 16148 206
refl 16146
law 16150
subst 16149 281 20 1217 16151
addS 280 8
law 16153
subst 16145 16146 181 16152 16154
mp 16142 16143 16155
intro 16156
mp 16118 16140 16157
intro 16158
mp 16121 16122 16159
intro 16160
mp 16105 1217 16161
intro 16162
+ 580 1
= 16164 275
imp 16165 92
all 16166
imp 16167 92
imp 16168 92
imp 13373 16169
imp 16170 92
spec 16103 1 1217
spec 273 125 1217
mp 13373 1217 16173
* 275 206
+ 16175 1
= 16176 181
spec 16166 206 1217
+ 13860 1
= 16179 0
+ 280 275
= 13705 0
+ 67 0
+ 67 181
= 16183 16184
= 0 570
subst 15798 9 275 1217 15800
subst 16186 275 9 16187 10742
+ 61 9
refl 16189
law 16190
subst 16185 9 275 16188 16191
subst 16182 16141 181 16155 16192
mulS 275 0
law 16194
add0 16175
law 16196
subst 16180 16175 16181 16195 16197
subst 16180 16181 181 16193 16198
mp 16177 16178 16199
intro 16200
mp 16168 16174 16201
intro 16202
mp 16171 16172 16203
intro 16204
mp 16105 1217 16205
intro 16206
mp 16107 16163 16207
intro 16208
dne 16209
mp 16105 1217 16210
intro 16211
gen 16212
mp 284 16093 16213
intro 16214
dne 16215
intro 16216
mp 279 1217 1217
intro 16218
intro 16219
mp 287 1217 16220
intro 16221
dne 16222
mp 279 16217 16223
mp 16087 1217 16224
intro 16225
gen 16226
mp 290 1217 16227
intro 16228
dne 16229
intro 16230
gen 16231
mp 16035 16076 16232
gen 16233
mp 293 16023 16234
intro 16235
gen 14084
mp 274 16236 16237
intro 16238
spec 211 0 1217
mp 205 16240 14058
intro 16241
gen 16242
mp 269 16239 16243
intro 16244
mp 105 1217 12291
spec 95 0 1217
mp 95 1217 16247
intro 1217
intro 16249
gen 16250
mp 255 16248 16251
intro 16252
mp 258 16246 16253
intro 16254
gen 16255
mp 262 16245 16256
intro 16257
spec 227 0 1217
spec 226 1 16259
mp 246 16260 1217
mp 115 16261 11692
intro 16262
gen 16263
mp 248 16258 16264
intro 16265
imp 130 92
= 234 233
= 233 12318
imp 16269 12707
imp 5249 16270
= 12318 234
imp 16272 612
imp 11756 16273
all 16274
spec 239 8 1217
spec 16275 20 16276
spec 16271 0 16277
imp 5234 92
imp 16279 2358
spec 219 20 1217
spec 16280 8 16281
mp 16267 16282 1217
mp 690 16278 16283
= 0 7876
refl 233
law 16286
subst 16285 233 234 1217 16287
mp 16268 16284 16288
subst 338 8 20 16289 11600
mp 40 1217 16290
intro 16291
= 12318 233
= 125 20
imp 16293 16294
imp 145 16295
* 140 206
= 16297 234
imp 16298 2417
imp 11674 16299
all 16300
spec 239 20 1217
spec 16301 8 16302
spec 16296 0 16303
mp 130 16304 1217
mp 235 16305 1217
mp 40 1217 16306
intro 16307
mp 16267 16292 16308
intro 16309
dne 16310
intro 16311
gen 16312
gen 16313
gen 16314
mp 243 16266 16315
intro 16316
= 7850 1
= 140 141
= 0 6202
refl 1058
law 16321
subst 16320 1058 125 3687 16322
subst 16319 1 0 11620 16323
subst 3567 126 20 1217 16324
intro 16325
= 16183 1
= 10726 1
imp 16328 204
spec 231 67 1217
spec 16329 0 16330
+ 887 8
= 16332 0
* 8 181
= 0 16334
mulS 0 8
law 16336
refl 7850
law 16338
subst 16335 7850 16183 16337 16339
subst 16333 7850 1 1217 16340
mp 16327 16331 16341
mp 204 16326 16342
intro 16343
+ 7876 7850
+ 7876 1
= 16345 16346
+ 0 16334
= 16348 2
= 16334 1
imp 16349 16350
* 20 275
+ 0 16352
= 16353 16
= 16352 8
imp 16354 16355
all 16356
spec 49 7850 1217
spec 16357 1 16358
spec 16351 7876 16359
* 140 181
+ 16361 16334
= 16362 0
* 126 9
* 1063 181
= 16365 0
+ 16361 1
= 0 16367
add0 7876
law 16369
refl 16346
law 16371
subst 16368 16346 7876 16370 16372
= 0 16361
refl 7876
law 16375
subst 16374 7876 968 1217 16376
subst 10825 7876 16346 16373 16377
* 0 181
= 16365 16379
refl 16364
law 16381
subst 16380 126 20 1217 16382
subst 16366 968 16346 16378 16383
+ 894 125
+ 67 16385
+ 0 16386
= 0 16365
* 2542 3823
* 2493 3824
= 16390 0
+ 0 67
+ 16392 16385
+ 8 887
+ 16394 0
+ 8 10726
= 16395 16396
spec 26 0 1217
spec 25 67 16398
spec 16397 16385 16399
* 0 3823
* 125 3823
+ 16401 16402
* 8 3824
* 140 3824
+ 16404 16405
= 16406 0
+ 16392 16402
+ 16394 16405
= 16409 16395
= 16405 0
+ 125 894
spec 10566 894 10567
+ 10099 161
+ 10058 159
= 16415 0
+ 125 161
+ 140 159
= 16418 141
refl 16417
law 16420
subst 16419 161 894 10395 16421
= 16415 10545
refl 16414
law 16424
subst 16423 10099 125 10101 16425
subst 16416 16417 16412 16422 16426
* 140 263
+ 10058 472
= 16428 16429
* 436 11
+ 437 439
= 16431 16432
all 16433
spec 77 125 1217
spec 16434 54 16435
spec 16430 8 16436
subst 16411 16414 16412 16427 16437
subst 16411 16412 16385 16413 16438
refl 16408
law 16440
subst 16410 16402 16385 16439 16441
+ 0 16405
= 16406 16443
= 16404 0
+ 55 67
+ 2185 887
= 16447 10715
spec 56 0 1217
refl 16446
law 16450
subst 16448 55 0 16449 16451
* 8 263
+ 2185 62
= 16453 16454
spec 77 0 1217
spec 76 54 16456
spec 16455 8 16457
subst 16445 16446 16392 16452 16458
refl 16403
law 16460
subst 16444 16401 16392 16459 16461
subst 16407 16408 16393 16442 16462
* 2493 0
+ 62 472
= 16464 16465
spec 83 0 1217
spec 82 125 16467
spec 16466 3823 16468
subst 16391 16403 16393 16463 16469
subst 16391 16393 16387 16400 16470
* 2542 9
* 2493 181
= 16473 16464
refl 16472
law 16475
subst 16474 9 3823 10876 16476
spec 10566 0 10567
subst 16380 126 2542 16478 16382
subst 16366 16472 16389 16477 16479
subst 16366 16389 16387 16471 16480
subst 16388 16364 16387 16481 16382
+ 16385 16392
+ 747 140
+ 16484 16394
= 16485 0
+ 67 125
+ 0 16487
+ 894 16488
+ 887 140
+ 8 16490
+ 747 16491
= 16492 0
+ 894 16487
+ 0 16494
+ 747 16490
+ 8 16496
= 16497 11
+ 747 10726
+ 887 10389
= 16499 16500
+ 1324 11
+ 1324 0
+ 8 16503
= 16502 16504
all 16505
spec 37 894 1217
spec 16506 67 16507
spec 16501 125 16508
refl 16495
law 16510
subst 16498 16494 16386 16509 16511
+ 747 11
+ 8 10389
= 16513 16514
spec 16506 0 16507
spec 16515 16487 16516
subst 16493 16495 16387 16512 16517
+ 125 16392
+ 894 16519
+ 140 16394
+ 747 16521
= 16522 10389
= 16521 0
+ 125 67
+ 0 16525
+ 140 887
+ 8 16527
= 16528 11
spec 10566 67 10567
refl 16526
law 16531
subst 16529 16525 16487 16530 16532
+ 140 11
+ 8 141
= 16534 16535
+ 436 11
+ 8 5235
= 16537 16538
all 16539
spec 37 125 1217
spec 16540 0 16541
spec 16536 67 16542
subst 16524 16526 16488 16533 16543
refl 16520
law 16545
subst 16523 16519 16488 16544 16546
+ 16484 0
+ 747 141
= 16548 16549
+ 1324 8
+ 16551 0
= 16552 16502
all 16553
spec 26 894 1217
spec 16554 125 16555
spec 16550 16392 16556
subst 16486 16520 16489 16547 16557
subst 16486 16489 16387 16518 16558
+ 16385 7850
+ 16484 16334
= 16561 16548
= 16334 0
= 16334 62
subst 16564 9 3823 10876 16339
subst 16563 16401 16392 16459 16565
refl 16560
law 16567
subst 16562 7850 16392 16566 16568
= 16362 16348
= 16361 0
= 16361 472
subst 16572 9 3823 10876 16376
subst 16571 16402 16385 16439 16573
refl 16345
law 16575
subst 16570 7876 16385 16574 16576
subst 16363 16560 16483 16569 16577
subst 16363 16483 16387 16559 16578
subst 16363 16387 16364 16482 16579
subst 16363 16364 16346 16384 16580
mp 16347 16360 16581
mp 16318 16344 16582
mp 16294 1217 16583
intro 16584
gen 16585
mp 129 1217 16586
intro 16587
dne 16588
intro 16589
intro 16590
gen 16591
gen 16592
gen 16593
mp 240 16317 16594
intro 16595
+ 8 206
= 16597 1
= 206 1
imp 16598 16599
imp 230 16600
all 16601
= 2 1
imp 16603 5106
ind 230
mp 16604 16605 14053
= 12 1
nz 11
law 16608
s 21
= 16610 0
+ 20 9
= 0 16612
addS 8 0
law 16614
refl 16597
law 16616
subst 16613 16597 12 16615 16617
subst 16611 16597 1 1217 16618
mp 16607 16609 16619
intro 16620
dne 16621
intro 16622
intro 16623
gen 16624
mp 16602 16606 16625
gen 16626
mp 232 16596 16627
intro 16628
= 182 20
imp 16630 92
all 16631
imp 16632 92
spec 194 8 1217
spec 15817 0 15818
spec 12663 8 16635
imp 614 2473
imp 134 16637
spec 223 8 1217
spec 16638 0 16639
mp 121 16640 1217
mp 200 16641 1217
mp 199 16636 16642
mp 217 16643 1217
mp 16633 16634 16644
intro 16645
dne 16646
intro 16647
intro 16648
gen 16649
gen 16650
mp 228 16629 16651
intro 16652
mp 205 16240 1217
spec 953 0 1217
+ 570 8
= 16656 0
= 0 146
refl 148
law 16659
subst 16658 148 20 1217 16660
subst 313 20 148 16661 14089
= 16656 141
+ 54 2542
+ 125 206
+ 140 9
= 0 16666
= 16666 0
+ 125 263
+ 140 3823
= 16670 0
+ 54 126
+ 54 1063
= 16673 263
refl 16672
law 16675
subst 16674 126 2542 16478 16676
+ 140 263
+ 54 141
= 16678 16679
spec 16540 54 16541
spec 16680 0 16681
subst 16671 16672 16664 16677 16682
= 16666 141
refl 16665
law 16685
subst 16684 206 263 7807 16686
subst 16668 16669 16664 16683 16687
subst 16667 16665 16664 16688 16686
+ 4063 0
+ 10533 8
= 16691 0
+ 10533 0
= 16693 16679
+ 54 11
= 7931 16695
all 16696
spec 26 54 1217
spec 16697 125 16698
spec 16694 0 16699
subst 16692 16672 16664 16677 16700
= 16656 16
refl 592
law 16703
subst 16702 275 4063 10583 16704
subst 16657 16690 16664 16701 16705
subst 16657 16664 16665 16689 16706
subst 16663 206 8 15924 16707
subst 16657 148 20 16662 16708
mp 1042 16655 16709
intro 16710
mp 955 1217 16711
intro 16712
gen 16713
mp 209 16654 16714
intro 16715
dne 16716
mp 1045 1217 16717
intro 16718
= 125 126
= 0 1058
refl 6141
law 16722
subst 16721 6141 20 6143 16723
subst 16720 1 0 11620 16724
subst 4093 28 8 1217 16725
mp 40 1217 16726
intro 16727
dne 16728
mp 1045 1217 16729
intro 16730
mp 205 16719 16731
intro 16732
dne 16733
mp 1045 1217 16734
intro 16735
gen 16736
mp 120 1217 16737
intro 16738
dne 16739
intro 16740
intro 16741
gen 16742
gen 16743
mp 224 16653 16744
intro 16745
= 11 181
imp 16747 92
all 16748
imp 16749 92
imp 978 16750
all 16751
imp 219 16752
all 16753
imp 115 92
imp 16755 246
all 16756
ind 219
mp 115 1217 11692
intro 16759
dne 16760
intro 16761
gen 16762
mp 16757 16758 16763
= 11 570
imp 16765 92
all 16766
imp 16767 92
spec 188 0 1217
spec 187 20 16769
spec 16280 0 1217
imp 5234 13405
spec 188 20 1217
spec 16772 0 16773
mp 134 16774 1217
subst 13377 206 8 15924 16775
mp 1045 1217 16776
intro 16777
mp 13967 16771 16778
mp 2478 16770 16779
subst 16768 206 8 15924 16780
mp 12573 1217 16781
intro 16782
gen 16783
mp 209 16654 16784
intro 16785
dne 16786
mp 16750 1217 16787
intro 16788
= 11 275
imp 16790 92
all 16791
imp 16792 92
spec 115 9 1217
subst 16793 1 0 11620 16794
mp 16750 1217 16795
intro 16796
mp 205 16789 16797
intro 16798
dne 16799
intro 16800
gen 16801
intro 16802
gen 16803
mp 16754 16764 16804
mp 220 16746 16805
intro 16806
imp 16599 92
= 9 206
imp 16809 92
all 16810
imp 16811 92
imp 16808 16812
imp 211 16813
all 16814
imp 5106 92
= 1 206
imp 16817 92
all 16818
imp 16819 92
imp 16816 16820
ind 211
mp 5106 1217 5112
intro 16823
dne 16824
intro 16825
mp 16821 16822 16826
= 206 206
spec 16810 0 1217
mp 16828 16829 7809
intro 16830
intro 16831
intro 16832
gen 16833
mp 16815 16827 16834
mp 212 16807 16835
intro 16836
mp 199 16636 1217
spec 123 0 1217
spec 122 8 16839
subst 338 8 0 1217 11600
mp 5266 16840 16841
mp 217 16838 16842
mp 16633 16634 16843
intro 16844
intro 16845
gen 16846
gen 16847
mp 203 16837 16848
intro 16849
nz 0
law 16851
= 16597 4183
+ 0 9
= 16854 2
= 9 1
imp 16855 16856
+ 0 181
= 16858 16
imp 16859 8495
all 16860
spec 49 206 1217
spec 16861 1 16862
spec 16857 8 16863
= 16612 0
+ 181 8
= 16866 0
= 0 6141
refl 4183
law 16869
subst 16868 4183 8 4185 16870
subst 16867 8 4183 16871 1217
+ 54 16
= 0 16866
+ 3824 8
= 16875 0
+ 54 21
= 16877 263
refl 16695
law 16879
subst 16878 11 16 15359 16880
+ 54 28
= 7946 16882
spec 16697 8 16698
spec 16883 0 16884
subst 16876 16695 16873 16881 16885
= 16866 16
refl 10
law 16888
subst 16887 9 3823 10876 16889
subst 16867 7931 16873 16886 16890
subst 16874 10 16873 16891 16889
+ 8 263
+ 20 3823
= 16894 0
+ 20 263
= 16896 16882
+ 125 11
+ 8 126
= 16898 16899
all 16900
spec 37 8 1217
spec 16901 54 16902
spec 16897 0 16903
subst 16895 16695 16873 16881 16904
= 16612 28
subst 16906 206 263 7807 16617
subst 16865 16893 16873 16905 16907
subst 16865 16873 10 16892 16908
subst 16865 10 4183 16872 16909
mp 16853 16864 16910
mp 16599 16852 16911
mp 92 1217 16912
intro 16913
gen 16914
mp 192 1217 16915
intro 16916
dne 16917
intro 16918
gen 16919
mp 195 16850 16920
intro 16921
spec 13427 0 1217
= 10955 206
= 0 148
refl 28
law 16926
subst 16925 28 8 1217 16927
subst 338 8 28 16928 11600
= 10955 0
+ 54 45
s 28
= 0 10956
= 10956 0
+ 45 54
+ 8210 54
= 16936 0
+ 0 3824
= 16893 16695
spec 37 0 1217
spec 36 54 16940
spec 16939 20 16941
+ 0 10863
+ 8 10564
= 16944 11
spec 10830 54 10831
refl 16943
law 16947
subst 16945 10863 3824 16946 16948
+ 8210 0
= 16950 16899
spec 25 20 16398
spec 16951 54 16952
subst 16937 16943 16938 16949 16953
subst 16937 16938 16931 16942 16954
s 45
= 0 16936
+ 45 1
s 16958
+ 8210 1
s 16960
= 16961 206
add0 45
law 16963
refl 16959
law 16965
subst 16962 16958 45 16964 16966
addS 45 1
law 16968
subst 16937 16959 16956 16967 16969
refl 16935
law 16971
subst 16957 16935 16956 16970 16972
= 10956 206
refl 16932
law 16975
subst 16974 28 45 14935 16976
subst 16934 16956 16935 16973 16977
subst 16934 16935 16931 16955 16978
subst 16933 16932 16931 16979 16976
+ 4063 8
= 16981 0
+ 54 148
= 16983 263
refl 16882
law 16985
subst 16984 28 45 14935 16986
= 16690 16672
spec 16697 20 16698
spec 16988 0 16989
subst 16982 16882 16931 16987 16990
= 10955 16
= 0 10564
= 10564 0
= 7957 206
refl 7940
law 16996
subst 16995 6141 20 6143 16997
addS 20 1
law 16999
subst 16994 7940 181 16998 17000
refl 10863
law 17002
subst 16993 10863 181 17001 17003
subst 2974 10863 3824 16946 17004
refl 182
law 17006
subst 16992 181 3824 17005 17007
subst 16930 7946 16931 16991 17008
subst 16930 16931 16932 16980 17009
subst 16924 28 8 16929 17010
mp 183 16923 17011
intro 17012
mp 13429 1217 17013
intro 17014
gen 17015
mp 120 1217 17016
intro 17017
dne 17018
intro 17019
gen 17020
gen 17021
mp 189 16922 17022
intro 17023
spec 143 0 1217
+ 126 8
= 17026 21
= 15390 126
= 1063 125
imp 17028 17029
+ 7556 0
= 17031 11
= 7556 8
imp 17032 17033
all 17034
spec 43 126 1217
spec 17035 20 17036
spec 17030 8 17037
+ 1063 20
= 17039 0
+ 0 8210
+ 146 8
= 0 17042
= 17042 0
+ 1057 8
= 17045 0
+ 8 2542
spec 16901 0 16902
spec 35 125 17048
+ 20 1063
= 17050 28
refl 16899
law 17052
subst 17051 126 2542 16478 17053
+ 1057 0
+ 20 141
= 17055 17056
= 172 16898
all 17058
spec 26 8 1217
spec 17059 125 17060
spec 17057 0 17061
subst 17046 16899 17047 17054 17062
subst 17046 17047 17041 17049 17063
= 17042 16
refl 172
law 17066
subst 17065 148 8210 15215 17067
subst 17044 16950 17041 17064 17068
subst 17043 172 17041 17069 17067
+ 2542 8
+ 2493 20
= 17072 0
+ 0 148
+ 8 146
= 17075 11
refl 17074
law 17077
subst 17076 148 8210 15215 17078
= 5181 16535
spec 25 125 16398
spec 17080 8 17081
subst 17073 17074 17041 17079 17082
= 17039 45
refl 17026
law 17085
subst 17084 126 2542 16478 17086
subst 17040 17071 17041 17083 17087
subst 17040 17041 172 17070 17088
subst 17040 172 21 1217 17089
mp 17027 17038 17090
mp 127 17025 17091
intro 17092
mp 145 1217 17093
intro 17094
gen 17095
mp 175 1217 17096
intro 17097
dne 17098
intro 17099
gen 17100
gen 17101
gen 17102
mp 180 17024 17103
intro 17104
= 10473 159
imp 17106 92
all 17107
imp 17108 92
= 10485 1153
imp 17110 92
all 17111
imp 17112 92
+ 894 472
+ 1153 17114
= 17115 159
spec 17111 17114 1217
+ 747 67
+ 1329 17118
= 17119 10718
= 0 8202
refl 7715
law 17122
subst 17121 7715 140 1217 17123
subst 11081 140 7715 17124 13548
* 8202 8
+ 747 17126
+ 1329 17127
* 8202 0
= 17128 17129
= 0 1063
refl 126
law 17132
subst 17131 126 20 1217 17133
subst 313 20 126 17134 14089
= 17128 0
+ 894 1324
+ 1347 17137
+ 67 17138
* 7715 126
* 8202 1063
= 0 17141
= 17141 0
* 8188 2542
+ 20 728
* 17145 2493
= 17146 0
+ 67 894
+ 1347 1324
+ 17148 17149
+ 887 747
+ 1605 1327
+ 17151 17152
= 17153 0
+ 894 17149
+ 67 17155
+ 747 17152
+ 887 17157
= 17158 10726
+ 747 11214
+ 1605 10389
= 17160 17161
spec 16506 1347 16507
spec 17162 1324 17163
refl 17156
law 17165
subst 17159 17155 17138 17164 17166
+ 17151 0
= 17168 16500
+ 752 8
+ 17170 0
+ 752 11
= 17171 17172
all 17173
spec 26 67 1217
spec 17174 894 17175
spec 17169 17149 17176
subst 17154 17156 17139 17167 17177
* 8 2542
* 436 2542
+ 17179 17180
* 20 2493
* 728 2493
+ 17182 17183
= 17184 0
+ 17148 17180
+ 17151 17183
= 17187 17168
= 17183 0
+ 439 1153
+ 1398 1329
= 17191 0
+ 1347 1153
+ 1605 1329
= 17194 11214
refl 17193
law 17196
subst 17195 1153 1324 1334 17197
+ 0 1329
= 17191 17199
refl 17190
law 17201
subst 17200 439 1347 1608 17202
subst 17192 17193 17149 17198 17203
* 728 11
+ 1398 932
= 17205 17206
spec 15659 0 15660
spec 17207 125 17208
subst 17189 17190 17149 17204 17209
refl 17186
law 17211
subst 17188 17180 17149 17210 17212
+ 0 17183
= 17184 17214
= 17182 0
+ 62 894
+ 72 747
= 17218 10390
refl 17217
law 17220
subst 17219 62 67 1721 17221
* 125 11
+ 161 319
= 17223 17224
all 17225
spec 77 8 1217
spec 17226 0 17227
spec 75 125 17228
subst 17216 17217 17148 17222 17229
refl 17181
law 17231
subst 17215 17179 17148 17230 17232
subst 17185 17186 17150 17213 17233
* 17145 0
+ 73 932
= 17235 17236
* 148 0
+ 319 62
= 17238 17239
all 17240
spec 83 8 1217
spec 17241 436 17242
spec 17237 2542 17243
subst 17147 17181 17150 17234 17244
subst 17147 17150 17139 17178 17245
* 8188 126
* 17145 1063
= 17248 17235
refl 17247
law 17250
subst 17249 126 2542 16478 17251
* 0 1063
= 17141 17253
spec 15000 8 15001
refl 17140
law 17256
subst 17254 7715 8188 17255 17257
subst 17143 17247 17144 17252 17258
subst 17143 17144 17139 17246 17259
subst 17142 17140 17139 17260 17257
+ 1347 894
+ 67 17262
+ 1324 17263
+ 1605 747
+ 887 17265
+ 1327 17266
= 17267 0
+ 1324 17262
+ 67 17269
+ 1327 17265
+ 887 17271
= 17272 10726
= 17271 0
+ 1324 894
+ 1347 17275
+ 1327 747
+ 1605 17277
= 17278 11214
+ 1327 0
+ 0 1327
= 17280 17281
spec 18 1324 1217
spec 17282 894 17283
refl 17276
law 17285
subst 17279 17275 17137 17284 17286
+ 1327 11214
+ 1605 17280
= 17288 17289
+ 12179 11
+ 12179 0
+ 8 17292
= 17291 17293
all 17294
spec 37 1324 1217
spec 17295 1347 17296
spec 17290 894 17297
subst 17274 17276 17138 17287 17298
refl 17270
law 17300
subst 17273 17269 17138 17299 17301
+ 1327 10726
+ 887 17280
= 17303 17304
spec 17295 67 17296
spec 17305 17262 17306
subst 17268 17270 17139 17302 17307
* 7715 0
+ 894 17309
+ 1324 17310
+ 1327 17127
= 17312 17280
= 17127 0
+ 67 1347
+ 894 17315
+ 887 1605
+ 747 17317
= 17318 0
+ 894 1347
+ 67 17320
+ 747 1605
+ 887 17322
= 17323 10726
spec 10391 1347 10392
refl 17321
law 17326
subst 17324 17320 17262 17325 17327
spec 16501 1347 16508
subst 17319 17321 17263 17328 17329
= 17127 10389
= 17126 0
* 8188 0
* 17145 8
= 17334 0
+ 62 439
+ 72 1398
= 17337 0
+ 67 439
+ 887 1398
= 17340 10726
refl 17339
law 17342
subst 17341 439 1347 1608 17343
= 17337 15628
refl 17336
law 17346
subst 17345 62 67 1721 17347
subst 17338 17339 17315 17344 17348
spec 17237 0 17243
subst 17335 17336 17315 17349 17350
= 17126 67
refl 17309
law 17353
subst 17352 7715 8188 17255 17354
subst 17332 17333 17315 17351 17355
refl 17310
law 17357
subst 17331 17309 17315 17356 17358
subst 17314 17316 17263 17330 17359
refl 17311
law 17361
subst 17313 17310 17263 17360 17362
+ 0 17127
= 17128 17364
+ 1153 17310
refl 17366
law 17367
subst 17365 1153 1324 1334 17368
subst 17136 17311 17264 17363 17369
subst 17136 17264 17139 17308 17370
subst 17136 17139 17140 17261 17371
subst 17130 126 20 17135 17372
subst 17120 7715 140 17125 17373
mp 17116 17117 17374
intro 17375
mp 17113 1217 17376
intro 17377
gen 17378
mp 129 1217 17379
intro 17380
dne 17381
mp 17109 1217 17382
intro 17383
gen 17384
mp 144 1217 17385
intro 17386
dne 17387
intro 17388
intro 17389
gen 17390
gen 17391
gen 17392
gen 17393
mp 171 17105 17394
intro 17395
+ 10922 0
= 17397 146
imp 17398 92
all 17399
imp 17400 92
+ 10941 0
= 17402 10922
imp 17403 92
all 17404
imp 17405 92
+ 10922 11
= 17407 146
spec 17404 11 1217
+ 10941 21
= 17410 2542
+ 8202 0
= 17410 17412
= 17410 0
+ 8 5307
+ 0 17415
+ 7715 126
+ 8202 1063
= 0 17418
= 17418 0
+ 8188 2542
+ 17145 2493
= 17422 0
+ 0 5307
+ 8 17424
spec 35 5307 17048
+ 436 2542
+ 8 17427
+ 728 2493
+ 20 17429
= 17430 28
= 17429 0
+ 0 10922
+ 8 10941
= 17434 11
spec 15000 125 15001
refl 17433
law 17437
subst 17435 10922 5307 17436 17438
+ 1110 11
+ 8 2451
= 17440 17441
all 17442
spec 37 436 1217
spec 17443 0 17444
spec 11291 125 17445
subst 17432 17433 17424 17439 17446
refl 17428
law 17448
subst 17431 17427 17424 17447 17449
+ 17145 0
+ 20 2446
= 17451 17452
spec 17059 436 17060
spec 17453 2542 17454
subst 17423 17428 17425 17450 17455
subst 17423 17425 17416 17426 17456
+ 8188 126
+ 17145 1063
= 17459 17451
refl 17458
law 17461
subst 17460 126 2542 16478 17462
+ 0 1063
= 17418 17464
refl 17417
law 17466
subst 17465 7715 8188 17255 17467
subst 17420 17458 17421 17463 17468
subst 17420 17421 17416 17457 17469
subst 17419 17417 17416 17470 17467
+ 5307 16
+ 5331 11366
= 17473 0
+ 0 8188
+ 125 17475
+ 8 17145
+ 140 17477
= 17478 0
+ 125 8188
+ 0 17480
+ 140 17145
+ 8 17482
= 17483 11
+ 140 28
= 17485 17056
spec 16540 8 16541
spec 17486 436 17487
refl 17481
law 17489
subst 17484 17480 17415 17488 17490
spec 16536 8188 16542
subst 17479 17481 17416 17491 17492
+ 436 16
+ 125 17494
+ 728 11366
+ 140 17496
= 17497 141
= 17496 0
+ 0 7715
+ 8 8202
= 17501 11
refl 17500
law 17503
subst 17502 7715 8188 17255 17504
spec 11291 8 17445
subst 17499 17500 17475 17505 17506
refl 17495
law 17508
subst 17498 17494 17475 17507 17509
+ 5331 0
+ 140 2446
= 17511 17512
= 15400 16537
all 17514
spec 26 125 1217
spec 17515 436 17516
spec 17513 16 17517
subst 17474 17495 17476 17510 17518
subst 17474 17476 17416 17493 17519
+ 5307 11
+ 5331 21
= 17522 17511
refl 17521
law 17524
subst 17523 11 16 15359 17525
+ 0 21
= 17410 17527
refl 17407
law 17529
subst 17528 10922 5307 17436 17530
subst 17414 17521 17472 17526 17531
subst 17414 17472 17416 17520 17532
subst 17414 17416 17417 17471 17533
subst 17413 126 20 17135 17534
subst 17411 7715 140 17125 17535
mp 17408 17409 17536
intro 17537
mp 17406 1217 17538
intro 17539
gen 17540
mp 129 1217 17541
intro 17542
dne 17543
mp 17401 1217 17544
intro 17545
gen 17546
mp 144 1217 17547
intro 17548
dne 17549
intro 17550
intro 17551
gen 17552
gen 17553
gen 17554
gen 17555
mp 158 17396 17556
intro 17557
= 16534 20
spec 11800 11 1217
+ 436 21
= 17561 0
= 17561 16
= 0 7556
refl 1063
law 17565
subst 17564 1063 125 1217 17566
subst 5277 125 1063 17567 5279
+ 0 2493
+ 7556 8
= 0 17570
= 17570 0
+ 2509 8
= 17573 0
+ 8 10565
spec 35 140 17048
+ 20 7715
= 17577 28
spec 11195 0 11196
refl 16535
law 17580
subst 17578 141 10565 17579 17581
+ 20 5235
= 5186 17583
spec 17059 140 17060
spec 17584 0 17585
subst 17574 16535 17575 17582 17586
subst 17574 17575 17569 17576 17587
= 17570 16
spec 11195 8 11196
refl 15390
law 17591
subst 17589 1063 2493 17590 17592
subst 17572 5181 17569 17588 17593
subst 17571 15390 17569 17594 17592
+ 140 16
+ 436 11366
= 17597 0
+ 8 7556
= 17599 11
refl 17464
law 17601
subst 17600 1063 2493 17590 17602
spec 11292 0 11293
spec 16539 8 17604
subst 17598 17464 17569 17603 17605
= 17561 5235
refl 16534
law 17608
subst 17607 11 16 15359 17609
subst 17562 17596 17569 17606 17610
subst 17562 17569 15390 17595 17611
subst 17563 1063 125 17568 17612
subst 17562 126 20 17135 17613
mp 17559 17560 17614
intro 17615
mp 11802 1217 17616
intro 17617
gen 17618
mp 129 1217 17619
intro 17620
dne 17621
mp 11756 1217 17622
intro 17623
gen 17624
mp 129 1217 17625
intro 17626
dne 17627
intro 17628
intro 17629
gen 17630
gen 17631
gen 17632
mp 139 17558 17633
intro 17634
spec 119 1 1217
subst 8048 8 0 1217 4185
mp 8044 17636 17637
intro 17638
intro 17639
gen 17640
gen 17641
mp 124 17635 17642
intro 17643
spec 113 0 1217
mp 6 17645 11349
intro 17646
gen 17647
mp 116 17644 17648
intro 17649
spec 108 1 1217
mp 3 17651 3584
intro 17652
gen 17653
mp 111 17650 17654
intro 17655
* 0 1
= 17657 1
spec 103 1 1217
mul0 0
law 17660
mp 17658 17659 17661
intro 17662
gen 17663
mp 106 17656 17664
intro 17665
spec 98 0 1217
mp 59 17667 3662
intro 17668
gen 17669
mp 101 17666 17670
intro 17671
spec 93 54 1217
mp 56 17673 16449
intro 17674
gen 17675
mp 96 17672 17676
intro 17677
* 72 206
* 20 234
= 17679 17680
imp 87 17681
all 17682
* 62 1
* 8 17657
= 17684 17685
ind 87
* 72 1
= 17688 0
= 11707 73
= 0 14039
refl 17657
law 17692
subst 17691 17657 1 17661 17693
refl 14039
law 17695
subst 17690 1 17657 17694 17696
= 0 11707
mul0 8
law 17699
subst 17698 14039 1 17700 17696
subst 4480 14039 17685 17697 17701
mul0 62
law 17703
subst 17689 1 17685 17702 17704
mp 17686 17687 17705
* 539 9
= 17707 0
+ 85 72
* 539 8
+ 17710 539
= 17711 0
+ 86 72
* 125 72
+ 17714 539
= 17715 0
+ 62 8
* 20 17717
+ 72 20
* 125 17719
= 17720 319
= 0 968
mulS 8 0
law 17723
subst 17722 234 17717 17724 7853
refl 17718
law 17726
subst 17721 17717 234 17725 17727
= 0 17720
* 125 298
+ 17714 319
= 17730 17731
spec 10853 62 10854
spec 17732 8 17733
subst 17729 17718 17713 17734 17727
subst 17716 17718 17680 17728 17735
= 17711 10840
refl 17709
law 17738
subst 17737 85 86 1217 17739
subst 17712 17713 17680 17736 17740
mulS 72 0
law 17742
subst 17708 17709 17680 17741 17743
intro 17744
gen 17745
mp 17683 17706 17746
gen 17747
gen 17748
mp 90 17678 17749
intro 17750
* 911 8
= 17752 0
* 0 21
* 8 911
= 17755 0
+ 1718 67
+ 894 887
= 17758 0
+ 73 67
+ 161 887
= 17761 7864
spec 69 0 1217
spec 68 8 17763
refl 17760
law 17765
subst 17762 67 62 17764 17766
= 17758 10715
spec 68 20 17763
refl 17757
law 17770
subst 17768 1718 73 17769 17771
subst 17759 17760 80 17767 17772
* 8 126
+ 894 62
= 17774 17775
spec 76 20 16456
spec 17776 8 17777
subst 17756 17757 80 17773 17778
* 911 0
* 0 911
= 17780 17781
spec 69 21 1217
spec 17782 0 17783
subst 17753 17754 80 17779 17784
gen 17785
gen 17786
gen 17787
mp 84 17751 17788
intro 17789
* 20 16597
+ 72 233
= 17791 17792
imp 75 17793
all 17794
* 8 2
+ 62 14039
= 17796 17797
ind 75
* 20 4183
= 17800 0
= 72 0
+ 62 1
+ 72 1
= 17804 298
refl 17803
law 17806
subst 17805 1 14039 17701 17807
= 0 17804
add0 62
law 17810
subst 17809 17803 62 17811 17807
subst 17802 17803 17797 17808 17812
= 17800 73
refl 17796
law 17815
subst 17814 2 0 3584 17816
subst 17801 62 17797 17813 17817
mp 17798 17799 17818
* 125 16612
= 17820 0
* 20 12
* 125 16610
= 17823 0
+ 71 20
* 125 21
+ 17826 125
= 17827 0
+ 74 20
+ 539 161
+ 17830 125
= 17831 0
+ 73 20
+ 72 17833
+ 161 125
+ 539 17835
= 17836 540
mulS 20 0
law 17838
subst 16285 233 17833 17839 16287
refl 17834
law 17841
subst 17837 17833 233 17840 17842
+ 17830 0
+ 539 7864
= 17844 17845
+ 13165 0
+ 597 11
= 17847 17848
all 17849
spec 26 72 1217
spec 17850 73 17851
spec 17846 20 17852
subst 17832 17834 17792 17843 17853
= 17827 2542
refl 17825
law 17856
subst 17855 71 74 1217 17857
subst 17828 17829 17792 17854 17858
mulS 20 11
law 17860
subst 17824 17825 17792 17859 17861
= 17820 319
refl 17791
law 17864
subst 17863 16597 12 16615 17865
subst 17821 17822 17792 17862 17866
intro 17867
gen 17868
mp 17795 17819 17869
gen 17870
gen 17871
mp 78 17790 17872
intro 17873
* 206 8
= 234 17875
imp 68 17876
all 17877
= 17657 51
ind 68
= 14039 0
subst 11638 51 1 3726 11640
subst 17881 1 51 17882 17661
mp 17879 17880 17883
= 968 0
= 17719 0
+ 67 8
* 9 20
= 0 17888
spec 65 0 1217
spec 64 8 17890
refl 17875
law 17892
subst 17889 17875 17887 17891 17893
= 17719 45
refl 17717
law 17896
subst 17895 62 67 1217 17897
subst 17886 17887 17875 17894 17898
subst 17885 17717 17875 17899 17724
intro 17900
gen 17901
mp 17878 17884 17902
gen 17903
mp 70 17874 17904
intro 17905
* 9 206
+ 234 206
= 17907 17908
imp 64 17909
all 17910
+ 17657 1
= 16058 17912
ind 64
= 16062 0
+ 14039 1
= 0 17916
add0 17657
law 17918
refl 17912
law 17920
subst 17917 17912 17657 17919 17921
subst 4480 17657 17912 17922 17694
subst 17915 1 17912 17923 16066
mp 17913 17914 17924
* 181 9
= 17926 0
+ 13442 181
= 17928 0
+ 63 9
+ 72 8
+ 17931 181
= 17932 0
+ 63 8
s 17934
+ 17931 20
s 17936
= 17937 0
+ 17717 0
s 17939
+ 17719 8
s 17941
= 17942 0
+ 17717 206
+ 17719 9
= 17945 16854
refl 17944
law 17947
subst 17946 17717 234 17725 17948
= 0 17945
addS 17717 0
law 17951
subst 17950 17944 17940 17952 17948
subst 17943 17944 17908 17949 17953
= 17937 206
+ 17931 0
+ 298 8
= 17956 17957
+ 10713 0
+ 540 8
= 17959 17960
all 17961
spec 32 62 1217
spec 17962 0 17963
spec 17958 8 17964
refl 17935
law 17966
subst 17955 17934 17939 17965 17967
subst 17938 17940 17908 17954 17968
addS 63 8
law 17970
subst 17933 17935 17908 17969 17971
= 17928 16858
subst 17973 61 63 1217 16191
subst 17929 17930 17908 17972 17974
mulS 9 0
law 17976
subst 17927 16189 17908 17975 17977
intro 17978
gen 17979
mp 17911 17925 17980
gen 17981
mp 66 17906 17982
intro 17983
imp 59 2354
all 17985
* 54 1
= 17987 1
ind 59
mul0 54
law 17990
mp 17988 17989 17991
= 8016 0
s 2927
s 7997
= 17995 0
s 58
s 2364
= 17998 206
refl 17997
law 18000
subst 17999 58 0 1217 18001
= 17995 206
add0 58
law 18004
refl 17994
law 18006
subst 18003 2927 58 18005 18007
subst 17996 17997 206 18002 18008
addS 58 1
law 18010
subst 17993 17994 206 18009 18011
mulS 54 0
law 18013
subst 7786 2930 206 18012 18014
intro 18015
gen 18016
mp 17986 17992 18017
mp 60 17984 18018
intro 18019
= 2185 0
+ 17657 0
+ 14039 8
= 18023 0
= 18023 16
refl 18022
law 18026
subst 18025 17657 1 17661 18027
subst 18024 5 0 11349 18028
mulS 0 1
law 18030
subst 18021 18022 0 18029 18031
gen 18032
mp 57 18020 18033
intro 18034
* 1 206
= 18036 1
imp 52 18037
all 18038
* 1 1
= 18040 1
ind 52
mul0 1
law 18043
mp 18041 18042 18044
* 1 9
= 18046 0
+ 2564 1
= 18048 0
add0 51
law 18050
subst 18049 51 1 1217 18051
mulS 1 0
law 18053
subst 18047 3256 1 18052 18054
intro 18055
gen 18056
mp 18039 18045 18057
mp 53 18035 18058
intro 18059
= 126 28
imp 18061 16294
= 141 11
imp 18063 2417
all 18064
spec 43 20 1217
spec 18065 8 18066
spec 18062 0 18067
= 148 0
spec 17 8 7790
subst 9773 16 11 18070 1217
subst 18069 45 11 18071 14935
mp 39 18068 18072
intro 18073
gen 18074
gen 18075
gen 18076
mp 50 18060 18077
intro 18078
+ 20 206
= 18080 16597
imp 18081 40
imp 41 18082
all 18083
= 4183 2
imp 18085 117
ind 41
subst 8048 2 0 3584 1217
subst 613 4183 0 18088 16871
intro 18089
mp 18086 18087 18090
= 16932 12
inj 28 11
law 18093
+ 125 9
= 18095 0
subst 18096 16597 12 16615 1217
= 0 18095
addS 20 0
law 18099
refl 18080
law 18101
subst 18098 18080 16932 18100 18102
subst 16934 18080 12 18097 18103
mp 18092 18094 18104
mp 39 1217 18105
intro 18106
intro 18107
gen 18108
mp 18084 18091 18109
gen 18110
gen 18111
mp 44 18079 18112
intro 18113
+ 125 21
= 18115 0
= 5191 0
+ 11366 0
+ 11367 0
+ 20 126
= 18119 18120
spec 17059 20 17060
spec 18121 0 18122
= 5191 16
spec 10830 8 10831
refl 22
law 18126
subst 18124 21 11366 18125 18127
subst 18117 18118 34 18123 18128
= 0 5191
+ 125 28
= 5250 18131
= 15390 16534
all 18133
spec 26 20 1217
spec 18134 8 18135
spec 18132 0 18136
subst 18130 22 23 18137 18127
subst 18116 22 34 18129 18138
gen 18139
gen 18140
gen 18141
mp 38 18114 18142
intro 18143
+ 20 16
+ 148 20
= 0 18146
spec 18134 0 18135
spec 17058 8 18148
refl 29
law 18150
subst 18147 29 18145 18149 18151
= 18115 126
refl 23
law 18154
subst 18153 11 16 15359 18155
subst 18116 18145 29 18152 18156
subst 18117 23 29 18157 18137
gen 18158
gen 18159
gen 18160
mp 33 18144 18161
intro 18162
+ 21 206
+ 20 16597
= 18164 18165
imp 24 18166
all 18167
+ 11 1
+ 8 2
= 18169 18170
ind 24
+ 21 1
= 18173 0
= 21 28
= 0 4183
refl 2
law 18177
subst 18176 2 0 3584 18178
refl 11
law 18180
subst 18175 0 2 18179 18181
add0 11
law 18183
subst 18174 11 18170 18182 18184
mp 18171 18172 18185
+ 911 9
= 18187 0
s 22
s 5191
= 18190 0
s 23
s 18115
= 18193 0
+ 20 12
+ 125 16610
= 18196 126
refl 18195
law 18198
subst 18197 12 16597 16618 18199
= 0 18196
addS 20 11
law 18202
subst 18201 18195 18192 18203 18199
subst 18194 18195 18165 18200 18204
= 18190 206
refl 18189
law 18207
subst 18206 22 23 1217 18208
subst 18191 18192 18165 18205 18209
addS 21 0
law 18211
subst 18188 18189 18165 18210 18212
intro 18213
gen 18214
mp 18168 18186 18215
gen 18216
gen 18217
mp 27 18163 18218
intro 18219
+ 206 8
= 16597 18221
imp 17 18222
all 18223
= 2 5
ind 17
= 0 4177
refl 5
law 18228
subst 18227 5 0 11349 18229
subst 8044 0 5 18230 3584
mp 18225 18226 18231
s 16
= 0 5371
spec 14 0 1217
spec 13 8 18235
refl 18221
law 18237
subst 18234 18221 18233 18236 18238
= 16610 206
refl 12
law 18241
subst 18240 11 16 1217 18242
subst 16611 18233 18221 18239 18243
subst 16865 12 18221 18244 16615
intro 18245
gen 18246
mp 18224 18232 18247
gen 18248
mp 19 18220 18249
intro 18250
+ 9 206
s 16597
= 18252 18253
imp 13 18254
all 18255
+ 206 1
= 18257 7795
ind 13
+ 9 1
= 18260 0
subst 16809 0 2 18179 7809
add0 206
law 18263
subst 18261 206 7795 18262 18264
mp 18258 18259 18265
+ 181 9
= 18267 0
s 10
s 16866
= 18270 0
s 12
s 16610
= 18273 206
refl 18272
law 18275
subst 18274 12 16597 16618 18276
= 18270 206
refl 18269
law 18279
subst 18278 10 12 1217 18280
subst 18271 18272 18253 18277 18281
addS 9 0
law 18283
subst 18268 18269 18253 18282 18284
intro 18285
gen 18286
mp 18256 18266 18287
gen 18288
mp 15 18251 18289
intro 18290
+ 1 206
= 18292 206
imp 6 18293
all 18294
ind 6
mp 2778 18296 3590
+ 1 9
= 18298 0
s 5
s 4177
= 18301 206
refl 18300
law 18303
subst 18302 5 0 1217 18304
addS 1 0
law 18306
subst 18299 18300 206 18305 18307
intro 18308
gen 18309
mp 18295 18297 18310
mp 7 18291 18311
intro 18312
gen 3584
mp 4 18313 18314"
open GaussianFloorPA.Peanis.ReplayBlock
theorem goalOk : allowed GaussianFloorPA.Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take GaussianFloorPA.Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take GaussianFloorPA.Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take GaussianFloorPA.Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take GaussianFloorPA.Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take GaussianFloorPA.Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take GaussianFloorPA.Peanis.Theory.pa part4.rest 15
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take GaussianFloorPA.Peanis.Theory.pa part5.rest 17
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take GaussianFloorPA.Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
theorem bodyOk : done GaussianFloorPA.Peanis.Theory.pa target part7.rest := by decide +kernel
theorem verified : GaussianFloorPA.Peanis.accept GaussianFloorPA.Peanis.Theory.pa target certificate := 
  finish GaussianFloorPA.Peanis.Theory.pa target certificate goalOk
    (link GaussianFloorPA.Peanis.Theory.pa target (start certificate) 24 result0
    (link GaussianFloorPA.Peanis.Theory.pa target part0.rest 11 result1
    (link GaussianFloorPA.Peanis.Theory.pa target part1.rest 12 result2
    (link GaussianFloorPA.Peanis.Theory.pa target part2.rest 7 result3
    (link GaussianFloorPA.Peanis.Theory.pa target part3.rest 8 result4
    (link GaussianFloorPA.Peanis.Theory.pa target part4.rest 15 result5
    (link GaussianFloorPA.Peanis.Theory.pa target part5.rest 17 result6
    (link GaussianFloorPA.Peanis.Theory.pa target part6.rest 2 result7 bodyOk))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n0) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n2) → False)) → False) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n3) → False)) → False) → (n10 = (Nat.succ 0))))) → (((((∀ n10 : Nat, (((n4 * n10) = n0) → False)) → False) → (((((∀ n10 : Nat, (((n4 * n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n0) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n3) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = n4) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((n5 * n10) = n1) → False)) → False) → (((((∀ n10 : Nat, (((n5 * n10) = n2) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n1) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n2) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = n5) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n4) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n5) → False)) → False) → (((n4 * n6) = n0) → (((n5 * n7) = n1) → (((n5 * n8) = n2) → (((n4 * n9) = n3) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (n6 * n7)) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = (n8 * n9)) → False)) → False) → (n10 = (Nat.succ 0))))) → (((((∀ n10 : Nat, ((((n4 * n5) * n10) = (n0 * n1)) → False)) → False) → (((((∀ n10 : Nat, ((((n4 * n5) * n10) = (n2 * n3)) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = (n0 * n1)) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = (n2 * n3)) → False)) → False) → ((∀ n11 : Nat, (((n10 * n11) = (n4 * n5)) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False))))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((n1 = (Nat.succ 0)) → (n2 = n0)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ (n0 * n2)) + n3) = (n1 * n2)) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ ((n2 + n0) + (n1 + 0))) + n4) = ((0 + n1) + (n0 + n3))) → False)) → False)))))) → False)) → False) → False)) → False) → False)) → False) :=
  GaussianFloorPA.Peanis.export_negative verified GaussianFloorPA.Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n0)) → ((∃ n11 : Nat, ((n10 * n11) = n2)) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n3)) → (n10 = (Nat.succ 0))))) → (((∃ n10 : Nat, ((n4 * n10) = n0)) ∧ ((∃ n10 : Nat, ((n4 * n10) = n3)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n0)) → ((∃ n11 : Nat, ((n10 * n11) = n3)) → (∃ n11 : Nat, ((n10 * n11) = n4))))))) → (((∃ n10 : Nat, ((n5 * n10) = n1)) ∧ ((∃ n10 : Nat, ((n5 * n10) = n2)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n1)) → ((∃ n11 : Nat, ((n10 * n11) = n2)) → (∃ n11 : Nat, ((n10 * n11) = n5))))))) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n4)) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n5)) → (((n4 * n6) = n0) → (((n5 * n7) = n1) → (((n5 * n8) = n2) → (((n4 * n9) = n3) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (n6 * n7))) → ((∃ n11 : Nat, ((n10 * n11) = (n8 * n9))) → (n10 = (Nat.succ 0))))) ∧ ((∃ n10 : Nat, (((n4 * n5) * n10) = (n0 * n1))) ∧ ((∃ n10 : Nat, (((n4 * n5) * n10) = (n2 * n3))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = (n0 * n1))) → ((∃ n11 : Nat, ((n10 * n11) = (n2 * n3))) → (∃ n11 : Nat, ((n10 * n11) = (n4 * n5))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))))) → ((n1 = (Nat.succ 0)) → (n2 = n0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → (∃ n3 : Nat, (((Nat.succ (n0 * n2)) + n3) = (n1 * n2)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)) → (∃ n4 : Nat, (((Nat.succ ((n2 + n0) + (n1 + 0))) + n4) = ((0 + n1) + (n0 + n3)))))))))))) :=
  GaussianFloorPA.Peanis.export_correct verified GaussianFloorPA.Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end GaussianFloorPAReplay

-- GaussianRat's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace GaussianFloorPAReplay
open GaussianFloorPA.Peanis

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

end GaussianFloorPAReplay
