-- Self-contained GaussianAddPA.Peanis certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace GaussianAddPA.Peanis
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

end GaussianAddPA.Peanis



namespace GaussianAddPA.Peanis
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

end GaussianAddPA.Peanis



namespace GaussianAddPA.Peanis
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

end GaussianAddPA.Peanis



namespace GaussianAddPA.Peanis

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

end GaussianAddPA.Peanis



namespace GaussianAddPA.Peanis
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

end GaussianAddPA.Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace GaussianAddPA.Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``GaussianAddPA.Peanis.Term.var
  | "z" => some ``GaussianAddPA.Peanis.Term.zero
  | "s" => some ``GaussianAddPA.Peanis.Term.succ
  | "+" => some ``GaussianAddPA.Peanis.Term.add
  | "*" => some ``GaussianAddPA.Peanis.Term.mul
  | "bot" => some ``GaussianAddPA.Peanis.Form.bot
  | "=" => some ``GaussianAddPA.Peanis.Form.eq
  | "in" => some ``GaussianAddPA.Peanis.Form.mem
  | "imp" => some ``GaussianAddPA.Peanis.Form.imp
  | "all" => some ``GaussianAddPA.Peanis.Form.allN
  | "allS" => some ``GaussianAddPA.Peanis.Form.allS
  | "refl" => some ``GaussianAddPA.Peanis.Law.refl
  | "inj" => some ``GaussianAddPA.Peanis.Law.injective
  | "nz" => some ``GaussianAddPA.Peanis.Law.nonzero
  | "add0" => some ``GaussianAddPA.Peanis.Law.addZero
  | "addS" => some ``GaussianAddPA.Peanis.Law.addSucc
  | "mul0" => some ``GaussianAddPA.Peanis.Law.mulZero
  | "mulS" => some ``GaussianAddPA.Peanis.Law.mulSucc
  | "?" => some ``GaussianAddPA.Peanis.Proof.hole
  | "hyp" => some ``GaussianAddPA.Peanis.Proof.hyp
  | "law" => some ``GaussianAddPA.Peanis.Proof.law
  | "intro" => some ``GaussianAddPA.Peanis.Proof.intro
  | "mp" => some ``GaussianAddPA.Peanis.Proof.app
  | "dne" => some ``GaussianAddPA.Peanis.Proof.dne
  | "gen" => some ``GaussianAddPA.Peanis.Proof.genN
  | "genS" => some ``GaussianAddPA.Peanis.Proof.genS
  | "spec" => some ``GaussianAddPA.Peanis.Proof.specN
  | "specS" => some ``GaussianAddPA.Peanis.Proof.specS
  | "subst" => some ``GaussianAddPA.Peanis.Proof.subst
  | "ind" => some ``GaussianAddPA.Peanis.Proof.ind
  | "comp" => some ``GaussianAddPA.Peanis.Proof.comp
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

elab "gaussianaddpa_table% " table:str : term => readTable constructorName table.getString

end GaussianAddPA.Peanis.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace GaussianAddPA.Peanis.ReplayBlock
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

end GaussianAddPA.Peanis.ReplayBlock


namespace GaussianAddPAReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : GaussianAddPA.Peanis.Form :=
  gaussianaddpa_table% "v n11
v n10
* 0 1
z
= 2 3
v n9
v n8
* 5 6
= 7 3
v n7
v n6
* 9 10
= 11 3
v n1
* 0 13
v n2
* 5 15
+ 14 16
+ 17 10
* 1 13
* 6 15
+ 19 20
+ 21 9
= 18 22
v n0
* 13 24
v n13
v n12
+ 26 27
= 25 28
bot
imp 29 30
all 31
imp 32 30
= 25 9
imp 34 30
all 35
imp 36 30
s 3
= 24 38
imp 37 39
imp 33 40
all 41
+ 0 1
= 25 43
imp 44 30
all 45
imp 46 30
= 25 10
imp 48 30
all 49
imp 50 30
imp 51 39
imp 47 52
all 53
v n4
* 55 24
= 56 10
imp 57 30
all 58
imp 59 30
v n5
= 56 61
imp 62 30
all 63
imp 64 30
= 25 61
imp 66 30
all 67
imp 68 30
imp 51 69
imp 37 70
all 71
imp 72 30
imp 65 73
imp 74 30
imp 75 30
imp 60 76
imp 77 30
+ 38 24
= 79 55
imp 80 30
all 81
imp 82 30
v n3
* 84 15
= 85 61
* 84 13
= 87 55
+ 6 9
= 25 89
imp 90 30
all 91
imp 92 30
= 25 55
imp 94 30
all 95
imp 96 30
+ 5 6
= 25 98
imp 99 30
all 100
imp 101 30
= 25 15
imp 103 30
all 104
imp 105 30
imp 69 106
imp 102 107
all 108
imp 109 30
imp 97 110
imp 111 30
imp 112 30
imp 93 113
imp 114 30
* 84 61
= 25 116
imp 117 30
all 118
imp 119 30
* 55 10
= 25 121
imp 122 30
all 123
imp 124 30
imp 125 106
imp 102 126
all 127
imp 128 30
imp 120 129
imp 130 30
imp 131 30
imp 93 132
imp 133 30
* 55 13
* 135 24
* 55 89
= 136 137
imp 138 30
all 139
imp 140 30
* 55 116
= 136 142
imp 143 30
all 144
imp 145 30
* 61 98
= 25 147
imp 148 30
all 149
imp 150 30
* 61 121
= 25 152
imp 153 30
all 154
imp 155 30
* 61 15
= 25 157
imp 158 30
all 159
imp 160 30
imp 156 161
imp 151 162
all 163
imp 164 30
imp 146 165
imp 166 30
imp 167 30
imp 141 168
imp 169 30
imp 170 30
imp 134 171
imp 172 30
imp 115 173
imp 88 174
imp 86 175
imp 83 176
imp 78 177
imp 54 178
imp 42 179
imp 23 180
imp 12 181
imp 8 182
imp 4 183
all 184
all 185
all 186
all 187
all 188
all 189
all 190
all 191
all 192
all 193
all 194
all 195
= 79 10
imp 197 30
all 198
imp 199 30
= 79 61
imp 201 30
all 202
imp 203 30
* 61 84
= 205 5
= 157 6
= 135 9
imp 97 39
imp 69 209
all 210
= 25 84
imp 212 30
all 213
imp 214 30
imp 106 39
imp 215 216
all 217
= 79 84
imp 219 30
all 220
imp 221 30
= 79 13
imp 223 30
all 224
imp 225 30
* 5 10
* 9 6
= 227 228
= 84 13
= 15 24
imp 231 30
imp 230 232
imp 233 30
imp 229 234
imp 234 229
imp 236 30
imp 235 237
imp 238 30
imp 226 239
imp 222 240
imp 218 241
imp 211 242
imp 57 243
imp 208 244
imp 207 245
imp 206 246
imp 204 247
imp 200 248
all 249
all 250
all 251
all 252
all 253
all 254
all 255
all 256
all 257
all 258
+ 61 84
* 260 13
+ 55 15
* 262 24
+ 261 263
* 61 24
+ 135 265
* 15 13
* 84 24
+ 267 268
+ 266 269
+ 264 270
* 262 13
* 260 24
+ 272 273
* 61 13
+ 275 56
* 15 24
+ 87 277
+ 276 278
+ 274 279
= 271 280
all 281
all 282
all 283
all 284
all 285
all 286
imp 287 30
imp 259 288
imp 289 30
imp 290 30
imp 196 291
imp 292 30"
noncomputable def certificate : GaussianAddPA.Peanis.Proof :=
  gaussianaddpa_table% "z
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
= 8 0
imp 226 201
all 227
all 228
* 17 203
* 5 203
= 230 231
imp 232 37
imp 127 233
all 234
all 235
all 236
all 233
all 238
all 239
imp 226 89
all 241
imp 242 89
imp 243 201
all 244
= 59 17
imp 246 89
all 247
imp 248 89
imp 249 249
imp 102 250
all 251
imp 252 89
imp 92 253
imp 254 89
imp 255 89
imp 102 256
imp 257 89
all 258
+ 51 1
= 260 5
imp 261 89
all 262
imp 263 89
imp 264 207
all 265
= 260 6
imp 267 89
all 268
imp 269 89
all 270
s 122
= 7 272
imp 273 89
all 274
imp 275 89
* 272 1
+ 277 5
= 278 17
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 285 89
all 286
imp 287 89
all 288
all 289
= 7 122
imp 291 89
all 292
imp 293 89
+ 69 1
= 295 122
imp 296 89
imp 294 297
imp 298 89
imp 299 89
all 300
imp 301 89
imp 302 89
all 303
imp 304 89
imp 264 305
all 306
all 307
= 17 0
= 1 122
imp 309 310
= 260 122
imp 312 89
all 313
imp 314 89
* 122 1
+ 316 5
= 317 137
imp 318 89
all 319
imp 320 89
imp 321 89
imp 294 322
imp 323 89
imp 315 324
imp 325 89
imp 311 326
imp 327 89
imp 299 328
all 329
all 330
all 331
all 332
= 5 0
= 1 17
imp 334 335
= 260 17
imp 337 89
all 338
imp 339 89
= 7 17
imp 341 89
all 342
imp 343 89
+ 70 5
= 345 122
imp 346 89
all 347
imp 348 89
imp 349 89
imp 344 350
imp 351 89
imp 340 352
imp 353 89
imp 336 354
imp 355 89
imp 356 89
all 357
imp 358 89
all 359
all 360
imp 183 118
all 362
all 363
= 59 122
imp 365 89
all 366
imp 367 89
= 59 137
imp 369 89
all 370
imp 371 89
imp 368 249
imp 372 373
all 374
imp 375 89
imp 249 376
imp 377 89
imp 378 89
imp 368 379
imp 380 89
imp 372 249
imp 368 382
all 383
imp 384 89
imp 368 385
imp 386 89
imp 387 89
imp 249 388
imp 389 89
imp 381 390
all 391
all 392
all 393
= 316 17
imp 395 89
all 396
imp 397 89
= 316 18
imp 399 89
all 400
imp 401 89
= 316 5
imp 403 89
all 404
imp 405 89
imp 402 406
imp 398 407
all 408
all 409
all 410
imp 402 398
imp 406 412
all 413
all 414
all 415
+ 17 158
+ 0 316
= 417 418
imp 419 89
all 420
imp 421 89
imp 422 89
all 423
imp 424 89
= 70 5
imp 426 89
all 427
imp 428 89
imp 425 429
all 430
all 431
v n5
* 433 5
+ 137 434
* 433 1
+ 122 436
= 435 437
imp 438 89
all 439
imp 440 89
imp 441 89
all 442
imp 443 89
+ 122 434
+ 17 436
= 445 446
imp 447 89
all 448
imp 449 89
imp 450 89
all 451
imp 452 89
= 435 446
imp 454 89
all 455
imp 456 89
imp 457 89
all 458
imp 459 89
imp 453 460
imp 444 461
all 462
all 463
all 464
all 465
* 137 5
+ 122 467
* 137 1
+ 17 469
= 468 470
imp 471 89
all 472
imp 473 89
imp 474 89
all 475
imp 476 89
+ 17 467
+ 122 469
= 478 479
imp 480 89
all 481
imp 482 89
imp 483 89
all 484
imp 485 89
imp 477 486
all 487
all 488
all 489
= 469 122
imp 491 89
all 492
imp 493 89
imp 477 453
imp 494 495
all 496
all 497
all 498
all 499
imp 429 425
all 501
all 502
= 59 433
imp 504 89
all 505
imp 506 89
imp 507 249
imp 372 508
all 509
imp 510 89
imp 372 511
imp 512 89
imp 513 89
imp 368 514
imp 515 89
imp 368 508
all 517
imp 518 89
imp 372 519
imp 520 89
imp 521 89
imp 249 522
imp 523 89
imp 516 524
imp 444 525
all 526
all 527
all 528
all 529
imp 309 334
= 7 137
imp 532 89
all 533
imp 534 89
* 122 17
+ 536 1
= 537 137
imp 538 89
imp 535 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 315 544
imp 545 89
imp 531 546
imp 547 89
imp 299 548
all 549
all 550
all 551
all 552
imp 334 201
imp 340 302
imp 555 89
imp 554 556
imp 557 89
imp 558 89
all 559
imp 560 89
all 561
all 562
imp 210 344
all 564
all 565
s 137
+ 567 1
s 433
= 568 569
imp 570 89
all 571
imp 572 89
* 567 5
+ 574 122
= 575 433
* 567 1
+ 577 17
= 578 433
imp 579 214
imp 576 580
imp 573 581
all 582
all 583
all 584
all 585
all 586
all 587
+ 272 1
= 589 433
imp 590 89
all 591
imp 592 89
* 137 122
+ 594 17
= 595 433
imp 596 89
imp 593 597
imp 598 89
= 7 433
imp 600 89
all 601
imp 602 89
+ 467 1
= 604 433
imp 605 89
imp 603 606
imp 607 89
= 122 5
= 17 1
imp 610 89
imp 609 611
imp 612 89
imp 608 613
imp 599 614
all 615
all 616
all 617
all 618
all 619
all 620
imp 328 299
imp 548 622
imp 315 623
all 624
all 625
all 626
all 627
imp 328 296
imp 548 629
all 630
all 631
all 632
all 633
+ 137 316
= 417 635
imp 636 89
all 637
imp 638 89
imp 639 89
all 640
imp 641 89
imp 356 642
all 643
all 644
all 645
= 122 0
= 5 17
imp 647 648
= 260 137
imp 650 89
all 651
imp 652 89
= 179 137
imp 654 89
all 655
imp 656 89
+ 469 17
= 658 122
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
imp 653 665
imp 666 89
imp 649 667
imp 668 89
imp 507 382
all 670
imp 671 89
imp 368 672
imp 673 89
imp 674 89
imp 372 675
imp 676 89
imp 524 677
imp 669 678
all 679
all 680
all 681
all 682
= 25 122
imp 684 89
all 685
imp 686 89
imp 381 89
all 688
imp 689 89
imp 687 690
all 691
all 692
all 693
all 690
all 695
imp 429 406
imp 398 697
all 698
all 699
all 700
* 536 1
= 702 158
imp 703 89
all 704
imp 705 89
imp 429 706
all 707
all 708
all 709
imp 309 89
imp 706 429
imp 711 712
all 713
all 714
all 715
= 316 433
imp 717 89
all 718
imp 719 89
= 316 137
imp 721 89
all 722
imp 723 89
v n6
= 59 725
imp 726 89
all 727
imp 728 89
imp 507 372
imp 729 730
all 731
imp 732 89
imp 724 733
imp 734 89
imp 735 89
imp 720 736
imp 737 89
* 17 433
= 59 739
imp 740 89
all 741
imp 742 89
* 17 137
= 59 744
imp 745 89
all 746
imp 747 89
* 17 122
= 59 749
imp 750 89
all 751
imp 752 89
imp 748 753
imp 743 754
imp 738 755
all 756
all 757
all 758
all 759
all 760
imp 114 429
all 762
all 763
= 1 51
imp 249 765
imp 368 766
all 767
= 55 17
imp 769 89
all 770
imp 771 89
= 59 51
imp 773 89
all 774
imp 775 89
imp 249 776
imp 368 777
all 778
imp 779 89
imp 97 780
imp 781 89
imp 782 89
imp 772 783
imp 784 89
imp 768 785
all 786
all 787
= 316 69
imp 789 89
all 790
imp 791 89
imp 398 792
all 793
all 794
all 795
imp 368 765
imp 249 797
all 798
= 59 536
imp 800 89
all 801
imp 802 89
imp 803 368
imp 368 803
imp 805 89
imp 804 806
imp 807 89
imp 799 808
all 809
all 810
all 811
imp 372 765
imp 249 813
all 814
imp 803 249
imp 249 803
imp 817 89
imp 816 818
imp 819 89
imp 815 820
all 821
all 822
all 823
imp 372 766
all 825
imp 768 826
imp 398 827
all 828
all 829
all 830
imp 768 799
all 832
all 833
= 25 69
imp 835 89
all 836
imp 837 89
imp 264 838
all 839
all 840
imp 202 118
imp 429 842
all 843
all 844
= 48 5
imp 846 89
all 847
imp 848 89
imp 849 201
all 850
imp 249 114
imp 429 852
all 853
all 854
imp 776 765
all 856
= 260 69
imp 858 89
all 859
imp 860 89
imp 264 861
imp 340 862
all 863
all 864
imp 406 402
imp 398 866
all 867
all 868
all 869
imp 196 89
imp 871 214
all 872
all 873
= 568 122
imp 875 89
all 876
imp 877 89
s 156
+ 879 1
= 880 158
imp 881 89
all 882
imp 883 89
imp 118 884
imp 340 885
imp 878 886
all 887
all 888
all 889
all 890
imp 507 813
all 892
= 158 70
= 469 5
imp 895 89
all 896
imp 897 89
imp 894 898
imp 893 899
all 900
all 901
all 902
all 903
= 70 137
imp 905 89
all 906
imp 907 89
= 70 122
imp 909 89
all 910
imp 911 89
imp 372 368
imp 507 913
all 914
imp 915 89
imp 912 916
imp 917 89
imp 918 89
imp 908 919
imp 920 89
* 5 17
* 922 1
* 5 137
= 923 924
imp 925 89
all 926
imp 927 89
* 5 122
= 923 929
imp 930 89
all 931
imp 932 89
all 755
imp 934 89
imp 933 935
imp 936 89
imp 937 89
imp 928 938
imp 939 89
imp 921 940
all 941
all 942
all 943
all 944
= 59 594
imp 946 89
all 947
imp 948 89
imp 949 766
all 950
imp 768 951
imp 826 952
all 953
all 954
all 955
= 69 137
imp 909 768
imp 957 958
imp 315 959
imp 738 960
all 961
all 962
all 963
all 964
all 965
imp 334 89
imp 967 201
imp 99 968
all 969
all 970
= 69 0
+ 122 17
= 59 973
imp 974 89
all 975
imp 976 89
imp 249 89
imp 368 978
imp 979 89
imp 977 980
imp 972 981
all 982
all 983
all 984
* 725 433
= 986 0
= 594 0
+ 725 137
+ 989 5
+ 433 122
+ 991 17
= 990 992
+ 433 137
= 59 994
imp 995 89
all 996
imp 997 89
v n7
+ 999 725
= 59 1000
imp 1001 89
all 1002
imp 1003 89
imp 977 1004
imp 998 1005
imp 993 1006
imp 972 1007
imp 988 1008
imp 987 1009
all 1010
all 1011
all 1012
all 1013
all 1014
all 1015
all 1016
v n8
* 1018 999
= 1019 0
* 1018 5
* 725 17
+ 1021 1022
+ 1023 122
* 999 5
* 433 17
+ 1025 1026
+ 1027 137
= 1024 1028
* 1000 122
= 59 1030
imp 1031 89
all 1032
imp 1033 89
v n9
+ 1035 1018
* 1036 17
= 59 1037
imp 1038 89
all 1039
imp 1040 89
imp 998 1041
imp 1034 1042
imp 1029 1043
imp 988 1044
imp 987 1045
imp 1020 1046
all 1047
all 1048
all 1049
all 1050
all 1051
all 1052
all 1053
all 1054
all 1055
v n10
* 1057 1035
= 1058 0
* 1057 1
+ 1060 1021
+ 1061 433
* 1035 1
+ 1063 1025
+ 1064 725
= 1062 1065
v n12
v n11
+ 1067 1068
= 59 1069
imp 1070 89
all 1071
imp 1072 89
imp 729 765
imp 1073 1074
all 1075
+ 1057 1035
= 59 1077
imp 1078 89
all 1079
imp 1080 89
imp 507 765
imp 1081 1082
all 1083
+ 1018 999
= 59 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 797
all 1090
imp 909 1091
imp 957 1092
imp 315 1093
imp 738 1094
imp 1084 1095
imp 1076 1096
imp 1066 1097
imp 987 1098
imp 1020 1099
imp 1059 1100
all 1101
all 1102
all 1103
all 1104
all 1105
all 1106
all 1107
all 1108
all 1109
all 1110
all 1111
imp 998 1034
imp 1041 1113
imp 1029 1114
imp 988 1115
imp 987 1116
imp 1020 1117
all 1118
all 1119
all 1120
all 1121
all 1122
all 1123
all 1124
all 1125
all 1126
imp 1089 766
all 1128
imp 909 1129
imp 957 1130
imp 315 1131
imp 738 1132
imp 1084 1133
imp 1076 1134
imp 1066 1135
imp 987 1136
imp 1020 1137
imp 1059 1138
all 1139
all 1140
all 1141
all 1142
all 1143
all 1144
all 1145
all 1146
all 1147
all 1148
all 1149
= 69 70
imp 1151 114
imp 315 1152
all 1153
all 1154
all 1155
= 316 922
imp 1157 613
imp 264 1158
imp 315 1159
imp 768 1160
imp 893 1161
all 1162
all 1163
all 1164
all 1165
= 260 725
imp 1167 89
all 1168
imp 1169 89
= 260 433
imp 1171 89
all 1172
imp 1173 89
* 433 122
= 1175 1035
= 1026 1018
= 467 999
= 469 725
* 1035 725
* 999 1018
= 1180 1181
imp 1182 1157
imp 1157 1182
imp 1184 89
imp 1183 1185
imp 1186 89
imp 1179 1187
imp 1178 1188
imp 1177 1189
imp 1176 1190
imp 1174 1191
imp 1170 1192
all 1193
all 1194
all 1195
all 1196
all 1197
all 1198
all 1199
all 1200
all 1201
all 1202
imp 1182 613
imp 613 1182
imp 1205 89
imp 1204 1206
imp 1207 89
imp 264 1208
imp 315 1209
imp 768 1210
imp 893 1211
imp 1179 1212
imp 1178 1213
imp 1177 1214
imp 1176 1215
imp 1174 1216
imp 1170 1217
all 1218
all 1219
all 1220
all 1221
all 1222
all 1223
all 1224
all 1225
all 1226
all 1227
* 991 5
* 143 1
+ 1229 1230
+ 467 436
+ 69 316
+ 1232 1233
+ 1231 1234
* 143 5
* 991 1
+ 1236 1237
+ 434 469
+ 158 70
+ 1239 1240
+ 1238 1241
= 1235 1242
all 1243
all 1244
all 1245
all 1246
all 1247
all 1248
imp 1249 89
imp 1228 1250
imp 1251 89
* 1068 1057
= 1253 0
* 1035 1018
= 1255 0
* 999 725
= 1257 0
* 1068 5
* 1035 17
+ 1259 1260
+ 1261 725
* 1057 5
* 1018 17
+ 1263 1264
+ 1265 999
= 1262 1266
v n13
+ 1268 1067
= 59 1269
imp 1270 89
all 1271
imp 1272 89
= 59 999
imp 1274 89
all 1275
imp 1276 89
imp 1277 765
imp 1273 1278
all 1279
+ 1068 1057
= 59 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 1074
all 1286
imp 1179 89
all 1288
imp 1289 89
= 469 433
imp 1291 89
all 1292
imp 1293 89
imp 729 507
imp 1277 1295
all 1296
imp 1297 89
imp 1294 1298
imp 1299 89
imp 1300 89
imp 1290 1301
imp 1302 89
= 536 433
= 158 137
= 59 1036
imp 1306 89
all 1307
imp 1308 89
imp 1309 508
all 1310
imp 1311 89
imp 372 1312
imp 1313 89
imp 1314 89
imp 1089 1315
imp 1316 89
* 122 433
= 59 1318
imp 1319 89
all 1320
imp 1321 89
* 137 725
= 59 1323
imp 1324 89
all 1325
imp 1326 89
imp 1327 249
imp 1309 1328
all 1329
imp 1330 89
imp 1322 1331
imp 1332 89
imp 1333 89
imp 1089 1334
imp 1335 89
* 467 1
* 137 1085
= 1337 1338
imp 1339 89
all 1340
imp 1341 89
* 137 1318
= 1337 1343
imp 1344 89
all 1345
imp 1346 89
* 433 1036
= 59 1348
imp 1349 89
all 1350
imp 1351 89
* 433 1323
= 59 1353
imp 1354 89
all 1355
imp 1356 89
= 59 1026
imp 1358 89
all 1359
imp 1360 89
imp 1357 1361
imp 1352 1362
all 1363
imp 1364 89
imp 1347 1365
imp 1366 89
imp 1367 89
imp 1342 1368
imp 1369 89
imp 1370 89
imp 1336 1371
imp 1372 89
imp 1317 1373
imp 1305 1374
imp 1304 1375
imp 653 1376
imp 1303 1377
imp 1287 1378
imp 1280 1379
imp 1267 1380
imp 1258 1381
imp 1256 1382
imp 1254 1383
all 1384
all 1385
all 1386
all 1387
all 1388
all 1389
all 1390
all 1391
all 1392
all 1393
all 1394
all 1395
hyp
mp 1089 1397 1397
intro 1398
intro 1399
mp 1316 1397 1400
intro 1401
dne 1402
mp 1089 1397 1403
* 122 69
* 137 536
= 1406 1
* 17 158
* 122 156
= 1409 316
refl 1408
law 1411
subst 1410 158 137 1397 1412
* 5 749
= 1 1409
= 1409 1
* 17 929
* 122 744
= 1418 1
* 922 122
* 749 1
* 17 316
= 1421 1422
* 158 1
* 122 59
= 1424 1425
all 1426
spec 86 5 1397
spec 1427 17 1428
spec 1423 122 1429
* 69 122
* 536 137
* 1 137
= 1432 1433
* 1 122
= 316 1435
spec 66 17 1397
spec 1436 5 1437
refl 1431
law 1439
subst 1434 69 922 1438 1440
= 1 1432
* 122 70
= 702 1443
* 137 59
= 1337 1445
all 1446
spec 86 17 1397
spec 1447 5 1448
spec 1444 122 1449
subst 1442 1431 1417 1450 1440
subst 1419 1431 1420 1441 1451
subst 1419 1420 1414 1430 1452
= 469 1433
spec 66 122 1397
spec 1454 5 1455
subst 1410 158 929 1456 1412
subst 1416 1417 1414 1453 1457
subst 1415 1408 1414 1458 1412
* 122 922
* 137 749
= 1461 1
* 5 536
* 17 594
= 1464 70
spec 1454 17 1455
refl 1463
law 1467
subst 1465 536 749 1466 1468
* 929 17
* 744 1
* 17 469
= 1471 1472
spec 1427 122 1428
spec 1473 17 1474
* 158 17
* 156 122
= 1477 1435
refl 1476
law 1479
subst 1478 158 929 1456 1480
= 1 1477
* 156 1
* 137 70
= 1483 1484
* 434 1
* 433 59
= 1486 1487
all 1488
spec 86 122 1397
spec 1489 5 1490
spec 1485 17 1491
subst 1482 1476 1460 1492 1480
subst 1462 1476 1470 1481 1493
subst 1462 1470 1463 1475 1494
subst 1462 1463 1414 1469 1495
= 1406 469
refl 1405
law 1498
subst 1497 69 922 1438 1499
subst 1407 1460 1414 1496 1500
subst 1407 1414 1408 1459 1501
subst 1407 1408 744 1413 1502
= 70 433
imp 1504 89
all 1505
imp 1506 89
= 70 434
imp 1508 89
all 1509
imp 1510 89
imp 1507 1511
spec 795 1 1397
spec 794 122 1513
spec 1512 69 1514
mp 1314 1397 1397
intro 1516
intro 1517
mp 1316 1397 1518
intro 1519
dne 1520
mp 372 1397 1397
intro 1522
intro 1523
mp 1313 1521 1524
intro 1525
dne 1526
mp 372 1515 1527
subst 429 1405 744 1503 1528
mp 1322 1397 1529
imp 729 368
imp 1081 1531
all 1532
imp 1533 89
imp 1507 1534
= 70 1036
imp 1536 89
all 1537
imp 1538 89
imp 1535 89
imp 1540 89
imp 1539 1541
mp 1540 1397 1397
intro 1543
intro 1544
mp 1542 1397 1545
intro 1546
dne 1547
mp 1533 1397 1397
intro 1549
intro 1550
mp 1535 1548 1551
intro 1552
dne 1553
spec 1532 1 1554
mp 1309 1555 1397
* 433 594
= 59 1557
imp 1558 89
all 1559
imp 1560 89
imp 1561 507
imp 507 1561
imp 1563 89
imp 1562 1564
* 433 137
= 59 1566
imp 1567 89
all 1568
imp 1569 89
imp 1570 765
imp 249 1571
all 1572
= 59 986
imp 1574 89
all 1575
imp 1576 89
imp 1577 765
imp 249 1578
all 1579
* 725 1566
= 59 1581
imp 1582 89
all 1583
imp 1584 89
imp 1585 729
imp 729 1585
imp 1587 89
imp 1586 1588
imp 1589 89
imp 1580 1590
* 999 17
= 59 1592
imp 1593 89
all 1594
imp 1595 89
imp 1596 1277
imp 1277 1596
imp 1598 89
imp 1597 1599
imp 1600 89
imp 799 1601
all 1602
spec 811 137 1397
spec 1603 536 1604
spec 1591 1 1605
imp 1081 1571
all 1607
= 70 1077
imp 1609 89
all 1610
imp 1611 89
imp 1285 766
all 1613
imp 1614 768
imp 1612 1615
spec 830 1 1397
spec 829 1085 1617
spec 1616 536 1618
mp 1309 1619 1397
imp 1081 765
imp 1570 1621
all 1622
imp 1577 766
all 1624
imp 1625 1580
spec 833 536 1397
spec 1626 1085 1627
imp 372 1621
all 1629
imp 507 1621
all 1631
imp 729 766
all 1633
imp 507 766
all 1635
imp 1636 1625
imp 1634 1637
imp 1277 766
all 1639
* 999 122
= 59 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 766
all 1646
imp 768 1647
imp 1640 1648
all 1649
spec 955 122 1397
spec 1650 17 1651
spec 1638 1085 1652
imp 1285 765
imp 249 1654
all 1655
imp 1614 1656
spec 833 1085 1397
spec 1657 122 1658
= 156 433
= 594 725
= 436 999
imp 1662 89
all 1663
imp 1664 89
= 436 725
imp 1666 89
all 1667
imp 1668 89
= 59 1018
imp 1670 89
all 1671
imp 1672 89
imp 1277 729
imp 1673 1674
all 1675
imp 1676 89
imp 1669 1677
imp 1678 89
imp 1679 89
imp 1665 1680
imp 1681 89
imp 1073 1278
all 1683
v n14
+ 1685 1268
= 59 1686
imp 1687 89
all 1688
imp 1689 89
imp 1673 765
imp 1690 1691
all 1692
* 1067 17
* 1057 122
+ 1694 1695
+ 1696 999
* 1068 17
* 1035 122
+ 1698 1699
+ 1700 1018
= 1697 1701
* 1067 1068
= 1703 0
* 1268 1067
= 1705 0
* 1268 1
* 1068 137
+ 1707 1708
+ 1709 1018
* 1067 1
* 1057 137
+ 1711 1712
+ 1713 1035
= 1710 1714
v n15
+ 1716 1685
= 59 1717
imp 1718 89
all 1719
imp 1720 89
= 59 1035
imp 1722 89
all 1723
imp 1724 89
imp 1725 765
imp 1721 1726
all 1727
imp 1273 1691
all 1729
* 725 1
= 1731 1018
imp 1732 89
all 1733
imp 1734 89
= 1731 999
imp 1736 89
all 1737
imp 1738 89
imp 1673 1277
imp 1725 1740
all 1741
imp 1742 89
imp 1739 1743
imp 1744 89
imp 1745 89
imp 1735 1746
imp 1747 89
= 1566 999
imp 1666 1287
imp 1749 1750
imp 1170 1751
imp 1748 1752
imp 1730 1753
imp 1728 1754
imp 1715 1755
imp 1256 1756
imp 1254 1757
imp 1706 1758
* 1685 1268
= 1760 0
* 1685 1
* 1067 5
+ 1762 1763
+ 1764 1035
+ 1707 1259
+ 1766 1057
= 1765 1767
v n16
+ 1769 1716
= 59 1770
imp 1771 89
all 1772
imp 1773 89
= 59 1057
imp 1775 89
all 1776
imp 1777 89
imp 1778 765
imp 1774 1779
all 1780
imp 1690 1726
all 1782
* 999 1
= 1784 1035
imp 1785 89
all 1786
imp 1787 89
= 1784 1018
imp 1789 89
all 1790
imp 1791 89
imp 1725 1673
imp 1778 1793
all 1794
imp 1795 89
imp 1792 1796
imp 1797 89
imp 1798 89
imp 1788 1799
imp 1800 89
= 260 999
imp 1802 89
all 1803
imp 1804 89
* 725 5
= 1806 1018
imp 1073 797
all 1808
imp 1736 1809
imp 1807 1810
imp 1805 1811
imp 1801 1812
imp 1783 1813
imp 1781 1814
imp 1768 1815
imp 1059 1816
imp 1704 1817
imp 1761 1818
all 1819
* 1716 1685
= 1821 0
* 1716 1
* 1268 5
+ 1823 1824
+ 1825 1057
+ 1764 1068
= 1826 1827
v n17
+ 1829 1769
= 59 1830
imp 1831 89
all 1832
imp 1833 89
= 59 1068
imp 1835 89
all 1836
imp 1837 89
imp 1838 765
imp 1834 1839
all 1840
imp 1721 1779
all 1842
= 316 1057
imp 1844 89
all 1845
imp 1846 89
= 316 1035
imp 1848 89
all 1849
imp 1850 89
imp 1778 372
imp 1838 1852
all 1853
imp 1854 89
imp 1851 1855
imp 1856 89
imp 1857 89
imp 1847 1858
imp 1859 89
= 69 1035
= 70 1018
imp 1273 797
all 1863
imp 1862 1864
imp 1861 1865
imp 315 1866
imp 1860 1867
imp 1843 1868
imp 1841 1869
imp 1828 1870
imp 1254 1871
imp 1706 1872
imp 1822 1873
all 1874
all 1875
* 1769 1716
= 1877 0
* 1769 1
* 1685 5
+ 1879 1880
+ 1881 1068
+ 1825 1067
= 1882 1883
v n18
+ 1885 1829
= 59 1886
imp 1887 89
all 1888
imp 1889 89
= 59 1067
imp 1891 89
all 1892
imp 1893 89
imp 1894 765
imp 1890 1895
all 1896
imp 1774 1082
all 1898
= 316 1068
imp 1900 89
all 1901
imp 1902 89
imp 1894 730
all 1904
imp 1905 89
imp 724 1906
imp 1907 89
imp 1908 89
imp 1903 1909
imp 1910 89
= 69 1057
imp 1690 797
all 1913
imp 909 1914
imp 1912 1915
imp 315 1916
imp 1911 1917
imp 1899 1918
imp 1897 1919
imp 1884 1920
imp 1704 1921
imp 1761 1922
imp 1878 1923
all 1924
all 1925
all 1926
* 1829 1769
= 1928 0
* 1829 1
* 1716 5
+ 1930 1931
+ 1932 1067
+ 1881 1268
= 1933 1934
v n19
+ 1936 1885
= 59 1937
imp 1938 89
all 1939
imp 1940 89
imp 1941 1074
all 1942
imp 1834 1082
all 1944
imp 1721 797
all 1946
imp 909 1947
imp 957 1948
imp 315 1949
imp 738 1950
imp 1945 1951
imp 1943 1952
imp 1935 1953
imp 1706 1954
imp 1822 1955
imp 1929 1956
all 1957
all 1958
all 1959
all 1960
* 1885 1829
= 1962 0
* 1685 433
= 1964 0
* 1885 1
* 1769 5
+ 1966 1967
+ 1968 433
+ 1932 1685
= 1969 1970
v n20
+ 1972 1936
= 59 1973
imp 1974 89
all 1975
imp 1976 89
imp 1977 1074
all 1978
imp 1890 1082
all 1980
+ 1769 999
= 59 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 797
all 1987
imp 909 1988
imp 957 1989
imp 315 1990
imp 738 1991
imp 1981 1992
imp 1979 1993
imp 1971 1994
imp 1965 1995
imp 1878 1996
imp 1963 1997
all 1998
all 1999
all 2000
all 2001
all 2002
* 1936 1885
= 2004 0
* 1936 1
* 1829 5
+ 2006 2007
+ 2008 433
+ 1968 725
= 2009 2010
v n21
+ 2012 1972
= 59 2013
imp 2014 89
all 2015
imp 2016 89
imp 2017 1074
all 2018
imp 1941 1082
all 2020
imp 2021 1095
imp 2019 2022
imp 2011 2023
imp 987 2024
imp 1929 2025
imp 2005 2026
all 2027
all 2028
all 2029
all 2030
all 2031
all 2032
* 1972 1936
= 2034 0
* 1885 999
= 2036 0
* 1972 1
* 1885 5
+ 2038 2039
+ 2040 433
+ 2006 1025
+ 2042 725
= 2041 2043
v n22
+ 2045 2012
= 59 2046
imp 2047 89
all 2048
imp 2049 89
imp 2050 1074
all 2051
+ 1972 1035
= 59 2053
imp 2054 89
all 2055
imp 2056 89
imp 2057 1082
all 2058
imp 2059 1095
imp 2052 2060
imp 2044 2061
imp 987 2062
imp 2037 2063
imp 2035 2064
all 2065
all 2066
all 2067
all 2068
all 2069
all 2070
all 2071
* 2012 1972
= 2073 0
* 2012 1
+ 2075 1021
+ 2076 433
+ 2038 1025
+ 2078 725
= 2077 2079
v n23
+ 2081 2045
= 59 2082
imp 2083 89
all 2084
imp 2085 89
imp 2086 1074
all 2087
imp 2088 1096
imp 2080 2089
imp 987 2090
imp 1020 2091
imp 2074 2092
all 2093
all 2094
all 2095
all 2096
all 2097
all 2098
all 2099
all 2100
* 2045 1035
= 2102 0
* 2045 1
+ 2104 1021
+ 2105 433
= 2106 1065
v n24
+ 2108 1068
= 59 2109
imp 2110 89
all 2111
imp 2112 89
imp 2113 1074
all 2114
imp 2115 1096
imp 2107 2116
imp 987 2117
imp 1020 2118
imp 2103 2119
all 2120
all 2121
all 2122
all 2123
all 2124
all 2125
all 2126
all 2127
all 2128
spec 1111 1067 1397
spec 2129 1068 2130
spec 2101 1057 2131
spec 2072 1035 2132
spec 2033 1018 2133
spec 2003 999 2134
spec 1961 725 2135
spec 1927 433 2136
spec 1876 137 2137
spec 1820 122 2138
spec 1759 17 2139
mp 1704 2140 1397
mp 1059 2141 1397
mp 1020 2142 1397
mp 1702 2143 1397
mp 1693 2144 1397
mp 1684 2145 1397
mp 1682 2146 1397
mp 1174 2147 1397
mp 1661 2148 1397
mp 1660 2149 1397
mp 1084 1659 2150
mp 1632 1653 2151
imp 1081 813
all 2153
spec 1657 17 1658
imp 1666 1614
imp 1749 2156
imp 1170 2157
imp 1748 2158
imp 1730 2159
imp 1728 2160
imp 1715 2161
imp 1256 2162
imp 1254 2163
imp 1706 2164
imp 1073 766
all 2166
imp 1736 2167
imp 1807 2168
imp 1805 2169
imp 1801 2170
imp 1783 2171
imp 1781 2172
imp 1768 2173
imp 1059 2174
imp 1704 2175
imp 1761 2176
all 2177
imp 1273 766
all 2179
imp 1862 2180
imp 1861 2181
imp 315 2182
imp 1860 2183
imp 1843 2184
imp 1841 2185
imp 1828 2186
imp 1254 2187
imp 1706 2188
imp 1822 2189
all 2190
all 2191
imp 1690 766
all 2193
imp 909 2194
imp 1912 2195
imp 315 2196
imp 1911 2197
imp 1899 2198
imp 1897 2199
imp 1884 2200
imp 1704 2201
imp 1761 2202
imp 1878 2203
all 2204
all 2205
all 2206
imp 1721 766
all 2208
imp 909 2209
imp 957 2210
imp 315 2211
imp 738 2212
imp 1945 2213
imp 1943 2214
imp 1935 2215
imp 1706 2216
imp 1822 2217
imp 1929 2218
all 2219
all 2220
all 2221
all 2222
imp 1986 766
all 2224
imp 909 2225
imp 957 2226
imp 315 2227
imp 738 2228
imp 1981 2229
imp 1979 2230
imp 1971 2231
imp 1965 2232
imp 1878 2233
imp 1963 2234
all 2235
all 2236
all 2237
all 2238
all 2239
imp 2021 1133
imp 2019 2241
imp 2011 2242
imp 987 2243
imp 1929 2244
imp 2005 2245
all 2246
all 2247
all 2248
all 2249
all 2250
all 2251
imp 2059 1133
imp 2052 2253
imp 2044 2254
imp 987 2255
imp 2037 2256
imp 2035 2257
all 2258
all 2259
all 2260
all 2261
all 2262
all 2263
all 2264
imp 2088 1134
imp 2080 2266
imp 987 2267
imp 1020 2268
imp 2074 2269
all 2270
all 2271
all 2272
all 2273
all 2274
all 2275
all 2276
all 2277
imp 2115 1134
imp 2107 2279
imp 987 2280
imp 1020 2281
imp 2103 2282
all 2283
all 2284
all 2285
all 2286
all 2287
all 2288
all 2289
all 2290
all 2291
spec 1149 1067 1397
spec 2292 1068 2293
spec 2278 1057 2294
spec 2265 1035 2295
spec 2252 1018 2296
spec 2240 999 2297
spec 2223 725 2298
spec 2207 433 2299
spec 2192 137 2300
spec 2178 122 2301
spec 2165 17 2302
mp 1704 2303 1397
mp 1059 2304 1397
mp 1020 2305 1397
mp 1702 2306 1397
mp 1693 2307 1397
mp 1684 2308 1397
mp 1682 2309 1397
mp 1174 2310 1397
mp 1661 2311 1397
mp 1660 2312 1397
mp 2154 2155 2313
mp 1630 2152 2314
mp 1623 1628 2315
mp 1608 1620 2316
mp 1573 1606 2317
mp 1562 1397 1397
intro 2319
intro 2320
mp 1565 2318 2321
intro 2322
dne 2323
= 1 1557
= 1557 1
* 137 1175
= 2327 469
refl 1409
law 2329
subst 2328 156 433 1397 2330
* 122 137
* 17 2332
= 1 2327
= 2327 1
= 1343 1
* 749 137
* 2332 1
* 122 469
= 2338 2339
spec 1447 122 1448
spec 2340 137 2341
* 594 433
* 1 433
= 2343 2344
refl 1432
law 2346
subst 2345 536 749 1466 2347
= 1 2343
* 594 1
* 137 316
= 2350 2351
spec 1489 17 1490
spec 2352 137 2353
subst 2349 1432 1418 2354 2347
subst 2336 1432 2337 2348 2355
subst 2336 2337 2333 2342 2356
= 436 2344
spec 66 137 1397
spec 2358 17 2359
subst 2328 156 744 2360 2330
subst 2335 1418 2333 2357 2361
subst 2334 1409 2333 2362 2330
* 433 2332
= 2364 1
* 122 1566
= 2366 316
spec 2358 122 2359
refl 1464
law 2369
subst 2367 594 2332 2368 2370
* 744 122
* 1318 1
* 122 436
= 2373 2374
spec 1447 137 1448
spec 2375 122 2376
* 1175 137
= 2378 1433
refl 1477
law 2380
subst 2379 156 744 2360 2381
= 1 2378
* 1175 1
* 433 316
= 2384 2385
* 1806 1
* 725 59
= 2387 2388
all 2389
spec 86 137 1397
spec 2390 17 2391
spec 2386 122 2392
subst 2383 1477 1461 2393 2381
subst 2365 1477 2372 2382 2394
subst 2365 2372 1464 2377 2395
subst 2365 1464 2333 2371 2396
= 1557 436
refl 1406
law 2399
subst 2398 536 749 1466 2400
subst 2326 1461 2333 2397 2401
subst 2326 2333 1409 2363 2402
subst 2326 1409 1318 2331 2403
subst 2325 1406 1318 2404 2400
subst 429 1318 1406 2405 1397
mp 1561 2324 2406
mp 507 1556 2407
intro 2408
intro 2409
gen 2410
mp 1330 1530 2411
intro 2412
mp 1333 1404 2413
intro 2414
mp 1336 1397 2415
= 70 1323
imp 2417 89
all 2418
imp 2419 89
* 433 999
= 59 2421
imp 2422 89
all 2423
imp 2424 89
imp 2425 368
imp 1081 2426
all 2427
imp 2428 89
imp 2420 2429
imp 2430 89
imp 2431 89
imp 1539 2432
imp 2433 89
* 5 1036
= 923 2435
imp 2436 89
all 2437
imp 2438 89
* 5 1323
= 923 2440
imp 2441 89
all 2442
imp 2443 89
* 17 1077
= 59 2445
imp 2446 89
all 2447
imp 2448 89
* 17 2421
= 59 2450
imp 2451 89
all 2452
imp 2453 89
imp 2454 753
imp 2449 2455
all 2456
imp 2457 89
imp 2444 2458
imp 2459 89
imp 2460 89
imp 2439 2461
imp 2462 89
imp 2434 2463
= 70 2421
imp 2465 89
all 2466
imp 2467 89
* 725 1018
= 59 2469
imp 2470 89
all 2471
imp 2472 89
imp 2473 368
imp 1285 2474
all 2475
imp 2476 89
imp 2468 2477
imp 2478 89
imp 2479 89
imp 1612 2480
imp 2481 89
* 5 1077
= 923 2483
imp 2484 89
all 2485
imp 2486 89
* 5 2421
= 923 2488
imp 2489 89
all 2490
imp 2491 89
* 17 1281
= 59 2493
imp 2494 89
all 2495
imp 2496 89
* 17 2469
= 59 2498
imp 2499 89
all 2500
imp 2501 89
imp 2502 753
imp 2497 2503
all 2504
imp 2505 89
imp 2492 2506
imp 2507 89
imp 2508 89
imp 2487 2509
imp 2510 89
imp 2482 2511
all 2512
= 70 1281
imp 2514 89
all 2515
imp 2516 89
imp 1073 913
all 2518
imp 2519 89
imp 912 2520
imp 2521 89
imp 2522 89
imp 2517 2523
imp 2524 89
* 5 1281
= 923 2526
imp 2527 89
all 2528
imp 2529 89
* 17 1069
= 59 2531
imp 2532 89
all 2533
imp 2534 89
imp 2535 754
all 2536
imp 2537 89
imp 933 2538
imp 2539 89
imp 2540 89
imp 2530 2541
imp 2542 89
imp 2525 2543
all 2544
all 2545
spec 944 1000 1397
spec 2546 744 2547
spec 2513 1 2548
spec 2464 122 2549
mp 1336 2550 2415
mp 1370 2416 2551
intro 2552
intro 2553
intro 2554
intro 2555
intro 2556
intro 2557
intro 2558
intro 2559
intro 2560
intro 2561
intro 2562
intro 2563
gen 2564
gen 2565
gen 2566
gen 2567
gen 2568
gen 2569
gen 2570
gen 2571
gen 2572
gen 2573
gen 2574
gen 2575
mp 1396 1397 2576
imp 729 1082
all 2578
= 469 749
= 137 17
= 122 1
imp 2582 89
imp 2581 2583
imp 2584 89
imp 2580 2585
imp 264 2586
imp 653 2587
imp 826 2588
imp 2579 2589
imp 1277 1074
all 2591
= 436 924
= 433 5
= 137 1
imp 2595 89
imp 2594 2596
imp 2597 89
imp 2593 2598
imp 264 2599
imp 1174 2600
imp 768 2601
imp 2592 2602
all 2603
imp 1673 813
all 2605
= 1731 922
= 725 5
imp 2608 611
imp 2609 89
imp 2607 2610
imp 264 2611
imp 315 2612
imp 768 2613
imp 2606 2614
all 2615
all 2616
spec 1165 122 1397
spec 2617 17 2618
spec 2604 5 2619
spec 2590 1 2620
mp 893 2621 1397
mp 768 2622 1397
mp 315 2623 1397
mp 264 2624 1397
* 725 137
= 2626 1057
* 725 122
= 2628 1035
* 1057 999
* 1018 1035
= 2630 2631
imp 2632 2580
imp 2580 2632
imp 2634 89
imp 2633 2635
imp 2636 89
imp 1662 2637
imp 1177 2638
imp 2629 2639
imp 2627 2640
imp 1170 2641
imp 1805 2642
= 260 1018
imp 2644 89
all 2645
imp 2646 89
* 999 433
= 2648 1068
* 999 137
= 2650 1057
= 1806 1035
* 1068 1018
* 1035 1057
= 2653 2654
imp 2655 2593
imp 2593 2655
imp 2657 89
imp 2656 2658
imp 2659 89
imp 1732 2660
imp 2652 2661
imp 2651 2662
imp 2649 2663
imp 1805 2664
imp 2647 2665
all 2666
= 260 1035
imp 2668 89
all 2669
imp 2670 89
* 1018 725
= 2672 1067
= 1264 1068
= 1025 1057
* 1067 1035
* 1057 1068
= 2676 2677
imp 2678 2607
imp 2607 2678
imp 2680 89
imp 2679 2681
imp 2682 89
imp 1785 2683
imp 2675 2684
imp 2674 2685
imp 2673 2686
imp 2647 2687
imp 2671 2688
all 2689
all 2690
= 260 1057
imp 2692 89
all 2693
imp 2694 89
= 1699 1268
= 1260 1067
= 1021 1068
* 1018 1
= 2699 1057
* 1268 1057
* 1068 1067
= 2701 2702
imp 2703 1157
imp 1157 2703
imp 2705 89
imp 2704 2706
imp 2707 89
imp 2700 2708
imp 2698 2709
imp 2697 2710
imp 2696 2711
imp 2671 2712
imp 2695 2713
all 2714
all 2715
all 2716
= 260 1068
imp 2718 89
all 2719
imp 2720 89
= 1695 1685
* 1057 17
= 2723 1268
= 467 1067
= 469 1068
* 1685 1068
* 1067 1268
= 2727 2728
imp 2729 1157
imp 1157 2729
imp 2731 89
imp 2730 2732
imp 2733 89
imp 2726 2734
imp 2725 2735
imp 2724 2736
imp 2722 2737
imp 1174 2738
imp 2721 2739
all 2740
all 2741
all 2742
all 2743
= 1175 1716
= 1026 1685
= 467 1268
= 469 1067
* 1716 1067
* 1268 1685
= 2749 2750
imp 2751 1157
imp 1157 2751
imp 2753 89
imp 2752 2754
imp 2755 89
imp 2748 2756
imp 2747 2757
imp 2746 2758
imp 2745 2759
imp 1174 2760
imp 1170 2761
all 2762
all 2763
all 2764
all 2765
all 2766
= 1175 1769
= 1026 1716
= 467 1685
* 1769 725
* 1685 1716
= 2771 2772
imp 2773 1157
imp 1157 2773
imp 2775 89
imp 2774 2776
imp 2777 89
imp 1179 2778
imp 2770 2779
imp 2769 2780
imp 2768 2781
imp 1174 2782
imp 1170 2783
all 2784
all 2785
all 2786
all 2787
all 2788
all 2789
= 1175 1829
= 1026 1769
* 1829 725
* 999 1769
= 2793 2794
imp 2795 1157
imp 1157 2795
imp 2797 89
imp 2796 2798
imp 2799 89
imp 1179 2800
imp 1178 2801
imp 2792 2802
imp 2791 2803
imp 1174 2804
imp 1170 2805
all 2806
all 2807
all 2808
all 2809
all 2810
all 2811
all 2812
= 1175 1885
* 1885 725
= 2815 1181
imp 2816 1157
imp 1157 2816
imp 2818 89
imp 2817 2819
imp 2820 89
imp 1179 2821
imp 1178 2822
imp 1177 2823
imp 2814 2824
imp 1174 2825
imp 1170 2826
all 2827
all 2828
all 2829
all 2830
all 2831
all 2832
all 2833
all 2834
spec 1202 1035 1397
spec 2835 1018 2836
spec 2813 999 2837
spec 2790 725 2838
spec 2767 433 2839
spec 2744 137 2840
spec 2717 122 2841
spec 2691 17 2842
spec 2667 5 2843
spec 2643 1 2844
mp 1170 2845 1397
mp 1174 2846 1397
mp 1176 2847 1397
mp 1177 2848 1397
mp 1178 2849 1397
mp 1179 2850 1397
mp 1183 1397 1397
intro 2852
intro 2853
mp 1186 2851 2854
intro 2855
dne 2856
mp 1182 2857 1397
mp 1157 2625 2858
intro 2859
mp 1204 1397 2860
mp 1184 1397 1397
intro 2862
intro 2863
mp 1186 2851 2864
intro 2865
dne 2866
= 467 1
mp 610 1397 1397
intro 2869
intro 2870
mp 612 1397 2871
intro 2872
dne 2873
refl 17
law 2875
subst 310 17 1 2874 2876
refl 59
law 2878
subst 1151 1 17 2877 2879
= 467 64
mp 609 1397 1397
intro 2882
intro 2883
mp 612 1397 2884
intro 2885
dne 2886
refl 316
law 2888
subst 2881 122 5 2887 2889
subst 2868 59 922 2880 2890
mp 1157 2867 2891
intro 2892
mp 1205 2861 2893
intro 2894
intro 2895
intro 2896
intro 2897
intro 2898
intro 2899
intro 2900
intro 2901
intro 2902
intro 2903
intro 2904
gen 2905
gen 2906
gen 2907
gen 2908
gen 2909
gen 2910
gen 2911
gen 2912
gen 2913
gen 2914
mp 1228 1397 2915
* 989 17
+ 2917 1229
+ 1026 1806
+ 536 467
+ 2919 2920
+ 2918 2921
= 2922 1
* 1 17
* 5 433
+ 924 2925
+ 929 2926
+ 922 2927
+ 2344 2928
+ 1433 2929
+ 1435 2930
+ 2924 2931
* 991 17
* 989 5
+ 2933 2934
+ 1022 434
+ 156 158
+ 2936 2937
+ 2935 2938
= 1 2939
= 2939 1
+ 922 924
+ 2344 2942
+ 1435 2943
+ 929 2925
+ 1433 2945
+ 2924 2946
+ 2944 2947
* 5 725
+ 749 739
+ 2949 2950
+ 924 2951
* 17 725
+ 744 2953
+ 2925 2954
+ 929 2955
+ 2952 2956
= 2957 1
+ 2924 2930
+ 1435 2959
+ 929 1
+ 924 2961
+ 924 1
+ 929 2963
= 2962 2964
+ 739 8
+ 739 1
+ 5 2967
= 2966 2968
all 2969
spec 34 1435 1397
spec 2970 2924 2971
spec 2965 2930 2972
+ 2943 2947
+ 1435 2974
+ 2951 2956
+ 924 2976
= 2977 2963
= 2976 1
+ 1433 2928
+ 2924 2980
+ 2344 2981
+ 739 2953
+ 744 2983
+ 749 2984
+ 2925 2985
+ 929 2986
+ 2949 2987
= 2988 1
+ 2344 2980
+ 2924 2990
+ 2949 2986
+ 929 2992
= 2993 2961
+ 2925 1
+ 2949 2995
+ 2949 1
+ 2925 2997
= 2996 2998
* 17 999
+ 3000 8
+ 3000 1
+ 5 3002
= 3001 3003
all 3004
spec 34 2344 1397
spec 3005 1433 3006
spec 2999 2928 3007
refl 2991
law 3009
subst 2994 2990 2930 3008 3010
+ 2949 2961
+ 929 2997
= 3012 3013
spec 3005 2924 3006
spec 3014 2980 3015
subst 2989 2991 2959 3011 3016
+ 2942 2947
+ 2344 3018
+ 2950 2956
+ 2949 3020
= 3021 2997
= 3020 1
+ 1433 2927
+ 2924 3024
+ 922 3025
+ 2925 2984
+ 929 3027
+ 749 3028
= 3029 1
+ 922 3024
+ 2924 3031
+ 749 3027
+ 929 3033
= 3034 2961
+ 749 2995
+ 749 1
+ 2925 3037
= 3036 3038
+ 2332 8
+ 2332 1
+ 5 3041
= 3040 3042
all 3043
spec 34 922 1397
spec 3044 1433 3045
spec 3039 2927 3046
refl 3032
law 3048
subst 3035 3031 2980 3047 3049
+ 749 2961
+ 929 3037
= 3051 3052
spec 3044 2924 3045
spec 3053 3024 3054
subst 3030 3032 2981 3050 3055
+ 924 2947
+ 922 3057
+ 739 2956
+ 749 3059
= 3060 3037
= 3059 1
+ 924 2946
+ 2924 3063
+ 739 2955
+ 929 3065
= 3066 2961
= 3065 1
+ 924 2945
+ 1433 3069
+ 739 2954
+ 2925 3071
= 3072 2995
+ 744 1
+ 739 3074
+ 744 2967
= 3075 3076
* 122 725
+ 3078 8
+ 3078 1
+ 5 3080
= 3079 3081
all 3082
spec 34 924 1397
spec 3083 929 3084
spec 3077 2925 3085
refl 3070
law 3087
subst 3073 3069 2927 3086 3088
+ 739 2995
+ 2925 2967
= 3090 3091
spec 3083 1433 3084
spec 3092 2945 3093
subst 3068 3070 3024 3089 3094
refl 3064
law 3096
subst 3067 3063 3024 3095 3097
+ 739 2961
+ 929 2967
= 3099 3100
spec 3083 2924 3084
spec 3101 2946 3102
subst 3062 3064 3025 3098 3103
refl 3058
law 3105
subst 3061 3057 3025 3104 3106
+ 2950 1
+ 749 2967
= 3108 3109
+ 2332 5
+ 3111 1
= 3112 3040
all 3113
spec 23 922 1397
spec 3114 924 3115
spec 3110 2947 3116
subst 3023 3058 3026 3107 3117
subst 3023 3026 2981 3056 3118
refl 3019
law 3120
subst 3022 3018 2981 3119 3121
+ 2951 1
+ 2949 3108
= 3123 3124
+ 3000 5
+ 3126 1
= 3127 3001
all 3128
spec 23 2344 1397
spec 3129 2942 3130
spec 3125 2947 3131
subst 2979 3019 2982 3122 3132
subst 2979 2982 2959 3017 3133
refl 2975
law 3135
subst 2978 2974 2959 3134 3136
+ 2952 1
+ 924 3123
= 3138 3139
+ 739 5
+ 3141 1
= 3142 2966
all 3143
spec 23 1435 1397
spec 3144 2943 3145
spec 3140 2947 3146
subst 2958 2975 2960 3137 3147
subst 2958 2960 2932 2973 3148
+ 2944 1241
+ 2952 2938
= 3151 3138
= 2938 1
+ 1433 2925
+ 2924 929
+ 3154 3155
+ 2925 2953
+ 929 744
+ 3157 3158
= 3159 1
+ 2924 2945
+ 1433 3161
+ 2925 2961
+ 929 2995
= 3163 3164
+ 2953 8
+ 2953 1
+ 5 3167
= 3166 3168
all 3169
spec 34 1433 1397
spec 3170 2924 3171
spec 3165 2945 3172
+ 2925 3155
+ 1433 3174
+ 2953 3158
+ 2925 3176
= 3177 2995
= 3176 1
+ 2925 929
+ 2924 3180
+ 2953 744
+ 929 3182
= 3183 2961
+ 1 2953
= 3167 3185
spec 15 2925 1397
spec 3186 929 3187
refl 3181
law 3189
subst 3184 3180 2945 3188 3190
+ 2953 2961
+ 929 3167
= 3192 3193
* 122 999
+ 3195 8
+ 3195 1
+ 5 3197
= 3196 3198
all 3199
spec 34 2925 1397
spec 3200 2924 3201
spec 3194 929 3202
subst 3179 3181 3161 3191 3203
refl 3175
law 3205
subst 3178 3174 3161 3204 3206
+ 3157 1
+ 2925 3167
= 3208 3209
+ 2953 5
+ 3211 1
= 3212 3166
all 3213
spec 23 1433 1397
spec 3214 2925 3215
spec 3210 3155 3216
subst 3160 3175 3162 3207 3217
subst 3160 3162 2947 3173 3218
+ 3154 1240
+ 3157 2937
= 3221 3208
= 2937 1
+ 929 2924
+ 1 744
= 3074 3225
spec 15 929 1397
spec 3226 2924 3227
+ 929 70
+ 744 158
= 3230 3074
spec 1436 1 1437
refl 3229
law 3233
subst 3231 70 2924 3232 3234
+ 1 158
= 2937 3236
refl 1240
law 3238
subst 3237 158 929 1456 3239
subst 3223 3229 3224 3235 3240
subst 3223 3224 3155 3228 3241
refl 3220
law 3243
subst 3222 1240 3155 3242 3244
+ 1 2937
= 2938 3246
= 2936 1
+ 2925 1433
spec 3186 1433 3187
+ 2925 469
+ 2953 434
= 3252 3167
spec 2358 1 2359
refl 3251
law 3255
subst 3253 469 1433 3254 3256
+ 1 434
= 2936 3258
* 1 725
= 1731 3260
spec 66 433 1397
spec 3261 5 3262
refl 1239
law 3264
subst 3259 434 2925 3263 3265
subst 3248 3251 3249 3257 3266
subst 3248 3249 3154 3250 3267
refl 1241
law 3269
subst 3247 1239 3154 3268 3270
subst 3153 3220 3156 3245 3271
subst 3153 3156 2947 3219 3272
refl 3150
law 3274
subst 3152 1241 2947 3273 3275
+ 1 2938
= 2939 3277
= 2935 1
+ 1435 2344
+ 2942 3280
+ 924 2949
+ 2950 3282
= 3283 1
+ 2344 924
+ 1435 3285
+ 922 3286
+ 2949 739
+ 924 3288
+ 749 3289
= 3290 1
+ 922 3285
+ 1435 3292
+ 749 3288
+ 924 3294
= 3295 2963
+ 749 2997
+ 2949 3037
= 3297 3298
spec 3044 2344 3045
spec 3299 924 3300
refl 3293
law 3302
subst 3296 3292 2943 3301 3303
+ 749 2963
+ 924 3037
= 3305 3306
spec 3044 1435 3045
spec 3307 3285 3308
subst 3291 3293 2944 3304 3309
+ 924 3280
+ 922 3311
+ 739 3282
+ 749 3313
= 3314 3037
= 3313 1
+ 924 2344
+ 1435 3317
+ 739 2949
+ 924 3319
= 3320 2963
+ 1 739
= 2967 3322
spec 15 924 1397
spec 3323 2344 3324
refl 3318
law 3326
subst 3321 3317 3285 3325 3327
+ 739 2963
+ 924 2967
= 3329 3330
spec 3083 1435 3084
spec 3331 2344 3332
subst 3316 3318 3286 3328 3333
refl 3312
law 3335
subst 3315 3311 3286 3334 3336
spec 3110 3280 3116
subst 3284 3312 3287 3337 3338
subst 3284 3287 2944 3310 3339
+ 2942 1237
+ 2950 2934
= 3342 3108
= 2934 1
+ 122 433
* 3345 1
+ 137 725
* 3347 5
= 3348 1
+ 316 436
+ 467 1806
= 3351 1
+ 1435 436
+ 924 1806
= 3354 2963
spec 3261 1 3262
refl 3353
law 3357
subst 3355 436 2344 3356 3358
+ 1 1806
= 3351 3360
spec 1454 1 1455
refl 3350
law 3363
subst 3361 316 1435 3362 3364
subst 3352 3353 3280 3359 3365
* 3347 1
+ 469 1731
= 3367 3368
+ 433 5
* 3370 1
+ 436 59
= 3371 3372
all 3373
spec 80 122 1397
spec 3374 433 3375
spec 3369 1 3376
subst 3349 3350 3280 3366 3377
= 2934 64
+ 725 1
+ 1 725
= 3380 3381
spec 15 433 1397
spec 3382 122 3383
refl 1237
law 3385
subst 3379 991 3345 3384 3386
subst 3344 3346 3280 3378 3387
refl 3341
law 3389
subst 3343 1237 3280 3388 3390
+ 1 2934
= 2935 3392
= 2933 1
+ 17 137
* 3395 5
* 3345 17
= 3397 1
+ 69 467
+ 536 1026
= 3400 1
+ 922 467
+ 749 1026
= 3403 3037
spec 2358 5 2359
refl 3402
law 3406
subst 3404 467 924 3405 3407
+ 1 1026
= 3400 3409
refl 3399
law 3411
subst 3410 69 922 1438 3412
subst 3401 3402 2942 3408 3413
= 3346 3350
+ 137 5
* 3416 1
+ 469 59
= 3417 3418
all 3419
spec 80 17 1397
spec 3420 137 3421
spec 3415 5 3422
subst 3398 3399 2942 3414 3423
= 2933 2924
+ 433 1
+ 1 433
= 3426 3427
spec 15 137 1397
spec 3428 17 3429
refl 1236
law 3431
subst 3425 143 3395 3430 3432
subst 3394 3396 2942 3424 3433
refl 1238
law 3435
subst 3393 1236 2942 3434 3436
subst 3279 3341 3281 3391 3437
subst 3279 3281 2944 3340 3438
refl 1242
law 3440
subst 3278 1238 2944 3439 3441
subst 2941 3150 2948 3276 3442
subst 2941 2948 2932 3149 3443
subst 2940 1242 2932 3444 3441
+ 2947 2944
+ 2956 2952
= 3447 1
+ 2946 2944
+ 2924 3449
+ 2955 2952
+ 929 3451
= 3452 2961
= 3451 1
+ 1435 2929
+ 1433 3455
+ 2925 2963
+ 924 2995
= 3457 3458
spec 3170 1435 3171
spec 3459 2929 3460
+ 2945 2944
+ 1433 3462
+ 2954 2952
+ 2925 3464
= 3465 2995
= 3464 1
+ 922 2926
+ 2344 3468
+ 1435 3469
+ 929 3470
+ 749 2983
+ 2949 3472
+ 924 3473
+ 744 3474
= 3475 1
+ 929 3469
+ 1435 3477
+ 744 3473
+ 924 3479
= 3480 2963
= 3479 1
+ 929 3468
+ 2344 3483
+ 744 3472
+ 2949 3485
= 3486 2997
+ 744 3037
+ 749 3074
= 3488 3489
+ 1318 8
+ 1318 1
+ 5 3492
= 3491 3493
all 3494
spec 34 929 1397
spec 3495 922 3496
spec 3490 2926 3497
refl 3484
law 3499
subst 3487 3483 2928 3498 3500
+ 744 2997
+ 2949 3074
= 3502 3503
spec 3495 2344 3496
spec 3504 3468 3505
subst 3482 3484 2929 3501 3506
refl 3478
law 3508
subst 3481 3477 2929 3507 3509
+ 744 2963
+ 924 3074
= 3511 3512
spec 3495 1435 3496
spec 3513 3469 3514
subst 3476 3478 3455 3510 3515
+ 2925 2944
+ 929 3517
+ 2953 2952
+ 744 3519
= 3520 3074
= 3519 1
+ 2925 2943
+ 1435 3523
+ 2953 2951
+ 924 3525
= 3526 2963
= 3525 1
+ 2925 2942
+ 2344 3529
+ 2953 2950
+ 2949 3531
= 3532 2997
= 3531 1
+ 2925 924
+ 922 3535
+ 2953 739
+ 749 3537
= 3538 3037
spec 3186 924 3187
refl 3536
law 3541
subst 3539 3535 2926 3540 3542
+ 2953 3037
+ 749 3167
= 3544 3545
spec 3200 922 3201
spec 3546 924 3547
subst 3534 3536 3468 3543 3548
refl 3530
law 3550
subst 3533 3529 3468 3549 3551
+ 2953 2997
+ 2949 3167
= 3553 3554
spec 3200 2344 3201
spec 3555 2942 3556
subst 3528 3530 3469 3552 3557
refl 3524
law 3559
subst 3527 3523 3469 3558 3560
+ 2953 2963
+ 924 3167
= 3562 3563
spec 3200 1435 3201
spec 3564 2943 3565
subst 3522 3524 3470 3561 3566
refl 3518
law 3568
subst 3521 3517 3470 3567 3569
+ 2954 1
+ 744 3167
= 3571 3572
+ 1318 5
+ 3574 1
= 3575 3491
all 3576
spec 23 929 1397
spec 3577 2925 3578
spec 3573 2944 3579
subst 3467 3518 3471 3570 3580
subst 3467 3471 3455 3516 3581
refl 3463
law 3583
subst 3466 3462 3455 3582 3584
+ 2955 1
+ 2925 3571
= 3586 3587
spec 3214 2945 3215
spec 3588 2944 3589
subst 3454 3463 3456 3585 3590
subst 3454 3456 2931 3461 3591
refl 3450
law 3593
subst 3453 3449 2931 3592 3594
+ 2956 1
+ 929 3586
= 3596 3597
+ 744 5
+ 3599 1
+ 744 8
= 3600 3601
all 3602
spec 23 2924 1397
spec 3603 2946 3604
spec 3598 2944 3605
subst 3448 3450 2932 3595 3606
+ 2947 1234
+ 2956 2921
= 3609 3596
= 2921 1
+ 1435 922
+ 3285 3612
+ 924 749
+ 3288 3614
= 3615 1
+ 1435 2942
+ 2344 3617
+ 2949 2963
+ 924 2997
= 3619 3620
spec 3005 1435 3006
spec 3621 2942 3622
+ 924 3612
+ 2344 3624
+ 739 3614
+ 2949 3626
= 3627 2997
= 3626 1
+ 924 922
+ 1435 3630
+ 739 749
+ 924 3632
= 3633 2963
spec 3323 922 3324
refl 3631
law 3636
subst 3634 3630 2942 3635 3637
spec 3331 922 3332
subst 3629 3631 3617 3638 3639
refl 3625
law 3641
subst 3628 3624 3617 3640 3642
+ 3288 1
+ 2949 2967
= 3644 3645
spec 3129 924 3130
spec 3646 3612 3647
subst 3616 3625 3618 3643 3648
subst 3616 3618 2944 3623 3649
+ 3285 1233
+ 3288 2920
= 3652 3644
= 2920 1
+ 922 1435
+ 1 749
= 3037 3656
spec 15 922 1397
spec 3657 1435 3658
+ 922 316
+ 749 467
= 3661 3037
refl 3660
law 3663
subst 3662 316 1435 3362 3664
+ 1 467
= 2920 3666
refl 1233
law 3668
subst 3667 69 922 1438 3669
subst 3654 3660 3655 3665 3670
subst 3654 3655 3612 3659 3671
refl 3651
law 3673
subst 3653 1233 3612 3672 3674
+ 1 2920
= 2921 3676
= 2919 1
+ 924 436
+ 739 1806
= 3680 2967
refl 3679
law 3682
subst 3681 436 2344 3356 3683
= 2919 3360
refl 1232
law 3686
subst 3685 467 924 3405 3687
subst 3678 3679 3317 3684 3688
subst 3678 3317 3285 3325 3689
refl 1234
law 3691
subst 3677 1232 3285 3690 3692
subst 3611 3651 3613 3675 3693
subst 3611 3613 2944 3650 3694
refl 3608
law 3696
subst 3610 1234 2944 3695 3697
+ 1 2921
= 2922 3699
= 2918 1
+ 2924 1433
+ 2945 3702
+ 2954 2945
= 3704 1
+ 2924 3154
+ 929 3706
+ 929 3157
+ 744 3708
= 3709 1
+ 929 3154
+ 2924 3711
+ 744 3157
+ 929 3713
= 3714 2961
+ 744 2995
+ 2925 3074
= 3716 3717
spec 3495 1433 3496
spec 3718 2925 3719
refl 3712
law 3721
subst 3715 3711 2946 3720 3722
+ 744 2961
+ 929 3074
= 3724 3725
spec 3495 2924 3496
spec 3726 3154 3727
subst 3710 3712 2947 3723 3728
+ 2925 3702
+ 929 3730
+ 2953 2945
+ 744 3732
= 3733 3074
= 3732 1
+ 2924 3249
+ 2953 2925
+ 929 3737
= 3738 2961
refl 3736
law 3740
subst 3739 3249 3154 3250 3741
spec 3194 1433 3202
subst 3735 3736 3706 3742 3743
refl 3731
law 3745
subst 3734 3730 3706 3744 3746
spec 3573 3702 3579
subst 3705 3731 3707 3747 3748
subst 3705 3707 2947 3729 3749
+ 2945 1230
+ 2954 1229
= 3752 3571
= 1229 1
* 3395 1
* 3345 5
= 3756 1
+ 70 469
+ 158 434
= 3759 1
+ 2924 469
+ 929 434
= 3762 2961
refl 3761
law 3764
subst 3763 469 1433 3254 3765
= 3759 3258
refl 3758
law 3768
subst 3767 70 2924 3232 3769
subst 3760 3761 3702 3766 3770
spec 3415 1 3422
subst 3757 3758 3702 3771 3772
= 1229 64
refl 1230
law 3775
subst 3774 143 3395 3430 3776
subst 3754 3755 3702 3773 3777
refl 3751
law 3779
subst 3753 1230 3702 3778 3780
+ 1 1229
= 2918 3782
= 2917 1
* 3347 17
= 3785 1
+ 156 1022
= 3787 1
+ 744 1022
= 3789 3074
refl 3762
law 3791
subst 3790 434 2925 3263 3792
+ 1 1022
= 3787 3794
refl 3759
law 3796
subst 3795 158 929 1456 3797
subst 3788 3762 2945 3793 3798
spec 3369 5 3376
subst 3786 3759 2945 3799 3800
= 2917 2924
refl 1229
law 3803
subst 3802 991 3345 3384 3804
subst 3784 3756 2945 3801 3805
refl 1231
law 3807
subst 3783 1229 2945 3806 3808
subst 3701 3751 3703 3781 3809
subst 3701 3703 2947 3750 3810
refl 1235
law 3812
subst 3700 1231 2947 3811 3813
subst 2923 3608 3446 3698 3814
subst 2923 3446 2932 3607 3815
subst 2923 2932 1242 3445 3816
gen 3817
gen 3818
gen 3819
gen 3820
gen 3821
gen 3822
mp 1249 2916 3823
intro 3824
mp 1252 2577 3825
intro 3826
intro 3827
* 1566 316
* 1566 922
= 3829 3830
= 260 986
imp 3832 89
all 3833
imp 3834 89
= 260 1257
imp 3836 89
all 3837
imp 3838 89
* 986 467
* 986 1
= 3840 3841
imp 3842 2868
imp 3839 3843
= 260 1019
imp 3845 89
all 3846
imp 3847 89
* 1257 5
* 1257 1
= 3849 3850
imp 3851 114
imp 3848 3852
all 3853
spec 1155 1566 1397
spec 3854 316 3855
spec 3844 922 3856
= 260 1025
imp 3858 89
all 3859
imp 3860 89
imp 264 3861
imp 1805 3862
spec 864 433 1397
spec 3863 137 3864
mp 1170 3865 1397
mp 1174 3866 1397
mp 3835 3857 3867
= 3840 1
= 2630 1
* 986 749
= 1 3871
= 3871 1
* 467 1026
* 1026 2628
= 3875 1
* 999 1026
* 1018 2628
= 3878 2699
refl 3877
law 3880
subst 3879 1026 1018 1397 3881
* 1 2628
= 3875 3883
refl 3874
law 3885
subst 3884 467 999 1397 3886
subst 3876 3877 1181 3882 3887
* 137 433
* 17 3889
* 5 3890
= 1 3875
* 924 739
* 739 3078
= 3894 1
* 137 739
* 5 3896
* 433 3078
* 17 3898
= 3899 70
= 3898 1
* 744 433
spec 2375 433 2376
* 156 433
* 1175 725
= 3905 3260
refl 3904
law 3907
subst 3906 156 744 2360 3908
= 1 3905
spec 2386 433 2392
subst 3910 3904 3896 3911 3908
subst 3901 3904 3902 3909 3912
subst 3901 3902 3890 3903 3913
refl 3897
law 3915
subst 3900 3896 3890 3914 3916
* 739 1
* 17 436
= 3918 3919
spec 1427 137 1428
spec 3920 739 3921
subst 3895 3897 3891 3917 3922
* 924 1026
* 739 2628
= 3925 3918
spec 3261 17 3262
refl 3924
law 3928
subst 3926 1026 739 3927 3929
subst 3884 467 924 3405 3886
subst 3876 3924 3893 3930 3931
subst 3876 3893 3891 3923 3932
subst 3892 3874 3891 3933 3886
* 3889 922
* 433 725
* 3936 749
= 3937 1
* 5 739
* 137 3939
* 17 3078
* 433 3941
= 3942 1
* 467 739
* 1026 3078
* 1 3078
= 3945 3946
refl 3944
law 3948
subst 3947 467 924 3405 3949
= 1 3945
* 1026 1
* 433 70
= 3952 3953
spec 2390 5 2391
spec 3954 739 3955
subst 3951 3944 3940 3956 3949
subst 3943 3944 3893 3950 3957
subst 3943 3893 3897 3922 3958
subst 3943 3897 3891 3917 3959
* 433 922
* 137 3961
* 725 749
* 433 3963
= 3964 436
= 3963 1
* 5 1026
* 17 2628
= 3968 70
refl 3967
law 3970
subst 3969 1026 739 3927 3971
* 2925 17
* 2953 1
* 17 1731
= 3974 3975
spec 1427 433 1428
spec 3976 17 3977
* 434 17
* 1022 122
= 3980 1435
refl 3979
law 3982
subst 3981 434 2925 3263 3983
= 1 3980
* 1022 1
* 725 70
= 3986 3987
* 1025 1
* 999 59
= 3989 3990
all 3991
spec 86 433 1397
spec 3992 5 3993
spec 3988 17 3994
subst 3985 3979 3961 3995 3983
subst 3966 3979 3973 3984 3996
subst 3966 3973 3967 3978 3997
subst 3966 3967 3939 3972 3998
refl 3962
law 4000
subst 3965 3961 3939 3999 4001
* 3936 1
* 433 1731
= 4003 4004
spec 2390 433 2391
spec 4005 922 4006
subst 3938 3962 3940 4002 4007
subst 3938 3940 3891 3960 4008
* 1 749
= 3871 4010
spec 3261 137 3262
refl 3830
law 4013
subst 4011 1566 3889 4012 4014
subst 3873 3935 3891 4009 4015
subst 3873 3891 3874 3934 4016
subst 3873 3874 1181 3888 4017
subst 3872 3830 1181 4018 4014
subst 3870 1181 3830 4019 1397
* 1175 469
* 2626 434
= 4022 1
* 1035 469
* 1057 434
= 4025 1060
refl 4024
law 4027
subst 4026 469 725 1397 4028
* 1 434
= 4022 4030
refl 4021
law 4032
subst 4031 1175 1035 1397 4033
subst 4023 4024 1180 4029 4034
* 122 3889
* 1 4036
= 1 4022
* 1318 1433
* 1323 2925
= 4040 1
* 1 3889
* 122 4042
* 5 3936
* 137 4044
= 4045 1
* 1435 3889
* 924 1
* 5 469
= 4048 4049
spec 86 1 1397
spec 85 122 4051
spec 4050 3889 4052
* 316 3889
* 467 3936
* 1 3936
= 4055 4056
refl 4054
law 4058
subst 4057 316 1435 3362 4059
= 1 4055
spec 1489 1 1490
spec 1446 3889 4062
subst 4061 4054 4043 4063 4059
subst 4046 4054 4047 4060 4064
subst 4046 4047 4037 4053 4065
* 433 1433
* 122 4067
* 725 2925
* 137 4069
= 4070 469
= 4069 1
* 1 1566
* 5 986
= 4074 59
refl 4073
law 4076
subst 4075 1566 3889 4012 4077
* 2344 137
* 2949 1
* 5 1731
= 4080 4081
spec 85 433 4051
spec 4082 137 4083
* 436 137
* 1806 433
= 4086 2344
refl 4085
law 4088
subst 4087 436 2344 3356 4089
= 1 4086
spec 3992 1 3993
spec 2389 137 4092
subst 4091 4085 4067 4093 4089
subst 4072 4085 4079 4090 4094
subst 4072 4079 4073 4084 4095
subst 4072 4073 4042 4078 4096
refl 4068
law 4098
subst 4071 4067 4042 4097 4099
* 1323 1
* 137 1731
= 4101 4102
spec 1489 433 1490
spec 4103 1433 4104
subst 4041 4068 4043 4100 4105
subst 4041 4043 4037 4066 4106
* 1318 469
* 1323 434
= 4109 4101
refl 4108
law 4111
subst 4110 469 1433 3254 4112
spec 3261 122 3262
subst 4031 1175 1318 4114 4033
subst 4023 4108 4039 4113 4115
subst 4023 4039 4037 4107 4116
subst 4038 4021 4037 4117 4033
* 3889 1435
* 3936 924
= 4120 1
* 1 1318
* 137 4122
* 433 2440
= 4124 1
* 1 1343
* 5 1353
= 4127 59
= 1353 1
* 2332 433
* 3889 1
* 137 436
= 4131 4132
spec 1489 137 1490
spec 4133 433 4134
* 1566 725
= 4136 3260
refl 2343
law 4138
subst 4137 594 2332 2368 4139
= 1 4136
* 1566 1
* 433 469
= 4142 4143
spec 2390 122 2391
spec 4144 433 4145
subst 4141 2343 1343 4146 4139
subst 4129 2343 4130 4140 4147
subst 4129 4130 4036 4135 4148
refl 4126
law 4150
subst 4128 1343 4036 4149 4151
* 1433 1318
* 2925 1
* 5 436
= 4154 4155
spec 85 137 4051
spec 4156 1318 4157
* 469 1318
* 434 1323
* 1 1323
= 4160 4161
refl 4159
law 4163
subst 4162 469 1433 3254 4164
= 1 4160
spec 2390 1 2391
spec 1488 1318 4167
subst 4166 4159 4123 4168 4164
subst 4125 4159 4153 4165 4169
subst 4125 4153 4126 4158 4170
subst 4125 4126 4037 4152 4171
* 433 1435
* 137 4173
* 725 924
* 433 4175
= 4176 436
= 4175 1
* 1 1175
* 5 2626
= 4180 59
refl 4179
law 4182
subst 4181 1175 1318 4114 4183
* 2344 122
spec 4082 122 4083
* 436 122
* 1806 137
= 4188 1433
refl 4187
law 4190
subst 4189 436 2344 3356 4191
= 1 4188
spec 2389 122 4092
subst 4193 4187 4173 4194 4191
subst 4178 4187 4185 4192 4195
subst 4178 4185 4179 4186 4196
subst 4178 4179 4122 4184 4197
refl 4174
law 4199
subst 4177 4173 4122 4198 4200
spec 4005 1435 4006
subst 4121 4174 4123 4201 4202
subst 4121 4123 4037 4172 4203
* 3889 316
* 3936 467
= 4206 4003
refl 4205
law 4208
subst 4207 316 1435 3362 4209
* 1 467
= 3840 4211
refl 3829
law 4213
subst 4212 1566 3889 4012 4214
subst 3869 4205 4119 4210 4215
subst 3869 4119 4037 4204 4216
subst 3869 4037 4021 4118 4217
subst 3869 4021 1180 4035 4218
subst 3869 1180 3830 4020 4219
mp 3831 3868 4220
intro 4221
mp 1183 1397 4222
subst 3842 316 922 1397 4214
subst 3869 3830 1181 4018 4224
= 1 3840
subst 4226 3829 1180 4219 4214
subst 3870 3829 1181 4225 4227
intro 4228
mp 1184 4223 4229
intro 4230
intro 4231
intro 4232
intro 4233
intro 4234
intro 4235
intro 4236
gen 4237
gen 4238
gen 4239
gen 4240
gen 4241
gen 4242
gen 4243
gen 4244
gen 4245
gen 4246
mp 1203 3828 4247
intro 4248
= 749 69
= 2332 316
imp 4251 2595
imp 653 4252
= 467 469
imp 4254 114
imp 1174 4255
all 4256
spec 1155 17 1397
spec 4257 122 4258
spec 4253 5 4259
mp 315 4260 1397
= 2332 1
= 594 1
= 1 536
refl 69
law 4265
subst 4264 69 922 1438 4266
= 594 469
imp 372 2582
imp 898 4269
spec 854 17 1397
spec 4270 1 4271
= 69 316
imp 372 1082
all 4274
imp 507 1074
all 4276
= 536 469
imp 4278 898
imp 4277 4279
imp 729 1278
all 4281
= 467 436
= 436 5
imp 4284 89
all 4285
imp 4286 89
imp 4283 4287
imp 4282 4288
all 4289
imp 1277 813
all 4291
= 434 70
= 1731 5
imp 4294 89
all 4295
imp 4296 89
imp 4293 4297
imp 4292 4298
all 4299
all 4300
spec 903 17 1397
spec 4301 122 4302
spec 4290 5 4303
spec 4280 1 4304
imp 249 1074
all 4306
imp 1634 4307
spec 833 122 1397
spec 4308 17 4309
mp 893 4310 1397
mp 4275 4305 4311
= 536 1
= 1 467
subst 4314 316 922 1397 2889
subst 4313 922 316 4315 1438
mp 4273 4312 4316
mp 406 4272 4317
= 1435 922
imp 368 813
all 4320
= 924 70
imp 4322 429
imp 4321 4323
imp 4273 406
imp 4275 4325
all 4326
spec 903 1 1397
spec 902 5 4328
spec 4327 122 4329
spec 4324 17 4330
imp 826 815
spec 833 5 1397
spec 4332 1 4333
mp 768 4334 1397
mp 799 4331 4335
= 924 1
subst 4314 316 1435 3362 2889
subst 4337 316 922 1397 4338
mp 4319 4336 4339
mp 368 4318 4340
refl 536
law 4342
subst 4268 17 1 4341 4343
subst 4263 316 922 1397 4344
subst 4263 922 69 4267 4345
= 1 594
subst 4347 536 749 1466 4343
subst 4262 536 69 4346 4348
mp 4250 4261 4349
mp 609 1397 4350
mp 610 4351 4341
intro 4352
intro 4353
intro 4354
intro 4355
intro 4356
intro 4357
gen 4358
gen 4359
gen 4360
gen 4361
mp 1166 4249 4362
intro 4363
= 8 122
imp 4365 89
all 4366
imp 4367 89
imp 4368 610
imp 131 4369
spec 224 5 1397
spec 4370 1 4371
imp 344 89
spec 873 1 1397
spec 872 5 4374
= 2924 922
s 929
+ 4377 1
= 4378 749
imp 4379 89
all 4380
imp 4381 89
s 744
+ 4383 1
= 4384 5
imp 4385 89
all 4386
imp 4387 89
= 929 1
imp 4389 89
imp 4388 4390
spec 199 2924 1397
spec 4391 922 4392
= 123 122
imp 4394 89
all 4395
imp 4396 89
= 179 122
imp 4398 89
all 4399
imp 4400 89
= 138 5
imp 4402 89
all 4403
imp 4404 89
= 4384 158
imp 4406 89
all 4407
imp 4408 89
imp 4405 4409
imp 653 4410
imp 4401 4411
= 589 137
imp 4413 89
all 4414
imp 4415 89
s 536
+ 4417 1
= 4418 467
imp 4419 89
all 4420
imp 4421 89
imp 118 4422
imp 340 4423
imp 4416 4424
all 4425
spec 890 1 1397
spec 889 5 4427
spec 4426 17 4428
spec 4412 17 4429
mp 344 4430 1397
mp 315 4431 1397
spec 107 17 1397
mp 4397 4432 4433
mp 4382 4393 4434
= 1 749
= 749 1
subst 4313 70 2924 3232 1397
subst 4437 69 2924 4438 4267
refl 922
law 4440
subst 4436 922 2924 4439 4441
mp 4376 4435 4442
intro 4443
mp 4373 4375 4444
mp 118 4372 4445
= 589 5
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
imp 4451 4368
spec 873 5 1397
spec 4452 1 4453
= 922 2924
s 749
+ 4456 1
= 4457 929
imp 4458 89
all 4459
imp 4460 89
s 2332
+ 4462 1
= 4463 5
imp 4464 89
all 4465
imp 4466 89
imp 4437 89
imp 4467 4468
spec 199 922 1397
spec 4469 2924 4470
= 589 17
imp 4472 89
all 4473
imp 4474 89
= 4463 69
imp 4476 89
all 4477
imp 4478 89
imp 4405 4479
imp 653 4480
imp 4475 4481
+ 569 1
= 4483 122
imp 4484 89
all 4485
imp 4486 89
s 1026
+ 4488 1
= 4489 158
imp 4490 89
all 4491
imp 4492 89
imp 118 4493
imp 340 4494
imp 4487 4495
all 4496
all 4497
spec 890 5 1397
spec 4498 1 4499
spec 888 17 4500
spec 4482 17 4501
mp 196 4502 1397
mp 315 4503 1397
mp 4397 4504 4433
mp 4461 4471 4505
mp 4455 4506 4439
intro 4507
mp 871 4454 4508
mp 214 4446 4509
intro 4510
intro 4511
gen 4512
gen 4513
gen 4514
mp 1156 4364 4515
intro 4516
spec 1286 1 1397
* 1077 122
= 59 4519
imp 4520 89
all 4521
imp 4522 89
imp 4523 1081
imp 1081 4523
imp 4525 89
imp 4524 4526
imp 249 1082
all 4528
* 1281 137
= 59 4530
imp 4531 89
all 4532
imp 4533 89
imp 4534 1285
imp 1285 4534
imp 4536 89
imp 4535 4537
imp 4538 89
imp 4529 4539
* 1069 17
= 59 4541
imp 4542 89
all 4543
imp 4544 89
imp 4545 1073
imp 1073 4545
imp 4547 89
imp 4546 4548
imp 4549 89
imp 799 4550
all 4551
spec 811 1036 1397
spec 4552 17 4553
spec 4540 1 4554
imp 826 768
imp 912 4556
spec 829 5 1617
spec 4557 17 4558
mp 249 4559 1397
imp 372 797
all 4561
imp 1636 4529
spec 833 17 1397
spec 4563 5 4564
imp 1291 1636
imp 1661 4566
imp 1174 4567
imp 1682 4568
= 434 999
imp 1666 768
imp 4570 4571
imp 1170 4572
imp 1748 4573
all 4574
= 316 1018
imp 4576 89
all 4577
imp 4578 89
imp 1725 372
imp 1778 4580
all 4581
imp 4582 89
imp 4579 4583
imp 4584 89
imp 4585 89
imp 1851 4586
imp 4587 89
= 69 1018
= 70 999
imp 4590 768
imp 4589 4591
imp 315 4592
imp 4588 4593
all 4594
all 4595
imp 1838 730
all 4597
imp 4598 89
imp 724 4599
imp 4600 89
imp 4601 89
imp 1847 4602
imp 4603 89
imp 1861 958
imp 315 4605
imp 4604 4606
all 4607
all 4608
all 4609
spec 965 433 1397
spec 4610 137 4611
spec 4596 122 4612
spec 4575 17 4613
spec 4569 5 4614
mp 1303 4615 1397
mp 653 4616 1397
mp 1304 4617 1397
mp 1305 4618 1397
mp 4562 4565 4619
mp 4321 4560 4620
mp 815 4555 4621
mp 4524 1397 1397
intro 4623
intro 4624
mp 4527 4622 4625
intro 4626
dne 4627
* 1269 122
= 59 4629
imp 4630 89
all 4631
imp 4632 89
imp 1309 4534
imp 4633 4634
imp 1702 4635
imp 1020 4636
imp 1059 4637
imp 1704 4638
+ 1824 1708
+ 4640 1018
+ 1763 1712
+ 4642 1035
= 4641 4643
* 1686 17
= 59 4645
imp 4646 89
all 4647
imp 4648 89
* 1069 433
= 59 4650
imp 4651 89
all 4652
imp 4653 89
imp 1081 4654
imp 4649 4655
imp 4644 4656
imp 1256 4657
imp 1254 4658
imp 1706 4659
all 4660
+ 1880 1694
+ 4662 1035
+ 1824 1698
+ 4664 1057
= 4663 4665
* 1717 17
= 59 4667
imp 4668 89
all 4669
imp 4670 89
imp 1285 4633
imp 4671 4672
imp 4666 4673
imp 1059 4674
imp 1704 4675
imp 1761 4676
all 4677
all 4678
* 1068 122
= 4680 0
* 1268 17
+ 1931 4682
+ 4683 122
+ 4662 1068
= 4684 4685
* 1770 17
= 59 4687
imp 4688 89
all 4689
imp 4690 89
+ 1067 137
= 59 4692
imp 4693 89
all 4694
imp 4695 89
* 1686 122
= 59 4697
imp 4698 89
all 4699
imp 4700 89
imp 4696 4701
imp 4691 4702
imp 4686 4703
imp 4681 4704
imp 1706 4705
imp 1822 4706
all 4707
all 4708
all 4709
* 1685 17
+ 1967 4711
+ 4712 122
+ 4683 137
= 4713 4714
* 1830 17
= 59 4716
imp 4717 89
all 4718
imp 4719 89
* 1717 122
= 59 4721
imp 4722 89
all 4723
imp 4724 89
imp 998 4725
imp 4720 4726
imp 4715 4727
imp 988 4728
imp 1761 4729
imp 1878 4730
all 4731
all 4732
all 4733
all 4734
* 1716 433
= 4736 0
* 1716 17
+ 2007 4738
+ 4739 122
+ 1967 1026
+ 4741 137
= 4740 4742
* 1886 17
= 59 4744
imp 4745 89
all 4746
imp 4747 89
+ 1769 725
* 4749 122
= 59 4750
imp 4751 89
all 4752
imp 4753 89
imp 998 4754
imp 4748 4755
imp 4743 4756
imp 988 4757
imp 4737 4758
imp 1929 4759
all 4760
all 4761
all 4762
all 4763
all 4764
+ 2039 1022
+ 4766 122
+ 2007 1026
+ 4768 137
= 4767 4769
* 1937 17
= 59 4771
imp 4772 89
all 4773
imp 4774 89
imp 4775 1113
imp 4770 4776
imp 988 4777
imp 987 4778
imp 1963 4779
all 4780
all 4781
all 4782
all 4783
all 4784
all 4785
* 1936 999
= 4787 0
* 1936 5
+ 4789 1022
+ 4790 122
= 4791 1028
+ 1972 1018
* 4793 17
= 59 4794
imp 4795 89
all 4796
imp 4797 89
imp 4798 1113
imp 4792 4799
imp 988 4800
imp 987 4801
imp 4788 4802
all 4803
all 4804
all 4805
all 4806
all 4807
all 4808
all 4809
spec 1126 1068 1397
spec 4810 1057 4811
spec 4786 1035 4812
spec 4765 1018 4813
spec 4735 999 4814
spec 4710 725 4815
spec 4679 17 4816
spec 4661 5 4817
spec 4639 1 4818
mp 1254 4819 1397
mp 1256 4820 1397
mp 1258 4821 1397
mp 1267 4822 1397
* 1281 5
= 2531 1
* 5 1057
* 5 1068
+ 4826 4827
= 1 4541
= 4541 1
+ 1057 1068
* 4831 5
+ 1068 1067
* 4833 17
= 4834 1
+ 1263 1259
+ 1698 1694
= 4837 1
+ 4826 1259
* 17 1068
+ 4840 1694
+ 4840 1
= 4841 4842
* 1 1067
= 1711 4844
spec 66 1068 1397
spec 4845 5 4846
refl 4839
law 4848
subst 4843 1259 4827 4847 4849
+ 1 1694
= 4837 4851
* 1068 1
* 1 1068
= 4853 4854
spec 66 1057 1397
spec 4855 5 4856
refl 4836
law 4858
subst 4852 1263 4826 4857 4859
subst 4838 4839 4828 4850 4860
* 4833 1
+ 4853 1711
= 4862 4863
+ 1067 5
* 4865 1
+ 1711 59
= 4866 4867
all 4868
spec 80 1057 1397
spec 4869 1068 4870
spec 4864 5 4871
subst 4835 4836 4828 4861 4872
= 4541 2924
+ 1067 1
+ 1 1067
= 4875 4876
spec 15 1068 1397
spec 4877 1057 4878
refl 4824
law 4880
subst 4874 1281 4831 4879 4881
subst 4830 4832 4828 4873 4882
subst 4829 4824 4828 4883 4881
* 5 4831
+ 1068 1
* 17 4886
+ 4840 70
= 4887 4888
* 122 8
+ 158 316
= 4890 4891
all 4892
spec 74 5 1397
spec 4893 1057 4894
spec 4889 1068 4895
= 2531 70
refl 2526
law 4898
subst 4897 1281 4831 4879 4899
subst 4825 4885 4828 4896 4900
subst 4825 4828 4824 4884 4901
= 70 158
imp 4903 89
all 4904
imp 4905 89
imp 912 4906
spec 794 5 1513
spec 4907 1281 4908
mp 249 4909 1397
subst 429 2526 4824 4902 4910
mp 4545 4823 4911
mp 1089 4912 1397
mp 4523 4628 4913
mp 1081 4518 4914
= 1 156
refl 158
law 4917
subst 4916 158 929 1456 4918
spec 4907 122 4908
mp 249 4920 1397
subst 429 929 158 4919 4921
subst 429 158 137 1397 4922
mp 507 4915 4923
intro 4924
intro 4925
gen 4926
intro 4927
intro 4928
intro 4929
intro 4930
intro 4931
intro 4932
intro 4933
intro 4934
intro 4935
intro 4936
gen 4937
gen 4938
gen 4939
gen 4940
gen 4941
gen 4942
gen 4943
gen 4944
gen 4945
gen 4946
gen 4947
mp 1150 4517 4948
intro 4949
+ 1022 1026
+ 725 433
* 4952 17
+ 1641 2628
= 4954 1
= 1 1030
= 1030 1
+ 433 725
* 4958 17
+ 725 999
* 4960 122
= 4961 1
+ 1026 1022
+ 2628 1641
= 4964 1
+ 739 1022
+ 3078 1641
= 4967 3080
* 1 999
= 1784 4969
spec 66 725 1397
spec 4970 17 4971
refl 4966
law 4973
subst 4968 1022 2953 4972 4974
+ 1 1641
= 4964 4976
refl 4963
law 4978
subst 4977 1026 739 3927 4979
subst 4965 4966 2983 4975 4980
* 4960 1
+ 1731 1784
= 4982 4983
+ 999 5
* 4985 1
+ 1784 59
= 4986 4987
all 4988
spec 80 433 1397
spec 4989 725 4990
spec 4984 17 4991
subst 4962 4963 2983 4981 4992
= 1030 1435
+ 999 1
+ 1 999
= 4995 4996
spec 15 725 1397
spec 4997 433 4998
refl 4953
law 5000
subst 4994 4952 4958 4999 5001
subst 4957 4959 2983 4993 5002
subst 4956 4953 2983 5003 5001
+ 1 3195
= 3197 5005
spec 15 2953 1397
spec 5006 739 5007
+ 2953 1026
+ 3195 2628
= 5010 3197
refl 5009
law 5012
subst 5011 1026 739 3927 5013
+ 1 2628
= 4954 5015
refl 4951
law 5017
subst 5016 1022 2953 4972 5018
subst 4955 5009 3537 5014 5019
subst 4955 3537 2983 5008 5020
subst 4955 2983 4953 5004 5021
+ 1260 1264
= 59 5023
imp 5024 89
all 5025
imp 5026 89
+ 1022 1021
+ 5028 122
+ 1026 1025
+ 5030 137
= 5029 5031
* 1021 1025
= 5033 0
* 1022 1026
= 5035 0
* 1641 2628
= 5037 0
* 1260 1264
= 5039 0
= 1566 0
+ 1641 1260
+ 5042 137
+ 2628 1264
+ 5044 433
= 5043 5045
+ 1695 1699
= 59 5047
imp 5048 89
all 5049
imp 5050 89
= 59 4952
imp 5052 89
all 5053
imp 5054 89
* 1018 137
+ 5056 2650
= 59 5057
imp 5058 89
all 5059
imp 5060 89
imp 5055 5061
imp 5051 5062
imp 5046 5063
imp 5041 5064
imp 5040 5065
imp 5038 5066
* 5056 2650
= 5068 0
* 1695 1699
= 5070 0
= 1806 0
+ 5056 1695
+ 5073 5
+ 2650 1699
+ 5075 725
= 5074 5076
+ 1708 1712
= 59 5078
imp 5079 89
all 5080
imp 5081 89
+ 999 17
= 59 5083
imp 5084 89
all 5085
imp 5086 89
* 1035 433
* 1018 433
+ 5088 5089
= 59 5090
imp 5091 89
all 5092
imp 5093 89
imp 5087 5094
imp 5082 5095
imp 5077 5096
imp 5072 5097
imp 5071 5098
imp 5069 5099
all 5100
* 5088 5089
= 5102 0
* 1708 1712
= 5104 0
+ 5088 1708
+ 5106 5
+ 5089 1712
+ 5108 17
= 5107 5109
* 1067 433
* 1068 433
+ 5111 5112
= 59 5113
imp 5114 89
all 5115
imp 5116 89
* 1057 725
+ 5118 1180
= 59 5119
imp 5120 89
all 5121
imp 5122 89
imp 977 5123
imp 5117 5124
imp 5110 5125
imp 972 5126
imp 5105 5127
imp 5103 5128
all 5129
all 5130
* 5118 1180
= 5132 0
* 5111 122
= 5134 0
+ 5118 5111
+ 5136 5
+ 1180 122
+ 5138 17
= 5137 5139
* 1268 725
+ 5141 137
= 59 5142
imp 5143 89
all 5144
imp 5145 89
* 1068 999
+ 5147 2630
= 59 5148
imp 5149 89
all 5150
imp 5151 89
imp 977 5152
imp 5146 5153
imp 5140 5154
imp 972 5155
imp 5135 5156
imp 5133 5157
all 5158
all 5159
all 5160
* 5147 2630
= 5162 0
+ 5147 137
+ 5164 5
+ 2630 122
+ 5166 17
= 5165 5167
* 1067 1018
+ 5169 2653
= 59 5170
imp 5171 89
all 5172
imp 5173 89
imp 977 5174
imp 998 5175
imp 5168 5176
imp 972 5177
imp 988 5178
imp 5163 5179
all 5180
all 5181
all 5182
all 5183
* 5169 433
= 5185 0
+ 5169 137
+ 5187 5
= 5188 992
* 1268 1035
+ 5190 725
= 59 5191
imp 5192 89
all 5193
imp 5194 89
imp 977 5195
imp 998 5196
imp 5189 5197
imp 972 5198
imp 988 5199
imp 5186 5200
all 5201
all 5202
all 5203
all 5204
all 5205
spec 1016 1022 1397
spec 5206 1026 5207
spec 5184 1021 5208
spec 5161 1025 5209
spec 5131 137 5210
spec 5101 122 5211
spec 5067 1 5212
= 5037 1
* 17 17
* 986 5215
* 122 122
* 1257 5217
= 5218 1
* 0 5215
spec 49 5215 1397
* 1 5217
= 5218 5222
refl 5216
law 5224
subst 5223 986 0 1397 5225
subst 5219 5220 0 5221 5226
* 17 3936
* 17 5228
= 1 5218
* 3936 5215
* 725 999
* 5232 5217
= 5233 1
* 17 2953
* 433 5235
* 122 3195
* 725 5237
= 5238 1
* 433 2953
* 17 5240
* 725 3195
* 122 5242
= 5243 316
= 5242 1
* 739 725
* 3078 1
* 122 1731
= 5247 5248
spec 1447 433 1448
spec 5249 725 5250
* 1026 725
* 2628 999
= 5253 4969
refl 5252
law 5255
subst 5254 1026 739 3927 5256
= 1 5253
* 2628 1
* 725 316
= 5259 5260
spec 3992 17 3993
spec 5261 725 5262
subst 5258 5252 5240 5263 5256
subst 5245 5252 5246 5257 5264
subst 5245 5246 5228 5251 5265
refl 5241
law 5267
subst 5244 5240 5228 5266 5268
* 739 2953
spec 5249 2953 5250
* 1026 2953
* 2628 3195
* 1 3195
= 5273 5274
refl 5272
law 5276
subst 5275 1026 739 3927 5277
= 1 5273
spec 5261 2953 5262
subst 5279 5272 5236 5280 5277
subst 5239 5272 5270 5278 5281
subst 5239 5270 5241 5271 5282
subst 5239 5241 5229 5269 5283
* 725 5215
* 433 5285
* 999 5217
* 725 5287
= 5288 1731
= 5287 1
* 17 1022
* 122 1641
= 5292 316
refl 5291
law 5294
subst 5293 1022 2953 4972 5295
* 2953 17
* 3195 1
* 122 1784
= 5298 5299
spec 1447 725 1448
spec 5300 17 5301
* 1022 17
* 1641 122
= 5304 1435
refl 5303
law 5306
subst 5305 1022 2953 4972 5307
= 1 5304
* 1641 1
* 999 316
= 5310 5311
* 1021 1
* 1018 59
= 5313 5314
all 5315
spec 86 725 1397
spec 5316 17 5317
spec 5312 17 5318
subst 5309 5303 5285 5319 5307
subst 5290 5303 5297 5308 5320
subst 5290 5297 5291 5302 5321
subst 5290 5291 5235 5296 5322
refl 5286
law 5324
subst 5289 5285 5235 5323 5325
* 5232 1
* 725 1784
= 5327 5328
spec 3992 725 3993
spec 5329 5215 5330
subst 5234 5286 5236 5326 5331
subst 5234 5236 5229 5284 5332
spec 4970 433 4971
subst 5223 986 3936 5334 5225
subst 5219 5231 5229 5333 5335
subst 5230 5216 5229 5336 5225
* 2953 739
* 3195 3078
= 5339 1
* 725 739
* 17 5341
* 999 3078
* 122 5343
= 5344 316
= 5343 1
* 17 986
* 122 1257
= 5348 316
refl 5347
law 5350
subst 5349 986 3936 5334 5351
* 2953 433
spec 5300 433 5301
* 1022 433
* 1641 725
= 5356 3260
refl 5355
law 5358
subst 5357 1022 2953 4972 5359
= 1 5356
spec 5312 433 5318
subst 5361 5355 5341 5362 5359
subst 5346 5355 5353 5360 5363
subst 5346 5353 5347 5354 5364
subst 5346 5347 5228 5352 5365
refl 5342
law 5367
subst 5345 5341 5228 5366 5368
spec 5300 739 5301
subst 5340 5342 5229 5369 5370
* 2953 1026
* 3195 2628
= 5373 5298
refl 5372
law 5375
subst 5374 1026 739 3927 5376
= 5037 3883
refl 5035
law 5379
subst 5378 1022 2953 4972 5380
subst 5214 5372 5338 5377 5381
subst 5214 5338 5229 5371 5382
subst 5214 5229 5216 5337 5383
subst 5214 5216 0 5227 5384
mp 5036 5213 5385
= 5039 1
* 5 5
* 1019 5388
* 1255 5215
= 5390 1
* 0 5388
spec 49 5388 1397
* 1 5215
= 5390 5394
refl 5389
law 5396
subst 5395 1019 0 1397 5397
subst 5391 5392 0 5393 5398
* 5 1181
* 5 5400
= 1 5390
* 1181 5388
* 2631 5215
= 5404 1
* 5 1018
* 5 5406
* 999 5407
* 17 1035
* 17 5409
* 1018 5410
= 5411 1
* 999 5406
* 5 5413
* 1018 5409
* 17 5415
= 5416 70
= 5415 1
* 5 999
* 5419 1018
* 17 1018
* 5421 1
* 17 2699
= 5422 5423
spec 1427 999 1428
spec 5424 1018 5425
* 1025 1018
* 1264 1035
* 1 1035
= 5428 5429
* 1 1018
= 2699 5431
spec 66 999 1397
spec 5432 5 5433
refl 5427
law 5435
subst 5430 1025 5419 5434 5436
= 1 5428
* 1264 1
* 1018 70
= 5439 5440
* 1035 5
* 5442 1
* 1035 59
= 5443 5444
all 5445
spec 86 999 1397
spec 5446 5 5447
spec 5441 1018 5448
subst 5438 5427 5413 5449 5436
subst 5418 5427 5420 5437 5450
subst 5418 5420 5400 5426 5451
refl 5414
law 5453
subst 5417 5413 5400 5452 5454
* 5419 5406
spec 5424 5406 5425
* 1025 5406
* 1264 5409
* 1 5409
= 5459 5460
refl 5458
law 5462
subst 5461 1025 5419 5434 5463
= 1 5459
spec 5441 5406 5448
subst 5465 5458 5408 5466 5463
subst 5412 5458 5456 5464 5467
subst 5412 5456 5414 5457 5468
subst 5412 5414 5401 5455 5469
* 1018 5388
* 999 5471
* 1035 5215
* 1018 5473
= 5474 2699
= 5473 1
* 5 1021
* 17 1260
= 5478 70
= 1063 5429
spec 66 1018 1397
spec 5480 5 5481
refl 5477
law 5483
subst 5479 1021 5406 5482 5484
* 5406 5
* 5409 1
* 17 1063
= 5487 5488
spec 1427 1018 1428
spec 5489 5 5490
* 1021 5
* 1260 17
= 5493 2924
refl 5492
law 5495
subst 5494 1021 5406 5482 5496
= 1 5493
* 1260 1
* 1035 70
= 5499 5500
* 1263 1
* 1057 59
= 5502 5503
all 5504
spec 86 1018 1397
spec 5505 5 5506
spec 5501 5 5507
subst 5498 5492 5471 5508 5496
subst 5476 5492 5486 5497 5509
subst 5476 5486 5477 5491 5510
subst 5476 5477 5407 5485 5511
refl 5472
law 5513
subst 5475 5471 5407 5512 5514
* 2631 1
* 1018 1063
= 5516 5517
spec 5446 1018 5447
spec 5518 5388 5519
subst 5405 5472 5408 5515 5520
subst 5405 5408 5401 5470 5521
spec 5480 999 5481
subst 5395 1019 1181 5523 5397
subst 5391 5403 5401 5522 5524
subst 5402 5389 5401 5525 5397
* 5406 5419
* 5409 5421
= 5528 1
* 1018 5419
* 5 5530
* 1035 5421
* 17 5532
= 5533 70
= 5532 1
* 5 1019
* 17 1255
= 5537 70
refl 5536
law 5539
subst 5538 1019 1181 5523 5540
* 5406 999
spec 5489 999 5490
* 1021 999
* 1260 1018
= 5545 5431
refl 5544
law 5547
subst 5546 1021 5406 5482 5548
= 1 5545
spec 5501 999 5507
subst 5550 5544 5530 5551 5548
subst 5535 5544 5542 5549 5552
subst 5535 5542 5536 5543 5553
subst 5535 5536 5400 5541 5554
refl 5531
law 5556
subst 5534 5530 5400 5555 5557
spec 5489 5419 5490
subst 5529 5531 5401 5558 5559
* 5406 1025
* 5409 1264
= 5562 5487
refl 5561
law 5564
subst 5563 1025 5419 5434 5565
* 1 1264
= 5039 5567
refl 5033
law 5569
subst 5568 1021 5406 5482 5570
subst 5387 5561 5527 5566 5571
subst 5387 5527 5401 5560 5572
subst 5387 5401 5389 5526 5573
subst 5387 5389 0 5399 5574
mp 5034 5386 5575
mp 988 5576 1397
= 5043 1
+ 1260 1641
+ 5579 137
= 5580 1
+ 1264 2628
+ 5582 433
= 5583 1
+ 739 137
+ 5419 5585
= 1 5045
= 5045 1
+ 5419 739
+ 5589 137
+ 5421 3078
+ 5591 1
+ 5421 3080
= 5592 5593
* 122 1035
+ 5595 5
+ 5596 1
+ 5595 8
= 5597 5598
all 5599
spec 23 5419 1397
spec 5600 739 5601
spec 5594 137 5602
= 5045 3427
= 5044 1
+ 739 5419
+ 1 3078
= 3080 5607
spec 15 739 1397
spec 5608 5419 5609
+ 739 1025
+ 3078 1264
= 5612 3080
refl 5611
law 5614
subst 5613 1025 5419 5434 5615
+ 1 1264
= 5044 5617
refl 5030
law 5619
subst 5618 1026 739 3927 5620
subst 5605 5611 5606 5616 5621
subst 5605 5606 5589 5610 5622
refl 5031
law 5624
subst 5604 5030 5589 5623 5625
subst 5588 5590 5586 5603 5626
subst 5587 5031 5586 5627 5625
= 5583 3427
= 5582 1
+ 5419 1026
+ 5421 2628
+ 5421 1
= 5632 5633
refl 5631
law 5635
subst 5634 1026 739 3927 5636
= 5582 5015
refl 1027
law 5639
subst 5638 1025 5419 5434 5640
subst 5630 5631 5589 5637 5641
refl 1028
law 5643
subst 5629 1027 5589 5642 5644
subst 5584 5590 5586 5603 5645
subst 5584 5586 5031 5628 5646
subst 5581 1028 5031 5647 1397
+ 2953 122
+ 5406 5649
= 1 5580
+ 5406 2953
+ 5652 122
+ 5409 3195
+ 5654 1
+ 5409 3197
= 5655 5656
* 122 1057
+ 5658 5
+ 5659 1
+ 5658 8
= 5660 5661
all 5662
spec 23 5406 1397
spec 5663 2953 5664
spec 5657 122 5665
+ 1 137
= 5580 5667
= 5579 1
+ 5406 1022
+ 5409 1641
+ 5409 1
= 5671 5672
refl 5670
law 5674
subst 5673 1022 2953 4972 5675
= 5579 4976
refl 1023
law 5678
subst 5677 1021 5406 5482 5679
subst 5669 5670 5652 5676 5680
refl 1024
law 5682
subst 5668 1023 5652 5681 5683
subst 5581 5653 5650 5666 5684
subst 5651 1024 5650 5685 5683
= 5043 5667
= 5042 1
+ 2953 5406
spec 5006 5406 5007
+ 2953 1021
+ 3195 1260
= 5692 3197
refl 5691
law 5694
subst 5693 1021 5406 5482 5695
+ 1 1260
= 5042 5697
refl 5028
law 5699
subst 5698 1022 2953 4972 5700
subst 5688 5691 5689 5696 5701
subst 5688 5689 5652 5690 5702
refl 5029
law 5704
subst 5687 5028 5652 5703 5705
subst 5578 5653 5650 5666 5706
subst 5578 5650 1024 5686 5707
subst 5578 1024 5031 5648 5708
mp 5032 5577 5709
* 1085 5
+ 1021 1025
= 1037 1
+ 5419 5406
= 1 5023
= 5023 1
+ 5406 5419
+ 1 5409
= 5672 5718
spec 15 5406 1397
spec 5719 5419 5720
+ 5406 1025
+ 5409 1264
= 5723 5672
refl 5722
law 5725
subst 5724 1025 5419 5434 5726
= 5023 5617
refl 5712
law 5729
subst 5728 1021 5406 5482 5730
subst 5716 5722 5717 5727 5731
subst 5716 5717 5714 5721 5732
subst 5715 5712 5714 5733 5730
+ 999 1018
* 5735 5
+ 1018 1035
* 5737 17
= 5738 1
+ 1025 1021
+ 1264 1260
= 5741 1
+ 5419 1021
+ 5421 1260
= 5744 5633
refl 5743
law 5746
subst 5745 1021 5406 5482 5747
= 5741 5697
refl 5740
law 5750
subst 5749 1025 5419 5434 5751
subst 5742 5743 5714 5748 5752
* 5737 1
+ 2699 1063
= 5754 5755
+ 1035 5
* 5757 1
+ 1063 59
= 5758 5759
all 5760
spec 80 999 1397
spec 5761 1018 5762
spec 5756 5 5763
subst 5739 5740 5714 5753 5764
= 1037 2924
+ 1035 1
+ 1 1035
= 5767 5768
spec 15 1018 1397
spec 5769 999 5770
refl 5711
law 5772
subst 5766 1085 5735 5771 5773
subst 5713 5736 5714 5765 5774
subst 5713 5714 5712 5734 5775
subst 429 5711 5712 5776 1397
mp 5027 5710 5777
mp 998 5778 1397
subst 429 4951 4953 5022 5779
intro 5780
intro 5781
intro 5782
intro 5783
intro 5784
intro 5785
gen 5786
gen 5787
gen 5788
gen 5789
gen 5790
gen 5791
gen 5792
gen 5793
gen 5794
mp 1127 4950 5795
intro 5796
spec 1279 1 1397
imp 4633 1273
imp 1273 4633
imp 5800 89
imp 5799 5801
imp 5802 89
imp 815 5803
imp 4649 1690
imp 1690 4649
imp 5806 89
imp 5805 5807
imp 5808 89
imp 799 5809
all 5810
spec 811 1281 1397
spec 5811 5 5812
spec 5804 1 5813
imp 1636 768
imp 908 5815
spec 829 17 1617
spec 5816 5 5817
mp 368 5818 1397
mp 4562 5819 4619
mp 799 5814 5820
mp 4546 1397 1397
intro 5822
intro 5823
mp 4549 5821 5824
intro 5825
dne 5826
imp 1309 4633
imp 4534 5828
imp 1702 5829
imp 1020 5830
imp 1059 5831
imp 1704 5832
imp 1081 4649
imp 4654 5834
imp 4644 5835
imp 1256 5836
imp 1254 5837
imp 1706 5838
all 5839
imp 1285 4671
imp 4633 5841
imp 4666 5842
imp 1059 5843
imp 1704 5844
imp 1761 5845
all 5846
all 5847
imp 4696 4691
imp 4701 5849
imp 4686 5850
imp 4681 5851
imp 1706 5852
imp 1822 5853
all 5854
all 5855
all 5856
imp 998 4720
imp 4725 5858
imp 4715 5859
imp 988 5860
imp 1761 5861
imp 1878 5862
all 5863
all 5864
all 5865
all 5866
imp 998 4748
imp 4754 5868
imp 4743 5869
imp 988 5870
imp 4737 5871
imp 1929 5872
all 5873
all 5874
all 5875
all 5876
all 5877
imp 998 4775
imp 1034 5879
imp 4770 5880
imp 988 5881
imp 987 5882
imp 1963 5883
all 5884
all 5885
all 5886
all 5887
all 5888
all 5889
imp 998 4798
imp 1034 5891
imp 4792 5892
imp 988 5893
imp 987 5894
imp 4788 5895
all 5896
all 5897
all 5898
all 5899
all 5900
all 5901
all 5902
spec 1055 1068 1397
spec 5903 1057 5904
spec 5890 1035 5905
spec 5878 1018 5906
spec 5867 999 5907
spec 5857 725 5908
spec 5848 17 5909
spec 5840 5 5910
spec 5833 1 5911
mp 1254 5912 1397
mp 1256 5913 1397
mp 1258 5914 1397
mp 1267 5915 1397
* 17 1036
* 122 1077
= 5918 1
+ 5421 5409
= 1 4519
= 4519 1
+ 1035 1057
* 5923 122
= 5924 1
+ 1699 1695
= 5926 1
+ 5595 1695
+ 5595 1
= 5928 5929
* 1 1057
= 1060 5931
spec 66 1035 1397
spec 5932 17 5933
refl 5744
law 5935
subst 5930 1260 5409 5934 5936
+ 1 1695
= 5926 5938
spec 5480 17 5481
refl 5741
law 5941
subst 5939 1264 5421 5940 5942
subst 5927 5744 5920 5937 5943
* 5923 1
+ 1063 1060
= 5945 5946
+ 1057 5
* 5948 1
+ 1060 59
= 5949 5950
all 5951
spec 80 1018 1397
spec 5952 1035 5953
spec 5947 17 5954
subst 5925 5741 5920 5944 5955
= 4519 1435
+ 1057 1
+ 1 1057
= 5958 5959
spec 15 1035 1397
spec 5960 1018 5961
refl 1037
law 5963
subst 5957 1036 5737 5962 5964
subst 5922 5738 5920 5956 5965
subst 5921 1037 5920 5966 5964
* 17 5737
* 122 5767
+ 5595 316
= 5969 5970
* 137 8
+ 467 469
= 5972 5973
all 5974
spec 74 17 1397
spec 5975 1018 5976
spec 5971 1035 5977
= 5918 316
refl 5917
law 5980
subst 5979 1036 5737 5962 5981
subst 5919 5968 5920 5978 5982
subst 5919 5920 1037 5967 5983
= 70 467
imp 5985 89
all 5986
imp 5987 89
imp 908 5988
spec 794 17 1513
spec 5989 1036 5990
mp 368 5991 1397
subst 429 5917 1037 5984 5992
mp 4523 5916 5993
mp 1089 5994 1397
mp 4545 5827 5995
mp 1073 5798 5996
spec 5989 122 5990
mp 368 5998 1397
subst 429 749 536 4348 5999
subst 429 536 433 1397 6000
mp 729 5997 6001
intro 6002
intro 6003
gen 6004
intro 6005
intro 6006
intro 6007
intro 6008
intro 6009
intro 6010
intro 6011
intro 6012
intro 6013
intro 6014
gen 6015
gen 6016
gen 6017
gen 6018
gen 6019
gen 6020
gen 6021
gen 6022
gen 6023
gen 6024
gen 6025
mp 1112 5797 6026
intro 6027
= 1 1037
subst 6029 5711 5714 5775 5773
subst 5716 5714 5711 6030 5733
= 59 4954
imp 6032 89
all 6033
imp 6034 89
= 5580 5583
imp 5055 5051
imp 5061 6037
imp 6036 6038
imp 5041 6039
imp 5038 6040
imp 5040 6041
+ 1695 5056
+ 6043 5
+ 1699 2650
+ 6045 725
= 6044 6046
imp 5087 5082
imp 5094 6048
imp 6047 6049
imp 5072 6050
imp 5069 6051
imp 5071 6052
all 6053
+ 1708 5088
+ 6055 5
+ 1712 5089
+ 6057 17
= 6056 6058
imp 977 5117
imp 5123 6060
imp 6059 6061
imp 972 6062
imp 5103 6063
imp 5105 6064
all 6065
all 6066
* 5111 5112
= 6068 0
* 5118 122
= 6070 0
+ 5111 5118
+ 6072 5
+ 5112 122
+ 6074 17
= 6073 6075
= 59 5164
imp 6077 89
all 6078
imp 6079 89
* 1067 725
+ 5141 6081
= 59 6082
imp 6083 89
all 6084
imp 6085 89
imp 977 6086
imp 6080 6087
imp 6076 6088
imp 972 6089
imp 6071 6090
imp 6069 6091
all 6092
all 6093
all 6094
* 5141 6081
= 6096 0
+ 5142 5
+ 6081 122
+ 6099 17
= 6098 6100
* 1685 999
* 1268 999
+ 6102 6103
= 59 6104
imp 6105 89
all 6106
imp 6107 89
imp 977 6108
imp 998 6109
imp 6101 6110
imp 972 6111
imp 988 6112
imp 6097 6113
all 6114
all 6115
all 6116
all 6117
* 6102 433
= 6119 0
+ 6102 137
+ 6121 5
= 6122 992
* 1716 1018
+ 6124 725
= 59 6125
imp 6126 89
all 6127
imp 6128 89
imp 977 6129
imp 998 6130
imp 6123 6131
imp 972 6132
imp 988 6133
imp 6120 6134
all 6135
all 6136
all 6137
all 6138
all 6139
spec 1016 1021 1397
spec 6140 1025 6141
spec 6118 1022 6142
spec 6095 1026 6143
spec 6067 137 6144
spec 6054 122 6145
spec 6042 1 6146
mp 5034 6147 5575
mp 5036 6148 5385
mp 988 6149 1397
mp 1029 6150 1397
= 1 4954
subst 6152 4951 2983 5021 5018
subst 4957 2983 4951 6153 5003
subst 429 4953 4951 6154 1397
mp 6035 6151 6155
mp 998 6156 1397
subst 429 5712 5711 6031 6157
intro 6158
intro 6159
intro 6160
intro 6161
intro 6162
intro 6163
gen 6164
gen 6165
gen 6166
gen 6167
gen 6168
gen 6169
gen 6170
gen 6171
gen 6172
mp 1056 6028 6173
intro 6174
= 725 0
imp 6176 89
= 433 0
+ 989 122
= 59 6179
imp 6180 89
all 6181
imp 6182 89
+ 999 433
+ 6184 17
= 59 6185
imp 6186 89
all 6187
imp 6188 89
imp 1862 89
all 6190
imp 6191 89
+ 1018 5
= 70 6193
imp 6194 89
all 6195
imp 6196 89
imp 429 6197
imp 6192 6198
spec 869 1 1397
spec 868 725 6200
spec 6199 433 6201
= 59 6184
imp 6203 89
all 6204
imp 6205 89
imp 6197 6192
imp 429 6207
spec 415 1 1397
spec 414 725 6209
spec 6208 137 6210
imp 372 89
imp 507 6212
imp 507 89
imp 729 6214
imp 6215 89
imp 5055 6216
imp 5041 6217
imp 1277 978
imp 6219 89
imp 5087 6220
imp 5072 6221
all 6222
spec 984 137 1397
spec 6223 122 6224
spec 6218 1 6225
mp 988 6226 1397
mp 998 6227 1397
mp 507 1397 1397
intro 6229
intro 6230
mp 6213 6228 6231
intro 6232
dne 6233
mp 507 6211 6234
+ 1018 725
+ 6236 5
= 70 6237
imp 6238 89
all 6239
imp 6240 89
= 70 6236
imp 6242 89
all 6243
imp 6244 89
imp 6241 6245
imp 429 6246
spec 414 989 6209
spec 6247 5 6248
= 536 0
+ 137 122
= 59 6251
imp 6252 89
all 6253
imp 6254 89
imp 368 89
imp 372 6256
imp 6257 89
imp 6255 6258
imp 6250 6259
= 467 0
+ 433 17
= 59 6262
imp 6263 89
all 6264
imp 6265 89
imp 507 978
imp 6267 89
imp 6266 6268
imp 6261 6269
all 6270
spec 984 17 1397
spec 6271 5 6272
spec 6260 1 6273
mp 972 6274 1397
mp 977 6275 1397
mp 249 1397 1397
intro 6277
intro 6278
mp 979 6276 6279
intro 6280
dne 6281
mp 249 6249 6282
mp 6189 6283 1397
mp 6206 6235 6284
mp 1277 6202 6285
mp 729 6286 1397
intro 6287
= 1 6185
refl 990
law 6290
subst 6289 990 992 1397 6291
subst 429 992 990 6292 1397
mp 6189 6288 6293
intro 6294
= 59 989
imp 6296 89
all 6297
imp 6298 89
= 70 6184
imp 6300 89
all 6301
imp 6302 89
+ 6184 5
= 70 6304
imp 6305 89
all 6306
imp 6307 89
imp 429 6308
imp 6303 6309
spec 868 991 6200
spec 6310 17 6311
imp 4590 89
all 6313
imp 6314 89
= 70 4985
imp 6316 89
all 6317
imp 6318 89
imp 429 6319
imp 6315 6320
spec 868 433 6200
spec 6321 122 6322
mp 729 6323 1397
mp 6213 6228 1524
intro 6325
dne 6326
mp 372 6324 6327
mp 6299 6312 6328
mp 368 1397 1397
intro 6330
intro 6331
mp 979 6276 6332
intro 6333
dne 6334
mp 368 6329 6335
mp 6183 6295 6336
intro 6337
= 1 725
refl 433
law 6340
subst 6339 433 0 1397 6341
spec 102 1 1397
subst 429 0 433 6342 6343
mp 729 6338 6344
intro 6345
= 1784 0
= 999 0
imp 6348 89
imp 6349 201
imp 6347 6350
spec 970 725 1397
spec 6351 433 6352
mp 987 6353 1397
mp 6177 6354 1397
mp 6178 6346 6355
mp 1004 1397 6356
intro 6357
mp 1277 6202 1397
imp 6319 6315
imp 429 6360
spec 414 433 6209
spec 6361 122 6362
mp 372 6363 6327
imp 6308 6303
imp 429 6365
spec 414 991 6209
spec 6366 17 6367
mp 368 6368 6335
mp 6183 6369 1397
mp 6299 6364 6370
mp 729 6359 6371
intro 6372
subst 429 990 992 1397 1397
mp 6183 6373 6374
intro 6375
imp 429 6241
imp 6245 6377
spec 868 989 6200
spec 6378 5 6379
spec 6199 137 6201
mp 1277 6381 1397
mp 507 6382 6234
mp 6206 6380 6383
mp 249 6384 6282
mp 6189 6376 6385
intro 6386
= 1 999
refl 725
law 6389
subst 6388 725 0 1397 6390
subst 429 0 725 6391 6343
mp 1277 6387 6392
mp 1004 1397 6393
intro 6394
mp 6177 6358 6395
intro 6396
dne 6397
intro 6398
intro 6399
intro 6400
intro 6401
intro 6402
intro 6403
gen 6404
gen 6405
gen 6406
gen 6407
gen 6408
gen 6409
gen 6410
mp 1017 6175 6411
intro 6412
= 973 1
+ 17 0
add0 17
law 6416
= 973 123
refl 18
law 6419
subst 6418 5 0 1397 6420
subst 6414 6415 17 6417 6421
subst 429 18 17 6422 1397
mp 368 1397 6423
refl 5
law 6425
subst 335 5 0 1397 6426
subst 429 0 5 6427 6343
mp 249 6424 6428
intro 6429
intro 6430
= 316 0
imp 647 89
imp 6433 201
imp 6432 6434
spec 970 17 1397
spec 6435 5 6436
mp 972 6437 1397
mp 711 6438 1397
mp 334 6431 6439
mp 980 1397 6440
intro 6441
subst 310 17 0 1397 2876
subst 429 0 17 6443 6343
mp 368 1397 6444
+ 0 5
spec 3 5 1397
= 973 42
subst 6448 17 0 1397 6420
subst 6414 6446 5 6447 6449
subst 429 18 5 6450 1397
mp 249 6445 6451
intro 6452
mp 980 1397 6453
intro 6454
mp 711 6442 6455
intro 6456
dne 6457
intro 6458
intro 6459
gen 6460
gen 6461
gen 6462
mp 985 6413 6463
intro 6464
= 0 59
= 0 1
imp 6467 89
imp 264 6468
spec 199 0 1397
spec 6469 59 6470
= 260 158
imp 6472 89
all 6473
imp 6474 89
imp 264 6475
imp 315 6476
spec 864 5 1397
spec 6477 1 6478
= 0 5
imp 6480 89
= 2 17
imp 6482 89
all 6483
imp 6484 89
imp 6468 264
imp 112 6486
spec 220 0 1397
spec 6487 5 6488
spec 112 5 1397
mp 6485 6489 6490
refl 0
law 6492
subst 201 0 5 1397 6493
mp 334 1397 6494
intro 6495
mp 6481 6491 6496
mp 340 6479 6497
spec 6487 1 6488
spec 112 1 1397
mp 112 6499 6500
subst 201 0 1 1397 6493
mp 201 1397 6502
intro 6503
mp 6468 6501 6504
mp 264 6498 6505
mp 861 6471 6506
= 1 69
subst 6508 59 0 1397 2879
mp 6466 6507 6509
intro 6510
dne 6511
mp 201 1397 6512
intro 6513
mp 201 1397 1397
intro 6515
mp 202 6514 6516
intro 6517
dne 6518
intro 6519
intro 6520
gen 6521
gen 6522
mp 971 6465 6523
intro 6524
spec 856 1 1397
* 137 51
= 1337 6527
imp 6528 89
all 6529
imp 6530 89
= 137 0
imp 6532 89
= 3952 434
imp 6534 89
all 6535
imp 6536 89
imp 6537 429
imp 6533 6538
imp 6178 89
= 3986 1806
imp 6541 89
all 6542
imp 6543 89
imp 6544 429
imp 6540 6545
all 6546
spec 715 122 1397
spec 6547 1 6548
spec 6539 51 6549
= 0 122
spec 6469 122 6470
mp 653 6552 1397
= 1 137
refl 122
law 6555
subst 6554 122 0 1397 6556
mp 6551 6553 6557
intro 6558
mp 6433 6550 6559
= 3952 5
imp 6561 89
all 6562
imp 6563 89
* 122 51
= 1 6527
spec 53 122 1397
refl 6565
law 6568
subst 6566 6565 122 6567 6569
= 1337 433
imp 6571 89
all 6572
imp 6573 89
= 1337 725
imp 6575 89
all 6576
imp 6577 89
mp 1300 1397 1397
intro 6579
intro 6580
mp 1302 1397 6581
intro 6582
dne 6583
mp 1297 1397 1397
intro 6585
intro 6586
mp 1299 6584 6587
intro 6588
dne 6589
spec 1296 316 6590
imp 429 6537
imp 429 6544
all 6593
spec 709 122 1397
spec 6594 1 6595
spec 6592 17 6596
mp 368 6597 1397
subst 6564 536 433 1397 6598
mp 6578 6591 6599
spec 6592 5 6596
mp 249 6601 1397
subst 6564 158 137 1397 6602
mp 6574 6600 6603
subst 6564 122 6565 6570 6604
mp 6531 6560 6605
mp 776 6526 6606
intro 6607
intro 6608
gen 6609
intro 6610
intro 6611
intro 6612
intro 6613
gen 6614
gen 6615
gen 6616
gen 6617
gen 6618
mp 966 6525 6619
intro 6620
spec 4561 1 1397
imp 949 368
imp 368 949
imp 6624 89
imp 6623 6625
imp 1570 372
imp 372 1570
imp 6628 89
imp 6627 6629
imp 6630 89
imp 4307 6631
imp 249 1278
all 6633
= 59 1022
imp 6635 89
all 6636
imp 6637 89
imp 6638 249
imp 249 6638
imp 6640 89
imp 6639 6641
imp 6642 89
imp 6634 6643
all 6644
spec 823 122 1397
spec 6645 17 6646
spec 6632 1 6647
imp 368 1082
all 6649
spec 4557 122 4558
mp 249 6651 1397
imp 507 797
all 6653
spec 4308 5 4309
mp 6654 6655 1397
mp 6650 6652 6656
mp 4529 6648 6657
mp 6623 1397 1397
intro 6659
intro 6660
mp 6626 6658 6661
intro 6662
dne 6663
mp 949 6664 1397
mp 368 6622 6665
mp 249 6666 1397
intro 6667
intro 6668
gen 6669
intro 6670
intro 6671
gen 6672
gen 6673
gen 6674
mp 956 6621 6675
intro 6676
= 1421 69
imp 6678 89
all 6679
imp 6680 89
imp 406 6681
spec 709 1 1397
spec 708 5 6683
spec 6682 122 6684
mp 908 1397 1397
intro 6686
intro 6687
mp 920 1397 6688
intro 6689
dne 6690
mp 908 6685 6691
mp 928 1397 6692
spec 6682 17 6684
mp 918 1397 1397
intro 6695
intro 6696
mp 920 1397 6697
intro 6698
dne 6699
mp 912 1397 1397
intro 6701
intro 6702
mp 917 6700 6703
intro 6704
dne 6705
mp 912 6694 6706
mp 933 1397 6707
= 59 3078
imp 6709 89
all 6710
imp 6711 89
= 59 2332
imp 6713 89
all 6714
imp 6715 89
imp 1322 6716
imp 6712 6717
imp 1303 6718
= 59 3000
imp 6720 89
all 6721
imp 6722 89
= 59 2953
imp 6724 89
all 6725
imp 6726 89
imp 6727 743
imp 6723 6728
imp 1682 6729
all 6730
= 316 999
imp 6732 89
all 6733
imp 6734 89
imp 1673 372
imp 1725 6736
all 6737
imp 6738 89
imp 6735 6739
imp 6740 89
imp 6741 89
imp 4579 6742
imp 6743 89
= 59 5421
imp 6745 89
all 6746
imp 6747 89
imp 6723 753
imp 6748 6749
imp 6744 6750
all 6751
all 6752
imp 1778 730
all 6754
imp 6755 89
imp 724 6756
imp 6757 89
imp 6758 89
imp 1851 6759
imp 6760 89
= 59 5409
imp 6762 89
all 6763
imp 6764 89
imp 6765 754
imp 6761 6766
all 6767
all 6768
all 6769
spec 760 137 1397
spec 6770 122 6771
spec 6753 17 6772
spec 6731 5 6773
spec 6719 1 6774
mp 738 6775 1397
mp 743 6776 1397
mp 748 6777 1397
intro 6778
intro 6779
gen 6780
mp 934 6708 6781
intro 6782
mp 937 6693 6783
intro 6784
intro 6785
gen 6786
gen 6787
gen 6788
gen 6789
mp 945 6677 6790
intro 6791
= 469 929
imp 6793 89
all 6794
imp 6795 89
imp 6796 898
imp 898 6796
imp 6798 89
imp 6797 6799
imp 748 249
imp 249 748
imp 6802 89
imp 6801 6803
imp 6804 89
imp 4529 6805
spec 811 1 1397
spec 810 17 6807
spec 6806 122 6808
mp 893 6809 1397
mp 6797 1397 1397
intro 6811
intro 6812
mp 6800 6810 6813
intro 6814
dne 6815
= 158 2924
spec 6794 5 1397
= 156 1
subst 6819 70 2924 3232 1397
mp 6817 6818 6820
intro 6821
mp 6796 6816 6822
intro 6823
intro 6824
gen 6825
gen 6826
gen 6827
gen 6828
mp 904 6792 6829
intro 6830
* 567 17
+ 6832 1
= 6833 158
imp 6834 89
all 6835
imp 6836 89
= 880 6832
imp 6838 89
all 6839
imp 6840 89
s 1175
+ 6842 1
* 569 122
= 6843 6844
imp 6845 89
all 6846
imp 6847 89
+ 6844 1
= 6849 5
imp 6850 89
all 6851
imp 6852 89
= 6843 5
imp 6854 89
all 6855
imp 6856 89
imp 6853 6857
imp 6848 6858
s 2626
+ 6860 1
= 6861 17
imp 6862 89
all 6863
imp 6864 89
= 6861 5
imp 6866 89
all 6867
imp 6868 89
imp 118 6869
imp 6865 6870
all 6871
* 272 5
s 158
spec 135 6874 1397
spec 6872 6873 6875
spec 6859 70 6876
+ 156 51
+ 6878 1
= 6879 6832
imp 6880 89
all 6881
imp 6882 89
= 880 6878
imp 6884 89
all 6885
imp 6886 89
+ 1175 51
= 6843 6888
imp 6889 89
all 6890
imp 6891 89
+ 6888 1
= 6893 5
imp 6894 89
all 6895
imp 6896 89
imp 6897 6857
imp 6892 6898
+ 158 51
spec 6872 6900 6875
spec 6899 6873 6901
= 6874 6900
= 879 1
imp 6904 6857
spec 120 6874 1397
spec 6905 6900 6906
+ 51 929
= 1 6878
= 6878 1
+ 929 51
spec 3226 51 3227
+ 1 51
= 6878 6913
refl 6900
law 6915
subst 6914 158 929 1456 6916
subst 6910 6911 6908 6912 6917
subst 6909 6900 6908 6918 6916
+ 744 51
= 1 6920
= 6920 1
+ 929 0
s 6923
+ 744 0
s 6925
= 6926 203
add0 929
law 6928
refl 6924
law 6930
subst 6927 6923 929 6929 6931
addS 929 0
law 6933
subst 6922 6924 4377 6932 6934
refl 6911
law 6936
subst 6921 6911 4377 6935 6937
= 879 203
refl 6874
law 6940
subst 6939 158 929 1456 6941
subst 6904 4377 6911 6938 6942
subst 6904 6911 6908 6912 6943
subst 6904 6908 6900 6919 6944
mp 6903 6907 6945
mp 6887 6902 6946
+ 156 17
+ 6948 1
= 6949 6832
imp 6950 89
all 6951
imp 6952 89
= 6879 6948
imp 6954 89
all 6955
imp 6956 89
+ 1175 122
= 6893 6958
imp 6959 89
all 6960
imp 6961 89
+ 6958 1
= 6963 5
imp 6964 89
all 6965
imp 6966 89
imp 6967 6897
imp 6962 6968
+ 2626 51
+ 6970 1
= 6971 17
imp 6972 89
all 6973
imp 6974 89
= 6971 5
imp 6976 89
all 6977
imp 6978 89
imp 118 6979
imp 6975 6980
all 6981
+ 158 5
spec 135 6900 1397
spec 6982 6983 6984
spec 6969 6873 6985
= 157 156
imp 6987 89
all 6988
imp 6989 89
+ 1175 1
= 6991 1175
imp 6992 89
all 6993
imp 6994 89
+ 1175 5
= 6893 6996
imp 6997 89
all 6998
imp 6999 89
imp 264 7000
imp 6995 7001
+ 2626 1
= 7003 2626
imp 7004 89
all 7005
imp 7006 89
+ 2626 17
+ 7008 1
+ 2626 5
= 7009 7010
imp 7011 89
all 7012
imp 7013 89
imp 118 7014
imp 7007 7015
all 7016
+ 2648 1
= 7018 122
imp 7019 89
all 7020
imp 7021 89
+ 2648 17
+ 7023 1
= 7024 145
imp 7025 89
all 7026
imp 7027 89
imp 118 7028
imp 7022 7029
all 7030
all 7031
spec 154 158 1397
spec 7032 158 7033
spec 7017 51 7034
spec 7002 5 7035
spec 107 158 1397
mp 6990 7036 7037
mp 340 7038 1397
mp 6957 6986 7039
= 6983 6873
= 6948 1
imp 7042 6967
spec 120 6983 1397
spec 7043 6873 7044
+ 5 929
= 1 6832
= 6832 1
+ 51 122
* 7049 5
+ 51 137
* 7051 17
= 7052 1
* 51 5
+ 7054 158
* 51 17
+ 7056 156
= 7057 1
+ 5 158
+ 17 156
= 7060 25
refl 7059
law 7062
subst 7061 158 929 1456 7063
+ 1 156
= 7057 7065
spec 56 5 1397
refl 7055
law 7068
subst 7066 7054 5 7067 7069
subst 7058 7059 7046 7064 7070
* 7051 1
+ 55 469
= 7072 7073
+ 51 5
* 7075 1
+ 55 59
= 7076 7077
all 7078
spec 80 51 1397
spec 7079 122 7080
spec 7074 5 7081
subst 7053 7055 7046 7071 7082
= 6832 2924
= 567 1
+ 122 51
= 138 5667
spec 15 122 1397
spec 7087 51 7088
+ 137 51
= 1 7090
= 7090 1
+ 122 0
s 7093
+ 137 0
s 7095
= 7096 203
add0 122
law 7098
refl 7094
law 7100
subst 7097 7093 122 7099 7101
addS 122 0
law 7103
subst 7092 7094 272 7102 7104
refl 7086
law 7106
subst 7091 7086 272 7105 7107
subst 7085 7086 7049 7089 7108
refl 6873
law 7110
subst 7084 272 7049 7109 7111
subst 7048 7050 7046 7083 7112
subst 7047 6873 7046 7113 7111
+ 929 5
spec 3226 5 3227
= 6948 42
refl 6983
law 7118
subst 7117 158 929 1456 7119
subst 7042 7115 7046 7116 7120
subst 7042 7046 6873 7114 7121
mp 7041 7045 7122
mp 6953 7040 7123
mp 6883 6947 7124
mp 6841 6877 7125
= 4483 137
imp 7127 89
all 7128
imp 7129 89
= 6849 467
imp 7131 89
all 7132
imp 7133 89
imp 131 7134
imp 7130 7135
s 725
+ 7137 1
= 7138 433
imp 7139 89
all 7140
imp 7141 89
* 7137 17
+ 7143 1
= 7144 434
imp 7145 89
all 7146
imp 7147 89
imp 118 7148
imp 7142 7149
all 7150
s 999
+ 7152 1
= 7153 122
imp 7154 89
all 7155
imp 7156 89
* 7152 17
+ 7158 1
= 7159 158
imp 7160 89
all 7161
imp 7162 89
imp 118 7163
imp 7157 7164
all 7165
all 7166
spec 167 272 1397
spec 7167 17 7168
spec 7151 5 7169
spec 7136 1 7170
mp 878 7171 1397
mp 118 7172 1397
mp 6837 7126 7173
intro 7174
intro 7175
intro 7176
gen 7177
gen 7178
gen 7179
gen 7180
mp 891 6831 7181
intro 7182
imp 214 89
spec 565 1 1397
spec 564 5 7185
mp 7184 7186 1397
mp 196 1397 7187
intro 7188
dne 7189
intro 7190
gen 7191
gen 7192
mp 874 7183 7193
intro 7194
= 469 973
imp 7196 89
all 7197
imp 7198 89
= 469 17
imp 7200 89
all 7201
= 436 6251
imp 7203 89
all 7204
imp 7205 89
= 5972 973
spec 7204 8 1397
* 433 18
= 7209 1
+ 1026 434
= 7211 1
= 435 138
refl 479
law 7214
subst 7213 469 17 1397 7215
= 7211 3258
refl 5973
law 7218
subst 7217 467 122 1397 7219
subst 7212 479 973 7216 7220
* 433 25
+ 1026 436
= 7222 7223
* 725 8
+ 1806 1731
= 7225 7226
all 7227
spec 74 137 1397
spec 7228 5 7229
spec 7224 1 7230
subst 7210 5973 973 7221 7231
mp 7207 7208 7232
intro 7233
mp 7206 1397 7234
intro 7235
gen 7236
mp 7202 1397 7237
intro 7238
dne 7239
mp 7199 1397 7240
intro 7241
gen 7242
mp 397 1397 7243
intro 7244
dne 7245
intro 7246
intro 7247
gen 7248
gen 7249
gen 7250
mp 870 7195 7251
intro 7252
* 51 51
+ 7254 1
= 7255 69
imp 7256 89
all 7257
imp 7258 89
= 260 7254
imp 7260 89
all 7261
imp 7262 89
= 7255 5
imp 7264 89
all 7265
imp 7266 89
imp 7267 264
imp 7263 7268
imp 118 264
imp 340 7270
all 7271
spec 135 51 1397
spec 7272 7254 7273
spec 7269 59 7274
= 51 7254
= 51 1
imp 7277 264
spec 120 51 1397
spec 7278 7254 7279
= 1 7254
spec 56 51 1397
refl 7254
law 7283
subst 7281 7254 51 7282 7284
mp 7276 7280 7285
mp 7263 7275 7286
= 7255 158
imp 7288 89
all 7289
imp 7290 89
imp 264 7291
imp 315 7292
+ 7056 1
= 7294 467
imp 7295 89
all 7296
imp 7297 89
imp 118 7298
imp 653 7299
all 7300
= 7294 158
imp 7302 89
all 7303
imp 7304 89
imp 118 7305
imp 315 7306
all 7307
all 7308
spec 167 51 1397
spec 7309 5 7310
spec 7301 51 7311
spec 7293 1 7312
mp 340 7313 1397
mp 264 7314 1397
mp 7259 7287 7315
intro 7316
intro 7317
gen 7318
gen 7319
mp 865 7253 7320
intro 7321
spec 854 1 1397
spec 853 51 7323
mp 776 7324 1397
spec 97 1 1397
mp 97 7325 7326
intro 7327
gen 7328
mp 857 7322 7329
intro 7330
imp 202 131
imp 406 7332
spec 844 5 1397
spec 7333 1 7334
mp 429 7335 1397
mp 202 7336 1397
mp 118 4372 7337
spec 844 1 1397
spec 843 5 7339
mp 249 7340 1397
mp 967 7341 1397
mp 214 7338 7342
mp 114 1397 7343
intro 7344
= 1 5
subst 114 0 5 6427 1397
intro 7347
= 48 17
imp 7349 89
all 7350
imp 7351 89
spec 850 5 1397
subst 368 1 0 1397 1397
mp 7352 7353 7354
mp 334 7348 7355
refl 1
law 7357
subst 7346 1 5 7356 7358
mp 114 1397 7359
intro 7360
mp 202 7345 7361
intro 7362
dne 7363
mp 114 1397 7364
intro 7365
subst 7346 1 0 1397 7358
subst 610 0 1 7367 1397
intro 7368
spec 850 1 1397
subst 249 5 0 1397 1397
mp 849 7370 7371
mp 201 7369 7372
mp 114 1397 7373
intro 7374
mp 967 7366 7375
intro 7376
dne 7377
intro 7378
intro 7379
gen 7380
gen 7381
mp 855 7331 7382
intro 7383
spec 49 1 1397
* 0 5
= 1 7386
refl 48
law 7388
subst 7387 48 5 1397 7389
subst 610 48 0 7385 7390
mp 334 1397 7391
intro 7392
gen 7393
mp 848 1397 7394
intro 7395
dne 7396
intro 7397
gen 7398
mp 851 7384 7399
intro 7400
+ 158 1
= 7402 17
imp 7403 89
all 7404
imp 7405 89
= 123 158
imp 7407 89
all 7408
imp 7409 89
= 138 156
imp 7411 89
all 7412
imp 7413 89
= 157 5
imp 7415 89
all 7416
imp 7417 89
imp 7418 4405
imp 7414 7419
= 3426 17
imp 7421 89
all 7422
imp 7423 89
= 3426 5
imp 7425 89
all 7426
imp 7427 89
imp 118 7428
imp 7424 7429
all 7430
spec 135 17 1397
spec 7431 70 7432
spec 7420 5 7433
= 138 467
imp 7435 89
all 7436
imp 7437 89
imp 264 7438
spec 840 17 1397
spec 7439 1 7440
mp 264 7441 6505
mp 7410 7434 7442
= 158 1
imp 7444 7418
spec 120 70 1397
spec 7445 5 7446
mp 426 7447 1397
mp 7406 7443 7448
intro 7449
* 17 0
mul0 17
law 7452
= 158 316
refl 70
law 7455
subst 7454 1 0 1397 7456
subst 7444 7451 0 7453 7457
= 1 158
subst 7459 70 5 1397 7456
subst 610 70 0 7458 7460
mp 334 1397 7461
intro 7462
mp 202 7450 7463
mp 127 1397 7464
intro 7465
gen 7466
mp 428 1397 7467
intro 7468
dne 7469
intro 7470
intro 7471
gen 7472
gen 7473
mp 845 7401 7474
intro 7475
* 17 51
+ 7477 1
= 7478 69
imp 7479 89
all 7480
imp 7481 89
= 25 7477
imp 7483 89
all 7484
imp 7485 89
= 123 6565
imp 7487 89
all 7488
imp 7489 89
+ 6565 1
= 7491 5
imp 7492 89
all 7493
imp 7494 89
imp 7495 131
imp 7490 7496
= 138 17
imp 7498 89
all 7499
imp 7500 89
imp 118 4405
imp 7501 7502
all 7503
* 5 51
spec 135 5 1397
spec 7504 7505 7506
spec 7497 59 7507
= 5 7505
imp 610 131
spec 120 5 1397
spec 7510 7505 7511
= 1 7477
spec 53 5 1397
refl 7505
law 7515
subst 7513 7505 5 7514 7516
mp 7509 7512 7517
mp 7486 7508 7518
= 25 17
imp 7520 89
all 7521
imp 7522 89
= 7491 158
imp 7524 89
all 7525
imp 7526 89
imp 264 7527
imp 4397 7528
= 138 137
imp 7530 89
all 7531
imp 7532 89
= 157 467
imp 7534 89
all 7535
imp 7536 89
imp 118 7537
imp 7533 7538
all 7539
= 3426 122
imp 7541 89
all 7542
imp 7543 89
+ 1026 1
= 7545 158
imp 7546 89
all 7547
imp 7548 89
imp 118 7549
imp 7544 7550
all 7551
all 7552
spec 167 5 1397
spec 7553 5 7554
spec 7540 51 7555
spec 7529 1 7556
spec 107 5 1397
mp 7523 7557 7558
mp 264 7559 1397
mp 7482 7519 7560
intro 7561
gen 7562
gen 7563
mp 841 7476 7564
intro 7565
mp 368 6622 1397
mp 249 7567 1397
intro 7568
intro 7569
gen 7570
intro 7571
gen 7572
gen 7573
mp 834 7566 7574
intro 7575
imp 4287 429
imp 1507 7577
spec 700 1 1397
spec 699 122 7579
spec 7578 17 7580
mp 372 7581 1397
mp 494 7582 1397
mp 368 6622 7583
mp 249 7584 1397
intro 7585
intro 7586
gen 7587
intro 7588
intro 7589
gen 7590
gen 7591
gen 7592
mp 831 7576 7593
intro 7594
imp 753 249
imp 249 753
imp 7597 89
imp 7596 7598
imp 6716 368
imp 368 6716
imp 7601 89
imp 7600 7602
imp 7603 89
imp 4529 7604
= 59 156
imp 7606 89
all 7607
imp 7608 89
imp 7609 372
imp 372 7609
imp 7611 89
imp 7610 7612
imp 7613 89
imp 799 7614
all 7615
spec 811 5 1397
spec 7616 17 7617
spec 7605 1 7618
mp 815 7619 1397
mp 7596 1397 1397
intro 7621
intro 7622
mp 7599 7620 7623
intro 7624
dne 7625
subst 429 69 922 1438 1397
mp 753 7626 7627
intro 7628
mp 816 1397 7629
spec 4907 17 4908
mp 249 7631 1397
subst 429 922 69 4267 7632
intro 7633
mp 817 7630 7634
intro 7635
intro 7636
gen 7637
gen 7638
gen 7639
mp 824 7595 7640
intro 7641
spec 53 17 1397
= 59 158
imp 7644 89
all 7645
imp 7646 89
imp 368 776
imp 249 7648
all 7649
imp 7650 89
imp 772 7651
imp 7652 89
imp 7653 89
imp 97 7654
imp 7655 89
= 55 122
imp 7657 89
all 7658
imp 7659 89
imp 372 776
imp 368 7661
all 7662
imp 7663 89
imp 7660 7664
imp 7665 89
imp 7666 89
imp 772 7667
imp 7668 89
= 59 6527
imp 7670 89
all 7671
imp 7672 89
imp 949 7673
imp 7609 7674
imp 7669 7675
= 55 137
imp 7677 89
all 7678
imp 7679 89
imp 507 776
imp 372 7681
all 7682
imp 7683 89
imp 7680 7684
imp 7685 89
imp 7686 89
imp 7660 7687
imp 7688 89
= 59 7477
imp 7690 89
all 7691
imp 7692 89
imp 748 7693
imp 753 7694
imp 7689 7695
all 7696
imp 729 372
imp 507 7698
all 7699
imp 7700 89
imp 720 7701
imp 7702 89
imp 7703 89
imp 724 7704
imp 7705 89
imp 743 753
imp 748 7707
imp 7706 7708
all 7709
all 7710
spec 760 1 1397
spec 759 5 7712
spec 7711 51 7713
spec 7697 17 7714
spec 7676 1 7715
spec 787 1 1397
spec 786 5 7717
mp 799 7718 1397
mp 7656 7716 7719
= 2924 70
spec 7645 17 1397
subst 7459 70 2924 3232 7456
mp 7721 7722 7723
intro 7724
mp 7647 7720 7725
mp 803 7726 1397
subst 429 7477 17 7643 7727
intro 7728
mp 804 1397 7729
spec 5989 5 5990
mp 368 7731 1397
intro 7732
mp 805 7730 7733
intro 7734
intro 7735
gen 7736
gen 7737
gen 7738
mp 812 7642 7739
intro 7740
= 469 536
imp 7742 89
all 7743
imp 7744 89
* 122 64
= 7746 69
spec 7743 64 1397
* 137 922
= 7749 1
* 316 5
* 467 17
= 7752 2924
refl 7751
law 7754
subst 7753 316 17 1397 7755
= 1 7752
spec 1446 5 4062
subst 7757 7751 7746 7758 7755
subst 7750 7751 69 7756 7759
mp 7747 7748 7760
intro 7761
mp 7745 1397 7762
intro 7763
gen 7764
mp 397 1397 7765
intro 7766
dne 7767
intro 7768
gen 7769
gen 7770
gen 7771
mp 796 7741 7772
intro 7773
spec 97 5 1397
mp 772 1397 7775
mp 97 1397 7326
spec 763 1 1397
spec 762 51 7778
mp 765 7779 7568
intro 7780
intro 7781
gen 7782
mp 779 7777 7783
intro 7784
mp 782 7776 7785
intro 7786
intro 7787
gen 7788
gen 7789
mp 788 7774 7790
intro 7791
spec 92 5 1397
subst 406 5 1 1397 7793
intro 7794
gen 7795
gen 7796
mp 764 7792 7797
intro 7798
* 137 999
= 59 7800
imp 7801 89
all 7802
imp 7803 89
imp 7804 1328
all 7805
imp 7806 89
imp 1322 7807
imp 7808 89
imp 7809 89
imp 6712 7810
imp 7811 89
imp 7812 89
all 7813
* 433 1018
= 59 7815
imp 7816 89
all 7817
imp 7818 89
imp 7819 373
all 7820
imp 7821 89
imp 249 7822
imp 7823 89
imp 7824 89
imp 7804 7825
imp 7826 89
imp 7827 89
all 7828
imp 7829 89
spec 695 924 1397
spec 7830 929 7831
= 70 2332
imp 7833 89
all 7834
imp 7835 89
= 316 1318
imp 7837 89
all 7838
imp 7839 89
= 316 3078
imp 7841 89
all 7842
imp 7843 89
mp 7809 1397 1397
intro 7845
intro 7846
mp 7811 1397 7847
intro 7848
dne 7849
mp 7806 1397 1397
intro 7851
intro 7852
mp 7808 7850 7853
intro 7854
dne 7855
spec 7805 17 7856
= 739 739
spec 7842 433 1397
refl 739
law 7860
mp 7858 7859 7861
intro 7862
mp 7844 7857 7863
= 744 744
spec 7838 137 1397
refl 744
law 7867
mp 7865 7866 7868
intro 7869
mp 7840 7864 7870
= 316 3889
imp 7872 89
all 7873
imp 7874 89
= 70 3889
imp 7876 89
all 7877
imp 7878 89
imp 406 898
imp 494 7880
= 436 17
imp 7882 89
all 7883
imp 7884 89
imp 429 4287
imp 7885 7886
all 7887
spec 700 17 1397
spec 7888 5 7889
spec 7881 2332 7890
= 316 1323
imp 7892 89
all 7893
imp 7894 89
= 316 7800
imp 7896 89
all 7897
imp 7898 89
imp 7819 2426
all 7900
imp 7901 89
imp 2420 7902
= 70 7800
imp 7904 89
all 7905
imp 7906 89
imp 7903 89
imp 7908 89
imp 7907 7909
mp 7908 1397 1397
intro 7911
intro 7912
mp 7910 1397 7913
intro 7914
dne 7915
mp 7901 1397 1397
intro 7917
intro 7918
mp 7903 7916 7919
intro 7920
dne 7921
spec 7900 17 7922
mp 7899 7923 1397
mp 7895 7924 1397
mp 398 7891 7925
= 59 3936
imp 7927 89
all 7928
imp 7929 89
spec 6592 137 6596
mp 1679 1397 1397
intro 7932
intro 7933
mp 1681 1397 7934
intro 7935
dne 7936
mp 1676 1397 1397
intro 7938
intro 7939
mp 1678 7937 7940
intro 7941
dne 7942
spec 1675 1 7943
= 1337 7800
imp 7945 89
all 7946
imp 7947 89
spec 6539 725 6549
mp 6433 7949 1397
subst 4314 316 5 1397 2889
mp 7907 1397 1397
intro 7952
intro 7953
mp 7910 1397 7954
intro 7955
dne 7956
subst 7819 5 316 7951 7957
mp 7948 7950 7958
mp 1277 7944 7959
= 1337 1323
imp 7961 89
all 7962
imp 7963 89
spec 6539 433 6549
mp 6433 7965 1397
mp 2420 1397 1397
intro 7967
intro 7968
mp 7903 7916 7969
intro 7970
dne 7971
subst 2425 5 316 7951 7972
mp 7964 7966 7973
mp 729 7960 7974
mp 507 7931 7975
subst 7930 316 5 1397 7976
mp 7879 7926 7977
mp 7875 1397 7978
intro 7979
gen 7980
mp 405 7871 7981
intro 7982
dne 7983
mp 7836 1397 7984
intro 7985
gen 7986
mp 7814 7832 7987
intro 7988
dne 7989
mp 753 1397 7990
intro 7991
= 1435 0
spec 49 17 1397
subst 7993 0 5 6427 7994
subst 4436 922 0 7995 4441
subst 429 0 922 7996 6343
mp 753 1397 7997
intro 7998
mp 967 7992 7999
intro 8000
dne 8001
intro 8002
intro 8003
intro 8004
gen 8005
gen 8006
gen 8007
gen 8008
gen 8009
mp 761 7799 8010
intro 8011
spec 396 1 1397
= 137 203
imp 8014 89
all 8015
spec 208 122 1397
mp 6433 8017 1397
= 158 17
* 158 203
= 8020 230
* 156 203
* 122 203
= 8022 8023
= 156 122
imp 8024 8025
* 1175 203
= 8027 231
= 1175 5
imp 8028 8029
all 8030
spec 239 158 1397
spec 8031 17 8032
spec 8026 1 8033
= 1483 316
= 3904 1
* 594 5
* 1566 17
= 8038 1
subst 8039 156 744 2360 1397
* 5 2332
= 1 8038
* 2332 5
* 3889 17
= 8044 1
* 122 924
= 3896 1
* 929 137
spec 1473 137 1474
* 158 137
= 3904 2344
refl 8050
law 8052
subst 8051 158 929 1456 8053
= 1 3904
spec 1485 137 1491
subst 8055 8050 8046 8056 8053
subst 8047 8050 8048 8054 8057
subst 8047 8048 8041 8049 8058
* 122 467
* 137 1026
= 8061 469
refl 8060
law 8063
subst 8062 467 924 3405 8064
spec 4133 5 4134
subst 8045 8060 8046 8065 8066
subst 8045 8046 8041 8059 8067
= 8038 2924
refl 8037
law 8070
subst 8069 594 2332 2368 8071
subst 8039 8043 8041 8068 8072
subst 8042 8037 8041 8073 8071
subst 8036 8048 8041 8049 8054
subst 8036 8041 8037 8074 8075
subst 8036 8037 744 8040 8076
subst 8035 137 203 1397 8077
mp 8021 8034 8078
mp 8019 1397 8079
intro 8080
gen 8081
mp 8016 8018 8082
intro 8083
dne 8084
mp 426 8013 8085
intro 8086
mp 398 1397 8087
intro 8088
gen 8089
mp 705 1397 8090
intro 8091
dne 8092
intro 8093
intro 8094
gen 8095
gen 8096
gen 8097
mp 716 8012 8098
intro 8099
= 2350 156
imp 8101 89
all 8102
imp 8103 89
spec 8102 1 1397
= 8037 1
* 137 158
= 8107 469
refl 1443
law 8109
subst 8108 70 5 1397 8110
= 1 8107
= 8107 1
* 122 2924
* 137 929
= 8115 1
* 1 536
* 5 594
= 8118 59
refl 8117
law 8120
subst 8119 536 749 1466 8121
* 1435 17
spec 4050 17 4052
* 316 17
* 467 122
= 8126 1435
refl 8125
law 8128
subst 8127 316 1435 3362 8129
= 1 8126
spec 1446 17 4062
subst 8131 8125 8114 8132 8129
subst 8116 8125 8123 8130 8133
subst 8116 8123 8117 8124 8134
subst 8116 8117 4010 8122 8135
subst 8108 70 2924 3232 8110
subst 8113 8114 4010 8136 8137
subst 8112 1443 4010 8138 8110
= 8043 1
* 17 1435
= 8046 1
* 2924 122
* 929 1
* 5 316
= 8144 8145
spec 85 17 4051
spec 8146 122 8147
* 70 122
= 8050 1433
refl 8149
law 8151
subst 8150 70 2924 3232 8152
= 1 8050
spec 1447 1 1448
spec 1426 122 8155
subst 8154 8149 8141 8156 8152
subst 8142 8149 8143 8153 8157
subst 8142 8143 4010 8148 8158
= 8060 316
refl 1422
law 8161
subst 8160 316 1435 3362 8162
spec 2340 1 2341
subst 8140 1422 8141 8163 8164
subst 8140 8141 4010 8159 8165
= 8037 64
refl 702
law 8168
subst 8167 536 749 1466 8169
subst 8106 1421 4010 8166 8170
subst 8106 4010 1443 8139 8171
subst 8106 1443 158 8111 8172
mp 703 8105 8173
intro 8174
mp 8104 1397 8175
intro 8176
gen 8177
mp 428 1397 8178
intro 8179
dne 8180
intro 8181
gen 8182
gen 8183
gen 8184
mp 710 8100 8185
intro 8186
imp 7202 89
= 436 122
imp 8189 89
all 8190
imp 8191 89
= 1445 17
spec 8190 59 1397
* 433 69
= 8195 1
* 1026 5
= 8197 1
= 8197 64
refl 1337
law 8200
subst 8199 467 122 1397 8201
subst 8198 316 17 1397 8202
= 1 8197
spec 3954 1 3955
subst 8204 1337 1445 8205 8201
subst 8196 1337 17 8203 8206
mp 8193 8194 8207
intro 8208
mp 8192 1397 8209
intro 8210
gen 8211
mp 397 1397 8212
intro 8213
dne 8214
mp 8188 1397 8215
intro 8216
gen 8217
mp 397 1397 8218
intro 8219
dne 8220
intro 8221
intro 8222
gen 8223
gen 8224
gen 8225
mp 701 8187 8226
intro 8227
imp 507 373
all 8229
imp 8230 89
imp 249 8231
imp 8232 89
imp 8233 89
imp 372 8234
imp 8235 89
imp 8236 89
all 8237
imp 8238 89
imp 4397 8239
= 25 137
imp 8241 89
all 8242
imp 8243 89
imp 8244 690
all 8245
spec 693 5 1397
spec 8246 5 8247
spec 8240 1 8248
mp 7523 8249 7558
gen 8250
gen 8251
mp 696 8228 8252
intro 8253
= 25 272
imp 8255 89
all 8256
imp 8257 89
imp 8258 690
all 8259
all 8260
imp 693 8261
all 8262
= 25 0
imp 8264 89
all 8265
imp 8266 89
imp 8267 690
all 8268
all 8269
ind 693
imp 368 250
all 8272
imp 8273 89
imp 92 8274
imp 8275 89
imp 8276 89
imp 249 8277
imp 8278 89
spec 688 1 1397
= 70 17
imp 8281 89
all 8282
imp 8283 89
imp 368 368
imp 249 8285
all 8286
imp 8287 89
imp 8284 8288
imp 8289 89
imp 8290 89
imp 429 8291
imp 8292 89
spec 244 5 1397
mp 8267 8294 1397
subst 335 5 0 8295 6426
spec 258 1 1397
subst 8293 0 5 8296 8297
mp 8279 8280 8298
intro 8299
intro 8300
gen 8301
gen 8302
mp 8270 8271 8303
imp 309 7346
= 317 17
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
imp 294 8310
imp 8311 89
imp 315 8312
imp 8313 89
imp 8305 8314
imp 8315 89
imp 8316 89
all 8317
spec 360 1 1397
spec 359 5 8319
imp 677 89
all 8321
imp 8322 89
imp 524 89
all 8324
= 8 137
imp 8326 89
all 8327
imp 8328 89
= 25 433
imp 8330 89
all 8331
imp 8332 89
imp 8333 690
= 25 725
imp 8335 89
all 8336
imp 8337 89
imp 8338 690
all 8339
spec 8340 1 1397
spec 8334 17 8341
= 7 567
imp 8343 89
all 8344
imp 8345 89
spec 363 1 1397
spec 362 122 8347
= 123 567
imp 8349 89
all 8350
imp 8351 89
imp 4405 196
imp 657 8353
imp 118 4450
imp 4475 8355
all 8356
spec 135 203 1397
spec 8357 17 8358
spec 8354 272 8359
mp 8313 1397 1397
intro 8361
intro 8362
mp 8315 1397 8363
intro 8364
dne 8365
= 0 17
imp 8367 89
= 2 122
imp 8369 89
all 8370
imp 8371 89
spec 6487 17 6488
spec 112 17 1397
mp 8372 8373 8374
subst 201 0 17 1397 6493
mp 309 1397 8376
intro 8377
mp 8368 8375 8378
mp 315 8366 8379
mp 294 1397 1397
intro 8381
intro 8382
mp 8311 8380 8383
intro 8384
dne 8385
mp 294 8360 8386
mp 8352 8387 1397
mp 8346 8348 8388
mp 8329 8342 8389
imp 729 508
all 8391
imp 8392 89
imp 372 8393
imp 8394 89
imp 8395 89
imp 507 8396
imp 8397 89
imp 8398 89
all 8399
imp 8400 89
spec 8399 1 1397
= 17 122
imp 6532 8403
+ 436 122
= 8405 137
imp 8406 89
all 8407
imp 8408 89
imp 8409 89
imp 593 8410
imp 8411 89
imp 1174 8412
imp 8413 89
imp 8404 8414
imp 8415 89
imp 729 249
imp 372 8417
all 8418
imp 8419 89
imp 507 8420
imp 8421 89
imp 8422 89
imp 368 8423
imp 8424 89
imp 8425 8398
imp 8416 8426
= 5 137
imp 6178 8428
= 179 725
imp 8430 89
all 8431
imp 8432 89
+ 1731 17
= 8434 433
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
imp 8433 8439
imp 8440 89
imp 1170 8441
imp 8442 89
imp 8429 8443
imp 8444 89
imp 1277 249
imp 368 8446
all 8447
imp 8448 89
imp 729 8449
imp 8450 89
imp 8451 89
imp 249 8452
imp 8453 89
imp 1277 8417
all 8455
imp 8456 89
imp 507 8457
imp 8458 89
imp 8459 89
imp 729 8460
imp 8461 89
imp 8454 8462
imp 8445 8463
all 8464
imp 6176 648
= 179 999
imp 8467 89
all 8468
imp 8469 89
+ 1784 17
= 8471 122
imp 8472 89
all 8473
imp 8474 89
imp 8475 89
imp 8470 8476
imp 8477 89
imp 1805 8478
imp 8479 89
imp 8466 8480
imp 8481 89
imp 1673 249
imp 368 8483
all 8484
imp 8485 89
imp 1277 8486
imp 8487 89
imp 8488 89
imp 249 8489
imp 8490 89
imp 1673 382
all 8492
imp 8493 89
imp 368 8494
imp 8495 89
imp 8496 89
imp 1277 8497
imp 8498 89
imp 8491 8499
imp 8482 8500
all 8501
all 8502
spec 682 122 1397
spec 8503 17 8504
spec 8465 5 8505
spec 8427 1 8506
mp 669 8507 1397
mp 524 8508 1397
mp 677 8402 8509
intro 8510
mp 8401 1397 8511
intro 8512
gen 8513
mp 8325 8390 8514
intro 8515
dne 8516
mp 8323 1397 8517
intro 8518
gen 8519
mp 8318 8320 8520
intro 8521
dne 8522
mp 690 1397 8523
intro 8524
subst 8293 0 5 6427 8297
mp 8279 8280 8526
intro 8527
mp 690 1397 8528
intro 8529
mp 967 8525 8530
intro 8531
dne 8532
intro 8533
gen 8534
gen 8535
intro 8536
gen 8537
mp 8263 8304 8538
mp 694 8254 8539
intro 8540
imp 507 8417
all 8542
imp 8543 89
imp 507 8544
imp 8545 89
imp 8546 89
imp 372 8547
imp 8548 89
imp 8549 8398
imp 729 373
all 8551
imp 8552 89
imp 249 8553
imp 8554 89
imp 8555 89
imp 507 8556
imp 8557 89
imp 368 8417
all 8559
imp 8560 89
imp 507 8561
imp 8562 89
imp 8563 89
imp 249 8564
imp 8565 89
imp 8558 8566
all 8567
spec 393 17 1397
spec 8568 122 8569
spec 8550 1 8570
+ 137 436
= 445 8572
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
all 8577
imp 8578 89
+ 137 1806
+ 433 1731
= 8580 8581
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
all 8586
imp 8587 89
imp 8425 8549
imp 8588 8589
+ 433 1025
+ 122 1784
= 8591 8592
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
all 8597
imp 8598 89
imp 507 8446
all 8600
imp 8601 89
imp 729 8602
imp 8603 89
imp 8604 89
imp 372 8605
imp 8606 89
imp 8607 8454
imp 8599 8608
all 8609
+ 137 1021
+ 122 2699
= 8611 8612
imp 8613 89
all 8614
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
imp 372 8483
all 8620
imp 8621 89
imp 1277 8622
imp 8623 89
imp 8624 89
imp 368 8625
imp 8626 89
imp 8627 8491
imp 8619 8628
all 8629
all 8630
spec 529 122 1397
spec 8631 5 8632
spec 8610 17 8633
spec 8590 1 8634
imp 6532 310
+ 436 5
= 8637 137
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
imp 603 8642
imp 8643 89
imp 1174 8644
imp 8645 89
imp 8636 8646
imp 8647 89
+ 17 1806
= 8649 8581
imp 8650 89
all 8651
imp 8652 89
imp 8653 89
all 8654
imp 8655 89
imp 8648 8656
imp 334 6554
= 345 433
imp 8659 89
all 8660
imp 8661 89
imp 8662 89
imp 344 8663
imp 8664 89
imp 340 8665
imp 8666 89
imp 8658 8667
imp 8668 89
+ 725 316
= 417 8670
imp 8671 89
all 8672
imp 8673 89
imp 8674 89
all 8675
imp 8676 89
imp 8669 8677
all 8678
spec 645 17 1397
spec 8679 122 8680
spec 8657 5 8681
mp 669 8682 1397
mp 8579 8635 8683
mp 524 8684 1397
mp 516 8571 8685
intro 8686
intro 8687
gen 8688
gen 8689
gen 8690
gen 8691
mp 683 8541 8692
intro 8693
imp 309 201
= 7402 137
imp 8696 89
imp 535 8697
imp 8698 89
imp 8699 89
all 8700
imp 8701 89
imp 315 8702
imp 8703 89
imp 8695 8704
imp 8705 89
imp 8706 89
all 8707
= 295 433
imp 8709 89
imp 294 8710
imp 8711 89
imp 8712 89
all 8713
imp 8714 89
imp 340 8715
imp 8716 89
imp 554 8717
imp 8718 89
imp 8719 89
all 8720
imp 8721 89
spec 562 17 1397
spec 8722 5 8723
+ 433 469
= 468 8725
imp 8726 89
all 8727
imp 8728 89
imp 8729 89
all 8730
imp 8731 89
spec 8730 1 1397
+ 5 70
+ 122 7451
= 8734 8735
spec 637 0 1397
= 417 1
+ 158 17
= 8739 1
* 122 0
+ 137 8741
= 1 8742
= 8742 1
= 8742 138
refl 8735
law 8746
subst 8745 7451 0 7453 8747
subst 8744 7093 122 7099 8748
subst 8743 8735 122 8749 8747
= 5 122
imp 309 8751
+ 316 17
= 8753 137
imp 8754 89
all 8755
imp 8756 89
imp 8757 89
imp 4401 8758
imp 8759 89
imp 315 8760
imp 8761 89
imp 8752 8762
imp 8763 89
imp 647 334
= 157 433
imp 8766 89
imp 603 8767
imp 8768 89
imp 8769 89
all 8770
imp 8771 89
imp 653 8772
imp 8773 89
imp 8765 8774
imp 8775 89
imp 647 6554
+ 469 5
= 8778 433
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
imp 535 8783
imp 8784 89
imp 653 8785
imp 8786 89
imp 8777 8787
imp 8788 89
imp 8789 8696
imp 8776 8790
imp 6532 334
= 7 725
imp 8793 89
all 8794
imp 8795 89
= 7545 725
imp 8797 89
imp 8796 8798
imp 8799 89
imp 8800 89
all 8801
imp 8802 89
imp 1174 8803
imp 8804 89
imp 8792 8805
imp 8806 89
= 1 433
imp 6532 8808
= 8637 725
imp 8810 89
all 8811
imp 8812 89
imp 8813 89
imp 603 8814
imp 8815 89
imp 1174 8816
imp 8817 89
imp 8809 8818
imp 8819 89
imp 8820 605
imp 8807 8821
all 8822
= 537 999
imp 8824 89
imp 535 8825
imp 8826 89
imp 8827 89
all 8828
imp 8829 89
imp 315 8830
imp 8831 89
imp 531 8832
imp 8833 89
imp 309 6339
= 317 999
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
imp 294 8840
imp 8841 89
imp 315 8842
imp 8843 89
imp 8835 8844
imp 8845 89
= 295 725
imp 8846 8847
imp 8834 8848
all 8849
all 8850
spec 633 122 1397
spec 8851 17 8852
spec 8823 1 8853
spec 8791 5 8854
mp 8706 8855 1397
mp 8764 8856 1397
subst 8740 122 8735 8750 8857
+ 2924 5
= 1 8739
= 8739 42
refl 345
law 8862
subst 8861 70 2924 3232 8863
subst 8860 345 8859 8864 8863
+ 5 2924
= 25 42
spec 15 5 1397
spec 8867 2924 8868
= 417 25
refl 8734
law 8871
subst 8870 70 2924 3232 8872
subst 8738 8866 8859 8869 8873
subst 8738 8859 345 8865 8874
subst 8738 345 8735 8858 8875
mp 8736 8737 8876
intro 8877
mp 639 8733 8878
intro 8879
mp 8732 1397 8880
intro 8881
gen 8882
mp 8708 8724 8883
intro 8884
dne 8885
intro 8886
gen 8887
gen 8888
gen 8889
mp 646 8694 8890
intro 8891
imp 647 309
+ 594 1
= 8894 433
imp 8895 89
imp 603 8896
imp 8897 89
imp 8898 89
all 8899
imp 8900 89
imp 653 8901
imp 8902 89
imp 8893 8903
imp 8904 89
imp 8789 541
imp 8905 8906
imp 653 8907
imp 8820 608
imp 8807 8909
imp 1174 8910
all 8911
imp 8847 89
imp 294 8913
imp 8914 89
imp 8846 8915
imp 8834 8916
imp 315 8917
all 8918
all 8919
spec 627 122 1397
spec 8920 17 8921
spec 8912 5 8922
spec 8908 1 8923
mp 315 8924 8379
mp 548 8925 1397
mp 328 8926 1397
mp 296 1397 1397
intro 8928
intro 8929
mp 298 8927 8930
intro 8931
dne 8932
mp 296 1397 8933
intro 8934
+ 536 5
= 8936 1
mp 311 1397 1397
intro 8938
intro 8939
mp 327 1397 8940
intro 8941
dne 8942
mp 309 8943 1397
spec 3 1 1397
= 8936 13
spec 49 5 1397
= 536 2924
subst 8948 17 0 1397 4266
subst 4313 7386 0 8947 8949
refl 295
law 8951
subst 8946 69 0 8950 8952
subst 8937 2 1 8945 8953
subst 8937 1 122 8944 8954
mp 296 1397 8955
intro 8956
mp 711 8935 8957
intro 8958
dne 8959
intro 8960
intro 8961
gen 8962
gen 8963
gen 8964
gen 8965
mp 634 8892 8966
intro 8967
mp 545 1397 1397
intro 8969
intro 8970
mp 547 1397 8971
intro 8972
dne 8973
mp 315 8974 1397
= 8936 137
imp 8976 89
imp 657 8977
imp 8978 89
= 658 433
imp 8980 89
all 8981
imp 8982 89
imp 8983 89
imp 657 8984
imp 8985 89
imp 593 8981
imp 8987 89
+ 1566 1
= 8989 725
imp 8990 89
imp 8796 8991
imp 8992 89
imp 648 89
imp 2582 8994
= 179 433
imp 8996 89
all 8997
imp 8998 89
+ 594 5
= 9000 433
imp 9001 89
imp 8999 9002
imp 9003 89
= 589 725
imp 9005 89
all 9006
imp 9007 89
+ 1566 17
= 9009 725
imp 9010 89
imp 9008 9011
imp 9012 89
+ 434 1
= 9014 725
imp 9015 89
imp 8796 9016
imp 9017 89
= 137 5
imp 9019 611
imp 9020 89
imp 9018 9021
imp 9013 9022
= 568 999
imp 9024 89
all 9025
imp 9026 89
+ 986 122
= 9028 999
imp 9029 89
imp 9027 9030
imp 9031 89
= 7 999
imp 9033 89
all 9034
imp 9035 89
+ 1806 1
= 9037 999
imp 9038 89
imp 9036 9039
imp 9040 89
imp 2594 2583
imp 9042 89
imp 9041 9043
imp 9032 9044
all 9045
= 589 1018
imp 9047 89
all 9048
imp 9049 89
+ 1257 17
= 9051 1018
imp 9052 89
imp 9050 9053
imp 9054 89
= 7 1018
imp 9056 89
all 9057
imp 9058 89
+ 1025 1
= 9060 1018
imp 9061 89
imp 9059 9062
imp 9063 89
imp 9064 2610
imp 9055 9065
all 9066
all 9067
= 589 1035
imp 9069 89
all 9070
imp 9071 89
* 1018 122
+ 9073 17
= 9074 1035
imp 9075 89
imp 9072 9076
imp 9077 89
= 7 1035
imp 9079 89
all 9080
imp 9081 89
+ 1021 1
= 9083 1035
imp 9084 89
imp 9082 9085
imp 9086 89
imp 9087 613
imp 9078 9088
all 9089
all 9090
all 9091
= 595 1057
imp 9093 89
imp 593 9094
imp 9095 89
= 604 1057
imp 9097 89
imp 603 9098
imp 9099 89
imp 9100 613
imp 9096 9101
all 9102
all 9103
all 9104
all 9105
spec 620 433 1397
spec 9106 137 9107
spec 9092 122 9108
spec 9068 5 9109
spec 9046 1 9110
spec 9023 17 9111
mp 9004 9112 1397
mp 8988 9113 1397
mp 648 1397 1397
intro 9115
intro 9116
mp 8995 9114 9117
intro 9118
dne 9119
subst 8993 5 17 9120 1397
intro 9121
mp 593 1397 1397
mp 8980 9123 1397
intro 9124
mp 8988 9122 9125
mp 599 1397 9126
intro 9127
gen 9128
mp 8982 1397 9129
intro 9130
dne 9131
intro 9132
mp 8983 1397 1397
intro 9134
intro 9135
mp 8985 1397 9136
intro 9137
dne 9138
mp 8983 9133 9139
intro 9140
mp 657 1397 1397
intro 9142
intro 9143
mp 8985 1397 9144
intro 9145
dne 9146
mp 657 9141 9147
intro 9148
imp 647 8428
imp 653 8986
imp 9151 89
imp 9150 9152
mp 9151 1397 1397
intro 9154
intro 9155
mp 9153 1397 9156
intro 9157
dne 9158
mp 653 9159 1397
mp 8986 9149 9160
intro 9161
mp 538 1397 1397
intro 9163
intro 9164
mp 540 1397 9165
intro 9166
dne 9167
mp 538 9162 9168
intro 9169
mp 535 1397 1397
intro 9171
intro 9172
mp 540 1397 9173
intro 9174
dne 9175
mp 535 9170 9176
intro 9177
mp 541 9178 1397
mp 8979 1397 9179
intro 9180
gen 9181
mp 543 8975 9182
intro 9183
dne 9184
intro 9185
intro 9186
intro 9187
gen 9188
gen 9189
gen 9190
gen 9191
mp 628 8968 9192
intro 9193
= 433 203
imp 9195 89
all 9196
spec 265 137 1397
= 260 272
imp 9199 89
all 9200
imp 9201 89
= 260 567
imp 9203 89
all 9204
imp 9205 89
= 568 5
imp 9207 89
all 9208
imp 9209 89
imp 9210 264
imp 9206 9211
spec 7272 178 7273
spec 9212 137 9213
imp 112 270
spec 185 0 1397
spec 9215 17 9216
mp 8372 9217 8374
mp 9202 9214 9218
intro 9123
intro 9220
mp 598 1397 9221
intro 9222
dne 9223
mp 593 9219 9224
mp 1174 9198 9225
imp 609 89
imp 2581 9227
imp 9228 89
= 568 6
imp 9230 89
all 9231
imp 9232 89
* 203 137
+ 9234 122
= 9235 725
imp 9236 89
imp 9233 9237
imp 9238 89
* 203 17
+ 9240 5
= 9241 725
imp 9242 89
imp 183 9243
imp 9244 89
= 123 433
imp 9246 89
all 9247
imp 9248 89
= 3380 5
imp 9250 89
all 9251
imp 9252 89
= 8 725
imp 9254 89
all 9255
imp 9256 89
= 433 1
imp 9257 9258
imp 9253 9259
spec 224 137 1397
spec 9260 17 9261
= 589 178
imp 9263 89
all 9264
imp 9265 89
* 6 122
+ 9267 17
= 9268 999
+ 58 137
= 9270 999
imp 9271 8329
imp 9269 9272
imp 9266 9273
= 568 272
imp 9275 89
all 9276
imp 9277 89
* 178 5
+ 9279 122
= 9280 1018
* 178 1
+ 9282 433
= 9283 1018
imp 9284 214
imp 9281 9285
imp 9278 9286
all 9287
= 4483 567
imp 9289 89
all 9290
imp 9291 89
+ 6873 137
= 9293 1035
+ 277 17
= 9295 1035
imp 9296 214
imp 9294 9297
imp 9292 9298
all 9299
all 9300
= 575 1057
= 578 1057
imp 9303 214
imp 9302 9304
imp 573 9305
all 9306
all 9307
all 9308
= 575 1068
= 578 1068
imp 9311 214
imp 9310 9312
imp 573 9313
all 9314
all 9315
all 9316
all 9317
spec 587 725 1397
spec 9318 1 9319
spec 9309 5 9320
spec 9301 122 9321
spec 9288 17 9322
spec 9274 137 9323
mp 183 9324 1397
mp 9242 9325 1397
mp 9236 9326 1397
mp 7544 9262 9327
= 4483 178
imp 9329 89
all 9330
imp 9331 89
* 6 433
+ 9333 137
= 9334 999
+ 58 17
= 9336 999
imp 9337 9257
imp 9335 9338
imp 9332 9339
= 7138 272
imp 9341 89
all 9342
imp 9343 89
+ 9279 433
= 9345 1018
+ 9282 122
= 9347 1018
imp 9348 214
imp 9346 9349
imp 9344 9350
all 9351
= 7153 567
imp 9353 89
all 9354
imp 9355 89
+ 6873 725
= 9357 1035
imp 9358 9297
imp 9356 9359
all 9360
all 9361
spec 9309 122 9320
spec 9362 5 9363
spec 9352 137 9364
spec 9340 17 9365
mp 9233 9366 1397
mp 9236 9367 1397
mp 9242 9368 1397
mp 9249 9328 9369
mp 2581 1397 9370
+ 9234 5
= 9235 9372
= 5667 42
imp 9374 2581
= 3427 13
imp 9376 2594
all 9377
spec 46 122 1397
spec 9378 5 9379
spec 9375 9234 9380
= 9334 1
= 999 1
= 9268 9336
refl 137
law 9385
subst 8808 137 17 9370 9386
refl 9241
law 9388
subst 9384 17 137 9387 9389
= 1 9268
subst 9391 9241 725 1397 9389
subst 9383 9241 9372 9390 9392
subst 9382 725 9372 9393 1397
mp 9373 9381 9394
mp 609 9371 9395
intro 9396
intro 9397
mp 9242 1397 1397
intro 9399
intro 9400
mp 9244 1397 9401
intro 9402
dne 9403
mp 9242 9398 9404
intro 9405
mp 183 1397 1397
intro 9407
intro 9408
mp 9244 1397 9409
intro 9410
dne 9411
mp 183 9406 9412
intro 9413
+ 1435 17
= 9415 999
imp 9416 89
imp 4450 9417
imp 9418 89
subst 9419 433 203 1397 1397
mp 9245 9414 9420
intro 9421
mp 9236 1397 1397
intro 9423
intro 9424
mp 9238 1397 9425
intro 9426
dne 9427
mp 9236 9422 9428
intro 9429
mp 9233 1397 1397
intro 9431
intro 9432
mp 9238 1397 9433
intro 9434
dne 9435
mp 9233 9430 9436
intro 9437
= 4483 5
imp 9439 89
all 9440
imp 9441 89
+ 2344 137
= 9443 999
imp 9444 89
imp 9442 9445
imp 9446 89
subst 9447 433 203 1397 1397
mp 9239 9438 9448
mp 9229 1397 9449
intro 9450
gen 9451
mp 9197 9226 9452
intro 9453
dne 9454
intro 9455
intro 9456
gen 9457
gen 9458
gen 9459
gen 9460
gen 9461
gen 9462
mp 621 9194 9463
intro 9464
* 569 17
+ 9466 137
s 9467
+ 9468 1
= 9469 9467
imp 9470 89
all 9471
imp 9472 89
spec 191 575 1397
* 569 5
+ 9475 122
+ 9476 1
= 9477 9467
imp 9478 89
all 9479
imp 9480 89
= 9469 9476
imp 9482 89
all 9483
imp 9484 89
* 7137 122
+ 9486 433
s 9487
+ 9488 1
+ 7143 137
= 9489 9490
imp 9491 89
all 9492
imp 9493 89
+ 9490 1
= 9495 5
imp 9496 89
all 9497
imp 9498 89
= 9489 5
imp 9500 89
all 9501
imp 9502 89
imp 9499 9503
imp 9494 9504
* 7152 137
+ 9506 725
s 9507
+ 9508 1
= 9509 17
imp 9510 89
all 9511
imp 9512 89
= 9509 5
imp 9514 89
all 9515
imp 9516 89
imp 118 9517
imp 9513 9518
all 9519
s 575
spec 135 9521 1397
spec 9520 578 9522
spec 9505 575 9523
+ 9466 569
+ 9525 1
= 9526 9476
imp 9527 89
all 9528
imp 9529 89
= 9469 9525
imp 9531 89
all 9532
imp 9533 89
+ 9486 7137
= 9489 9535
imp 9536 89
all 9537
imp 9538 89
+ 9535 1
= 9540 5
imp 9541 89
all 9542
imp 9543 89
imp 9544 9503
imp 9539 9545
+ 574 567
spec 9520 9547 9522
spec 9546 578 9548
+ 9466 567
+ 9550 1
= 9551 9525
imp 9552 89
all 9553
imp 9554 89
= 9469 9550
imp 9556 89
all 9557
imp 9558 89
+ 9486 569
= 9489 9560
imp 9561 89
all 9562
imp 9563 89
+ 9560 1
= 9565 5
imp 9566 89
all 9567
imp 9568 89
imp 9569 9503
imp 9564 9570
+ 574 272
spec 9520 9572 9522
spec 9571 9547 9573
= 9521 9572
= 9468 1
imp 9576 9503
spec 120 9521 1397
spec 9577 9572 9578
= 1 9550
addS 574 122
law 9581
refl 9572
law 9583
subst 9580 9572 9521 9582 9584
mp 9575 9579 9585
mp 9559 9574 9586
+ 9466 1
= 9588 9466
imp 9589 89
all 9590
imp 9591 89
+ 9486 1
= 9593 9486
imp 9594 89
all 9595
imp 9596 89
+ 9486 5
= 9565 9598
imp 9599 89
all 9600
imp 9601 89
imp 9442 9602
imp 9597 9603
+ 9506 1
= 9605 9506
imp 9606 89
all 9607
imp 9608 89
+ 9506 17
+ 9610 1
+ 9506 5
= 9611 9612
imp 9613 89
all 9614
imp 9615 89
imp 118 9616
imp 9609 9617
all 9618
s 1018
* 9620 433
+ 9621 1
= 9622 122
imp 9623 89
all 9624
imp 9625 89
+ 9621 17
+ 9627 1
= 9628 145
imp 9629 89
all 9630
imp 9631 89
imp 118 9632
imp 9626 9633
all 9634
all 9635
spec 154 574 1397
spec 9636 574 9637
spec 9619 272 9638
spec 9604 567 9639
spec 107 574 1397
mp 9592 9640 9641
mp 573 9642 1397
mp 9555 9587 9643
mp 9534 9549 9644
+ 9475 1
= 9646 9476
imp 9647 89
all 9648
imp 9649 89
= 9526 9475
imp 9651 89
all 9652
imp 9653 89
= 9540 7143
imp 9655 89
all 9656
imp 9657 89
= 7144 5
imp 9659 89
all 9660
imp 9661 89
imp 9662 9544
imp 9658 9663
+ 9506 7152
+ 9665 1
= 9666 17
imp 9667 89
all 9668
imp 9669 89
= 9666 5
imp 9671 89
all 9672
imp 9673 89
imp 118 9674
imp 9670 9675
all 9676
spec 135 9547 1397
spec 9677 577 9678
spec 9664 578 9679
* 569 178
+ 9681 1
= 9682 9475
imp 9683 89
all 9684
imp 9685 89
= 9526 9681
imp 9687 89
all 9688
imp 9689 89
* 7137 272
= 9540 9691
imp 9692 89
all 9693
imp 9694 89
+ 9691 1
= 9696 5
imp 9697 89
all 9698
imp 9699 89
imp 9700 9544
imp 9695 9701
* 567 6
spec 9677 9703 9678
spec 9702 577 9704
= 9547 9703
= 9525 1
imp 9707 9544
spec 120 9547 1397
spec 9708 9703 9709
= 1 9681
mulS 567 5
law 9712
refl 9703
law 9714
subst 9711 9703 9547 9713 9715
mp 9706 9710 9716
mp 9690 9705 9717
= 4483 569
imp 9719 89
all 9720
imp 9721 89
= 7138 7137
imp 9723 89
all 9724
imp 9725 89
* 7137 5
= 9696 9727
imp 9728 89
all 9729
imp 9730 89
imp 4450 9731
imp 9726 9732
= 7153 7152
imp 9734 89
all 9735
imp 9736 89
* 7152 5
= 7159 9738
imp 9739 89
all 9740
imp 9741 89
imp 118 9742
imp 9737 9743
all 9744
+ 9620 1
= 9746 122
imp 9747 89
all 9748
imp 9749 89
* 9620 17
+ 9751 1
= 9752 158
imp 9753 89
all 9754
imp 9755 89
imp 118 9756
imp 9750 9757
all 9758
all 9759
spec 167 567 1397
spec 9760 567 9761
spec 9745 6 9762
spec 9733 1 9763
spec 107 567 1397
mp 9722 9764 9765
mp 196 9766 1397
mp 9686 9718 9767
mp 9654 9680 9768
= 578 578
spec 9648 17 1397
refl 578
law 9772
mp 9770 9771 9773
intro 9774
mp 9650 9769 9775
mp 9530 9645 9776
mp 9485 9524 9777
= 578 575
= 9476 1
imp 9780 9499
spec 120 578 1397
spec 9781 575 9782
= 1 9467
refl 575
law 9785
subst 9784 575 433 1397 9786
subst 9780 433 575 9787 1397
mp 9779 9783 9788
mp 9481 9778 9789
mp 9473 9474 9790
intro 9791
mp 196 9792 7187
intro 9793
dne 9794
intro 9795
intro 9796
intro 9797
gen 9798
gen 9799
gen 9800
gen 9801
gen 9802
gen 9803
mp 588 9465 9804
intro 9805
imp 7346 89
spec 220 1 1397
spec 219 5 9808
imp 131 89
imp 9810 4368
spec 216 5 1397
spec 9811 1 9812
mp 210 9813 1397
mp 214 9809 9814
spec 7510 1 7511
subst 7346 1 5 1397 7358
mp 114 9816 9817
mp 118 1397 9818
intro 9819
mp 9807 9815 9820
intro 9821
gen 9822
gen 9823
mp 566 9806 9824
intro 9825
= 295 137
imp 9827 89
imp 294 9828
imp 9829 89
imp 9830 89
all 9831
imp 9832 89
imp 9833 89
all 9834
imp 9835 89
imp 264 9836
spec 307 5 1397
spec 9837 1 9838
mp 264 9839 6505
imp 8708 89
imp 647 201
imp 608 89
all 9843
imp 9844 89
imp 653 9845
imp 9846 89
imp 9842 9847
imp 9848 89
imp 9849 89
all 9850
imp 9851 89
spec 9850 5 1397
imp 541 8905
imp 608 8807
all 9855
imp 8915 8834
all 9857
all 9858
spec 552 122 1397
spec 9859 17 9860
spec 9856 5 9861
spec 9854 1 9862
mp 299 9863 1397
mp 548 9853 9864
intro 9865
mp 9852 1397 9866
intro 9867
gen 9868
mp 301 1397 9869
intro 9870
dne 9871
mp 9841 1397 9872
intro 9873
gen 9874
mp 304 9840 9875
intro 9876
dne 9877
mp 561 1397 9878
intro 9879
= 0 0
imp 201 9881
* 5 0
+ 9883 1
= 9884 17
imp 9885 89
imp 344 9886
imp 9887 89
imp 9888 89
all 9889
imp 9890 89
imp 264 9891
imp 9892 89
imp 9882 9893
imp 9894 89
spec 559 0 1397
intro 6493
mp 9882 1397 9897
spec 6469 1 6470
mp 264 9899 1397
mp 6467 9900 7367
intro 9901
dne 9902
intro 9903
mp 9892 9898 9904
intro 9905
mp 9895 9896 9906
intro 9907
mp 561 1397 9908
intro 9909
mp 202 9880 9910
intro 9911
dne 9912
gen 9913
gen 9914
mp 563 9826 9915
intro 9916
spec 6469 17 6470
= 260 178
imp 9919 89
all 9920
imp 9921 89
imp 196 264
imp 9922 9923
spec 7272 203 7273
spec 9924 17 9925
spec 9215 1 9216
mp 112 9927 6500
mp 270 9926 9928
mp 298 1397 8383
intro 9930
dne 9931
mp 294 9929 9932
mp 315 9918 9933
mp 8367 9934 6443
intro 9935
dne 9936
intro 9937
mp 531 1397 9938
spec 542 1 1397
mp 299 9940 1397
intro 9941
intro 9942
mp 545 9939 9943
intro 9944
intro 9945
gen 9946
gen 9947
gen 9948
gen 9949
mp 553 9917 9950
intro 9951
+ 122 69
+ 0 70
= 9953 9954
imp 9955 89
all 9956
imp 9957 89
imp 9958 89
all 9959
imp 9960 89
spec 431 1 1397
spec 430 5 9962
+ 137 69
= 9964 9954
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
all 9969
imp 9970 89
+ 137 70
= 9953 9972
imp 9973 89
all 9974
imp 9975 89
imp 9976 89
all 9977
imp 9978 89
+ 137 158
+ 433 316
= 9980 9981
imp 9982 89
all 9983
imp 9984 89
imp 9985 89
all 9986
imp 9987 89
+ 433 158
+ 17 316
= 9989 9990
imp 9991 89
all 9992
imp 9993 89
imp 9994 89
all 9995
imp 9996 89
= 9980 9990
imp 9998 89
all 9999
imp 10000 89
imp 10001 89
all 10002
imp 10003 89
imp 9997 10004
imp 9988 10005
+ 433 467
= 10007 479
imp 10008 89
all 10009
imp 10010 89
imp 10011 89
all 10012
imp 10013 89
= 10007 470
imp 10015 89
all 10016
imp 10017 89
imp 10018 89
all 10019
imp 10020 89
imp 477 10021
imp 10014 10022
all 10023
spec 465 1 1397
spec 464 5 10025
spec 10024 17 10026
spec 10006 0 10027
+ 122 70
= 9964 10029
imp 10030 89
all 10031
imp 10032 89
imp 10033 89
all 10034
imp 10035 89
= 417 9981
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
all 10041
imp 10042 89
imp 9997 10043
spec 489 1 1397
spec 488 17 10045
spec 10044 5 10046
+ 433 1806
+ 17 1731
= 10048 10049
imp 10050 89
all 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
imp 10056 9997
imp 1507 10057
= 316 725
imp 10059 89
all 10060
imp 10061 89
+ 122 1025
+ 17 1784
= 10063 10064
imp 10065 89
all 10066
imp 10067 89
imp 10068 89
all 10069
imp 10070 89
imp 10071 477
imp 10062 10072
all 10073
spec 499 1 1397
spec 498 122 10075
spec 10074 17 10076
spec 10058 5 10077
mp 513 1397 1397
intro 10079
intro 10080
mp 515 1397 10081
intro 10082
dne 10083
mp 512 10084 1524
intro 10085
dne 10086
mp 372 10078 10087
mp 444 10088 1397
mp 10036 10047 10089
mp 9979 10028 10090
spec 502 1 1397
spec 501 17 10092
mp 515 1397 6332
intro 10094
dne 10095
mp 368 10093 10096
mp 9971 10091 10097
mp 9961 9963 10098
mp 249 1397 10099
mp 372 1397 10087
imp 507 1531
all 10102
imp 10103 89
imp 1507 10104
imp 10105 89
imp 10106 89
imp 908 10107
mp 10106 1397 1397
intro 10109
intro 10110
mp 10108 1397 10111
intro 10112
dne 10113
mp 10103 1397 1397
intro 10115
intro 10116
mp 10105 10114 10117
intro 10118
dne 10119
spec 10102 1 10120
+ 433 69
= 10122 9954
imp 10123 89
all 10124
imp 10125 89
imp 10126 89
all 10127
imp 10128 89
spec 430 122 9962
= 10122 9972
imp 10131 89
all 10132
imp 10133 89
imp 10134 89
all 10135
imp 10136 89
+ 725 158
= 10138 9981
imp 10139 89
all 10140
imp 10141 89
imp 10142 89
all 10143
imp 10144 89
= 10138 9990
imp 10146 89
all 10147
imp 10148 89
imp 10149 89
all 10150
imp 10151 89
imp 9997 10152
imp 10145 10153
+ 999 467
= 10155 479
imp 10156 89
all 10157
imp 10158 89
imp 10159 89
all 10160
imp 10161 89
= 10155 470
imp 10163 89
all 10164
imp 10165 89
imp 10166 89
all 10167
imp 10168 89
imp 477 10169
imp 10162 10170
all 10171
spec 464 122 10025
spec 10172 17 10173
spec 10154 0 10174
+ 433 70
= 9964 10176
imp 10177 89
all 10178
imp 10179 89
imp 10180 89
all 10181
imp 10182 89
spec 10044 122 10046
= 70 725
imp 10185 89
all 10186
imp 10187 89
= 8591 10064
imp 10189 89
all 10190
imp 10191 89
imp 10192 89
all 10193
imp 10194 89
imp 10195 9997
imp 10188 10196
+ 122 1021
+ 17 2699
= 10198 10199
imp 10200 89
all 10201
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
imp 10206 477
imp 6735 10207
all 10208
spec 498 137 10075
spec 10209 17 10210
spec 10197 122 10211
mp 507 10212 1397
+ 137 1731
= 10048 10214
imp 10215 89
all 10216
imp 10217 89
imp 10218 89
all 10219
imp 10220 89
+ 725 1025
= 10222 10064
imp 10223 89
all 10224
imp 10225 89
imp 10226 89
all 10227
imp 10228 89
+ 17 1025
+ 725 1784
= 10230 10231
imp 10232 89
all 10233
imp 10234 89
imp 10235 89
all 10236
imp 10237 89
imp 10229 10238
+ 17 1021
= 10240 8612
imp 10241 89
all 10242
imp 10243 89
imp 10244 89
all 10245
imp 10246 89
imp 10206 10247
all 10248
spec 489 137 1397
spec 10249 122 10250
spec 10239 17 10251
mp 10221 10252 1397
mp 8588 10213 10253
mp 10183 10184 10254
mp 10137 10175 10255
mp 368 10093 1397
mp 9971 10256 10257
mp 10129 10130 10258
mp 372 10121 10259
mp 507 10260 1397
intro 10261
intro 10262
gen 10263
mp 518 10101 10264
intro 10265
mp 521 10100 10266
intro 10267
intro 10268
intro 10269
gen 10270
gen 10271
gen 10272
gen 10273
mp 530 9952 10274
intro 10275
+ 0 469
= 468 10277
imp 10278 89
all 10279
imp 10280 89
imp 10281 89
all 10282
imp 10283 89
+ 17 8741
= 10285 418
imp 10286 89
all 10287
imp 10288 89
spec 10282 0 1397
+ 5 7451
= 10291 9954
spec 10287 1 1397
= 10285 1
+ 0 158
= 1 10295
= 10295 1
+ 0 2924
spec 3 2924 1397
= 10295 2
refl 9954
law 10301
subst 10300 70 2924 3232 10302
subst 10297 10298 2924 10299 10303
subst 10296 9954 2924 10304 10302
subst 7444 2924 9954 10305 3232
subst 610 70 9954 10306 7460
+ 5 0
add0 5
law 10309
= 10285 25
refl 10291
law 10312
subst 10311 7451 0 7453 10313
subst 10294 10308 5 10310 10314
subst 10294 5 9954 10307 10315
mp 10292 10293 10316
intro 10317
mp 10289 10290 10318
intro 10319
mp 10284 1397 10320
intro 10321
gen 10322
mp 428 1397 10323
intro 10324
dne 10325
intro 10326
gen 10327
gen 10328
mp 503 10276 10329
intro 10330
+ 122 1731
= 8580 10332
imp 10333 89
all 10334
imp 10335 89
imp 10336 89
all 10337
imp 10338 89
+ 137 1784
= 8591 10340
imp 10341 89
all 10342
imp 10343 89
imp 10344 89
all 10345
imp 10346 89
+ 725 1021
+ 433 2699
= 10348 10349
imp 10350 89
all 10351
imp 10352 89
imp 10353 89
all 10354
imp 10355 89
* 999 536
+ 433 10357
= 10358 10340
imp 10359 89
all 10360
imp 10361 89
spec 10354 69 1397
* 725 69
+ 137 10364
+ 122 3987
= 10365 10366
spec 10360 70 1397
= 10358 1
* 1022 5
+ 137 10370
* 1641 17
+ 433 10372
= 10373 1
+ 433 1022
= 10375 1
= 8580 1
+ 122 3986
* 1641 5
+ 137 10379
= 10380 1
* 1 2953
+ 10382 122
* 999 158
+ 137 10384
= 1 10385
= 10385 1
+ 122 10382
spec 7087 10382 7088
= 10385 138
= 10384 1
* 725 2924
* 999 929
= 10393 1
* 1 1022
* 5 1641
= 10396 59
refl 10395
law 10398
subst 10397 1022 2953 4972 10399
* 3260 17
* 5419 1
* 5 1784
= 10402 10403
spec 85 725 4051
spec 10404 17 10405
* 1731 17
* 1025 122
= 10408 1435
spec 4970 1 4971
refl 10407
law 10411
subst 10409 1731 3260 10410 10412
= 1 10408
spec 5316 1 5317
spec 3991 17 10415
subst 10414 10407 10392 10416 10412
subst 10394 10407 10401 10413 10417
subst 10394 10401 10395 10406 10418
subst 10394 10395 10382 10400 10419
= 10384 1784
refl 3987
law 10422
subst 10421 70 2924 3232 10423
subst 10391 10392 10382 10420 10424
refl 10366
law 10426
subst 10390 3987 10382 10425 10427
subst 10387 10388 10383 10389 10428
subst 10386 10366 10383 10429 10427
= 10380 138
= 10379 1
* 3195 5
= 10433 1
* 17 3260
* 122 5419
= 10436 1
* 2924 725
spec 8146 725 8147
* 70 725
* 158 999
= 10441 4969
refl 10440
law 10443
subst 10442 70 2924 3232 10444
= 1 10441
spec 1426 725 8155
subst 10446 10440 10435 10447 10444
subst 10437 10440 10438 10445 10448
subst 10437 10438 10382 10439 10449
* 122 1025
= 10451 316
refl 3975
law 10453
subst 10452 1731 3260 10410 10454
spec 5300 1 5301
subst 10434 3975 10435 10455 10456
subst 10434 10435 10382 10450 10457
= 10379 64
refl 3986
law 10460
subst 10459 1022 2953 4972 10461
subst 10432 3974 10382 10458 10462
refl 10378
law 10464
subst 10431 3986 10382 10463 10465
subst 10381 10388 10383 10389 10466
subst 10381 10383 10366 10430 10467
+ 137 64
= 8580 10469
= 1 1641
refl 1022
law 10472
subst 10471 1022 433 1397 10473
refl 437
law 10475
subst 10470 433 1022 10474 10476
subst 10377 10378 10366 10468 10477
subst 10376 437 10366 10478 1397
+ 433 2924
= 10373 10480
refl 10371
law 10482
subst 10481 1022 433 1397 10483
subst 10374 435 10366 10479 10484
* 5 2953
+ 10486 137
= 1 10373
+ 137 10486
spec 3428 10486 3429
= 10373 3426
= 10372 1
* 2953 5
* 3195 17
= 10494 1
* 17 2949
* 122 3000
= 10497 1
* 922 725
spec 1423 725 1429
* 69 725
* 536 999
= 10502 4969
refl 10501
law 10504
subst 10503 69 922 1438 10505
= 1 10502
spec 1444 725 1449
subst 10507 10501 10496 10508 10505
subst 10498 10501 10499 10506 10509
subst 10498 10499 10486 10500 10510
* 17 1806
* 122 1592
= 10513 316
spec 4970 5 4971
refl 10512
law 10516
subst 10514 1806 2949 10515 10517
spec 5300 5 5301
subst 10495 10512 10496 10518 10519
subst 10495 10496 10486 10511 10520
= 10372 2924
refl 10370
law 10523
subst 10522 1022 2953 4972 10524
subst 10492 10493 10486 10521 10525
subst 10491 10370 10486 10526 10483
subst 10374 10489 10487 10490 10527
subst 10488 10371 10487 10528 10483
= 10358 3426
= 10357 1
* 725 922
* 999 749
= 10533 1
* 5 1022
* 17 1641
= 10536 70
refl 10535
law 10538
subst 10537 1022 2953 4972 10539
* 2949 17
* 3000 1
* 17 1784
= 10542 10543
spec 1427 725 1428
spec 10544 17 10545
* 1806 17
* 1592 122
= 10548 1435
refl 10547
law 10550
subst 10549 1806 2949 10515 10551
= 1 10548
* 1592 1
* 999 70
= 10554 10555
spec 5316 5 5317
spec 10556 17 10557
subst 10553 10547 10532 10558 10551
subst 10534 10547 10541 10552 10559
subst 10534 10541 10535 10546 10560
subst 10534 10535 10486 10540 10561
= 10357 1784
refl 10364
law 10564
subst 10563 69 922 1438 10565
subst 10531 10532 10486 10562 10566
refl 10365
law 10568
subst 10530 10364 10486 10567 10569
subst 10369 10489 10487 10490 10570
subst 10369 10487 10371 10529 10571
subst 10369 10371 10366 10485 10572
mp 10367 10368 10573
intro 10574
mp 10362 10363 10575
intro 10576
mp 10356 1397 10577
intro 10578
gen 10579
mp 440 1397 10580
intro 10581
dne 10582
mp 10347 1397 10583
intro 10584
gen 10585
mp 443 1397 10586
intro 10587
dne 10588
mp 10339 1397 10589
intro 10590
gen 10591
mp 493 1397 10592
intro 10593
dne 10594
intro 10595
intro 10596
gen 10597
gen 10598
gen 10599
gen 10600
mp 500 10331 10601
intro 10602
spec 8586 1 1397
= 470 468
spec 8574 5 1397
+ 137 1026
= 1 10607
refl 468
law 10609
subst 10608 468 470 1397 10610
mp 10605 10606 10611
intro 10612
mp 8576 10604 10613
intro 10614
mp 8588 1397 10615
intro 10616
gen 10617
mp 473 1397 10618
intro 10619
dne 10620
mp 8579 1397 10621
intro 10622
gen 10623
mp 476 1397 10624
intro 10625
dne 10626
intro 10627
gen 10628
gen 10629
gen 10630
mp 490 10603 10631
intro 10632
= 10048 10332
imp 10634 89
all 10635
imp 10636 89
imp 10637 89
all 10638
imp 10639 89
= 10222 10340
imp 10641 89
all 10642
imp 10643 89
imp 10644 89
all 10645
imp 10646 89
+ 999 1021
= 10648 10349
imp 10649 89
all 10650
imp 10651 89
imp 10652 89
all 10653
imp 10654 89
+ 1018 5442
+ 725 1063
= 10656 10657
imp 10658 89
all 10659
imp 10660 89
imp 10661 89
all 10662
imp 10663 89
* 1018 143
+ 999 10665
= 10666 10349
imp 10667 89
all 10668
imp 10669 89
spec 10662 145 1397
* 999 145
+ 725 10672
* 999 25
+ 137 10674
= 10673 10675
spec 10668 25 1397
= 10666 1
+ 725 1641
+ 10679 1025
+ 999 5056
+ 10681 1264
= 10682 1
+ 433 1592
+ 10684 1025
+ 725 9073
+ 10686 1264
= 10687 1
+ 8591 1592
+ 725 1264
+ 10690 9073
= 10691 1
+ 10340 1592
+ 433 1021
+ 10694 9073
= 10695 1
+ 3000 137
+ 4969 10697
* 1018 145
+ 433 10699
= 1 10700
= 10700 1
+ 4969 3000
+ 137 10703
* 122 1018
+ 5406 10705
+ 433 10706
= 10707 1
+ 137 3000
+ 4969 10709
+ 433 10705
+ 5406 10711
+ 5406 1
= 10712 10713
spec 3428 3000 3429
refl 10710
law 10716
subst 10714 10709 10697 10715 10717
+ 433 10713
+ 5406 3426
= 10719 10720
+ 725 8
+ 5 3380
= 10722 10723
all 10724
spec 34 137 1397
spec 10725 4969 10726
spec 10721 3000 10727
subst 10708 10710 10698 10718 10728
= 10700 3426
= 10699 1
* 999 42
+ 5 122
* 1018 10733
= 10734 1
+ 1784 1592
+ 1021 9073
= 10737 1
+ 4969 1592
+ 5406 9073
= 10740 10713
spec 5432 17 5433
refl 10739
law 10743
subst 10741 1592 3000 10742 10744
+ 1 9073
= 10737 10746
spec 5432 1 5433
refl 10736
law 10749
subst 10747 1784 4969 10748 10750
subst 10738 10739 10703 10745 10751
* 1018 8
+ 1021 2699
= 10753 10754
* 1035 8
+ 5442 1063
= 10756 10757
all 10758
spec 74 999 1397
spec 10759 1 10760
spec 10755 17 10761
subst 10735 10736 10703 10752 10762
= 10699 2699
+ 1 122
= 123 10765
spec 15 17 1397
spec 10766 1 10767
refl 10674
law 10769
subst 10764 25 42 10768 10770
subst 10731 10732 10703 10763 10771
refl 10675
law 10773
subst 10730 10674 10703 10772 10774
subst 10702 10704 10698 10729 10775
subst 10701 10675 10698 10776 10774
+ 4969 137
+ 10778 3000
+ 5406 433
+ 10780 10705
= 10781 1
+ 10780 1
= 10783 10720
+ 5409 5
+ 10785 1
+ 5409 8
= 10786 10787
all 10788
spec 23 4969 1397
spec 10789 137 10790
spec 10784 3000 10791
subst 10782 10710 10698 10718 10792
+ 10778 1592
+ 10780 9073
= 10795 10783
refl 10794
law 10797
subst 10796 1592 3000 10742 10798
= 10695 10746
= 10694 1
+ 137 4969
spec 3428 4969 3429
= 10694 3426
refl 10340
law 10805
subst 10804 1784 4969 10748 10806
subst 10801 10802 10778 10803 10807
refl 10693
law 10809
subst 10800 10340 10778 10808 10810
subst 10696 10794 10779 10799 10811
subst 10696 10779 10698 10793 10812
subst 10696 10698 10675 10777 10813
= 10691 10746
refl 10689
law 10816
subst 10815 8591 10340 1397 10817
subst 10692 10693 10675 10814 10818
+ 3000 433
+ 5419 10820
= 1 10691
+ 5419 433
+ 10823 3000
+ 5421 725
+ 10825 10705
= 10826 1
+ 433 3000
+ 5419 10828
+ 725 10705
+ 5421 10830
= 10831 5633
spec 3382 3000 3383
refl 10829
law 10834
subst 10832 10828 10820 10833 10835
+ 10825 1
+ 5421 3380
= 10837 10838
spec 5600 433 5601
spec 10839 3000 10840
subst 10827 10829 10821 10836 10841
+ 10823 1592
+ 10825 9073
= 10844 10837
refl 10843
law 10846
subst 10845 1592 3000 10742 10847
= 10690 1
+ 433 5419
spec 3382 5419 3383
= 10690 3380
refl 8591
law 10853
subst 10852 1025 5419 5434 10854
subst 10849 10850 10823 10851 10855
subst 10815 8591 10823 10856 10817
subst 10692 10843 10824 10848 10857
subst 10692 10824 10821 10842 10858
subst 10822 10689 10821 10859 10817
+ 10820 5419
+ 10705 725
+ 10862 5421
= 10863 1
+ 3000 10823
+ 10705 5633
+ 10705 1
+ 5421 10867
= 10866 10868
* 137 1035
+ 10870 8
+ 10870 1
+ 5 10872
= 10871 10873
all 10874
spec 34 3000 1397
spec 10875 5419 10876
spec 10869 433 10877
+ 3000 10850
+ 725 5421
+ 10705 10880
= 10881 10867
refl 10879
law 10883
subst 10882 10850 10823 10851 10884
+ 10862 1
+ 10705 3380
= 10886 10887
+ 10870 5
+ 10889 1
= 10890 10871
all 10891
spec 23 3000 1397
spec 10892 433 10893
spec 10888 5419 10894
subst 10864 10879 10865 10885 10895
subst 10864 10865 10821 10878 10896
+ 10820 1025
+ 10862 1264
= 10899 10886
refl 10898
law 10901
subst 10900 1025 5419 5434 10902
= 10687 5617
= 10686 1
= 10686 3380
refl 10684
law 10907
subst 10906 1592 3000 10742 10908
subst 10905 10828 10820 10833 10909
refl 10685
law 10911
subst 10904 10684 10820 10910 10912
subst 10688 10898 10861 10903 10913
subst 10688 10861 10821 10897 10914
subst 10688 10821 10689 10860 10915
subst 10688 10689 10675 10819 10916
= 10682 5617
refl 10680
law 10919
subst 10918 10679 10684 1397 10920
subst 10683 10685 10675 10917 10921
+ 3195 725
+ 5419 10923
= 1 10682
+ 10923 5419
* 137 1018
+ 10927 999
+ 10928 5421
= 10929 1
+ 5419 725
+ 3195 10931
+ 10927 5633
+ 10927 1
+ 5421 10934
= 10933 10935
* 433 1035
+ 10937 8
+ 10937 1
+ 5 10939
= 10938 10940
all 10941
spec 34 3195 1397
spec 10942 5419 10943
spec 10936 725 10944
+ 725 5419
+ 3195 10946
+ 999 5421
+ 10927 10948
= 10949 10934
spec 4997 5419 4998
refl 10947
law 10952
subst 10950 10946 10931 10951 10953
+ 10928 1
+ 10927 4995
= 10955 10956
+ 10937 5
+ 10958 1
= 10959 10938
all 10960
spec 23 3195 1397
spec 10961 725 10962
spec 10957 5419 10963
subst 10930 10947 10932 10954 10964
subst 10930 10932 10924 10945 10965
+ 10923 1025
+ 10928 1264
= 10968 10955
refl 10967
law 10970
subst 10969 1025 5419 5434 10971
= 10681 1
+ 725 3195
spec 4997 3195 4998
= 10681 4995
spec 5432 122 5433
refl 10679
law 10978
subst 10976 1641 3195 10977 10979
subst 10973 10974 10923 10975 10980
subst 10918 10679 10923 10981 10920
subst 10683 10967 10926 10972 10982
subst 10683 10926 10924 10966 10983
subst 10925 10680 10924 10984 10920
+ 5419 3195
+ 725 10986
+ 5421 10927
+ 999 10988
= 10989 1
+ 5419 10974
+ 999 10927
+ 5421 10992
= 10993 5633
refl 10991
law 10995
subst 10994 10974 10923 10975 10996
+ 999 5633
+ 5421 4995
= 10998 10999
+ 1018 8
+ 1018 1
+ 5 11002
= 11001 11003
all 11004
spec 34 725 1397
spec 11005 5419 11006
spec 11000 3195 11007
subst 10990 10991 10924 10997 11008
= 10666 4995
= 10665 1
* 999 10733
* 1018 3395
= 11013 1
+ 1025 1641
+ 1264 5056
= 11016 1
+ 5419 1641
+ 5421 5056
= 11019 5633
refl 11018
law 11021
subst 11020 1641 3195 10977 11022
+ 1 5056
= 11016 11024
refl 11015
law 11026
subst 11025 1025 5419 5434 11027
subst 11017 11018 10986 11023 11028
* 1018 25
+ 1264 2699
= 11030 11031
spec 10759 5 10760
spec 11032 122 11033
subst 11014 11015 10986 11029 11034
= 10665 2699
spec 7087 5 7088
refl 10672
law 11038
subst 11036 145 10733 11037 11039
subst 11011 11012 10986 11035 11040
refl 10673
law 11042
subst 11010 10672 10986 11041 11043
subst 10678 10987 10924 11009 11044
subst 10678 10924 10680 10985 11045
subst 10678 10680 10675 10922 11046
mp 10676 10677 11047
intro 11048
mp 10670 10671 11049
intro 11050
mp 10664 1397 11051
intro 11052
gen 11053
mp 10343 1397 11054
intro 11055
dne 11056
mp 10655 1397 11057
intro 11058
gen 11059
mp 10346 1397 11060
intro 11061
dne 11062
mp 10647 1397 11063
intro 11064
gen 11065
mp 440 1397 11066
intro 11067
dne 11068
mp 10640 1397 11069
intro 11070
gen 11071
mp 443 1397 11072
intro 11073
dne 11074
intro 11075
intro 11076
gen 11077
gen 11078
gen 11079
gen 11080
mp 466 10633 11081
intro 11082
+ 122 156
= 469 11084
imp 11085 89
all 11086
imp 11087 89
= 469 156
imp 11089 89
all 11090
imp 11091 89
= 436 3416
imp 11093 89
all 11094
imp 11095 89
= 436 137
imp 11097 89
all 11098
imp 11099 89
imp 11096 11100
imp 4287 11101
= 1731 18
imp 11103 89
all 11104
imp 11105 89
= 1731 17
imp 11107 89
all 11108
imp 11109 89
imp 11106 11110
imp 4297 11111
all 11112
spec 415 122 1397
spec 11113 17 11114
spec 11102 158 11115
= 158 158
spec 11090 5 1397
mp 11117 11118 4918
intro 11119
mp 11092 11116 11120
= 316 417
spec 11086 1 1397
= 1 11084
refl 417
law 11125
subst 11124 417 418 1397 11126
+ 0 467
= 1 11128
= 11128 1
+ 0 1435
spec 3 1435 1397
= 11128 2
refl 418
law 11134
subst 11133 316 1435 3362 11135
subst 11130 11131 1435 11132 11136
subst 11129 418 1435 11137 11135
subst 2868 1435 418 11138 3362
subst 2868 418 417 11127 11139
mp 11122 11123 11140
intro 11141
mp 11088 11121 11142
mp 494 1397 11143
intro 11144
gen 11145
mp 421 1397 11146
intro 11147
dne 11148
mp 398 1397 11149
intro 11150
gen 11151
mp 424 1397 11152
intro 11153
dne 11154
intro 11155
gen 11156
gen 11157
mp 432 11083 11158
intro 11159
+ 5 17
= 316 11161
imp 11162 89
all 11163
imp 11164 89
= 469 18
imp 11166 89
all 11167
imp 11168 89
imp 11169 898
imp 8188 11170
= 436 18
imp 11172 89
all 11173
imp 11174 89
imp 11175 4287
imp 7885 11176
all 11177
spec 410 17 1397
spec 11178 1 11179
spec 11171 5 11180
mp 406 11181 1397
spec 8867 1 8868
subst 898 8 13 11183 1397
mp 11165 11182 11184
intro 11185
intro 11186
gen 11187
gen 11188
gen 11189
mp 416 11160 11190
intro 11191
+ 6251 1
= 11193 137
imp 11194 89
all 11195
imp 11196 89
spec 102 137 1397
subst 4297 0 17 6443 11198
intro 11199
= 123 0
imp 11201 89
all 11202
imp 11203 89
spec 244 17 1397
+ 122 137
+ 11206 1
+ 0 137
= 11207 11208
imp 11209 89
all 11210
imp 11211 89
+ 3416 1
= 11213 6446
imp 11214 89
all 11215
imp 11216 89
= 138 0
imp 11218 89
all 11219
imp 11220 89
imp 11217 11221
+ 3370 1
= 11223 18
imp 11224 89
all 11225
imp 11226 89
imp 11227 7424
all 11228
spec 176 17 1397
spec 11229 0 11230
spec 11222 122 11231
= 11193 11208
imp 11233 89
all 11234
imp 11235 89
= 11207 6251
imp 11237 89
all 11238
imp 11239 89
+ 137 433
+ 11241 1
= 11242 994
imp 11243 89
all 11244
imp 11245 89
+ 994 1
= 11247 5
imp 11248 89
all 11249
imp 11250 89
= 11242 5
imp 11252 89
all 11253
imp 11254 89
imp 11251 11255
imp 11246 11256
+ 0 122
+ 4958 1
= 11259 17
imp 11260 89
all 11261
imp 11262 89
= 11259 5
imp 11264 89
all 11265
imp 11266 89
imp 118 11267
imp 11263 11268
all 11269
+ 17 122
spec 135 11271 1397
spec 11270 973 11272
spec 11257 11258 11273
= 11271 973
= 11206 1
imp 11276 11255
spec 120 11271 1397
spec 11277 973 11278
= 1 6251
spec 7087 17 7088
refl 973
law 11282
subst 11280 973 11271 11281 11283
mp 11275 11279 11284
mp 11240 11274 11285
= 138 11208
imp 11287 89
all 11288
imp 11289 89
= 11247 433
imp 11291 89
all 11292
imp 11293 89
imp 7428 11251
imp 11294 11295
+ 4952 1
= 11297 17
imp 11298 89
all 11299
imp 11300 89
= 11297 5
imp 11302 89
all 11303
imp 11304 89
imp 118 11305
imp 11301 11306
all 11307
spec 135 973 1397
spec 11308 122 11309
spec 11296 11258 11310
mp 11197 11311 1397
= 122 11258
imp 2595 7428
spec 120 122 1397
spec 11314 11258 11315
= 1 11208
spec 3 122 1397
refl 11258
law 11319
subst 11317 11258 122 11318 11320
mp 11313 11316 11321
mp 11290 11312 11322
mp 11236 11286 11323
mp 11212 11232 11324
mp 11204 11205 11325
mp 309 11200 11326
intro 11327
= 9014 137
imp 11329 89
all 11330
imp 11331 89
= 11193 434
imp 11333 89
all 11334
imp 11335 89
= 11247 1022
imp 11337 89
all 11338
imp 11339 89
+ 1022 1
= 11341 5
imp 11342 89
all 11343
imp 11344 89
imp 11345 11251
imp 11340 11346
spec 11308 469 11309
spec 11347 122 11348
= 973 469
= 6251 1
imp 11351 11251
spec 120 973 1397
spec 11352 469 11353
= 1 434
refl 469
law 11356
subst 11355 469 973 1397 11357
mp 11350 11354 11358
mp 11336 11349 11359
= 7545 137
imp 11361 89
all 11362
imp 11363 89
= 9014 1026
imp 11365 89
all 11366
imp 11367 89
= 11341 2628
imp 11369 89
all 11370
imp 11371 89
+ 2628 1
= 11373 5
imp 11374 89
all 11375
imp 11376 89
imp 11377 11345
imp 11372 11378
+ 1641 1
= 11380 17
imp 11381 89
all 11382
imp 11383 89
= 11380 5
imp 11385 89
all 11386
imp 11387 89
imp 118 11388
imp 11384 11389
all 11390
spec 135 469 1397
spec 11391 467 11392
spec 11379 122 11393
= 3426 433
imp 11395 89
all 11396
imp 11397 89
= 3380 725
imp 11399 89
all 11400
imp 11401 89
= 11341 1806
imp 11403 89
all 11404
imp 11405 89
imp 118 11406
imp 11402 11407
= 4995 999
imp 11409 89
all 11410
imp 11411 89
+ 1592 1
= 11413 1025
imp 11414 89
all 11415
imp 11416 89
imp 118 11417
imp 11412 11418
all 11419
= 11002 122
imp 11421 89
all 11422
imp 11423 89
+ 1264 1
= 11425 158
imp 11426 89
all 11427
imp 11428 89
imp 118 11429
imp 11424 11430
all 11431
all 11432
spec 167 137 1397
spec 11433 137 11434
spec 11420 1 11435
spec 11408 5 11436
spec 107 137 1397
mp 11398 11437 11438
mp 214 11439 9814
mp 11368 11394 11440
= 467 122
= 1026 1
imp 11443 11377
spec 120 467 1397
spec 11444 122 11445
mp 11442 11446 1397
mp 11364 11441 11447
mp 11332 11360 11448
mp 11197 11328 11449
mp 8192 1397 11450
intro 11451
= 1731 137
imp 11453 89
all 11454
imp 11455 89
spec 11454 1 1397
= 8572 6251
= 3360 5667
= 1806 137
imp 11459 11460
+ 1 1592
= 11462 13
= 1592 5
imp 11463 11464
all 11465
spec 46 436 1397
spec 11466 122 11467
spec 11461 137 11468
= 10048 1
+ 2628 1806
= 11471 1
* 725 145
= 11473 1
= 11473 1731
refl 7222
law 11476
subst 11475 25 5 1397 11477
subst 11474 434 6251 1397 11478
= 1 11473
* 725 123
+ 2628 1731
= 11481 11482
* 999 8
+ 1025 1784
= 11484 11485
all 11486
spec 74 433 1397
spec 11487 17 11488
spec 11483 1 11489
subst 11480 7222 7223 11490 11477
subst 11472 7222 6251 11479 11491
= 10048 3360
= 1 2628
refl 1026
law 11495
subst 11494 1026 137 1397 11496
refl 8572
law 11498
subst 11493 137 1026 11497 11499
subst 11470 7223 6251 11492 11500
mp 11458 11469 11501
mp 8189 11457 11502
intro 11503
mp 11456 1397 11504
intro 11505
gen 11506
mp 117 1397 11507
intro 11508
dne 11509
mp 8192 1397 11510
intro 11511
mp 210 11452 11512
intro 11513
dne 11514
mp 8192 1397 11515
intro 11516
gen 11517
mp 7198 1397 11518
intro 11519
dne 11520
mp 8188 1397 11521
intro 11522
gen 11523
mp 397 1397 11524
intro 11525
dne 11526
intro 11527
intro 11528
gen 11529
gen 11530
gen 11531
mp 411 11192 11532
intro 11533
mp 378 1397 1397
intro 11535
intro 11536
mp 380 1397 11537
intro 11538
dne 11539
mp 377 11540 6279
intro 11541
dne 11542
mp 249 1397 11543
mp 380 1397 6332
intro 11545
dne 11546
mp 368 1397 11547
mp 915 1397 1397
intro 11549
intro 11550
mp 917 6700 11551
intro 11552
dne 11553
spec 914 1 11554
mp 372 11555 1397
mp 368 11556 1397
intro 11557
intro 11558
gen 11559
mp 384 11548 11560
intro 11561
mp 387 11544 11562
intro 11563
intro 11564
gen 11565
gen 11566
gen 11567
mp 394 11534 11568
intro 11569
+ 17 51
+ 11571 1
+ 5 51
= 11572 11573
imp 11574 89
all 11575
imp 11576 89
= 11213 18
imp 11578 89
all 11579
imp 11580 89
imp 11581 7501
all 11582
spec 176 5 1397
spec 11583 1 11584
spec 174 51 11585
= 179 11573
imp 11587 89
all 11588
imp 11589 89
= 11572 178
imp 11591 89
all 11592
imp 11593 89
+ 7086 1
= 11595 272
imp 11596 89
all 11597
imp 11598 89
= 11595 5
imp 11600 89
all 11601
imp 11602 89
imp 4450 11603
imp 11599 11604
+ 7090 1
= 11606 17
imp 11607 89
all 11608
imp 11609 89
= 11606 5
imp 11611 89
all 11612
imp 11613 89
imp 118 11614
imp 11610 11615
all 11616
spec 135 11573 1397
spec 11617 6 11618
spec 11605 6913 11619
= 11573 6
= 11571 1
imp 11622 11603
spec 120 11573 1397
spec 11623 6 11624
= 1 178
= 178 1
spec 8867 51 8868
= 1 11571
s 10308
s 6415
= 11631 203
refl 11630
law 11633
subst 11632 10308 5 10310 11634
addS 5 0
law 11636
subst 11622 11630 6 11635 11637
refl 11573
law 11639
subst 11629 11573 6 11638 11640
subst 11627 11573 7075 11628 11641
refl 6
law 11643
subst 11626 6 7075 11642 11644
subst 11622 7075 6 11645 11628
mp 11621 11625 11646
mp 11594 11620 11647
= 7 11573
imp 11649 89
all 11650
imp 11651 89
imp 196 4450
imp 9266 11653
= 568 17
imp 11655 89
all 11656
imp 11657 89
imp 118 9210
imp 11658 11659
all 11660
spec 135 6 1397
spec 11661 203 11662
spec 11654 6913 11663
mp 183 11664 1397
= 203 6913
= 6 1
imp 11667 196
spec 120 203 1397
spec 11668 6913 11669
= 1 11573
spec 15 1 1397
spec 14 51 11672
refl 6913
law 11674
subst 11671 6913 260 11673 11675
= 11573 1
+ 1 0
s 11678
= 11630 203
add0 1
law 11681
refl 11679
law 11683
subst 11680 11678 1 11682 11684
addS 1 0
law 11686
subst 11677 11679 203 11685 11687
subst 11671 6913 203 11688 11675
subst 11667 6913 260 11673 11689
subst 11667 260 6913 11676 11690
mp 11666 11670 11691
mp 11652 11665 11692
mp 11590 11648 11693
mp 11577 11586 11694
intro 11695
gen 11696
gen 11697
mp 364 11570 11698
intro 11699
imp 328 89
all 11701
imp 11702 89
imp 8789 89
all 11704
imp 11705 89
spec 11704 1 1397
imp 541 8789
imp 608 8820
all 11709
imp 8915 8846
all 11711
all 11712
spec 332 122 1397
spec 11713 17 11714
spec 11710 5 11715
spec 11708 1 11716
mp 299 11717 1397
mp 328 11707 11718
intro 11719
mp 11706 1397 11720
intro 11721
gen 11722
mp 301 1397 11723
intro 11724
dne 11725
mp 11703 1397 11726
intro 11727
gen 11728
mp 304 9840 11729
intro 11730
dne 11731
mp 359 1397 11732
intro 11733
= 5 5
imp 201 11735
+ 59 17
= 11737 17
imp 11738 89
all 11739
imp 11740 89
imp 11741 89
imp 196 11742
imp 11743 89
imp 264 11744
imp 11745 89
imp 11736 11746
imp 11747 89
spec 357 5 1397
intro 6426
mp 11736 1397 11750
mp 11745 11751 9904
intro 11752
mp 11748 11749 11753
intro 11754
mp 359 1397 11755
intro 11756
mp 202 11734 11757
intro 11758
dne 11759
gen 11760
gen 11761
mp 361 11700 11762
intro 11763
mp 311 1397 9938
mp 294 1397 9932
spec 319 5 1397
mp 298 1397 8930
intro 11768
dne 11769
mp 296 11767 11770
intro 11771
mp 321 11766 11772
intro 11773
intro 11774
mp 325 11765 11775
intro 11776
intro 11777
gen 11778
gen 11779
gen 11780
gen 11781
mp 333 11764 11782
intro 11783
spec 265 1 1397
mp 264 11785 1397
imp 8702 89
all 11787
imp 11788 89
imp 8715 89
all 11790
imp 11791 89
subst 335 5 203 1397 6426
= 7 178
imp 11794 89
all 11795
imp 11796 89
+ 9282 5
= 11798 137
imp 11799 89
all 11800
imp 11801 89
imp 11802 89
imp 11797 11803
imp 11804 89
imp 11805 89
all 11806
spec 289 1 1397
spec 288 17 11808
+ 6873 1
= 11810 433
imp 11811 89
imp 8346 11812
imp 11813 89
imp 11814 89
all 11815
imp 11816 89
imp 11817 89
all 11818
imp 11819 89
= 7 569
imp 11821 89
all 11822
imp 11823 89
+ 574 1
= 11825 725
imp 11826 89
imp 11824 11827
imp 11828 89
imp 11829 89
all 11830
imp 11831 89
imp 11832 89
all 11833
imp 11834 89
spec 11833 1 1397
= 179 272
imp 11837 89
all 11838
imp 11839 89
imp 11840 11800
imp 11841 89
spec 11815 5 1397
mp 11840 1397 1397
mp 11799 11844 1397
intro 11845
mp 11842 11843 11846
intro 11847
mp 11817 11836 11848
intro 11849
mp 11835 1397 11850
intro 11851
gen 11852
mp 11801 1397 11853
intro 11854
dne 11855
intro 11856
mp 11802 1397 1397
intro 11858
intro 11859
mp 11804 1397 11860
intro 11861
dne 11862
mp 11802 11857 11863
intro 11864
mp 11797 1397 1397
intro 11866
intro 11867
mp 11804 1397 11868
intro 11869
dne 11870
mp 11797 11865 11871
intro 11872
mp 11805 11873 1397
mp 11820 1397 11874
intro 11875
gen 11876
mp 11807 11809 11877
intro 11878
dne 11879
subst 11792 203 5 11793 11880
mp 11789 1397 11881
intro 11882
gen 11883
mp 206 11786 11884
intro 11885
dne 11886
intro 11887
gen 11888
gen 11889
mp 308 11784 11890
intro 11891
= 278 178
imp 11893 89
all 11894
imp 11895 89
imp 11896 89
imp 276 11897
imp 11898 89
imp 11899 89
all 11900
imp 11901 89
imp 288 11902
all 11903
= 11798 0
imp 11905 89
all 11906
imp 11907 89
imp 11908 89
imp 11797 11909
imp 11910 89
imp 11911 89
all 11912
imp 11913 89
ind 288
+ 58 0
= 11916 0
imp 11917 89
all 11918
imp 11919 89
imp 11920 89
imp 270 11921
imp 11922 89
spec 11912 0 1397
spec 270 1 1397
mp 270 1397 11925
* 203 0
+ 11927 0
= 11928 0
spec 11918 0 1397
* 6 0
+ 11931 0
= 11932 1
mul0 203
law 11934
add0 11927
law 11936
subst 11933 11927 0 11935 11937
mp 11929 11930 11938
intro 11939
mp 11920 11926 11940
intro 11941
mp 11923 11924 11942
intro 11943
mp 11914 11915 11944
+ 577 5
= 11946 272
imp 11947 89
all 11948
imp 11949 89
imp 11950 89
imp 8346 11951
imp 11952 89
imp 11953 89
all 11954
imp 11955 89
mp 282 1397 1397
intro 11957
intro 11958
mp 284 1397 11959
intro 11960
dne 11961
* 569 1
+ 11963 5
= 11964 567
imp 11965 89
all 11966
imp 11967 89
imp 11968 89
imp 11824 11969
imp 11970 89
imp 11971 89
all 11972
imp 11973 89
= 6 272
imp 11975 89
s 178
+ 11977 1
= 11978 567
imp 11979 89
all 11980
imp 11981 89
+ 577 178
= 11983 272
imp 11984 89
all 11985
imp 11986 89
imp 11987 89
imp 11982 11988
imp 11989 89
spec 11972 6 1397
= 179 567
imp 11992 89
all 11993
imp 11994 89
imp 11627 89
s 272
+ 11997 1
= 11998 5
imp 11999 89
all 12000
imp 12001 89
imp 11996 12002
imp 4450 12003
spec 220 6 1397
spec 12004 272 12005
mp 11995 12006 1397
mp 11976 12007 1397
mp 11982 1397 12008
+ 277 6
= 12010 178
spec 11985 1 1397
+ 574 178
= 12013 1
s 278
+ 574 17
s 12016
= 12017 203
refl 12015
law 12019
subst 12018 278 17 1397 12020
addS 277 5
law 12022
subst 12014 12015 178 12021 12023
mp 12011 12012 12024
intro 12025
mp 11987 12009 12026
intro 12027
mp 11990 11991 12028
intro 12029
mp 11974 1397 12030
intro 12031
+ 577 0
= 12033 272
imp 12034 89
all 12035
imp 12036 89
imp 12037 89
imp 9206 12038
imp 12039 89
spec 11972 0 1397
spec 270 122 1397
mp 9206 1397 12042
* 272 203
+ 12044 0
= 12045 178
spec 12035 203 1397
+ 9703 0
= 12048 1
+ 277 272
= 9547 1
+ 64 1
+ 64 178
= 12052 12053
= 1 567
subst 11626 6 272 1397 11644
refl 272
law 12057
subst 12055 272 6 12056 12058
+ 58 6
refl 12060
law 12061
subst 12054 6 272 12059 12062
subst 12051 12010 178 12024 12063
mulS 272 1
law 12065
add0 12044
law 12067
subst 12049 12044 12050 12066 12068
subst 12049 12050 178 12064 12069
mp 12046 12047 12070
intro 12071
mp 12037 12043 12072
intro 12073
mp 12040 12041 12074
intro 12075
mp 11974 1397 12076
intro 12077
mp 11976 12032 12078
intro 12079
dne 12080
mp 11974 1397 12081
intro 12082
gen 12083
mp 281 11962 12084
intro 12085
dne 12086
intro 12087
mp 276 1397 1397
intro 12089
intro 12090
mp 284 1397 12091
intro 12092
dne 12093
mp 276 12088 12094
mp 11956 1397 12095
intro 12096
gen 12097
mp 287 1397 12098
intro 12099
dne 12100
intro 12101
gen 12102
mp 11904 11945 12103
gen 12104
mp 290 11892 12105
intro 12106
gen 9928
mp 271 12107 12108
intro 12109
spec 208 1 1397
mp 202 12111 9902
intro 12112
gen 12113
mp 266 12110 12114
intro 12115
mp 102 1397 6343
spec 92 1 1397
mp 92 1397 12118
intro 1397
intro 12120
gen 12121
mp 252 12119 12122
intro 12123
mp 255 12117 12124
intro 12125
gen 12126
mp 259 12116 12127
intro 12128
spec 224 1 1397
spec 223 0 12130
mp 243 12131 1397
mp 112 12132 6500
intro 12133
gen 12134
mp 245 12129 12135
intro 12136
imp 127 89
= 231 230
= 123 137
imp 12140 89
all 12141
imp 12142 89
= 230 8023
imp 12144 8403
imp 12143 12145
= 8023 231
imp 12147 609
imp 7501 12148
all 12149
spec 236 5 1397
spec 12150 17 12151
spec 12146 1 12152
imp 4405 89
imp 12154 8329
spec 216 17 1397
spec 12155 5 12156
mp 12138 12157 1397
mp 687 12153 12158
* 122 6
= 1 12160
refl 230
law 12162
subst 12161 230 231 1397 12163
mp 12139 12159 12164
subst 335 5 17 12165 6426
mp 37 1397 12166
intro 12167
= 8023 230
= 122 17
imp 12169 12170
imp 142 12171
* 137 203
= 12173 231
imp 12174 9019
imp 7424 12175
all 12176
spec 236 17 1397
spec 12177 5 12178
spec 12172 1 12179
mp 127 12180 1397
mp 232 12181 1397
mp 37 1397 12182
intro 12183
mp 12138 12168 12184
intro 12185
dne 12186
intro 12187
gen 12188
gen 12189
gen 12190
mp 240 12137 12191
intro 12192
* 1 6
= 12194 0
= 137 138
= 1 7095
refl 7093
law 12198
subst 12197 7093 122 7099 12199
subst 12196 0 1 7367 12200
subst 2595 123 17 1397 12201
intro 12202
= 12052 0
+ 922 1
= 12205 0
imp 12206 201
spec 228 64 1397
spec 12207 1 12208
+ 922 5
= 12210 1
* 5 178
= 1 12212
mulS 1 5
law 12214
refl 12194
law 12216
subst 12213 12194 12052 12215 12217
subst 12211 12194 0 1397 12218
mp 12204 12209 12219
mp 201 12203 12220
intro 12221
+ 12160 12194
+ 12160 0
= 12223 12224
+ 1 12212
= 12226 11678
= 12212 0
imp 12227 12228
* 17 272
+ 1 12230
= 12231 13
= 12230 5
imp 12232 12233
all 12234
spec 46 12194 1397
spec 12235 0 12236
spec 12229 12160 12237
* 137 178
+ 12239 12212
= 12240 1
* 123 6
* 3416 178
= 12243 1
* 17 6
* 122 178
= 12246 1
+ 12239 0
= 1 12248
add0 12160
law 12250
refl 12224
law 12252
subst 12249 12224 12160 12251 12253
= 1 12239
refl 12160
law 12256
subst 12255 12160 12245 1397 12257
subst 12247 12160 12224 12254 12258
* 1 178
= 12243 12260
refl 12242
law 12262
subst 12261 123 17 1397 12263
subst 12244 12245 12224 12259 12264
+ 929 122
+ 64 12266
+ 1 12267
= 1 12243
* 10765 7075
+ 5 137
+ 51 17
* 12271 12272
= 12273 1
+ 1 64
+ 12275 12266
+ 5 922
+ 12277 1
+ 5 12205
= 12278 12279
spec 23 1 1397
spec 22 64 12281
spec 12280 12266 12282
* 1 7075
* 122 7075
+ 12284 12285
* 5 12272
* 137 12272
+ 12287 12288
= 12289 1
+ 12275 12285
+ 12277 12288
= 12292 12278
= 12288 1
+ 122 929
spec 7087 929 7088
+ 6565 158
+ 6527 156
= 12298 1
+ 122 158
+ 137 156
= 12301 138
refl 12300
law 12303
subst 12302 158 929 1456 12304
= 12298 7065
refl 12297
law 12307
subst 12306 6565 122 6567 12308
subst 12299 12300 12295 12305 12309
* 137 260
+ 6527 469
= 12311 12312
* 433 8
+ 434 436
= 12314 12315
all 12316
spec 74 122 1397
spec 12317 51 12318
spec 12313 5 12319
subst 12294 12297 12295 12310 12320
subst 12294 12295 12266 12296 12321
refl 12291
law 12323
subst 12293 12285 12266 12322 12324
+ 1 12288
= 12289 12326
= 12287 1
+ 52 64
+ 7505 922
+ 1 922
= 12330 12331
spec 53 1 1397
refl 12329
law 12334
subst 12332 52 1 12333 12335
* 5 260
+ 7505 59
= 12337 12338
spec 74 1 1397
spec 73 51 12340
spec 12339 5 12341
subst 12328 12329 12275 12336 12342
refl 12286
law 12344
subst 12327 12284 12275 12343 12345
subst 12290 12291 12276 12325 12346
* 12271 1
+ 59 469
= 12348 12349
spec 80 1 1397
spec 79 122 12351
spec 12350 7075 12352
subst 12274 12286 12276 12347 12353
subst 12274 12276 12268 12283 12354
* 10765 6
* 12271 178
= 12357 12348
refl 12356
law 12359
subst 12358 6 7075 11642 12360
spec 7087 1 7088
subst 12261 123 10765 12362 12263
subst 12244 12356 12270 12361 12363
subst 12244 12270 12268 12355 12364
subst 12269 12242 12268 12365 12263
+ 12266 12275
+ 744 137
+ 12368 12277
= 12369 1
+ 64 122
+ 1 12371
+ 929 12372
+ 922 137
+ 5 12374
+ 744 12375
= 12376 1
+ 929 12371
+ 1 12378
+ 744 12374
+ 5 12380
= 12381 8
+ 744 12205
+ 922 3074
= 12383 12384
spec 3495 64 3496
spec 12385 122 12386
refl 12379
law 12388
subst 12382 12378 12267 12387 12389
+ 5 3074
= 3601 12391
spec 3495 1 3496
spec 12392 12371 12393
subst 12377 12379 12268 12390 12394
+ 122 12275
+ 929 12396
+ 137 12277
+ 744 12398
= 12399 3074
= 12398 1
+ 122 64
+ 1 12402
+ 137 922
+ 5 12404
= 12405 8
spec 7087 64 7088
refl 12403
law 12408
subst 12406 12402 12371 12407 12409
+ 137 8
+ 5 138
= 12411 12412
+ 433 8
+ 5 3426
= 12414 12415
all 12416
spec 34 122 1397
spec 12417 1 12418
spec 12413 64 12419
subst 12401 12403 12372 12410 12420
refl 12397
law 12422
subst 12400 12396 12372 12421 12423
+ 12368 1
+ 744 138
= 12425 12426
spec 3577 122 3578
spec 12427 12275 12428
subst 12370 12397 12373 12424 12429
subst 12370 12373 12268 12395 12430
+ 12266 12194
+ 12368 12212
= 12433 12425
= 12212 1
= 12212 59
subst 12436 6 7075 11642 12217
subst 12435 12284 12275 12343 12437
refl 12432
law 12439
subst 12434 12194 12275 12438 12440
= 12240 12226
= 12239 1
= 12239 469
subst 12444 6 7075 11642 12257
subst 12443 12285 12266 12322 12445
refl 12223
law 12447
subst 12442 12160 12266 12446 12448
subst 12241 12432 12367 12441 12449
subst 12241 12367 12268 12431 12450
subst 12241 12268 12242 12366 12451
subst 12241 12242 12224 12265 12452
mp 12225 12238 12453
mp 12195 12222 12454
mp 12170 1397 12455
intro 12456
gen 12457
mp 126 1397 12458
intro 12459
dne 12460
intro 12461
intro 12462
gen 12463
gen 12464
gen 12465
mp 237 12193 12466
intro 12467
+ 5 203
= 12469 0
= 203 0
imp 12470 12471
imp 227 12472
all 12473
= 11678 0
imp 12475 9881
ind 227
mp 12476 12477 9897
= 9 0
nz 8
law 12480
s 18
= 12482 1
+ 17 6
= 1 12484
addS 5 1
law 12486
refl 12469
law 12488
subst 12485 12469 9 12487 12489
subst 12483 12469 0 1397 12490
mp 12479 12481 12491
intro 12492
dne 12493
intro 12494
intro 12495
gen 12496
mp 12474 12478 12497
gen 12498
mp 229 12468 12499
intro 12500
= 179 17
imp 12502 89
all 12503
imp 12504 89
spec 191 5 1397
spec 11661 1 11662
spec 8356 5 12507
imp 611 4450
imp 131 12509
spec 220 5 1397
spec 12510 1 12511
mp 118 12512 1397
mp 197 12513 1397
mp 196 12508 12514
mp 214 12515 1397
mp 12505 12506 12516
intro 12517
dne 12518
intro 12519
intro 12520
gen 12521
gen 12522
mp 225 12501 12523
intro 12524
mp 202 12111 1397
spec 876 1 1397
+ 567 5
= 12528 1
= 1 143
refl 145
law 12531
subst 12530 145 17 1397 12532
subst 310 17 145 12533 2876
= 12528 138
+ 51 10765
+ 122 203
+ 137 6
= 1 12538
= 12538 1
+ 122 260
+ 137 7075
= 12542 1
+ 51 123
+ 51 3416
= 12545 260
refl 12544
law 12547
subst 12546 123 10765 12362 12548
+ 137 260
+ 51 138
= 12550 12551
spec 12417 51 12418
spec 12552 1 12553
subst 12543 12544 12536 12549 12554
= 12538 138
refl 12537
law 12557
subst 12556 203 260 11690 12558
subst 12540 12541 12536 12555 12559
subst 12539 12537 12536 12560 12558
+ 7049 1
+ 7051 5
= 12563 1
+ 7051 1
= 12565 12551
+ 7075 1
+ 51 8
= 12567 12568
all 12569
spec 23 51 1397
spec 12570 122 12571
spec 12566 1 12572
subst 12564 12544 12536 12549 12573
= 12528 13
refl 589
law 12576
subst 12575 272 7049 7109 12577
subst 12529 12562 12536 12574 12578
subst 12529 12536 12537 12561 12579
subst 12535 203 5 11793 12580
subst 12529 145 17 12534 12581
mp 4472 12527 12582
intro 12583
mp 878 1397 12584
intro 12585
gen 12586
mp 206 12526 12587
intro 12588
dne 12589
mp 4475 1397 12590
intro 12591
= 122 123
= 1 7093
refl 6415
law 12595
subst 12594 6415 17 6417 12596
subst 12593 0 1 7367 12597
subst 2582 25 5 1397 12598
mp 37 1397 12599
intro 12600
dne 12601
mp 4475 1397 12602
intro 12603
mp 202 12592 12604
intro 12605
dne 12606
mp 4475 1397 12607
intro 12608
gen 12609
mp 117 1397 12610
intro 12611
dne 12612
intro 12613
intro 12614
gen 12615
gen 12616
mp 221 12525 12617
intro 12618
= 8 178
imp 12620 89
all 12621
imp 12622 89
imp 871 12623
all 12624
imp 216 12625
all 12626
imp 112 89
imp 12628 243
all 12629
ind 216
mp 112 1397 6500
intro 12632
dne 12633
intro 12634
gen 12635
mp 12630 12631 12636
= 8 567
imp 12638 89
all 12639
imp 12640 89
spec 185 1 1397
spec 184 17 12642
spec 12155 1 1397
imp 4405 9233
spec 185 17 1397
spec 12645 1 12646
mp 131 12647 1397
subst 9210 203 5 11793 12648
mp 4475 1397 12649
intro 12650
mp 9810 12644 12651
mp 4368 12643 12652
subst 12641 203 5 11793 12653
mp 8258 1397 12654
intro 12655
gen 12656
mp 206 12526 12657
intro 12658
dne 12659
mp 12623 1397 12660
intro 12661
= 8 272
imp 12663 89
all 12664
imp 12665 89
spec 112 6 1397
subst 12666 0 1 7367 12667
mp 12623 1397 12668
intro 12669
mp 202 12662 12670
intro 12671
dne 12672
intro 12673
gen 12674
intro 12675
gen 12676
mp 12627 12637 12677
mp 217 12619 12678
intro 12679
imp 12471 89
= 6 203
imp 12682 89
all 12683
imp 12684 89
imp 12681 12685
imp 208 12686
all 12687
imp 9881 89
= 0 203
imp 12690 89
all 12691
imp 12692 89
imp 12689 12693
ind 208
mp 9881 1397 6493
intro 12696
dne 12697
intro 12698
mp 12694 12695 12699
= 203 203
spec 12683 1 1397
refl 203
law 12703
mp 12701 12702 12704
intro 12705
intro 12706
intro 12707
gen 12708
mp 12688 12700 12709
mp 209 12680 12710
intro 12711
mp 196 12508 1397
spec 120 1 1397
spec 119 5 12714
subst 335 5 1 1397 6426
mp 7346 12715 12716
mp 214 12713 12717
mp 12505 12506 12718
intro 12719
intro 12720
gen 12721
gen 12722
mp 200 12712 12723
intro 12724
nz 1
law 12726
= 12469 10308
+ 1 6
= 12729 11678
= 6 0
imp 12730 12731
+ 1 178
= 12733 13
= 178 5
imp 12734 12735
all 12736
spec 46 203 1397
spec 12737 0 12738
spec 12732 5 12739
= 12484 1
+ 178 5
= 12742 1
= 1 6415
refl 10308
law 12745
subst 12744 10308 5 10310 12746
subst 12743 5 10308 12747 1397
+ 51 13
= 1 12742
+ 12272 5
= 12751 1
+ 51 18
= 12753 260
refl 12568
law 12755
subst 12754 8 13 11183 12756
+ 12272 1
+ 51 25
= 12758 12759
spec 12570 5 12571
spec 12760 1 12761
subst 12752 12568 12749 12757 12762
= 12742 13
refl 7
law 12765
subst 12764 6 7075 11642 12766
subst 12743 12567 12749 12763 12767
subst 12750 7 12749 12768 12766
+ 5 260
+ 17 7075
= 12771 1
+ 17 260
= 12773 12759
+ 122 8
+ 5 123
= 12775 12776
all 12777
spec 34 5 1397
spec 12778 51 12779
spec 12774 1 12780
subst 12772 12568 12749 12757 12781
= 12484 25
subst 12783 203 260 11690 12489
subst 12741 12770 12749 12782 12784
subst 12741 12749 7 12769 12785
subst 12741 7 10308 12748 12786
mp 12728 12740 12787
mp 12471 12727 12788
mp 89 1397 12789
intro 12790
gen 12791
mp 189 1397 12792
intro 12793
dne 12794
intro 12795
gen 12796
mp 192 12725 12797
intro 12798
spec 9264 1 1397
+ 272 5
= 12801 203
= 1 145
refl 25
law 12804
subst 12803 25 5 1397 12805
subst 335 5 25 12806 6426
= 12801 1
+ 51 42
s 25
s 145
= 1 12811
= 12811 1
+ 42 51
+ 10733 51
= 12815 1
+ 1 12272
= 12770 12568
spec 34 1 1397
spec 33 51 12819
spec 12818 17 12820
+ 1 11571
+ 5 7086
= 12823 8
spec 10766 51 10767
refl 12822
law 12826
subst 12824 11571 12272 12825 12827
+ 10733 1
= 12829 12776
spec 22 17 12281
spec 12830 51 12831
subst 12816 12822 12817 12828 12832
subst 12816 12817 12809 12821 12833
s 42
= 1 12815
+ 42 0
s 12837
+ 10733 0
s 12839
= 12840 203
add0 42
law 12842
refl 12838
law 12844
subst 12841 12837 42 12843 12845
addS 42 0
law 12847
subst 12816 12838 12835 12846 12848
refl 12814
law 12850
subst 12836 12814 12835 12849 12851
= 12811 203
refl 12810
law 12854
subst 12853 25 42 10768 12855
subst 12813 12835 12814 12852 12856
subst 12813 12814 12809 12834 12857
subst 12812 12810 12809 12858 12855
+ 7049 5
= 12860 1
+ 51 145
= 12862 260
refl 12759
law 12864
subst 12863 25 42 10768 12865
= 12562 12544
spec 12570 17 12571
spec 12867 1 12868
subst 12861 12759 12809 12866 12869
= 12801 13
= 272 1
= 1 7086
= 7086 1
= 7094 203
refl 11631
law 12876
subst 12875 6415 17 6417 12877
addS 17 0
law 12879
subst 12874 11631 178 12878 12880
refl 11571
law 12882
subst 12873 11571 178 12881 12883
subst 12872 11571 12272 12825 12884
refl 179
law 12886
subst 12871 178 12272 12885 12887
subst 12808 12758 12809 12870 12888
subst 12808 12809 12810 12859 12889
subst 12802 25 5 12807 12890
mp 180 12800 12891
intro 12892
mp 9266 1397 12893
intro 12894
gen 12895
mp 117 1397 12896
intro 12897
dne 12898
intro 12899
gen 12900
gen 12901
mp 186 12799 12902
intro 12903
spec 140 1 1397
+ 123 5
= 12906 18
= 11213 123
= 3416 122
imp 12908 12909
+ 6262 1
= 12911 8
= 6262 5
imp 12912 12913
all 12914
spec 40 123 1397
spec 12915 17 12916
spec 12910 5 12917
+ 3416 17
= 12919 1
+ 1 10733
+ 143 5
= 1 12922
= 12922 1
+ 3395 5
= 12925 1
+ 5 10765
spec 12778 1 12779
spec 32 122 12928
+ 17 3416
= 12930 25
refl 12776
law 12932
subst 12931 123 10765 12362 12933
+ 3395 1
+ 17 138
= 12935 12936
= 169 12775
all 12938
spec 23 5 1397
spec 12939 122 12940
spec 12937 1 12941
subst 12926 12776 12927 12934 12942
subst 12926 12927 12921 12929 12943
= 12922 13
refl 169
law 12946
subst 12945 145 10733 11037 12947
subst 12924 12829 12921 12944 12948
subst 12923 169 12921 12949 12947
+ 10765 5
+ 12271 17
= 12952 1
+ 1 145
+ 5 143
= 12955 8
refl 12954
law 12957
subst 12956 145 10733 11037 12958
+ 12271 1
= 12960 12412
spec 22 122 12281
spec 12961 5 12962
subst 12953 12954 12921 12959 12963
= 12919 42
refl 12906
law 12966
subst 12965 123 10765 12362 12967
subst 12920 12951 12921 12964 12968
subst 12920 12921 169 12950 12969
subst 12920 169 18 1397 12970
mp 12907 12918 12971
mp 124 12905 12972
intro 12973
mp 142 1397 12974
intro 12975
gen 12976
mp 172 1397 12977
intro 12978
dne 12979
intro 12980
gen 12981
gen 12982
gen 12983
mp 177 12904 12984
intro 12985
= 6991 156
imp 12987 89
all 12988
imp 12989 89
= 7003 1175
imp 12991 89
all 12992
imp 12993 89
+ 929 469
+ 1175 12995
= 12996 156
spec 12992 12995 1397
+ 744 64
+ 2626 12999
= 13000 1435
+ 725 17
= 1 13002
refl 3370
law 13004
subst 13003 3370 137 1397 13005
subst 8808 137 3370 13006 9386
* 13002 5
+ 744 13008
+ 2626 13009
* 13002 1
= 13010 13011
= 1 3416
refl 123
law 13014
subst 13013 123 17 1397 13015
subst 310 17 123 13016 2876
= 13010 1
+ 929 1318
+ 2344 13019
+ 64 13020
* 3370 123
* 13002 3416
= 1 13023
= 13023 1
+ 5 433
* 13026 10765
+ 17 725
* 13028 12271
= 13029 1
+ 64 929
+ 2344 1318
+ 13031 13032
+ 922 744
+ 2949 1323
+ 13034 13035
= 13036 1
+ 929 13032
+ 64 13038
+ 744 13035
+ 922 13040
= 13041 12205
spec 3504 1318 3505
refl 13039
law 13044
subst 13042 13038 13020 13043 13045
+ 13034 1
= 13047 12384
+ 749 5
+ 13049 1
+ 749 8
= 13050 13051
all 13052
spec 23 64 1397
spec 13053 929 13054
spec 13048 13032 13055
subst 13037 13039 13021 13046 13056
* 5 10765
* 433 10765
+ 13058 13059
* 17 12271
* 725 12271
+ 13061 13062
= 13063 1
+ 13031 13059
+ 13034 13062
= 13066 13047
= 13062 1
+ 436 1175
+ 1806 2626
= 13070 1
+ 2344 1175
+ 2949 2626
= 13073 2997
refl 13072
law 13075
subst 13074 1175 1318 4114 13076
+ 1 2626
= 13070 13078
refl 13069
law 13080
subst 13079 436 2344 3356 13081
subst 13071 13072 13032 13077 13082
spec 11487 1 11488
spec 7227 122 13084
subst 13068 13069 13032 13083 13085
refl 13065
law 13087
subst 13067 13059 13032 13086 13088
+ 1 13062
= 13063 13090
= 13061 1
+ 59 929
+ 69 744
= 13094 3225
= 70 2924
spec 66 5 1397
spec 13096 1 13097
refl 13093
law 13099
subst 13095 59 64 13098 13100
spec 4893 1 4894
spec 72 122 13102
subst 13092 13093 13031 13101 13103
refl 13060
law 13105
subst 13091 13058 13031 13104 13106
subst 13064 13065 13033 13089 13107
* 13028 1
+ 70 1731
= 13109 13110
* 145 1
+ 316 59
= 13112 13113
all 13114
spec 80 5 1397
spec 13115 433 13116
spec 13111 10765 13117
subst 13030 13060 13033 13108 13118
subst 13030 13033 13021 13057 13119
* 13026 123
* 13028 3416
= 13122 13109
refl 13121
law 13124
subst 13123 123 10765 12362 13125
* 1 3416
= 13023 13127
spec 3382 5 3383
refl 13022
law 13130
subst 13128 3370 13026 13129 13131
subst 13025 13121 13027 13126 13132
subst 13025 13027 13021 13120 13133
subst 13024 13022 13021 13134 13131
+ 2344 929
+ 64 13136
+ 1318 13137
+ 2949 744
+ 922 13139
+ 1323 13140
= 13141 1
+ 1318 13136
+ 64 13143
+ 1323 13139
+ 922 13145
= 13146 12205
= 13145 1
+ 1318 929
+ 2344 13149
+ 1323 744
+ 2949 13151
= 13152 2997
+ 1323 1
+ 1 1323
= 13154 13155
spec 15 1318 1397
spec 13156 929 13157
refl 13150
law 13159
subst 13153 13149 13019 13158 13160
+ 1323 2997
+ 2949 13154
= 13162 13163
+ 2421 8
+ 2421 1
+ 5 13166
= 13165 13167
all 13168
spec 34 1318 1397
spec 13169 2344 13170
spec 13164 929 13171
subst 13148 13150 13020 13161 13172
refl 13144
law 13174
subst 13147 13143 13020 13173 13175
+ 1323 12205
+ 922 13154
= 13177 13178
spec 13169 64 13170
spec 13179 13136 13180
subst 13142 13144 13021 13176 13181
+ 929 3371
+ 1318 13183
+ 1323 13009
= 13185 13154
= 13009 1
+ 64 2344
+ 929 13188
+ 922 2949
+ 744 13190
= 13191 1
+ 929 2344
+ 64 13193
+ 744 2949
+ 922 13195
= 13196 12205
spec 3226 2344 3227
refl 13194
law 13199
subst 13197 13193 13136 13198 13200
spec 12385 2344 12386
subst 13192 13194 13137 13201 13202
= 13009 3074
= 13008 1
* 13026 1
* 13028 5
= 13207 1
+ 59 436
+ 69 1806
= 13210 1
+ 64 436
+ 922 1806
= 13213 12205
refl 13212
law 13215
subst 13214 436 2344 3356 13216
= 13210 3360
refl 13209
law 13219
subst 13218 59 64 13098 13220
subst 13211 13212 13188 13217 13221
spec 13111 1 13117
subst 13208 13209 13188 13222 13223
= 13008 64
refl 3371
law 13226
subst 13225 3370 13026 13129 13227
subst 13205 13206 13188 13224 13228
refl 13183
law 13230
subst 13204 3371 13188 13229 13231
subst 13187 13189 13137 13203 13232
refl 13184
law 13234
subst 13186 13183 13137 13233 13235
+ 1 13009
= 13010 13237
+ 1175 13183
refl 13239
law 13240
subst 13238 1175 1318 4114 13241
subst 13018 13184 13138 13236 13242
subst 13018 13138 13021 13182 13243
subst 13018 13021 13022 13135 13244
subst 13012 123 17 13017 13245
subst 13001 3370 137 13007 13246
mp 12997 12998 13247
intro 13248
mp 12994 1397 13249
intro 13250
gen 13251
mp 126 1397 13252
intro 13253
dne 13254
mp 12990 1397 13255
intro 13256
gen 13257
mp 141 1397 13258
intro 13259
dne 13260
intro 13261
intro 13262
gen 13263
gen 13264
gen 13265
gen 13266
mp 168 12986 13267
intro 13268
+ 991 1
= 13270 143
imp 13271 89
all 13272
imp 13273 89
+ 989 1
= 13275 991
imp 13276 89
all 13277
imp 13278 89
+ 991 8
= 13280 143
spec 13277 8 1397
+ 989 18
= 13283 10765
+ 13002 1
= 13283 13285
= 13283 1
+ 5 3345
+ 1 13288
+ 3370 123
+ 13002 3416
= 1 13291
= 13291 1
+ 13026 10765
+ 13028 12271
= 13295 1
+ 1 3345
+ 5 13297
spec 32 3345 12928
+ 433 10765
+ 5 13300
+ 725 12271
+ 17 13302
= 13303 25
= 13302 1
+ 1 991
+ 5 989
= 13307 8
refl 13306
law 13309
subst 13308 991 3345 3384 13310
+ 999 8
+ 5 4995
= 13312 13313
all 13314
spec 34 433 1397
spec 13315 1 13316
spec 10724 122 13317
subst 13305 13306 13297 13311 13318
refl 13301
law 13320
subst 13304 13300 13297 13319 13321
+ 13028 1
+ 17 3380
= 13323 13324
spec 12939 433 12940
spec 13325 10765 13326
subst 13296 13301 13298 13322 13327
subst 13296 13298 13289 13299 13328
+ 13026 123
+ 13028 3416
= 13331 13323
refl 13330
law 13333
subst 13332 123 10765 12362 13334
+ 1 3416
= 13291 13336
refl 13290
law 13338
subst 13337 3370 13026 13129 13339
subst 13293 13330 13294 13335 13340
subst 13293 13294 13289 13329 13341
subst 13292 13290 13289 13342 13339
+ 3345 13
+ 3347 11161
= 13345 1
+ 1 13026
+ 122 13347
+ 5 13028
+ 137 13349
= 13350 1
+ 122 13026
+ 1 13352
+ 137 13028
+ 5 13354
= 13355 8
+ 137 25
= 13357 12936
spec 12417 5 12418
spec 13358 433 13359
refl 13353
law 13361
subst 13356 13352 13288 13360 13362
spec 12413 13026 12419
subst 13351 13353 13289 13363 13364
+ 433 13
+ 122 13366
+ 725 11161
+ 137 13368
= 13369 138
= 13368 1
+ 1 3370
+ 5 13002
= 13373 8
refl 13372
law 13375
subst 13374 3370 13026 13129 13376
spec 10724 5 13317
subst 13371 13372 13347 13377 13378
refl 13367
law 13380
subst 13370 13366 13347 13379 13381
+ 3347 1
+ 137 3380
= 13383 13384
= 11223 12414
all 13386
spec 23 122 1397
spec 13387 433 13388
spec 13385 13 13389
subst 13346 13367 13348 13382 13390
subst 13346 13348 13289 13365 13391
+ 3345 8
+ 3347 18
= 13394 13383
refl 13393
law 13396
subst 13395 8 13 11183 13397
+ 1 18
= 13283 13399
refl 13280
law 13401
subst 13400 991 3345 3384 13402
subst 13287 13393 13344 13398 13403
subst 13287 13344 13289 13392 13404
subst 13287 13289 13290 13343 13405
subst 13286 123 17 13017 13406
subst 13284 3370 137 13007 13407
mp 13281 13282 13408
intro 13409
mp 13279 1397 13410
intro 13411
gen 13412
mp 126 1397 13413
intro 13414
dne 13415
mp 13274 1397 13416
intro 13417
gen 13418
mp 141 1397 13419
intro 13420
dne 13421
intro 13422
intro 13423
gen 13424
gen 13425
gen 13426
gen 13427
mp 155 13269 13428
intro 13429
= 12411 17
spec 7542 8 1397
+ 433 18
= 13433 1
= 13433 13
= 1 6262
refl 3416
law 13437
subst 13436 3416 122 1397 13438
subst 6554 122 3416 13439 6556
+ 1 12271
+ 6262 5
= 1 13442
= 13442 1
+ 17 433
+ 13445 5
= 13446 1
+ 5 5667
spec 32 137 12928
+ 17 3370
= 13450 25
spec 3428 1 3429
refl 12412
law 13453
subst 13451 138 5667 13452 13454
+ 13445 1
+ 17 3426
= 13456 13457
spec 12939 137 12940
spec 13458 1 13459
subst 13447 12412 13448 13455 13460
subst 13447 13448 13441 13449 13461
= 13442 13
spec 3428 5 3429
refl 11213
law 13465
subst 13463 3416 12271 13464 13466
subst 13444 12960 13441 13462 13467
subst 13443 11213 13441 13468 13466
+ 137 13
+ 433 11161
= 13471 1
+ 5 6262
= 13473 8
refl 13336
law 13475
subst 13474 3416 12271 13464 13476
spec 10725 1 10726
spec 12416 5 13478
subst 13472 13336 13441 13477 13479
= 13433 3426
refl 12411
law 13482
subst 13481 8 13 11183 13483
subst 13434 13470 13441 13480 13484
subst 13434 13441 11213 13469 13485
subst 13435 3416 122 13440 13486
subst 13434 123 17 13017 13487
mp 13431 13432 13488
intro 13489
mp 7544 1397 13490
intro 13491
gen 13492
mp 126 1397 13493
intro 13494
dne 13495
mp 7501 1397 13496
intro 13497
gen 13498
mp 126 1397 13499
intro 13500
dne 13501
intro 13502
intro 13503
gen 13504
gen 13505
gen 13506
mp 136 13430 13507
intro 13508
= 10308 1
spec 116 0 1397
= 6415 1
subst 13512 5 1 1397 10310
mp 13510 13511 13513
intro 13514
intro 13515
gen 13516
gen 13517
mp 121 13509 13518
intro 13519
spec 110 1 1397
mp 3 13521 8945
intro 13522
gen 13523
mp 113 13520 13524
intro 13525
= 11678 1
spec 105 0 1397
mp 13527 13528 11682
intro 13529
gen 13530
mp 108 13526 13531
intro 13532
* 1 0
= 13534 0
spec 100 0 1397
mul0 1
law 13537
mp 13535 13536 13538
intro 13539
gen 13540
mp 103 13533 13541
intro 13542
spec 95 1 1397
spec 56 1 1397
mp 56 13544 13545
intro 13546
gen 13547
mp 98 13543 13548
intro 13549
spec 90 51 1397
mp 53 13551 12333
intro 13552
gen 13553
mp 93 13550 13554
intro 13555
* 69 203
* 17 231
= 13557 13558
imp 84 13559
all 13560
* 59 0
* 5 13534
= 13562 13563
ind 84
* 69 0
= 13566 1
= 7451 70
= 1 9883
refl 13534
law 13570
subst 13569 13534 0 13538 13571
refl 9883
law 13573
subst 13568 0 13534 13572 13574
= 1 7451
mul0 5
law 13577
subst 13576 9883 0 13578 13574
subst 6467 9883 13563 13575 13579
mul0 59
law 13581
subst 13567 0 13563 13580 13582
mp 13564 13565 13583
* 536 6
= 13585 1
+ 82 69
* 536 5
+ 13588 536
= 13589 1
+ 83 69
+ 1405 536
= 13592 1
+ 59 5
* 17 13594
+ 69 17
* 122 13596
= 13597 316
= 1 12245
mulS 5 1
law 13600
refl 231
law 13602
subst 13599 231 13594 13601 13603
refl 13595
law 13605
subst 13598 13594 231 13604 13606
= 1 13597
* 122 295
+ 1405 316
= 13609 13610
spec 5975 59 5976
spec 13611 5 13612
subst 13608 13595 13591 13613 13606
subst 13593 13595 13558 13607 13614
+ 1 536
= 13589 13616
refl 13587
law 13618
subst 13617 82 83 1397 13619
subst 13590 13591 13558 13615 13620
mulS 69 1
law 13622
subst 13586 13587 13558 13621 13623
intro 13624
gen 13625
mp 13561 13584 13626
gen 13627
gen 13628
mp 87 13556 13629
intro 13630
* 973 5
= 13632 1
* 1 18
* 5 973
= 13635 1
+ 2924 64
+ 929 922
= 13638 1
+ 70 64
+ 158 922
= 13641 7402
spec 66 1 1397
spec 65 5 13643
refl 13640
law 13645
subst 13642 64 59 13644 13646
= 13638 12331
spec 65 17 13643
refl 13637
law 13650
subst 13648 2924 70 13649 13651
subst 13639 13640 77 13647 13652
* 5 123
+ 929 59
= 13654 13655
spec 73 17 12340
spec 13656 5 13657
subst 13636 13637 77 13653 13658
* 973 1
* 1 973
= 13660 13661
spec 66 18 1397
spec 13662 1 13663
subst 13633 13634 77 13659 13664
gen 13665
gen 13666
gen 13667
mp 81 13631 13668
intro 13669
* 17 12469
+ 69 230
= 13671 13672
imp 72 13673
all 13674
* 5 11678
+ 59 9883
= 13676 13677
ind 72
* 17 10308
= 13680 1
= 69 1
+ 59 0
+ 69 0
= 13684 295
refl 13683
law 13686
subst 13685 0 9883 13579 13687
= 1 13684
add0 59
law 13690
subst 13689 13683 59 13691 13687
subst 13682 13683 13677 13688 13692
= 13680 70
refl 13676
law 13695
subst 13694 11678 1 11682 13696
subst 13681 59 13677 13693 13697
mp 13678 13679 13698
* 122 12484
= 13700 1
* 17 9
* 122 12482
= 13703 1
+ 68 17
* 122 18
+ 13706 122
= 13707 1
+ 71 17
+ 536 158
+ 13710 122
= 13711 1
+ 70 17
+ 69 13713
+ 158 122
+ 536 13715
= 13716 537
mulS 17 1
law 13718
subst 12161 230 13713 13719 12163
refl 13714
law 13721
subst 13717 13713 230 13720 13722
+ 13710 1
+ 536 7402
= 13724 13725
+ 9000 1
+ 594 8
= 13727 13728
all 13729
spec 23 69 1397
spec 13730 70 13731
spec 13726 17 13732
subst 13712 13714 13672 13723 13733
= 13707 10765
refl 13705
law 13736
subst 13735 68 71 1397 13737
subst 13708 13709 13672 13734 13738
mulS 17 8
law 13740
subst 13704 13705 13672 13739 13741
= 13700 316
refl 13671
law 13744
subst 13743 12469 9 12487 13745
subst 13701 13702 13672 13742 13746
intro 13747
gen 13748
mp 13675 13699 13749
gen 13750
gen 13751
mp 75 13670 13752
intro 13753
* 203 5
= 231 13755
imp 65 13756
all 13757
= 13534 48
ind 65
= 9883 1
subst 7387 48 0 7385 7389
subst 13761 0 48 13762 13538
mp 13759 13760 13763
= 12245 1
= 13596 1
+ 64 5
* 6 17
= 1 13768
spec 62 1 1397
spec 61 5 13770
refl 13755
law 13772
subst 13769 13755 13767 13771 13773
= 13596 42
refl 13594
law 13776
subst 13775 59 64 1397 13777
subst 13766 13767 13755 13774 13778
subst 13765 13594 13755 13779 13601
intro 13780
gen 13781
mp 13758 13764 13782
gen 13783
mp 67 13754 13784
intro 13785
* 6 203
+ 231 203
= 13787 13788
imp 61 13789
all 13790
+ 13534 0
= 11927 13792
ind 61
= 11931 1
+ 9883 0
= 1 13796
add0 13534
law 13798
refl 13792
law 13800
subst 13797 13792 13534 13799 13801
subst 6467 13534 13792 13802 13572
subst 13795 0 13792 13803 11935
mp 13793 13794 13804
* 178 6
= 13806 1
+ 9279 178
= 13808 1
+ 60 6
+ 69 5
+ 13811 178
= 13812 1
+ 60 5
s 13814
+ 13811 17
s 13816
= 13817 1
+ 13594 1
s 13819
+ 13596 5
s 13821
= 13822 1
+ 13594 203
+ 13596 6
= 13825 12729
refl 13824
law 13827
subst 13826 13594 231 13604 13828
= 1 13825
addS 13594 1
law 13831
subst 13830 13824 13820 13832 13828
subst 13823 13824 13788 13829 13833
= 13817 203
+ 13811 1
+ 295 5
= 13836 13837
+ 8936 1
+ 537 5
= 13839 13840
all 13841
spec 29 59 1397
spec 13842 1 13843
spec 13838 5 13844
refl 13815
law 13846
subst 13835 13814 13819 13845 13847
subst 13818 13820 13788 13834 13848
addS 60 5
law 13850
subst 13813 13815 13788 13849 13851
= 13808 12733
subst 13853 58 60 1397 12062
subst 13809 13810 13788 13852 13854
mulS 6 1
law 13856
subst 13807 12060 13788 13855 13857
intro 13858
gen 13859
mp 13791 13805 13860
gen 13861
mp 63 13786 13862
intro 13863
* 51 203
= 13865 203
imp 56 13866
all 13867
* 51 0
= 13869 0
ind 56
mul0 51
law 13872
mp 13870 13871 13873
* 51 6
= 13875 1
+ 55 51
+ 7054 51
= 13878 1
+ 55 0
s 13880
+ 7054 0
s 13882
= 13883 1
s 55
s 7054
= 13886 203
refl 13885
law 13888
subst 13887 55 1 1397 13889
= 13883 203
add0 55
law 13892
refl 13881
law 13894
subst 13891 13880 55 13893 13895
subst 13884 13885 203 13890 13896
addS 55 0
law 13898
subst 13879 13881 203 13897 13899
mulS 51 1
law 13901
subst 13876 13877 203 13900 13902
intro 13903
gen 13904
mp 13868 13874 13905
mp 57 13864 13906
intro 13907
= 7505 1
+ 13534 1
+ 9883 5
= 13911 1
= 13911 13
refl 13910
law 13914
subst 13913 13534 0 13538 13915
subst 13912 2 1 8945 13916
mulS 1 0
law 13918
subst 13909 13910 1 13917 13919
gen 13920
mp 54 13908 13921
intro 13922
* 0 203
= 13924 0
imp 49 13925
all 13926
* 0 0
= 13928 0
ind 49
mul0 0
law 13931
mp 13929 13930 13932
* 0 6
= 13934 1
+ 48 0
+ 7386 0
= 13937 1
add0 48
law 13939
subst 13938 48 0 1397 13940
mulS 0 1
law 13942
subst 13935 13936 0 13941 13943
intro 13944
gen 13945
mp 13927 13933 13946
mp 50 13923 13947
intro 13948
= 123 25
imp 13950 12170
= 138 8
imp 13952 9019
all 13953
spec 40 17 1397
spec 13954 5 13955
spec 13951 1 13956
= 145 1
= 10733 1
spec 14 5 11672
subst 13959 13 8 13960 1397
subst 13958 42 8 13961 10768
mp 36 13957 13962
intro 13963
gen 13964
gen 13965
gen 13966
mp 47 13949 13967
intro 13968
+ 17 203
= 13970 12469
imp 13971 37
imp 38 13972
all 13973
= 10308 11678
imp 13975 114
ind 38
subst 13512 11678 1 11682 1397
subst 610 10308 1 13978 12747
intro 13979
mp 13976 13977 13980
= 12810 9
inj 25 8
law 13983
+ 122 6
= 13985 1
subst 13986 12469 9 12487 1397
= 1 13985
addS 17 1
law 13989
refl 13970
law 13991
subst 13988 13970 12810 13990 13992
subst 12813 13970 9 13987 13993
mp 13982 13984 13994
mp 36 1397 13995
intro 13996
intro 13997
gen 13998
mp 13974 13981 13999
gen 14000
gen 14001
mp 41 13969 14002
intro 14003
+ 122 18
= 14005 1
+ 973 5
= 14007 1
+ 11161 1
+ 11271 1
+ 17 123
= 14010 14011
spec 12939 17 12940
spec 14012 1 14013
= 14007 13
spec 10766 5 10767
refl 19
law 14017
subst 14015 18 11161 14016 14018
subst 14008 14009 31 14014 14019
= 1 14007
+ 973 1
+ 122 25
= 14022 14023
= 11213 12411
all 14025
spec 23 17 1397
spec 14026 5 14027
spec 14024 1 14028
subst 14021 19 20 14029 14018
subst 14006 19 31 14020 14030
gen 14031
gen 14032
gen 14033
mp 35 14004 14034
intro 14035
+ 17 13
+ 145 17
= 1 14038
spec 14026 1 14027
spec 12938 5 14040
refl 26
law 14042
subst 14039 26 14037 14041 14043
= 14005 123
refl 20
law 14046
subst 14045 8 13 11183 14047
subst 14006 14037 26 14044 14048
subst 14008 20 26 14049 14029
gen 14050
gen 14051
gen 14052
mp 30 14036 14053
intro 14054
+ 18 203
+ 17 12469
= 14056 14057
imp 21 14058
all 14059
+ 8 0
+ 5 11678
= 14061 14062
ind 21
+ 18 0
= 14065 1
= 18 25
= 1 10308
refl 11678
law 14069
subst 14068 11678 1 11682 14070
refl 8
law 14072
subst 14067 1 11678 14071 14073
add0 8
law 14075
subst 14066 8 14062 14074 14076
mp 14063 14064 14077
+ 973 6
= 14079 1
s 19
s 14007
= 14082 1
s 20
s 14005
= 14085 1
+ 17 9
+ 122 12482
= 14088 123
refl 14087
law 14090
subst 14089 9 12469 12490 14091
= 1 14088
addS 17 8
law 14094
subst 14093 14087 14084 14095 14091
subst 14086 14087 14057 14092 14096
= 14082 203
refl 14081
law 14099
subst 14098 19 20 1397 14100
subst 14083 14084 14057 14097 14101
addS 18 1
law 14103
subst 14080 14081 14057 14102 14104
intro 14105
gen 14106
mp 14060 14078 14107
gen 14108
gen 14109
mp 24 14055 14110
intro 14111
+ 203 5
= 12469 14113
imp 14 14114
all 14115
= 11678 2
ind 14
= 1 6446
refl 2
law 14120
subst 14119 2 1 8945 14121
subst 13510 1 2 14122 11682
mp 14117 14118 14123
s 13
+ 6 17
= 1 14126
spec 11 1 1397
spec 10 5 14128
refl 14113
law 14130
subst 14127 14113 14125 14129 14131
= 12482 203
refl 9
law 14134
subst 14133 8 13 1397 14135
subst 12483 14125 14113 14132 14136
subst 12741 9 14113 14137 12487
intro 14138
gen 14139
mp 14116 14124 14140
gen 14141
mp 16 14112 14142
intro 14143
+ 6 203
s 12469
= 14145 14146
imp 10 14147
all 14148
+ 203 0
= 14150 11679
ind 10
+ 6 0
= 14153 1
subst 12682 1 11678 14071 12704
add0 203
law 14156
subst 14154 203 11679 14155 14157
mp 14151 14152 14158
+ 178 6
= 14160 1
s 7
s 12742
= 14163 1
s 9
s 12482
= 14166 203
refl 14165
law 14168
subst 14167 9 12469 12490 14169
= 14163 203
refl 14162
law 14172
subst 14171 7 9 1397 14173
subst 14164 14165 14146 14170 14174
addS 6 1
law 14176
subst 14161 14162 14146 14175 14177
intro 14178
gen 14179
mp 14149 14159 14180
gen 14181
mp 12 14144 14182
intro 14183
+ 0 203
= 14185 203
imp 3 14186
all 14187
+ 0 0
= 14189 0
ind 3
add0 0
law 14192
mp 14190 14191 14193
+ 0 6
= 14195 1
s 2
s 6446
= 14198 203
refl 14197
law 14200
subst 14199 2 1 1397 14201
addS 0 1
law 14203
subst 14196 14197 203 14202 14204
intro 14205
gen 14206
mp 14188 14194 14207
mp 4 14184 14208"
open GaussianAddPA.Peanis.ReplayBlock
theorem goalOk : allowed GaussianAddPA.Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take GaussianAddPA.Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take GaussianAddPA.Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take GaussianAddPA.Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take GaussianAddPA.Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take GaussianAddPA.Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take GaussianAddPA.Peanis.Theory.pa part4.rest 15
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take GaussianAddPA.Peanis.Theory.pa part5.rest 15
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take GaussianAddPA.Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take GaussianAddPA.Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take GaussianAddPA.Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done GaussianAddPA.Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : GaussianAddPA.Peanis.accept GaussianAddPA.Peanis.Theory.pa target certificate := 
  finish GaussianAddPA.Peanis.Theory.pa target certificate goalOk
    (link GaussianAddPA.Peanis.Theory.pa target (start certificate) 24 result0
    (link GaussianAddPA.Peanis.Theory.pa target part0.rest 10 result1
    (link GaussianAddPA.Peanis.Theory.pa target part1.rest 12 result2
    (link GaussianAddPA.Peanis.Theory.pa target part2.rest 7 result3
    (link GaussianAddPA.Peanis.Theory.pa target part3.rest 8 result4
    (link GaussianAddPA.Peanis.Theory.pa target part4.rest 15 result5
    (link GaussianAddPA.Peanis.Theory.pa target part5.rest 15 result6
    (link GaussianAddPA.Peanis.Theory.pa target part6.rest 3 result7
    (link GaussianAddPA.Peanis.Theory.pa target part7.rest 4 result8
    (link GaussianAddPA.Peanis.Theory.pa target part8.rest 1 result9 bodyOk))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n0 * n10) + (n2 * n9)) + n5) = (((n1 * n10) + (n3 * n9)) + n4)) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n0 + n1)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n6) → False)) → False) → (n12 = (Nat.succ 0))))) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n2 + n3)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n7) → False)) → False) → (n12 = (Nat.succ 0))))) → (((((∀ n12 : Nat, (((n8 * n12) = n6) → False)) → False) → (((((∀ n12 : Nat, (((n8 * n12) = n7) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n6) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n7) → False)) → False) → ((∀ n13 : Nat, (((n12 * n13) = n8) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n8) → False)) → False) → (((n8 * n9) = n6) → (((n8 * n10) = n7) → (((((∀ n12 : Nat, (((n11 * n12) = (n4 + n5)) → False)) → False) → (((((∀ n12 : Nat, (((n11 * n12) = n8) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n4 + n5)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n8) → False)) → False) → ((∀ n13 : Nat, (((n12 * n13) = n11) → False)) → False)))) → False)) → False) → False)) → False) → ((((((∀ n12 : Nat, (((n11 * n12) = (n4 + n5)) → False)) → False) → (((((∀ n12 : Nat, (((n11 * n12) = (n9 * n7)) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n4 + n5)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = (n9 * n7)) → False)) → False) → ((∀ n13 : Nat, (((n12 * n13) = n11) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((n8 * n11) * n12) = (n8 * (n4 + n5))) → False)) → False) → (((((∀ n12 : Nat, ((((n8 * n11) * n12) = (n8 * (n9 * n7))) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n8 * (n4 + n5))) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = (n8 * (n9 * n7))) → False)) → False) → ((∀ n13 : Nat, (((n12 * n13) = (n8 * n11)) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n4) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n5) → False)) → False) → (((n4 * n6) = n0) → (((n4 * n7) = n1) → (((n5 * n8) = n2) → (((n5 * n9) = n3) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n6) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n7) → False)) → False) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n8) → False)) → False) → (((∀ n11 : Nat, (((n10 * n11) = n9) → False)) → False) → (n10 = (Nat.succ 0))))) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n7) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n9) → False)) → False) → (((((n0 * n3) = (n2 * n1)) → (((n6 = n8) → ((n7 = n9) → False)) → False)) → (((((n6 = n8) → ((n7 = n9) → False)) → False) → ((n0 * n3) = (n2 * n1))) → False)) → False))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 + n2) * n4) + ((n1 + n3) * n5)) + (((n1 * n4) + (n0 * n5)) + ((n3 * n4) + (n2 * n5)))) = ((((n1 + n3) * n4) + ((n0 + n2) * n5)) + (((n0 * n4) + (n1 * n5)) + ((n2 * n4) + (n3 * n5))))))))))) → False)) → False) → False)) → False) :=
  GaussianAddPA.Peanis.export_negative verified GaussianAddPA.Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((((n0 * n10) + (n2 * n9)) + n5) = (((n1 * n10) + (n3 * n9)) + n4)) → ((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n0 + n1))) → ((∃ n13 : Nat, ((n12 * n13) = n6)) → (n12 = (Nat.succ 0))))) → ((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n2 + n3))) → ((∃ n13 : Nat, ((n12 * n13) = n7)) → (n12 = (Nat.succ 0))))) → (((∃ n12 : Nat, ((n8 * n12) = n6)) ∧ ((∃ n12 : Nat, ((n8 * n12) = n7)) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n6)) → ((∃ n13 : Nat, ((n12 * n13) = n7)) → (∃ n13 : Nat, ((n12 * n13) = n8))))))) → ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n8)) → (((n8 * n9) = n6) → (((n8 * n10) = n7) → (((∃ n12 : Nat, ((n11 * n12) = (n4 + n5))) ∧ ((∃ n12 : Nat, ((n11 * n12) = n8)) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n4 + n5))) → ((∃ n13 : Nat, ((n12 * n13) = n8)) → (∃ n13 : Nat, ((n12 * n13) = n11))))))) → (((∃ n12 : Nat, ((n11 * n12) = (n4 + n5))) ∧ ((∃ n12 : Nat, ((n11 * n12) = (n9 * n7))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n4 + n5))) → ((∃ n13 : Nat, ((n12 * n13) = (n9 * n7))) → (∃ n13 : Nat, ((n12 * n13) = n11))))))) ∧ ((∃ n12 : Nat, (((n8 * n11) * n12) = (n8 * (n4 + n5)))) ∧ ((∃ n12 : Nat, (((n8 * n11) * n12) = (n8 * (n9 * n7)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n8 * (n4 + n5)))) → ((∃ n13 : Nat, ((n12 * n13) = (n8 * (n9 * n7)))) → (∃ n13 : Nat, ((n12 * n13) = (n8 * n11)))))))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n4)) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n5)) → (((n4 * n6) = n0) → (((n4 * n7) = n1) → (((n5 * n8) = n2) → (((n5 * n9) = n3) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n6)) → ((∃ n11 : Nat, ((n10 * n11) = n7)) → (n10 = (Nat.succ 0))))) → ((∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n8)) → ((∃ n11 : Nat, ((n10 * n11) = n9)) → (n10 = (Nat.succ 0))))) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n7)) → ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n9)) → ((((n0 * n3) = (n2 * n1)) → ((n6 = n8) ∧ (n7 = n9))) ∧ (((n6 = n8) ∧ (n7 = n9)) → ((n0 * n3) = (n2 * n1)))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 + n2) * n4) + ((n1 + n3) * n5)) + (((n1 * n4) + (n0 * n5)) + ((n3 * n4) + (n2 * n5)))) = ((((n1 + n3) * n4) + ((n0 + n2) * n5)) + (((n0 * n4) + (n1 * n5)) + ((n2 * n4) + (n3 * n5))))))))))))) :=
  GaussianAddPA.Peanis.export_correct verified GaussianAddPA.Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end GaussianAddPAReplay

-- GaussianRat's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace GaussianAddPAReplay
open GaussianAddPA.Peanis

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

end GaussianAddPAReplay
