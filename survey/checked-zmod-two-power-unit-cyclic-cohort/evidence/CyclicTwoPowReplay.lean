-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact Replay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

namespace CyclicTwoPowPA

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



namespace PeanisMeta.Direct
open Peanis Lean
set_option maxRecDepth 16384
set_option genInjectivity false

-- Only data constructors are recognized, never arbitrary computation/evaluation.
inductive Tag where
  | termVar | termZero | termSucc | termAdd | termMul
  | formBot | formEq | formMem | formImp | formAllN | formAllS
  | lawRefl | lawInjective | lawNonzero | lawAddZero | lawAddSucc | lawMulZero | lawMulSucc
  | proofHole | proofHyp | proofLaw | proofIntro | proofApp | proofDne | proofGenN | proofGenS
  | proofSpecN | proofSpecS | proofSubst | proofInd | proofComp
  deriving DecidableEq, Repr
def tagOf (n : Name) : Option Tag :=
  [(``Term.var,.termVar),(``Term.zero,.termZero),(``Term.succ,.termSucc),(``Term.add,.termAdd),(``Term.mul,.termMul),
    (``Form.bot,.formBot),(``Form.eq,.formEq),(``Form.mem,.formMem),(``Form.imp,.formImp),(``Form.allN,.formAllN),(``Form.allS,.formAllS),
    (``Law.refl,.lawRefl),(``Law.injective,.lawInjective),(``Law.nonzero,.lawNonzero),(``Law.addZero,.lawAddZero),(``Law.addSucc,.lawAddSucc),(``Law.mulZero,.lawMulZero),(``Law.mulSucc,.lawMulSucc),
    (``Proof.hole,.proofHole),(``Proof.hyp,.proofHyp),(``Proof.law,.proofLaw),(``Proof.intro,.proofIntro),(``Proof.app,.proofApp),(``Proof.dne,.proofDne),(``Proof.genN,.proofGenN),(``Proof.genS,.proofGenS),(``Proof.specN,.proofSpecN),(``Proof.specS,.proofSpecS),(``Proof.subst,.proofSubst),(``Proof.ind,.proofInd),(``Proof.comp,.proofComp)]
    |>.findSome? fun (k,t) => if k == n then some t else none

def arity : Tag → Nat
  | .termZero | .formBot | .proofHole | .proofHyp => 0
  | .termVar | .termSucc | .formAllN | .formAllS | .lawRefl | .lawNonzero
  | .lawAddZero | .lawMulZero | .proofLaw | .proofIntro | .proofDne | .proofGenN
  | .proofGenS | .proofInd | .proofComp => 1
  | .termAdd | .termMul | .formEq | .formMem | .formImp | .lawInjective
  | .lawAddSucc | .lawMulSucc => 2
  | .proofApp | .proofSpecN | .proofSpecS => 3
  | .proofSubst => 5

inductive Value where
  | nat (n : Nat)
  | term (t : Peanis.Term)
  | form (p : Form)
  | law (l : Law)
  | proof (d : Proof)
  | pending (t : Tag) (args : List Value)

def construct : Tag → List Value → Option Value
  | .termVar,[.nat n] => some (.term (.var n))
  | .termZero,[] => some (.term .zero)
  | .termSucc,[.term a] => some (.term (.succ a))
  | .termAdd,[.term a,.term b] => some (.term (.add a b))
  | .termMul,[.term a,.term b] => some (.term (.mul a b))
  | .formBot,[] => some (.form .bot)
  | .formEq,[.term a,.term b] => some (.form (.eq a b))
  | .formMem,[.term a,.nat i] => some (.form (.mem a i))
  | .formImp,[.form a,.form b] => some (.form (.imp a b))
  | .formAllN,[.form p] => some (.form (.allN p))
  | .formAllS,[.form p] => some (.form (.allS p))
  | .lawRefl,[.term a] => some (.law (.refl a))
  | .lawInjective,[.term a,.term b] => some (.law (.injective a b))
  | .lawNonzero,[.term a] => some (.law (.nonzero a))
  | .lawAddZero,[.term a] => some (.law (.addZero a))
  | .lawAddSucc,[.term a,.term b] => some (.law (.addSucc a b))
  | .lawMulZero,[.term a] => some (.law (.mulZero a))
  | .lawMulSucc,[.term a,.term b] => some (.law (.mulSucc a b))
  | .proofHole,[] => some (.proof .hole)
  | .proofHyp,[] => some (.proof .hyp)
  | .proofLaw,[.law l] => some (.proof (.law l))
  | .proofIntro,[.proof d] => some (.proof (.intro d))
  | .proofApp,[.form a,.proof f,.proof x] => some (.proof (.app a f x))
  | .proofDne,[.proof d] => some (.proof (.dne d))
  | .proofGenN,[.proof d] => some (.proof (.genN d))
  | .proofGenS,[.proof d] => some (.proof (.genS d))
  | .proofSpecN,[.form p,.term t,.proof d] => some (.proof (.specN p t d))
  | .proofSpecS,[.form p,.nat i,.proof d] => some (.proof (.specS p i d))
  | .proofSubst,[.form p,.term a,.term b,.proof e,.proof d] => some (.proof (.subst p a b e d))
  | .proofInd,[.form p] => some (.proof (.ind p))
  | .proofComp,[.form p] => some (.proof (.comp p))
  | _,_ => none

def makeConst (t : Tag) : Option Value :=
  if arity t == 0 then construct t [] else some (.pending t [])

def apply : Value → Value → Option Value
  | .pending t as,a =>
    let args := as ++ [a]
    if args.length < arity t then some (.pending t args)
    else if args.length == arity t then construct t args else none
  | _,_ => none


abbrev DecodeM := StateM (Std.HashMap Expr (Option Value))

def decodeExpr : Expr → DecodeM (Option Value)
  | e => do
    let cache ← get
    if let some v := cache[e]? then return v
    let v ← match _he : e with
      | .const n us => pure (if us.isEmpty then (tagOf n).bind makeConst else none)
      | .app f a =>
        let fv ← decodeExpr f
        let av ← decodeExpr a
        pure (do apply (← fv) (← av))
      | .lit (.natVal n) => pure (some (.nat n))
      | _ => pure none
    modify (·.insert e v)
    return v
termination_by e => sizeOf e
decreasing_by
  all_goals
    simp_wf
    change _ < sizeOf e
    rw [_he]
    simp
    omega

def decode (e : Expr) : Option Value := (decodeExpr e).run' {}

def c (n : Name) (us : List Level := []) : Expr := .const n us
def a (n : Name) (xs : Array Expr) (us : List Level := []) : Expr := mkAppN (c n us) xs
def pa : Expr := c ``Theory.pa
def qNil : Expr := a ``List.nil #[c ``Form] [.zero]
def reflTrue : Expr := a ``Eq.refl #[c ``Bool,c ``Bool.true] [.succ .zero]
def deriveType (g p : Expr) : Expr := a ``Derives #[pa,g,p]

-- The emitter is an untrusted proof-term producer. Only the stock kernel
-- declaration gate below grants theorem acceptance.
abbrev M := StateT (Std.HashMap Expr Expr) Option

def intern (e : Expr) : M Expr := do
  let s ← get
  match s[e]? with
  | some old => return old
  | none => set (s.insert e e); return e

def cM (n : Name) (us : List Level := []) : M Expr := intern (.const n us)
def aM (n : Name) (xs : Array Expr) (us : List Level := []) : M Expr := do
  let f ← cM n us
  xs.foldlM (fun f x => intern (.app f x)) f
def natM (n : Nat) : M Expr := intern (.lit (.natVal n))

def termM : Peanis.Term → M Expr
  | .var n => do aM ``Peanis.Term.var #[← natM n]
  | .zero => cM ``Peanis.Term.zero
  | .succ x => do aM ``Peanis.Term.succ #[← termM x]
  | .add x y => do aM ``Peanis.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``Peanis.Term.mul #[← termM x,← termM y]
def formM : Form → M Expr
  | .bot => cM ``Form.bot
  | .eq x y => do aM ``Form.eq #[← termM x,← termM y]
  | .mem x i => do aM ``Form.mem #[← termM x,← natM i]
  | .imp p q => do aM ``Form.imp #[← formM p,← formM q]
  | .allN p => do aM ``Form.allN #[← formM p]
  | .allS p => do aM ``Form.allS #[← formM p]
def lawM : Law → M Expr
  | .refl t => do aM ``Law.refl #[← termM t]
  | .injective x y => do aM ``Law.injective #[← termM x,← termM y]
  | .nonzero t => do aM ``Law.nonzero #[← termM t]
  | .addZero t => do aM ``Law.addZero #[← termM t]
  | .addSucc x y => do aM ``Law.addSucc #[← termM x,← termM y]
  | .mulZero t => do aM ``Law.mulZero #[← termM t]
  | .mulSucc x y => do aM ``Law.mulSucc #[← termM x,← termM y]

/-- Reify every certificate constructor exactly, using the same shared
expression representation as the direct emitter. -/
def proofM : Proof → M Expr
  | .hole => cM ``Proof.hole
  | .hyp => cM ``Proof.hyp
  | .law l => do aM ``Proof.law #[← lawM l]
  | .intro d => do aM ``Proof.intro #[← proofM d]
  | .app q f x => do aM ``Proof.app #[← formM q,← proofM f,← proofM x]
  | .dne d => do aM ``Proof.dne #[← proofM d]
  | .genN d => do aM ``Proof.genN #[← proofM d]
  | .genS d => do aM ``Proof.genS #[← proofM d]
  | .specN p t d => do aM ``Proof.specN #[← formM p,← termM t,← proofM d]
  | .specS p i d => do aM ``Proof.specS #[← formM p,← natM i,← proofM d]
  | .subst p a b e d => do aM ``Proof.subst #[← formM p,← termM a,← termM b,← proofM e,← proofM d]
  | .ind p => do aM ``Proof.ind #[← formM p]
  | .comp p => do aM ``Proof.comp #[← formM p]

def reifyInputs (p : Form) (d : Proof) : Option (Expr × Expr) := do
  let act : M (Expr × Expr) := do
    let pe ← formM p
    let de ← proofM d
    return (pe,de)
  let (pair,_) ← act.run {}
  return pair
/-- Keep exact contexts and all tail expressions shared. Membership traversal
never reconstructs lists or formula quotation. -/
structure Ctx where
  forms : List Form
  cells : List (Form × Expr × Expr)
  expr : Expr

def nilM : M Ctx := do
  let e ← aM ``List.nil #[← cM ``Form] [.zero]
  return ⟨[],[],e⟩
def consM (p : Form) (pe : Expr) (g : Ctx) : M Ctx := do
  let e ← aM ``List.cons #[← cM ``Form,pe,g.expr] [.zero]
  return ⟨p::g.forms,(p,pe,g.expr)::g.cells,e⟩
def ctxM : List Form → M Ctx
  | [] => nilM
  | p::ps => do consM p (← formM p) (← ctxM ps)

def memberM (p : Form) (pe : Expr) : List (Form × Expr × Expr) → M Expr
  | [] => failure
  | (q,qe,tail)::qs => do
    if p == q then
      aM ``List.Mem.head #[← cM ``Form,pe,tail] [.zero]
    else
      aM ``List.Mem.tail #[← cM ``Form,pe,qe,tail,← memberM p pe qs] [.zero]

def emitM (g : Ctx) (p : Form) (pe : Expr) :
    Proof → M Expr
  | .hole => failure
  | .hyp => do aM ``Derives.hyp #[pa,g.expr,pe,← memberM p pe g.cells]
  | .law l => do
    if p == l.claim then aM ``Derives.law #[pa,g.expr,← lawM l] else failure
  | .intro d => do
    let .imp q r := p | failure
    if !(Theory.pa.permits q) then failure else do
      let qe ← formM q
      let re ← formM r
      let h ← emitM (← consM q qe g) r re d
      aM ``Derives.intro #[pa,qe,g.expr,re,reflTrue,h]
  | .app q f x => do
    if !(Theory.pa.permits q) then failure else do
      let qe ← formM q
      let hf ← emitM g (.imp q p) (← aM ``Form.imp #[qe,pe]) f
      let hx ← emitM g q qe x
      aM ``Derives.app #[pa,qe,g.expr,pe,reflTrue,hf,hx]
  | .dne d => do
    let q := p.neg.neg
    let h ← emitM g q (← formM q) d
    aM ``Derives.dne #[pa,g.expr,pe,h]
  | .genN d => do
    let .allN q := p | failure
    let qg := g.forms.map Form.upN
    let qe ← formM q
    let h ← emitM (← ctxM qg) q qe d
    aM ``Derives.genN #[pa,qe,g.expr,h]
  | .genS _ => failure
  | .specN q t d => do
    if !(Theory.pa.permits q) || p != q.atN t then failure else do
      let qe ← formM q
      let h ← emitM g (.allN q) (← aM ``Form.allN #[qe]) d
      aM ``Derives.specN #[pa,qe,g.expr,← termM t,reflTrue,h]
  | .specS .. => failure
  | .subst q x y e d => do
    if !(Theory.pa.permits q) || p != q.atN y then failure else do
      let eq := Form.eq x y
      let src := q.atN x
      let h₁ ← emitM g eq (← aM ``Form.eq #[← termM x,← termM y]) e
      let h₂ ← emitM g src (← formM src) d
      aM ``Derives.subst #[pa,g.expr,← termM x,← termM y,← formM q,reflTrue,h₁,h₂]
  | .ind q => do
    if Theory.pa.permits q && q.arith && p == q.inductionAx then
      aM ``Derives.ind #[pa,g.expr,← formM q,reflTrue,reflTrue]
    else failure
  | .comp _ => failure

def run (p : Form) (d : Proof) : Option ((Expr × Expr) × Nat) := do
  let action : M (Expr × Expr) := do
    let pe ← formM p
    let g ← nilM
    let pr ← emitM g p pe d
    return (deriveType g.expr pe,pr)
  let (res,cache) ← action.run {}
  return (res,cache.size)

def readDataDef (env : Environment) (n ty : Name) : Except String (Expr × Value) := do
  let some (.defnInfo d) := env.find? n | throw s!"missing data definition {n}"
  if !d.levelParams.isEmpty || d.type != .const ty [] || d.safety != .safe then
    throw s!"not a safe monomorphic data definition {n}"
  let some v := decode d.value | throw s!"unsupported constructor data {n}"
  return (d.value,v)

/-- Build a closed direct PA proof for precisely the actual elaborated target
definition. Stock Kernel.isDefEq compares emitter type to actual target,
then official addDecl checks emitted proof value. The zero-axiom audit is
separate. No compiled Boolean result is used as a proof. -/
def install (target cert theoremName : Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let .ok (rawTarget,.form p) := readDataDef env target ``Form | throwError "direct verifier: malformed target data"
  let .ok (rawCert,.proof d) := readDataDef env cert ``Proof | throwError "direct verifier: malformed proof data"
  let some (targetData,certData) := reifyInputs p d | throwError "direct verifier: could not reify exact inputs"
  unless targetData == rawTarget && certData == rawCert do
    throwError "direct verifier: data roundtrip mismatch"
  let some ((ty,value),_) := run p d | throwError "direct verifier: no PA derivation"
  let expected := deriveType qNil (.const target [])
  let .ok true := Kernel.isDefEq env {} ty expected | throwError "direct verifier: exact target type mismatch"
  Elab.Command.liftCoreM <| addDecl (.thmDecl {name:=theoremName,levelParams:=[],type:=expected,value:=value})
  unless (← collectAxioms theoremName).isEmpty do throwError "direct verifier: unexpected proof axiom"

end PeanisMeta.Direct

open Peanis Lean
namespace PeanisMeta.Checked
open PeanisMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (Peanis.decHyp p g) h

theorem lawOk (g : List Form) (l : Law) : check .pa g l.claim (.law l) = true := by
  unfold check
  exact decide_eq_true rfl

theorem introOk (g : List Form) (q p : Form) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa (q :: g) p d = true) :
    check .pa g (.imp q p) (.intro d) = true := both hq h

theorem appOk (g : List Form) (q p : Form) (f x : Proof)
    (hq : Theory.pa.permits q = true) (hf : check .pa g (.imp q p) f = true)
    (hx : check .pa g q x = true) :
    check .pa g p (.app q f x) = true := both (both hq hf) hx

theorem dneOk (g : List Form) (p : Form) (d : Proof)
    (h : check .pa g p.neg.neg d = true) : check .pa g p (.dne d) = true := h

theorem genOk (g : List Form) (p : Form) (d : Proof)
    (h : check .pa (g.map Form.upN) p d = true) : check .pa g (.allN p) (.genN d) = true := h

theorem specOk (g : List Form) (q : Form) (t : Peanis.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : Peanis.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end PeanisMeta.Checked

namespace PeanisMeta.Checked
open Peanis Lean Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

/-- The certificate-specific checker proof producer. Returns the exact
constructor certificate alongside a proof of check pa g p cert = true. -/
def emit (g : Ctx) (p : Form) (pe : Expr) : Proof → M (Expr × Expr)
  | .hole => failure
  | .hyp => do
    let d ← cM ``Proof.hyp
    let h ← aM ``hypOk #[g.expr,pe,← memberM p pe g.cells]
    pure (d,h)
  | .law l => do
    if p != l.claim then failure else
      let le ← lawM l
      pure (← aM ``Proof.law #[le],← aM ``lawOk #[g.expr,le])
  | .intro d => do
    let .imp q r := p | failure
    if !(Theory.pa.permits q) then failure else
      let qe ← formM q
      let re ← formM r
      let (de,h) ← emit (← consM q qe g) r re d
      pure (← aM ``Proof.intro #[de],← aM ``introOk #[g.expr,qe,re,de,reflTrue,h])
  | .app q f x => do
    if !(Theory.pa.permits q) then failure else
      let qe ← formM q
      let (fe,hf) ← emit g (.imp q p) (← aM ``Form.imp #[qe,pe]) f
      let (xe,hx) ← emit g q qe x
      pure (← aM ``Proof.app #[qe,fe,xe],← aM ``appOk #[g.expr,qe,pe,fe,xe,reflTrue,hf,hx])
  | .dne d => do
    let q := p.neg.neg
    let (de,h) ← emit g q (← formM q) d
    pure (← aM ``Proof.dne #[de],← aM ``dneOk #[g.expr,pe,de,h])
  | .genN d => do
    let .allN q := p | failure
    let qe ← formM q
    let (de,h) ← emit (← ctxM (g.forms.map Form.upN)) q qe d
    pure (← aM ``Proof.genN #[de],← aM ``genOk #[g.expr,qe,de,h])
  | .genS _ => failure
  | .specN q t d => do
    if !(Theory.pa.permits q) || p != q.atN t then failure else
      let qe ← formM q
      let te ← termM t
      let (de,h) ← emit g (.allN q) (← aM ``Form.allN #[qe]) d
      pure (← aM ``Proof.specN #[qe,te,de],← aM ``specOk #[g.expr,qe,te,de,reflTrue,h])
  | .specS .. => failure
  | .subst q x y e d => do
    if !(Theory.pa.permits q) || p != q.atN y then failure else
      let qe ← formM q
      let xe ← termM x
      let ye ← termM y
      let (ee,he) ← emit g (.eq x y) (← aM ``Form.eq #[xe,ye]) e
      let src := q.atN x
      let (de,hd) ← emit g src (← formM src) d
      pure (← aM ``Proof.subst #[qe,xe,ye,ee,de],← aM ``substOk #[g.expr,qe,xe,ye,ee,de,reflTrue,he,hd])
  | .ind q => do
    if Theory.pa.permits q && q.arith && p == q.inductionAx then
      let qe ← formM q
      pure (← aM ``Proof.ind #[qe],← aM ``indOk #[g.expr,qe,reflTrue,reflTrue])
    else failure
  | .comp _ => failure

def checkedType (p d : Expr) : Expr :=
  a ``Eq #[c ``Bool, a ``accept #[pa,p,d],c ``Bool.true] [.succ .zero]

def run (p : Form) (d : Proof) : Option ((Expr × Expr × Expr) × Nat) := do
  if !(p.scoped 0 0) || !(Theory.pa.permits p) then failure else
    let action : M (Expr × Expr × Expr) := do
      let pe ← formM p
      let (de,h) ← emit (← nilM) p pe d
      return (pe,de,← aM ``acceptOk #[pe,de,reflTrue,reflTrue,h])
    let (res,cache) ← action.run {}
    return (res,cache.size)

def install (target cert theoremName : Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let .ok (rawTarget,.form p) := Direct.readDataDef env target ``Form | throwError "malformed target data"
  let .ok (rawCert,.proof d) := Direct.readDataDef env cert ``Proof | throwError "malformed cert data"
  let some ((te,de,value),_) := run p d | throwError "no certificate-specific proof"
  unless te == rawTarget && de == rawCert do throwError "exact constructor-data mismatch"
  let expected := checkedType (.const target []) (.const cert [])
  let ty := checkedType te de
  let .ok true := Kernel.isDefEq env {} ty expected | throwError "certificate-specific type mismatch"
  Elab.Command.liftCoreM <| addDecl (.thmDecl {name:=theoremName,levelParams:=[],type:=expected,value:=value})
  unless (← collectAxioms theoremName).isEmpty do throwError "unexpected proof axiom"
end PeanisMeta.Checked



namespace Replay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
s 1
s 2
v n0
+ 3 4
v n4
= 5 6
bot
imp 7 8
all 9
imp 10 8
+ 2 4
v n1
* 1 13
s 14
= 12 15
imp 16 8
all 17
imp 18 8
v n2
* 4 15
+ 21 1
= 20 22
imp 23 8
all 24
imp 25 8
imp 26 8
imp 19 27
imp 28 8
s 20
+ 30 4
v n8
= 31 32
imp 33 8
all 34
imp 35 8
s 13
+ 37 4
v n3
* 30 39
s 40
= 38 41
imp 42 8
all 43
imp 44 8
* 4 41
+ 46 13
= 6 47
imp 48 8
all 49
imp 50 8
imp 51 8
imp 45 52
imp 53 8
* 13 2
s 55
+ 56 4
s 30
* 58 39
s 59
= 57 60
imp 61 8
all 62
imp 63 8
* 4 60
+ 65 55
= 6 66
imp 67 8
all 68
imp 69 8
imp 70 8
imp 64 71
imp 72 8
imp 54 73
imp 36 74
all 75
all 76
v n5
s 78
+ 79 4
v n6
s 81
* 82 13
s 83
= 80 84
imp 85 8
all 86
imp 87 8
* 4 84
+ 89 78
= 20 90
imp 91 8
all 92
imp 93 8
imp 94 8
imp 88 95
imp 96 8
imp 97 8
imp 77 98
imp 99 8
imp 100 8
imp 29 101
imp 102 8
imp 103 8
all 104
imp 105 8
imp 106 8
all 107
imp 108 8
= 31 39
imp 110 8
all 111
imp 112 8
= 38 39
imp 114 8
all 115
imp 116 8
* 39 20
* 6 13
+ 118 119
* 6 4
+ 1 121
= 120 122
imp 123 8
all 124
imp 125 8
imp 126 8
all 127
imp 128 8
imp 129 8
imp 117 130
imp 131 8
imp 132 8
imp 113 133
imp 134 8
= 31 78
imp 136 8
all 137
imp 138 8
= 38 78
imp 140 8
all 141
imp 142 8
* 81 13
+ 118 144
* 81 4
+ 1 146
= 145 147
imp 148 8
all 149
imp 150 8
imp 151 8
all 152
imp 153 8
imp 154 8
imp 143 155
imp 156 8
imp 157 8
imp 139 158
imp 159 8
= 31 81
imp 161 8
all 162
imp 163 8
v n10
* 13 165
s 166
+ 167 4
= 168 60
imp 169 8
all 170
imp 171 8
+ 65 166
= 6 173
imp 174 8
all 175
imp 176 8
imp 177 8
imp 172 178
imp 179 8
imp 54 180
imp 164 181
all 182
all 183
s 39
+ 185 4
s 6
* 187 13
s 188
= 186 189
imp 190 8
all 191
imp 192 8
* 4 189
+ 194 39
= 20 195
imp 196 8
all 197
imp 198 8
imp 199 8
imp 193 200
imp 201 8
imp 202 8
imp 184 203
imp 204 8
imp 205 8
imp 29 206
imp 207 8
imp 208 8
all 209
imp 210 8
imp 211 8
all 212
imp 213 8
* 32 13
+ 20 215
* 32 4
+ 78 217
= 216 218
imp 219 8
all 220
imp 221 8
imp 222 8
all 223
imp 224 8
imp 225 8
imp 214 226
v n9
* 13 228
s 229
+ 230 4
= 231 60
imp 232 8
all 233
imp 234 8
+ 65 229
= 6 236
imp 237 8
all 238
imp 239 8
imp 240 8
imp 235 241
imp 242 8
imp 54 243
imp 164 244
all 245
all 246
imp 247 203
imp 248 8
imp 249 8
imp 29 250
imp 251 8
imp 252 8
all 253
imp 254 8
imp 255 8
all 256
imp 257 8
imp 258 226
imp 259 8
imp 227 260
imp 261 8
all 262
all 263
imp 264 8
imp 160 265
imp 266 8
imp 267 8
all 268
imp 269 8
imp 270 8
all 271
imp 272 8
imp 135 273
imp 109 274
imp 11 275
all 276
all 277
all 278
all 279"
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
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
+ 51 1
= 246 5
imp 247 89
all 248
imp 249 89
imp 250 212
all 251
= 246 6
imp 253 89
all 254
imp 255 89
all 256
s 127
= 7 258
imp 259 89
all 260
imp 261 89
* 258 1
+ 263 5
= 264 17
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 271 89
all 272
imp 273 89
all 274
all 275
= 7 127
imp 277 89
all 278
imp 279 89
+ 69 1
= 281 127
imp 282 89
imp 280 283
imp 284 89
imp 285 89
all 286
imp 287 89
imp 288 89
all 289
imp 290 89
imp 250 291
all 292
all 293
= 17 0
= 1 127
imp 295 296
= 246 127
imp 298 89
all 299
imp 300 89
* 127 1
+ 302 5
= 303 142
imp 304 89
all 305
imp 306 89
imp 307 89
imp 280 308
imp 309 89
imp 301 310
imp 311 89
imp 297 312
imp 313 89
imp 285 314
all 315
all 316
all 317
all 318
= 5 0
= 1 17
imp 320 321
= 246 17
imp 323 89
all 324
imp 325 89
= 7 17
imp 327 89
all 328
imp 329 89
+ 70 5
= 331 127
imp 332 89
all 333
imp 334 89
imp 335 89
imp 330 336
imp 337 89
imp 326 338
imp 339 89
imp 322 340
imp 341 89
imp 342 89
all 343
imp 344 89
all 345
all 346
v n5
* 348 5
+ 142 349
* 348 1
+ 127 351
= 350 352
imp 353 89
all 354
imp 355 89
imp 356 89
all 357
imp 358 89
+ 127 349
+ 17 351
= 360 361
imp 362 89
all 363
imp 364 89
imp 365 89
all 366
imp 367 89
= 350 361
imp 369 89
all 370
imp 371 89
imp 372 89
all 373
imp 374 89
imp 368 375
imp 359 376
all 377
all 378
all 379
all 380
+ 161 349
* 127 17
+ 383 351
= 382 384
imp 385 89
all 386
imp 387 89
imp 388 89
all 389
imp 390 89
imp 359 391
all 392
all 393
all 394
all 395
* 17 142
+ 397 349
* 17 127
+ 399 351
= 398 400
imp 401 89
all 402
imp 403 89
imp 404 89
all 405
imp 406 89
imp 359 407
all 408
all 409
all 410
all 411
v n6
* 413 5
+ 348 414
* 413 1
+ 142 416
= 415 417
imp 418 89
all 419
imp 420 89
imp 421 89
all 422
imp 423 89
+ 127 414
+ 17 416
= 425 426
imp 427 89
all 428
imp 429 89
imp 430 89
all 431
imp 432 89
* 348 127
+ 434 414
+ 161 416
= 435 436
imp 437 89
all 438
imp 439 89
imp 440 89
all 441
imp 442 89
imp 433 443
imp 424 444
all 445
all 446
all 447
all 448
all 449
imp 295 320
= 7 142
imp 452 89
all 453
imp 454 89
+ 383 1
= 456 142
imp 457 89
imp 455 458
imp 459 89
imp 460 89
all 461
imp 462 89
imp 301 463
imp 464 89
imp 451 465
imp 466 89
imp 285 467
all 468
all 469
all 470
all 471
imp 320 206
imp 326 288
imp 474 89
imp 473 475
imp 476 89
imp 477 89
all 478
imp 479 89
all 480
all 481
imp 215 330
all 483
all 484
s 142
+ 486 1
s 348
= 487 488
imp 489 89
all 490
imp 491 89
* 486 5
+ 493 127
= 494 348
* 486 1
+ 496 17
= 497 348
imp 498 219
imp 495 499
imp 492 500
all 501
all 502
all 503
all 504
all 505
all 506
+ 258 1
= 508 348
imp 509 89
all 510
imp 511 89
* 142 127
+ 513 17
= 514 348
imp 515 89
imp 512 516
imp 517 89
= 7 348
imp 519 89
all 520
imp 521 89
* 142 5
+ 523 1
= 524 348
imp 525 89
imp 522 526
imp 527 89
= 127 5
= 17 1
imp 530 89
imp 529 531
imp 532 89
imp 528 533
imp 518 534
all 535
all 536
all 537
all 538
all 539
all 540
imp 314 285
imp 467 542
imp 301 543
all 544
all 545
all 546
all 547
imp 314 282
imp 467 549
all 550
all 551
all 552
all 553
+ 17 163
+ 142 302
= 555 556
imp 557 89
all 558
imp 559 89
imp 560 89
all 561
imp 562 89
imp 342 563
all 564
all 565
all 566
* 142 1
= 568 127
imp 569 89
all 570
imp 571 89
+ 127 523
+ 17 568
= 573 574
imp 575 89
all 576
imp 577 89
imp 578 89
all 579
imp 580 89
imp 581 368
imp 572 582
all 583
all 584
all 585
all 586
s 51
+ 588 1
* 51 5
s 590
= 589 591
imp 592 89
all 593
imp 594 89
* 1 591
+ 596 51
= 17 597
imp 598 89
all 599
imp 600 89
imp 601 89
imp 595 602
imp 603 89
= 184 0
imp 605 89
all 606
imp 607 89
* 183 127
s 609
= 7 610
imp 611 89
all 612
imp 613 89
* 1 610
+ 615 5
= 142 616
imp 617 89
all 618
imp 619 89
imp 620 89
imp 614 621
imp 622 89
* 5 348
s 624
+ 625 1
s 183
* 627 127
s 628
= 626 629
imp 630 89
all 631
imp 632 89
* 1 629
+ 634 624
= 142 635
imp 636 89
all 637
imp 638 89
imp 639 89
imp 633 640
imp 641 89
imp 623 642
imp 608 643
all 644
all 645
imp 604 89
imp 646 647
imp 648 89
imp 649 89
imp 604 650
imp 651 89
imp 652 89
all 653
imp 654 89
imp 655 89
all 656
imp 657 89
all 658
= 246 69
imp 660 89
all 661
imp 662 89
imp 250 663
imp 326 664
all 665
all 666
= 302 17
imp 668 89
all 669
imp 670 89
= 302 69
imp 672 89
all 673
imp 674 89
imp 671 675
all 676
all 677
all 678
imp 188 123
all 680
all 681
= 25 69
imp 683 89
all 684
imp 685 89
imp 250 686
all 687
all 688
= 8 127
imp 690 89
all 691
imp 692 89
= 59 17
imp 694 89
all 695
imp 696 89
imp 693 697
imp 250 698
all 699
imp 136 89
imp 700 701
imp 702 89
imp 703 89
imp 250 704
imp 705 89
imp 706 89
all 707
imp 708 89
all 709
all 710
* 610 1
+ 712 5
= 713 142
imp 714 89
all 715
imp 716 89
imp 717 89
imp 614 718
imp 719 89
imp 720 623
all 721
all 722
all 723
all 724
imp 623 89
all 726
imp 727 89
all 728
all 729
all 730
* 5 5
* 5 732
s 733
= 58 734
imp 735 89
all 736
imp 737 89
imp 250 738
all 739
* 383 59
* 163 70
= 741 742
all 743
all 744
all 745
all 746
= 246 142
imp 748 89
all 749
imp 750 89
= 8 142
imp 752 89
all 753
imp 754 89
= 59 348
imp 756 89
all 757
imp 758 89
imp 755 759
imp 250 760
all 761
= 25 127
imp 763 89
all 764
imp 765 89
* 183 348
s 767
* 768 5
* 258 348
s 770
* 771 1
s 772
= 769 773
imp 774 89
all 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 330 780
imp 766 781
imp 762 782
imp 751 783
all 784
all 785
all 786
all 787
s 70
* 5 789
+ 790 1
* 17 791
s 792
s 69
* 794 789
= 793 795
all 796
all 797
all 798
= 59 127
imp 800 89
all 801
imp 802 89
imp 219 803
imp 250 804
all 805
* 6 142
s 807
* 808 1
* 258 142
s 810
* 811 17
s 812
= 809 813
imp 814 89
all 815
imp 816 89
imp 280 817
all 818
imp 819 89
all 820
imp 821 89
imp 806 822
imp 326 823
all 824
all 825
s 263
+ 383 5
* 827 828
+ 17 829
* 1 828
+ 831 17
* 832 258
+ 833 5
= 830 834
all 835
all 836
all 837
all 838
= 184 811
imp 840 89
all 841
imp 842 89
* 1 811
+ 844 17
= 348 845
imp 846 89
all 847
imp 848 89
imp 849 89
imp 843 850
imp 851 89
* 811 1
= 853 5
imp 854 89
all 855
imp 856 89
+ 348 5
= 858 845
imp 859 89
all 860
imp 861 89
imp 862 89
imp 843 863
imp 864 89
imp 857 865
imp 852 866
all 867
all 868
all 869
all 870
all 871
= 59 142
imp 873 89
all 874
imp 875 89
imp 693 876
imp 250 877
all 878
= 5 845
imp 880 89
all 881
imp 882 89
imp 883 89
imp 843 884
imp 885 89
= 184 348
imp 887 89
all 888
imp 889 89
* 183 413
s 891
= 7 892
imp 893 89
all 894
imp 895 89
v n7
* 1 892
+ 898 5
= 897 899
imp 900 89
all 901
imp 902 89
imp 903 89
imp 896 904
imp 905 89
= 127 899
imp 907 89
all 908
imp 909 89
imp 910 89
imp 896 911
imp 912 89
imp 906 913
imp 890 914
all 915
all 916
imp 917 89
imp 886 918
imp 919 89
imp 920 89
all 921
imp 922 89
imp 693 923
imp 879 924
imp 301 925
all 926
all 927
all 928
all 929
imp 623 755
all 931
all 932
all 933
all 934
= 184 258
imp 936 89
all 937
imp 938 89
+ 263 17
= 940 142
imp 941 89
all 942
imp 943 89
imp 944 89
imp 939 945
imp 946 89
= 264 142
imp 948 89
all 949
imp 950 89
imp 951 89
imp 262 952
imp 953 89
imp 954 119
imp 947 955
all 956
all 957
all 958
all 959
imp 623 720
all 961
all 962
all 963
all 964
= 7 811
imp 966 89
all 967
imp 968 89
+ 844 5
= 348 970
imp 971 89
all 972
imp 973 89
imp 974 89
imp 969 975
imp 976 89
imp 977 119
imp 852 978
all 979
all 980
all 981
all 982
all 983
= 143 5
imp 985 89
all 986
imp 987 89
* 183 142
s 989
= 7 990
imp 991 89
all 992
imp 993 89
* 1 990
+ 995 5
= 127 996
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 994 1001
imp 1002 89
imp 906 1003
imp 890 1004
all 1005
all 1006
imp 1007 89
all 1008
imp 1009 89
imp 988 1010
imp 700 1011
imp 250 1012
all 1013
all 1014
all 1015
all 1016
s 493
= 508 1018
imp 1019 89
all 1020
imp 1021 89
* 1 1018
+ 1023 127
= 17 1024
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
imp 1022 1029
imp 1030 89
= 184 413
imp 1032 89
all 1033
imp 1034 89
* 183 897
s 1036
= 7 1037
imp 1038 89
all 1039
imp 1040 89
v n8
* 1 1037
+ 1043 5
= 1042 1044
imp 1045 89
all 1046
imp 1047 89
imp 1048 89
imp 1041 1049
imp 1050 89
imp 1051 623
imp 1035 1052
all 1053
all 1054
imp 1055 89
imp 1031 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
all 1064
all 1065
all 1066
all 1067
* 183 1042
s 1069
= 7 1070
imp 1071 89
all 1072
imp 1073 89
v n9
* 1 1070
+ 1076 5
= 1075 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1074 1082
imp 1083 89
imp 1084 906
imp 890 1085
all 1086
all 1087
= 184 127
imp 1089 89
all 1090
imp 1091 89
= 348 996
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 994 1097
imp 1098 89
imp 1099 906
imp 1092 1100
imp 1088 1101
all 1102
all 1103
all 1104
all 1105
all 1106
all 1107
all 1108
* 5 897
s 1110
+ 1111 1
= 1112 629
imp 1113 89
all 1114
imp 1115 89
+ 634 1110
= 142 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
imp 1116 1122
imp 1123 89
imp 623 1124
imp 1035 1125
all 1126
all 1127
imp 1031 89
imp 1128 1129
imp 1130 89
imp 1131 89
imp 604 1132
imp 1133 89
imp 1134 89
all 1135
imp 1136 89
imp 1137 89
all 1138
imp 1139 89
s 413
= 184 1141
imp 1142 89
all 1143
imp 1144 89
imp 1145 1125
all 1146
all 1147
* 127 348
s 1149
+ 1150 1
s 486
* 1152 5
s 1153
= 1151 1154
imp 1155 89
all 1156
imp 1157 89
* 1 1154
+ 1159 1149
= 17 1160
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
imp 1158 1165
imp 1166 89
imp 1167 89
imp 1148 1168
imp 1169 89
imp 1170 89
imp 604 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
imp 1140 1179
all 1180
all 1181
all 1182
imp 1140 89
all 1184
imp 1185 89
all 1186
all 1187
* 5 413
s 1189
+ 1190 1
= 1191 629
imp 1192 89
all 1193
imp 1194 89
+ 634 1189
= 142 1196
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
imp 1195 1201
imp 1202 89
imp 623 1203
imp 608 1204
all 1205
all 1206
= 508 591
imp 1208 89
all 1209
imp 1210 89
+ 596 127
= 17 1212
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
imp 1211 1217
imp 1218 89
imp 1219 89
imp 1207 1220
imp 1221 89
imp 1222 89
imp 604 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
= 1 51
imp 1231 1232
all 1233
all 1234
= 508 1154
imp 1236 89
all 1237
imp 1238 89
+ 1159 127
= 17 1240
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
imp 1239 1245
imp 1246 89
imp 1247 89
imp 1148 1248
imp 1249 89
imp 1250 89
imp 604 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
= 184 897
imp 1260 89
all 1261
imp 1262 89
* 5 1042
s 1264
+ 1265 1
= 1266 629
imp 1267 89
all 1268
imp 1269 89
+ 634 1264
= 142 1271
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
imp 1270 1276
imp 1277 89
imp 623 1278
imp 1263 1279
all 1280
all 1281
* 488 5
s 1283
= 508 1284
imp 1285 89
all 1286
imp 1287 89
* 1 1284
+ 1289 127
= 17 1290
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
imp 1288 1295
imp 1296 89
imp 1297 89
imp 1282 1298
imp 1299 89
imp 1300 89
imp 604 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
* 1 127
= 5 1310
imp 1311 89
imp 1309 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1259 1317
all 1318
all 1319
all 1320
= 487 1284
imp 1322 89
all 1323
imp 1324 89
+ 1289 142
= 17 1326
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
imp 1325 1331
imp 1332 89
imp 1333 89
imp 1282 1334
imp 1335 89
imp 1336 89
imp 604 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1309 119
imp 1345 1346
all 1347
all 1348
all 1349
all 1350
* 5 1075
s 1352
+ 1353 1
= 1354 629
imp 1355 89
all 1356
imp 1357 89
+ 634 1352
= 142 1359
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1358 1364
imp 1365 89
imp 623 1366
imp 1035 1367
all 1368
all 1369
imp 1370 1129
imp 1371 89
imp 1372 89
imp 604 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
+ 1042 413
= 184 1382
imp 1383 89
all 1384
imp 1385 89
imp 1386 1367
all 1387
all 1388
s 434
+ 1390 1
+ 413 142
s 1392
* 1393 5
s 1394
= 1391 1395
imp 1396 89
all 1397
imp 1398 89
* 1 1395
+ 1400 434
= 17 1401
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
imp 1399 1406
imp 1407 89
imp 1408 89
imp 1389 1409
imp 1410 89
imp 1411 89
imp 604 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1381 1420
all 1421
all 1422
imp 1140 1423
all 1424
all 1425
all 1426
= 184 1042
imp 1428 89
all 1429
imp 1430 89
imp 1431 1367
all 1432
all 1433
* 1141 5
s 1435
= 487 1436
imp 1437 89
all 1438
imp 1439 89
* 1 1436
+ 1441 142
= 17 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1440 1447
imp 1448 89
imp 1449 89
imp 1434 1450
imp 1451 89
imp 1452 89
imp 604 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1263 1367
all 1462
all 1463
imp 1464 1298
imp 1465 89
imp 1466 89
imp 604 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
= 70 5
imp 1476 89
all 1477
imp 1478 89
imp 1475 1479
imp 1461 1480
imp 147 1481
all 1482
all 1483
all 1484
all 1485
all 1486
= 184 51
imp 1488 89
all 1489
imp 1490 89
imp 1491 643
all 1492
all 1493
* 588 5
s 1495
= 508 1496
imp 1497 89
all 1498
imp 1499 89
* 1 1496
+ 1501 127
= 17 1502
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
imp 1500 1507
imp 1508 89
imp 1509 89
imp 1494 1510
imp 1511 89
imp 1512 89
imp 604 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
all 1521
= 184 588
imp 1523 89
all 1524
imp 1525 89
imp 1526 643
all 1527
all 1528
* 127 127
s 1530
+ 1531 1
s 588
* 1533 5
s 1534
= 1532 1535
imp 1536 89
all 1537
imp 1538 89
* 1 1535
+ 1540 1530
= 17 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
imp 1539 1546
imp 1547 89
imp 1548 89
imp 1529 1549
imp 1550 89
imp 1551 89
imp 604 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
all 1560
s 1533
s 1562
s 1563
s 1564
s 1565
= 7 1566
imp 1567 89
all 1568
imp 1569 89
* 17 17
* 1566 5
+ 1571 1572
* 1566 1
+ 51 1574
= 1573 1575
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1570 1583
imp 1584 89
imp 1585 89
imp 1570 1586
imp 1587 89
imp 1232 89
imp 321 89
= 1 5
imp 1591 89
imp 1592 89
imp 1590 1593
imp 1594 89
imp 1595 89
imp 1589 1596
imp 1597 89
imp 1598 89
imp 1588 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
all 1604
all 1605
imp 207 123
imp 1479 1607
all 1608
all 1609
= 48 5
imp 1611 89
all 1612
imp 1613 89
imp 1614 206
all 1615
imp 697 119
imp 1479 1617
all 1618
all 1619
= 70 142
imp 1621 89
all 1622
imp 1623 89
= 70 127
imp 1625 89
all 1626
imp 1627 89
imp 876 803
imp 759 1629
all 1630
imp 1631 89
imp 1628 1632
imp 1633 89
imp 1634 89
imp 1624 1635
imp 1636 89
imp 876 697
imp 759 1638
all 1639
imp 1640 89
imp 803 1641
imp 1642 89
imp 1643 89
imp 876 1644
imp 1645 89
imp 1646 119
imp 1637 1647
all 1648
all 1649
all 1650
all 1651
imp 231 89
all 1653
imp 1654 89
imp 1655 206
all 1656
imp 697 697
imp 102 1658
all 1659
imp 1660 89
imp 92 1661
imp 1662 89
imp 1663 89
imp 102 1664
imp 1665 89
all 1666
= 302 18
imp 1668 89
all 1669
imp 1670 89
= 302 5
imp 1672 89
all 1673
imp 1674 89
imp 1671 1675
imp 671 1676
all 1677
all 1678
all 1679
imp 1671 671
imp 1675 1681
all 1682
all 1683
all 1684
+ 0 302
= 555 1686
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
imp 1693 1479
all 1694
all 1695
+ 17 523
+ 127 568
= 1697 1698
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
imp 581 1705
all 1706
all 1707
all 1708
imp 1479 1693
all 1710
all 1711
imp 759 697
imp 876 1713
all 1714
imp 1715 89
imp 876 1716
imp 1717 89
imp 1718 89
imp 803 1719
imp 1720 89
imp 803 1713
all 1722
imp 1723 89
imp 876 1724
imp 1725 89
imp 1726 89
imp 697 1727
imp 1728 89
imp 1721 1729
imp 359 1730
all 1731
all 1732
all 1733
all 1734
imp 803 697
imp 876 1736
all 1737
imp 1738 89
imp 697 1739
imp 1740 89
imp 1741 89
imp 803 1742
imp 1743 89
imp 803 1638
all 1745
imp 1746 89
imp 803 1747
imp 1748 89
imp 1749 89
imp 697 1750
imp 1751 89
imp 1744 1752
all 1753
all 1754
all 1755
* 1042 348
+ 1757 142
= 1758 897
* 1042 17
+ 513 1760
* 1042 1
+ 523 1762
+ 1763 413
= 1761 1764
+ 17 349
* 1042 1766
* 897 127
+ 1767 1768
+ 1 434
* 1042 1770
* 897 5
+ 1771 1772
+ 1773 413
= 1769 1774
imp 1765 1775
imp 1759 1776
all 1777
all 1778
all 1779
all 1780
all 1781
all 1782
all 1783
all 1784
all 1785
= 128 142
imp 1787 89
all 1788
imp 1789 89
* 413 127
* 348 17
+ 1791 1792
+ 414 351
+ 1794 142
= 1793 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1744 1808
imp 1790 1809
all 1810
all 1811
all 1812
all 1813
all 1809
all 1815
all 1816
+ 1792 523
= 1818 1698
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 326 1828
imp 1744 1829
all 1830
all 1831
all 1832
* 413 17
+ 1834 349
= 1835 352
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
imp 455 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 301 1848
imp 1479 1849
imp 1637 1850
all 1851
all 1852
all 1853
all 1854
imp 119 1479
all 1856
all 1857
= 59 51
imp 1859 89
all 1860
imp 1861 89
imp 1862 1232
all 1863
= 127 0
= 5 17
imp 1865 1866
= 184 142
imp 1868 89
all 1869
imp 1870 89
+ 568 17
= 1872 127
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
imp 1871 1877
imp 1878 89
imp 751 1879
imp 1880 89
imp 1867 1881
imp 1882 89
imp 1729 1646
imp 1883 1884
all 1885
all 1886
all 1887
all 1888
imp 1744 89
all 1890
imp 1891 89
imp 766 1892
all 1893
all 1894
all 1895
all 1892
all 1897
imp 1479 1675
imp 671 1899
all 1900
all 1901
all 1902
* 383 1
= 1904 163
imp 1905 89
all 1906
imp 1907 89
imp 1479 1908
all 1909
all 1910
all 1911
imp 295 89
imp 1908 1479
imp 1913 1914
all 1915
all 1916
all 1917
= 302 348
imp 1919 89
all 1920
imp 1921 89
= 302 142
imp 1923 89
all 1924
imp 1925 89
= 59 413
imp 1927 89
all 1928
imp 1929 89
imp 759 876
imp 1930 1931
all 1932
imp 1933 89
imp 1926 1934
imp 1935 89
imp 1936 89
imp 1922 1937
imp 1938 89
* 17 348
= 59 1940
imp 1941 89
all 1942
imp 1943 89
= 59 397
imp 1945 89
all 1946
imp 1947 89
= 59 399
imp 1949 89
all 1950
imp 1951 89
imp 1948 1952
imp 1944 1953
imp 1939 1954
all 1955
all 1956
all 1957
all 1958
all 1959
imp 697 1232
imp 803 1961
all 1962
= 55 17
imp 1964 89
all 1965
imp 1966 89
imp 697 1862
imp 803 1968
all 1969
imp 1970 89
imp 97 1971
imp 1972 89
imp 1973 89
imp 1967 1974
imp 1975 89
imp 1963 1976
all 1977
all 1978
imp 803 1232
imp 697 1980
all 1981
= 59 383
imp 1983 89
all 1984
imp 1985 89
imp 1986 803
imp 803 1986
imp 1988 89
imp 1987 1989
imp 1990 89
imp 1982 1991
all 1992
all 1993
all 1994
imp 876 1961
all 1996
imp 1963 1997
imp 671 1998
all 1999
all 2000
all 2001
= 59 588
imp 2003 89
all 2004
imp 2005 89
imp 2006 1232
imp 697 2007
all 2008
* 5 588
s 2010
+ 2011 1
= 2012 629
imp 2013 89
all 2014
imp 2015 89
+ 634 2010
= 142 2017
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
imp 2016 2022
imp 2023 89
imp 623 2024
imp 1035 2025
all 2026
all 2027
imp 2028 1129
imp 2029 89
imp 2030 89
imp 604 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 1997
all 2040
all 2041
imp 2009 2042
all 2043
* 127 142
+ 2045 69
+ 51 70
= 2046 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 1963
all 2055
all 2056
all 2057
imp 1140 250
all 2059
all 2060
imp 250 2061
all 2062
= 246 348
imp 2064 89
all 2065
imp 2066 89
imp 1475 123
imp 1461 2068
imp 147 2069
imp 2067 2070
all 2071
all 2072
all 2073
all 2074
all 2075
+ 17 142
+ 2077 349
+ 17 127
+ 2079 351
= 2078 2080
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 2087 359
all 2088
all 2089
all 2090
all 2091
imp 359 2087
all 2093
all 2094
all 2095
all 2096
+ 127 17
+ 2098 568
= 573 2099
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 2106 1675
imp 1675 2106
imp 2108 89
imp 2107 2109
imp 2110 89
all 2111
all 2112
all 2113
+ 2079 1
= 2115 5
imp 2116 89
all 2117
imp 2118 89
imp 201 2119
imp 581 2120
all 2121
all 2122
all 2123
+ 5 127
= 184 2125
imp 2126 89
all 2127
imp 2128 89
imp 2129 123
imp 581 2130
all 2131
all 2132
all 2133
imp 280 119
imp 1092 2135
imp 581 2136
all 2137
all 2138
all 2139
+ 17 302
= 555 2141
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
all 2148
all 2149
+ 17 1572
= 2151 1575
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
+ 142 1574
= 2151 2160
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
imp 2159 2167
imp 1140 2168
all 2169
all 2170
imp 1582 2171
all 2172
= 184 1566
imp 2174 89
all 2175
imp 2176 89
+ 383 1572
= 2178 1575
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
imp 1570 2186
imp 2187 89
imp 2188 89
imp 2177 2189
imp 2190 89
+ 1530 1572
= 2192 1575
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
imp 2191 2199
all 2200
all 2201
= 1566 0
imp 2203 321
= 246 1566
imp 2205 89
all 2206
imp 2207 89
+ 1574 5
= 2209 127
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
imp 1570 2214
imp 2215 89
imp 2208 2216
imp 2217 89
imp 2204 2218
imp 2219 89
imp 2220 89
all 2221
imp 320 296
= 331 142
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
imp 330 2228
imp 2229 89
imp 326 2230
imp 2231 89
imp 2223 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
hyp
spec 346 5 2238
spec 2237 1566 2239
= 7 413
imp 2241 89
all 2242
imp 2243 89
+ 383 1772
* 897 1
+ 51 2246
= 2245 2247
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
imp 2244 2255
imp 2256 89
imp 2257 89
imp 1035 2258
imp 2259 89
v n11
* 5 2261
s 2262
+ 2263 1
= 2264 629
imp 2265 89
all 2266
imp 2267 89
+ 634 2262
= 142 2269
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
imp 2268 2274
imp 2275 89
imp 623 2276
imp 1035 2277
all 2278
all 2279
imp 2280 1129
imp 2281 89
imp 2282 89
imp 604 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
* 1075 5
+ 17 2292
* 1075 1
+ 348 2294
= 2293 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
imp 2291 2303
v n10
* 5 2305
s 2306
+ 2307 1
= 2308 629
imp 2309 89
all 2310
imp 2311 89
+ 634 2306
= 142 2313
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
imp 2312 2318
imp 2319 89
imp 623 2320
imp 1035 2321
all 2322
all 2323
imp 2324 1129
imp 2325 89
imp 2326 89
imp 604 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 2303
imp 2336 89
imp 2304 2337
imp 2338 89
all 2339
all 2340
imp 2341 89
imp 2260 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
= 7 897
imp 2351 89
all 2352
imp 2353 89
* 1042 5
+ 383 2355
+ 51 1762
= 2356 2357
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
imp 2354 2365
imp 2366 89
imp 2367 89
imp 1263 2368
imp 2369 89
v n12
* 5 2371
s 2372
+ 2373 1
= 2374 629
imp 2375 89
all 2376
imp 2377 89
+ 634 2372
= 142 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
imp 2378 2384
imp 2385 89
imp 623 2386
imp 1035 2387
all 2388
all 2389
imp 2390 1129
imp 2391 89
imp 2392 89
imp 604 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
* 2305 5
+ 17 2402
* 2305 1
+ 348 2404
= 2403 2405
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
imp 2401 2413
imp 2291 2413
imp 2415 89
imp 2414 2416
imp 2417 89
all 2418
all 2419
imp 2420 89
imp 2370 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
+ 399 1572
= 2430 1575
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
imp 2177 2438
imp 2439 89
imp 2440 89
imp 1570 2441
imp 2442 89
imp 296 89
imp 2444 1593
imp 2445 89
imp 2446 89
imp 1589 2447
imp 2448 89
imp 2449 89
imp 1588 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
spec 1605 5 2238
spec 2455 1 2456
= 7 1042
imp 2458 89
all 2459
imp 2460 89
+ 383 2292
+ 51 2294
= 2462 2463
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 2461 2471
imp 2472 89
imp 2473 89
imp 1431 2474
imp 2475 89
v n13
* 5 2477
s 2478
+ 2479 1
= 2480 629
imp 2481 89
all 2482
imp 2483 89
+ 634 2478
= 142 2485
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
imp 2484 2490
imp 2491 89
imp 623 2492
imp 1035 2493
all 2494
all 2495
imp 2496 1129
imp 2497 89
imp 2498 89
imp 604 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
* 2261 5
+ 17 2508
* 2261 1
+ 348 2510
= 2509 2511
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
imp 2507 2519
imp 2401 2519
imp 2521 89
imp 2520 2522
imp 2523 89
all 2524
all 2525
imp 2526 89
imp 2476 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
all 2368
= 246 413
imp 2537 89
all 2538
imp 2539 89
= 55 51
imp 2541 89
all 2542
imp 2543 89
= 55 413
imp 2545 89
all 2546
imp 2547 89
= 59 897
imp 2549 89
all 2550
imp 2551 89
imp 2552 1862
imp 697 2553
all 2554
imp 2555 89
imp 2548 2556
imp 2557 89
imp 2558 89
imp 97 2559
imp 2560 89
= 55 897
imp 2562 89
all 2563
imp 2564 89
= 59 1042
imp 2566 89
all 2567
imp 2568 89
imp 2569 1862
imp 803 2570
all 2571
imp 2572 89
imp 2565 2573
imp 2574 89
imp 2575 89
imp 1967 2576
imp 2577 89
= 246 897
imp 2579 89
all 2580
imp 2581 89
+ 161 2292
+ 127 2294
= 2583 2584
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
imp 2461 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2582 2597
imp 97 2598
imp 2578 2599
= 70 1042
imp 2601 89
all 2602
imp 2603 89
= 59 1075
imp 2605 89
all 2606
imp 2607 89
imp 2608 803
imp 876 2609
all 2610
imp 2611 89
imp 2604 2612
imp 2613 89
imp 2614 89
imp 1628 2615
imp 2616 89
= 246 1042
imp 2618 89
all 2619
imp 2620 89
= 7 1075
imp 2622 89
all 2623
imp 2624 89
+ 1792 2402
+ 127 2404
= 2626 2627
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
imp 2625 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2621 2640
imp 1479 2641
imp 2617 2642
all 2643
spec 1854 1 2238
spec 1853 348 2645
spec 2644 51 2646
spec 2600 51 2647
spec 97 1 2238
mp 97 2238 2649
spec 97 348 2238
mp 2548 2238 2651
spec 1857 1 2238
spec 1856 51 2653
imp 2569 1232
imp 803 2655
= 184 2371
imp 2657 89
all 2658
imp 2659 89
imp 2660 2025
all 2661
all 2662
s 1075
+ 2664 1
s 2305
* 2666 5
s 2667
= 2665 2668
imp 2669 89
all 2670
imp 2671 89
* 1 2668
+ 2673 1075
= 17 2674
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
imp 2672 2679
imp 2680 89
imp 2681 89
imp 2663 2682
imp 2683 89
imp 2684 89
imp 604 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
= 184 2477
imp 2694 89
all 2695
imp 2696 89
imp 2697 2025
all 2698
all 2699
s 2261
* 2701 5
s 2702
= 508 2703
imp 2704 89
all 2705
imp 2706 89
* 1 2703
+ 2708 127
= 17 2709
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 2707 2714
imp 2715 89
imp 2716 89
imp 2700 2717
imp 2718 89
imp 2719 89
imp 604 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 1997
imp 759 1961
all 2730
imp 2039 2731
all 2732
imp 803 2007
all 2734
spec 2043 5 2238
+ 1530 1495
* 588 1
+ 51 2738
= 2737 2739
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
* 142 142
+ 2747 69
= 2748 2047
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
imp 2755 1997
+ 1149 69
= 2757 2047
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2764 1963
all 2765
spec 2057 5 2238
spec 2766 5 2767
spec 2756 588 2768
= 2738 1566
imp 2770 89
all 2771
imp 2772 89
+ 2747 1572
+ 17 1574
= 2774 2775
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
+ 2747 1495
+ 17 2738
= 2783 2784
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2782 2791
imp 2773 2792
+ 127 1572
= 2794 2775
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
+ 127 1495
= 2802 2784
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2801 2809
imp 2773 2810
all 2811
= 2738 127
imp 2813 89
all 2814
imp 2815 89
imp 581 2809
imp 2816 2817
all 2818
all 2819
spec 586 588 2238
spec 2820 1566 2821
spec 2812 732 2822
spec 2793 51 2823
* 588 1562
= 2825 1566
spec 2771 1562 2238
= 2825 1
+ 51 51
+ 51 2829
+ 51 2830
+ 51 2831
+ 51 2832
+ 51 2833
+ 51 2834
= 1 1566
= 1566 1
+ 2834 51
= 2838 1
+ 2833 51
+ 51 2840
= 2841 246
= 2840 1
+ 2832 51
+ 51 2844
= 2845 246
= 2844 1
+ 2831 51
+ 51 2848
= 2849 246
= 2848 1
+ 2830 51
+ 51 2852
= 2853 246
= 2852 1
+ 2829 51
+ 51 2856
= 2857 246
+ 2829 1
+ 51 246
= 2859 2860
+ 51 5
+ 2862 1
+ 51 8
= 2863 2864
all 2865
spec 23 51 2238
spec 2866 51 2867
spec 2861 51 2868
refl 2857
law 2870
subst 2858 2856 2830 2869 2871
+ 2830 1
+ 51 2859
= 2873 2874
spec 2866 2829 2867
spec 2875 51 2876
subst 2855 2857 2831 2872 2877
refl 2853
law 2879
subst 2854 2852 2831 2878 2880
+ 2831 1
+ 51 2873
= 2882 2883
spec 2866 2830 2867
spec 2884 51 2885
subst 2851 2853 2832 2881 2886
refl 2849
law 2888
subst 2850 2848 2832 2887 2889
+ 2832 1
+ 51 2882
= 2891 2892
spec 2866 2831 2867
spec 2893 51 2894
subst 2847 2849 2833 2890 2895
refl 2845
law 2897
subst 2846 2844 2833 2896 2898
+ 2833 1
+ 51 2891
= 2900 2901
spec 2866 2832 2867
spec 2902 51 2903
subst 2843 2845 2834 2899 2904
refl 2841
law 2906
subst 2842 2840 2834 2905 2907
+ 2834 1
+ 51 2900
= 2909 2910
spec 2866 2833 2867
spec 2911 51 2912
subst 2839 2841 2835 2908 2913
s 2834
= 1 2838
+ 2834 0
s 2917
= 2918 208
add0 2834
law 2920
refl 2918
law 2922
subst 2919 2917 2834 2921 2923
addS 2834 0
law 2925
subst 2839 2918 2915 2924 2926
refl 2838
law 2928
subst 2916 2838 2915 2927 2929
= 1566 208
= 1565 1
s 2833
= 1 2840
+ 2833 0
s 2935
= 2936 208
add0 2833
law 2938
refl 2936
law 2940
subst 2937 2935 2833 2939 2941
addS 2833 0
law 2943
subst 2843 2936 2933 2942 2944
refl 2840
law 2946
subst 2934 2840 2933 2945 2947
= 1565 208
= 1564 1
s 2832
= 1 2844
+ 2832 0
s 2953
= 2954 208
add0 2832
law 2956
refl 2954
law 2958
subst 2955 2953 2832 2957 2959
addS 2832 0
law 2961
subst 2847 2954 2951 2960 2962
refl 2844
law 2964
subst 2952 2844 2951 2963 2965
= 1564 208
= 1563 1
s 2831
= 1 2848
+ 2831 0
s 2971
= 2972 208
add0 2831
law 2974
refl 2972
law 2976
subst 2973 2971 2831 2975 2977
addS 2831 0
law 2979
subst 2851 2972 2969 2978 2980
refl 2848
law 2982
subst 2970 2848 2969 2981 2983
= 1563 208
= 1562 1
s 2830
= 1 2852
+ 2830 0
s 2989
= 2990 208
add0 2830
law 2992
refl 2990
law 2994
subst 2991 2989 2830 2993 2995
addS 2830 0
law 2997
subst 2855 2990 2987 2996 2998
refl 2852
law 3000
subst 2988 2852 2987 2999 3001
= 1562 208
= 1533 1
s 2829
= 1 2856
= 2856 1
+ 2829 0
s 3008
= 3009 208
add0 2829
law 3011
refl 3009
law 3013
subst 3010 3008 2829 3012 3014
addS 2829 0
law 3016
subst 3007 3009 3005 3015 3017
refl 2856
law 3019
subst 3006 2856 3005 3018 3020
= 1533 208
= 1 2829
= 2829 1
+ 51 0
s 3025
= 3026 208
add0 51
law 3028
refl 3026
law 3030
subst 3027 3025 51 3029 3031
addS 51 0
law 3033
subst 3024 3026 588 3032 3034
refl 2829
law 3036
subst 3023 2829 588 3035 3037
refl 1533
law 3039
subst 3022 588 2829 3038 3040
subst 3004 3005 2856 3021 3041
subst 3004 2856 2830 2869 3042
refl 1562
law 3044
subst 3003 1533 2830 3043 3045
subst 2986 2987 2852 3002 3046
subst 2986 2852 2831 2878 3047
refl 1563
law 3049
subst 2985 1562 2831 3048 3050
subst 2968 2969 2848 2984 3051
subst 2968 2848 2832 2887 3052
refl 1564
law 3054
subst 2967 1563 2832 3053 3055
subst 2950 2951 2844 2966 3056
subst 2950 2844 2833 2896 3057
refl 1565
law 3059
subst 2949 1564 2833 3058 3060
subst 2932 2933 2840 2948 3061
subst 2932 2840 2834 2905 3062
refl 1566
law 3064
subst 2931 1565 2834 3063 3065
subst 2837 2915 2838 2930 3066
subst 2837 2838 2835 2914 3067
subst 2836 1566 2835 3068 3065
* 2829 2831
= 3070 1
+ 2831 2831
= 3072 1
+ 2830 2831
+ 51 3074
= 3075 246
= 3074 1
+ 2829 2831
+ 51 3078
= 3079 246
spec 2861 2831 2868
refl 3079
law 3082
subst 3080 3078 2833 3081 3083
spec 2875 2831 2876
subst 3077 3079 2834 3084 3085
refl 3075
law 3087
subst 3076 3074 2834 3086 3088
spec 2884 2831 2885
subst 3073 3075 2835 3089 3090
* 51 2831
+ 3092 3092
= 3093 1
+ 2831 3092
= 3095 2882
= 3092 1
* 51 51
* 51 2830
+ 3098 3099
= 3100 1
+ 51 3099
= 3102 246
= 3099 1
* 51 2829
+ 3098 3105
= 3106 1
+ 51 3105
= 3108 246
= 3105 1
+ 3098 3098
= 3111 1
+ 51 3098
= 3113 246
spec 56 51 2238
refl 3113
law 3116
subst 3114 3098 51 3115 3117
+ 1 3098
= 3111 3119
refl 3111
law 3121
subst 3120 3098 51 3115 3122
subst 3112 3113 2829 3118 3123
* 51 246
+ 3098 55
= 3125 3126
* 51 8
+ 590 55
= 3128 3129
all 3130
spec 74 51 2238
spec 3131 51 3132
spec 3127 51 3133
subst 3110 3111 2829 3124 3134
refl 3108
law 3136
subst 3109 3105 2829 3135 3137
+ 1 3105
= 3106 3139
refl 3106
law 3141
subst 3140 3098 51 3115 3142
subst 3107 3108 2830 3138 3143
spec 3127 2829 3133
subst 3104 3106 2830 3144 3145
refl 3102
law 3147
subst 3103 3099 2830 3146 3148
+ 1 3099
= 3100 3150
refl 3100
law 3152
subst 3151 3098 51 3115 3153
subst 3101 3102 2831 3149 3154
spec 3127 2830 3133
subst 3097 3100 2831 3155 3156
refl 3095
law 3158
subst 3096 3092 2831 3157 3159
+ 1 3092
= 3093 3161
refl 3093
law 3163
subst 3162 3092 2831 3157 3164
subst 3094 3095 3072 3160 3165
* 2829 1
+ 55 55
= 3167 3168
* 2862 1
+ 55 59
= 3170 3171
all 3172
spec 80 51 2238
spec 3173 51 3174
spec 3169 2831 3175
subst 3071 3093 3072 3166 3176
subst 3071 3072 2835 3091 3177
* 2829 1562
= 3179 3167
refl 3179
law 3181
subst 3180 1562 2831 3048 3182
* 1 1562
= 2825 3184
refl 2825
law 3186
subst 3185 588 2829 3038 3187
subst 2828 3179 3070 3183 3188
subst 2828 3070 2835 3178 3189
subst 2828 2835 1566 3069 3190
mp 2826 2827 3191
intro 3192
mp 2773 2824 3193
imp 2199 89
imp 2177 3195
imp 3196 89
imp 3197 89
imp 2177 3198
mp 3197 2238 2238
intro 3200
intro 3201
mp 3199 2238 3202
intro 3203
dne 3204
mp 2199 2238 2238
intro 3206
intro 3207
mp 3196 3205 3208
intro 3209
dne 3210
mp 2199 3194 3211
mp 2746 2769 3212
mp 2735 2736 3213
spec 2733 897 3214
spec 2729 413 3215
mp 2693 3216 2238
spec 2656 1 3217
mp 697 3218 2238
mp 2552 3219 2238
mp 1232 2654 3220
intro 3221
intro 3222
gen 3223
mp 2555 2652 3224
intro 3225
mp 2558 2650 3226
intro 3227
mp 2561 2648 3228
spec 92 51 2238
mp 2544 3229 3230
= 589 413
imp 3232 89
all 3233
imp 3234 89
= 246 588
imp 3236 89
all 3237
imp 3238 89
= 589 5
imp 3240 89
all 3241
imp 3242 89
imp 3243 250
imp 3239 3244
imp 123 250
imp 326 3246
all 3247
spec 140 51 2238
spec 3248 588 3249
spec 3245 348 3250
spec 117 51 2238
mp 3239 3251 3252
+ 1566 1
= 3254 413
imp 3255 89
all 3256
imp 3257 89
= 589 1566
imp 3259 89
all 3260
imp 3261 89
= 3254 5
imp 3263 89
all 3264
imp 3265 89
imp 3266 3243
imp 3262 3267
= 589 17
imp 3269 89
all 3270
imp 3271 89
imp 123 3243
imp 3272 3273
all 3274
spec 140 588 2238
spec 3275 1566 3276
spec 3268 348 3277
+ 588 1564
= 3279 1566
spec 3260 1564 2238
= 3279 1
+ 2829 2833
spec 2861 2833 2868
+ 2829 1564
= 3285 2859
refl 3285
law 3287
subst 3286 1564 2833 3058 3288
+ 1 1564
= 3279 3290
refl 3279
law 3292
subst 3291 588 2829 3038 3293
subst 3282 3285 3283 3289 3294
subst 3282 3283 2835 3284 3295
subst 3282 2835 1566 3069 3296
mp 3280 3281 3297
intro 3298
mp 3262 3278 3299
= 184 2261
imp 3301 89
all 3302
imp 3303 89
imp 3304 2025
all 3305
all 3306
s 1042
+ 3308 1
* 2664 5
s 3310
= 3309 3311
imp 3312 89
all 3313
imp 3314 89
* 1 3311
+ 3316 1042
= 17 3317
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
imp 3315 3322
imp 3323 89
imp 3324 89
imp 3307 3325
imp 3326 89
imp 3327 89
imp 604 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
= 184 1533
imp 3337 89
all 3338
imp 3339 89
imp 3340 2025
all 3341
all 3342
s 1566
+ 3344 1
* 1562 5
s 3346
= 3345 3347
imp 3348 89
all 3349
imp 3350 89
* 1 3347
+ 3352 1566
= 17 3353
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
imp 3351 3358
imp 3359 89
imp 3360 89
imp 3343 3361
imp 3362 89
imp 3363 89
imp 604 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
+ 1533 1
= 3373 897
imp 3374 89
all 3375
imp 3376 89
= 3373 1042
imp 3378 89
all 3379
imp 3380 89
= 508 2668
imp 3382 89
all 3383
imp 3384 89
+ 2673 127
= 17 3386
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
imp 3385 3391
imp 3392 89
imp 3393 89
imp 2663 3394
imp 3395 89
imp 3396 89
imp 604 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3405 3266
imp 3372 3406
imp 3381 3407
imp 3239 3408
= 3373 1075
imp 3410 89
all 3411
imp 3412 89
= 487 3347
imp 3414 89
all 3415
imp 3416 89
+ 3352 142
= 17 3418
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
imp 3417 3423
imp 3424 89
imp 3425 89
imp 3343 3426
imp 3427 89
imp 3428 89
imp 604 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
imp 2728 123
imp 3437 3438
imp 3413 3439
imp 3239 3440
all 3441
= 3373 127
imp 3443 89
all 3444
imp 3445 89
imp 1263 2025
all 3447
all 3448
imp 3449 1298
imp 3450 89
imp 3451 89
imp 604 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 3460 123
imp 3437 3461
imp 3446 3462
imp 3239 3463
all 3464
all 3465
imp 1431 2025
all 3467
all 3468
imp 3469 1450
imp 3470 89
imp 3471 89
imp 604 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 3480 3461
imp 147 3481
imp 3239 3482
all 3483
all 3484
all 3485
spec 2075 588 2238
spec 3486 1533 3487
spec 3466 413 3488
spec 3442 1566 3489
spec 3409 348 3490
= 2829 588
spec 3237 51 2238
= 1 588
refl 588
law 3495
subst 3494 588 2829 3038 3496
mp 3492 3493 3497
intro 3498
mp 3239 3491 3499
mp 3377 3500 2238
= 508 3347
imp 3502 89
all 3503
imp 3504 89
+ 3352 127
= 17 3506
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
imp 3505 3511
imp 3512 89
imp 3513 89
imp 3343 3514
imp 3515 89
imp 3516 89
imp 604 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
* 1562 588
= 3526 1
* 2831 2829
= 3528 1
* 2830 2829
+ 3105 3530
= 3531 1
+ 2829 3530
= 3533 2859
= 3530 1
* 2829 2829
+ 3105 3536
= 3537 1
+ 2829 3536
= 3539 2859
= 3536 1
+ 2829 2829
spec 2861 2829 2868
+ 3105 3105
= 3544 1
+ 2829 3105
= 3546 2859
refl 3546
law 3548
subst 3547 3105 2829 3135 3549
= 3544 3139
refl 3544
law 3552
subst 3551 3105 2829 3135 3553
subst 3545 3546 3542 3550 3554
spec 3169 2829 3175
subst 3541 3544 3542 3555 3556
subst 3541 3542 2831 3543 3557
refl 3539
law 3559
subst 3540 3536 2831 3558 3560
+ 1 3536
= 3537 3562
refl 3537
law 3564
subst 3563 3105 2829 3135 3565
subst 3538 3539 3078 3561 3566
* 2830 1
+ 55 3167
= 3568 3569
spec 3173 2829 3174
spec 3570 2829 3571
subst 3535 3537 3078 3567 3572
subst 3535 3078 2833 3081 3573
refl 3533
law 3575
subst 3534 3530 2833 3574 3576
+ 1 3530
= 3531 3578
refl 3531
law 3580
subst 3579 3105 2829 3135 3581
subst 3532 3533 3283 3577 3582
* 2831 1
+ 55 3568
= 3584 3585
spec 3173 2830 3174
spec 3586 2829 3587
subst 3529 3531 3283 3583 3588
subst 3529 3283 2835 3284 3589
* 2831 588
= 3591 3584
refl 3591
law 3593
subst 3592 588 2829 3038 3594
* 1 588
= 3526 3596
refl 3526
law 3598
subst 3597 1562 2831 3048 3599
subst 3527 3591 3528 3595 3600
subst 3527 3528 2835 3590 3601
subst 3527 2835 1566 3069 3602
imp 1526 2025
all 3604
all 3605
+ 1563 1
= 3607 1535
imp 3608 89
all 3609
imp 3610 89
+ 1540 1562
= 17 3612
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
imp 3611 3617
imp 3618 89
imp 3619 89
imp 3606 3620
imp 3621 89
imp 3622 89
imp 604 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
= 508 1535
imp 3632 89
all 3633
imp 3634 89
+ 1540 127
= 17 3636
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 3635 3641
imp 3642 89
imp 3643 89
imp 3606 3644
imp 3645 89
imp 3646 89
imp 604 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
* 127 588
s 3656
+ 3657 1
= 3658 3347
imp 3659 89
all 3660
imp 3661 89
+ 3352 3656
= 17 3663
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
imp 3662 3668
imp 3669 89
imp 3670 89
imp 3343 3671
imp 3672 89
imp 3673 89
imp 604 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3655 3682
imp 1145 2025
all 3684
all 3685
= 3658 1154
imp 3687 89
all 3688
imp 3689 89
+ 1159 3656
= 17 3691
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
imp 3690 3696
imp 3697 89
imp 3698 89
imp 3686 3699
imp 3700 89
imp 3701 89
imp 604 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 2039 3710
all 3711
spec 1182 588 2238
spec 3712 588 3713
spec 3683 1562 3714
* 588 588
= 3716 1
= 1 1562
subst 3718 1562 2831 3048 3045
* 2829 588
= 3720 3167
refl 3720
law 3722
subst 3721 588 2829 3038 3723
= 3716 3596
refl 3716
law 3726
subst 3725 588 2829 3038 3727
subst 3717 3720 3536 3724 3728
subst 3717 3536 2831 3558 3729
subst 3717 2831 1562 3719 3730
spec 1560 588 2238
subst 3655 3716 1562 3731 3732
mp 3631 3715 3733
subst 3525 3526 1566 3603 3734
mp 3372 3501 3735
mp 3336 3736 2238
mp 3258 3300 3737
mp 3235 3253 3738
mp 2540 3231 3739
= 184 1075
imp 3741 89
all 3742
imp 3743 89
+ 383 2402
+ 51 2404
= 3745 3746
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
imp 2625 3754
imp 3755 89
imp 3756 89
imp 3744 3757
imp 3758 89
v n14
* 5 3760
s 3761
+ 3762 1
= 3763 629
imp 3764 89
all 3765
imp 3766 89
+ 634 3761
= 142 3768
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
imp 3767 3773
imp 3774 89
imp 623 3775
imp 1035 3776
all 3777
all 3778
imp 3779 1129
imp 3780 89
imp 3781 89
imp 604 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
* 2371 5
+ 17 3791
* 2371 1
+ 348 3793
= 3792 3794
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
imp 3790 3802
imp 2507 3802
imp 3804 89
imp 3803 3805
imp 3806 89
all 3807
all 3808
imp 3809 89
imp 3759 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
= 508 1042
imp 3819 89
all 3820
imp 3821 89
= 2583 2463
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
imp 2461 3830
imp 3831 89
imp 3832 89
imp 3822 3833
imp 3834 89
+ 413 2510
= 2509 3836
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
imp 2507 3844
imp 2401 3844
imp 3846 89
imp 3845 3847
imp 3848 89
all 3849
all 3850
imp 3851 89
imp 3835 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
spec 3816 5 2238
spec 3855 1 2238
= 3254 897
imp 3860 89
all 3861
imp 3862 89
= 508 1566
imp 3864 89
all 3865
imp 3866 89
= 508 5
imp 3868 89
all 3869
imp 3870 89
imp 3266 3871
imp 3867 3872
= 487 17
imp 3874 89
all 3875
imp 3876 89
= 487 5
imp 3878 89
all 3879
imp 3880 89
imp 123 3881
imp 3877 3882
all 3883
spec 140 6 2238
spec 3884 1566 3885
spec 3873 413 3886
mp 2177 2238 2238
intro 3888
intro 3889
mp 3199 2238 3890
intro 3891
dne 3892
mp 2177 3887 3893
imp 2728 3266
imp 3372 3895
imp 3413 3896
imp 3239 3897
= 3373 2305
imp 3899 89
all 3900
imp 3901 89
= 184 3760
imp 3903 89
all 3904
imp 3905 89
imp 3906 2025
all 3907
all 3908
s 2371
* 3910 5
s 3911
= 508 3912
imp 3913 89
all 3914
imp 3915 89
* 1 3912
+ 3917 127
= 17 3918
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
imp 3916 3923
imp 3924 89
imp 3925 89
imp 3909 3926
imp 3927 89
imp 3928 89
imp 604 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3937 123
imp 3437 3938
imp 3902 3939
imp 3239 3940
all 3941
spec 3466 897 3488
spec 3942 1566 3943
spec 3898 413 3944
mp 3239 3945 3499
mp 3381 3946 2238
mp 3372 3947 3735
mp 2693 3948 2238
mp 3863 3894 3949
mp 1263 2238 3950
mp 2354 2238 2238
mp 2364 3952 2238
intro 3953
mp 2367 3951 3954
intro 3955
mp 2370 2238 3956
= 127 348
+ 1141 1
= 3959 1566
imp 3960 89
all 3961
imp 3962 89
= 487 1566
imp 3964 89
all 3965
imp 3966 89
+ 348 1572
+ 897 1574
= 3968 3969
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
+ 413 1572
= 3977 2775
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
+ 488 1
= 3985 1566
imp 3986 89
all 3987
imp 3988 89
= 142 1
imp 1570 3990
imp 3989 3991
imp 3984 3992
imp 1570 119
imp 2177 3994
imp 2801 3995
all 3996
spec 2139 1566 2238
spec 3997 127 3998
spec 3993 348 3999
= 2151 3969
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
= 3968 2775
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
+ 127 1574
= 3977 4015
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
imp 2801 3984
imp 4022 4023
+ 897 1572
= 4025 4015
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
= 4025 2775
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 2801 4039
imp 4032 4040
all 4041
+ 142 1572
= 4043 4015
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
= 4043 2775
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 2801 4057
imp 4050 4058
all 4059
all 4060
spec 380 1566 2238
spec 4061 127 4062
spec 4042 1 4063
spec 4024 348 4064
+ 348 1574
= 2151 4066
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
= 2151 4015
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 2801 4080
all 4081
spec 1708 1566 2238
spec 4082 1 4083
spec 4081 127 4084
= 1574 1075
imp 4086 89
all 4087
imp 4088 89
= 1574 2305
imp 4090 89
all 4091
imp 4092 89
+ 127 2508
+ 17 2510
= 4094 4095
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
imp 4102 2801
imp 4093 4103
= 1574 2261
imp 4105 89
all 4106
imp 4107 89
+ 127 3791
+ 17 3793
= 4109 4110
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 4117 2801
imp 4108 4118
all 4119
= 1574 127
imp 4121 89
all 4122
imp 4123 89
imp 581 2801
imp 4124 4125
all 4126
all 4127
spec 586 1566 2238
spec 4128 1042 4129
spec 4120 1 4130
spec 4104 127 4131
+ 2701 1
= 4133 3912
imp 4134 89
all 4135
imp 4136 89
+ 3917 2261
= 17 4138
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
imp 4137 4143
imp 4144 89
imp 4145 89
imp 3909 4146
imp 4147 89
imp 4148 89
imp 604 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
= 3373 2261
imp 4158 89
all 4159
imp 4160 89
v n15
= 184 4162
imp 4163 89
all 4164
imp 4165 89
imp 4166 2025
all 4167
all 4168
s 2477
* 4170 5
s 4171
= 508 4172
imp 4173 89
all 4174
imp 4175 89
* 1 4172
+ 4177 127
= 17 4178
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
imp 4176 4183
imp 4184 89
imp 4185 89
imp 4169 4186
imp 4187 89
imp 4188 89
imp 604 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
= 1574 5
imp 4198 89
all 4199
imp 4200 89
imp 4197 4201
imp 3372 4202
imp 4161 4203
= 3373 2371
imp 4205 89
all 4206
imp 4207 89
v n16
= 184 4209
imp 4210 89
all 4211
imp 4212 89
imp 4213 2025
all 4214
all 4215
s 3760
* 4217 5
s 4218
= 508 4219
imp 4220 89
all 4221
imp 4222 89
* 1 4219
+ 4224 127
= 17 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
imp 4223 4230
imp 4231 89
imp 4232 89
imp 4216 4233
imp 4234 89
imp 4235 89
imp 604 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4244 1479
imp 3437 4245
imp 4208 4246
all 4247
imp 3460 1479
imp 3437 4249
imp 3446 4250
all 4251
all 4252
imp 3480 4249
imp 147 4254
all 4255
all 4256
all 4257
spec 1486 588 2238
spec 4258 1533 4259
spec 4253 1075 4260
spec 4248 1566 4261
spec 4204 1042 4262
mp 3902 4263 2238
mp 3372 4264 3735
mp 4157 4265 2238
mp 4089 4132 4266
mp 2412 4267 2238
mp 4073 4085 4268
mp 4014 4065 4269
+ 1075 1572
= 4271 3969
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
+ 1075 1574
= 2151 4279
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
+ 2305 1574
= 2794 4287
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
+ 2305 1572
= 4295 2775
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4302 2801
imp 4294 4303
spec 4061 1 4062
spec 4060 897 4305
spec 4304 348 4306
imp 1263 2493
all 4308
all 4309
imp 4310 1298
imp 4311 89
imp 4312 89
imp 604 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
= 2151 4287
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 2159 4328
imp 4321 4329
+ 2261 1574
= 2151 4331
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 2159 4338
imp 3790 4339
all 4340
* 1075 1075
+ 4342 1572
= 4343 1575
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
spec 2172 897 2238
* 897 897
+ 4352 1572
= 4353 1575
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
+ 4352 1574
= 4343 4361
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
* 2305 2305
+ 4369 1572
* 1042 1042
+ 4371 1574
= 4370 4372
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
+ 4371 1572
= 4380 2775
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
= 4370 2775
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
imp 4387 4394
imp 4379 4395
* 2261 2261
+ 4397 1572
= 4398 4015
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
= 4398 2775
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 2801 4412
imp 4405 4413
all 4414
* 348 348
spec 4061 4352 4062
spec 4415 4416 4417
spec 4396 51 4418
+ 1042 1574
= 4295 4420
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
+ 1760 1574
= 4370 4428
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4302 4435
imp 4427 4436
+ 2261 1572
= 4438 4279
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
* 2261 127
+ 4446 1572
* 1075 17
+ 4448 1574
= 4447 4449
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 2801 4456
imp 4445 4457
all 4458
+ 2371 1572
= 4460 2160
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
* 2371 127
+ 4468 1572
+ 161 1574
= 4469 4470
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 2801 4477
imp 4467 4478
all 4479
all 4480
= 3968 2160
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
+ 434 1572
= 4489 4470
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
imp 2801 4496
imp 4488 4497
all 4498
all 4499
all 4500
spec 449 1566 2238
spec 4501 897 4502
spec 4481 348 4503
spec 4459 897 4504
spec 4437 348 4505
= 4025 4279
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
+ 1042 1572
= 4514 2775
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
= 2151 4420
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4521 4528
spec 4082 348 4083
spec 4529 897 4530
= 348 897
imp 2203 4532
+ 1574 413
= 4534 1042
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
imp 3963 4539
imp 4540 89
imp 2208 4541
imp 4542 89
imp 4533 4543
imp 4544 89
= 1 1042
imp 2203 4546
= 2209 1075
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
imp 1570 4552
imp 4553 89
imp 2208 4554
imp 4555 89
imp 4547 4556
imp 4557 89
imp 4558 4328
= 1 1075
imp 320 4560
= 331 2305
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
imp 330 4566
imp 4567 89
imp 326 4568
imp 4569 89
imp 4561 4570
imp 4571 89
+ 2261 302
= 555 4573
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4572 4580
all 4581
spec 566 897 2238
spec 4582 1566 4583
spec 4559 348 4584
mp 4545 4585 2238
mp 4513 4531 4586
mp 4278 4506 4587
mp 4278 4588 4587
mp 4368 4419 4589
* 897 413
+ 4591 1572
= 4592 1575
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
imp 3989 4600
imp 4601 89
imp 4602 89
imp 3963 4603
imp 4604 89
s 897
+ 4606 1
= 4607 1566
imp 4608 89
all 4609
imp 4610 89
+ 1760 1572
= 4612 1575
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
imp 1570 4620
imp 4621 89
imp 4622 89
imp 4611 4623
imp 4624 89
= 4380 1575
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 4625 4632
spec 2201 348 2238
spec 4633 142 4634
mp 4605 4635 2238
mp 4360 4590 4636
mp 4350 4351 4637
spec 4341 5 4638
spec 4330 1 4639
mp 2401 4640 2238
mp 2159 4641 2238
mp 4286 4307 4642
mp 4278 4643 4587
mp 4007 4270 4644
mp 3976 4000 4645
+ 4416 1572
= 4647 1575
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
imp 3967 4655
imp 4656 89
imp 4657 89
imp 3967 4658
mp 3967 2238 2238
intro 4660
intro 4661
mp 4659 2238 4662
intro 4663
dne 4664
mp 3967 4646 4665
mp 4542 2238 2238
intro 4667
intro 4668
mp 4544 2238 4669
intro 4670
dne 4671
+ 51 1565
= 4673 1566
spec 2206 1565 2238
= 4673 1
= 4673 246
refl 4673
law 4678
subst 4677 1565 2834 3063 4679
subst 4676 2835 1566 3069 4680
mp 4674 4675 4681
intro 4682
mp 2208 4672 4683
mp 3963 2238 2238
intro 4685
intro 4686
mp 4540 4684 4687
intro 4688
dne 4689
mp 3963 4666 4690
mp 3958 2238 4691
mp 89 2238 4692
intro 4693
= 127 51
= 3968 1575
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
spec 3993 51 3999
spec 4024 51 4064
mp 4014 4704 4269
mp 2158 4705 2238
mp 4702 4703 4706
mp 3967 4707 4665
mp 3262 4708 3299
mp 4695 2238 4709
mp 89 2238 4710
intro 4711
mp 2159 4694 4712
intro 4713
dne 4714
intro 4715
intro 4716
mp 2414 2238 4717
= 127 142
+ 413 1574
= 3968 4720
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
spec 3993 142 3999
= 2151 4720
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
spec 4024 142 4064
mp 4014 4736 4269
= 4514 4720
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
= 2794 4279
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
= 4271 2775
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
imp 4758 2801
imp 4751 4759
spec 4060 413 4305
spec 4760 142 4761
imp 1263 2387
all 4763
all 4764
imp 4765 1298
imp 4766 89
imp 4767 89
imp 604 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 2159 4286
imp 4776 4777
imp 2507 4329
all 4779
spec 2172 413 2238
* 413 413
+ 4782 1572
= 4783 1575
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
+ 4782 1574
= 4380 4791
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
= 4353 2775
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
= 4343 2775
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4805 4812
imp 4368 4813
= 4370 4015
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
imp 2801 4394
imp 4821 4822
all 4823
spec 4061 4782 4062
spec 4824 2747 4825
spec 4814 51 4826
* 897 17
+ 4828 1574
= 4343 4829
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4758 4836
imp 4278 4837
* 2305 127
+ 4839 1572
= 4840 4428
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 2801 4847
imp 4427 4848
all 4849
= 4438 2160
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
= 4447 4470
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 2801 4864
imp 4857 4865
all 4866
all 4867
spec 4501 413 4502
spec 4868 142 4869
spec 4850 413 4870
spec 4838 142 4871
= 3977 4420
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 4039 4007
spec 4082 142 4083
spec 4880 413 4881
= 142 413
imp 2203 4883
+ 1574 348
= 4885 897
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
imp 3989 4890
imp 4891 89
imp 2208 4892
imp 4893 89
imp 4884 4894
imp 4895 89
= 1 897
imp 2203 4897
= 2209 1042
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
imp 1570 4903
imp 4904 89
imp 2208 4905
imp 4906 89
imp 4898 4907
imp 4908 89
imp 4909 4286
imp 320 4546
= 331 1075
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
imp 330 4916
imp 4917 89
imp 326 4918
imp 4919 89
imp 4911 4920
imp 4921 89
+ 2305 302
= 555 4923
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 4922 4930
all 4931
spec 566 413 2238
spec 4932 1566 4933
spec 4910 142 4934
mp 4896 4935 2238
mp 4879 4882 4936
mp 4744 4872 4937
mp 4744 4938 4937
mp 4798 4827 4939
* 413 897
+ 4941 1572
= 4942 1575
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
imp 3963 4950
imp 4951 89
imp 4952 89
imp 3989 4953
imp 4954 89
+ 4828 1572
= 4956 1575
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
imp 1570 4964
imp 4965 89
imp 4966 89
imp 3963 4967
imp 4968 89
imp 4969 4360
spec 2201 142 2238
spec 4970 348 4971
mp 4955 4972 2238
mp 4790 4940 4973
mp 4632 4781 4974
spec 4780 5 4975
spec 4778 1 4976
mp 2291 4977 2238
mp 2159 4978 2238
mp 4528 4762 4979
mp 4744 4980 4937
mp 4735 4737 4981
mp 4727 4728 4982
mp 3967 4983 4665
mp 4893 2238 2238
intro 4985
intro 4986
mp 4895 2238 4987
intro 4988
dne 4989
mp 2208 4990 4683
mp 3989 2238 2238
intro 4992
intro 4993
mp 4891 4991 4994
intro 4995
dne 4996
mp 3989 4984 4997
mp 4719 2238 4998
mp 89 2238 4999
intro 5000
mp 2159 5001 4712
intro 5002
dne 5003
intro 5004
intro 5005
mp 2415 4718 5006
intro 5007
gen 5008
gen 5009
mp 2420 3957 5010
intro 5011
mp 2423 3859 5012
intro 5013
mp 3857 3858 5014
intro 5015
intro 5016
mp 2364 2238 2238
intro 5018
intro 5019
mp 2366 2238 5020
intro 5021
dne 5022
mp 2364 5017 5023
intro 5024
intro 3952
intro 5026
mp 2366 2238 5027
intro 5028
dne 5029
mp 2354 5025 5030
intro 5031
mp 2367 5032 2238
mp 3818 2238 5033
intro 5034
gen 5035
mp 2536 3740 5036
intro 5037
dne 5038
intro 5039
mp 1592 2238 2238
intro 5041
intro 5042
mp 1594 2238 5043
intro 5044
dne 5045
mp 1592 5040 5046
intro 5047
mp 1590 2238 2238
intro 5049
intro 5050
mp 1594 2238 5051
intro 5052
dne 5053
mp 1590 5048 5054
intro 5055
mp 1595 2238 2238
intro 5057
intro 5058
mp 1597 2238 5059
intro 5060
dne 5061
mp 1595 5056 5062
intro 5063
mp 1589 2238 2238
intro 5065
intro 5066
mp 1597 2238 5067
intro 5068
dne 5069
mp 1589 5064 5070
intro 5071
mp 1598 2238 2238
intro 5073
intro 5074
mp 1600 2238 5075
intro 5076
dne 5077
mp 1598 5072 5078
intro 5079
mp 1588 2238 2238
intro 5081
intro 5082
mp 1600 2238 5083
intro 5084
dne 5085
mp 1588 5080 5086
intro 5087
mp 1601 5088 2238
mp 2535 2238 5089
intro 5090
gen 5091
mp 1603 2457 5092
intro 5093
dne 5094
intro 5095
mp 2188 2238 2238
intro 5097
intro 5098
mp 2190 2238 5099
intro 5100
dne 5101
mp 1570 2238 2238
intro 5103
intro 5104
mp 2187 5102 5105
intro 5106
dne 5107
mp 1570 2238 5108
mp 2190 2238 3890
intro 5110
dne 5111
mp 2177 2238 5112
* 1 17
= 70 5114
spec 66 5 2238
spec 5115 1 5116
mp 2185 2238 2238
intro 5118
intro 5119
mp 2187 5102 5120
intro 5121
dne 5122
subst 2158 59 64 5117 5123
mp 2437 5113 5124
intro 5125
mp 2440 5109 5126
intro 5127
mp 2443 5096 5128
intro 5129
+ 1574 17
= 5131 142
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
imp 2177 5136
= 5 127
imp 2203 5138
imp 5137 89
imp 2208 5140
imp 5141 89
imp 5139 5142
mp 5141 2238 2238
intro 5144
intro 5145
mp 5143 2238 5146
intro 5147
dne 5148
mp 2208 5149 4683
mp 5137 5150 3890
intro 5151
dne 5152
mp 2177 2238 5153
mp 2217 2238 2238
intro 5155
intro 5156
mp 2219 2238 5157
intro 5158
dne 5159
mp 2208 5160 4683
mp 2215 5161 5105
intro 5162
dne 5163
mp 1570 2238 5164
* 348 142
+ 5166 1572
= 5167 1575
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
+ 5166 1574
= 2178 5175
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
+ 513 1572
* 413 348
+ 5184 1574
= 5183 5185
imp 5186 89
all 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
+ 5184 1572
= 5193 2775
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
= 5183 2775
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
all 5205
imp 5206 89
imp 5200 5207
imp 5192 5208
= 5167 4015
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
= 5167 2775
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 2801 5223
imp 5216 5224
all 5225
spec 4061 59 4062
spec 5226 383 5227
spec 5209 51 5228
= 2794 4066
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
= 4043 4720
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
+ 1834 1574
= 5183 5244
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 2801 5251
imp 5243 5252
= 4489 4829
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
imp 2801 5260
imp 3976 5261
all 5262
= 3977 2160
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
+ 1791 1572
= 5271 4470
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
imp 2801 5278
imp 5270 5279
all 5280
all 5281
spec 4501 5 4502
spec 5282 127 5283
spec 5263 1 5284
spec 5253 17 5285
imp 5143 89
= 1 142
imp 2203 5288
= 2209 348
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
imp 1570 5294
imp 5295 89
imp 2208 5296
imp 5297 89
imp 5289 5298
imp 5299 89
imp 5300 4735
= 1 348
imp 320 5302
= 331 413
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
imp 330 5308
imp 5309 89
imp 326 5310
imp 5311 89
imp 5303 5312
imp 5313 89
+ 897 302
= 555 5315
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5314 5322
all 5323
spec 566 127 2238
spec 5324 1566 5325
spec 5301 5 5326
mp 5287 5327 2238
mp 5236 5286 5328
imp 2203 296
= 2209 142
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
imp 1570 5335
imp 5336 89
imp 2208 5337
imp 5338 89
imp 5330 5339
imp 5340 89
imp 5341 4073
imp 320 5288
= 331 348
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
imp 330 5348
imp 5349 89
imp 326 5350
imp 5351 89
imp 5343 5352
imp 5353 89
+ 413 302
= 555 5355
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
imp 5354 5362
all 5363
spec 566 17 2238
spec 5364 1566 5365
spec 5342 1 5366
mp 2220 5367 2238
mp 2167 5329 5368
mp 5182 5229 5369
+ 5166 414
+ 51 416
= 5371 5372
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
= 1574 348
imp 5380 89
all 5381
imp 5382 89
= 1574 413
imp 5384 89
all 5385
imp 5386 89
+ 5184 1772
+ 17 2246
= 5388 5389
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 5396 5200
imp 5387 5397
= 1574 897
imp 5399 89
all 5400
imp 5401 89
+ 127 2355
+ 17 1762
= 5403 5404
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 5411 2801
imp 5402 5412
all 5413
spec 4128 142 4129
spec 5414 383 5415
spec 5398 51 5416
= 184 2305
imp 5418 89
all 5419
imp 5420 89
imp 5421 2025
all 5422
all 5423
* 3308 5
s 5425
= 4607 5426
imp 5427 89
all 5428
imp 5429 89
* 1 5426
+ 5431 897
= 17 5432
imp 5433 89
all 5434
imp 5435 89
imp 5436 89
imp 5430 5437
imp 5438 89
imp 5439 89
imp 5424 5440
imp 5441 89
imp 5442 89
imp 604 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
= 3373 413
imp 5452 89
all 5453
imp 5454 89
= 508 3311
imp 5456 89
all 5457
imp 5458 89
+ 3316 127
= 17 5460
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
imp 5459 5465
imp 5466 89
imp 5467 89
imp 3307 5468
imp 5469 89
imp 5470 89
imp 604 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 5479 4201
imp 3372 5480
imp 3377 5481
imp 3405 1479
imp 3437 5483
imp 3381 5484
all 5485
spec 4253 348 4260
spec 5486 1566 5487
spec 5482 142 5488
mp 5455 5489 2238
mp 3372 5490 3735
mp 5451 5491 2238
mp 5383 5417 5492
imp 5379 89
imp 512 5494
= 487 348
imp 5496 89
all 5497
imp 5498 89
imp 5495 89
imp 5500 89
imp 5499 5501
mp 5500 2238 2238
intro 5503
intro 5504
mp 5502 2238 5505
intro 5506
dne 5507
mp 5379 2238 2238
intro 5509
intro 5510
mp 5495 5508 5511
intro 5512
dne 5513
mp 5379 5493 5514
mp 5174 5370 5515
mp 2185 5165 5516
intro 5517
mp 2188 5154 5518
intro 5519
mp 2191 5130 5520
mp 2429 2238 5521
intro 5522
gen 5523
mp 2222 2240 5524
intro 5525
dne 5526
mp 2350 2238 5527
intro 5528
gen 5529
mp 2222 2240 5530
intro 5531
dne 5532
intro 5533
intro 5534
intro 5535
gen 5536
gen 5537
gen 5538
gen 5539
intro 5540
imp 320 89
= 5 51
imp 5543 89
= 5 588
imp 5545 89
= 3373 17
imp 5547 89
all 5548
imp 5549 89
= 5 1533
imp 5551 89
+ 1562 1
= 5553 17
imp 5554 89
all 5555
imp 5556 89
= 5 1562
imp 5558 89
= 3607 17
imp 5560 89
all 5561
imp 5562 89
= 5 1563
imp 5564 89
+ 1564 1
= 5566 17
imp 5567 89
all 5568
imp 5569 89
= 5 1564
imp 5571 89
+ 1565 1
= 5573 17
imp 5574 89
all 5575
imp 5576 89
= 5 1565
imp 5578 89
= 3254 17
imp 5580 89
all 5581
imp 5582 89
= 184 17
imp 5584 89
all 5585
imp 5586 89
spec 196 5 2238
spec 3873 5 3886
mp 2177 5589 2238
mp 5583 5590 2238
mp 5587 5588 5591
intro 5592
dne 5593
intro 5594
= 1565 5
imp 5596 89
= 5573 5
imp 5598 89
all 5599
imp 5600 89
imp 2932 89
imp 5602 3266
imp 5601 5603
spec 225 1565 2238
spec 5604 5 5605
mp 5577 5606 2238
= 1 1565
subst 5608 1565 5 2238 3060
mp 5578 2238 5609
intro 5610
mp 5597 5607 5611
mp 5583 5595 5612
mp 2199 2238 5613
intro 5614
refl 5
law 5616
subst 321 5 1565 2238 5617
* 1565 1565
* 1566 0
+ 5619 5620
= 5621 1575
imp 5622 89
all 5623
imp 5624 89
+ 5619 1572
= 5626 1575
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
spec 5631 0 2238
* 1566 1564
+ 51 5633
= 5621 5634
spec 5623 1564 2238
= 5621 1
+ 51 2835
+ 51 5638
+ 51 5639
+ 51 5640
+ 51 5641
+ 51 5642
+ 51 5643
+ 51 5644
+ 51 5645
+ 51 5646
+ 51 5647
+ 51 5648
+ 51 5649
+ 51 5650
+ 51 5651
+ 51 5652
+ 51 5653
+ 51 5654
+ 51 5655
+ 51 5656
+ 51 5657
+ 51 5658
+ 51 5659
+ 51 5660
+ 51 5661
+ 51 5662
+ 51 5663
+ 51 5664
+ 51 5665
+ 51 5666
+ 51 5667
+ 51 5668
+ 51 5669
+ 51 5670
+ 51 5671
+ 51 5672
+ 51 5673
+ 51 5674
+ 51 5675
+ 51 5676
+ 51 5677
= 1 5634
= 5634 246
= 5633 1
* 2835 2833
= 5682 1
+ 2833 5671
= 5684 1
+ 2832 5671
+ 51 5686
= 5687 246
= 5686 1
+ 2831 5671
+ 51 5690
= 5691 246
= 5690 1
+ 2830 5671
+ 51 5694
= 5695 246
= 5694 1
+ 2829 5671
+ 51 5698
= 5699 246
spec 2861 5671 2868
refl 5699
law 5702
subst 5700 5698 5673 5701 5703
spec 2875 5671 2876
subst 5697 5699 5674 5704 5705
refl 5695
law 5707
subst 5696 5694 5674 5706 5708
spec 2884 5671 2885
subst 5693 5695 5675 5709 5710
refl 5691
law 5712
subst 5692 5690 5675 5711 5713
spec 2893 5671 2894
subst 5689 5691 5676 5714 5715
refl 5687
law 5717
subst 5688 5686 5676 5716 5718
spec 2902 5671 2903
subst 5685 5687 5677 5719 5720
* 51 2833
* 2834 2833
+ 5722 5723
= 5724 1
+ 2833 5723
= 5726 2900
= 5723 1
+ 2833 5665
= 5729 1
+ 2832 5665
+ 51 5731
= 5732 246
= 5731 1
+ 2831 5665
+ 51 5735
= 5736 246
= 5735 1
+ 2830 5665
+ 51 5739
= 5740 246
= 5739 1
+ 2829 5665
+ 51 5743
= 5744 246
spec 2861 5665 2868
refl 5744
law 5747
subst 5745 5743 5667 5746 5748
spec 2875 5665 2876
subst 5742 5744 5668 5749 5750
refl 5740
law 5752
subst 5741 5739 5668 5751 5753
spec 2884 5665 2885
subst 5738 5740 5669 5754 5755
refl 5736
law 5757
subst 5737 5735 5669 5756 5758
spec 2893 5665 2894
subst 5734 5736 5670 5759 5760
refl 5732
law 5762
subst 5733 5731 5670 5761 5763
spec 2902 5665 2903
subst 5730 5732 5671 5764 5765
* 2833 2833
+ 5722 5767
= 5768 1
+ 2833 5767
= 5770 2900
= 5767 1
+ 2833 5659
= 5773 1
+ 2832 5659
+ 51 5775
= 5776 246
= 5775 1
+ 2831 5659
+ 51 5779
= 5780 246
= 5779 1
+ 2830 5659
+ 51 5783
= 5784 246
= 5783 1
+ 2829 5659
+ 51 5787
= 5788 246
spec 2861 5659 2868
refl 5788
law 5791
subst 5789 5787 5661 5790 5792
spec 2875 5659 2876
subst 5786 5788 5662 5793 5794
refl 5784
law 5796
subst 5785 5783 5662 5795 5797
spec 2884 5659 2885
subst 5782 5784 5663 5798 5799
refl 5780
law 5801
subst 5781 5779 5663 5800 5802
spec 2893 5659 2894
subst 5778 5780 5664 5803 5804
refl 5776
law 5806
subst 5777 5775 5664 5805 5807
spec 2902 5659 2903
subst 5774 5776 5665 5808 5809
* 2832 2833
+ 5722 5811
= 5812 1
+ 2833 5811
= 5814 2900
= 5811 1
+ 2833 5653
= 5817 1
+ 2832 5653
+ 51 5819
= 5820 246
= 5819 1
+ 2831 5653
+ 51 5823
= 5824 246
= 5823 1
+ 2830 5653
+ 51 5827
= 5828 246
= 5827 1
+ 2829 5653
+ 51 5831
= 5832 246
spec 2861 5653 2868
refl 5832
law 5835
subst 5833 5831 5655 5834 5836
spec 2875 5653 2876
subst 5830 5832 5656 5837 5838
refl 5828
law 5840
subst 5829 5827 5656 5839 5841
spec 2884 5653 2885
subst 5826 5828 5657 5842 5843
refl 5824
law 5845
subst 5825 5823 5657 5844 5846
spec 2893 5653 2894
subst 5822 5824 5658 5847 5848
refl 5820
law 5850
subst 5821 5819 5658 5849 5851
spec 2902 5653 2903
subst 5818 5820 5659 5852 5853
* 2831 2833
+ 5722 5855
= 5856 1
+ 2833 5855
= 5858 2900
= 5855 1
+ 2833 5647
= 5861 1
+ 2832 5647
+ 51 5863
= 5864 246
= 5863 1
+ 2831 5647
+ 51 5867
= 5868 246
= 5867 1
+ 2830 5647
+ 51 5871
= 5872 246
= 5871 1
+ 2829 5647
+ 51 5875
= 5876 246
spec 2861 5647 2868
refl 5876
law 5879
subst 5877 5875 5649 5878 5880
spec 2875 5647 2876
subst 5874 5876 5650 5881 5882
refl 5872
law 5884
subst 5873 5871 5650 5883 5885
spec 2884 5647 2885
subst 5870 5872 5651 5886 5887
refl 5868
law 5889
subst 5869 5867 5651 5888 5890
spec 2893 5647 2894
subst 5866 5868 5652 5891 5892
refl 5864
law 5894
subst 5865 5863 5652 5893 5895
spec 2902 5647 2903
subst 5862 5864 5653 5896 5897
* 2830 2833
+ 5722 5899
= 5900 1
+ 2833 5899
= 5902 2900
= 5899 1
+ 2833 5641
= 5905 1
+ 2832 5641
+ 51 5907
= 5908 246
= 5907 1
+ 2831 5641
+ 51 5911
= 5912 246
= 5911 1
+ 2830 5641
+ 51 5915
= 5916 246
= 5915 1
+ 2829 5641
+ 51 5919
= 5920 246
spec 2861 5641 2868
refl 5920
law 5923
subst 5921 5919 5643 5922 5924
spec 2875 5641 2876
subst 5918 5920 5644 5925 5926
refl 5916
law 5928
subst 5917 5915 5644 5927 5929
spec 2884 5641 2885
subst 5914 5916 5645 5930 5931
refl 5912
law 5933
subst 5913 5911 5645 5932 5934
spec 2893 5641 2894
subst 5910 5912 5646 5935 5936
refl 5908
law 5938
subst 5909 5907 5646 5937 5939
spec 2902 5641 2903
subst 5906 5908 5647 5940 5941
* 2829 2833
+ 5722 5943
= 5944 1
+ 2833 5943
= 5946 2900
= 5943 1
+ 2833 2833
= 5949 1
+ 2832 2833
+ 51 5951
= 5952 246
= 5951 1
+ 2831 2833
+ 51 5955
= 5956 246
= 5955 1
+ 2830 2833
+ 51 5959
= 5960 246
= 5959 1
+ 51 3283
= 5963 246
refl 5963
law 5965
subst 5964 3283 2835 3284 5966
spec 2875 2833 2876
subst 5962 5963 5638 5967 5968
refl 5960
law 5970
subst 5961 5959 5638 5969 5971
spec 2884 2833 2885
subst 5958 5960 5639 5972 5973
refl 5956
law 5975
subst 5957 5955 5639 5974 5976
spec 2893 2833 2894
subst 5954 5956 5640 5977 5978
refl 5952
law 5980
subst 5953 5951 5640 5979 5981
spec 2902 2833 2903
subst 5950 5952 5641 5982 5983
+ 5722 5722
= 5985 1
+ 2833 5722
= 5987 2900
= 5722 1
* 51 2832
+ 3098 5990
= 5991 1
+ 51 5990
= 5993 246
= 5990 1
+ 3098 3092
= 5996 1
+ 51 3092
= 5998 246
refl 5998
law 6000
subst 5999 3092 2831 3157 6001
= 5996 3161
refl 5996
law 6004
subst 6003 3098 51 3115 6005
subst 5997 5998 2832 6002 6006
spec 3127 2831 3133
subst 5995 5996 2832 6007 6008
refl 5993
law 6010
subst 5994 5990 2832 6009 6011
+ 1 5990
= 5991 6013
refl 5991
law 6015
subst 6014 3098 51 3115 6016
subst 5992 5993 2833 6012 6017
spec 3127 2832 3133
subst 5989 5991 2833 6018 6019
refl 5987
law 6021
subst 5988 5722 2833 6020 6022
+ 1 5722
= 5985 6024
refl 5985
law 6026
subst 6025 5722 2833 6020 6027
subst 5986 5987 5949 6023 6028
spec 3169 2833 3175
subst 5948 5985 5949 6029 6030
subst 5948 5949 5641 5984 6031
refl 5946
law 6033
subst 5947 5943 5641 6032 6034
+ 1 5943
= 5944 6036
refl 5944
law 6038
subst 6037 5722 2833 6020 6039
subst 5945 5946 5905 6035 6040
spec 3570 2833 3571
subst 5904 5944 5905 6041 6042
subst 5904 5905 5647 5942 6043
refl 5902
law 6045
subst 5903 5899 5647 6044 6046
+ 1 5899
= 5900 6048
refl 5900
law 6050
subst 6049 5722 2833 6020 6051
subst 5901 5902 5861 6047 6052
spec 3586 2833 3587
subst 5860 5900 5861 6053 6054
subst 5860 5861 5653 5898 6055
refl 5858
law 6057
subst 5859 5855 5653 6056 6058
+ 1 5855
= 5856 6060
refl 5856
law 6062
subst 6061 5722 2833 6020 6063
subst 5857 5858 5817 6059 6064
* 2832 1
+ 55 3584
= 6066 6067
spec 3173 2831 3174
spec 6068 2833 6069
subst 5816 5856 5817 6065 6070
subst 5816 5817 5659 5854 6071
refl 5814
law 6073
subst 5815 5811 5659 6072 6074
+ 1 5811
= 5812 6076
refl 5812
law 6078
subst 6077 5722 2833 6020 6079
subst 5813 5814 5773 6075 6080
* 2833 1
+ 55 6066
= 6082 6083
spec 3173 2832 3174
spec 6084 2833 6085
subst 5772 5812 5773 6081 6086
subst 5772 5773 5665 5810 6087
refl 5770
law 6089
subst 5771 5767 5665 6088 6090
+ 1 5767
= 5768 6092
refl 5768
law 6094
subst 6093 5722 2833 6020 6095
subst 5769 5770 5729 6091 6096
* 2834 1
+ 55 6082
= 6098 6099
spec 3173 2833 3174
spec 6100 2833 6101
subst 5728 5768 5729 6097 6102
subst 5728 5729 5671 5766 6103
refl 5726
law 6105
subst 5727 5723 5671 6104 6106
+ 1 5723
= 5724 6108
refl 5724
law 6110
subst 6109 5722 2833 6020 6111
subst 5725 5726 5684 6107 6112
* 2835 1
+ 55 6098
= 6114 6115
spec 3173 2834 3174
spec 6116 2833 6117
subst 5683 5724 5684 6113 6118
subst 5683 5684 5677 5721 6119
* 2835 1564
= 6121 6114
refl 6121
law 6123
subst 6122 1564 2833 3058 6124
* 1 1564
= 5633 6126
refl 5633
law 6128
subst 6127 1566 2835 3068 6129
subst 5681 6121 5682 6125 6130
subst 5681 5682 5677 6120 6131
refl 5634
law 6133
subst 5680 5633 5677 6132 6134
subst 5679 5634 5678 6135 6134
+ 5678 0
add0 5678
law 6138
+ 5678 5620
+ 5678 1
= 6140 6141
= 5620 1
* 2835 0
mul0 2835
law 6145
* 1 0
= 5620 6147
refl 5620
law 6149
subst 6148 1566 2835 3068 6150
subst 6143 6144 0 6146 6151
refl 6140
law 6153
subst 6142 5620 0 6152 6154
+ 1 5620
= 5621 6156
= 5619 1
* 2834 2834
= 6159 1
+ 2834 5671
= 6161 1
+ 51 5684
= 6163 246
refl 6163
law 6165
subst 6164 5684 5677 5721 6166
spec 2911 5671 2912
subst 6162 6163 5678 6167 6168
* 51 2834
* 2833 2834
+ 6170 6171
= 6172 1
+ 2834 6171
= 6174 2909
= 6171 1
+ 2834 5664
= 6177 1
+ 2833 5664
+ 51 6179
= 6180 246
= 6179 1
+ 2832 5664
+ 51 6183
= 6184 246
= 6183 1
+ 2831 5664
+ 51 6187
= 6188 246
= 6187 1
+ 2830 5664
+ 51 6191
= 6192 246
= 6191 1
+ 2829 5664
+ 51 6195
= 6196 246
spec 2861 5664 2868
refl 6196
law 6199
subst 6197 6195 5666 6198 6200
spec 2875 5664 2876
subst 6194 6196 5667 6201 6202
refl 6192
law 6204
subst 6193 6191 5667 6203 6205
spec 2884 5664 2885
subst 6190 6192 5668 6206 6207
refl 6188
law 6209
subst 6189 6187 5668 6208 6210
spec 2893 5664 2894
subst 6186 6188 5669 6211 6212
refl 6184
law 6214
subst 6185 6183 5669 6213 6215
spec 2902 5664 2903
subst 6182 6184 5670 6216 6217
refl 6180
law 6219
subst 6181 6179 5670 6218 6220
spec 2911 5664 2912
subst 6178 6180 5671 6221 6222
* 2832 2834
+ 6170 6224
= 6225 1
+ 2834 6224
= 6227 2909
= 6224 1
+ 2834 5657
= 6230 1
+ 2833 5657
+ 51 6232
= 6233 246
= 6232 1
+ 2832 5657
+ 51 6236
= 6237 246
= 6236 1
+ 2831 5657
+ 51 6240
= 6241 246
= 6240 1
+ 2830 5657
+ 51 6244
= 6245 246
= 6244 1
+ 2829 5657
+ 51 6248
= 6249 246
spec 2861 5657 2868
refl 6249
law 6252
subst 6250 6248 5659 6251 6253
spec 2875 5657 2876
subst 6247 6249 5660 6254 6255
refl 6245
law 6257
subst 6246 6244 5660 6256 6258
spec 2884 5657 2885
subst 6243 6245 5661 6259 6260
refl 6241
law 6262
subst 6242 6240 5661 6261 6263
spec 2893 5657 2894
subst 6239 6241 5662 6264 6265
refl 6237
law 6267
subst 6238 6236 5662 6266 6268
spec 2902 5657 2903
subst 6235 6237 5663 6269 6270
refl 6233
law 6272
subst 6234 6232 5663 6271 6273
spec 2911 5657 2912
subst 6231 6233 5664 6274 6275
* 2831 2834
+ 6170 6277
= 6278 1
+ 2834 6277
= 6280 2909
= 6277 1
+ 2834 5650
= 6283 1
+ 2833 5650
+ 51 6285
= 6286 246
= 6285 1
+ 2832 5650
+ 51 6289
= 6290 246
= 6289 1
+ 2831 5650
+ 51 6293
= 6294 246
= 6293 1
+ 2830 5650
+ 51 6297
= 6298 246
= 6297 1
+ 2829 5650
+ 51 6301
= 6302 246
spec 2861 5650 2868
refl 6302
law 6305
subst 6303 6301 5652 6304 6306
spec 2875 5650 2876
subst 6300 6302 5653 6307 6308
refl 6298
law 6310
subst 6299 6297 5653 6309 6311
spec 2884 5650 2885
subst 6296 6298 5654 6312 6313
refl 6294
law 6315
subst 6295 6293 5654 6314 6316
spec 2893 5650 2894
subst 6292 6294 5655 6317 6318
refl 6290
law 6320
subst 6291 6289 5655 6319 6321
spec 2902 5650 2903
subst 6288 6290 5656 6322 6323
refl 6286
law 6325
subst 6287 6285 5656 6324 6326
spec 2911 5650 2912
subst 6284 6286 5657 6327 6328
* 2830 2834
+ 6170 6330
= 6331 1
+ 2834 6330
= 6333 2909
= 6330 1
+ 2834 5643
= 6336 1
+ 2833 5643
+ 51 6338
= 6339 246
= 6338 1
+ 2832 5643
+ 51 6342
= 6343 246
= 6342 1
+ 2831 5643
+ 51 6346
= 6347 246
= 6346 1
+ 2830 5643
+ 51 6350
= 6351 246
= 6350 1
+ 2829 5643
+ 51 6354
= 6355 246
spec 2861 5643 2868
refl 6355
law 6358
subst 6356 6354 5645 6357 6359
spec 2875 5643 2876
subst 6353 6355 5646 6360 6361
refl 6351
law 6363
subst 6352 6350 5646 6362 6364
spec 2884 5643 2885
subst 6349 6351 5647 6365 6366
refl 6347
law 6368
subst 6348 6346 5647 6367 6369
spec 2893 5643 2894
subst 6345 6347 5648 6370 6371
refl 6343
law 6373
subst 6344 6342 5648 6372 6374
spec 2902 5643 2903
subst 6341 6343 5649 6375 6376
refl 6339
law 6378
subst 6340 6338 5649 6377 6379
spec 2911 5643 2912
subst 6337 6339 5650 6380 6381
* 2829 2834
+ 6170 6383
= 6384 1
+ 2834 6383
= 6386 2909
= 6383 1
+ 2834 2834
= 6389 1
+ 2833 2834
+ 51 6391
= 6392 246
= 6391 1
+ 2832 2834
+ 51 6395
= 6396 246
= 6395 1
+ 2831 2834
+ 51 6399
= 6400 246
= 6399 1
+ 2830 2834
+ 51 6403
= 6404 246
= 6403 1
+ 2829 2834
+ 51 6407
= 6408 246
spec 2861 2834 2868
refl 6408
law 6411
subst 6409 6407 5638 6410 6412
spec 2875 2834 2876
subst 6406 6408 5639 6413 6414
refl 6404
law 6416
subst 6405 6403 5639 6415 6417
spec 2884 2834 2885
subst 6402 6404 5640 6418 6419
refl 6400
law 6421
subst 6401 6399 5640 6420 6422
spec 2893 2834 2894
subst 6398 6400 5641 6423 6424
refl 6396
law 6426
subst 6397 6395 5641 6425 6427
spec 2902 2834 2903
subst 6394 6396 5642 6428 6429
refl 6392
law 6431
subst 6393 6391 5642 6430 6432
spec 2911 2834 2912
subst 6390 6392 5643 6433 6434
+ 6170 6170
= 6436 1
+ 2834 6170
= 6438 2909
= 6170 1
+ 3098 5722
= 6441 1
+ 51 5722
= 6443 246
refl 6443
law 6445
subst 6444 5722 2833 6020 6446
= 6441 6024
refl 6441
law 6449
subst 6448 3098 51 3115 6450
subst 6442 6443 2834 6447 6451
spec 3127 2833 3133
subst 6440 6441 2834 6452 6453
refl 6438
law 6455
subst 6439 6170 2834 6454 6456
+ 1 6170
= 6436 6458
refl 6436
law 6460
subst 6459 6170 2834 6454 6461
subst 6437 6438 6389 6457 6462
spec 3169 2834 3175
subst 6388 6436 6389 6463 6464
subst 6388 6389 5643 6435 6465
refl 6386
law 6467
subst 6387 6383 5643 6466 6468
+ 1 6383
= 6384 6470
refl 6384
law 6472
subst 6471 6170 2834 6454 6473
subst 6385 6386 6336 6469 6474
spec 3570 2834 3571
subst 6335 6384 6336 6475 6476
subst 6335 6336 5650 6382 6477
refl 6333
law 6479
subst 6334 6330 5650 6478 6480
+ 1 6330
= 6331 6482
refl 6331
law 6484
subst 6483 6170 2834 6454 6485
subst 6332 6333 6283 6481 6486
spec 3586 2834 3587
subst 6282 6331 6283 6487 6488
subst 6282 6283 5657 6329 6489
refl 6280
law 6491
subst 6281 6277 5657 6490 6492
+ 1 6277
= 6278 6494
refl 6278
law 6496
subst 6495 6170 2834 6454 6497
subst 6279 6280 6230 6493 6498
spec 6068 2834 6069
subst 6229 6278 6230 6499 6500
subst 6229 6230 5664 6276 6501
refl 6227
law 6503
subst 6228 6224 5664 6502 6504
+ 1 6224
= 6225 6506
refl 6225
law 6508
subst 6507 6170 2834 6454 6509
subst 6226 6227 6177 6505 6510
spec 6084 2834 6085
subst 6176 6225 6177 6511 6512
subst 6176 6177 5671 6223 6513
refl 6174
law 6515
subst 6175 6171 5671 6514 6516
+ 1 6171
= 6172 6518
refl 6172
law 6520
subst 6519 6170 2834 6454 6521
subst 6173 6174 6161 6517 6522
spec 6100 2834 6101
subst 6160 6172 6161 6523 6524
subst 6160 6161 5678 6169 6525
* 2834 1565
= 6527 6098
refl 6527
law 6529
subst 6528 1565 2834 3063 6530
* 1 1565
= 5619 6532
refl 5619
law 6534
subst 6533 1565 2834 3063 6535
subst 6158 6527 6159 6531 6536
subst 6158 6159 5678 6526 6537
refl 5621
law 6539
subst 6157 5619 5678 6538 6540
subst 5637 6140 6137 6155 6541
subst 5637 6137 5678 6139 6542
subst 5637 5678 5634 6136 6543
mp 5635 5636 6544
intro 6545
mp 5625 5632 6546
intro 6547
subst 1582 1565 5 5618 6548
mp 2199 2238 6549
intro 6550
mp 5579 5615 6551
intro 6552
dne 6553
intro 6554
= 1564 5
imp 6556 89
= 5566 5
imp 6558 89
all 6559
imp 6560 89
imp 2950 89
imp 6562 5601
imp 6561 6563
spec 225 1564 2238
spec 6564 5 6565
mp 5570 6566 2238
= 1 1564
subst 6568 1564 5 2238 3055
mp 5571 2238 6569
intro 6570
mp 6557 6567 6571
mp 5577 6555 6572
mp 2199 2238 6573
intro 6574
= 0 51
= 246 51
imp 6577 89
all 6578
imp 6579 89
= 0 1
imp 6581 89
imp 250 6582
spec 204 0 2238
spec 6583 51 6584
= 3025 51
spec 6578 0 2238
mp 6586 6587 3029
intro 6588
mp 6580 6585 6589
= 589 588
imp 6591 89
all 6592
imp 6593 89
+ 0 1495
= 6595 2739
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
= 6595 2784
imp 6603 89
all 6604
imp 6605 89
imp 6606 89
all 6607
imp 6608 89
= 7 588
imp 6610 89
all 6611
imp 6612 89
imp 6613 6581
imp 3239 6614
imp 6609 6615
imp 6613 119
imp 1526 6617
imp 2809 6618
all 6619
spec 2139 588 2238
spec 6620 0 6621
spec 6616 51 6622
* 1564 17
+ 6624 1495
= 6625 2739
imp 6626 89
all 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
+ 6624 2738
= 6595 6633
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
* 1564 127
+ 6641 2738
= 6595 6642
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
+ 6641 1495
= 6650 2784
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 6609
imp 6649 6658
+ 127 2738
= 6595 6660
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
all 6665
imp 6666 89
imp 2809 6609
imp 6667 6668
all 6669
* 1564 1
+ 142 1495
= 6672 6660
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
all 6677
imp 6678 89
= 6672 2784
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
imp 2809 6686
imp 6679 6687
all 6688
all 6689
spec 380 588 2238
spec 6690 0 6691
spec 6670 6671 6692
spec 6659 51 6693
+ 0 2738
= 6625 6695
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
+ 17 1495
= 6703 6642
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
imp 6657 6710
= 6703 6660
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
all 6716
imp 6717 89
imp 2809 6718
all 6719
spec 1708 588 2238
spec 6720 6671 6721
spec 6711 0 6722
* 1564 5
= 2738 6724
imp 6725 89
all 6726
imp 6727 89
= 2738 5
imp 6729 89
all 6730
imp 6731 89
= 6703 6695
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 6732 6739
spec 1711 588 2238
spec 6740 6671 6741
* 1533 1
* 588 6743
= 6744 6671
spec 6726 6743 2238
* 588 1534
= 6747 1
+ 1 1
+ 1 6749
+ 1 6750
+ 1 6751
+ 1 6752
= 1 6724
= 6724 1
* 2833 5
= 6756 1
* 2832 5
+ 590 6758
= 6759 1
+ 1 6066
+ 5 6758
= 6762 8
= 6758 1
* 2831 5
+ 590 6765
= 6766 1
+ 1 3584
+ 5 6765
= 6769 8
= 6765 1
* 2830 5
+ 590 6772
= 6773 1
+ 1 3568
+ 5 6772
= 6776 8
= 6772 1
* 2829 5
+ 590 6779
= 6780 1
+ 1 3167
+ 5 6779
= 6783 8
= 6779 1
+ 590 590
= 6786 1
+ 1 55
+ 5 590
= 6789 8
spec 56 1 2238
refl 6788
law 6792
subst 6790 55 1 6791 6793
+ 1 590
= 6786 6795
refl 3168
law 6797
subst 6796 55 1 6791 6798
subst 6787 6788 6749 6794 6799
spec 3169 1 3175
subst 6785 3168 6749 6800 6801
refl 6782
law 6803
subst 6784 3167 6749 6802 6804
+ 1 6779
= 6780 6806
refl 3569
law 6808
subst 6807 55 1 6791 6809
subst 6781 6782 6750 6805 6810
spec 3570 1 3571
subst 6778 3569 6750 6811 6812
refl 6775
law 6814
subst 6777 3568 6750 6813 6815
+ 1 6772
= 6773 6817
refl 3585
law 6819
subst 6818 55 1 6791 6820
subst 6774 6775 6751 6816 6821
spec 3586 1 3587
subst 6771 3585 6751 6822 6823
refl 6768
law 6825
subst 6770 3584 6751 6824 6826
+ 1 6765
= 6766 6828
refl 6067
law 6830
subst 6829 55 1 6791 6831
subst 6767 6768 6752 6827 6832
spec 6068 1 6069
subst 6764 6067 6752 6833 6834
refl 6761
law 6836
subst 6763 6066 6752 6835 6837
+ 1 6758
= 6759 6839
refl 6083
law 6841
subst 6840 55 1 6791 6842
subst 6760 6761 6753 6838 6843
spec 6084 1 6085
subst 6757 6083 6753 6844 6845
= 6724 64
refl 6671
law 6848
subst 6847 1564 2833 3058 6849
subst 6755 6082 6753 6846 6850
subst 6754 6671 6753 6851 6849
* 2829 6750
+ 5 5
+ 5 6854
* 2829 6855
= 6856 1
+ 6750 6750
+ 6855 6855
= 6859 1
+ 6749 6750
+ 1 6861
+ 6854 6855
+ 5 6863
= 6864 8
+ 6854 1
+ 5 8
= 6866 6867
spec 23 1 2238
spec 22 1 6869
spec 6868 6750 6870
refl 6862
law 6872
subst 6865 6861 6752 6871 6873
+ 6855 1
+ 5 6866
= 6875 6876
spec 22 6749 6869
spec 6877 6750 6878
subst 6860 6862 6753 6874 6879
* 51 6750
+ 6881 6881
* 51 6855
+ 6883 6883
= 6884 1
+ 6750 6881
+ 6855 6883
= 6887 6875
= 6883 1
* 51 6749
+ 55 6890
* 51 6854
+ 590 6892
= 6893 1
+ 1 6890
+ 5 6892
= 6896 8
= 6892 1
spec 3131 1 3132
spec 3130 1 6899
subst 6898 3168 6749 6800 6900
refl 6895
law 6902
subst 6897 6890 6749 6901 6903
+ 1 6892
= 6893 6905
refl 6891
law 6907
subst 6906 55 1 6791 6908
subst 6894 6895 6750 6904 6909
spec 3130 6749 6899
subst 6889 6891 6750 6910 6911
refl 6886
law 6913
subst 6888 6881 6750 6912 6914
+ 1 6883
= 6884 6916
refl 6882
law 6918
subst 6917 6881 6750 6912 6919
subst 6885 6886 6858 6915 6920
spec 3169 6750 3175
subst 6857 6882 6858 6921 6922
subst 6857 6858 6753 6880 6923
* 2829 6743
* 2829 1534
= 6926 3167
= 1534 1
= 1534 64
refl 6743
law 6930
subst 6929 1533 2830 3043 6931
subst 6928 3568 6750 6813 6932
refl 6925
law 6934
subst 6927 6743 6750 6933 6935
* 1 1534
= 6747 6937
refl 6744
law 6939
subst 6938 588 2829 3038 6940
subst 6748 6925 6853 6936 6941
subst 6748 6853 6753 6924 6942
subst 6748 6753 6671 6852 6943
mp 6745 6746 6944
intro 6945
mp 6728 6742 6946
mp 6702 6723 6947
mp 6640 6694 6948
+ 6624 1572
= 6950 1575
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
all 6955
imp 6956 89
+ 6641 1572
= 6958 2775
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
all 6963
imp 6964 89
imp 6965 6657
imp 2773 6966
spec 2812 6671 2822
spec 6967 51 6968
mp 2773 6969 3193
subst 2437 5 1564 2238 5123
mp 6957 6970 6971
mp 6632 6949 6972
mp 6602 6623 6973
mp 3239 6974 3499
+ 588 0
= 6976 588
spec 6592 0 2238
= 6976 1
+ 1 0
= 6976 6980
refl 6976
law 6982
subst 6981 588 2829 3038 6983
subst 6979 3008 2829 3012 6984
subst 6979 2829 588 3497 6985
mp 6977 6978 6986
intro 6987
mp 6594 6975 6988
mp 6576 6590 6989
intro 6990
dne 6991
mp 2199 2238 6992
intro 6993
mp 5572 6575 6994
intro 6995
dne 6996
intro 6997
= 1563 5
imp 6999 89
= 3607 5
imp 7001 89
all 7002
imp 7003 89
imp 2968 89
imp 7005 6561
imp 7004 7006
spec 225 1563 2238
spec 7007 5 7008
mp 5563 7009 2238
= 1 1563
subst 7011 1563 5 2238 3050
mp 5564 2238 7012
intro 7013
mp 7000 7010 7014
mp 5570 6998 7015
mp 2199 2238 7016
intro 7017
subst 321 5 1563 2238 5617
* 1563 1563
+ 7020 5620
= 7021 1575
imp 7022 89
all 7023
imp 7024 89
+ 7020 1572
= 7026 1575
imp 7027 89
all 7028
imp 7029 89
imp 7030 89
spec 7031 0 2238
* 1566 1533
+ 51 7033
= 7021 7034
spec 7023 1533 2238
= 7021 1
= 1 7034
= 7034 246
= 7033 1
* 2835 2830
= 7041 1
* 2834 2830
+ 3099 7043
= 7044 1
+ 2830 7043
= 7046 2873
= 7043 1
* 2833 2830
+ 3099 7049
= 7050 1
+ 2830 7049
= 7052 2873
= 7049 1
+ 2830 5644
= 7055 1
+ 2829 5644
+ 51 7057
= 7058 246
spec 2861 5644 2868
refl 7058
law 7061
subst 7059 7057 5646 7060 7062
spec 2875 5644 2876
subst 7056 7058 5647 7063 7064
* 2832 2830
+ 3099 7066
= 7067 1
+ 2830 7066
= 7069 2873
= 7066 1
* 2831 2830
+ 3099 7072
= 7073 1
+ 2830 7072
= 7075 2873
= 7072 1
+ 2830 5638
= 7078 1
+ 2829 5638
+ 51 7080
= 7081 246
spec 2861 5638 2868
refl 7081
law 7084
subst 7082 7080 5640 7083 7085
spec 2875 5638 2876
subst 7079 7081 5641 7086 7087
* 2830 2830
+ 3099 7089
= 7090 1
+ 2830 7089
= 7092 2873
= 7089 1
* 2829 2830
+ 3099 7095
= 7096 1
+ 2830 7095
= 7098 2873
= 7095 1
+ 2830 2830
= 7101 1
+ 2829 2830
+ 51 7103
= 7104 246
spec 2861 2830 2868
refl 7104
law 7107
subst 7105 7103 2832 7106 7108
spec 2875 2830 2876
subst 7102 7104 2833 7109 7110
+ 3099 3099
= 7112 1
+ 2830 3099
= 7114 2873
refl 7114
law 7116
subst 7115 3099 2830 3146 7117
= 7112 3150
refl 7112
law 7120
subst 7119 3099 2830 3146 7121
subst 7113 7114 7101 7118 7122
spec 3169 2830 3175
subst 7100 7112 7101 7123 7124
subst 7100 7101 2833 7111 7125
refl 7098
law 7127
subst 7099 7095 2833 7126 7128
+ 1 7095
= 7096 7130
refl 7096
law 7132
subst 7131 3099 2830 3146 7133
subst 7097 7098 5959 7129 7134
spec 3570 2830 3571
subst 7094 7096 5959 7135 7136
subst 7094 5959 5638 5969 7137
refl 7092
law 7139
subst 7093 7089 5638 7138 7140
+ 1 7089
= 7090 7142
refl 7090
law 7144
subst 7143 3099 2830 3146 7145
subst 7091 7092 7078 7141 7146
spec 3586 2830 3587
subst 7077 7090 7078 7147 7148
subst 7077 7078 5641 7088 7149
refl 7075
law 7151
subst 7076 7072 5641 7150 7152
+ 1 7072
= 7073 7154
refl 7073
law 7156
subst 7155 3099 2830 3146 7157
subst 7074 7075 5915 7153 7158
spec 6068 2830 6069
subst 7071 7073 5915 7159 7160
subst 7071 5915 5644 5927 7161
refl 7069
law 7163
subst 7070 7066 5644 7162 7164
+ 1 7066
= 7067 7166
refl 7067
law 7168
subst 7167 3099 2830 3146 7169
subst 7068 7069 7055 7165 7170
spec 6084 2830 6085
subst 7054 7067 7055 7171 7172
subst 7054 7055 5647 7065 7173
refl 7052
law 7175
subst 7053 7049 5647 7174 7176
+ 1 7049
= 7050 7178
refl 7050
law 7180
subst 7179 3099 2830 3146 7181
subst 7051 7052 5871 7177 7182
spec 6100 2830 6101
subst 7048 7050 5871 7183 7184
subst 7048 5871 5650 5883 7185
refl 7046
law 7187
subst 7047 7043 5650 7186 7188
+ 1 7043
= 7044 7190
refl 7044
law 7192
subst 7191 3099 2830 3146 7193
subst 7045 7046 6297 7189 7194
spec 6116 2830 6117
subst 7042 7044 6297 7195 7196
subst 7042 6297 5653 6309 7197
* 2835 1533
= 7199 6114
refl 7199
law 7201
subst 7200 1533 2830 3043 7202
* 1 1533
= 7033 7204
refl 7033
law 7206
subst 7205 1566 2835 3068 7207
subst 7040 7199 7041 7203 7208
subst 7040 7041 5653 7198 7209
refl 7034
law 7211
subst 7039 7033 5653 7210 7212
subst 7038 7034 5654 7213 7212
+ 5654 0
add0 5654
law 7216
+ 5654 5620
+ 5654 1
= 7218 7219
refl 7218
law 7221
subst 7220 5620 0 6152 7222
= 7021 6156
= 7020 1
* 2832 2832
= 7226 1
+ 2832 5649
= 7228 1
+ 2831 5649
+ 51 7230
= 7231 246
= 7230 1
+ 2830 5649
+ 51 7234
= 7235 246
= 7234 1
+ 2829 5649
+ 51 7238
= 7239 246
spec 2861 5649 2868
refl 7239
law 7242
subst 7240 7238 5651 7241 7243
spec 2875 5649 2876
subst 7237 7239 5652 7244 7245
refl 7235
law 7247
subst 7236 7234 5652 7246 7248
spec 2884 5649 2885
subst 7233 7235 5653 7249 7250
refl 7231
law 7252
subst 7232 7230 5653 7251 7253
spec 2893 5649 2894
subst 7229 7231 5654 7254 7255
* 2831 2832
+ 5990 7257
= 7258 1
+ 2832 7257
= 7260 2891
= 7257 1
+ 2832 5644
= 7263 1
+ 2831 5644
+ 51 7265
= 7266 246
= 7265 1
+ 51 7055
= 7269 246
refl 7269
law 7271
subst 7270 7055 5647 7065 7272
spec 2884 5644 2885
subst 7268 7269 5648 7273 7274
refl 7266
law 7276
subst 7267 7265 5648 7275 7277
spec 2893 5644 2894
subst 7264 7266 5649 7278 7279
* 2830 2832
+ 5990 7281
= 7282 1
+ 2832 7281
= 7284 2891
= 7281 1
+ 2832 5639
= 7287 1
+ 2831 5639
+ 51 7289
= 7290 246
= 7289 1
+ 2830 5639
+ 51 7293
= 7294 246
= 7293 1
+ 2829 5639
+ 51 7297
= 7298 246
spec 2861 5639 2868
refl 7298
law 7301
subst 7299 7297 5641 7300 7302
spec 2875 5639 2876
subst 7296 7298 5642 7303 7304
refl 7294
law 7306
subst 7295 7293 5642 7305 7307
spec 2884 5639 2885
subst 7292 7294 5643 7308 7309
refl 7290
law 7311
subst 7291 7289 5643 7310 7312
spec 2893 5639 2894
subst 7288 7290 5644 7313 7314
* 2829 2832
+ 5990 7316
= 7317 1
+ 2832 7316
= 7319 2891
= 7316 1
+ 2832 2832
= 7322 1
+ 2831 2832
+ 51 7324
= 7325 246
= 7324 1
+ 2830 2832
+ 51 7328
= 7329 246
= 7328 1
+ 2829 2832
+ 51 7332
= 7333 246
spec 2861 2832 2868
refl 7333
law 7336
subst 7334 7332 2834 7335 7337
spec 2875 2832 2876
subst 7331 7333 2835 7338 7339
refl 7329
law 7341
subst 7330 7328 2835 7340 7342
spec 2884 2832 2885
subst 7327 7329 5638 7343 7344
refl 7325
law 7346
subst 7326 7324 5638 7345 7347
spec 2893 2832 2894
subst 7323 7325 5639 7348 7349
+ 5990 5990
= 7351 1
+ 2832 5990
= 7353 2891
refl 7353
law 7355
subst 7354 5990 2832 6009 7356
= 7351 6013
refl 7351
law 7359
subst 7358 5990 2832 6009 7360
subst 7352 7353 7322 7357 7361
spec 3169 2832 3175
subst 7321 7351 7322 7362 7363
subst 7321 7322 5639 7350 7364
refl 7319
law 7366
subst 7320 7316 5639 7365 7367
+ 1 7316
= 7317 7369
refl 7317
law 7371
subst 7370 5990 2832 6009 7372
subst 7318 7319 7287 7368 7373
spec 3570 2832 3571
subst 7286 7317 7287 7374 7375
subst 7286 7287 5644 7315 7376
refl 7284
law 7378
subst 7285 7281 5644 7377 7379
+ 1 7281
= 7282 7381
refl 7282
law 7383
subst 7382 5990 2832 6009 7384
subst 7283 7284 7263 7380 7385
spec 3586 2832 3587
subst 7262 7282 7263 7386 7387
subst 7262 7263 5649 7280 7388
refl 7260
law 7390
subst 7261 7257 5649 7389 7391
+ 1 7257
= 7258 7393
refl 7258
law 7395
subst 7394 5990 2832 6009 7396
subst 7259 7260 7228 7392 7397
spec 6068 2832 6069
subst 7227 7258 7228 7398 7399
subst 7227 7228 5654 7256 7400
* 2832 1563
= 7402 6066
refl 7402
law 7404
subst 7403 1563 2832 3053 7405
* 1 1563
= 7020 7407
refl 7020
law 7409
subst 7408 1563 2832 3053 7410
subst 7225 7402 7226 7406 7411
subst 7225 7226 5654 7401 7412
refl 7021
law 7414
subst 7224 7020 5654 7413 7415
subst 7037 7218 7215 7223 7416
subst 7037 7215 5654 7217 7417
subst 7037 5654 7034 7214 7418
mp 7035 7036 7419
intro 7420
mp 7025 7032 7421
intro 7422
subst 1582 1563 5 7019 7423
mp 2199 2238 7424
intro 7425
mp 5565 7018 7426
intro 7427
dne 7428
intro 7429
= 1562 5
imp 7431 89
= 5553 5
imp 7433 89
all 7434
imp 7435 89
imp 2986 89
imp 7437 7004
imp 7436 7438
spec 225 1562 2238
spec 7439 5 7440
mp 5557 7441 2238
subst 3718 1562 5 2238 3045
mp 5558 2238 7443
intro 7444
mp 7432 7442 7445
mp 5563 7430 7446
mp 2199 2238 7447
intro 7448
* 1562 17
+ 7450 1495
= 7451 2739
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
all 7456
imp 7457 89
+ 7450 2738
= 6595 7459
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
all 7464
imp 7465 89
* 1562 127
+ 7467 2738
= 6595 7468
imp 7469 89
all 7470
imp 7471 89
imp 7472 89
all 7473
imp 7474 89
+ 7467 1495
= 7476 2784
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
imp 7483 6609
imp 7475 7484
* 1562 1
spec 6670 7486 6692
spec 7485 51 7487
= 7451 6695
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
all 7493
imp 7494 89
= 6703 7468
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
all 7500
imp 7501 89
imp 7483 7502
spec 6720 7486 6721
spec 7503 0 7504
= 2738 3346
imp 7506 89
all 7507
imp 7508 89
spec 6740 7486 6741
* 588 2738
= 7511 7486
spec 7507 2738 2238
* 588 1495
= 7514 1
= 1 3346
= 3346 1
= 3346 64
refl 7486
law 7519
subst 7518 1562 2831 3048 7520
subst 7517 3584 6751 6824 7521
subst 7516 7486 6751 7522 7520
* 2829 6749
* 2829 6854
= 7525 1
+ 6749 6749
spec 6868 6749 6870
+ 6890 6890
+ 6892 6892
= 7530 1
+ 6749 6890
+ 6854 6892
= 7533 6866
refl 7532
law 7535
subst 7534 6890 6749 6901 7536
= 7530 6905
refl 7529
law 7539
subst 7538 6890 6749 6901 7540
subst 7531 7532 7527 7537 7541
spec 3169 6749 3175
subst 7526 7529 7527 7542 7543
subst 7526 7527 6751 7528 7544
* 2829 2738
* 2829 1495
= 7547 3167
= 1495 1
= 1495 64
refl 2738
law 7551
subst 7550 588 2829 3038 7552
subst 7549 3167 6749 6802 7553
refl 7546
law 7555
subst 7548 2738 6749 7554 7556
* 1 1495
= 7514 7558
refl 7511
law 7560
subst 7559 588 2829 3038 7561
subst 7515 7546 7524 7557 7562
subst 7515 7524 6751 7545 7563
subst 7515 6751 7486 7523 7564
mp 7512 7513 7565
intro 7566
mp 7509 7510 7567
mp 7495 7505 7568
mp 7466 7488 7569
+ 7450 1572
= 7571 1575
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
all 7576
imp 7577 89
+ 7467 1572
= 7579 2775
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
all 7584
imp 7585 89
imp 7586 7483
imp 2773 7587
spec 2812 7486 2822
spec 7588 51 7589
mp 2773 7590 3193
subst 2437 5 1562 2238 5123
mp 7578 7591 7592
mp 7458 7570 7593
mp 6602 6623 7594
mp 3239 7595 3499
mp 6594 7596 6988
mp 6576 6590 7597
intro 7598
dne 7599
mp 2199 2238 7600
intro 7601
mp 5559 7449 7602
intro 7603
dne 7604
intro 7605
= 1533 5
imp 7607 89
= 3373 5
imp 7609 89
all 7610
imp 7611 89
imp 3004 89
imp 7613 7436
imp 7612 7614
spec 225 1533 2238
spec 7615 5 7616
mp 5550 7617 2238
= 1 1533
subst 7619 1533 5 2238 3040
mp 5551 2238 7620
intro 7621
mp 7608 7618 7622
mp 5557 7606 7623
mp 2199 2238 7624
intro 7625
subst 321 5 1533 2238 5617
* 1533 1533
+ 7628 5620
= 7629 1575
imp 7630 89
all 7631
imp 7632 89
+ 7628 1572
= 7634 1575
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
spec 7639 0 2238
* 1566 51
+ 51 7641
= 7629 7642
spec 7631 51 2238
= 7629 1
= 1 7642
= 7642 246
= 7641 1
* 2835 51
= 7649 1
* 2834 51
+ 3098 7651
= 7652 1
+ 51 7651
= 7654 246
= 7651 1
* 2833 51
+ 3098 7657
= 7658 1
+ 51 7657
= 7660 246
= 7657 1
* 2832 51
+ 3098 7663
= 7664 1
+ 51 7663
= 7666 246
= 7663 1
* 2831 51
+ 3098 7669
= 7670 1
+ 51 7669
= 7672 246
= 7669 1
* 2830 51
+ 3098 7675
= 7676 1
+ 51 7675
= 7678 246
= 7675 1
* 2829 51
+ 3098 7681
= 7682 1
+ 51 7681
= 7684 246
= 7681 1
spec 3169 51 3175
subst 7686 3111 2829 3124 7687
refl 7684
law 7689
subst 7685 7681 2829 7688 7690
+ 1 7681
= 7682 7692
refl 7682
law 7694
subst 7693 3098 51 3115 7695
subst 7683 7684 2830 7691 7696
spec 3570 51 3571
subst 7680 7682 2830 7697 7698
refl 7678
law 7700
subst 7679 7675 2830 7699 7701
+ 1 7675
= 7676 7703
refl 7676
law 7705
subst 7704 3098 51 3115 7706
subst 7677 7678 2831 7702 7707
spec 3586 51 3587
subst 7674 7676 2831 7708 7709
refl 7672
law 7711
subst 7673 7669 2831 7710 7712
+ 1 7669
= 7670 7714
refl 7670
law 7716
subst 7715 3098 51 3115 7717
subst 7671 7672 2832 7713 7718
spec 6068 51 6069
subst 7668 7670 2832 7719 7720
refl 7666
law 7722
subst 7667 7663 2832 7721 7723
+ 1 7663
= 7664 7725
refl 7664
law 7727
subst 7726 3098 51 3115 7728
subst 7665 7666 2833 7724 7729
spec 6084 51 6085
subst 7662 7664 2833 7730 7731
refl 7660
law 7733
subst 7661 7657 2833 7732 7734
+ 1 7657
= 7658 7736
refl 7658
law 7738
subst 7737 3098 51 3115 7739
subst 7659 7660 2834 7735 7740
spec 6100 51 6101
subst 7656 7658 2834 7741 7742
refl 7654
law 7744
subst 7655 7651 2834 7743 7745
+ 1 7651
= 7652 7747
refl 7652
law 7749
subst 7748 3098 51 3115 7750
subst 7653 7654 2835 7746 7751
spec 6116 51 6117
subst 7650 7652 2835 7752 7753
= 7641 52
refl 7641
law 7756
subst 7755 1566 2835 3068 7757
subst 7648 7649 2835 7754 7758
refl 7642
law 7760
subst 7647 7641 2835 7759 7761
subst 7646 7642 5638 7762 7761
+ 5638 0
add0 5638
law 7765
+ 5638 5620
+ 5638 1
= 7767 7768
refl 7767
law 7770
subst 7769 5620 0 6152 7771
= 7629 6156
= 7628 1
* 2830 1533
= 7775 3568
refl 7775
law 7777
subst 7776 1533 2830 3043 7778
= 7628 7204
refl 7628
law 7781
subst 7780 1533 2830 3043 7782
subst 7774 7775 7089 7779 7783
subst 7774 7089 5638 7138 7784
refl 7629
law 7786
subst 7773 7628 5638 7785 7787
subst 7645 7767 7764 7772 7788
subst 7645 7764 5638 7766 7789
subst 7645 5638 7642 7763 7790
mp 7643 7644 7791
intro 7792
mp 7633 7640 7793
intro 7794
subst 1582 1533 5 7627 7795
mp 2199 2238 7796
intro 7797
mp 5552 7626 7798
intro 7799
dne 7800
intro 7801
= 588 5
imp 7803 89
= 588 1
imp 7805 89
imp 7806 7612
imp 3243 7807
spec 225 588 2238
spec 7808 5 7809
mp 3272 7810 2238
subst 3494 588 5 2238 3496
mp 5545 2238 7812
intro 7813
mp 7804 7811 7814
mp 5550 7802 7815
mp 2199 2238 7816
intro 7817
* 588 17
+ 7819 1495
= 7820 2739
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
all 7825
imp 7826 89
+ 7819 2738
= 6595 7828
imp 7829 89
all 7830
imp 7831 89
imp 7832 89
all 7833
imp 7834 89
* 588 127
+ 7836 2738
= 6595 7837
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
all 7842
imp 7843 89
+ 7836 1495
= 7845 2784
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
imp 7852 6609
imp 7844 7853
spec 6670 2738 6692
spec 7854 51 7855
= 7820 6695
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
= 6703 7837
imp 7864 89
all 7865
imp 7866 89
imp 7867 89
all 7868
imp 7869 89
imp 7852 7870
spec 6720 2738 6721
spec 7871 0 7872
= 2738 1495
imp 7874 89
all 7875
imp 7876 89
spec 6740 2738 6741
* 588 55
= 7879 2738
spec 7875 55 2238
* 588 590
= 7882 1
= 1 1495
subst 7884 2738 6749 7554 7552
* 2829 55
* 2829 590
= 7887 3167
refl 7886
law 7889
subst 7888 55 1 6791 7890
* 1 590
= 7882 7892
refl 7879
law 7894
subst 7893 588 2829 3038 7895
subst 7883 7886 3167 7891 7896
subst 7883 3167 6749 6802 7897
subst 7883 6749 2738 7885 7898
mp 7880 7881 7899
intro 7900
mp 7877 7878 7901
mp 7863 7873 7902
mp 7835 7856 7903
+ 7819 1572
= 7905 1575
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
all 7910
imp 7911 89
+ 7836 1572
= 7913 2775
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
all 7918
imp 7919 89
imp 7920 7852
imp 2773 7921
spec 2812 2738 2822
spec 7922 51 7923
mp 2773 7924 3193
subst 2437 5 588 2238 5123
mp 7912 7925 7926
mp 7827 7904 7927
mp 6602 6623 7928
mp 3239 7929 3499
mp 6594 7930 6988
mp 6576 6590 7931
intro 7932
dne 7933
mp 2199 2238 7934
intro 7935
mp 5546 7818 7936
intro 7937
dne 7938
intro 7939
= 51 5
imp 7941 89
= 51 1
imp 7943 89
imp 7944 3243
imp 250 7945
spec 225 51 2238
spec 7946 5 7947
mp 326 7948 2238
refl 51
law 7950
subst 1232 51 5 2238 7951
mp 5543 2238 7952
intro 7953
mp 7942 7949 7954
mp 3272 7940 7955
mp 2199 2238 7956
intro 7957
subst 321 5 51 2238 5617
+ 3098 5620
= 7960 1575
imp 7961 89
all 7962
imp 7963 89
+ 3098 1572
= 7965 1575
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
spec 7970 0 2238
+ 51 5620
= 7960 7972
spec 7962 0 2238
= 7960 1
= 1 7972
= 7972 1
= 7972 246
refl 7972
law 7979
subst 7978 5620 0 6152 7980
subst 7977 3025 51 3029 7981
subst 7976 7972 51 7982 7980
= 7960 6156
refl 7960
law 7985
subst 7984 3098 51 3115 7986
subst 7975 7972 3025 7981 7987
subst 7975 3025 51 3029 7988
subst 7975 51 7972 7983 7989
mp 7973 7974 7990
intro 7991
mp 7964 7971 7992
intro 7993
subst 1582 51 5 7959 7994
mp 2199 2238 7995
intro 7996
mp 5544 7958 7997
intro 7998
dne 7999
intro 8000
= 0 5
imp 8002 89
= 2 17
imp 8004 89
all 8005
imp 8006 89
imp 6582 250
imp 112 8008
spec 225 0 2238
spec 8009 5 8010
spec 112 5 2238
mp 8007 8011 8012
refl 0
law 8014
subst 206 0 5 2238 8015
mp 320 2238 8016
intro 8017
mp 8003 8013 8018
mp 326 8001 8019
mp 2199 2238 8020
intro 8021
* 0 17
+ 8023 1495
= 8024 2739
imp 8025 89
all 8026
imp 8027 89
imp 8028 89
all 8029
imp 8030 89
+ 8023 2738
= 6595 8032
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
all 8037
imp 8038 89
* 0 127
+ 8040 2738
= 6595 8041
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
+ 8040 1495
= 8049 2784
imp 8050 89
all 8051
imp 8052 89
imp 8053 89
all 8054
imp 8055 89
imp 8056 6609
imp 8048 8057
spec 6670 48 6692
spec 8058 51 8059
= 8024 6695
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
all 8065
imp 8066 89
= 6703 8041
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
all 8072
imp 8073 89
imp 8056 8074
spec 6720 48 6721
spec 8075 0 8076
* 0 5
= 2738 8078
imp 8079 89
all 8080
imp 8081 89
spec 6740 48 6741
* 588 48
= 8084 48
spec 8080 48 2238
* 588 8078
= 8087 1
= 1 8078
spec 49 1 2238
refl 48
law 8091
subst 8089 48 0 8090 8092
* 2829 0
mul0 2829
law 8095
* 2829 48
* 2829 8078
= 8098 3167
refl 8097
law 8100
subst 8099 48 0 8090 8101
* 1 8078
= 8087 8103
refl 8084
law 8105
subst 8104 588 2829 3038 8106
subst 8088 8097 8094 8102 8107
subst 8088 8094 0 8096 8108
subst 8088 0 48 8093 8109
mp 8085 8086 8110
intro 8111
mp 8082 8083 8112
mp 8067 8077 8113
mp 8039 8060 8114
+ 8023 1572
= 8116 1575
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
all 8121
imp 8122 89
+ 8040 1572
= 8124 2775
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
imp 8131 8056
imp 2773 8132
spec 2812 48 2822
spec 8133 51 8134
mp 2773 8135 3193
subst 2437 5 0 2238 5123
mp 8123 8136 8137
mp 8031 8115 8138
mp 6602 6623 8139
mp 3239 8140 3499
mp 6594 8141 6988
mp 6576 6590 8142
intro 8143
dne 8144
mp 2199 2238 8145
intro 8146
mp 5542 8022 8147
intro 8148
dne 8149
intro 8150
mp 2177 8151 5112
intro 8152
gen 8153
gen 8154
mp 2202 5541 8155
intro 8156
imp 1259 2168
all 8158
imp 2170 8159
all 8160
imp 2159 4080
imp 1231 8162
all 8163
ind 2170
imp 608 1125
all 8166
all 8167
imp 8168 1220
imp 8169 89
imp 8170 89
imp 604 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
all 8177
imp 8178 89
imp 8179 1232
spec 1234 5 2238
spec 8180 1 8181
mp 1231 8182 2238
= 2151 2775
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
all 8188
imp 8189 89
spec 2149 1566 2238
spec 8190 1 8191
subst 2801 1 51 8183 8192
mp 2158 2238 8193
intro 8194
dne 8195
intro 8196
intro 8197
gen 8198
mp 8164 8165 8199
= 184 4606
imp 8201 89
all 8202
imp 8203 89
imp 8204 1279
all 8205
all 8206
s 488
* 8208 5
s 8209
= 508 8210
imp 8211 89
all 8212
imp 8213 89
* 1 8210
+ 8215 127
= 17 8216
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
imp 8214 8221
imp 8222 89
imp 8223 89
imp 8207 8224
imp 8225 89
imp 8226 89
imp 604 8227
imp 8228 89
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
= 508 1436
imp 8236 89
all 8237
imp 8238 89
+ 1441 127
= 17 8240
imp 8241 89
all 8242
imp 8243 89
imp 8244 89
imp 8239 8245
imp 8246 89
imp 8247 89
imp 1434 8248
imp 8249 89
imp 8250 89
imp 604 8251
imp 8252 89
imp 8253 89
all 8254
imp 8255 89
imp 8256 89
all 8257
imp 8258 89
* 1 142
= 5 8260
imp 8261 89
imp 8259 8262
imp 8263 89
imp 8264 89
all 8265
imp 8266 89
imp 8235 8267
imp 1145 1367
all 8269
all 8270
imp 8271 1248
imp 8272 89
imp 8273 89
imp 604 8274
imp 8275 89
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
all 8280
imp 8281 89
imp 1263 2321
all 8283
all 8284
imp 8285 1298
imp 8286 89
imp 8287 89
imp 604 8288
imp 8289 89
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
all 8294
imp 8295 89
* 1 348
= 5 8297
imp 8298 89
imp 8296 8299
imp 8300 89
imp 8301 89
all 8302
imp 8303 89
imp 8282 8304
all 8305
spec 1320 17 2238
spec 8306 5 8307
spec 8268 1 8308
mp 1259 8309 2238
= 2794 1575
imp 8311 89
all 8312
imp 8313 89
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
imp 8318 5236
subst 321 5 1310 2238 5617
+ 1940 1572
+ 4416 1574
= 8321 8322
imp 8323 89
all 8324
imp 8325 89
imp 8326 89
all 8327
imp 8328 89
* 127 413
+ 8330 1572
= 8331 4791
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
all 8336
imp 8337 89
= 4783 2775
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
= 8331 2775
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
all 8350
imp 8351 89
imp 8345 8352
imp 8338 8353
* 142 897
+ 8355 1572
= 8356 4015
imp 8357 89
all 8358
imp 8359 89
imp 8360 89
all 8361
imp 8362 89
= 8356 2775
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
all 8368
imp 8369 89
imp 2801 8370
imp 8363 8371
all 8372
spec 4061 1310 4062
spec 8373 1530 8374
spec 8354 51 8375
= 2794 4720
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
all 8381
imp 8382 89
= 2178 5244
imp 8384 89
all 8385
imp 8386 89
imp 8387 89
all 8388
imp 8389 89
imp 8383 8390
+ 161 1572
+ 383 1574
= 8392 8393
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
imp 4050 8400
all 8401
all 8402
spec 395 1566 2238
spec 8403 1 8404
spec 8402 127 8405
spec 8391 127 8406
imp 2159 4735
imp 8259 8408
spec 8409 1 2238
mp 1309 8410 2238
mp 2159 8411 2238
mp 4073 8407 8412
mp 8329 8376 8413
mp 4654 8414 2238
subst 2158 1310 5 8320 8415
subst 4057 51 51 7951 8416
mp 8317 2238 8417
intro 8418
dne 8419
intro 8420
mp 8319 2238 8421
intro 8422
* 51 127
spec 56 127 2238
* 51 413
+ 8426 1574
= 2151 8427
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
all 8432
imp 8433 89
* 51 17
+ 8435 1574
= 2178 8436
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
all 8441
imp 8442 89
imp 8317 8443
spec 8402 51 8405
spec 8444 127 8445
mp 2158 8446 2238
subst 8434 1310 5 8320 8447
subst 4057 8424 127 8425 8448
intro 8449
mp 8319 2238 8450
intro 8451
mp 2159 8423 8452
intro 8453
dne 8454
intro 8455
mp 1311 2238 2238
intro 8457
intro 8458
mp 1313 2238 8459
intro 8460
dne 8461
mp 1311 8456 8462
intro 8463
mp 1309 2238 2238
intro 8465
intro 8466
mp 1313 2238 8467
intro 8468
dne 8469
mp 1309 8464 8470
intro 8471
mp 1314 8472 2238
mp 8319 2238 8473
intro 8474
gen 8475
mp 1316 8310 8476
intro 8477
dne 8478
intro 8479
gen 8480
intro 8481
gen 8482
mp 8161 8200 8483
intro 8484
gen 8485
mp 2173 8157 8486
intro 8487
* 17 0
+ 5 8489
+ 5 70
= 8490 8491
imp 8492 89
all 8493
imp 8494 89
spec 2146 0 2238
* 5 0
+ 1 8497
= 8498 8498
spec 8493 0 2238
refl 8498
law 8501
mp 8499 8500 8502
intro 8503
mp 8495 8496 8504
intro 8505
gen 8506
gen 8507
mp 2150 8488 8508
intro 8509
imp 693 530
imp 136 8511
spec 229 5 2238
spec 8512 1 8513
+ 5 142
= 508 8515
imp 8516 89
all 8517
imp 8518 89
imp 8519 136
imp 375 8520
+ 5 348
= 184 8522
imp 8523 89
all 8524
imp 8525 89
imp 8526 123
imp 433 8527
all 8528
spec 2133 17 2238
spec 8529 5 8530
spec 8521 1 8531
mp 581 8532 2238
= 128 2125
imp 8534 89
all 8535
imp 8536 89
= 508 142
imp 8538 89
all 8539
imp 8540 89
imp 988 3871
imp 8541 8542
spec 3884 17 3885
spec 8543 42 8544
mp 1092 8545 2238
= 25 42
spec 8535 1 2238
+ 1 127
= 128 8549
spec 15 17 2238
spec 8550 1 8551
mp 8547 8548 8552
intro 8553
mp 8537 8546 8554
mp 2129 8533 8555
mp 123 8514 8556
= 7 2079
imp 8558 89
all 8559
imp 8560 89
= 184 8515
imp 8562 89
all 8563
imp 8564 89
imp 8565 123
imp 368 8566
spec 8529 1 8530
spec 8567 5 8568
+ 142 351
= 1766 8570
imp 8571 89
all 8572
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
imp 375 8577
+ 17 414
+ 127 416
= 8579 8580
imp 8581 89
all 8582
imp 8583 89
imp 8584 89
all 8585
imp 8586 89
imp 433 8587
all 8588
spec 1708 17 2238
spec 8589 5 8590
spec 8578 1 8591
mp 581 8592 2238
mp 1705 8569 8593
= 128 2079
imp 8595 89
all 8596
imp 8597 89
imp 988 201
imp 1871 8599
+ 5 17
= 508 17
imp 8602 89
all 8603
imp 8604 89
imp 123 3871
imp 8605 8606
all 8607
spec 140 208 2238
spec 8608 17 8609
spec 8600 8601 8610
mp 280 8611 2238
= 18 8601
spec 8596 5 2238
spec 8550 5 8551
mp 8613 8614 8615
intro 8616
mp 8598 8612 8617
mp 8561 8594 8618
mp 219 8557 8619
intro 8620
intro 8621
intro 8622
gen 8623
gen 8624
gen 8625
mp 2140 8510 8626
intro 8627
+ 2125 1
= 8629 17
imp 8630 89
all 8631
imp 8632 89
= 508 2077
imp 8634 89
all 8635
imp 8636 89
+ 2077 1
= 8638 5
imp 8639 89
all 8640
imp 8641 89
imp 8642 3871
imp 8637 8643
spec 3884 42 3885
spec 8644 5 8645
mp 2129 8646 2238
imp 201 8642
imp 368 8648
+ 17 348
+ 8650 1
= 8651 5
imp 8652 89
all 8653
imp 8654 89
imp 201 8655
imp 433 8656
all 8657
spec 2123 17 2238
spec 8658 1 8659
spec 8649 5 8660
mp 1705 8661 8593
imp 701 280
spec 484 5 2238
spec 8663 1 8664
mp 215 8665 2238
mp 330 8662 8666
mp 8633 8647 8667
mp 5587 5588 8668
intro 8669
dne 8670
intro 8671
intro 8672
gen 8673
gen 8674
gen 8675
mp 2134 8628 8676
intro 8677
= 25 183
imp 8679 89
all 8680
imp 8681 89
= 128 258
imp 8683 89
all 8684
imp 8685 89
imp 3871 136
imp 8686 8687
= 143 17
imp 8689 89
all 8690
imp 8691 89
imp 123 988
imp 8692 8693
all 8694
spec 140 5 2238
spec 8695 6 8696
spec 8688 1 8697
spec 117 5 2238
mp 8682 8698 8699
mp 201 8700 2238
+ 127 142
+ 8702 1
= 8703 17
imp 8704 89
all 8705
imp 8706 89
= 174 17
imp 8708 89
all 8709
imp 8710 89
= 8703 150
imp 8712 89
all 8713
imp 8714 89
+ 142 348
+ 8716 1
= 8717 148
imp 8718 89
all 8719
imp 8720 89
= 149 5
imp 8722 89
all 8723
imp 8724 89
= 8717 5
imp 8726 89
all 8727
imp 8728 89
imp 8725 8729
imp 8721 8730
+ 348 413
+ 8732 1
= 8733 17
imp 8734 89
all 8735
imp 8736 89
= 8733 5
imp 8738 89
all 8739
imp 8740 89
imp 123 8741
imp 8737 8742
all 8743
spec 140 2079 2238
spec 8744 25 8745
spec 8731 5 8746
= 128 127
imp 8748 89
all 8749
imp 8750 89
= 143 142
imp 8752 89
all 8753
imp 8754 89
+ 348 1
= 8756 5
imp 8757 89
all 8758
imp 8759 89
+ 142 5
= 8717 8761
imp 8762 89
all 8763
imp 8764 89
imp 8760 8765
imp 8755 8766
= 8756 348
imp 8768 89
all 8769
imp 8770 89
+ 348 17
+ 8772 1
= 8773 858
imp 8774 89
all 8775
imp 8776 89
imp 123 8777
imp 8771 8778
all 8779
+ 413 1
= 8781 127
imp 8782 89
all 8783
imp 8784 89
+ 413 17
+ 8786 1
= 8787 150
imp 8788 89
all 8789
imp 8790 89
imp 123 8791
imp 8785 8792
all 8793
all 8794
spec 159 17 2238
spec 8795 17 8796
spec 8780 127 8797
spec 8767 1 8798
spec 107 17 2238
mp 8751 8799 8800
= 568 5
imp 8802 89
all 8803
imp 8804 89
= 351 5
imp 8806 89
all 8807
imp 8808 89
imp 207 8760
imp 8809 8810
spec 1609 127 2238
spec 8811 1 8812
+ 148 351
= 350 8814
imp 8815 89
all 8816
imp 8817 89
imp 8818 89
all 8819
imp 8820 89
imp 8821 8805
imp 8805 8821
imp 8823 89
imp 8822 8824
+ 8772 416
= 415 8826
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
imp 8833 8809
imp 8809 8833
imp 8835 89
imp 8834 8836
imp 8837 89
+ 127 1772
+ 2098 2246
= 8839 8840
imp 8841 89
all 8842
imp 8843 89
imp 8844 89
all 8845
imp 8846 89
= 416 5
imp 8848 89
all 8849
imp 8850 89
imp 8847 8851
imp 8851 8847
imp 8853 89
imp 8852 8854
imp 8855 89
all 8856
spec 2113 127 2238
spec 8857 17 8858
spec 8838 1 8859
mp 8822 2238 2238
intro 8861
intro 8862
mp 8825 8860 8863
intro 8864
dne 8865
= 415 426
imp 8867 89
all 8868
imp 8869 89
imp 8870 89
all 8871
imp 8872 89
= 1 150
refl 25
law 8875
subst 8874 25 5 2238 8876
subst 8873 5 25 8877 2238
mp 8821 8866 8878
mp 8805 8813 8879
mp 207 8880 2238
mp 988 8801 8881
mp 8715 8747 8882
= 150 1
imp 8884 8725
spec 125 25 2238
spec 8885 5 8886
mp 120 8887 2238
mp 8711 8883 8888
intro 8889
= 127 1
imp 8891 89
imp 3881 8892
spec 204 17 2238
spec 8893 5 8894
mp 8605 8895 2238
+ 17 0
+ 127 0
= 8898 1
= 8898 128
refl 1
law 8901
subst 1591 1 0 2238 8902
refl 8897
law 8904
subst 8900 0 1 8903 8905
subst 8899 25 5 2238 8906
= 1 8898
add0 17
law 8909
subst 8908 8897 17 8910 8905
subst 8891 8897 5 8907 8911
mp 37 8896 8912
intro 8913
mp 207 8890 8914
mp 8707 2238 8915
intro 8916
gen 8917
mp 122 8701 8918
intro 8919
dne 8920
intro 8921
intro 8922
gen 8923
gen 8924
gen 8925
mp 2124 8678 8926
intro 8927
+ 0 568
= 1697 8929
imp 8930 89
all 8931
imp 8932 89
imp 8933 89
all 8934
imp 8935 89
+ 0 351
= 1766 8937
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
all 8942
imp 8943 89
imp 8944 8805
spec 1695 17 2238
spec 8945 1 8946
+ 2098 523
+ 8898 568
= 8948 8949
imp 8950 89
all 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
+ 2079 349
+ 8897 351
= 8957 8958
imp 8959 89
all 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
= 360 8937
imp 8966 89
all 8967
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
imp 8965 8972
+ 2077 414
+ 2079 416
= 8974 8975
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
+ 142 414
= 8983 8580
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
imp 8982 8990
all 8991
+ 2077 1772
+ 2079 2246
= 8993 8994
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
+ 142 1772
+ 127 2246
= 9002 9003
imp 9004 89
all 9005
imp 9006 89
imp 9007 89
all 9008
imp 9009 89
imp 9001 9010
all 9011
all 9012
spec 2091 17 2238
spec 9013 1 9014
spec 8992 0 9015
spec 8973 5 9016
+ 142 127
+ 9018 349
= 9019 361
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
all 9024
imp 9025 89
+ 5 0
= 1 8897
add0 5
law 9029
refl 9027
law 9031
subst 9028 9027 5 9030 9032
refl 8
law 9034
spec 8578 8 8591
mp 2106 9036 2238
subst 8577 8 8 9035 9037
subst 9026 5 9027 9033 9038
mp 8956 9017 9039
mp 8936 8947 9040
intro 9041
mp 2107 2238 9042
= 8948 1698
imp 9044 89
all 9045
imp 9046 89
imp 9047 89
all 9048
imp 9049 89
+ 9018 351
= 1766 9051
imp 9052 89
all 9053
imp 9054 89
imp 9055 89
all 9056
imp 9057 89
imp 9026 9058
spec 8589 8 8590
spec 9059 5 9060
+ 142 0
+ 9062 351
= 1766 9063
imp 9064 89
all 9065
imp 9066 89
imp 9067 89
all 9068
imp 9069 89
imp 8972 8965
imp 8990 8982
all 9072
imp 9010 9001
all 9074
all 9075
spec 2096 17 2238
spec 9076 1 9077
spec 9073 0 9078
spec 9071 5 9079
imp 8805 8944
spec 1711 17 2238
spec 9081 1 9082
mp 1675 9083 2238
mp 8936 9080 9084
subst 9070 8 8 9035 9085
subst 9026 9027 5 9030 9086
mp 9050 9061 9087
intro 9088
mp 2108 9043 9089
intro 9090
gen 9091
gen 9092
gen 9093
mp 2114 8928 9094
intro 9095
+ 127 348
+ 9097 414
+ 8702 416
= 9098 9099
imp 9100 89
all 9101
imp 9102 89
imp 9103 89
all 9104
imp 9105 89
+ 142 413
+ 9107 1772
+ 8716 2246
= 9108 9109
imp 9110 89
all 9111
imp 9112 89
imp 9113 89
all 9114
imp 9115 89
+ 9097 1834
= 9117 9099
imp 9118 89
all 9119
imp 9120 89
spec 9114 5 2238
spec 9119 1 2238
= 9117 1
+ 17 350
+ 348 1834
+ 127 9126
= 9127 1
+ 17 352
+ 127 8983
= 9130 1
+ 8297 2079
+ 8702 414
= 1 9133
= 9133 1
+ 2079 8297
+ 8702 1189
= 9137 1
+ 8297 127
+ 17 9139
+ 1189 1
+ 127 9141
+ 1189 128
= 9142 9143
+ 142 8
+ 5 143
= 9145 9146
all 9147
spec 34 17 2238
spec 9148 8297 9149
spec 9144 127 9150
+ 127 8297
+ 17 9152
+ 142 1189
+ 127 9154
= 9155 128
+ 1 142
= 143 9157
spec 15 127 2238
spec 9158 8297 9159
refl 9153
law 9161
subst 9156 9152 9139 9160 9162
+ 127 143
= 8703 9164
+ 8761 1
= 9166 9145
all 9167
spec 23 17 2238
spec 9168 127 9169
spec 9165 8297 9170
subst 9138 9153 9140 9163 9171
subst 9138 9140 9132 9151 9172
= 9133 8703
* 1 413
= 416 9175
spec 66 348 2238
spec 9176 1 9177
refl 2080
law 9179
subst 9174 351 8297 9178 9180
subst 9135 9136 9132 9173 9181
subst 9134 2080 9132 9182 9180
= 9130 128
= 8983 1
= 8983 143
refl 352
law 9187
subst 9186 351 8297 9178 9188
subst 9185 9152 9139 9160 9189
refl 9129
law 9191
subst 9184 352 9139 9190 9192
subst 9131 9140 9132 9151 9193
subst 9131 9132 2080 9183 9194
= 9127 128
refl 9125
law 9197
subst 9196 350 352 2238 9198
subst 9128 9129 2080 9195 9199
+ 624 2077
= 1 9127
+ 624 142
+ 17 9203
* 17 413
+ 9205 1
+ 127 9206
+ 9205 128
= 9207 9208
spec 9148 624 9149
spec 9209 142 9210
= 9126 1
+ 142 624
+ 1 348
= 8756 9214
spec 15 142 2238
spec 9215 624 9216
= 9126 8756
spec 9176 5 9177
refl 350
law 9220
subst 9218 349 624 9219 9221
subst 9212 9213 9203 9217 9222
subst 9196 350 9203 9223 9198
subst 9128 9204 9201 9211 9224
subst 9202 9125 9201 9225 9198
+ 2077 624
+ 9097 9205
= 9228 1
+ 17 9213
+ 348 9205
+ 127 9231
= 9232 128
refl 9230
law 9234
subst 9233 9213 9203 9217 9235
+ 9097 1
+ 127 8756
= 9237 9238
spec 9168 142 9169
spec 9239 624 9240
subst 9229 9230 9204 9236 9241
subst 9229 9204 9201 9211 9242
= 9117 9237
refl 2078
law 9245
subst 9244 349 624 9219 9246
subst 9124 9227 9201 9243 9247
subst 9124 9201 9125 9226 9248
subst 9124 9125 2080 9200 9249
mp 2081 9123 9250
intro 9251
mp 9121 9122 9252
intro 9253
mp 9116 2238 9254
intro 9255
gen 9256
mp 355 2238 9257
intro 9258
dne 9259
mp 9106 2238 9260
intro 9261
gen 9262
mp 358 2238 9263
intro 9264
dne 9265
intro 9266
gen 9267
gen 9268
gen 9269
gen 9270
mp 2097 9096 9271
intro 9272
+ 413 1772
+ 348 2246
= 9274 9275
imp 9276 89
all 9277
imp 9278 89
imp 9279 89
all 9280
imp 9281 89
= 9126 417
imp 9283 89
all 9284
imp 9285 89
spec 9280 5 2238
spec 9284 1 2238
= 9125 9129
+ 1 9126
+ 1 8983
= 9290 9291
= 9126 8983
imp 9292 9293
+ 413 1768
+ 1 9295
= 9296 13
= 9295 5
imp 9297 9298
all 9299
spec 46 350 2238
spec 9300 352 9301
spec 9294 17 9302
= 1 9130
subst 9304 9129 9132 9194 9192
subst 9135 9132 9129 9305 9182
subst 9124 2080 9129 9306 2238
= 1 9117
subst 9308 2078 9201 9248 9246
subst 9128 9201 2078 9309 9225
subst 9128 2078 9129 9307 9310
mp 9289 9303 9311
mp 353 9288 9312
intro 9313
mp 9286 9287 9314
intro 9315
mp 9282 2238 9316
intro 9317
gen 9318
mp 2083 2238 9319
intro 9320
dne 9321
mp 424 2238 9322
intro 9323
gen 9324
mp 2086 2238 9325
intro 9326
dne 9327
intro 9328
gen 9329
gen 9330
gen 9331
gen 9332
mp 2092 9273 9333
intro 9334
imp 207 136
imp 1675 9336
spec 1609 5 2238
spec 9337 1 9338
= 8756 142
imp 9340 89
all 9341
imp 9342 89
imp 3744 2321
all 9344
all 9345
* 4606 5
s 9347
= 3985 9348
imp 9349 89
all 9350
imp 9351 89
* 1 9348
+ 9353 348
= 17 9354
imp 9355 89
all 9356
imp 9357 89
imp 9358 89
imp 9352 9359
imp 9360 89
imp 9361 89
imp 9346 9362
imp 9363 89
imp 9364 89
imp 604 9365
imp 9366 89
imp 9367 89
all 9368
imp 9369 89
imp 9370 89
all 9371
imp 9372 89
imp 1431 2321
all 9374
all 9375
imp 9376 8248
imp 9377 89
imp 9378 89
imp 604 9379
imp 9380 89
imp 9381 89
all 9382
imp 9383 89
imp 9384 89
all 9385
imp 9386 89
imp 9387 1675
imp 9373 9388
imp 9343 9389
= 8781 348
imp 9391 89
all 9392
imp 9393 89
imp 5421 2277
all 9395
all 9396
= 487 5426
imp 9398 89
all 9399
imp 9400 89
+ 5431 142
= 17 9402
imp 9403 89
all 9404
imp 9405 89
imp 9406 89
imp 9401 9407
imp 9408 89
imp 9409 89
imp 9397 9410
imp 9411 89
imp 9412 89
imp 604 9413
imp 9414 89
imp 9415 89
all 9416
imp 9417 89
imp 9418 89
all 9419
imp 9420 89
imp 3744 2277
all 9422
all 9423
= 508 9348
imp 9425 89
all 9426
imp 9427 89
+ 9353 127
= 17 9429
imp 9430 89
all 9431
imp 9432 89
imp 9433 89
imp 9428 9434
imp 9435 89
imp 9436 89
imp 9424 9437
imp 9438 89
imp 9439 89
imp 604 9440
imp 9441 89
imp 9442 89
all 9443
imp 9444 89
imp 9445 89
all 9446
imp 9447 89
imp 9448 1479
imp 9421 9449
imp 9394 9450
all 9451
+ 897 1
= 9453 127
imp 9454 89
all 9455
imp 9456 89
imp 3304 2387
all 9458
all 9459
= 487 3311
imp 9461 89
all 9462
imp 9463 89
+ 3316 142
= 17 9465
imp 9466 89
all 9467
imp 9468 89
imp 9469 89
imp 9464 9470
imp 9471 89
imp 9472 89
imp 9460 9473
imp 9474 89
imp 9475 89
imp 604 9476
imp 9477 89
imp 9478 89
all 9479
imp 9480 89
imp 9481 89
all 9482
imp 9483 89
imp 4776 1479
imp 9484 9485
imp 9457 9486
all 9487
all 9488
imp 1431 2493
all 9490
all 9491
imp 9492 1450
imp 9493 89
imp 9494 89
imp 604 9495
imp 9496 89
imp 9497 89
all 9498
imp 9499 89
imp 9500 89
all 9501
imp 9502 89
imp 4321 1479
imp 9503 9504
imp 147 9505
all 9506
all 9507
all 9508
spec 1486 142 2238
spec 9509 127 9510
spec 9489 17 9511
spec 9452 5 9512
spec 9390 1 9513
mp 147 9514 2238
mp 1461 9515 2238
mp 1475 9516 2238
mp 1479 9339 9517
spec 6583 1 6584
imp 9387 250
imp 2291 250
all 9521
spec 2062 142 2238
mp 2067 9523 2238
spec 9522 17 9524
spec 9520 1 9525
mp 1475 9526 2238
mp 250 9519 9527
mp 6581 9528 8903
intro 9529
mp 207 9518 9530
intro 9531
intro 9532
intro 9533
intro 9534
gen 9535
gen 9536
gen 9537
gen 9538
gen 9539
mp 2076 9335 9540
intro 9541
imp 1259 250
all 9543
imp 2060 9544
all 9545
imp 1231 250
all 9547
ind 2060
subst 1591 1 51 8183 8902
spec 107 51 2238
subst 250 51 1 9550 9551
intro 9552
gen 9553
mp 9548 9549 9554
subst 321 5 1310 8462 5617
spec 666 1 2238
spec 665 127 9557
imp 8259 250
spec 9559 1 2238
mp 1309 9560 8470
mp 250 9558 9561
mp 751 9562 2238
subst 250 1310 5 9556 9563
mp 326 2238 9564
intro 9565
gen 9566
mp 1316 8310 9567
intro 9568
dne 9569
intro 9570
gen 9571
intro 9572
gen 9573
mp 9546 9555 9574
intro 9575
gen 9576
mp 2063 9542 9577
intro 9578
spec 1863 1 2238
+ 51 69
+ 0 70
= 9581 9582
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
all 9587
imp 9588 89
spec 1695 1 2238
spec 1694 51 9590
* 142 348
+ 9592 69
= 9593 9582
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
all 9598
imp 9599 89
+ 9592 70
= 9581 9601
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
all 9606
imp 9607 89
+ 51 163
* 348 413
+ 9610 302
= 9609 9611
imp 9612 89
all 9613
imp 9614 89
imp 9615 89
all 9616
imp 9617 89
+ 9610 163
= 9619 2141
imp 9620 89
all 9621
imp 9622 89
imp 9623 89
all 9624
imp 9625 89
= 9609 2141
imp 9627 89
all 9628
imp 9629 89
imp 9630 89
all 9631
imp 9632 89
imp 9626 9633
imp 9618 9634
+ 51 523
= 9636 1698
imp 9637 89
all 9638
imp 9639 89
imp 9640 89
all 9641
imp 9642 89
= 9636 574
imp 9644 89
all 9645
imp 9646 89
imp 9647 89
all 9648
imp 9649 89
imp 581 9650
imp 9643 9651
all 9652
spec 380 1 2238
spec 379 51 9654
spec 9653 399 9655
spec 9635 0 9656
= 9593 2047
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
all 9662
imp 9663 89
= 555 9611
imp 9665 89
all 9666
imp 9667 89
imp 9668 89
all 9669
imp 9670 89
imp 9626 9671
spec 1708 1 2238
spec 1707 399 9673
spec 9672 51 9674
+ 9592 163
+ 51 302
= 9676 9677
imp 9678 89
all 9679
imp 9680 89
imp 9681 89
all 9682
imp 9683 89
+ 9610 523
= 9685 574
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
all 9690
imp 9691 89
imp 9692 9626
imp 1628 9693
imp 368 581
imp 1926 9695
all 9696
spec 586 1 2238
spec 585 5 9698
spec 9697 399 9699
spec 9694 51 9700
mp 697 9701 2238
mp 9684 9702 2238
mp 9664 9675 9703
mp 9608 9657 9704
= 59 2045
imp 9706 89
all 9707
imp 9708 89
spec 1711 1 2238
spec 1710 399 9710
= 70 523
imp 9712 89
all 9713
imp 9714 89
imp 1624 9715
spec 678 1 2238
spec 677 17 9717
spec 9716 127 9718
mp 803 9719 2238
mp 9709 9711 9720
mp 9600 9705 9721
mp 9589 9591 9722
mp 1862 9580 9723
intro 9724
intro 9725
gen 9726
intro 9727
gen 9728
gen 9729
gen 9730
mp 2058 9579 9731
intro 9732
imp 3686 1248
imp 9734 89
imp 9735 89
imp 604 9736
imp 9737 89
imp 9738 89
all 9739
imp 9740 89
imp 9741 89
all 9742
imp 9743 89
imp 9744 1997
all 9745
imp 2041 9746
all 9747
imp 608 2025
all 9749
all 9750
imp 9751 1220
imp 9752 89
imp 9753 89
imp 604 9754
imp 9755 89
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
all 9760
imp 9761 89
imp 9762 1963
all 9763
ind 2041
= 487 591
imp 9766 89
all 9767
imp 9768 89
+ 596 142
= 17 9770
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
imp 9769 9775
imp 9776 89
imp 9777 89
imp 9751 9778
imp 9779 89
imp 9780 89
imp 604 9781
imp 9782 89
imp 9783 89
all 9784
imp 9785 89
imp 9786 89
all 9787
imp 9788 89
imp 9762 1232
spec 1234 588 2238
spec 9790 5 9791
mp 9789 9792 2238
subst 1479 5 51 9793 2238
mp 1862 9580 9794
intro 9795
intro 9796
gen 9797
intro 9798
gen 9799
mp 9764 9765 9800
= 5 3596
imp 9802 89
imp 3460 9803
imp 9804 89
imp 9805 89
all 9806
imp 8204 2025
all 9808
all 9809
imp 9810 8224
imp 9811 89
imp 9812 89
imp 604 9813
imp 9814 89
imp 9815 89
all 9816
imp 9817 89
imp 9818 89
all 9819
imp 9820 89
imp 3469 8248
imp 9822 89
imp 9823 89
imp 604 9824
imp 9825 89
imp 9826 89
all 9827
imp 9828 89
imp 9829 89
all 9830
imp 9831 89
imp 9832 9803
imp 9833 89
imp 9834 89
all 9835
imp 9836 89
imp 9821 9837
imp 9807 89
imp 9744 9839
all 9840
spec 1320 588 2238
spec 9841 5 9842
spec 9838 1 9843
mp 9744 9844 2238
imp 759 1980
all 9846
imp 1930 1980
spec 9848 1 2238
mp 759 9849 2238
* 17 588
= 59 9851
imp 9852 89
all 9853
imp 9854 89
imp 9855 697
imp 697 9855
imp 9857 89
imp 9856 9858
= 59 3656
imp 9860 89
all 9861
imp 9862 89
imp 9863 803
imp 803 9863
imp 9865 89
imp 9864 9866
imp 9867 89
imp 2009 9868
= 59 161
imp 9870 89
all 9871
imp 9872 89
imp 9873 876
imp 876 9873
imp 9875 89
imp 9874 9876
imp 9877 89
imp 1982 9878
all 9879
spec 1994 5 2238
spec 9880 588 9881
spec 9869 1 9882
imp 1930 2007
all 9884
= 70 413
imp 9886 89
all 9887
imp 9888 89
imp 2552 1961
all 9890
imp 9891 1963
imp 9889 9892
spec 2001 1 2238
spec 2000 142 9894
spec 9893 588 9895
mp 759 9896 2238
mp 9885 9897 2238
mp 2009 9883 9898
mp 9856 2238 2238
intro 9900
intro 9901
mp 9859 9899 9902
intro 9903
dne 9904
subst 1479 17 2010 2238 2238
mp 9855 9905 9906
mp 697 9850 9907
intro 9908
intro 9909
gen 9910
intro 9911
imp 1930 1961
all 9913
imp 9832 9914
spec 9915 1 2238
mp 3460 9916 2238
mp 2731 9912 9917
intro 9918
mp 9802 2238 2238
intro 9920
intro 9921
mp 9804 2238 9922
intro 9923
dne 9924
mp 9802 9919 9925
intro 9926
mp 3460 2238 2238
intro 9928
intro 9929
mp 9804 2238 9930
intro 9931
dne 9932
mp 3460 9927 9933
intro 9934
mp 9805 9935 2238
mp 9847 2238 9936
intro 9937
gen 9938
mp 9807 9845 9939
intro 9940
dne 9941
intro 9942
gen 9943
intro 9944
gen 9945
mp 9748 9801 9946
intro 9947
gen 9948
mp 2044 9733 9949
intro 9950
imp 876 1980
spec 9952 1 2238
= 70 348
imp 9954 89
all 9955
imp 9956 89
imp 8809 1479
imp 9957 9958
spec 1902 1 2238
spec 1901 127 9960
spec 9959 17 9961
mp 876 9962 2238
mp 572 9963 2238
mp 803 9953 9964
mp 697 9965 2238
intro 9966
intro 9967
gen 9968
intro 9969
intro 9970
gen 9971
gen 9972
gen 9973
mp 2002 9951 9974
intro 9975
* 17 51
spec 53 17 2238
= 59 163
imp 9979 89
all 9980
imp 9981 89
imp 803 1862
imp 697 9983
all 9984
imp 9985 89
imp 1967 9986
imp 9987 89
imp 9988 89
imp 97 9989
imp 9990 89
= 55 127
imp 9992 89
all 9993
imp 9994 89
imp 876 1862
imp 803 9996
all 9997
imp 9998 89
imp 9995 9999
imp 10000 89
imp 10001 89
imp 1967 10002
imp 10003 89
= 59 513
imp 10005 89
all 10006
imp 10007 89
* 142 51
= 59 10009
imp 10010 89
all 10011
imp 10012 89
imp 10008 10013
imp 9873 10014
imp 10004 10015
= 55 142
imp 10017 89
all 10018
imp 10019 89
imp 759 1862
imp 876 10021
all 10022
imp 10023 89
imp 10020 10024
imp 10025 89
imp 10026 89
imp 9995 10027
imp 10028 89
= 59 9977
imp 10030 89
all 10031
imp 10032 89
imp 1948 10033
imp 1952 10034
imp 10029 10035
all 10036
imp 1930 876
imp 759 10038
all 10039
imp 10040 89
imp 1922 10041
imp 10042 89
imp 10043 89
imp 1926 10044
imp 10045 89
imp 1944 1952
imp 1948 10047
imp 10046 10048
all 10049
all 10050
spec 1959 1 2238
spec 1958 5 10052
spec 10051 51 10053
spec 10037 17 10054
spec 10016 1 10055
spec 1978 1 2238
spec 1977 5 10057
mp 1982 10058 2238
mp 9991 10056 10059
= 5114 70
spec 9980 17 2238
= 1 163
= 302 1310
spec 66 17 2238
spec 10064 1 10065
refl 70
law 10067
subst 10063 70 5114 10066 10068
mp 10061 10062 10069
intro 10070
mp 9982 10060 10071
mp 1986 10072 2238
subst 1479 9977 17 9978 10073
intro 10074
mp 1987 2238 10075
spec 9716 5 9718
mp 803 10077 2238
intro 10078
mp 1988 10076 10079
intro 10080
intro 10081
gen 10082
gen 10083
gen 10084
mp 1995 9976 10085
intro 10086
spec 97 5 2238
mp 1967 2238 10088
mp 803 9953 2238
mp 697 10090 2238
mp 1232 2654 10091
intro 10092
intro 10093
gen 10094
mp 1970 2650 10095
intro 10096
mp 1973 10089 10097
intro 10098
intro 10099
gen 10100
gen 10101
mp 1979 10087 10102
intro 10103
= 59 8330
imp 10105 89
all 10106
imp 10107 89
= 59 1149
imp 10109 89
all 10110
imp 10111 89
= 59 8355
imp 10113 89
all 10114
imp 10115 89
* 142 413
= 59 10117
imp 10118 89
all 10119
imp 10120 89
imp 10121 697
imp 10116 10122
all 10123
imp 10124 89
imp 10112 10125
imp 10126 89
imp 10127 89
imp 10108 10128
imp 10129 89
imp 10130 89
all 10131
* 348 1042
= 59 10133
imp 10134 89
all 10135
imp 10136 89
imp 10137 1736
all 10138
imp 10139 89
imp 697 10140
imp 10141 89
imp 10142 89
imp 10116 10143
imp 10144 89
imp 10145 89
all 10146
imp 10147 89
* 5 127
* 5 142
spec 1897 10150 2238
spec 10148 10149 10151
= 70 2045
imp 10153 89
all 10154
imp 10155 89
= 302 1149
imp 10157 89
all 10158
imp 10159 89
= 302 8330
imp 10161 89
all 10162
imp 10163 89
mp 10127 2238 2238
intro 10165
intro 10166
mp 10129 2238 10167
intro 10168
dne 10169
mp 10124 2238 2238
intro 10171
intro 10172
mp 10126 10170 10173
intro 10174
dne 10175
spec 10123 17 10176
= 1940 1940
spec 10162 348 2238
refl 1940
law 10180
mp 10178 10179 10181
intro 10182
mp 10164 10177 10183
= 397 397
spec 10158 142 2238
refl 397
law 10187
mp 10185 10186 10188
intro 10189
mp 10160 10184 10190
= 302 9592
imp 10192 89
all 10193
imp 10194 89
= 70 9592
imp 10196 89
all 10197
imp 10198 89
imp 1675 8805
imp 572 10200
= 351 17
imp 10202 89
all 10203
imp 10204 89
imp 1479 8809
imp 10205 10206
all 10207
spec 1902 17 2238
spec 10208 5 10209
spec 10201 2045 10210
= 302 10117
imp 10212 89
all 10213
imp 10214 89
= 302 8355
imp 10216 89
all 10217
imp 10218 89
* 348 897
= 59 10220
imp 10221 89
all 10222
imp 10223 89
imp 10224 803
imp 10137 10225
= 70 10117
imp 10227 89
all 10228
imp 10229 89
all 10226
imp 10231 89
imp 10230 10232
= 70 8355
imp 10234 89
all 10235
imp 10236 89
imp 10233 89
imp 10238 89
imp 10237 10239
mp 10238 2238 2238
intro 10241
intro 10242
mp 10240 2238 10243
intro 10244
dne 10245
mp 10231 2238 2238
intro 10247
intro 10248
mp 10233 10246 10249
intro 10250
dne 10251
spec 10226 17 10252
mp 10219 10253 2238
mp 10215 10254 2238
mp 671 10211 10255
= 59 9610
imp 10257 89
all 10258
imp 10259 89
* 1792 1
= 10261 349
imp 10262 89
all 10263
imp 10264 89
imp 1479 10265
* 1834 1
= 10267 414
imp 10268 89
all 10269
imp 10270 89
imp 1479 10271
all 10272
spec 1911 127 2238
spec 10273 1 10274
spec 10266 142 10275
imp 2552 1930
imp 2569 10277
= 351 413
imp 10279 89
all 10280
imp 10281 89
all 10278
imp 10283 89
imp 10282 10284
= 351 897
imp 10286 89
all 10287
imp 10288 89
imp 10285 89
imp 10290 89
imp 10289 10291
mp 10290 2238 2238
intro 10293
intro 10294
mp 10292 2238 10295
intro 10296
dne 10297
mp 10283 2238 2238
intro 10299
intro 10300
mp 10285 10298 10301
intro 10302
dne 10303
spec 10278 1 10304
* 523 1
= 10306 8355
imp 10307 89
all 10308
imp 10309 89
imp 1865 89
= 142 0
imp 10312 89
imp 10265 1479
imp 10313 10314
= 348 0
imp 10316 89
imp 10271 1479
imp 10317 10318
all 10319
spec 1917 127 2238
spec 10320 1 10321
spec 10315 413 10322
mp 10311 10323 2238
= 1 523
refl 302
law 10326
subst 10325 302 5 2238 10327
mp 10237 2238 2238
intro 10329
intro 10330
mp 10240 2238 10331
intro 10332
dne 10333
subst 10137 5 302 10328 10334
mp 10310 10324 10335
mp 2552 10305 10336
= 10306 10117
imp 10338 89
all 10339
imp 10340 89
spec 10315 348 10322
mp 10311 10342 2238
mp 10230 2238 2238
intro 10344
intro 10345
mp 10233 10246 10346
intro 10347
dne 10348
subst 10224 5 302 10328 10349
mp 10341 10343 10350
mp 1930 10337 10351
mp 759 10276 10352
subst 10260 302 5 2238 10353
mp 10199 10256 10354
mp 10195 2238 10355
intro 10356
gen 10357
mp 1674 10191 10358
intro 10359
dne 10360
mp 10156 2238 10361
intro 10362
gen 10363
mp 10132 10152 10364
intro 10365
dne 10366
mp 1952 2238 10367
intro 10368
* 5 17
= 1 399
= 1310 0
subst 321 5 0 2238 5617
spec 49 17 2238
subst 10372 0 5 10373 10374
refl 10370
law 10376
subst 10371 10370 0 10375 10377
spec 102 1 2238
subst 1479 0 10370 10378 10379
mp 1952 2238 10380
intro 10381
mp 5542 10369 10382
intro 10383
dne 10384
intro 10385
intro 10386
intro 10387
gen 10388
gen 10389
gen 10390
gen 10391
gen 10392
mp 1960 10104 10393
intro 10394
spec 669 1 2238
= 142 208
imp 10397 89
all 10398
spec 213 127 2238
mp 10311 10400 2238
= 163 17
* 163 208
= 10403 235
* 161 208
* 127 208
= 10405 10406
= 161 127
imp 10407 10408
* 434 208
= 10410 236
= 434 5
imp 10411 10412
all 10413
spec 244 163 2238
spec 10414 17 10415
spec 10409 1 10416
* 161 1
= 10418 302
* 161 348
= 10420 1
* 513 5
* 5166 17
= 10423 1
= 351 8297
spec 66 142 2238
spec 10425 17 10426
subst 10424 161 397 10427 2238
* 5 2045
= 1 10423
* 2045 5
* 9592 17
= 10432 1
* 127 10150
* 142 1940
= 10435 1
* 10149 142
* 397 1
* 17 568
= 10438 10439
* 163 1
* 127 59
= 10441 10442
all 10443
spec 86 5 2238
spec 10444 127 10445
spec 10440 142 10446
* 163 142
= 10420 8297
= 568 8260
spec 66 127 2238
spec 10450 5 10451
refl 10448
law 10453
subst 10449 163 10149 10452 10454
= 1 10420
* 142 70
= 10418 10457
* 349 1
* 348 59
= 10459 10460
all 10461
spec 86 127 2238
spec 10462 5 10463
spec 10458 142 10464
subst 10456 10448 10434 10465 10454
subst 10436 10448 10437 10455 10466
subst 10436 10437 10429 10447 10467
* 127 523
* 142 1792
= 10470 568
spec 10425 5 10426
refl 10469
law 10473
subst 10471 523 10150 10472 10474
* 9592 1
* 142 351
= 10476 10477
spec 10462 142 10463
spec 10478 5 10479
subst 10433 10469 10434 10475 10480
subst 10433 10434 10429 10468 10481
= 10423 5114
spec 10425 127 10426
refl 10422
law 10485
subst 10483 513 2045 10484 10486
subst 10424 10431 10429 10482 10487
subst 10430 10422 10429 10488 10486
subst 10421 10437 10429 10447 10455
subst 10421 10429 10422 10489 10490
subst 10421 10422 397 10428 10491
subst 10419 142 208 2238 10492
mp 10404 10417 10493
mp 10402 2238 10494
intro 10495
gen 10496
mp 10399 10401 10497
intro 10498
dne 10499
mp 1476 10396 10500
intro 10501
mp 671 2238 10502
intro 10503
gen 10504
mp 1907 2238 10505
intro 10506
dne 10507
intro 10508
intro 10509
gen 10510
gen 10511
gen 10512
mp 1918 10395 10513
intro 10514
* 513 1
= 10516 161
imp 10517 89
all 10518
imp 10519 89
spec 10518 1 2238
= 10422 1
* 127 70
* 142 163
= 10524 568
refl 10523
law 10526
subst 10525 70 5 2238 10527
* 1 399
= 1 10524
= 10524 1
* 127 5114
* 142 10149
= 10533 1
* 1 383
* 5 513
= 10536 59
spec 10450 17 10451
refl 10535
law 10539
subst 10537 383 399 10538 10540
* 1310 17
* 10150 1
* 5 568
= 10543 10544
spec 86 1 2238
spec 85 127 10546
spec 10545 17 10547
* 302 17
* 523 127
= 10550 1310
spec 10450 1 10451
refl 10549
law 10553
subst 10551 302 1310 10552 10554
= 1 10550
* 142 59
= 10306 10557
spec 10462 1 10463
spec 10558 17 10559
subst 10556 10549 10532 10560 10554
subst 10534 10549 10542 10555 10561
subst 10534 10542 10535 10548 10562
subst 10534 10535 10529 10541 10563
subst 10525 70 5114 10066 10527
subst 10531 10532 10529 10564 10565
subst 10530 10523 10529 10566 10527
* 399 1
= 10431 1
* 17 1310
= 10434 1
* 5114 127
* 10149 1
* 5 302
= 10573 10574
spec 85 17 10546
spec 10575 127 10576
* 70 127
= 10448 8260
refl 10578
law 10580
subst 10579 70 5114 10066 10581
= 1 10448
all 10558
spec 86 17 2238
spec 10584 1 10585
spec 10443 127 10586
subst 10583 10578 10570 10587 10581
subst 10571 10578 10572 10582 10588
subst 10571 10572 10529 10577 10589
* 17 302
= 10469 302
refl 10591
law 10593
subst 10592 302 1310 10552 10594
* 2045 1
* 127 568
= 10596 10597
spec 10584 127 10585
spec 10598 1 10599
subst 10569 10591 10570 10595 10600
subst 10569 10570 10529 10590 10601
= 10422 64
refl 1904
law 10604
subst 10603 383 399 10538 10605
subst 10522 10568 10529 10602 10606
subst 10522 10529 10523 10567 10607
subst 10522 10523 163 10528 10608
mp 1905 10521 10609
intro 10610
mp 10520 2238 10611
intro 10612
gen 10613
mp 1478 2238 10614
intro 10615
dne 10616
intro 10617
gen 10618
gen 10619
gen 10620
mp 1912 10515 10621
intro 10622
= 568 17
imp 10624 89
all 10625
imp 10626 89
= 351 127
imp 10628 89
all 10629
imp 10630 89
= 10557 17
spec 10629 59 2238
* 348 69
= 10634 1
* 1792 5
= 10636 1
= 10636 64
refl 10306
law 10639
subst 10638 523 127 2238 10640
subst 10637 302 17 2238 10641
= 1 10636
* 348 70
= 10261 10644
* 414 1
* 413 59
= 10646 10647
all 10648
spec 86 142 2238
spec 10649 5 10650
spec 10645 1 10651
subst 10643 10306 10557 10652 10640
subst 10635 10306 17 10642 10653
mp 10632 10633 10654
intro 10655
mp 10631 2238 10656
intro 10657
gen 10658
mp 670 2238 10659
intro 10660
dne 10661
mp 10627 2238 10662
intro 10663
gen 10664
mp 670 2238 10665
intro 10666
dne 10667
intro 10668
intro 10669
gen 10670
gen 10671
gen 10672
mp 1903 10623 10673
intro 10674
= 25 17
imp 10676 89
all 10677
imp 10678 89
imp 759 1736
all 10680
imp 10681 89
imp 697 10682
imp 10683 89
imp 10684 89
imp 876 10685
imp 10686 89
imp 10687 89
all 10688
imp 10689 89
imp 8751 10690
= 25 142
imp 10692 89
all 10693
imp 10694 89
imp 10695 1892
all 10696
spec 1895 5 2238
spec 10697 5 10698
spec 10691 1 10699
spec 107 5 2238
mp 10679 10700 10701
gen 10702
gen 10703
mp 1898 10675 10704
intro 10705
= 25 258
imp 10707 89
all 10708
imp 10709 89
imp 10710 1892
all 10711
all 10712
imp 1895 10713
all 10714
= 25 0
imp 10716 89
all 10717
imp 10718 89
imp 10719 1892
all 10720
all 10721
ind 1895
imp 803 1658
all 10724
imp 10725 89
imp 92 10726
imp 10727 89
imp 10728 89
imp 697 10729
imp 10730 89
spec 1890 1 2238
= 70 17
imp 10733 89
all 10734
imp 10735 89
imp 803 803
imp 697 10737
all 10738
imp 10739 89
imp 10736 10740
imp 10741 89
imp 10742 89
imp 1479 10743
imp 10744 89
spec 1656 5 2238
mp 10719 10746 2238
subst 321 5 0 10747 5617
spec 1666 1 2238
subst 10745 0 5 10748 10749
mp 10731 10732 10750
intro 10751
intro 10752
gen 10753
gen 10754
mp 10722 10723 10755
imp 295 1591
= 303 17
imp 10758 89
all 10759
imp 10760 89
imp 10761 89
imp 280 10762
imp 10763 89
imp 301 10764
imp 10765 89
imp 10757 10766
imp 10767 89
imp 10768 89
all 10769
spec 346 1 2238
spec 345 5 10771
imp 1646 89
all 10773
imp 10774 89
imp 1729 89
all 10776
= 25 348
imp 10778 89
all 10779
imp 10780 89
imp 10781 1892
= 25 413
imp 10783 89
all 10784
imp 10785 89
imp 10786 1892
all 10787
spec 10788 1 2238
spec 10782 17 10789
= 7 486
imp 10791 89
all 10792
imp 10793 89
spec 681 1 2238
spec 680 127 10795
= 128 486
imp 10797 89
all 10798
imp 10799 89
spec 8600 258 8610
mp 10765 2238 2238
intro 10802
intro 10803
mp 10767 2238 10804
intro 10805
dne 10806
= 0 17
imp 10808 89
= 2 127
imp 10810 89
all 10811
imp 10812 89
spec 8009 17 8010
spec 112 17 2238
mp 10813 10814 10815
subst 206 0 17 2238 8015
mp 295 2238 10817
intro 10818
mp 10809 10816 10819
mp 301 10807 10820
mp 280 2238 2238
intro 10822
intro 10823
mp 10763 10821 10824
intro 10825
dne 10826
mp 280 10801 10827
mp 10800 10828 2238
mp 10794 10796 10829
mp 755 10790 10830
imp 1930 1713
all 10832
imp 10833 89
imp 876 10834
imp 10835 89
imp 10836 89
imp 759 10837
imp 10838 89
imp 10839 89
all 10840
imp 10841 89
spec 10840 1 2238
= 17 127
imp 10312 10844
+ 351 127
= 10846 142
imp 10847 89
all 10848
imp 10849 89
imp 10850 89
imp 512 10851
imp 10852 89
imp 2067 10853
imp 10854 89
imp 10845 10855
imp 10856 89
imp 1930 697
imp 876 10858
all 10859
imp 10860 89
imp 759 10861
imp 10862 89
imp 10863 89
imp 803 10864
imp 10865 89
imp 10866 10839
imp 10857 10867
= 5 142
imp 10316 10869
+ 416 17
= 10871 348
imp 10872 89
all 10873
imp 10874 89
imp 10875 89
imp 1035 10876
imp 10877 89
imp 2540 10878
imp 10879 89
imp 10870 10880
imp 10881 89
imp 2552 697
imp 803 10883
all 10884
imp 10885 89
imp 1930 10886
imp 10887 89
imp 10888 89
imp 697 10889
imp 10890 89
imp 2552 10858
all 10892
imp 10893 89
imp 759 10894
imp 10895 89
imp 10896 89
imp 1930 10897
imp 10898 89
imp 10891 10899
imp 10882 10900
all 10901
= 413 0
imp 10903 1866
+ 2246 17
= 10905 127
imp 10906 89
all 10907
imp 10908 89
imp 10909 89
imp 1263 10910
imp 10911 89
imp 2582 10912
imp 10913 89
imp 10904 10914
imp 10915 89
imp 2569 697
imp 803 10917
all 10918
imp 10919 89
imp 2552 10920
imp 10921 89
imp 10922 89
imp 697 10923
imp 10924 89
imp 2569 1638
all 10926
imp 10927 89
imp 803 10928
imp 10929 89
imp 10930 89
imp 2552 10931
imp 10932 89
imp 10925 10933
imp 10916 10934
all 10935
all 10936
spec 1888 127 2238
spec 10937 17 10938
spec 10902 5 10939
spec 10868 1 10940
mp 1883 10941 2238
mp 1729 10942 2238
mp 1646 10843 10943
intro 10944
mp 10842 2238 10945
intro 10946
gen 10947
mp 10777 10831 10948
intro 10949
dne 10950
mp 10775 2238 10951
intro 10952
gen 10953
mp 10770 10772 10954
intro 10955
dne 10956
mp 1892 2238 10957
intro 10958
subst 10745 0 5 10373 10749
mp 10731 10732 10960
intro 10961
mp 1892 2238 10962
intro 10963
mp 5542 10959 10964
intro 10965
dne 10966
intro 10967
gen 10968
gen 10969
intro 10970
gen 10971
mp 10715 10756 10972
mp 1896 10706 10973
intro 10974
imp 759 10858
all 10976
imp 10977 89
imp 759 10978
imp 10979 89
imp 10980 89
imp 876 10981
imp 10982 89
imp 10983 10839
imp 1930 1736
all 10985
imp 10986 89
imp 697 10987
imp 10988 89
imp 10989 89
imp 759 10990
imp 10991 89
imp 803 10858
all 10993
imp 10994 89
imp 759 10995
imp 10996 89
imp 10997 89
imp 697 10998
imp 10999 89
imp 10992 11000
all 11001
spec 1755 17 2238
spec 11002 127 11003
spec 10984 1 11004
= 360 8570
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
all 11010
imp 11011 89
+ 348 416
= 8983 11013
imp 11014 89
all 11015
imp 11016 89
imp 11017 89
all 11018
imp 11019 89
imp 10866 10983
imp 11020 11021
+ 348 1772
= 11023 9003
imp 11024 89
all 11025
imp 11026 89
imp 11027 89
all 11028
imp 11029 89
imp 759 10883
all 11031
imp 11032 89
imp 1930 11033
imp 11034 89
imp 11035 89
imp 876 11036
imp 11037 89
imp 11038 10891
imp 11030 11039
all 11040
+ 142 2355
+ 127 1762
= 11042 11043
imp 11044 89
all 11045
imp 11046 89
imp 11047 89
all 11048
imp 11049 89
imp 876 10917
all 11051
imp 11052 89
imp 2552 11053
imp 11054 89
imp 11055 89
imp 803 11056
imp 11057 89
imp 11058 10925
imp 11050 11059
all 11060
all 11061
spec 1734 127 2238
spec 11062 5 11063
spec 11041 17 11064
spec 11022 1 11065
imp 10312 296
+ 351 5
= 11068 142
imp 11069 89
all 11070
imp 11071 89
imp 11072 89
imp 522 11073
imp 11074 89
imp 2067 11075
imp 11076 89
imp 11067 11077
imp 11078 89
= 8579 11013
imp 11080 89
all 11081
imp 11082 89
imp 11083 89
all 11084
imp 11085 89
imp 11079 11086
spec 5364 127 5365
spec 11087 5 11088
mp 1883 11089 2238
mp 11012 11066 11090
mp 1729 11091 2238
mp 1721 11005 11092
intro 11093
intro 11094
gen 11095
gen 11096
gen 11097
gen 11098
mp 1889 10975 11099
intro 11100
spec 1619 1 2238
spec 1618 51 11102
mp 1862 11103 2238
mp 97 11104 2649
intro 11105
gen 11106
mp 1864 11101 11107
intro 11108
spec 92 5 2238
subst 1675 5 1 2238 11110
intro 11111
gen 11112
gen 11113
mp 1858 11109 11114
intro 11115
+ 4828 414
= 11117 417
imp 11118 89
all 11119
imp 11120 89
imp 11121 89
all 11122
imp 11123 89
imp 11124 89
imp 522 11125
imp 11126 89
imp 11127 89
all 11128
imp 11129 89
= 11117 11013
imp 11131 89
all 11132
imp 11133 89
imp 11134 89
all 11135
imp 11136 89
imp 11137 89
all 11138
+ 1760 1772
= 11140 9003
imp 11141 89
all 11142
imp 11143 89
imp 11144 89
all 11145
imp 11146 89
imp 11147 89
all 11148
imp 11149 89
imp 2067 11150
imp 10899 11151
imp 2569 1736
all 11153
imp 11154 89
imp 697 11155
imp 11156 89
imp 11157 89
imp 2552 11158
imp 11159 89
+ 4448 523
= 11161 1698
imp 11162 89
all 11163
imp 11164 89
imp 11165 89
all 11166
imp 11167 89
imp 11168 89
all 11169
imp 11170 89
imp 326 11171
imp 11160 11172
all 11173
spec 1832 142 2238
spec 11174 127 11175
spec 11152 17 11176
mp 1939 11177 2238
mp 751 11178 2238
= 11140 9275
imp 11180 89
all 11181
imp 11182 89
imp 11183 89
all 11184
imp 11185 89
imp 11186 89
imp 2244 11187
imp 11188 89
imp 11189 89
all 11190
imp 11191 89
= 1 10370
imp 10316 11193
+ 416 5
= 11195 399
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
imp 2244 11200
imp 11201 89
imp 2540 11202
imp 11203 89
imp 11194 11204
imp 11205 89
imp 11206 89
all 11207
imp 320 10371
= 331 2045
imp 11210 89
all 11211
imp 11212 89
imp 11213 89
imp 330 11214
imp 11215 89
imp 326 11216
imp 11217 89
imp 11209 11218
imp 11219 89
imp 11220 89
all 11221
imp 11222 89
spec 346 64 2238
spec 11223 142 11224
+ 4448 2355
+ 413 1762
= 11226 11227
imp 11228 89
all 11229
imp 11230 89
imp 11231 89
all 11232
imp 11233 89
imp 11234 89
imp 2354 11235
imp 11236 89
imp 11237 89
all 11238
imp 11239 89
spec 11238 1 2238
mp 11203 2238 2238
intro 11242
intro 11243
mp 11205 2238 11244
intro 11245
dne 11246
mp 2540 11247 2238
mp 2244 2238 2238
intro 11249
intro 11250
mp 11201 11248 11251
intro 11252
dne 11253
mp 2244 2238 11254
* 1042 2045
+ 11256 1772
= 11257 9275
imp 11258 89
all 11259
imp 11260 89
imp 11261 89
all 11262
imp 11263 89
+ 11256 2246
= 11140 11265
imp 11266 89
all 11267
imp 11268 89
imp 11269 89
all 11270
imp 11271 89
* 1075 127
+ 11273 2355
* 1075 9592
+ 11275 1762
= 11274 11276
imp 11277 89
all 11278
imp 11279 89
imp 11280 89
all 11281
imp 11282 89
+ 11275 2355
= 11284 5404
imp 11285 89
all 11286
imp 11287 89
imp 11288 89
all 11289
imp 11290 89
= 11274 5404
imp 11292 89
all 11293
imp 11294 89
imp 11295 89
all 11296
imp 11297 89
imp 11291 11298
imp 11283 11299
* 2305 142
+ 11301 2292
= 11302 2584
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
all 11307
imp 11308 89
+ 127 2292
+ 17 2294
= 11310 11311
imp 11312 89
all 11313
imp 11314 89
imp 11315 89
all 11316
imp 11317 89
= 11302 11311
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
all 11323
imp 11324 89
imp 11318 11325
imp 11309 11326
all 11327
* 413 10370
+ 142 2402
= 11330 2627
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
all 11335
imp 11336 89
+ 127 2402
+ 17 2404
= 11338 11339
imp 11340 89
all 11341
imp 11342 89
imp 11343 89
all 11344
imp 11345 89
= 11330 11339
imp 11347 89
all 11348
imp 11349 89
imp 11350 89
all 11351
imp 11352 89
imp 11346 11353
imp 11337 11354
all 11355
all 11356
spec 380 348 2238
spec 11357 416 11358
spec 11328 11329 11359
spec 11300 127 11360
+ 17 1772
+ 2045 2246
= 11362 11363
imp 11364 89
all 11365
imp 11366 89
imp 11367 89
all 11368
imp 11369 89
+ 9592 1762
= 5403 11371
imp 11372 89
all 11373
imp 11374 89
imp 11375 89
all 11376
imp 11377 89
+ 399 2355
* 17 9592
+ 11380 1762
= 11379 11381
imp 11382 89
all 11383
imp 11384 89
imp 11385 89
all 11386
imp 11387 89
imp 11378 11388
+ 142 2292
= 11390 2584
imp 11391 89
all 11392
imp 11393 89
imp 11394 89
all 11395
imp 11396 89
+ 397 2292
+ 399 2294
= 11398 11399
imp 11400 89
all 11401
imp 11402 89
imp 11403 89
all 11404
imp 11405 89
imp 11397 11406
all 11407
+ 397 2402
+ 399 2404
= 11409 11410
imp 11411 89
all 11412
imp 11413 89
imp 11414 89
all 11415
imp 11416 89
imp 11337 11417
all 11418
all 11419
spec 411 348 2238
spec 11420 1 11421
spec 11408 10370 11422
spec 11389 413 11423
imp 10903 10371
+ 2246 5
= 11426 2045
imp 11427 89
all 11428
imp 11429 89
imp 11430 89
imp 2354 11431
imp 11432 89
imp 2582 11433
imp 11434 89
imp 11425 11435
imp 11436 89
+ 17 2355
= 11438 11371
imp 11439 89
all 11440
imp 11441 89
imp 11442 89
all 11443
imp 11444 89
imp 11437 11445
= 1 2045
imp 320 11447
= 331 9592
imp 11449 89
all 11450
imp 11451 89
imp 11452 89
imp 330 11453
imp 11454 89
imp 326 11455
imp 11456 89
imp 11448 11457
imp 11458 89
imp 11459 9671
all 11460
spec 566 10370 2238
spec 11461 348 11462
spec 11446 1 11463
mp 11206 11464 2238
mp 11370 11424 11465
mp 11272 11361 11466
* 897 348
+ 11468 1762
= 11438 11469
imp 11470 89
all 11471
imp 11472 89
imp 11473 89
all 11474
imp 11475 89
* 414 17
* 4828 127
= 11478 1
* 5 9205
* 897 399
= 1 11481
= 11481 1
* 5 1834
* 17 1768
= 11485 70
* 1 897
= 2246 11487
spec 66 413 2238
spec 11488 17 11489
refl 11484
law 11491
subst 11486 1834 9205 11490 11492
* 1189 17
* 17 897
* 11495 1
* 17 2246
= 11496 11497
spec 10444 413 10445
spec 11498 17 11499
= 11478 1310
spec 11488 5 11489
refl 11477
law 11503
subst 11501 414 1189 11502 11504
= 1 11478
* 4828 1
* 897 70
= 11507 11508
* 2355 1
* 1042 59
= 11510 11511
all 11512
spec 86 413 2238
spec 11513 5 11514
spec 11509 17 11515
subst 11506 11477 11329 11516 11504
subst 11483 11477 11494 11505 11517
subst 11483 11494 11484 11500 11518
subst 11483 11484 11480 11493 11519
refl 11329
law 11521
subst 11482 11329 11480 11520 11522
* 11495 127
= 11524 1
subst 11525 11484 11480 11493 11500
subst 11479 11494 11480 11526 11505
subst 11479 11480 11329 11523 11527
* 1042 127
+ 11529 1772
+ 413 2246
= 11530 11531
imp 11532 89
all 11533
imp 11534 89
imp 11535 89
all 11536
imp 11537 89
* 1075 142
+ 11539 2355
+ 897 1762
= 11540 11541
imp 11542 89
all 11543
imp 11544 89
imp 11545 89
all 11546
imp 11547 89
* 11539 17
+ 11549 2355
+ 4828 1762
= 11550 11551
imp 11552 89
all 11553
imp 11554 89
imp 11555 89
all 11556
imp 11557 89
imp 11548 11558
* 2305 348
+ 11560 2292
= 11561 2584
imp 11562 89
all 11563
imp 11564 89
imp 11565 89
all 11566
imp 11567 89
* 11560 17
+ 11569 2292
+ 383 2294
= 11570 11571
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
all 11576
imp 11577 89
imp 11568 11578
all 11579
+ 161 2402
+ 383 2404
= 11581 11582
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
all 11587
imp 11588 89
imp 11337 11589
all 11590
all 11591
spec 395 348 2238
spec 11592 414 11593
spec 11580 142 11594
spec 11559 17 11595
mp 11538 11596 2238
subst 11476 11477 11329 11528 11597
subst 11291 161 127 2238 11598
mp 11264 11467 11599
mp 11186 11255 11600
intro 11601
mp 11189 11241 11602
intro 11603
mp 11240 2238 11604
intro 11605
gen 11606
mp 11208 11225 11607
intro 11608
dne 11609
mp 11192 2238 11610
intro 11611
gen 11612
mp 11139 11179 11613
intro 11614
dne 11615
mp 11130 2238 11616
intro 11617
gen 11618
mp 1478 2238 11619
intro 11620
dne 11621
intro 11622
intro 11623
intro 11624
gen 11625
gen 11626
gen 11627
gen 11628
mp 1855 11116 11629
intro 11630
+ 1768 1834
+ 1772 416
+ 11633 142
= 11632 11634
imp 11635 89
all 11636
imp 11637 89
imp 11638 89
all 11639
imp 11640 89
imp 11641 89
all 11642
imp 11643 89
imp 11644 89
all 11645
imp 11646 89
imp 1646 11647
+ 11529 1792
+ 2355 351
+ 11650 142
= 11649 11651
imp 11652 89
all 11653
imp 11654 89
imp 11655 89
all 11656
imp 11657 89
imp 11658 89
all 11659
imp 11660 89
imp 11661 89
all 11662
imp 11663 89
imp 10992 11664
all 11665
spec 1816 17 2238
spec 11666 5 11667
spec 11648 1 11668
mp 1744 11669 2238
= 1835 8570
imp 11671 89
all 11672
imp 11673 89
imp 11674 89
all 11675
imp 11676 89
imp 11677 89
all 11678
imp 11679 89
imp 11139 89
= 11140 11531
imp 11682 89
all 11683
imp 11684 89
imp 11685 89
all 11686
imp 11687 89
imp 11688 89
all 11689
imp 11690 89
= 11226 11541
imp 11692 89
all 11693
imp 11694 89
imp 11695 89
all 11696
imp 11697 89
imp 11698 89
all 11699
imp 11700 89
= 413 208
imp 11702 89
all 11703
spec 251 348 2238
mp 2540 11705 2238
* 2305 17
+ 11707 2292
+ 1042 2294
= 11708 11709
imp 11710 89
all 11711
imp 11712 89
imp 11713 89
all 11714
imp 11715 89
imp 11716 89
all 11717
imp 11718 89
+ 413 397
* 1075 11720
+ 11721 2355
= 11722 11541
imp 11723 89
all 11724
imp 11725 89
imp 11726 89
all 11727
imp 11728 89
+ 142 5114
spec 11717 11730 2238
+ 348 10149
* 1042 11732
* 897 142
+ 11733 11734
= 11735 11531
imp 11736 89
all 11737
imp 11738 89
spec 11727 127 2238
* 897 11730
+ 11741 1791
+ 4828 5
* 413 11743
+ 348 11744
= 11742 11745
spec 11737 11743 2238
= 11735 1
+ 11734 1791
* 2246 17
+ 11749 11750
+ 1757 11734
* 2355 127
+ 11752 11753
= 11754 1
+ 11117 348
+ 11756 11750
+ 11529 5114
+ 11758 413
+ 11759 11753
+ 11529 17
* 1 11761
+ 413 11762
= 11760 11763
refl 413
law 11765
subst 4897 413 208 2238 11766
* 6 17
+ 11529 11768
+ 11769 413
+ 11770 11753
= 11771 1
* 1 11495
+ 11495 348
+ 5 11774
+ 11773 11775
+ 64 11776
* 208 11743
+ 348 11778
* 6 11761
+ 413 11780
= 1 11781
= 11781 1
+ 5 11495
+ 11773 11784
+ 64 11785
+ 348 11786
* 127 1042
* 5 11788
+ 17 11788
+ 11789 11790
+ 10370 11791
+ 413 11792
= 11793 1
+ 348 11785
+ 64 11795
+ 413 11791
+ 10370 11797
+ 10370 1
= 11798 11799
= 11797 1
+ 348 11784
+ 11773 11802
+ 413 11790
+ 11789 11804
+ 11789 1
= 11805 11806
= 11804 1
+ 348 11495
+ 5 11809
+ 413 11788
+ 17 11811
= 11812 25
+ 1 413
= 8781 11814
spec 15 348 2238
spec 11815 11495 11816
refl 11810
law 11818
subst 11813 11809 11774 11817 11819
+ 413 25
+ 17 8781
= 11821 11822
+ 897 8
+ 5 9453
= 11824 11825
all 11826
spec 34 348 2238
spec 11827 5 11828
spec 11823 11495 11829
subst 11808 11810 11775 11820 11830
refl 11803
law 11832
subst 11807 11802 11775 11831 11833
+ 413 11806
+ 11789 8781
= 11835 11836
spec 11827 11773 11828
spec 11837 11784 11838
subst 11801 11803 11776 11834 11839
refl 11796
law 11841
subst 11800 11795 11776 11840 11842
+ 413 11799
+ 10370 8781
= 11844 11845
spec 11827 64 11828
spec 11846 11785 11847
subst 11794 11796 11777 11843 11848
= 11781 8781
= 11780 1
* 246 11784
* 2862 11790
= 11853 1
+ 64 11773
+ 11784 11855
+ 10370 11789
+ 11790 11857
= 11858 1
+ 11773 11495
+ 64 11860
+ 5 11861
+ 11789 11788
+ 10370 11863
+ 17 11864
= 11865 1
+ 5 11860
+ 64 11867
+ 17 11863
+ 10370 11869
= 11870 11799
+ 17 11806
+ 11789 25
= 11872 11873
+ 127 8
+ 5 128
= 11875 11876
all 11877
spec 34 5 2238
spec 11878 11773 11879
spec 11874 11495 11880
refl 11868
law 11882
subst 11871 11867 11785 11881 11883
+ 17 11799
+ 10370 25
= 11885 11886
spec 11878 64 11879
spec 11887 11860 11888
subst 11866 11868 11786 11884 11889
+ 11495 11855
+ 5 11891
+ 11788 11857
+ 17 11893
= 11894 25
= 11893 1
+ 11495 11773
+ 64 11897
+ 11788 11789
+ 10370 11899
= 11900 11799
+ 11788 1
+ 1 11788
= 11902 11903
spec 15 11495 2238
spec 11904 11773 11905
refl 11898
law 11907
subst 11901 11897 11860 11906 11908
+ 11788 11799
+ 10370 11902
= 11910 11911
* 142 1075
+ 11913 8
+ 11913 1
+ 5 11915
= 11914 11916
all 11917
spec 34 11495 2238
spec 11918 64 11919
spec 11912 11773 11920
subst 11896 11898 11861 11909 11921
refl 11892
law 11923
subst 11895 11891 11861 11922 11924
+ 11790 1
+ 17 11902
= 11926 11927
= 174 11875
all 11929
spec 23 5 2238
spec 11930 11495 11931
spec 11928 11855 11932
subst 11859 11892 11862 11925 11933
subst 11859 11862 11786 11890 11934
* 51 11784
* 1 11784
+ 11936 11937
* 51 11790
* 5 11790
+ 11939 11940
= 11941 1
+ 11784 11937
+ 11790 11940
= 11944 11926
* 5 25
+ 10370 59
= 11946 11947
spec 74 1 2238
spec 73 5 11949
spec 11948 11495 11950
refl 11943
law 11952
subst 11945 11937 11855 11951 11953
+ 1 11940
= 11941 11955
= 11939 1
* 51 11495
+ 590 11958
* 51 11788
+ 8435 11960
= 11961 1
+ 5 11958
+ 17 11960
= 11964 25
spec 56 11495 2238
refl 11963
law 11967
subst 11965 11958 11495 11966 11968
+ 1 11960
= 11961 11970
spec 56 5 2238
refl 11959
law 11973
subst 11971 590 5 11972 11974
subst 11962 11963 11784 11969 11975
* 51 25
+ 8435 55
= 11977 11978
spec 3131 5 3132
spec 11979 11495 11980
subst 11957 11959 11784 11976 11981
refl 11938
law 11983
subst 11956 11936 11784 11982 11984
subst 11942 11943 11856 11954 11985
spec 3173 1 3174
spec 3172 11784 11987
subst 11854 11938 11856 11986 11988
subst 11854 11856 11786 11935 11989
* 246 11743
* 2862 11761
= 11992 3170
= 11761 1
+ 11495 5
spec 11904 5 11905
= 11761 42
* 1 1042
= 1762 11998
spec 66 897 2238
spec 11999 17 12000
refl 11743
law 12002
subst 11997 4828 11495 12001 12003
subst 11994 11995 11784 11996 12004
refl 11991
law 12006
subst 11993 11743 11784 12005 12007
= 11780 11762
= 6 1
+ 1 51
spec 15 1 2238
spec 14 51 12012
+ 5 51
= 1 12014
= 12014 1
s 6980
s 9027
= 12018 208
add0 1
law 12020
refl 12017
law 12022
subst 12019 6980 1 12021 12023
addS 1 0
law 12025
subst 12016 12017 208 12024 12026
refl 12011
law 12028
subst 12015 12011 208 12027 12029
subst 12010 12011 246 12013 12030
refl 11778
law 12032
subst 12009 208 246 12031 12033
subst 11851 11991 11852 12008 12034
subst 11851 11852 11786 11990 12035
refl 11779
law 12037
subst 11850 11778 11786 12036 12038
subst 11783 11787 11777 11849 12039
subst 11782 11779 11777 12040 12038
+ 64 11775
+ 12042 11773
+ 11788 413
+ 17 12044
+ 10370 12045
+ 12046 11789
= 12047 1
+ 11775 11773
+ 64 12049
+ 12045 11789
+ 10370 12051
= 12052 11799
= 12051 1
+ 11773 11774
+ 5 12055
spec 11874 11774 11880
+ 11774 11773
+ 5 12058
+ 12044 11789
+ 17 12060
= 12061 25
= 12060 1
+ 11773 348
+ 11495 12064
+ 11788 11806
+ 11789 11902
= 12066 12067
spec 11918 11773 11919
spec 12068 348 12069
+ 348 11773
+ 11495 12071
+ 413 11789
+ 11788 12073
= 12074 11902
spec 11815 11773 11816
refl 12072
law 12077
subst 12075 12071 12064 12076 12078
+ 12044 1
+ 11788 8781
= 12080 12081
+ 11913 5
+ 12083 1
= 12084 11914
all 12085
spec 23 11495 2238
spec 12086 348 12087
spec 12082 11773 12088
subst 12063 12072 12065 12079 12089
subst 12063 12065 12055 12070 12090
refl 12059
law 12092
subst 12062 12058 12055 12091 12093
+ 12045 1
+ 17 12080
= 12095 12096
spec 11930 11774 11931
spec 12097 11773 12098
subst 12054 12059 12056 12094 12099
subst 12054 12056 11776 12057 12100
refl 12050
law 12102
subst 12053 12049 11776 12101 12103
+ 12046 1
+ 10370 12095
= 12105 12106
+ 399 5
+ 12108 1
+ 399 8
= 12109 12110
all 12111
spec 23 64 2238
spec 12112 11775 12113
spec 12107 11773 12114
subst 12048 12050 11777 12104 12115
+ 12042 11750
+ 12046 11753
= 12118 12105
= 11753 1
* 11487 17
* 1264 127
= 12122 1
* 1 4828
* 5 11529
= 12125 59
refl 12124
law 12127
subst 12126 4828 11495 12001 12128
* 1264 1
* 5 1762
= 12130 12131
spec 85 897 10546
spec 12132 17 12133
subst 12123 12124 11773 12129 12134
= 11753 1310
spec 11999 1 12000
refl 11750
law 12138
subst 12136 2246 11487 12137 12139
subst 12120 12121 11773 12135 12140
refl 12117
law 12142
subst 12119 11750 11773 12141 12143
+ 1 11753
= 11771 12145
* 208 5
+ 4828 12147
+ 12148 348
= 11770 1
+ 64 11784
+ 12151 348
+ 10370 11790
+ 12153 413
= 12154 1
+ 11784 348
+ 64 12156
+ 11790 413
+ 10370 12158
= 12159 11799
spec 11928 348 11932
refl 12157
law 12162
subst 12160 12156 11775 12161 12163
+ 12153 1
+ 10370 11926
= 12165 12166
spec 12112 11784 12113
spec 12167 348 12168
subst 12155 12157 12042 12164 12169
= 11770 11814
= 11769 1
+ 64 5
+ 11495 12173
+ 10370 17
+ 11788 12175
= 12176 1
+ 64 11995
+ 11788 17
+ 10370 12179
= 12180 11799
refl 12178
law 12182
subst 12181 11995 11784 11996 12183
spec 11912 5 11920
subst 12177 12178 12151 12184 12185
+ 11495 12147
+ 11788 11768
= 12188 11902
= 11768 1
* 246 5
* 2862 17
= 12192 1
+ 5 64
spec 15 5 2238
spec 8547 64 12195
+ 590 64
+ 8435 10370
+ 1 10370
= 12198 12199
refl 12197
law 12201
subst 12200 590 5 11972 12202
spec 3172 5 11987
subst 12193 12197 12194 12203 12204
subst 12193 12194 12173 12196 12205
= 11768 5114
refl 12147
law 12208
subst 12207 208 246 12031 12209
subst 12190 12191 12173 12206 12210
refl 12187
law 12212
subst 12189 12147 12173 12211 12213
+ 1 11768
= 11769 12215
refl 12148
law 12217
subst 12216 4828 11495 12001 12218
subst 12172 12187 12174 12214 12219
subst 12172 12174 12151 12186 12220
refl 12149
law 12222
subst 12171 12148 12151 12221 12223
subst 12150 12152 12042 12170 12224
+ 12149 11750
refl 12226
law 12227
subst 12146 12149 12042 12225 12228
subst 11772 12117 12043 12144 12229
subst 11772 12043 11777 12116 12230
subst 11772 11777 11779 12041 12231
subst 11764 208 413 11767 12232
= 11754 12145
refl 11751
law 12235
subst 12234 11749 11756 2238 12236
subst 11755 11757 11745 12233 12237
+ 8330 8355
+ 11773 12239
= 1 11754
+ 12239 11773
+ 8355 10133
+ 12243 11789
= 12244 1
+ 11773 8355
+ 8330 12246
+ 8355 11806
+ 8355 1
+ 11789 12249
= 12248 12250
+ 10133 8
+ 10133 1
+ 5 12253
= 12252 12254
all 12255
spec 34 8330 2238
spec 12256 11773 12257
spec 12251 8355 12258
+ 8355 11773
+ 8330 12260
+ 10133 11789
+ 8355 12262
= 12263 12249
+ 1 10133
= 12253 12265
spec 15 8355 2238
spec 12266 11773 12267
refl 12261
law 12269
subst 12264 12260 12246 12268 12270
+ 12243 1
+ 8355 12253
= 12272 12273
+ 10133 5
+ 12275 1
= 12276 12252
all 12277
spec 23 8330 2238
spec 12278 8355 12279
spec 12274 11773 12280
subst 12245 12261 12247 12271 12281
subst 12245 12247 12240 12259 12282
+ 12239 11750
+ 12243 11753
= 12285 12272
refl 12284
law 12287
subst 12286 11750 11773 12141 12288
= 11752 1
+ 8355 8330
spec 12266 8330 12267
+ 8355 1791
+ 10133 11734
= 12294 12253
spec 11488 127 11489
refl 12293
law 12297
subst 12295 1791 8330 12296 12298
+ 1 11734
= 11752 12300
spec 11999 142 12000
refl 11749
law 12303
subst 12301 11734 8355 12302 12304
subst 12290 12293 12291 12299 12305
subst 12290 12291 12239 12292 12306
subst 12234 11749 12239 12307 12236
subst 11755 12284 12242 12289 12308
subst 11755 12242 12240 12283 12309
subst 12241 11751 12240 12310 12236
+ 12246 8330
+ 11789 10133
+ 12313 8355
= 12314 1
+ 11773 12291
+ 10133 8355
+ 11789 12317
= 12318 11806
refl 12316
law 12320
subst 12319 12291 12239 12292 12321
+ 12313 1
+ 11789 12253
= 12323 12324
* 17 11913
+ 12326 5
+ 12327 1
+ 12326 8
= 12328 12329
all 12330
spec 23 11773 2238
spec 12331 8355 12332
spec 12325 8330 12333
subst 12315 12316 12240 12322 12334
+ 12246 1791
+ 12313 11734
= 12337 12323
refl 12336
law 12339
subst 12338 1791 8330 12296 12340
= 11735 12300
= 11733 1
+ 5114 142
* 897 12344
+ 10149 348
* 1042 12346
= 12347 1
* 897 5114
+ 12349 11734
* 1042 10149
+ 12351 1757
= 12352 1
+ 11773 11734
+ 11789 1757
= 12355 11806
refl 12354
law 12357
subst 12356 11734 8355 12302 12358
+ 1 1757
= 12352 12360
= 12351 1
= 1 11753
* 2292 1
* 1075 59
= 12364 12365
all 12366
spec 86 897 2238
spec 12367 1 12368
spec 11512 17 12369
subst 12363 11750 12349 12370 12139
subst 12362 11750 12121 12140 12371
subst 12362 12121 12124 12134 12372
subst 12362 12124 11773 12129 12373
refl 12350
law 12375
subst 12361 12349 11773 12374 12376
subst 12353 12354 12246 12359 12377
+ 10149 1
* 1042 12379
+ 12351 1762
= 12380 12381
* 1075 8
+ 2292 2294
= 12383 12384
all 12385
spec 74 897 2238
spec 12386 5114 12387
spec 12382 142 12388
subst 12348 12350 12246 12378 12389
= 11733 1762
spec 9215 5114 9216
refl 11741
law 12393
subst 12391 11730 12344 12392 12394
subst 12343 12345 12246 12390 12395
refl 11742
law 12397
subst 12342 11741 12246 12396 12398
subst 11748 12336 12312 12341 12399
subst 11748 12312 12240 12335 12400
subst 11748 12240 11751 12311 12401
subst 11748 11751 11745 12238 12402
mp 11746 11747 12403
intro 12404
mp 11739 11740 12405
intro 12406
mp 11729 11731 12407
intro 12408
mp 11719 2238 12409
intro 12410
gen 12411
mp 11704 11706 12412
intro 12413
dne 12414
mp 11701 2238 12415
intro 12416
gen 12417
mp 1798 2238 12418
intro 12419
dne 12420
mp 11691 2238 12421
intro 12422
gen 12423
mp 1801 2238 12424
intro 12425
dne 12426
mp 11681 2238 12427
intro 12428
gen 12429
mp 1804 2238 12430
intro 12431
dne 12432
mp 11680 2238 12433
intro 12434
gen 12435
mp 1807 11670 12436
intro 12437
dne 12438
intro 12439
intro 12440
gen 12441
gen 12442
gen 12443
mp 1833 11631 12444
intro 12445
imp 8755 11648
imp 8771 11665
all 12448
= 128 413
imp 12450 89
all 12451
imp 12452 89
imp 12453 1809
all 12454
all 12455
spec 1813 17 2238
spec 12456 17 12457
spec 12449 5 12458
spec 12447 1 12459
mp 8751 12460 8800
mp 1744 12461 2238
intro 12462
gen 12463
gen 12464
gen 12465
mp 1817 12446 12466
intro 12467
imp 10800 1809
all 12469
all 12470
all 12471
imp 1813 12472
all 12473
= 128 0
imp 12475 89
all 12476
imp 12477 89
imp 12478 1809
all 12479
all 12480
all 12481
ind 1813
* 348 0
+ 12484 161
+ 349 568
+ 12486 127
= 12485 12487
imp 12488 89
all 12489
imp 12490 89
imp 12491 89
all 12492
imp 12493 89
imp 12494 89
all 12495
imp 12496 89
spec 1806 0 2238
* 142 0
* 127 51
+ 12499 12500
+ 523 302
+ 12502 17
= 12501 12503
imp 12504 89
all 12505
imp 12506 89
imp 12507 89
all 12508
imp 12509 89
spec 12495 51 2238
* 127 0
+ 12512 9977
+ 12512 70
+ 12514 5
= 12513 12515
imp 12516 89
all 12517
imp 12518 89
spec 12508 0 2238
* 5 51
+ 8489 12521
+ 8489 8497
+ 12523 1
= 12522 12524
spec 12517 0 2238
+ 12512 8489
+ 12527 1
= 12513 12528
imp 876 10737
all 12530
imp 12531 89
imp 10736 12532
imp 12533 89
imp 12534 89
imp 1628 12535
imp 12536 89
imp 759 803
imp 1930 12538
all 12539
imp 12540 89
imp 1624 12541
imp 12542 89
imp 12543 89
imp 9957 12544
imp 12545 89
imp 10839 119
imp 12546 12547
all 12548
imp 2552 1629
all 12550
imp 12551 89
imp 1628 12552
imp 12553 89
imp 12554 89
imp 9889 12555
imp 12556 89
imp 2552 1638
all 12558
imp 12559 89
imp 803 12560
imp 12561 89
imp 12562 89
imp 1930 12563
imp 12564 89
imp 12565 119
imp 12557 12566
all 12567
all 12568
spec 1651 17 2238
spec 12569 5 12570
spec 12549 1 12571
spec 1648 5 12572
mp 1744 12573 2238
= 302 127
imp 12575 89
all 12576
imp 12577 89
imp 876 876
imp 697 12579
all 12580
imp 12581 89
imp 12578 12582
imp 12583 89
imp 12584 89
imp 1675 12585
imp 12586 89
spec 1656 17 2238
mp 12478 12588 2238
refl 17
law 12590
subst 296 17 0 12589 12591
spec 1666 5 2238
subst 12587 0 17 12592 12593
mp 12537 12574 12594
subst 1591 1 5 12595 8902
= 12513 1
+ 12523 5
+ 12527 17
= 1 12599
= 12599 1
+ 0 5
spec 3 5 2238
= 12599 42
= 12527 1
+ 0 0
add0 0
law 12607
+ 0 8497
+ 0 8489
= 12610 2
mul0 5
law 12612
refl 12609
law 12614
subst 12611 8497 0 12613 12615
+ 1 8489
= 12527 12617
mul0 17
law 12619
refl 12523
law 12621
subst 12618 8489 0 12620 12622
subst 12605 12609 12606 12616 12623
subst 12605 12606 0 12608 12624
refl 12598
law 12626
subst 12604 12523 0 12625 12627
subst 12601 12602 5 12603 12628
subst 12600 12598 5 12629 12627
+ 0 12521
+ 0 9977
= 12632 2
spec 53 5 2238
refl 12631
law 12635
subst 12633 12521 5 12634 12636
+ 1 9977
= 12513 12638
refl 12522
law 12640
subst 12639 8489 0 12620 12641
subst 12597 12631 12602 12637 12642
subst 12597 12602 5 12603 12643
subst 12597 5 12598 12630 12644
subst 12529 5 1 12596 12645
mp 12525 12526 12646
intro 12647
mp 12519 12520 12648
intro 12649
mp 12510 12511 12650
intro 12651
mp 12497 12498 12652
intro 12653
intro 12654
intro 12655
gen 12656
gen 12657
gen 12658
mp 12482 12483 12659
imp 1865 321
+ 568 5
= 12662 127
imp 12663 89
all 12664
imp 12665 89
imp 12666 89
imp 455 12667
imp 12668 89
imp 751 12669
imp 12670 89
imp 12661 12671
imp 12672 89
imp 12673 89
all 12674
spec 2237 17 2239
+ 11633 348
= 11632 12677
imp 12678 89
all 12679
imp 12680 89
imp 12681 89
all 12682
imp 12683 89
imp 12684 89
all 12685
imp 12686 89
imp 12687 89
all 12688
imp 12689 89
+ 11529 4828
+ 2355 2246
+ 12692 413
= 12691 12693
imp 12694 89
all 12695
imp 12696 89
imp 12697 89
all 12698
imp 12699 89
imp 12700 89
all 12701
imp 12702 89
imp 12703 89
all 12704
imp 12705 89
imp 890 12664
imp 12707 89
+ 434 1760
+ 349 1762
+ 12710 413
= 12709 12711
imp 12712 89
all 12713
imp 12714 89
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
all 12722
imp 803 10038
all 12724
imp 12725 89
imp 1922 12726
imp 12727 89
imp 12728 89
imp 671 12729
imp 12730 89
= 128 897
imp 12732 89
all 12733
imp 12734 89
imp 876 10883
all 12736
imp 12737 89
imp 1930 12738
imp 12739 89
imp 12740 89
imp 803 12741
imp 12742 89
+ 1791 4448
+ 414 2294
+ 12745 142
= 12744 12746
imp 12747 89
all 12748
imp 12749 89
imp 12750 89
all 12751
imp 12752 89
imp 12753 89
all 12754
imp 12755 89
imp 12756 89
all 12757
imp 12758 89
imp 12743 12759
imp 12735 12760
= 143 1042
imp 12762 89
all 12763
imp 12764 89
+ 1768 1792
+ 1772 351
+ 12767 142
= 12766 12768
imp 12769 89
all 12770
imp 12771 89
imp 12772 89
all 12773
imp 12774 89
imp 12775 89
all 12776
imp 12777 89
imp 12778 89
all 12779
imp 12780 89
imp 10687 12781
imp 12765 12782
all 12783
= 128 1075
imp 12785 89
all 12786
imp 12787 89
imp 12788 1809
all 12789
all 12790
spec 12791 5 2238
spec 12784 142 12792
spec 12761 17 12793
= 508 6
imp 12795 89
all 12796
imp 12797 89
imp 12798 136
spec 681 5 2238
spec 12799 348 12800
= 8756 1141
imp 12802 89
all 12803
imp 12804 89
= 508 413
imp 12806 89
all 12807
imp 12808 89
= 8781 5
imp 12810 89
all 12811
imp 12812 89
imp 12813 3871
imp 12809 12814
spec 3884 142 3885
spec 12815 488 12816
mp 890 12817 2238
mp 12805 12818 2238
mp 1145 12801 12819
mp 10786 12794 12820
= 415 8580
imp 12822 89
all 12823
imp 12824 89
imp 12825 89
all 12826
imp 12827 89
+ 142 2246
= 9274 12829
imp 12830 89
all 12831
imp 12832 89
imp 12833 89
all 12834
imp 12835 89
imp 1930 10883
all 12837
imp 12838 89
imp 1930 12839
imp 12840 89
imp 12841 89
imp 759 12842
imp 12843 89
imp 12844 12743
imp 12836 12845
+ 897 2355
= 12847 11043
imp 12848 89
all 12849
imp 12850 89
imp 12851 89
all 12852
imp 12853 89
imp 2552 10917
all 12855
imp 12856 89
imp 2552 12857
imp 12858 89
imp 12859 89
imp 1930 12860
imp 12861 89
imp 12862 10925
imp 12854 12863
all 12864
imp 2608 697
imp 876 12866
all 12867
imp 12868 89
imp 2569 12869
imp 12870 89
imp 12871 89
imp 803 12872
imp 12873 89
imp 803 12866
all 12875
imp 12876 89
imp 2569 12877
imp 12878 89
imp 12879 89
imp 697 12880
imp 12881 89
imp 12874 12882
imp 11397 12883
all 12884
all 12885
spec 1734 142 2238
spec 12886 127 12887
spec 12865 5 12888
spec 12846 17 12889
= 425 11013
imp 12891 89
all 12892
imp 12893 89
imp 12894 89
all 12895
imp 12896 89
= 9002 5389
imp 12898 89
all 12899
imp 12900 89
imp 12901 89
all 12902
imp 12903 89
= 11362 12829
imp 12905 89
all 12906
imp 12907 89
imp 12908 89
all 12909
imp 12910 89
imp 12904 12911
= 11438 11043
imp 12913 89
all 12914
imp 12915 89
imp 12916 89
all 12917
imp 12918 89
imp 5411 12919
all 12920
spec 1708 142 2238
spec 12921 5 12922
spec 12912 127 12923
imp 10312 5138
+ 351 17
= 12926 142
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
imp 890 12931
imp 12932 89
imp 2067 12933
imp 12934 89
imp 12925 12935
imp 12936 89
imp 10316 5288
= 11195 348
imp 12939 89
all 12940
imp 12941 89
imp 12942 89
imp 2244 12943
imp 12944 89
imp 2540 12945
imp 12946 89
imp 12938 12947
imp 12948 89
= 11362 11531
imp 12950 89
all 12951
imp 12952 89
imp 12953 89
all 12954
imp 12955 89
imp 12949 12956
spec 5324 142 5325
spec 12957 5 12958
mp 12937 12959 2238
mp 12897 12924 12960
mp 12828 12890 12961
imp 10899 12844
imp 11160 10925
all 12964
spec 1755 142 2238
spec 12965 127 12966
spec 12963 17 12967
mp 1939 12968 2238
mp 10046 12962 12969
mp 12731 12821 12970
+ 11273 1760
+ 2292 1762
+ 12973 897
= 12972 12974
imp 12975 89
all 12976
imp 12977 89
imp 12978 89
all 12979
imp 12980 89
imp 12981 89
all 12982
imp 12983 89
imp 12984 89
all 12985
imp 12986 89
+ 4839 4448
+ 2402 2294
+ 12989 1042
= 12988 12990
imp 12991 89
all 12992
imp 12993 89
imp 12994 89
all 12995
imp 12996 89
imp 12997 89
all 12998
imp 12999 89
imp 13000 89
all 13001
imp 13002 89
+ 4446 11707
+ 2508 2404
+ 13005 1075
= 13004 13006
imp 13007 89
all 13008
imp 13009 89
imp 13010 89
all 13011
imp 13012 89
imp 13013 89
all 13014
imp 13015 89
imp 13016 89
all 13017
imp 13018 89
* 2261 17
+ 4468 13020
+ 3791 2510
+ 13022 2305
= 13021 13023
imp 13024 89
all 13025
imp 13026 89
imp 13027 89
all 13028
imp 13029 89
imp 13030 89
all 13031
imp 13032 89
imp 13033 89
all 13034
imp 13035 89
+ 348 11734
* 2261 13037
+ 13038 11707
= 13039 13006
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
all 13044
imp 13045 89
imp 13046 89
all 13047
imp 13048 89
spec 13034 1697 2238
+ 142 1791
* 2305 13051
* 1075 348
+ 13052 13053
= 13054 12990
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
spec 13047 127 2238
+ 127 1792
* 1075 13063
* 1042 142
+ 13064 13065
+ 5 5166
* 1075 13067
+ 13068 1762
+ 13069 897
= 13066 13070
imp 13071 89
all 13072
imp 13073 89
+ 1 513
spec 13059 13075 2238
* 1042 1697
+ 13077 1768
* 1042 13075
+ 13079 1772
+ 13080 413
= 13078 13081
spec 13072 5 2238
+ 13065 348
= 13084 897
+ 13053 413
= 13086 1042
* 413 142
+ 13088 11273
+ 1834 2294
+ 13090 897
= 13089 13091
+ 1 5166
* 1075 13093
+ 13094 1760
+ 13095 897
= 13066 13096
imp 13092 13097
imp 13087 13098
* 2305 413
+ 13100 897
= 13101 1075
+ 11468 11301
+ 1772 2404
+ 13104 1042
= 13103 13105
* 2305 8983
+ 13107 13053
+ 1 5184
* 2305 13109
+ 13110 2292
+ 13111 1042
= 13108 13112
imp 13106 13113
imp 13102 13114
all 13115
* 2261 897
+ 13117 1042
= 13118 2305
* 1042 413
+ 13120 13020
+ 2355 2510
+ 13122 1075
= 13121 13123
* 2261 11362
+ 13125 13100
+ 1 4591
* 2261 13127
+ 13128 2402
+ 13129 1075
= 13126 13130
imp 13124 13131
imp 13119 13132
all 13133
all 13134
* 2371 1042
+ 13136 1075
= 13137 2261
* 2371 17
+ 11273 13139
+ 2292 3793
+ 13141 2305
= 13140 13142
* 2371 11438
+ 13144 4446
+ 1 11529
* 2371 13146
+ 13147 2508
+ 13148 2305
= 13145 13149
imp 13143 13150
imp 13138 13151
all 13152
all 13153
all 13154
* 2477 1075
+ 13156 142
= 13157 2371
* 2477 17
+ 513 13159
* 2477 1
+ 523 13161
+ 13162 2261
= 13160 13163
* 2477 2293
+ 13165 4468
+ 1 11273
* 2477 13167
+ 13168 3791
+ 13169 2261
= 13166 13170
imp 13164 13171
imp 13158 13172
all 13173
all 13174
all 13175
all 13176
* 3760 348
+ 13178 142
= 13179 2477
* 3760 17
+ 513 13181
* 3760 1
+ 523 13183
+ 13184 2371
= 13182 13185
* 3760 1766
* 2477 127
+ 13187 13188
* 3760 1770
* 2477 5
+ 13190 13191
+ 13192 2371
= 13189 13193
imp 13186 13194
imp 13180 13195
all 13196
all 13197
all 13198
all 13199
all 13200
* 4162 348
+ 13202 142
= 13203 3760
* 4162 17
+ 513 13205
* 4162 1
+ 523 13207
+ 13208 413
= 13206 13209
* 4162 1766
* 3760 127
+ 13211 13212
* 4162 1770
* 3760 5
+ 13214 13215
+ 13216 413
= 13213 13217
imp 13210 13218
imp 13204 13219
all 13220
all 13221
all 13222
all 13223
all 13224
all 13225
* 4209 348
+ 13227 142
= 13228 897
* 4209 17
+ 513 13230
* 4209 1
+ 523 13232
+ 13233 413
= 13231 13234
* 4209 1766
+ 13236 1768
* 4209 1770
+ 13238 1772
+ 13239 413
= 13237 13240
imp 13235 13241
imp 13229 13242
all 13243
all 13244
all 13245
all 13246
all 13247
all 13248
all 13249
spec 1785 1042 2238
spec 13250 897 13251
spec 13226 413 13252
spec 13201 142 13253
spec 13177 348 13254
spec 13155 127 13255
spec 13135 17 13256
spec 13116 5 13257
spec 13099 1 13258
mp 13085 13259 2238
mp 12712 13260 2238
mp 13082 13083 13261
intro 13262
mp 13074 13076 13263
intro 13264
mp 13061 13062 13265
intro 13266
mp 13049 13050 13267
intro 13268
mp 13036 2238 13269
intro 13270
gen 13271
mp 12714 2238 13272
intro 13273
dne 13274
mp 13019 2238 13275
intro 13276
gen 13277
mp 12717 2238 13278
intro 13279
dne 13280
mp 13003 2238 13281
intro 13282
gen 13283
mp 12720 2238 13284
intro 13285
dne 13286
mp 12987 2238 13287
intro 13288
gen 13289
mp 12723 12971 13290
intro 13291
dne 13292
intro 13293
mp 890 2238 2238
mp 12663 13295 2238
intro 13296
mp 12708 13294 13297
mp 12706 2238 13298
intro 13299
gen 13300
mp 12665 2238 13301
intro 13302
dne 13303
intro 13304
mp 12666 2238 2238
intro 13306
intro 13307
mp 12668 2238 13308
intro 13309
dne 13310
mp 12666 13305 13311
intro 13312
mp 455 2238 2238
intro 13314
intro 13315
mp 12668 2238 13316
intro 13317
dne 13318
mp 455 13313 13319
intro 13320
mp 12670 2238 2238
intro 13322
intro 13323
mp 12672 2238 13324
intro 13325
dne 13326
= 0 127
imp 13328 89
= 2 142
imp 13330 89
all 13331
imp 13332 89
spec 8009 127 8010
spec 112 127 2238
mp 13333 13334 13335
subst 206 0 127 2238 8015
mp 1865 2238 13337
intro 13338
mp 13329 13336 13339
mp 751 13327 13340
mp 12669 13321 13341
mp 12690 2238 13342
intro 13343
gen 13344
mp 12675 12676 13345
intro 13346
dne 13347
mp 1808 2238 13348
intro 13349
subst 296 17 0 2238 12591
subst 12587 0 17 13351 12593
mp 12537 12574 13352
subst 1591 1 5 13353 8902
subst 12529 5 1 13354 12645
mp 12525 12526 13355
intro 13356
mp 12519 12520 13357
intro 13358
mp 12510 12511 13359
intro 13360
mp 12497 12498 13361
intro 13362
mp 1808 2238 13363
intro 13364
mp 1913 13350 13365
intro 13366
dne 13367
intro 13368
intro 13369
gen 13370
gen 13371
gen 13372
intro 13373
gen 13374
mp 12474 12660 13375
mp 1814 12468 13376
intro 13377
+ 127 1834
* 1075 13379
+ 13380 8260
+ 5 13088
* 1075 13382
+ 13383 5114
+ 13384 897
= 13381 13385
* 1075 413
+ 13387 348
= 1 13388
refl 1758
law 13390
subst 13389 1758 897 2238 13391
refl 897
law 13393
subst 4546 897 1758 13392 13394
* 13388 142
+ 13380 13396
= 13397 1
* 1757 150
+ 1761 13399
* 1758 5
+ 1771 13401
+ 13402 413
+ 5166 11273
* 13387 148
+ 13404 13405
= 13406 1
+ 1764 13399
+ 1792 2292
+ 13409 897
+ 13410 13405
= 13411 1
* 5 10133
* 127 10133
+ 13414 413
+ 13413 13415
+ 10150 13416
+ 11998 13417
* 13388 17
+ 13383 13419
+ 13420 897
= 1 13421
= 13421 1
+ 13413 13414
+ 10150 13424
+ 11998 13425
+ 13426 413
* 413 1075
* 17 13428
* 142 13428
+ 13429 13430
+ 1940 13431
+ 1352 13432
+ 13433 897
= 13434 1
+ 13425 413
+ 11998 13436
+ 13432 897
+ 1352 13438
+ 1352 1
= 13439 13440
= 13438 1
+ 13424 413
+ 10150 13443
+ 13431 897
+ 1940 13445
+ 1940 1
= 13446 13447
+ 13431 1
+ 13430 1
+ 13429 13450
= 13449 13451
* 897 2305
* 127 13453
+ 13454 5
+ 13455 1
+ 13454 8
= 13456 13457
all 13458
spec 23 13413 2238
spec 13459 13414 13460
spec 13452 413 13461
refl 13444
law 13463
subst 13448 13443 13416 13462 13464
+ 13432 1
+ 1940 13449
= 13466 13467
+ 8330 5
+ 13469 1
+ 8330 8
= 13470 13471
all 13472
spec 23 10150 2238
spec 13473 13424 13474
spec 13468 413 13475
subst 13442 13444 13417 13465 13476
refl 13437
law 13478
subst 13441 13436 13417 13477 13479
+ 13433 1
+ 1352 13466
= 13481 13482
* 17 2305
+ 13484 5
+ 13485 1
+ 13484 8
= 13486 13487
all 13488
spec 23 11998 2238
spec 13489 13425 13490
spec 13483 413 13491
subst 13435 13437 13418 13480 13492
+ 1 897
= 13421 13494
= 13420 1
+ 11998 13414
+ 10150 13413
+ 13497 13498
+ 1352 13430
+ 1940 13429
+ 13500 13501
= 13502 1
+ 13414 13498
+ 11998 13504
+ 13430 13501
+ 1352 13506
= 13507 13440
= 13506 1
+ 13414 13413
+ 10150 13510
+ 13430 13429
+ 1940 13512
= 13513 13447
+ 1 13430
= 13450 13515
spec 15 13414 2238
spec 13516 13413 13517
refl 13511
law 13519
subst 13514 13510 13424 13518 13520
+ 13430 13447
+ 1940 13450
= 13522 13523
* 348 13453
+ 13525 8
+ 13525 1
+ 5 13527
= 13526 13528
all 13529
spec 34 13414 2238
spec 13530 10150 13531
spec 13524 13413 13532
subst 13509 13511 13425 13521 13533
refl 13505
law 13535
subst 13508 13504 13425 13534 13536
+ 13500 1
+ 1352 13450
= 13538 13539
spec 13489 13414 13490
spec 13540 13498 13541
subst 13503 13505 13426 13537 13542
+ 13497 13401
+ 13500 13419
= 13545 13538
= 13419 1
+ 142 10133
* 13548 5
+ 348 13428
* 13550 17
= 13551 1
* 10133 5
+ 523 13553
* 13428 17
+ 1792 13555
= 13556 1
+ 10150 13553
+ 1940 13555
= 13559 13447
= 13555 1
* 348 1264
* 17 1075
* 413 13563
= 13564 1
* 624 1042
* 9205 1
* 17 416
= 13567 13568
spec 10444 348 10445
spec 13569 1042 13570
* 349 1042
* 1834 1075
* 1 1075
= 13573 13574
refl 13572
law 13576
subst 13575 349 624 9219 13577
= 1 13573
* 413 70
= 10267 13580
* 1772 1
* 897 59
= 13582 13583
all 13584
spec 86 348 2238
spec 13585 5 13586
spec 13581 1042 13587
subst 13579 13572 13562 13588 13577
subst 13565 13572 13566 13578 13589
subst 13565 13566 13413 13571 13590
* 348 2355
* 413 4448
= 13593 416
= 2294 13574
spec 66 1042 2238
spec 13595 5 13596
refl 13592
law 13598
subst 13594 2355 1264 13597 13599
* 13428 1
* 413 2294
= 13601 13602
spec 13585 1042 13586
spec 13603 5 13604
subst 13561 13592 13562 13600 13605
subst 13561 13562 13413 13591 13606
refl 13558
law 13608
subst 13560 13553 13413 13607 13609
+ 1 13555
= 13556 13611
refl 13554
law 13613
subst 13612 523 10150 10472 13614
subst 13557 13558 13498 13610 13615
* 13550 1
+ 351 13601
= 13617 13618
+ 413 5
* 13620 1
+ 416 59
= 13621 13622
all 13623
spec 80 142 2238
spec 13624 10133 13625
spec 13619 5 13626
subst 13552 13554 13498 13616 13627
= 13419 5114
= 13388 1
+ 10133 142
+ 13428 1
+ 1 13428
= 13632 13633
spec 15 10133 2238
spec 13634 142 13635
= 13388 9214
spec 13595 348 13596
subst 13637 1757 10133 13638 13391
subst 13630 13631 13548 13636 13639
refl 13401
law 13641
subst 13629 1758 13548 13640 13642
subst 13547 13549 13498 13628 13643
refl 13544
law 13645
subst 13546 13401 13498 13644 13646
+ 1 13419
= 13420 13648
= 13383 1
+ 1 1149
* 1042 13651
+ 5 10117
* 1075 13653
= 13654 1
* 1042 1149
+ 1762 13656
* 1075 10117
+ 2292 13658
= 13659 1
+ 11998 13656
+ 1352 13658
= 13662 13440
= 13658 1
* 127 1757
* 142 13387
= 13666 568
refl 13665
law 13668
subst 13667 1757 10133 13638 13669
* 11788 348
* 11913 1
* 142 2294
= 13672 13673
spec 10462 1042 10463
spec 13674 348 13675
* 11529 348
* 11539 413
= 13678 9175
spec 13595 127 13596
refl 13677
law 13681
subst 13679 11529 11788 13680 13682
= 1 13678
* 11539 1
* 1075 568
= 13685 13686
* 2402 1
* 2305 59
= 13688 13689
all 13690
spec 86 1042 2238
spec 13691 127 13692
spec 13687 348 13693
subst 13684 13677 13656 13694 13682
subst 13664 13677 13671 13683 13695
subst 13664 13671 13665 13676 13696
subst 13664 13665 13414 13670 13697
refl 13661
law 13699
subst 13663 13656 13414 13698 13700
+ 1 13658
= 13659 13702
spec 13595 1 13596
refl 13657
law 13705
subst 13703 1762 11998 13704 13706
subst 13660 13661 13497 13701 13707
* 2305 8
+ 2402 2404
= 13709 13710
all 13711
spec 74 1042 2238
spec 13712 1 13713
spec 12385 1149 13714
subst 13655 13657 13497 13708 13715
= 13383 2294
= 13382 8
spec 9176 127 9177
refl 1770
law 13720
subst 13718 434 1149 13719 13721
refl 1771
law 13723
subst 13717 1770 13651 13722 13724
subst 13650 13652 13497 13716 13725
refl 13402
law 13727
subst 13649 1771 13497 13726 13728
subst 13496 13544 13499 13647 13729
subst 13496 13499 13426 13543 13730
refl 13403
law 13732
subst 13495 13402 13426 13731 13733
subst 13423 13427 13418 13493 13734
subst 13422 13403 13418 13735 13733
+ 10150 413
+ 11998 13737
+ 13738 13424
+ 1940 897
+ 1352 13740
+ 13741 13431
= 13742 1
+ 13737 13424
+ 11998 13744
+ 13740 13431
+ 1352 13746
= 13747 13440
= 13746 1
+ 413 13424
+ 10150 13750
+ 897 13431
+ 1940 13752
= 13753 13447
= 13752 1
+ 413 13414
+ 13413 13756
+ 897 13430
+ 13429 13758
+ 13429 1
= 13759 13760
= 9453 13494
spec 15 413 2238
spec 13762 13414 13763
refl 13757
law 13765
subst 13761 13756 13415 13764 13766
+ 897 13760
+ 13429 9453
= 13768 13769
+ 1042 8
+ 1042 1
+ 5 13772
= 13771 13773
all 13774
spec 34 413 2238
spec 13775 13413 13776
spec 13770 13414 13777
subst 13755 13757 13416 13767 13778
refl 13751
law 13780
subst 13754 13750 13416 13779 13781
+ 13740 1
+ 1940 9453
= 13783 13784
spec 13473 413 13474
spec 13785 13424 13786
subst 13749 13751 13417 13782 13787
refl 13745
law 13789
subst 13748 13744 13417 13788 13790
+ 13741 1
+ 1352 13783
= 13792 13793
spec 13489 13737 13490
spec 13794 13424 13795
subst 13743 13745 13418 13791 13796
+ 13738 13399
+ 13741 13405
= 13799 13792
= 13405 1
* 10133 2125
* 13428 2077
= 13803 1
* 10133 127
+ 13553 13805
* 13428 142
+ 13555 13807
= 13808 1
+ 13413 13805
+ 13429 13807
= 13811 13760
= 13807 1
* 348 11788
* 413 11913
= 13815 1
* 1149 1042
* 10117 1
* 142 416
= 13818 13819
spec 10462 348 10463
spec 13820 1042 13821
* 434 1042
* 13088 1075
= 13824 13574
refl 13823
law 13826
subst 13825 434 1149 13719 13827
= 1 13824
* 13088 1
* 413 568
= 13830 13831
spec 13585 127 13586
spec 13832 1042 13833
subst 13829 13823 13814 13834 13827
subst 13816 13823 13817 13828 13835
subst 13816 13817 13414 13822 13836
* 348 11529
* 413 11539
= 13839 416
refl 13838
law 13841
subst 13840 11529 11788 13680 13842
spec 13603 127 13604
subst 13813 13838 13814 13843 13844
subst 13813 13814 13414 13837 13845
refl 13810
law 13847
subst 13812 13805 13414 13846 13848
+ 1 13807
= 13808 13850
refl 13806
law 13852
subst 13851 13553 13413 13607 13853
subst 13809 13810 13424 13849 13854
* 13428 25
+ 13555 13601
= 13856 13857
* 13453 8
* 13453 5
* 13453 1
+ 13860 13861
= 13859 13862
all 13863
spec 74 10133 2238
spec 13864 5 13865
spec 13858 127 13866
subst 13804 13806 13424 13855 13867
* 10133 150
* 13428 148
= 13870 13601
spec 9158 5 9159
refl 13869
law 13873
subst 13871 150 2125 13872 13874
* 1 148
= 13405 13876
refl 13399
law 13878
subst 13877 1757 10133 13638 13879
subst 13801 13869 13802 13875 13880
subst 13801 13802 13424 13868 13881
refl 13798
law 13883
subst 13800 13399 13424 13882 13884
+ 1 13405
= 13411 13886
= 13410 1
+ 11998 10150
+ 13889 413
+ 1352 1940
+ 13891 1
+ 1352 13447
= 13892 13893
spec 13489 10150 13490
spec 13894 413 13895
= 13410 13494
= 13409 1
+ 10150 11998
+ 1 1940
= 13447 13900
spec 15 10150 2238
spec 13901 11998 13902
+ 10150 1762
+ 1940 2292
= 13905 13447
refl 13904
law 13907
subst 13906 1762 11998 13704 13908
+ 1 2292
= 13409 13910
refl 1763
law 13912
subst 13911 523 10150 10472 13913
subst 13898 13904 13899 13909 13914
subst 13898 13899 13889 13903 13915
refl 1764
law 13917
subst 13897 1763 13889 13916 13918
subst 13888 13890 13738 13896 13919
refl 13408
law 13921
subst 13887 1764 13738 13920 13922
subst 13412 13798 13739 13885 13923
subst 13412 13739 13418 13797 13924
subst 13412 13418 13403 13736 13925
= 13406 13886
refl 13400
law 13928
subst 13927 1761 1764 2238 13929
subst 13407 13408 13403 13926 13930
* 17 1042
+ 2045 13414
+ 13932 13933
+ 13413 13934
= 1 13406
+ 13932 2045
+ 13937 13424
* 127 1075
+ 13939 9592
+ 13940 13431
= 13941 1
+ 13413 13933
+ 13932 13943
+ 13939 13760
+ 13939 1
+ 13429 13946
= 13945 13947
* 142 2305
+ 13949 8
+ 13949 1
+ 5 13951
= 13950 13952
all 13953
spec 34 13932 2238
spec 13954 13413 13955
spec 13948 13933 13956
+ 2045 13424
+ 13932 13958
+ 9592 13431
+ 13939 13960
= 13961 13946
+ 9592 13760
+ 9592 1
+ 13429 13964
= 13963 13965
+ 9610 8
+ 9610 1
+ 5 13968
= 13967 13969
all 13970
spec 34 2045 2238
spec 13971 13413 13972
spec 13966 13414 13973
refl 13959
law 13975
subst 13962 13958 13943 13974 13976
+ 13940 1
+ 13939 13964
= 13978 13979
+ 13949 5
+ 13981 1
= 13982 13950
all 13983
spec 23 13932 2238
spec 13984 2045 13985
spec 13980 13424 13986
subst 13942 13959 13944 13977 13987
subst 13942 13944 13935 13957 13988
+ 13937 13399
+ 13940 13405
= 13991 13978
refl 13990
law 13993
subst 13992 13399 13424 13882 13994
= 13404 1
+ 2045 13932
+ 1 9592
= 13964 13998
spec 15 2045 2238
spec 13999 13932 14000
+ 2045 1760
+ 9592 11273
= 14003 13964
spec 13595 17 13596
refl 14002
law 14006
subst 14004 1760 13932 14005 14007
= 13404 13167
refl 1761
law 14010
subst 14009 513 2045 10484 14011
subst 13996 14002 13997 14008 14012
subst 13996 13997 13937 14001 14013
subst 13927 1761 13937 14014 13929
subst 13407 13990 13938 13995 14015
subst 13407 13938 13935 13989 14016
subst 13936 13400 13935 14017 13929
+ 13413 13932
+ 14019 13933
+ 13429 13939
+ 14021 1
= 14022 13947
spec 13459 13932 13460
spec 14023 13933 14024
* 1758 127
+ 14019 14026
+ 14021 13396
= 14028 14022
= 13396 1
* 13548 127
* 13550 142
= 14032 1
+ 513 13805
+ 5166 13807
= 14035 1
+ 2045 13805
+ 9592 13807
= 14038 13964
refl 14037
law 14040
subst 14039 13805 13414 13846 14041
= 14035 13850
refl 14034
law 14044
subst 14043 513 2045 10484 14045
subst 14036 14037 13933 14042 14046
spec 13619 127 13626
subst 14033 14034 13933 14047 14048
= 13396 8260
refl 14026
law 14051
subst 14050 1758 13548 13640 14052
subst 14030 14031 13933 14049 14053
refl 14027
law 14055
subst 14029 14026 13933 14054 14056
+ 1 13396
= 13397 14058
= 13380 1
+ 624 17
* 1042 14061
+ 9205 127
* 1075 14063
= 14064 1
* 1042 624
+ 14066 1760
* 1075 9205
+ 14068 11273
= 14069 1
+ 13413 1760
+ 13429 11273
= 14072 13760
refl 14071
law 14074
subst 14073 1760 13932 14005 14075
= 14069 13167
= 14068 1
* 5 1757
* 17 13387
= 14080 70
refl 14079
law 14082
subst 14081 1757 10133 13638 14083
* 1264 348
* 13563 1
* 17 2294
= 14086 14087
spec 10444 1042 10445
spec 14088 348 14089
* 2355 348
* 4448 413
= 14092 9175
refl 14091
law 14094
subst 14093 2355 1264 13597 14095
= 1 14092
* 4448 1
* 1075 70
= 14098 14099
spec 13691 5 13692
spec 14100 348 14101
subst 14097 14091 14066 14102 14095
subst 14078 14091 14085 14096 14103
subst 14078 14085 14079 14090 14104
subst 14078 14079 13413 14084 14105
refl 14067
law 14107
subst 14077 14066 13413 14106 14108
subst 14070 14071 14019 14076 14109
* 1075 9206
+ 14068 2294
= 14111 14112
spec 13712 624 13713
spec 14113 17 14114
subst 14065 14067 14019 14110 14115
= 13380 2294
= 13379 1
+ 17 624
spec 8550 624 8551
= 13379 128
refl 1766
law 14122
subst 14121 349 624 9219 14123
subst 14118 14119 14061 14120 14124
refl 1767
law 14126
subst 14117 1766 14061 14125 14127
subst 14060 14062 14019 14116 14128
+ 1767 14026
refl 14130
law 14131
subst 14059 1767 14019 14129 14132
subst 13398 14027 14020 14057 14133
subst 13398 14020 13935 14025 14134
subst 13398 13935 13400 14018 14135
subst 13398 13400 13403 13931 14136
subst 13386 1758 897 13395 14137
intro 14138
intro 14139
gen 14140
gen 14141
gen 14142
gen 14143
gen 14144
gen 14145
gen 14146
gen 14147
gen 14148
mp 1786 13378 14149
intro 14150
mp 1741 2238 2238
intro 14152
intro 14153
mp 1743 2238 14154
intro 14155
dne 14156
mp 697 2238 2238
intro 14158
intro 14159
mp 1740 14157 14160
intro 14161
dne 14162
mp 697 2238 14163
mp 803 2238 2238
intro 14165
intro 14166
mp 1743 2238 14167
intro 14168
dne 14169
mp 803 2238 14170
mp 1634 2238 2238
intro 14172
intro 14173
mp 1636 2238 14174
intro 14175
dne 14176
mp 1631 2238 2238
intro 14178
intro 14179
mp 1633 14177 14180
intro 14181
dne 14182
spec 1630 1 14183
mp 876 14184 2238
mp 803 14185 2238
intro 14186
intro 14187
gen 14188
mp 1746 14171 14189
intro 14190
mp 1749 14164 14191
intro 14192
intro 14193
gen 14194
gen 14195
gen 14196
mp 1756 14151 14197
intro 14198
+ 127 69
= 14200 9582
imp 14201 89
all 14202
imp 14203 89
imp 14204 89
all 14205
imp 14206 89
spec 1694 5 9590
+ 142 69
= 14209 9582
imp 14210 89
all 14211
imp 14212 89
imp 14213 89
all 14214
imp 14215 89
+ 142 70
= 14200 14217
imp 14218 89
all 14219
imp 14220 89
imp 14221 89
all 14222
imp 14223 89
+ 142 163
+ 348 302
= 14225 14226
imp 14227 89
all 14228
imp 14229 89
imp 14230 89
all 14231
imp 14232 89
+ 348 163
= 14234 2141
imp 14235 89
all 14236
imp 14237 89
imp 14238 89
all 14239
imp 14240 89
= 14225 2141
imp 14242 89
all 14243
imp 14244 89
imp 14245 89
all 14246
imp 14247 89
imp 14241 14248
imp 14233 14249
+ 348 523
= 14251 1698
imp 14252 89
all 14253
imp 14254 89
imp 14255 89
all 14256
imp 14257 89
= 14251 574
imp 14259 89
all 14260
imp 14261 89
imp 14262 89
all 14263
imp 14264 89
imp 581 14265
imp 14258 14266
all 14267
spec 379 5 9654
spec 14268 17 14269
spec 14250 0 14270
+ 127 70
= 14209 14272
imp 14273 89
all 14274
imp 14275 89
imp 14276 89
all 14277
imp 14278 89
= 555 14226
imp 14280 89
all 14281
imp 14282 89
imp 14283 89
all 14284
imp 14285 89
imp 14241 14286
spec 1707 17 9673
spec 14287 5 14288
imp 8873 14241
imp 9957 14290
= 302 413
imp 14292 89
all 14293
imp 14294 89
= 8839 5389
imp 14296 89
all 14297
imp 14298 89
imp 14299 89
all 14300
imp 14301 89
imp 14302 581
imp 14295 14303
all 14304
spec 585 127 9698
spec 14305 17 14306
spec 14291 5 14307
mp 1718 2238 2238
intro 14309
intro 14310
mp 1720 2238 14311
intro 14312
dne 14313
mp 876 2238 2238
intro 14315
intro 14316
mp 1717 14314 14317
intro 14318
dne 14319
mp 876 14308 14320
mp 359 14321 2238
mp 14279 14289 14322
mp 14224 14271 14323
spec 1710 17 9710
mp 1720 2238 14167
intro 14326
dne 14327
mp 803 14325 14328
mp 14216 14324 14329
mp 14207 14208 14330
mp 697 2238 14331
mp 876 2238 14320
imp 1930 803
imp 759 14334
all 14335
imp 14336 89
imp 9957 14337
imp 14338 89
imp 14339 89
imp 1624 14340
mp 14339 2238 2238
intro 14342
intro 14343
mp 14341 2238 14344
intro 14345
dne 14346
mp 14336 2238 2238
intro 14348
intro 14349
mp 14338 14347 14350
intro 14351
dne 14352
spec 14335 1 14353
+ 348 69
= 14355 9582
imp 14356 89
all 14357
imp 14358 89
imp 14359 89
all 14360
imp 14361 89
spec 1694 127 9590
= 14355 14217
imp 14364 89
all 14365
imp 14366 89
imp 14367 89
all 14368
imp 14369 89
+ 413 163
= 14371 14226
imp 14372 89
all 14373
imp 14374 89
imp 14375 89
all 14376
imp 14377 89
= 14371 2141
imp 14379 89
all 14380
imp 14381 89
imp 14382 89
all 14383
imp 14384 89
imp 14241 14385
imp 14378 14386
+ 897 523
= 14388 1698
imp 14389 89
all 14390
imp 14391 89
imp 14392 89
all 14393
imp 14394 89
= 14388 574
imp 14396 89
all 14397
imp 14398 89
imp 14399 89
all 14400
imp 14401 89
imp 581 14402
imp 14395 14403
all 14404
spec 379 127 9654
spec 14405 17 14406
spec 14387 0 14407
+ 348 70
= 14209 14409
imp 14410 89
all 14411
imp 14412 89
imp 14413 89
all 14414
imp 14415 89
spec 14287 127 14288
= 11023 5389
imp 14418 89
all 14419
imp 14420 89
imp 14421 89
all 14422
imp 14423 89
imp 14424 14241
imp 9889 14425
= 302 897
imp 14427 89
all 14428
imp 14429 89
imp 5411 581
imp 14430 14431
all 14432
spec 585 142 9698
spec 14433 17 14434
spec 14426 127 14435
mp 759 14436 2238
= 9274 5389
imp 14438 89
all 14439
imp 14440 89
imp 14441 89
all 14442
imp 14443 89
imp 14444 12956
spec 12921 127 12922
spec 14445 17 14446
mp 424 14447 2238
mp 11020 14437 14448
mp 14416 14417 14449
mp 14370 14408 14450
mp 803 14325 2238
mp 14216 14451 14452
mp 14362 14363 14453
mp 876 14354 14454
mp 759 14455 2238
intro 14456
intro 14457
gen 14458
mp 1723 14333 14459
intro 14460
mp 1726 14332 14461
intro 14462
intro 14463
intro 14464
gen 14465
gen 14466
gen 14467
gen 14468
mp 1735 14199 14469
intro 14470
= 573 8929
imp 14472 89
all 14473
imp 14474 89
imp 14475 89
all 14476
imp 14477 89
+ 17 12512
= 14479 1686
imp 14480 89
all 14481
imp 14482 89
spec 14476 0 2238
= 8490 9582
spec 14481 1 2238
= 14479 1
= 163 1
+ 0 163
= 1 14489
= 14489 1
+ 0 5114
spec 3 5114 2238
= 14489 2
refl 9582
law 14495
subst 14494 70 5114 10066 14496
subst 14491 14492 5114 14493 14497
subst 14490 9582 5114 14498 14496
subst 14488 5114 9582 14499 10066
subst 10063 70 5 2238 10068
subst 530 70 9582 14500 14501
= 14479 25
refl 8490
law 14504
subst 14503 8489 0 12620 14505
subst 14487 9027 5 9030 14506
subst 14487 5 9582 14502 14507
mp 14485 14486 14508
intro 14509
mp 14483 14484 14510
intro 14511
mp 14478 2238 14512
intro 14513
gen 14514
mp 1478 2238 14515
intro 14516
dne 14517
intro 14518
gen 14519
gen 14520
mp 1712 14471 14521
intro 14522
spec 11018 1 2238
= 574 573
spec 11007 5 2238
+ 142 1792
= 1 14527
refl 573
law 14529
subst 14528 573 574 2238 14530
mp 14525 14526 14531
intro 14532
mp 11009 14524 14533
intro 14534
mp 11020 2238 14535
intro 14536
gen 14537
mp 577 2238 14538
intro 14539
dne 14540
mp 11012 2238 14541
intro 14542
gen 14543
mp 580 2238 14544
intro 14545
dne 14546
intro 14547
gen 14548
gen 14549
gen 14550
mp 1709 14523 14551
intro 14552
+ 127 161
= 568 14554
imp 14555 89
all 14556
imp 14557 89
= 568 161
imp 14559 89
all 14560
imp 14561 89
= 351 8761
imp 14563 89
all 14564
imp 14565 89
= 351 142
imp 14567 89
all 14568
imp 14569 89
imp 14566 14570
imp 8809 14571
= 416 18
imp 14573 89
all 14574
imp 14575 89
= 416 17
imp 14577 89
all 14578
imp 14579 89
imp 14576 14580
imp 8851 14581
all 14582
spec 1684 127 2238
spec 14583 17 14584
spec 14572 163 14585
= 163 163
spec 14560 5 2238
refl 163
law 14589
mp 14587 14588 14590
intro 14591
mp 14562 14586 14592
= 302 555
spec 14556 1 2238
= 523 1
= 1 14554
refl 555
law 14598
subst 14597 555 1686 2238 14599
+ 0 523
= 1 14601
= 14601 1
+ 0 1310
spec 3 1310 2238
= 14601 2
refl 1686
law 14607
subst 14606 302 1310 10552 14608
subst 14603 14604 1310 14605 14609
subst 14602 1686 1310 14610 14608
subst 14596 1310 1686 14611 10552
subst 14596 1686 555 14600 14612
mp 14594 14595 14613
intro 14614
mp 14558 14593 14615
mp 572 2238 14616
intro 14617
gen 14618
mp 1689 2238 14619
intro 14620
dne 14621
mp 671 2238 14622
intro 14623
gen 14624
mp 1692 2238 14625
intro 14626
dne 14627
intro 14628
gen 14629
gen 14630
mp 1696 14553 14631
intro 14632
= 302 8601
imp 14634 89
all 14635
imp 14636 89
= 568 18
imp 14638 89
all 14639
imp 14640 89
imp 14641 8805
imp 10627 14642
= 351 18
imp 14644 89
all 14645
imp 14646 89
imp 14647 8809
imp 10205 14648
all 14649
spec 1679 17 2238
spec 14650 1 14651
spec 14643 5 14652
mp 1675 14653 2238
spec 8547 1 12195
subst 8805 8 13 14655 2238
mp 14637 14654 14656
intro 14657
intro 14658
gen 14659
gen 14660
gen 14661
mp 1685 14633 14662
intro 14663
= 568 2098
imp 14665 89
all 14666
+ 9018 1
= 14668 142
imp 14669 89
all 14670
imp 14671 89
spec 102 142 2238
subst 8851 0 17 13351 14673
intro 14674
+ 0 142
= 8703 14676
imp 14677 89
all 14678
imp 14679 89
= 9166 12602
imp 14681 89
all 14682
imp 14683 89
= 143 0
imp 14685 89
all 14686
imp 14687 89
imp 14684 14688
+ 858 1
= 14690 18
imp 14691 89
all 14692
imp 14693 89
= 8756 17
imp 14695 89
all 14696
imp 14697 89
imp 14694 14698
all 14699
spec 181 17 2238
spec 14700 0 14701
spec 14689 127 14702
= 14668 14676
imp 14704 89
all 14705
imp 14706 89
= 8703 9018
imp 14708 89
all 14709
imp 14710 89
+ 348 142
= 8717 14712
imp 14713 89
all 14714
imp 14715 89
+ 14712 1
= 14717 5
imp 14718 89
all 14719
imp 14720 89
imp 14721 8729
imp 14716 14722
+ 0 127
spec 8744 2098 8745
spec 14723 14724 14725
= 2079 2098
= 8702 1
imp 14728 8729
spec 125 2079 2238
spec 14729 2098 14730
= 1 9018
spec 9158 17 9159
refl 2098
law 14734
subst 14732 2098 2079 14733 14735
mp 14727 14731 14736
mp 14711 14726 14737
= 143 14676
imp 14739 89
all 14740
imp 14741 89
= 14717 348
imp 14743 89
all 14744
imp 14745 89
imp 8760 14721
imp 14746 14747
+ 413 348
+ 14749 1
= 14750 17
imp 14751 89
all 14752
imp 14753 89
= 14750 5
imp 14755 89
all 14756
imp 14757 89
imp 123 14758
imp 14754 14759
all 14760
spec 140 2098 2238
spec 14761 127 14762
spec 14748 14724 14763
mp 14672 14764 2238
= 127 14724
imp 3990 8760
spec 125 127 2238
spec 14767 14724 14768
= 1 14676
spec 3 127 2238
refl 14724
law 14772
subst 14770 14724 127 14771 14773
mp 14766 14769 14774
mp 14742 14765 14775
mp 14707 14738 14776
mp 14680 14703 14777
mp 12478 12588 14778
mp 295 14675 14779
intro 14780
+ 349 1
= 14782 142
imp 14783 89
all 14784
imp 14785 89
= 14668 349
imp 14787 89
all 14788
imp 14789 89
= 14717 1834
imp 14791 89
all 14792
imp 14793 89
+ 1834 1
= 14795 5
imp 14796 89
all 14797
imp 14798 89
imp 14799 14721
imp 14794 14800
spec 14761 568 14762
spec 14801 127 14802
= 2098 568
= 9018 1
imp 14805 14721
spec 125 2098 2238
spec 14806 568 14807
= 1 349
refl 568
law 14810
subst 14809 568 2098 2238 14811
mp 14804 14808 14812
mp 14790 14803 14813
+ 1792 1
= 14815 142
imp 14816 89
all 14817
imp 14818 89
= 14782 1792
imp 14820 89
all 14821
imp 14822 89
= 14795 1791
imp 14824 89
all 14825
imp 14826 89
+ 1791 1
= 14828 5
imp 14829 89
all 14830
imp 14831 89
imp 14832 14799
imp 14827 14833
+ 1768 1
= 14835 17
imp 14836 89
all 14837
imp 14838 89
= 14835 5
imp 14840 89
all 14841
imp 14842 89
imp 123 14843
imp 14839 14844
all 14845
spec 140 568 2238
spec 14846 523 14847
spec 14834 127 14848
= 8781 413
imp 14850 89
all 14851
imp 14852 89
= 14795 414
imp 14854 89
all 14855
imp 14856 89
imp 123 14857
imp 14853 14858
= 9453 897
imp 14860 89
all 14861
imp 14862 89
+ 4828 1
= 14864 1772
imp 14865 89
all 14866
imp 14867 89
imp 123 14868
imp 14863 14869
all 14870
= 13772 127
imp 14872 89
all 14873
imp 14874 89
+ 1760 1
= 14876 163
imp 14877 89
all 14878
imp 14879 89
imp 123 14880
imp 14875 14881
all 14882
all 14883
spec 172 142 2238
spec 14884 142 14885
spec 14871 1 14886
spec 14859 5 14887
spec 107 142 2238
mp 8771 14888 14889
imp 701 693
spec 221 5 2238
spec 14891 1 14892
mp 215 14893 2238
mp 219 14890 14894
mp 14823 14849 14895
= 523 127
= 1792 1
imp 14898 14832
spec 125 523 2238
spec 14899 127 14900
mp 14897 14901 2238
mp 14819 14896 14902
mp 14786 14814 14903
mp 14672 14781 14904
mp 10631 2238 14905
intro 14906
= 416 142
imp 14908 89
all 14909
imp 14910 89
spec 14909 1 2238
= 8570 9018
+ 1 414
= 14914 9157
= 414 142
imp 14915 14916
+ 1 4828
= 14918 13
= 4828 5
imp 14919 14920
all 14921
spec 46 351 2238
spec 14922 127 14923
spec 14917 142 14924
= 415 1
+ 1792 351
+ 1791 414
= 14928 1
* 348 25
* 413 150
= 14931 1
= 14931 416
refl 14930
law 14934
subst 14933 25 5 2238 14935
subst 14932 349 9018 2238 14936
= 1 14931
* 413 128
+ 1791 416
= 14939 14940
* 897 8
+ 1772 2246
= 14942 14943
all 14944
spec 74 348 2238
spec 14945 17 14946
spec 14941 1 14947
subst 14938 14930 14927 14948 14935
subst 14929 14930 9018 14937 14949
= 415 14914
= 1 1791
refl 1792
law 14953
subst 14952 1792 142 2238 14954
refl 8570
law 14956
subst 14951 142 1792 14955 14957
subst 14926 14927 9018 14950 14958
mp 14913 14925 14959
mp 10628 14912 14960
intro 14961
mp 14911 2238 14962
intro 14963
gen 14964
mp 122 2238 14965
intro 14966
dne 14967
mp 10631 2238 14968
intro 14969
mp 215 14907 14970
intro 14971
dne 14972
mp 10631 2238 14973
intro 14974
gen 14975
mp 14667 2238 14976
intro 14977
dne 14978
mp 10627 2238 14979
intro 14980
gen 14981
mp 670 2238 14982
intro 14983
dne 14984
intro 14985
intro 14986
gen 14987
gen 14988
gen 14989
mp 1680 14664 14990
intro 14991
mp 102 2238 10379
spec 92 1 2238
mp 92 2238 14994
intro 2238
intro 14996
gen 14997
mp 1660 14995 14998
intro 14999
mp 1663 14993 15000
intro 15001
gen 15002
mp 1667 14992 15003
intro 15004
spec 229 1 2238
spec 228 0 15006
mp 1655 15007 2238
spec 112 1 2238
mp 112 15008 15009
intro 15010
gen 15011
mp 1657 15005 15012
intro 15013
imp 803 530
imp 1675 15015
spec 1619 5 2238
spec 15016 1 15017
mp 1643 2238 2238
intro 15019
intro 15020
mp 1645 2238 15021
intro 15022
dne 15023
mp 1640 2238 2238
intro 15025
intro 15026
mp 1642 15024 15027
intro 15028
dne 15029
spec 1639 5 15030
mp 1624 2238 2238
intro 15032
intro 15033
mp 1636 2238 15034
intro 15035
dne 15036
mp 1624 15031 15037
mp 1628 2238 2238
intro 15039
intro 15040
mp 1633 14177 15041
intro 15042
dne 15043
mp 1628 15038 15044
mp 1479 15018 15045
mp 1645 2238 14317
intro 15047
dne 15048
mp 876 14184 15049
mp 1642 15024 14167
intro 15051
dne 15052
mp 803 15050 15053
mp 697 15046 15054
intro 15055
intro 15056
gen 15057
gen 15058
gen 15059
gen 15060
mp 1652 15014 15061
intro 15062
mp 1479 9339 2238
mp 207 15064 2238
mp 123 8514 15065
spec 1609 1 2238
spec 1608 5 15067
mp 697 15068 2238
mp 5542 15069 2238
mp 219 15066 15070
mp 119 2238 15071
intro 15072
subst 119 0 5 10373 2238
intro 15074
= 48 17
imp 15076 89
all 15077
imp 15078 89
spec 1615 5 2238
subst 803 1 0 2238 2238
mp 15079 15080 15081
mp 320 15075 15082
subst 1591 1 5 15083 8902
mp 119 2238 15084
intro 15085
mp 207 15073 15086
intro 15087
dne 15088
mp 119 2238 15089
intro 15090
subst 530 0 1 8903 2238
intro 15092
spec 1615 1 2238
subst 697 5 0 2238 2238
mp 1614 15094 15095
mp 206 15093 15096
mp 119 2238 15097
intro 15098
mp 5542 15091 15099
intro 15100
dne 15101
intro 15102
intro 15103
gen 15104
gen 15105
mp 1620 15063 15106
intro 15107
subst 8089 48 5 2238 8092
subst 530 48 0 8090 15109
mp 320 2238 15110
intro 15111
gen 15112
mp 1613 2238 15113
intro 15114
dne 15115
intro 15116
gen 15117
mp 1616 15108 15118
intro 15119
+ 163 1
= 15121 17
imp 15122 89
all 15123
imp 15124 89
= 128 163
imp 15126 89
all 15127
imp 15128 89
= 143 161
imp 15130 89
all 15131
imp 15132 89
= 162 5
imp 15134 89
all 15135
imp 15136 89
imp 15137 988
imp 15133 15138
imp 123 8760
imp 14698 15140
all 15141
spec 140 17 2238
spec 15142 70 15143
spec 15139 5 15144
= 143 523
imp 15146 89
all 15147
imp 15148 89
imp 250 15149
spec 688 17 2238
spec 15150 1 15151
spec 8009 1 8010
mp 112 15153 15009
subst 206 0 1 2238 8015
mp 206 2238 15155
intro 15156
mp 6582 15154 15157
mp 250 15152 15158
mp 15129 15145 15159
imp 14488 15137
spec 125 70 2238
spec 15161 5 15162
mp 1476 15163 2238
mp 15125 15160 15164
intro 15165
= 163 302
subst 15167 1 0 2238 10068
subst 14488 8489 0 12620 15168
subst 530 70 0 15169 14501
mp 320 2238 15170
intro 15171
mp 207 15166 15172
mp 132 2238 15173
intro 15174
gen 15175
mp 1478 2238 15176
intro 15177
dne 15178
intro 15179
intro 15180
gen 15181
gen 15182
mp 1610 15120 15183
intro 15184
imp 7619 89
= 5553 1566
imp 15187 89
all 15188
imp 15189 89
all 7639
imp 15191 89
imp 15192 89
imp 15190 15193
imp 15194 89
imp 15195 89
imp 15190 15196
imp 15197 89
= 1533 51
imp 15199 89
imp 7613 89
imp 7608 15201
imp 15202 89
imp 15203 89
imp 15200 15204
imp 15205 89
imp 15206 89
imp 15198 15207
imp 15208 89
spec 1602 1533 2238
+ 1562 1562
= 15211 1566
spec 15188 1562 2238
= 15211 1
+ 2831 1562
= 15215 2882
refl 15215
law 15217
subst 15216 1562 2831 3048 15218
+ 1 1562
= 15211 15220
refl 15211
law 15222
subst 15221 1562 2831 3048 15223
subst 15214 15215 3072 15219 15224
subst 15214 3072 2835 3091 15225
subst 15214 2835 1566 3069 15226
mp 15212 15213 15227
intro 15228
mp 15190 2238 15229
mp 15192 15230 7795
intro 15231
mp 15195 15230 15232
intro 15233
mp 15198 2238 15234
= 51 1533
= 589 1533
imp 15237 89
all 15238
imp 15239 89
imp 3243 7944
spec 204 51 2238
spec 15241 1533 15242
+ 588 51
= 15244 1533
spec 15238 51 2238
= 15244 1
subst 7619 1533 2830 3043 3040
= 15244 12011
refl 15244
law 15250
subst 15249 588 2829 3038 15251
subst 15247 2856 2830 2869 15252
subst 15247 2830 1533 15248 15253
mp 15245 15246 15254
intro 15255
mp 15240 15243 15256
subst 7619 1533 51 2238 3040
mp 15236 15257 15258
intro 15259
mp 15200 2238 15260
mp 7608 2238 7622
subst 7619 1533 1 2238 3040
mp 7619 2238 15263
intro 15264
mp 7613 15262 15265
intro 15266
mp 15203 15261 15267
intro 15268
mp 15206 15235 15269
intro 15270
mp 15209 15210 15271
intro 15272
mp 1604 2238 15273
intro 15274
= 5566 1566
imp 15276 89
all 15277
imp 15278 89
all 7031
imp 15280 89
imp 15281 89
imp 15279 15282
imp 15283 89
imp 15284 89
imp 15279 15285
imp 15286 89
= 1563 51
imp 15288 89
imp 7005 89
imp 7000 15290
imp 15291 89
imp 15292 89
imp 15289 15293
imp 15294 89
imp 15295 89
imp 15287 15296
imp 15297 89
spec 1602 1563 2238
+ 1564 588
= 15300 1566
spec 15277 588 2238
= 15300 1
+ 2833 2829
= 15304 1
+ 2832 2829
+ 51 15306
= 15307 246
= 15306 1
+ 2831 2829
+ 51 15310
= 15311 246
= 15310 1
+ 2830 2829
+ 51 15314
= 15315 246
= 15314 1
+ 51 3542
= 15318 246
refl 15318
law 15320
subst 15319 3542 2831 3543 15321
spec 2875 2829 2876
subst 15317 15318 2832 15322 15323
refl 15315
law 15325
subst 15316 15314 2832 15324 15326
spec 2884 2829 2885
subst 15313 15315 2833 15327 15328
refl 15311
law 15330
subst 15312 15310 2833 15329 15331
spec 2893 2829 2894
subst 15309 15311 2834 15332 15333
refl 15307
law 15335
subst 15308 15306 2834 15334 15336
spec 2902 2829 2903
subst 15305 15307 2835 15337 15338
+ 2833 588
= 15340 2900
refl 15340
law 15342
subst 15341 588 2829 3038 15343
+ 1 588
= 15300 15345
refl 15300
law 15347
subst 15346 1564 2833 3058 15348
subst 15303 15340 15304 15344 15349
subst 15303 15304 2835 15339 15350
subst 15303 2835 1566 3069 15351
mp 15301 15302 15352
intro 15353
mp 15279 2238 15354
mp 15281 15355 7423
intro 15356
mp 15284 15355 15357
intro 15358
mp 15287 2238 15359
= 51 1563
= 589 1563
imp 15362 89
all 15363
imp 15364 89
spec 15241 1563 15242
+ 588 1533
= 15367 1563
spec 15363 1533 2238
= 15367 1
subst 7011 1563 2832 3053 3050
+ 2829 1533
= 15372 2859
refl 15372
law 15374
subst 15373 1533 2830 3043 15375
+ 1 1533
= 15367 15377
refl 15367
law 15379
subst 15378 588 2829 3038 15380
subst 15370 15372 7103 15376 15381
subst 15370 7103 2832 7106 15382
subst 15370 2832 1563 15371 15383
mp 15368 15369 15384
intro 15385
mp 15365 15366 15386
subst 7011 1563 51 2238 3050
mp 15361 15387 15388
intro 15389
mp 15289 2238 15390
mp 7000 2238 7014
= 1563 1533
= 1533 1563
= 5553 1563
imp 15395 89
all 15396
imp 15397 89
imp 7436 7613
spec 204 1533 2238
spec 15399 1563 15400
+ 1562 51
= 15402 1563
spec 15396 51 2238
= 15402 1
= 15402 12011
refl 15402
law 15407
subst 15406 1562 2831 3048 15408
subst 15405 2848 2832 2887 15409
subst 15405 2832 1563 15371 15410
mp 15403 15404 15411
intro 15412
mp 15398 15401 15413
subst 7011 1563 1533 2238 3050
mp 15394 15414 15415
intro 15416
subst 2968 1 1533 2238 2238
mp 15393 15417 15418
intro 15419
mp 7005 15392 15420
intro 15421
mp 15292 15391 15422
intro 15423
mp 15295 15360 15424
intro 15425
mp 15298 15299 15426
intro 15427
mp 1604 2238 15428
intro 15429
= 3254 1566
imp 15431 89
all 15432
imp 15433 89
all 5631
imp 15435 89
imp 15436 89
imp 15434 15437
imp 15438 89
imp 15439 89
imp 15434 15440
imp 15441 89
= 1565 51
imp 15443 89
imp 5602 89
imp 5597 15445
imp 15446 89
imp 15447 89
imp 15444 15448
imp 15449 89
imp 15450 89
imp 15442 15451
imp 15452 89
spec 1602 1565 2238
+ 1566 0
= 15455 1566
spec 15432 0 2238
= 15455 1
+ 2835 0
add0 2835
law 15460
= 15455 6980
refl 15455
law 15463
subst 15462 1566 2835 3068 15464
subst 15458 15459 2835 15461 15465
subst 15458 2835 1566 3069 15466
mp 15456 15457 15467
intro 15468
mp 15434 2238 15469
mp 15436 15470 6548
intro 15471
mp 15439 15470 15472
intro 15473
mp 15442 2238 15474
= 51 1565
= 589 1565
imp 15477 89
all 15478
imp 15479 89
spec 15241 1565 15242
+ 588 1563
= 15482 1565
spec 15478 1563 2238
= 15482 1
subst 5608 1565 2834 3063 3060
+ 2829 1563
= 15487 2859
refl 15487
law 15489
subst 15488 1563 2832 3053 15490
+ 1 1563
= 15482 15492
refl 15482
law 15494
subst 15493 588 2829 3038 15495
subst 15485 15487 7332 15491 15496
subst 15485 7332 2834 7335 15497
subst 15485 2834 1565 15486 15498
mp 15483 15484 15499
intro 15500
mp 15480 15481 15501
subst 5608 1565 51 2238 3060
mp 15476 15502 15503
intro 15504
mp 15444 2238 15505
= 1565 1563
= 1563 1565
= 5566 1565
imp 15509 89
all 15510
imp 15511 89
imp 6561 7005
spec 204 1563 2238
spec 15513 1565 15514
+ 1564 51
= 15516 1565
spec 15510 51 2238
= 15516 1
= 15516 12011
refl 15516
law 15521
subst 15520 1564 2833 3058 15522
subst 15519 2840 2834 2905 15523
subst 15519 2834 1565 15486 15524
mp 15517 15518 15525
intro 15526
mp 15512 15515 15527
subst 5608 1565 1563 2238 3060
mp 15508 15528 15529
intro 15530
subst 2932 5 1563 2238 2238
mp 15507 15531 15532
intro 15533
mp 5597 2238 15534
= 1565 1533
= 1533 1565
= 5553 1565
imp 15538 89
all 15539
imp 15540 89
spec 15399 1565 15400
+ 1562 1533
= 15543 1565
spec 15539 1533 2238
= 15543 1
+ 2831 2830
= 15547 1
+ 51 7101
= 15549 246
refl 15549
law 15551
subst 15550 7101 2833 7111 15552
spec 2884 2830 2885
subst 15548 15549 2834 15553 15554
+ 2831 1533
= 15556 2882
refl 15556
law 15558
subst 15557 1533 2830 3043 15559
= 15543 15377
refl 15543
law 15562
subst 15561 1562 2831 3048 15563
subst 15546 15556 15547 15560 15564
subst 15546 15547 2834 15555 15565
subst 15546 2834 1565 15486 15566
mp 15544 15545 15567
intro 15568
mp 15541 15542 15569
subst 5608 1565 1533 2238 3060
mp 15537 15570 15571
intro 15572
subst 2932 1 1533 2238 2238
mp 15536 15573 15574
intro 15575
mp 5602 15535 15576
intro 15577
mp 15447 15506 15578
intro 15579
mp 15450 15475 15580
intro 15581
mp 15453 15454 15582
intro 15583
mp 1604 2238 15584
intro 15585
mp 5565 15430 15586
intro 15587
dne 15588
mp 1604 2238 15589
intro 15590
mp 15186 15275 15591
intro 15592
dne 15593
mp 1604 2238 15594
intro 15595
imp 7011 89
subst 2968 5 1533 2238 2238
mp 15393 15417 15598
intro 15599
mp 7000 2238 15600
subst 7011 1563 1 2238 3050
mp 7011 2238 15602
intro 15603
mp 7005 15601 15604
intro 15605
mp 15292 15391 15606
intro 15607
mp 15295 15360 15608
intro 15609
mp 15298 15299 15610
intro 15611
mp 1604 2238 15612
intro 15613
subst 2932 5 1533 2238 2238
mp 15536 15573 15615
intro 15616
mp 5597 2238 15617
subst 2932 1 1563 2238 2238
mp 15507 15531 15619
intro 15620
mp 5602 15618 15621
intro 15622
mp 15447 15506 15623
intro 15624
mp 15450 15475 15625
intro 15626
mp 15453 15454 15627
intro 15628
mp 1604 2238 15629
intro 15630
mp 15597 15614 15631
intro 15632
dne 15633
mp 1604 2238 15634
intro 15635
mp 5552 15596 15636
intro 15637
dne 15638
gen 15639
gen 15640
mp 1606 15185 15641
intro 15642
imp 1491 1204
all 15644
all 15645
imp 15646 1510
imp 15647 89
imp 15648 89
imp 604 15649
imp 15650 89
imp 15651 89
all 15652
imp 15653 89
imp 15654 89
all 15655
imp 15656 89
imp 1526 1204
all 15658
all 15659
s 2045
+ 15661 1
= 15662 1535
imp 15663 89
all 15664
imp 15665 89
+ 1540 2045
= 17 15667
imp 15668 89
all 15669
imp 15670 89
imp 15671 89
imp 15666 15672
imp 15673 89
imp 15674 89
imp 15660 15675
imp 15676 89
imp 15677 89
imp 604 15678
imp 15679 89
imp 15680 89
all 15681
imp 15682 89
imp 15683 89
all 15684
imp 15685 89
imp 15657 15686
spec 1182 1 2238
spec 1181 51 15688
spec 15687 1 15689
spec 1521 1 2238
mp 1521 15690 15691
gen 15692
mp 1561 15643 15693
intro 15694
= 15662 1496
imp 15696 89
all 15697
imp 15698 89
+ 1501 2045
= 17 15700
imp 15701 89
all 15702
imp 15703 89
imp 15704 89
imp 15699 15705
imp 15706 89
imp 15707 89
imp 15646 15708
imp 15709 89
imp 15710 89
imp 604 15711
imp 15712 89
imp 15713 89
all 15714
imp 15715 89
imp 15716 89
all 15717
imp 15718 89
imp 1231 15719
spec 1181 0 15688
spec 15720 51 15721
spec 658 1 2238
mp 658 15722 15723
subst 15657 55 1 6791 15724
gen 15725
mp 1522 15695 15726
intro 15727
imp 2291 89
all 15729
imp 2401 89
all 15731
imp 15732 89
spec 1187 348 2238
spec 15733 1 15734
imp 9424 9362
imp 15736 89
imp 15737 89
imp 604 15738
imp 15739 89
imp 15740 89
all 15741
imp 15742 89
imp 15743 89
all 15744
imp 15745 89
s 1791
+ 15747 1
= 15748 9348
imp 15749 89
all 15750
imp 15751 89
+ 9353 1791
= 17 15753
imp 15754 89
all 15755
imp 15756 89
imp 15757 89
imp 15752 15758
imp 15759 89
imp 15760 89
imp 9424 15761
imp 15762 89
imp 15763 89
imp 604 15764
imp 15765 89
imp 15766 89
all 15767
imp 15768 89
imp 15769 89
all 15770
imp 15771 89
imp 5421 2387
all 15773
all 15774
s 11734
+ 15776 1
= 15777 5426
imp 15778 89
all 15779
imp 15780 89
+ 5431 11734
= 17 15782
imp 15783 89
all 15784
imp 15785 89
imp 15786 89
imp 15781 15787
imp 15788 89
imp 15789 89
imp 15775 15790
imp 15791 89
imp 15792 89
imp 604 15793
imp 15794 89
imp 15795 89
all 15796
imp 15797 89
imp 15798 89
all 15799
imp 15800 89
= 508 5426
imp 15802 89
all 15803
imp 15804 89
+ 5431 127
= 17 15806
imp 15807 89
all 15808
imp 15809 89
imp 15810 89
imp 15805 15811
imp 15812 89
imp 15813 89
imp 15775 15814
imp 15815 89
imp 15816 89
imp 604 15817
imp 15818 89
imp 15819 89
all 15820
imp 15821 89
imp 15822 89
all 15823
imp 15824 89
imp 15825 14596
imp 15801 15826
imp 3304 2493
all 15828
all 15829
imp 15830 9473
imp 15831 89
imp 15832 89
imp 604 15833
imp 15834 89
imp 15835 89
all 15836
imp 15837 89
imp 15838 89
all 15839
imp 15840 89
imp 15830 5468
imp 15842 89
imp 15843 89
imp 604 15844
imp 15845 89
imp 15846 89
all 15847
imp 15848 89
imp 15849 89
all 15850
imp 15851 89
imp 15852 119
imp 15841 15853
all 15854
imp 1263 3776
all 15856
all 15857
imp 15858 1334
imp 15859 89
imp 15860 89
imp 604 15861
imp 15862 89
imp 15863 89
all 15864
imp 15865 89
imp 15866 89
all 15867
imp 15868 89
imp 15858 1298
imp 15870 89
imp 15871 89
imp 604 15872
imp 15873 89
imp 15874 89
all 15875
imp 15876 89
imp 15877 89
all 15878
imp 15879 89
imp 15880 119
imp 15869 15881
all 15882
all 15883
spec 1350 413 2238
spec 15884 142 15885
spec 15855 302 15886
spec 15827 17 15887
imp 890 2387
all 15889
all 15890
* 258 5
s 15892
= 15777 15893
imp 15894 89
all 15895
imp 15896 89
* 1 15893
+ 15898 11734
= 17 15899
imp 15900 89
all 15901
imp 15902 89
imp 15903 89
imp 15897 15904
imp 15905 89
imp 15906 89
imp 15891 15907
imp 15908 89
imp 15909 89
imp 604 15910
imp 15911 89
imp 15912 89
all 15913
imp 15914 89
imp 15915 89
all 15916
imp 15917 89
+ 2261 897
= 184 15919
imp 15920 89
all 15921
imp 15922 89
imp 15923 2387
all 15924
all 15925
s 1768
+ 15927 1
+ 1075 348
s 15929
* 15930 5
s 15931
= 15928 15932
imp 15933 89
all 15934
imp 15935 89
* 1 15932
+ 15937 1768
= 17 15938
imp 15939 89
all 15940
imp 15941 89
imp 15942 89
imp 15936 15943
imp 15944 89
imp 15945 89
imp 15926 15946
imp 15947 89
imp 15948 89
imp 604 15949
imp 15950 89
imp 15951 89
all 15952
imp 15953 89
imp 15954 89
all 15955
imp 15956 89
imp 4776 15957
+ 2371 413
= 184 15959
imp 15960 89
all 15961
imp 15962 89
imp 15963 2493
all 15964
all 15965
s 11529
+ 15967 1
+ 2305 142
s 15969
* 15970 5
s 15971
= 15968 15972
imp 15973 89
all 15974
imp 15975 89
* 1 15972
+ 15977 11529
= 17 15978
imp 15979 89
all 15980
imp 15981 89
imp 15982 89
imp 15976 15983
imp 15984 89
imp 15985 89
imp 15966 15986
imp 15987 89
imp 15988 89
imp 604 15989
imp 15990 89
imp 15991 89
all 15992
imp 15993 89
imp 15994 89
all 15995
imp 15996 89
imp 2507 15997
all 15998
= 3959 5426
imp 16000 89
all 16001
imp 16002 89
+ 5431 413
= 17 16004
imp 16005 89
all 16006
imp 16007 89
imp 16008 89
imp 16003 16009
imp 16010 89
imp 16011 89
imp 9397 16012
imp 16013 89
imp 16014 89
imp 604 16015
imp 16016 89
imp 16017 89
all 16018
imp 16019 89
imp 16020 89
all 16021
imp 16022 89
imp 9460 5468
imp 16024 89
imp 16025 89
imp 604 16026
imp 16027 89
imp 16028 89
all 16029
imp 16030 89
imp 16031 89
all 16032
imp 16033 89
+ 2477 413
= 184 16035
imp 16036 89
all 16037
imp 16038 89
imp 16039 3776
all 16040
all 16041
+ 2261 142
s 16043
* 16044 5
s 16045
= 1391 16046
imp 16047 89
all 16048
imp 16049 89
* 1 16046
+ 16051 434
= 17 16052
imp 16053 89
all 16054
imp 16055 89
imp 16056 89
imp 16050 16057
imp 16058 89
imp 16059 89
imp 16042 16060
imp 16061 89
imp 16062 89
imp 604 16063
imp 16064 89
imp 16065 89
all 16066
imp 16067 89
imp 16068 89
all 16069
imp 16070 89
imp 3790 16071
all 16072
all 16073
imp 16034 16074
* 5 4162
s 16076
+ 16077 1
= 16078 629
imp 16079 89
all 16080
imp 16081 89
+ 634 16076
= 142 16083
imp 16084 89
all 16085
imp 16086 89
imp 16087 89
imp 16082 16088
imp 16089 89
imp 623 16090
imp 1035 16091
all 16092
all 16093
imp 16094 1129
imp 16095 89
imp 16096 89
imp 604 16097
imp 16098 89
imp 16099 89
all 16100
imp 16101 89
imp 16102 89
all 16103
imp 16104 89
imp 1386 16091
all 16106
all 16107
imp 16108 1409
imp 16109 89
imp 16110 89
imp 604 16111
imp 16112 89
imp 16113 89
all 16114
imp 16115 89
imp 16116 89
all 16117
imp 16118 89
imp 16105 16119
all 16120
all 16121
imp 2507 16122
all 16123
spec 1426 413 2238
spec 16124 348 16125
spec 16075 127 16126
mp 16023 16127 2238
spec 15999 5 16128
spec 15958 1 16129
mp 2291 16130 2238
subst 15918 858 142 2238 16131
mp 15772 15888 16132
mp 15746 16133 2238
= 302 302
= 568 523
imp 16136 89
spec 16137 1 2238
mp 16135 16138 10327
intro 16139
subst 8809 302 17 16134 16140
mp 572 2238 16141
intro 16142
gen 16143
mp 15730 15735 16144
intro 16145
dne 16146
mp 671 2238 16147
intro 16148
gen 16149
mp 146 2238 16150
intro 16151
dne 16152
intro 16153
intro 16154
intro 16155
gen 16156
gen 16157
gen 16158
gen 16159
gen 16160
mp 1487 15728 16161
intro 16162
+ 1042 1141
= 184 16164
imp 16165 89
all 16166
imp 16167 89
imp 16168 1367
all 16169
all 16170
+ 413 486
s 16172
* 16173 5
s 16174
= 1391 16175
imp 16176 89
all 16177
imp 16178 89
* 1 16175
+ 16180 434
= 17 16181
imp 16182 89
all 16183
imp 16184 89
imp 16185 89
imp 16179 16186
imp 16187 89
imp 16188 89
imp 16171 16189
imp 16190 89
imp 16191 89
imp 604 16192
imp 16193 89
imp 16194 89
all 16195
imp 16196 89
imp 16197 89
all 16198
imp 16199 89
imp 8282 16200
all 16201
imp 1422 16202
all 16203
imp 608 1279
all 16205
all 16206
imp 16207 1220
imp 16208 89
imp 16209 89
imp 604 16210
imp 16211 89
imp 16212 89
all 16213
imp 16214 89
imp 16215 89
all 16216
imp 16217 89
+ 897 0
= 184 16219
imp 16220 89
all 16221
imp 16222 89
imp 16223 1279
all 16224
all 16225
s 513
+ 16227 1
+ 348 0
s 16229
* 16230 5
s 16231
= 16228 16232
imp 16233 89
all 16234
imp 16235 89
* 1 16232
+ 16237 513
= 17 16238
imp 16239 89
all 16240
imp 16241 89
imp 16242 89
imp 16236 16243
imp 16244 89
imp 16245 89
imp 16226 16246
imp 16247 89
imp 16248 89
imp 604 16249
imp 16250 89
imp 16251 89
all 16252
imp 16253 89
imp 16254 89
all 16255
imp 16256 89
imp 16218 16257
all 16258
ind 1422
+ 1042 0
= 184 16261
imp 16262 89
all 16263
imp 16264 89
imp 16265 1367
all 16266
all 16267
+ 413 0
s 16269
* 16270 5
s 16271
= 508 16272
imp 16273 89
all 16274
imp 16275 89
* 1 16272
+ 16277 127
= 17 16278
imp 16279 89
all 16280
imp 16281 89
imp 16282 89
imp 16276 16283
imp 16284 89
imp 16285 89
imp 16268 16286
imp 16287 89
imp 16288 89
imp 604 16289
imp 16290 89
imp 16291 89
all 16292
imp 16293 89
imp 16294 89
all 16295
imp 16296 89
= 1 69
imp 608 1367
all 16299
all 16300
imp 16301 1220
imp 16302 89
imp 16303 89
imp 604 16304
imp 16305 89
imp 16306 89
all 16307
imp 16308 89
imp 16309 89
all 16310
imp 16311 89
imp 16312 1232
spec 1234 127 2238
spec 16313 1 16314
mp 16218 16315 2238
subst 1591 1 51 16316 8902
subst 10733 51 1 16317 12634
refl 59
law 16319
subst 16298 59 5 16318 16320
imp 890 1367
all 16322
all 16323
= 3985 15893
imp 16325 89
all 16326
imp 16327 89
+ 15898 348
= 17 16329
imp 16330 89
all 16331
imp 16332 89
imp 16333 89
imp 16328 16334
imp 16335 89
imp 16336 89
imp 16324 16337
imp 16338 89
imp 16339 89
imp 604 16340
imp 16341 89
imp 16342 89
all 16343
imp 16344 89
imp 16345 89
all 16346
imp 16347 89
subst 16348 17 8897 8911 2238
subst 16297 5 59 16321 16349
intro 16350
gen 16351
mp 16259 16260 16352
imp 8204 2321
all 16354
all 16355
imp 16356 8224
imp 16357 89
imp 16358 89
imp 604 16359
imp 16360 89
imp 16361 89
all 16362
imp 16363 89
imp 16364 89
all 16365
imp 16366 89
imp 1431 2277
all 16368
all 16369
imp 16370 8248
imp 16371 89
imp 16372 89
imp 604 16373
imp 16374 89
imp 16375 89
all 16376
imp 16377 89
imp 16378 89
all 16379
imp 16380 89
= 5 9175
imp 16382 89
imp 16381 16383
imp 16384 89
imp 16385 89
all 16386
imp 16387 89
imp 16367 16388
imp 1145 2277
all 16390
all 16391
imp 16392 1248
imp 16393 89
imp 16394 89
imp 604 16395
imp 16396 89
imp 16397 89
all 16398
imp 16399 89
imp 16400 89
all 16401
imp 16402 89
= 5 11487
imp 16404 89
imp 4776 16405
imp 16406 89
imp 16407 89
all 16408
imp 16409 89
imp 16403 16410
all 16411
spec 1320 142 2238
spec 16412 5 16413
spec 16389 1 16414
mp 8282 16415 2238
+ 1075 4606
= 184 16417
imp 16418 89
all 16419
imp 16420 89
imp 16421 2321
all 16422
all 16423
s 13088
+ 16425 1
+ 897 488
s 16427
* 16428 5
s 16429
= 16426 16430
imp 16431 89
all 16432
imp 16433 89
* 1 16430
+ 16435 13088
= 17 16436
imp 16437 89
all 16438
imp 16439 89
imp 16440 89
imp 16434 16441
imp 16442 89
imp 16443 89
imp 16424 16444
imp 16445 89
imp 16446 89
imp 604 16447
imp 16448 89
imp 16449 89
all 16450
imp 16451 89
imp 16452 89
all 16453
imp 16454 89
+ 2305 3308
= 184 16456
imp 16457 89
all 16458
imp 16459 89
imp 16460 2277
all 16461
all 16462
s 16164
* 16464 5
s 16465
= 508 16466
imp 16467 89
all 16468
imp 16469 89
* 1 16466
+ 16471 127
= 17 16472
imp 16473 89
all 16474
imp 16475 89
imp 16476 89
imp 16470 16477
imp 16478 89
imp 16479 89
imp 16463 16480
imp 16481 89
imp 16482 89
imp 604 16483
imp 16484 89
imp 16485 89
all 16486
imp 16487 89
imp 16488 89
all 16489
imp 16490 89
* 302 348
* 523 413
= 16493 1
* 127 8297
* 142 1189
= 16496 568
subst 321 5 8297 2238 5617
refl 16495
law 16499
subst 16497 8297 5 16498 16500
* 1 1149
= 1 16496
= 16496 1
* 1310 348
spec 10545 348 10547
= 16493 9175
refl 16492
law 16508
subst 16507 302 1310 10552 16509
= 1 16493
spec 10558 348 10559
subst 16511 16492 16495 16512 16509
subst 16504 16492 16505 16510 16513
subst 16504 16505 16502 16506 16514
subst 16503 16495 16502 16515 16500
subst 16494 16505 16502 16506 16510
subst 16494 16502 16495 16516 16517
subst 16494 16495 163 16501 16518
imp 890 2277
all 16520
all 16521
* 11734 1075
s 16523
+ 16524 1
= 16525 15893
imp 16526 89
all 16527
imp 16528 89
+ 15898 16523
= 17 16530
imp 16531 89
all 16532
imp 16533 89
imp 16534 89
imp 16529 16535
imp 16536 89
imp 16537 89
imp 16522 16538
imp 16539 89
imp 16540 89
imp 604 16541
imp 16542 89
imp 16543 89
all 16544
imp 16545 89
imp 16546 89
all 16547
imp 16548 89
s 148
+ 142 183
+ 348 127
s 16552
= 16553 1
+ 51 2077
+ 348 258
= 1 16556
= 16556 1
+ 51 17
+ 142 16559
+ 51 127
+ 348 16561
= 16562 1
+ 51 148
+ 51 16552
= 16565 246
spec 9215 17 9216
refl 16564
law 16568
subst 16566 148 2077 16567 16569
+ 348 246
+ 51 8756
= 16571 16572
+ 413 8
+ 5 8781
= 16574 16575
all 16576
spec 34 142 2238
spec 16577 51 16578
spec 16573 17 16579
subst 16563 16564 16555 16570 16580
= 16556 8756
= 258 1
+ 17 51
spec 8550 51 8551
+ 127 51
= 1 16586
= 16586 1
s 8897
s 8898
= 16590 208
refl 16589
law 16592
subst 16591 8897 17 8910 16593
addS 17 0
law 16595
subst 16588 16589 183 16594 16596
refl 16584
law 16598
subst 16587 16584 183 16597 16599
subst 16583 16584 16559 16585 16600
refl 16551
law 16602
subst 16582 183 16559 16601 16603
subst 16558 16560 16555 16581 16604
subst 16557 16551 16555 16605 16603
+ 2077 51
+ 9097 51
= 16608 1
+ 51 142
+ 17 16610
+ 127 246
+ 51 128
= 16612 16613
spec 9148 51 9149
spec 16614 142 16615
+ 142 51
+ 17 16617
+ 348 51
+ 127 16619
= 16620 128
spec 9215 51 9216
refl 16618
law 16623
subst 16621 16617 16610 16622 16624
spec 9239 51 9240
subst 16609 16618 16611 16625 16626
subst 16609 16611 16555 16616 16627
s 2077
= 1 16608
+ 2077 0
s 16631
+ 9097 0
s 16633
= 16634 208
add0 2077
law 16636
refl 16632
law 16638
subst 16635 16631 2077 16637 16639
addS 2077 0
law 16641
subst 16609 16632 16629 16640 16642
refl 16607
law 16644
subst 16630 16607 16629 16643 16645
= 16553 208
refl 16550
law 16648
subst 16647 148 2077 16567 16649
subst 16554 16629 16607 16646 16650
subst 16554 16607 16555 16628 16651
subst 16554 16555 16551 16606 16652
+ 1075 897
= 184 16654
imp 16655 89
all 16656
imp 16657 89
imp 16658 2321
all 16659
all 16660
+ 897 348
s 16662
* 16663 5
s 16664
= 15748 16665
imp 16666 89
all 16667
imp 16668 89
* 1 16665
+ 16670 1791
= 17 16671
imp 16672 89
all 16673
imp 16674 89
imp 16675 89
imp 16669 16676
imp 16677 89
imp 16678 89
imp 16661 16679
imp 16680 89
imp 16681 89
imp 604 16682
imp 16683 89
imp 16684 89
all 16685
imp 16686 89
imp 16687 89
all 16688
imp 16689 89
+ 2305 1042
= 184 16691
imp 16692 89
all 16693
imp 16694 89
imp 16695 2277
all 16696
all 16697
s 1382
* 16699 5
s 16700
= 508 16701
imp 16702 89
all 16703
imp 16704 89
* 1 16701
+ 16706 127
= 17 16707
imp 16708 89
all 16709
imp 16710 89
imp 16711 89
imp 16705 16712
imp 16713 89
imp 16714 89
imp 16698 16715
imp 16716 89
imp 16717 89
imp 604 16718
imp 16719 89
imp 16720 89
all 16721
imp 16722 89
imp 16723 89
all 16724
imp 16725 89
s 16691
= 184 16727
imp 16728 89
all 16729
imp 16730 89
imp 16731 2277
all 16732
all 16733
s 13939
+ 16735 1
s 16699
* 16737 5
s 16738
= 16736 16739
imp 16740 89
all 16741
imp 16742 89
* 1 16739
+ 16744 13939
= 17 16745
imp 16746 89
all 16747
imp 16748 89
imp 16749 89
imp 16743 16750
imp 16751 89
imp 16752 89
imp 16734 16753
imp 16754 89
imp 16755 89
imp 604 16756
imp 16757 89
imp 16758 89
all 16759
imp 16760 89
imp 16761 89
all 16762
imp 16763 89
imp 16726 16764
imp 1145 2387
all 16766
all 16767
* 127 2305
s 16769
+ 16770 1
= 16771 1154
imp 16772 89
all 16773
imp 16774 89
+ 1159 16769
= 17 16776
imp 16777 89
all 16778
imp 16779 89
imp 16780 89
imp 16775 16781
imp 16782 89
imp 16783 89
imp 16768 16784
imp 16785 89
imp 16786 89
imp 604 16787
imp 16788 89
imp 16789 89
all 16790
imp 16791 89
imp 16792 89
all 16793
imp 16794 89
imp 2401 16795
all 16796
spec 1182 348 2238
spec 16797 148 16798
spec 16765 302 16799
= 15928 16701
imp 16801 89
all 16802
imp 16803 89
+ 16706 1768
= 17 16805
imp 16806 89
all 16807
imp 16808 89
imp 16809 89
imp 16804 16810
imp 16811 89
imp 16812 89
imp 16698 16813
imp 16814 89
imp 16815 89
imp 604 16816
imp 16817 89
imp 16818 89
all 16819
imp 16820 89
imp 16821 89
all 16822
imp 16823 89
imp 16381 16824
spec 16825 1 2238
mp 8296 16826 2238
mp 16690 16800 16827
subst 16549 16550 16551 16653 16828
subst 16491 16492 163 16519 16829
intro 16830
mp 8298 2238 2238
intro 16832
intro 16833
mp 8300 2238 16834
intro 16835
dne 16836
mp 8298 16831 16837
intro 16838
mp 8296 2238 2238
intro 16840
intro 16841
mp 8300 2238 16842
intro 16843
dne 16844
mp 8296 16839 16845
intro 16846
mp 8301 16847 2238
mp 16455 2238 16848
intro 16849
gen 16850
mp 8303 16416 16851
intro 16852
dne 16853
intro 16854
gen 16855
intro 16856
gen 16857
mp 16204 16353 16858
intro 16859
gen 16860
gen 16861
gen 16862
mp 1427 16163 16863
intro 16864
= 487 8210
imp 16866 89
all 16867
imp 16868 89
+ 8215 142
= 17 16870
imp 16871 89
all 16872
imp 16873 89
imp 16874 89
imp 16869 16875
imp 16876 89
imp 16877 89
imp 8207 16878
imp 16879 89
imp 16880 89
imp 604 16881
imp 16882 89
imp 16883 89
all 16884
imp 16885 89
imp 16886 89
all 16887
imp 16888 89
imp 8235 119
imp 16889 16890
all 16891
all 16892
imp 1349 16893
all 16894
imp 8168 9778
imp 16896 89
imp 16897 89
imp 604 16898
imp 16899 89
imp 16900 89
all 16901
imp 16902 89
imp 16903 89
all 16904
imp 16905 89
imp 8179 119
imp 16906 16907
all 16908
all 16909
ind 1349
imp 16218 1232
spec 1234 17 2238
spec 16912 1 16913
mp 8179 16914 2238
subst 1591 1 51 16915 8902
spec 16912 5 16913
mp 16906 16917 2238
subst 530 51 1 16916 16918
intro 16919
intro 16920
gen 16921
gen 16922
mp 16910 16911 16923
= 17 8260
imp 16925 89
imp 8259 16926
imp 16927 89
imp 16928 89
all 16929
= 184 3308
imp 16931 89
all 16932
imp 16933 89
imp 16934 1367
all 16935
all 16936
s 1141
* 16938 5
s 16939
= 508 16940
imp 16941 89
all 16942
imp 16943 89
* 1 16940
+ 16945 127
= 17 16946
imp 16947 89
all 16948
imp 16949 89
imp 16950 89
imp 16944 16951
imp 16952 89
imp 16953 89
imp 16937 16954
imp 16955 89
imp 16956 89
imp 604 16957
imp 16958 89
imp 16959 89
all 16960
imp 16961 89
imp 16962 89
all 16963
imp 16964 89
imp 9346 9437
imp 16966 89
imp 16967 89
imp 604 16968
imp 16969 89
imp 16970 89
all 16971
imp 16972 89
imp 16973 89
all 16974
imp 16975 89
imp 16976 8299
imp 16977 89
imp 16978 89
all 16979
imp 16980 89
imp 16965 16981
imp 1145 2321
all 16983
all 16984
imp 16985 1248
imp 16986 89
imp 16987 89
imp 604 16988
imp 16989 89
imp 16990 89
all 16991
imp 16992 89
imp 16993 89
all 16994
imp 16995 89
imp 1263 2277
all 16997
all 16998
imp 16999 1298
imp 17000 89
imp 17001 89
imp 604 17002
imp 17003 89
imp 17004 89
all 17005
imp 17006 89
imp 17007 89
all 17008
imp 17009 89
imp 17010 16383
imp 17011 89
imp 17012 89
all 17013
imp 17014 89
imp 16996 17015
all 17016
spec 1320 127 2238
spec 17017 17 17018
spec 16982 5 17019
mp 16889 17020 2238
= 17 8297
imp 17022 89
imp 16976 17023
imp 17024 89
imp 17025 89
all 17026
= 487 16940
imp 17028 89
all 17029
imp 17030 89
+ 16945 142
= 17 17032
imp 17033 89
all 17034
imp 17035 89
imp 17036 89
imp 17031 17037
imp 17038 89
imp 17039 89
imp 16937 17040
imp 17041 89
imp 17042 89
imp 604 17043
imp 17044 89
imp 17045 89
all 17046
imp 17047 89
imp 17048 89
all 17049
imp 17050 89
= 184 2664
imp 17052 89
all 17053
imp 17054 89
imp 17055 2321
all 17056
all 17057
s 4606
* 17059 5
s 17060
= 508 17061
imp 17062 89
all 17063
imp 17064 89
* 1 17061
+ 17066 127
= 17 17067
imp 17068 89
all 17069
imp 17070 89
imp 17071 89
imp 17065 17072
imp 17073 89
imp 17074 89
imp 17058 17075
imp 17076 89
imp 17077 89
imp 604 17078
imp 17079 89
imp 17080 89
all 17081
imp 17082 89
imp 17083 89
all 17084
imp 17085 89
imp 9397 15814
imp 17087 89
imp 17088 89
imp 604 17089
imp 17090 89
imp 17091 89
all 17092
imp 17093 89
imp 17094 89
all 17095
imp 17096 89
imp 17097 16383
imp 17098 89
imp 17099 89
all 17100
imp 17101 89
imp 17086 17102
spec 16412 127 16413
spec 17103 5 17104
mp 17051 17105 2238
= 127 17
= 9205 1
mp 17022 2238 2238
intro 17109
intro 17110
mp 17024 2238 17111
intro 17112
dne 17113
subst 296 17 8297 17114 12591
= 9205 9175
= 487 9348
imp 17117 89
all 17118
imp 17119 89
+ 9353 142
= 17 17121
imp 17122 89
all 17123
imp 17124 89
imp 17125 89
imp 17120 17126
imp 17127 89
imp 17128 89
imp 9346 17129
imp 17130 89
imp 17131 89
imp 604 17132
imp 17133 89
imp 17134 89
all 17135
imp 17136 89
imp 17137 89
all 17138
imp 17139 89
= 3985 5426
imp 17141 89
all 17142
imp 17143 89
+ 5431 348
= 17 17145
imp 17146 89
all 17147
imp 17148 89
imp 17149 89
imp 17144 17150
imp 17151 89
imp 17152 89
imp 9397 17153
imp 17154 89
imp 17155 89
imp 604 17156
imp 17157 89
imp 17158 89
all 17159
imp 17160 89
imp 17161 89
all 17162
imp 17163 89
imp 17097 530
imp 17164 17165
imp 16034 119
imp 9484 17167
all 17168
spec 17169 5 2238
spec 17166 1 17170
= 127 624
imp 17172 89
imp 17140 17173
mp 17140 2238 2238
intro 17175
intro 17176
mp 17174 2238 17177
intro 17178
dne 17179
mp 17140 17171 17180
mp 16976 2238 2238
intro 17182
intro 17183
mp 17024 2238 17184
intro 17185
dne 17186
mp 16976 17181 17187
refl 624
law 17189
subst 17116 5 1 17188 17190
subst 17108 8297 17 17115 17191
mp 17172 2238 2238
intro 17193
intro 17194
mp 17174 2238 17195
intro 17196
dne 17197
subst 3990 624 17 17192 17198
mp 17107 2238 17199
intro 17200
gen 17201
mp 17027 17106 17202
intro 17203
dne 17204
mp 37 2238 17205
intro 17206
gen 17207
mp 16930 17021 17208
intro 17209
dne 17210
intro 17211
intro 17212
gen 17213
gen 17214
intro 17215
gen 17216
mp 16895 16924 17217
gen 17218
mp 1351 16865 17219
intro 17220
imp 16930 89
= 127 8297
imp 17223 89
imp 16976 17224
imp 17225 89
imp 17226 89
all 17227
imp 17228 89
* 488 17
s 17230
= 7 17231
imp 17232 89
all 17233
imp 17234 89
* 1 17231
+ 17236 5
= 127 17237
imp 17238 89
all 17239
imp 17240 89
imp 17241 89
imp 17235 17242
imp 17243 89
imp 17244 89
all 17245
= 348 616
imp 17247 89
all 17248
imp 17249 89
imp 17250 89
imp 614 17251
imp 17252 89
imp 17253 89
all 17254
imp 17255 89
all 17256
spec 730 5 2238
spec 17257 1 17258
spec 728 127 17259
= 142 9175
imp 17261 89
imp 17097 17262
imp 17263 89
imp 17264 89
all 17265
imp 17266 89
spec 17265 1 2238
= 142 597
imp 17269 89
all 17270
imp 17271 89
imp 17272 89
imp 595 17273
imp 17274 89
= 413 616
imp 17276 89
all 17277
imp 17278 89
imp 17279 89
imp 614 17280
imp 17281 89
= 413 1359
imp 17283 89
all 17284
imp 17285 89
imp 17286 89
imp 1358 17287
imp 17288 89
imp 17282 17289
imp 1431 17290
all 17291
all 17292
= 184 1436
imp 17294 89
all 17295
imp 17296 89
+ 1441 17
= 142 17298
imp 17299 89
all 17300
imp 17301 89
imp 17302 89
imp 17297 17303
imp 17304 89
imp 17305 89
imp 17293 17306
imp 17307 89
imp 17308 89
imp 17275 17309
imp 17310 89
imp 17311 89
all 17312
imp 17313 89
spec 16974 17 2238
s 8435
= 589 17316
imp 17317 89
all 17318
imp 17319 89
* 1 17316
+ 17321 51
= 127 17322
imp 17323 89
all 17324
imp 17325 89
imp 17326 89
imp 17320 17327
imp 17328 89
* 627 142
s 17330
= 1266 17331
imp 17332 89
all 17333
imp 17334 89
* 1 17331
+ 17336 1264
= 348 17337
imp 17338 89
all 17339
imp 17340 89
imp 17341 89
imp 17335 17342
imp 17343 89
imp 1099 17344
imp 1263 17345
all 17346
all 17347
imp 17348 17245
imp 17349 89
imp 17350 89
imp 17329 17351
imp 17352 89
spec 17312 5 2238
mp 17329 2238 2238
= 508 3308
imp 17356 89
all 17357
imp 17358 89
= 7 771
imp 17360 89
all 17361
imp 17362 89
* 1 771
+ 17364 5
= 413 17365
imp 17366 89
all 17367
imp 17368 89
imp 17369 89
imp 17363 17370
imp 17371 89
s 258
* 17373 348
s 17374
= 1354 17375
imp 17376 89
all 17377
imp 17378 89
* 1 17375
+ 17380 1352
= 413 17381
imp 17382 89
all 17383
imp 17384 89
imp 17385 89
imp 17379 17386
imp 17387 89
imp 17372 17388
imp 17359 17389
* 627 413
s 17391
= 2308 17392
imp 17393 89
all 17394
imp 17395 89
* 1 17392
+ 17397 2306
= 897 17398
imp 17399 89
all 17400
imp 17401 89
imp 17402 89
imp 17396 17403
imp 17404 89
imp 906 17405
imp 17055 17406
all 17407
spec 17408 5 2238
spec 17390 1 17409
= 9453 4606
imp 17411 89
all 17412
imp 17413 89
= 13772 5
imp 17415 89
all 17416
imp 17417 89
imp 17418 3871
imp 3822 17419
spec 3884 413 3885
spec 17420 1141 17421
mp 1263 17422 2238
spec 117 413 2238
mp 17414 17423 17424
mp 8204 17410 17425
mp 1099 17426 2238
intro 17427
intro 17428
gen 17429
gen 17430
mp 17348 2238 17431
mp 17244 17432 2238
intro 17433
mp 17350 17355 17434
intro 17435
mp 17353 17354 17436
intro 17437
mp 17314 17315 17438
intro 17439
mp 16976 2238 17440
* 8208 17
s 17442
= 1191 17443
imp 17444 89
all 17445
imp 17446 89
* 1 17443
+ 17448 1189
= 127 17449
imp 17450 89
all 17451
imp 17452 89
imp 17453 89
imp 17447 17454
imp 17455 89
= 487 17443
imp 17457 89
all 17458
imp 17459 89
+ 17448 142
= 127 17461
imp 17462 89
all 17463
imp 17464 89
imp 17465 89
imp 17460 17466
imp 17467 89
* 16938 127
s 17469
= 3985 17470
imp 17471 89
all 17472
imp 17473 89
* 1 17470
+ 17475 348
= 142 17476
imp 17477 89
all 17478
imp 17479 89
imp 17480 89
imp 17474 17481
imp 17482 89
= 7 17470
imp 17484 89
all 17485
imp 17486 89
+ 17475 5
= 142 17488
imp 17489 89
all 17490
imp 17491 89
imp 17492 89
imp 17487 17493
imp 17494 89
imp 17495 3990
imp 17483 17496
* 17059 142
s 17498
= 184 17499
imp 17500 89
all 17501
imp 17502 89
* 1 17499
+ 17504 17
= 348 17505
imp 17506 89
all 17507
imp 17508 89
imp 17509 89
imp 17503 17510
imp 17511 89
= 7 17499
imp 17513 89
all 17514
imp 17515 89
+ 17504 5
= 348 17517
imp 17518 89
all 17519
imp 17520 89
imp 17521 89
imp 17516 17522
imp 17523 89
imp 17524 119
imp 17512 17525
all 17526
= 184 771
imp 17528 89
all 17529
imp 17530 89
+ 17364 17
= 413 17532
imp 17533 89
all 17534
imp 17535 89
imp 17536 89
imp 17531 17537
imp 17538 89
imp 17372 119
imp 17539 17540
all 17541
all 17542
= 897 845
imp 17544 89
all 17545
imp 17546 89
imp 17547 89
imp 843 17548
imp 17549 89
= 897 970
imp 17551 89
all 17552
imp 17553 89
imp 17554 89
imp 969 17555
imp 17556 89
imp 17557 119
imp 17550 17558
all 17559
all 17560
all 17561
spec 983 17 2238
spec 17562 5 17563
spec 17543 486 17564
spec 17527 127 17565
spec 17497 8297 17566
mp 17468 17567 2238
= 3985 488
imp 17569 89
all 17570
imp 17571 89
= 3959 1141
imp 17573 89
all 17574
imp 17575 89
* 1141 127
s 17577
= 7 17578
imp 17579 89
all 17580
imp 17581 89
* 1 17578
+ 17583 5
= 142 17584
imp 17585 89
all 17586
imp 17587 89
imp 17588 89
imp 17582 17589
imp 17590 89
= 1112 17470
imp 17592 89
all 17593
imp 17594 89
+ 17475 1110
= 142 17596
imp 17597 89
all 17598
imp 17599 89
imp 17600 89
imp 17595 17601
imp 17602 89
imp 17591 17603
imp 17576 17604
imp 8204 17345
all 17606
spec 17607 142 2238
spec 17605 1 17608
spec 107 486 2238
mp 17572 17609 17610
mp 17244 17611 2238
mp 17456 17568 17612
mp 17223 17441 17613
intro 17614
mp 17226 17268 17615
intro 17616
mp 17267 2238 17617
intro 17618
gen 17619
mp 17246 17260 17620
intro 17621
dne 17622
intro 17623
mp 1247 2238 2238
intro 17625
intro 17626
mp 1249 2238 17627
intro 17628
dne 17629
mp 1247 17624 17630
intro 17631
mp 1148 2238 2238
intro 17633
intro 17634
mp 1249 2238 17635
intro 17636
dne 17637
mp 1148 17632 17638
intro 17639
mp 1250 2238 2238
intro 17641
intro 17642
mp 1252 2238 17643
intro 17644
dne 17645
mp 1250 17640 17646
intro 17647
mp 604 2238 2238
intro 17649
intro 17650
mp 1252 2238 17651
intro 17652
dne 17653
mp 604 17648 17654
intro 17655
mp 1253 17656 2238
mp 17229 2238 17657
intro 17658
gen 17659
mp 1255 2238 17660
intro 17661
dne 17662
mp 17222 2238 17663
intro 17664
gen 17665
mp 1258 2238 17666
intro 17667
dne 17668
intro 17669
gen 17670
gen 17671
gen 17672
mp 1321 17221 17673
intro 17674
= 17 51
= 487 17316
imp 17677 89
all 17678
imp 17679 89
+ 17321 142
= 127 17681
imp 17682 89
all 17683
imp 17684 89
imp 17685 89
imp 17680 17686
imp 17687 89
= 7 17316
imp 17689 89
all 17690
imp 17691 89
+ 17321 5
= 127 17693
imp 17694 89
all 17695
imp 17696 89
imp 17697 89
imp 17692 17698
imp 17699 89
imp 17700 8891
imp 17688 17701
s 8424
= 184 17703
imp 17704 89
all 17705
imp 17706 89
* 1 17703
+ 17708 17
= 142 17709
imp 17710 89
all 17711
imp 17712 89
imp 17713 89
imp 17707 17714
imp 17715 89
= 7 17703
imp 17717 89
all 17718
imp 17719 89
+ 17708 5
= 142 17721
imp 17722 89
all 17723
imp 17724 89
imp 17725 89
imp 17720 17726
imp 17727 89
imp 17728 119
imp 17716 17729
all 17730
= 413 845
imp 17732 89
all 17733
imp 17734 89
imp 17735 89
imp 843 17736
imp 17737 89
= 413 970
imp 17739 89
all 17740
imp 17741 89
imp 17742 89
imp 969 17743
imp 17744 89
imp 17745 119
imp 17738 17746
all 17747
all 17748
all 17749
spec 983 5 2238
spec 17750 1 17751
spec 981 0 17752
spec 17731 17 17753
spec 17702 51 17754
mp 1219 17755 2238
mp 604 17756 2238
intro 17757
mp 1219 2238 2238
intro 17759
intro 17760
mp 1221 2238 17761
intro 17762
dne 17763
mp 1219 17758 17764
intro 17765
mp 1207 2238 2238
intro 17767
intro 17768
mp 1221 2238 17769
intro 17770
dne 17771
mp 1207 17766 17772
intro 17773
mp 1222 2238 2238
intro 17775
intro 17776
mp 1224 2238 17777
intro 17778
dne 17779
mp 1222 17774 17780
intro 17781
mp 1224 2238 17651
intro 17783
dne 17784
mp 604 17782 17785
intro 17786
mp 1225 17787 2238
mp 17676 2238 17788
intro 17789
gen 17790
mp 1227 2238 17791
intro 17792
dne 17793
mp 5543 2238 17794
intro 17795
gen 17796
mp 1230 2238 17797
intro 17798
dne 17799
intro 17800
gen 17801
gen 17802
mp 1235 17675 17803
intro 17804
imp 1259 89
all 17806
imp 17807 89
imp 1186 17808
all 17809
imp 1231 89
all 17811
imp 17812 89
ind 1186
spec 17811 51 2238
mp 658 17815 15723
intro 17816
mp 17813 17814 17817
imp 8235 89
all 17819
imp 17820 89
spec 17819 5114 2238
s 8330
+ 17823 1
= 17824 8210
imp 17825 89
all 17826
imp 17827 89
+ 8215 8330
= 17 17829
imp 17830 89
all 17831
imp 17832 89
imp 17833 89
imp 17828 17834
imp 17835 89
imp 17836 89
imp 8207 17837
imp 17838 89
imp 17839 89
imp 604 17840
imp 17841 89
imp 17842 89
all 17843
imp 17844 89
imp 17845 89
all 17846
imp 17847 89
imp 1309 17848
* 127 897
s 17850
+ 17851 1
= 17852 1154
imp 17853 89
all 17854
imp 17855 89
+ 1159 17850
= 17 17857
imp 17858 89
all 17859
imp 17860 89
imp 17861 89
imp 17856 17862
imp 17863 89
imp 17864 89
imp 8271 17865
imp 17866 89
imp 17867 89
imp 604 17868
imp 17869 89
imp 17870 89
all 17871
imp 17872 89
imp 17873 89
all 17874
imp 17875 89
imp 1381 17876
all 17877
spec 1182 17 2238
spec 17878 5 17879
spec 17849 1 17880
mp 1140 17881 2238
mp 1179 17822 17882
intro 17883
mp 17821 2238 17884
intro 17885
gen 17886
mp 1185 2238 17887
intro 17888
dne 17889
intro 17890
gen 17891
mp 17810 17818 17892
gen 17893
mp 1188 17805 17894
intro 17895
s 10117
+ 17897 1
= 17898 8210
imp 17899 89
all 17900
imp 17901 89
+ 8215 10117
= 17 17903
imp 17904 89
all 17905
imp 17906 89
imp 17907 89
imp 17902 17908
imp 17909 89
imp 17910 89
imp 8207 17911
imp 17912 89
imp 17913 89
imp 604 17914
imp 17915 89
imp 17916 89
all 17917
imp 17918 89
imp 17919 89
all 17920
imp 17921 89
s 10220
+ 17923 1
= 17924 16940
imp 17925 89
all 17926
imp 17927 89
+ 16945 10220
= 17 17929
imp 17930 89
all 17931
imp 17932 89
imp 17933 89
imp 17928 17934
imp 17935 89
imp 17936 89
imp 16937 17937
imp 17938 89
imp 17939 89
imp 604 17940
imp 17941 89
imp 17942 89
all 17943
imp 17944 89
imp 17945 89
all 17946
imp 17947 89
= 7 768
imp 17949 89
all 17950
imp 17951 89
* 1 768
+ 17953 5
= 413 17954
imp 17955 89
all 17956
imp 17957 89
imp 17958 89
imp 17952 17959
imp 17960 89
imp 17961 623
imp 16934 17962
all 17963
all 17964
imp 17965 89
imp 17936 17966
imp 17967 89
imp 17968 89
all 17969
imp 17970 89
imp 17971 89
all 17972
imp 906 623
imp 17055 17974
all 17975
all 17976
imp 17977 89
imp 17074 17978
imp 17979 89
imp 17980 89
all 17981
imp 17982 89
imp 17983 89
all 17984
imp 17985 89
= 1075 1044
imp 17987 89
all 17988
imp 17989 89
imp 17990 89
imp 1041 17991
imp 17992 89
imp 17993 623
imp 1035 17994
all 17995
all 17996
imp 17997 89
imp 1031 17998
imp 17999 89
imp 18000 89
all 18001
imp 18002 89
imp 18003 89
all 18004
imp 18005 89
all 18006
all 18007
spec 1067 5 2238
spec 18008 1 18009
spec 1065 258 18010
spec 17986 397 18011
* 413 1042
s 18013
+ 18014 1
= 18015 17061
imp 18016 89
all 18017
imp 18018 89
+ 17066 18013
= 17 18020
imp 18021 89
all 18022
imp 18023 89
imp 18024 89
imp 18019 18025
imp 18026 89
imp 18027 89
imp 17058 18028
imp 18029 89
imp 18030 89
imp 604 18031
imp 18032 89
imp 18033 89
all 18034
imp 18035 89
imp 18036 89
all 18037
imp 18038 89
= 184 2666
imp 18040 89
all 18041
imp 18042 89
imp 18043 2277
all 18044
all 18045
* 897 1075
s 18047
+ 18048 1
s 3308
* 18050 5
s 18051
= 18049 18052
imp 18053 89
all 18054
imp 18055 89
* 1 18052
+ 18057 18047
= 17 18058
imp 18059 89
all 18060
imp 18061 89
imp 18062 89
imp 18056 18063
imp 18064 89
imp 18065 89
imp 18046 18066
imp 18067 89
imp 18068 89
imp 604 18069
imp 18070 89
imp 18071 89
all 18072
imp 18073 89
imp 18074 89
all 18075
imp 18076 89
= 127 597
imp 18078 89
all 18079
imp 18080 89
imp 18081 89
imp 595 18082
imp 18083 89
= 348 2313
imp 18085 89
all 18086
imp 18087 89
imp 18088 89
imp 2312 18089
imp 18090 89
imp 17253 18091
imp 17055 18092
all 18093
all 18094
= 127 18020
imp 18096 89
all 18097
imp 18098 89
imp 18099 89
imp 18019 18100
imp 18101 89
imp 18102 89
imp 18095 18103
imp 18104 89
imp 18105 89
imp 18084 18106
imp 18107 89
imp 18108 89
all 18109
imp 18110 89
spec 18075 5 2238
spec 18109 1 2238
= 589 17703
imp 18114 89
all 18115
imp 18116 89
+ 17708 51
= 142 18118
imp 18119 89
all 18120
imp 18121 89
imp 18122 89
imp 18117 18123
imp 18124 89
= 246 1141
imp 18126 89
all 18127
imp 18128 89
= 246 4606
imp 18130 89
all 18131
imp 18132 89
* 51 142
s 18134
= 7 18135
imp 18136 89
all 18137
imp 18138 89
* 1 18135
+ 18140 5
= 348 18141
imp 18142 89
all 18143
imp 18144 89
imp 18145 89
imp 18139 18146
imp 18147 89
imp 18148 17700
imp 18133 18149
spec 17964 0 2238
spec 18150 51 18151
spec 256 348 2238
mp 18129 18152 18153
mp 18125 18154 2238
mp 604 2238 18155
= 5 897
imp 18157 89
* 627 348
s 18159
= 1354 18160
imp 18161 89
all 18162
imp 18163 89
* 1 18160
+ 18165 1352
= 413 18166
imp 18167 89
all 18168
imp 18169 89
imp 18170 89
imp 18164 18171
imp 18172 89
+ 627 1
= 18174 3308
imp 18175 89
all 18176
imp 18177 89
+ 17373 1
= 18179 2664
imp 18180 89
all 18181
imp 18182 89
* 17373 413
s 18184
= 7 18185
imp 18186 89
all 18187
imp 18188 89
* 1 18185
+ 18190 5
= 897 18191
imp 18192 89
all 18193
imp 18194 89
imp 18195 89
imp 18189 18196
imp 18197 89
* 17373 142
s 18199
= 7 18200
imp 18201 89
all 18202
imp 18203 89
* 1 18200
+ 18205 5
= 348 18206
imp 18207 89
all 18208
imp 18209 89
imp 18210 89
imp 18204 18211
imp 18212 89
imp 18198 18213
imp 18183 18214
imp 1051 17961
imp 18043 18216
all 18217
spec 18218 6 2238
spec 18215 11998 18219
= 18179 6
imp 18221 89
all 18222
imp 18223 89
imp 3871 18224
spec 190 6 2238
spec 18225 897 18226
mp 1431 18227 2238
mp 18178 18220 18228
= 508 1075
imp 18230 89
all 18231
imp 18232 89
* 258 413
s 18234
= 7 18235
imp 18236 89
all 18237
imp 18238 89
* 1 18235
+ 18240 5
= 897 18241
imp 18242 89
all 18243
imp 18244 89
imp 18245 89
imp 18239 18246
imp 18247 89
= 2308 18185
imp 18249 89
all 18250
imp 18251 89
+ 18190 2306
= 897 18253
imp 18254 89
all 18255
imp 18256 89
imp 18257 89
imp 18252 18258
imp 18259 89
imp 18248 18260
imp 18233 18261
* 627 897
s 18263
= 2264 18264
imp 18265 89
all 18266
imp 18267 89
* 1 18264
+ 18269 2262
= 1042 18270
imp 18271 89
all 18272
imp 18273 89
imp 18274 89
imp 18268 18275
imp 18276 89
imp 1051 18277
imp 5421 18278
all 18279
spec 18280 5 2238
spec 18262 1 18281
mp 1431 18282 2238
all 18218
= 184 2701
imp 18285 89
all 18286
imp 18287 89
imp 18288 1085
all 18289
all 18290
= 508 2664
imp 18292 89
all 18293
imp 18294 89
imp 977 18248
imp 18295 18296
imp 18291 18297
= 184 3910
imp 18299 89
all 18300
imp 18301 89
* 183 1075
s 18303
= 7 18304
imp 18305 89
all 18306
imp 18307 89
* 1 18304
+ 18309 5
= 2305 18310
imp 18311 89
all 18312
imp 18313 89
imp 18314 89
imp 18308 18315
imp 18316 89
imp 18317 1051
imp 18302 18318
all 18319
all 18320
imp 17961 1051
imp 18043 18322
imp 18321 18323
all 18324
* 183 2305
s 18326
= 7 18327
imp 18328 89
all 18329
imp 18330 89
* 1 18327
+ 18332 5
= 2261 18333
imp 18334 89
all 18335
imp 18336 89
imp 18337 89
imp 18331 18338
imp 18339 89
imp 18340 1084
imp 890 18341
all 18342
all 18343
imp 906 1084
imp 1092 18345
imp 18344 18346
all 18347
all 18348
* 183 2261
s 18350
= 7 18351
imp 18352 89
all 18353
imp 18354 89
* 1 18351
+ 18356 5
= 2371 18357
imp 18358 89
all 18359
imp 18360 89
imp 18361 89
imp 18355 18362
imp 18363 89
= 2305 899
imp 18365 89
all 18366
imp 18367 89
imp 18368 89
imp 896 18369
imp 18370 89
imp 18364 18371
imp 890 18372
all 18373
all 18374
= 1042 996
imp 18376 89
all 18377
imp 18378 89
imp 18379 89
imp 994 18380
imp 18381 89
imp 18382 18317
imp 1092 18383
imp 18375 18384
all 18385
all 18386
all 18387
* 183 2371
s 18389
= 7 18390
imp 18391 89
all 18392
imp 18393 89
* 1 18390
+ 18395 5
= 2477 18396
imp 18397 89
all 18398
imp 18399 89
imp 18400 89
imp 18394 18401
imp 18402 89
imp 18403 906
imp 890 18404
all 18405
all 18406
imp 1099 18340
imp 1092 18408
imp 18407 18409
all 18410
all 18411
all 18412
all 18413
= 3760 1077
imp 18415 89
all 18416
imp 18417 89
imp 18418 89
imp 1074 18419
imp 18420 89
imp 18421 906
imp 890 18422
all 18423
all 18424
= 2371 899
imp 18426 89
all 18427
imp 18428 89
imp 18429 89
imp 896 18430
imp 18431 89
imp 1099 18432
imp 1092 18433
imp 18425 18434
all 18435
all 18436
all 18437
all 18438
all 18439
spec 1108 348 2238
spec 18440 142 18441
spec 18414 127 18442
spec 18388 17 18443
spec 18349 4606 18444
spec 18325 5 18445
spec 18298 1 18446
mp 18284 18447 2238
mp 16934 18448 2238
mp 623 18449 2238
mp 17961 18283 18450
mp 18173 18229 18451
intro 18452
= 25 1042
imp 18454 89
all 18455
imp 18456 89
imp 531 3871
imp 136 18458
spec 225 5 2238
spec 18459 897 18460
spec 12799 897 12800
mp 16934 18462 2238
mp 18457 18461 18463
mp 18158 18464 2238
mp 1431 18453 18465
mp 1366 2238 18466
intro 18467
s 13484
+ 18469 1
s 6
* 18471 142
s 18472
= 18470 18473
imp 18474 89
all 18475
imp 18476 89
* 1 18473
+ 18478 13484
= 348 18479
imp 18480 89
all 18481
imp 18482 89
imp 18483 89
imp 18477 18484
imp 18485 89
subst 321 5 897 2238 5617
s 2664
* 18488 142
s 18489
= 2308 18490
imp 18491 89
all 18492
imp 18493 89
* 1 18490
+ 18495 2306
= 348 18496
imp 18497 89
all 18498
imp 18499 89
imp 18500 89
imp 18494 18501
imp 18502 89
* 3308 127
s 18504
= 7 18505
imp 18506 89
all 18507
imp 18508 89
* 1 18505
+ 18510 5
= 142 18511
imp 18512 89
all 18513
imp 18514 89
imp 18515 89
imp 18509 18516
imp 18517 89
= 4607 18505
imp 18519 89
all 18520
imp 18521 89
+ 18510 897
= 142 18523
imp 18524 89
all 18525
imp 18526 89
imp 18527 89
imp 18522 18528
imp 18529 89
* 2664 142
s 18531
= 3309 18532
imp 18533 89
all 18534
imp 18535 89
* 1 18532
+ 18537 1042
= 348 18538
imp 18539 89
all 18540
imp 18541 89
imp 18542 89
imp 18536 18543
imp 18544 89
= 7 18532
imp 18546 89
all 18547
imp 18548 89
+ 18537 5
= 348 18550
imp 18551 89
all 18552
imp 18553 89
imp 18554 89
imp 18549 18555
imp 18556 89
= 897 1
imp 18557 18558
imp 18545 18559
* 2666 348
s 18561
= 184 18562
imp 18563 89
all 18564
imp 18565 89
* 1 18562
+ 18567 17
= 413 18568
imp 18569 89
all 18570
imp 18571 89
imp 18572 89
imp 18566 18573
imp 18574 89
= 7 18562
imp 18576 89
all 18577
imp 18578 89
+ 18567 5
= 413 18580
imp 18581 89
all 18582
imp 18583 89
imp 18584 89
imp 18579 18585
imp 18586 89
imp 18587 119
imp 18575 18588
all 18589
= 184 18235
imp 18591 89
all 18592
imp 18593 89
+ 18240 17
= 897 18595
imp 18596 89
all 18597
imp 18598 89
imp 18599 89
imp 18594 18600
imp 18601 89
imp 18248 119
imp 18602 18603
all 18604
all 18605
= 1042 845
imp 18607 89
all 18608
imp 18609 89
imp 18610 89
imp 843 18611
imp 18612 89
= 1042 970
imp 18614 89
all 18615
imp 18616 89
imp 18617 89
imp 969 18618
imp 18619 89
imp 18620 119
imp 18613 18621
all 18622
all 18623
all 18624
spec 983 127 2238
spec 18625 17 18626
spec 18606 897 18627
spec 18590 413 18628
spec 18560 1 18629
* 3308 348
s 18631
= 4607 18632
imp 18633 89
all 18634
imp 18635 89
* 1 18632
+ 18637 897
= 413 18638
imp 18639 89
all 18640
imp 18641 89
imp 18642 89
imp 18636 18643
imp 18644 89
= 3309 3308
imp 18646 89
all 18647
imp 18648 89
= 2665 2664
imp 18650 89
all 18651
imp 18652 89
* 2664 413
s 18654
= 7 18655
imp 18656 89
all 18657
imp 18658 89
* 1 18655
+ 18660 5
= 897 18661
imp 18662 89
all 18663
imp 18664 89
imp 18665 89
imp 18659 18666
imp 18667 89
imp 18668 18557
imp 18653 18669
spec 18218 897 2238
spec 18670 413 18671
spec 107 4606 2238
mp 18649 18672 18673
mp 18645 18674 2238
mp 18530 18630 18675
= 184 808
imp 18677 89
all 18678
imp 18679 89
* 1 808
+ 18681 17
= 348 18682
imp 18683 89
all 18684
imp 18685 89
imp 18686 89
imp 18680 18687
imp 18688 89
subst 18689 5 897 2238 2238
mp 18518 18676 18690
subst 18503 413 1 18691 2238
subst 18486 897 5 18487 18692
mp 1366 2238 18693
intro 18694
mp 18158 18468 18695
intro 18696
dne 18697
intro 18698
intro 18699
gen 18700
gen 18701
mp 16937 2238 18702
mp 17936 18703 2238
intro 18704
mp 17939 18156 18705
intro 18706
mp 17942 18113 18707
intro 18708
mp 18111 18112 18709
intro 18710
intro 18711
mp 17965 2238 2238
intro 18713
intro 18714
mp 17967 2238 18715
intro 18716
dne 18717
mp 17965 18712 18718
intro 18719
mp 17936 2238 2238
intro 18721
intro 18722
mp 17967 2238 18723
intro 18724
dne 18725
mp 17936 18720 18726
intro 18727
mp 17968 18728 2238
mp 18077 2238 18729
intro 18730
gen 18731
mp 17970 2238 18732
intro 18733
dne 18734
mp 18039 2238 18735
intro 18736
gen 18737
mp 17973 18012 18738
intro 18739
dne 18740
intro 18741
mp 1031 2238 2238
intro 18743
intro 18744
mp 1130 2238 18745
intro 18746
dne 18747
mp 1031 18742 18748
intro 18749
mp 1128 2238 2238
intro 18751
intro 18752
mp 1130 2238 18753
intro 18754
dne 18755
mp 1128 18750 18756
intro 18757
mp 1131 2238 2238
intro 18759
intro 18760
mp 1133 2238 18761
intro 18762
dne 18763
mp 1131 18758 18764
intro 18765
mp 1133 2238 17651
intro 18767
dne 18768
mp 604 18766 18769
intro 18770
mp 1134 18771 2238
mp 17948 2238 18772
intro 18773
gen 18774
mp 1136 2238 18775
intro 18776
dne 18777
mp 17922 2238 18778
intro 18779
gen 18780
mp 1139 2238 18781
intro 18782
dne 18783
intro 18784
gen 18785
gen 18786
gen 18787
mp 1183 17896 18788
intro 18789
* 258 897
s 18791
= 7 18792
imp 18793 89
all 18794
imp 18795 89
* 1 18792
+ 18797 5
= 1042 18798
imp 18799 89
all 18800
imp 18801 89
imp 18802 89
imp 18796 18803
imp 18804 89
imp 18805 89
all 18806
imp 1084 89
all 18808
imp 18809 89
= 2305 616
imp 18811 89
all 18812
imp 18813 89
imp 18814 89
imp 614 18815
imp 18816 89
imp 18817 89
all 18818
imp 18819 89
all 18820
spec 730 413 2238
spec 18821 348 18822
spec 18810 5 18823
= 184 18792
imp 18825 89
all 18826
imp 18827 89
+ 18797 17
= 1042 18829
imp 18830 89
all 18831
imp 18832 89
imp 18833 89
imp 18828 18834
imp 18835 89
* 486 1042
s 18837
= 7 18838
imp 18839 89
all 18840
imp 18841 89
* 1 18838
+ 18843 5
= 1075 18844
imp 18845 89
all 18846
imp 18847 89
imp 18848 89
imp 18842 18849
imp 18850 89
* 486 413
s 18852
= 184 18853
imp 18854 89
all 18855
imp 18856 89
* 1 18853
+ 18858 17
= 897 18859
imp 18860 89
all 18861
imp 18862 89
imp 18863 89
imp 18857 18864
imp 18865 89
= 7 18853
imp 18867 89
all 18868
imp 18869 89
+ 18858 5
= 897 18871
imp 18872 89
all 18873
imp 18874 89
imp 18875 89
imp 18870 18876
imp 18877 89
imp 18878 119
imp 18866 18879
* 488 897
s 18881
= 184 18882
imp 18883 89
all 18884
imp 18885 89
* 1 18882
+ 18887 17
= 1042 18888
imp 18889 89
all 18890
imp 18891 89
imp 18892 89
imp 18886 18893
imp 18894 89
= 7 18882
imp 18896 89
all 18897
imp 18898 89
+ 18887 5
= 1042 18900
imp 18901 89
all 18902
imp 18903 89
imp 18904 89
imp 18899 18905
imp 18906 89
imp 18907 119
imp 18895 18908
all 18909
* 258 1042
s 18911
= 184 18912
imp 18913 89
all 18914
imp 18915 89
* 1 18912
+ 18917 17
= 1075 18918
imp 18919 89
all 18920
imp 18921 89
imp 18922 89
imp 18916 18923
imp 18924 89
= 7 18912
imp 18926 89
all 18927
imp 18928 89
+ 18917 5
= 1075 18930
imp 18931 89
all 18932
imp 18933 89
imp 18934 89
imp 18929 18935
imp 18936 89
imp 18937 119
imp 18925 18938
all 18939
all 18940
= 2305 845
imp 18942 89
all 18943
imp 18944 89
imp 18945 89
imp 843 18946
imp 18947 89
= 2305 970
imp 18949 89
all 18950
imp 18951 89
imp 18952 89
imp 969 18953
imp 18954 89
imp 18955 119
imp 18948 18956
all 18957
all 18958
all 18959
spec 983 348 2238
spec 18960 142 18961
spec 18941 17 18962
spec 18910 1 18963
spec 18880 5 18964
imp 18851 18878
imp 5499 18966
imp 1035 18318
all 18968
spec 18969 17 2238
spec 18967 1 18970
mp 8541 18971 2238
mp 18805 18972 2238
mp 17372 18965 18973
mp 17539 18974 2238
subst 18851 1 5 18975 2238
mp 18836 2238 18976
intro 18977
gen 18978
mp 18807 18824 18979
intro 18980
dne 18981
intro 18982
intro 18983
intro 18984
gen 18985
gen 18986
gen 18987
gen 18988
gen 18989
gen 18990
gen 18991
mp 1109 18790 18992
intro 18993
imp 755 697
imp 250 18995
all 18996
= 8773 5
imp 18998 89
all 18999
imp 19000 89
imp 19001 89
imp 18997 19002
imp 19003 89
imp 19004 89
imp 250 19005
imp 19006 89
imp 19007 89
all 19008
+ 413 127
+ 19010 1
= 19011 5
imp 19012 89
all 19013
imp 19014 89
imp 19015 89
imp 700 19016
imp 19017 89
imp 19018 89
imp 250 19019
imp 19020 89
imp 19021 89
all 19022
imp 19023 89
spec 710 128 2238
spec 19024 5 19025
imp 1084 623
imp 1263 19027
all 19028
all 19029
imp 19030 89
imp 1333 19031
imp 19032 89
imp 19033 89
all 19034
imp 19035 89
imp 19036 89
all 19037
imp 19038 89
imp 1051 1003
imp 1035 19040
all 19041
all 19042
imp 19043 89
all 19044
= 8 348
imp 19046 89
all 19047
imp 19048 89
imp 19049 697
imp 250 19050
all 19051
imp 1084 1003
imp 1263 19053
all 19054
all 19055
imp 19056 89
all 19057
imp 19058 89
imp 12813 19059
imp 19052 19060
imp 250 19061
= 9453 5
imp 19063 89
all 19064
imp 19065 89
imp 18317 1003
imp 890 19067
all 19068
all 19069
imp 19070 89
all 19071
imp 19072 89
imp 19066 19073
imp 700 19074
imp 250 19075
all 19076
= 2261 899
imp 19078 89
all 19079
imp 19080 89
imp 19081 89
imp 896 19082
imp 19083 89
imp 19084 1003
imp 890 19085
all 19086
all 19087
imp 19088 89
all 19089
imp 19090 89
imp 17418 19091
imp 700 19092
imp 250 19093
all 19094
all 19095
spec 1016 142 2238
spec 19096 127 19097
spec 19077 17 19098
spec 19062 1 19099
mp 250 19100 2238
mp 18997 19101 2238
= 8756 8772
imp 19103 89
all 19104
imp 19105 89
= 8781 19010
imp 19107 89
all 19108
imp 19109 89
imp 19015 12813
imp 19110 19111
= 9453 17
imp 19113 89
all 19114
imp 19115 89
imp 123 19066
imp 19116 19117
all 19118
spec 140 142 2238
spec 19119 8761 19120
spec 19112 1 19121
= 8761 8761
spec 19104 5 2238
refl 8761
law 19125
mp 19123 19124 19126
intro 19127
mp 19106 19122 19128
mp 19001 19129 2238
mp 8760 19102 19130
= 3985 1436
imp 19132 89
all 19133
imp 19134 89
+ 1441 348
= 17 19136
imp 19137 89
all 19138
imp 19139 89
imp 19140 89
imp 19135 19141
imp 19142 89
imp 18317 623
imp 1431 19144
all 19145
all 19146
imp 19147 89
imp 19143 19148
imp 19149 89
imp 19150 89
all 19151
imp 19152 89
imp 19153 89
all 19154
imp 19155 89
* 488 127
s 19157
= 487 19158
imp 19159 89
all 19160
imp 19161 89
* 1 19158
+ 19163 142
= 5 19164
imp 19165 89
all 19166
imp 19167 89
imp 19168 89
imp 19162 19169
imp 19170 89
= 142 17954
imp 19172 89
all 19173
imp 19174 89
imp 19175 89
imp 17952 19176
imp 19177 89
= 127 17954
imp 19179 89
all 19180
imp 19181 89
imp 19182 89
imp 17952 19183
imp 19184 89
imp 19178 19185
imp 1263 19186
all 19187
all 19188
imp 19189 89
imp 19171 19190
imp 19191 89
imp 19192 89
all 19193
imp 19049 803
imp 250 19195
all 19196
= 8 413
imp 19198 89
all 19199
imp 19200 89
imp 19201 876
imp 250 19202
all 19203
* 1141 142
s 19205
= 184 19206
imp 19207 89
all 19208
imp 19209 89
* 1 19206
+ 19211 17
= 5 19212
imp 19213 89
all 19214
imp 19215 89
imp 19216 89
imp 19210 19217
imp 19218 89
= 348 899
imp 19220 89
all 19221
imp 19222 89
imp 19223 89
imp 896 19224
imp 19225 89
imp 19226 913
imp 1431 19227
all 19228
all 19229
imp 19230 89
imp 19219 19231
imp 19232 89
imp 19233 89
all 19234
imp 19235 89
imp 693 19236
imp 19204 19237
imp 301 19238
imp 693 759
imp 250 19240
all 19241
= 5 17532
imp 19243 89
all 19244
imp 19245 89
imp 19246 89
imp 17531 19247
imp 19248 89
= 413 1044
imp 19250 89
all 19251
imp 19252 89
imp 19253 89
imp 1041 19254
imp 19255 89
= 127 1044
imp 19257 89
all 19258
imp 19259 89
imp 19260 89
imp 1041 19261
imp 19262 89
imp 19256 19263
imp 890 19264
all 19265
all 19266
imp 19267 89
imp 19249 19268
imp 19269 89
imp 19270 89
all 19271
imp 19272 89
imp 755 19273
imp 19242 19274
imp 751 19275
all 19276
spec 929 1 2238
spec 928 5 19278
spec 19277 127 19279
spec 19239 17 19280
mp 326 19281 2238
mp 19197 19282 2238
= 19011 17
imp 19284 89
all 19285
imp 19286 89
= 128 19010
imp 19288 89
all 19289
imp 19290 89
+ 897 142
= 143 19292
imp 19293 89
all 19294
imp 19295 89
+ 19292 1
= 19297 5
imp 19298 89
all 19299
imp 19300 89
imp 19301 988
imp 19296 19302
spec 15142 8772 15143
spec 19303 5 19304
= 8650 8772
spec 19289 348 2238
spec 8550 348 8551
mp 19306 19307 19308
intro 19309
mp 19291 19305 19310
mp 19287 19311 2238
mp 132 19283 19312
= 3959 9348
imp 19314 89
all 19315
imp 19316 89
+ 9353 413
= 17 19318
imp 19319 89
all 19320
imp 19321 89
imp 19322 89
imp 19317 19323
imp 19324 89
imp 18340 623
imp 3744 19326
all 19327
all 19328
imp 19329 89
imp 19325 19330
imp 19331 89
imp 19332 89
all 19333
imp 19334 89
imp 19335 89
all 19336
imp 19337 89
spec 19336 1 2238
imp 1084 19185
imp 1263 19340
all 19341
all 19342
imp 19343 89
imp 19171 19344
imp 19345 89
spec 19151 17 2238
mp 19171 2238 2238
= 348 18241
imp 19349 89
all 19350
imp 19351 89
imp 19352 89
imp 18239 19353
imp 19354 89
= 142 18241
imp 19356 89
all 19357
imp 19358 89
imp 19359 89
imp 18239 19360
imp 19361 89
imp 19355 19362
imp 3822 19363
= 348 1044
imp 19365 89
all 19366
imp 19367 89
imp 19368 89
imp 1041 19369
imp 19370 89
imp 19256 19371
imp 3744 19372
all 19373
spec 19374 5 2238
spec 19364 1 19375
mp 1263 19376 2238
* 258 1075
s 19378
= 7 19379
imp 19380 89
all 19381
imp 19382 89
* 1 19379
+ 19384 5
= 2305 19385
imp 19386 89
all 19387
imp 19388 89
imp 19389 89
imp 19383 19390
imp 19391 89
imp 19392 19355
imp 3822 19393
imp 18340 19256
imp 3744 19395
all 19396
spec 19397 5 2238
spec 19394 1 19398
mp 1263 19399 2238
mp 1084 19400 2238
mp 19178 19377 19401
intro 19402
intro 19403
gen 19404
gen 19405
mp 19343 19348 19406
intro 19407
mp 19346 19347 19408
intro 19409
mp 19153 19339 19410
intro 19411
intro 19412
mp 19189 2238 2238
intro 19414
intro 19415
mp 19191 2238 19416
intro 19417
dne 19418
mp 19189 19413 19419
intro 19420
intro 19348
intro 19422
mp 19191 2238 19423
intro 19424
dne 19425
mp 19171 19421 19426
intro 19427
mp 19192 19428 2238
mp 19338 2238 19429
intro 19430
gen 19431
mp 19194 19313 19432
intro 19433
dne 19434
mp 19156 2238 19435
intro 19436
gen 19437
mp 19045 19131 19438
intro 19439
dne 19440
intro 19441
mp 19001 2238 2238
intro 19443
intro 19444
mp 19003 2238 19445
intro 19446
dne 19447
mp 19001 19442 19448
intro 19449
mp 18997 2238 2238
intro 19451
intro 19452
mp 19003 2238 19453
intro 19454
dne 19455
mp 18997 19450 19456
intro 19457
mp 19004 2238 2238
intro 19459
intro 19460
mp 19006 2238 19461
intro 19462
dne 19463
mp 19004 19458 19464
intro 19465
mp 250 2238 2238
intro 19467
intro 19468
mp 19006 2238 19469
intro 19470
dne 19471
mp 250 19466 19472
intro 19473
mp 19007 19474 2238
mp 19039 2238 19475
intro 19476
gen 19477
mp 19009 19026 19478
intro 19479
dne 19480
gen 19481
gen 19482
gen 19483
gen 19484
mp 1068 18994 19485
intro 19486
imp 1051 19185
imp 1871 19488
all 19489
all 19490
imp 19491 89
all 19492
imp 19493 89
imp 693 19494
all 19495
spec 19495 5 2238
mp 10679 19497 10701
intro 19498
= 184 486
imp 19500 89
all 19501
imp 19502 89
imp 19503 19488
all 19504
all 19505
imp 19506 89
all 19507
imp 19508 89
imp 280 19509
imp 19495 19510
all 19511
imp 608 1004
all 19513
all 19514
imp 19515 89
all 19516
imp 19517 89
imp 8007 19518
ind 19495
= 0 616
imp 19521 89
all 19522
imp 19523 89
imp 19524 89
imp 614 19525
imp 19526 89
imp 17961 19527
imp 608 19528
all 19529
all 19530
spec 19516 0 2238
= 508 0
imp 19533 89
all 19534
imp 19535 89
imp 112 3871
imp 19536 19537
spec 3884 0 3885
spec 19538 5 19539
mp 608 19540 2238
mp 8007 19541 8012
mp 5587 5588 19542
intro 19543
dne 19544
intro 19545
intro 19546
gen 19547
gen 19548
mp 19531 19532 19549
intro 19550
intro 19551
mp 19519 19520 19552
mp 693 2238 2238
= 184 488
imp 19555 89
all 19556
imp 19557 89
imp 1084 913
imp 19558 19559
all 19560
all 19561
imp 19562 89
all 19563
imp 19564 89
imp 18248 89
all 19566
imp 1051 89
all 19568
imp 19569 89
= 1075 616
imp 19571 89
all 19572
imp 19573 89
imp 19574 89
imp 614 19575
imp 19576 89
imp 19577 89
all 19578
imp 19579 89
all 19580
spec 730 348 2238
spec 19581 142 19582
spec 19570 5 19583
imp 18317 19263
imp 1145 19585
all 19586
all 19587
imp 19588 89
all 19589
imp 19590 89
* 486 348
s 19592
= 184 19593
imp 19594 89
all 19595
imp 19596 89
* 1 19593
+ 19598 17
= 5 19599
imp 19600 89
all 19601
imp 19602 89
imp 19603 89
imp 19597 19604
imp 19605 89
imp 19371 19263
imp 1035 19607
all 19608
all 19609
imp 19610 89
imp 19606 19611
imp 19612 89
imp 19613 89
all 19614
imp 19049 1930
imp 250 19616
all 19617
* 488 413
s 19619
= 184 19620
imp 19621 89
all 19622
imp 19623 89
* 1 19620
+ 19625 17
= 5 19626
imp 19627 89
all 19628
imp 19629 89
imp 19630 89
imp 19624 19631
imp 19632 89
= 413 1077
imp 19634 89
all 19635
imp 19636 89
imp 19637 89
imp 1074 19638
imp 19639 89
= 127 1077
imp 19641 89
all 19642
imp 19643 89
imp 19644 89
imp 1074 19645
imp 19646 89
imp 19640 19647
imp 1263 19648
all 19649
all 19650
imp 19651 89
imp 19633 19652
imp 19653 89
imp 19654 89
all 19655
imp 19656 89
imp 19049 19657
imp 19618 19658
imp 2067 19659
imp 693 2552
imp 250 19661
all 19662
= 5 18829
imp 19664 89
all 19665
imp 19666 89
imp 19667 89
imp 18828 19668
imp 19669 89
= 897 18310
imp 19671 89
all 19672
imp 19673 89
imp 19674 89
imp 18308 19675
imp 19676 89
= 127 18310
imp 19678 89
all 19679
imp 19680 89
imp 19681 89
imp 18308 19682
imp 19683 89
imp 19677 19684
imp 890 19685
all 19686
all 19687
imp 19688 89
imp 19670 19689
imp 19690 89
imp 19691 89
all 19692
imp 19693 89
imp 19201 19694
imp 19663 19695
imp 2540 19696
all 19697
= 1042 899
imp 19699 89
all 19700
imp 19701 89
imp 19702 89
imp 896 19703
imp 19704 89
imp 19705 913
imp 890 19706
all 19707
all 19708
imp 19709 89
imp 886 19710
imp 19711 89
imp 19712 89
all 19713
imp 19714 89
imp 693 19715
imp 879 19716
imp 301 19717
all 19718
all 19719
spec 929 5 2238
spec 19720 127 19721
spec 19698 17 19722
spec 19660 1 19723
mp 751 19724 2238
= 8 897
imp 19726 89
all 19727
imp 19728 89
imp 19729 1930
imp 250 19730
spec 19731 1 2238
mp 250 19732 2238
= 143 413
imp 19734 89
all 19735
imp 19736 89
imp 8760 123
imp 10781 19738
spec 140 1 2238
spec 139 127 19740
spec 19739 348 19741
mp 755 19742 2238
mp 19737 19743 2238
mp 19201 19733 19744
intro 19745
intro 19746
gen 19747
mp 762 19725 19748
= 9453 142
imp 19750 89
all 19751
imp 19752 89
imp 17418 123
imp 18457 19754
spec 139 413 19740
spec 19755 127 19756
* 486 897
s 19758
= 7 19759
imp 19760 89
all 19761
imp 19762 89
* 1 19759
+ 19764 5
= 1042 19765
imp 19766 89
all 19767
imp 19768 89
imp 19769 89
imp 19763 19770
imp 19771 89
= 8 1042
imp 19773 89
all 19774
imp 19775 89
imp 19772 19776
= 8 1075
imp 19778 89
all 19779
imp 19780 89
imp 1084 19781
all 19782
= 8 2305
imp 19784 89
all 19785
imp 19786 89
imp 18817 19787
all 19788
all 19789
spec 934 413 2238
spec 19790 348 19791
spec 19783 17 19792
spec 19777 1 19793
mp 18248 19794 2238
mp 19729 19757 19795
mp 19753 19796 2238
mp 755 19749 19797
imp 18340 19647
imp 8204 19799
all 19800
all 19801
imp 19802 89
all 19803
imp 19804 89
spec 19803 1 2238
= 5 348
imp 19807 89
= 508 897
imp 19809 89
all 19810
imp 19811 89
= 413 18930
imp 19813 89
all 19814
imp 19815 89
imp 19816 89
imp 18929 19817
imp 19818 89
= 142 18930
imp 19820 89
all 19821
imp 19822 89
imp 19823 89
imp 18929 19824
imp 19825 89
imp 19819 19826
imp 19812 19827
= 348 18310
imp 19829 89
all 19830
imp 19831 89
imp 19832 89
imp 18308 19833
imp 19834 89
imp 19677 19835
imp 1431 19836
all 19837
spec 19838 5 2238
spec 19828 1 19839
mp 1035 19840 2238
* 258 2305
s 19842
= 7 19843
imp 19844 89
all 19845
imp 19846 89
* 1 19843
+ 19848 5
= 2261 19849
imp 19850 89
all 19851
imp 19852 89
imp 19853 89
imp 19847 19854
imp 19855 89
imp 19856 19819
imp 19812 19857
imp 18364 19677
imp 1431 19859
all 19860
spec 19861 5 2238
spec 19858 1 19862
mp 1035 19863 2238
mp 18317 19864 2238
mp 19371 19841 19865
intro 19866
spec 18459 348 18460
mp 1145 12801 2238
mp 10786 19868 19869
mp 19808 19870 2238
mp 1035 19867 19871
mp 19263 2238 19872
intro 19873
* 6 1042
s 19875
= 184 19876
imp 19877 89
all 19878
imp 19879 89
* 1 19876
+ 19881 17
= 142 19882
imp 19883 89
all 19884
imp 19885 89
imp 19886 89
imp 19880 19887
imp 19888 89
subst 321 5 348 2238 5617
* 1141 1075
s 19891
= 7 19892
imp 19893 89
all 19894
imp 19895 89
* 1 19892
+ 19897 5
= 2305 19898
imp 19899 89
all 19900
imp 19901 89
imp 19902 89
imp 19896 19903
imp 19904 89
* 4606 1042
s 19906
= 7 19907
imp 19908 89
all 19909
imp 19910 89
* 1 19907
+ 19912 5
= 142 19913
imp 19914 89
all 19915
imp 19916 89
imp 19917 89
imp 19911 19918
imp 19919 89
= 487 19892
imp 19921 89
all 19922
imp 19923 89
+ 19897 142
= 2305 19925
imp 19926 89
all 19927
imp 19928 89
imp 19929 89
imp 19924 19930
imp 19931 89
* 4606 2305
s 19933
= 3985 19934
imp 19935 89
all 19936
imp 19937 89
* 1 19934
+ 19939 348
= 2261 19940
imp 19941 89
all 19942
imp 19943 89
imp 19944 89
imp 19938 19945
imp 19946 89
= 7 19934
imp 19948 89
all 19949
imp 19950 89
+ 19939 5
= 2261 19952
imp 19953 89
all 19954
imp 19955 89
imp 19956 89
imp 19951 19957
imp 19958 89
imp 19959 3990
imp 19947 19960
* 3308 2261
s 19962
= 184 19963
imp 19964 89
all 19965
imp 19966 89
* 1 19963
+ 19968 17
= 2371 19969
imp 19970 89
all 19971
imp 19972 89
imp 19973 89
imp 19967 19974
imp 19975 89
= 7 19963
imp 19977 89
all 19978
imp 19979 89
+ 19968 5
= 2371 19981
imp 19982 89
all 19983
imp 19984 89
imp 19985 89
imp 19980 19986
imp 19987 89
imp 19988 119
imp 19976 19989
all 19990
* 258 2371
s 19992
= 184 19993
imp 19994 89
all 19995
imp 19996 89
* 1 19993
+ 19998 17
= 2477 19999
imp 20000 89
all 20001
imp 20002 89
imp 20003 89
imp 19997 20004
imp 20005 89
= 7 19993
imp 20007 89
all 20008
imp 20009 89
+ 19998 5
= 2477 20011
imp 20012 89
all 20013
imp 20014 89
imp 20015 89
imp 20010 20016
imp 20017 89
imp 20018 119
imp 20006 20019
all 20020
all 20021
= 3760 845
imp 20023 89
all 20024
imp 20025 89
imp 20026 89
imp 843 20027
imp 20028 89
= 3760 970
imp 20030 89
all 20031
imp 20032 89
imp 20033 89
imp 969 20034
imp 20035 89
imp 20036 119
imp 20029 20037
all 20038
all 20039
all 20040
spec 983 1075 2238
spec 20041 1042 20042
spec 20022 348 20043
spec 19991 127 20044
spec 19961 1 20045
mp 19932 20046 2238
mp 19905 20047 2238
subst 19920 127 1 20048 2238
intro 20049
* 6 2305
s 20051
= 184 20052
imp 20053 89
all 20054
imp 20055 89
* 1 20052
+ 20057 17
= 2261 20058
imp 20059 89
all 20060
imp 20061 89
imp 20062 89
imp 20056 20063
imp 20064 89
= 1 413
refl 348
law 20067
subst 20066 348 5 19890 20068
subst 20065 5 348 20069 2238
mp 19905 20050 20070
subst 19889 348 5 19890 20071
mp 19263 2238 20072
intro 20073
mp 19808 19874 20074
intro 20075
dne 20076
intro 20077
intro 20078
gen 20079
gen 20080
mp 19588 19806 20081
intro 20082
intro 20083
mp 19610 2238 2238
intro 20085
intro 20086
mp 19612 2238 20087
intro 20088
dne 20089
mp 19610 20084 20090
intro 20091
mp 19606 2238 2238
intro 20093
intro 20094
mp 19612 2238 20095
intro 20096
dne 20097
mp 19606 20092 20098
intro 20099
mp 19613 20100 2238
mp 19805 2238 20101
intro 20102
gen 20103
mp 19615 19798 20104
intro 20105
dne 20106
mp 19591 2238 20107
intro 20108
gen 20109
mp 19567 19584 20110
intro 20111
dne 20112
mp 19565 2238 20113
intro 20114
gen 20115
mp 19493 19554 20116
intro 20117
dne 20118
intro 20119
imp 201 123
imp 8682 20121
spec 139 208 19740
spec 20122 17 20123
spec 117 1 2238
mp 117 20124 20125
mp 280 20126 2238
mp 693 20120 20127
intro 20128
intro 20129
gen 20130
mp 19512 19553 20131
mp 19496 19499 20132
intro 20133
intro 20134
intro 20135
gen 20136
gen 20137
gen 20138
gen 20139
mp 1017 19487 20140
intro 20141
+ 853 5
= 20143 348
imp 20144 89
all 20145
imp 20146 89
imp 20147 89
imp 969 20148
imp 20149 89
+ 853 17
= 20151 348
imp 20152 89
all 20153
imp 20154 89
imp 20155 89
imp 843 20156
imp 20157 89
= 508 19593
imp 20159 89
all 20160
imp 20161 89
* 19593 1
+ 20163 127
= 20164 413
imp 20165 89
all 20166
imp 20167 89
imp 20168 89
imp 20162 20169
imp 20170 89
= 7 19593
imp 20172 89
all 20173
imp 20174 89
+ 20163 5
= 20176 413
imp 20177 89
all 20178
imp 20179 89
imp 20180 89
imp 20175 20181
imp 20182 89
imp 20183 530
imp 20171 20184
* 19620 1
+ 20186 17
= 20187 897
imp 20188 89
all 20189
imp 20190 89
imp 20191 89
imp 19624 20192
imp 20193 89
= 7 19620
imp 20195 89
all 20196
imp 20197 89
+ 20186 5
= 20199 897
imp 20200 89
all 20201
imp 20202 89
imp 20203 89
imp 20198 20204
imp 20205 89
imp 20206 119
imp 20194 20207
all 20208
= 940 1042
imp 20210 89
all 20211
imp 20212 89
imp 20213 89
imp 939 20214
imp 20215 89
= 264 1042
imp 20217 89
all 20218
imp 20219 89
imp 20220 89
imp 262 20221
imp 20222 89
imp 20223 119
imp 20216 20224
all 20225
all 20226
spec 959 142 2238
spec 20227 609 20228
spec 20209 5 20229
spec 20185 1 20230
+ 19598 5
= 413 20232
imp 20233 89
all 20234
imp 20235 89
imp 20236 89
imp 20175 20237
imp 20238 89
imp 20239 20183
* 892 1
+ 20241 5
= 20242 897
imp 20243 89
all 20244
imp 20245 89
imp 20246 89
imp 896 20247
imp 20248 89
imp 906 20249
all 20250
= 1042 616
imp 20252 89
all 20253
imp 20254 89
imp 20255 89
imp 614 20256
imp 20257 89
= 713 1042
imp 20259 89
all 20260
imp 20261 89
imp 20262 89
imp 614 20263
imp 20264 89
imp 20258 20265
all 20266
all 20267
spec 964 142 2238
spec 20268 127 20269
spec 20251 17 20270
spec 20240 5 20271
mp 852 20272 2238
mp 20158 20231 20273
spec 20240 1 20271
mp 977 20275 2238
mp 20150 20274 20276
intro 20277
intro 20278
gen 20279
gen 20280
gen 20281
gen 20282
gen 20283
mp 984 20142 20284
intro 20285
mp 614 2238 2238
intro 20287
intro 20288
mp 622 2238 20289
intro 20290
dne 20291
mp 614 2238 20292
mp 620 2238 2238
intro 20294
intro 20295
mp 622 2238 20296
intro 20297
dne 20298
spec 20153 1 2238
* 811 5
+ 20301 17
= 20302 1
refl 142
law 20304
subst 5302 142 616 2238 20305
= 20302 42
= 853 844
spec 66 610 2238
spec 20308 1 20309
refl 713
law 20311
subst 20307 712 615 20310 20312
subst 20303 616 142 20306 20313
mp 714 20300 20314
intro 20315
mp 20155 2238 20316
intro 20317
gen 20318
mp 619 20299 20319
intro 20320
dne 20321
mp 717 20293 20322
intro 20323
intro 20324
gen 20325
gen 20326
gen 20327
gen 20328
mp 965 20286 20329
intro 20330
imp 498 89
all 20332
+ 493 17
= 494 20334
= 9157 8549
= 142 127
imp 20336 20337
= 9214 13
= 348 5
imp 20339 20340
all 20341
spec 46 127 2238
spec 20342 17 20343
spec 20338 493 20344
+ 17230 142
= 20346 1
= 413 1
* 488 1
+ 20349 127
+ 17230 127
= 20350 20351
= 508 488
imp 20353 89
all 20354
imp 20355 89
= 487 1141
imp 20357 89
all 20358
imp 20359 89
+ 1283 127
= 20361 413
+ 20349 142
= 20363 413
imp 20364 219
imp 20362 20365
imp 20360 20366
= 3985 4606
imp 20368 89
all 20369
imp 20370 89
+ 1435 142
= 20372 897
* 1141 1
+ 20374 348
= 20375 897
imp 20376 219
imp 20373 20377
imp 20371 20378
all 20379
= 3959 3308
imp 20381 89
all 20382
imp 20383 89
+ 9347 348
= 20385 1042
* 4606 1
+ 20387 17
= 20388 1042
imp 20389 219
imp 20386 20390
imp 20384 20391
all 20392
all 20393
= 487 2664
imp 20395 89
all 20396
imp 20397 89
+ 5425 127
= 20399 1075
* 3308 1
+ 20401 17
= 20402 1075
imp 20403 219
imp 20400 20404
imp 20398 20405
all 20406
all 20407
all 20408
= 494 2305
= 497 2305
imp 20411 219
imp 20410 20412
imp 492 20413
all 20414
all 20415
all 20416
all 20417
spec 506 348 2238
spec 20418 142 20419
spec 20409 17 20420
spec 20394 127 20421
spec 20380 1 20422
spec 20367 5 20423
mp 20356 20424 2238
mp 498 20425 2238
mp 495 20426 2238
mp 123 8514 20427
= 3985 1141
imp 20429 89
all 20430
imp 20431 89
= 20346 413
= 20350 413
imp 20434 693
imp 20433 20435
imp 20432 20436
= 3959 4606
imp 20438 89
all 20439
imp 20440 89
+ 1435 348
= 20442 897
+ 20374 142
= 20444 897
imp 20445 219
imp 20443 20446
imp 20441 20447
all 20448
= 4607 3308
imp 20450 89
all 20451
imp 20452 89
+ 9347 413
= 20454 1042
imp 20455 20390
imp 20453 20456
all 20457
all 20458
spec 20409 127 20420
spec 20459 17 20460
spec 20449 5 20461
spec 20437 1 20462
mp 492 20463 2238
mp 495 20464 2238
mp 498 20465 2238
mp 219 20428 20466
subst 321 5 1 20467 5617
subst 1591 1 5 20468 8902
refl 20334
law 20470
subst 20352 5 1 20469 20471
= 1 20361
refl 497
law 20474
subst 20473 497 348 2238 20475
subst 20348 497 20334 20472 20476
subst 20347 348 20334 20477 2238
mp 20335 20345 20478
mp 17107 2238 20479
intro 20480
gen 20481
mp 20333 2238 20482
intro 20483
dne 20484
mp 37 2238 20485
intro 20486
gen 20487
mp 943 2238 20488
intro 20489
dne 20490
intro 20491
mp 951 2238 2238
intro 20493
intro 20494
mp 953 2238 20495
intro 20496
dne 20497
mp 951 20492 20498
intro 20499
mp 262 2238 2238
intro 20501
intro 20502
mp 953 2238 20503
intro 20504
dne 20505
mp 262 20500 20506
intro 20507
mp 954 20508 2238
intro 20509
mp 944 2238 2238
intro 20511
intro 20512
mp 946 2238 20513
intro 20514
dne 20515
mp 944 20510 20516
intro 20517
mp 939 2238 2238
intro 20519
intro 20520
mp 946 2238 20521
intro 20522
dne 20523
mp 939 20518 20524
intro 20525
mp 947 20526 2238
intro 20527
intro 20528
gen 20529
gen 20530
gen 20531
gen 20532
mp 960 20331 20533
intro 20534
+ 5 615
= 20536 142
spec 10779 615 2238
* 5 811
+ 17 20539
= 20540 1
spec 8547 615 12195
subst 20541 616 142 20306 20542
mp 20537 20538 20543
intro 20544
mp 10781 2238 20545
intro 20546
gen 20547
mp 619 20299 20548
intro 20549
dne 20550
intro 20551
gen 20552
gen 20553
gen 20554
gen 20555
mp 935 20535 20556
intro 20557
* 6 348
s 20559
* 20560 1
* 19593 17
s 20562
= 20561 20563
imp 20564 89
all 20565
imp 20566 89
imp 455 20567
all 20568
imp 20569 89
all 20570
imp 219 759
imp 250 20572
all 20573
* 6 413
s 20575
* 20576 1
* 18235 17
s 20578
= 20577 20579
imp 20580 89
all 20581
imp 20582 89
imp 280 20583
all 20584
imp 20585 89
all 20586
imp 20587 89
imp 20574 20588
imp 751 20589
spec 825 17 2238
spec 20590 5 20591
mp 301 20592 2238
mp 879 20593 2238
+ 19598 127
= 5 20595
imp 20596 89
all 20597
imp 20598 89
imp 20599 89
imp 20162 20600
imp 20601 89
imp 1051 19263
imp 1035 20603
all 20604
all 20605
imp 20606 89
imp 20602 20607
imp 20608 89
imp 20609 89
all 20610
imp 20611 89
s 20301
* 810 348
+ 20614 17
* 20613 20615
+ 348 20616
= 20617 845
imp 20618 89
all 20619
imp 20620 89
imp 20621 89
imp 843 20622
imp 20623 89
* 19620 127
s 20625
* 19619 897
+ 20627 142
* 20626 20628
+ 897 20629
= 20630 899
imp 20631 89
all 20632
imp 20633 89
imp 20634 89
imp 896 20635
imp 20636 89
imp 906 20637
imp 890 20638
all 20639
all 20640
imp 20641 89
imp 20624 20642
imp 20643 89
s 712
* 609 142
+ 20646 5
* 20645 20647
+ 142 20648
spec 20610 20649 2238
= 25 810
imp 20651 89
all 20652
imp 20653 89
imp 136 12798
spec 190 5 2238
spec 20655 609 20656
= 143 810
imp 20658 89
all 20659
imp 20660 89
= 128 348
imp 20662 89
all 20663
imp 20664 89
imp 8760 136
imp 20665 20666
spec 8695 127 8696
spec 20667 609 20668
mp 10695 20669 2238
+ 18134 1
= 20671 810
imp 20672 89
all 20673
imp 20674 89
= 143 18134
imp 20676 89
all 20677
imp 20678 89
* 51 348
= 8756 20680
imp 20681 89
all 20682
imp 20683 89
+ 20680 1
= 20685 5
imp 20686 89
all 20687
imp 20688 89
imp 20689 8760
imp 20684 20690
= 8781 17
imp 20692 89
all 20693
imp 20694 89
imp 123 12813
imp 20695 20696
all 20697
spec 140 127 2238
spec 20698 8424 20699
spec 20691 609 20700
= 127 8424
spec 14767 8424 14768
= 1 18134
refl 8424
law 20705
subst 20704 8424 127 8425 20706
mp 20702 20703 20707
mp 20679 20701 20708
= 246 258
imp 20710 89
all 20711
imp 20712 89
= 246 486
imp 20714 89
all 20715
imp 20716 89
= 20685 493
imp 20718 89
all 20719
imp 20720 89
imp 8760 20721
imp 20717 20722
= 246 488
imp 20724 89
all 20725
imp 20726 89
+ 8435 1
= 20728 1283
imp 20729 89
all 20730
imp 20731 89
imp 123 20732
imp 20727 20733
all 20734
= 20728 163
imp 20736 89
all 20737
imp 20738 89
imp 123 20739
imp 301 20740
all 20741
all 20742
spec 172 51 2238
spec 20743 183 20744
spec 20735 127 20745
spec 20723 127 20746
spec 256 17 2238
mp 20713 20747 20748
spec 107 127 2238
mp 8755 20749 20750
mp 20675 20709 20751
mp 20661 20670 20752
mp 20654 20657 20753
mp 843 2238 20754
* 1 20647
+ 20756 142
* 20757 610
+ 20758 5
= 20649 20759
spec 20619 20757 2238
s 853
* 20762 20615
+ 348 20763
* 1 20615
+ 20765 348
* 20766 811
+ 20767 17
= 20764 20768
s 20163
* 19592 413
+ 20771 5
* 20770 20772
+ 413 20773
* 1 20772
+ 20775 413
* 20776 19593
+ 20777 5
= 20774 20778
all 20779
s 20186
* 19619 17
+ 20782 5
* 20781 20783
+ 17 20784
* 1 20783
+ 20786 17
* 20787 19620
+ 20788 5
= 20785 20789
all 20790
all 20791
spec 838 609 2238
spec 20792 142 20793
spec 20780 5 20794
spec 20769 1 20795
mp 20760 20761 20796
intro 20797
mp 20621 20755 20798
intro 20799
mp 20624 2238 20800
= 20241 20629
imp 20802 89
all 20803
imp 20804 89
* 18792 1
= 20806 5
imp 20807 89
all 20808
imp 20809 89
+ 1042 5
= 20811 18829
imp 20812 89
all 20813
imp 20814 89
imp 20815 89
imp 18828 20816
imp 20817 89
imp 20810 20818
imp 18836 20819
+ 20771 127
* 20563 20821
= 184 18838
imp 20823 89
all 20824
imp 20825 89
+ 18843 17
= 1075 20827
imp 20828 89
all 20829
imp 20830 89
imp 20831 89
imp 20826 20832
imp 20833 89
* 18838 1
= 20835 5
imp 20836 89
all 20837
imp 20838 89
+ 1075 5
= 20840 20827
imp 20841 89
all 20842
imp 20843 89
imp 20844 89
imp 20826 20845
imp 20846 89
imp 20839 20847
imp 20834 20848
all 20849
= 184 19379
imp 20851 89
all 20852
imp 20853 89
+ 19384 17
= 2305 20855
imp 20856 89
all 20857
imp 20858 89
imp 20859 89
imp 20854 20860
imp 20861 89
* 19379 1
= 20863 5
imp 20864 89
all 20865
imp 20866 89
+ 2305 5
= 20868 20855
imp 20869 89
all 20870
imp 20871 89
imp 20872 89
imp 20854 20873
imp 20874 89
imp 20867 20875
imp 20862 20876
all 20877
all 20878
= 2261 845
imp 20880 89
all 20881
imp 20882 89
imp 20883 89
imp 843 20884
imp 20885 89
+ 2261 5
= 20887 845
imp 20888 89
all 20889
imp 20890 89
imp 20891 89
imp 843 20892
imp 20893 89
imp 857 20894
imp 20886 20895
all 20896
all 20897
all 20898
spec 871 413 2238
spec 20899 348 20900
spec 20879 5 20901
spec 20850 1 20902
spec 20820 20822 20903
mp 906 20904 2238
= 20241 20626
imp 20906 89
all 20907
imp 20908 89
* 1141 897
s 20910
* 20911 142
s 20912
= 20806 20913
imp 20914 89
all 20915
imp 20916 89
* 20913 5
= 20806 20918
imp 20919 89
all 20920
imp 20921 89
imp 20917 20922
= 20835 17
imp 20924 89
all 20925
imp 20926 89
= 20835 69
imp 20928 89
all 20929
imp 20930 89
imp 20927 20931
all 20932
spec 678 20560 2238
spec 20933 20563 20934
spec 20923 20821 20935
* 6 897
s 20937
* 20938 1
= 20939 20913
imp 20940 89
all 20941
imp 20942 89
imp 2244 20943
spec 20944 5 2238
mp 890 20945 2238
mp 20909 20936 20946
mp 20805 20905 20947
intro 20948
intro 20949
gen 20950
gen 20951
mp 20641 20801 20952
intro 20953
mp 20644 20650 20954
intro 20955
mp 20612 2238 20956
intro 20957
gen 20958
mp 20571 20594 20959
intro 20960
dne 20961
intro 20962
intro 20963
intro 20964
gen 20965
gen 20966
gen 20967
gen 20968
mp 930 20558 20969
intro 20970
mp 843 2238 2238
intro 20972
intro 20973
mp 851 2238 20974
intro 20975
dne 20976
mp 843 2238 20977
mp 849 2238 2238
intro 20979
intro 20980
mp 851 2238 20981
intro 20982
dne 20983
= 8786 20595
imp 20985 89
all 20986
imp 20987 89
= 20163 17
imp 20989 89
all 20990
+ 897 127
+ 19625 142
= 20992 20993
imp 20994 89
all 20995
imp 20996 89
* 8 19593
+ 20998 127
= 8786 20999
spec 20995 8 2238
* 18 19620
+ 21002 142
= 8549 21003
* 5 19593
+ 21005 127
subst 4897 413 21006 2238 11766
* 17 19620
+ 21008 142
+ 21009 1
= 21010 21003
* 19620 5
= 1 21012
refl 20163
law 21014
subst 21013 20163 17 2238 21015
subst 296 17 20163 21016 12591
+ 21009 21012
= 21018 1
* 1 9592
* 5 9592
+ 624 127
+ 21021 21022
+ 5 21023
+ 8297 21024
+ 21020 21025
+ 1 21026
= 1 21003
= 21003 1
+ 21021 624
+ 5 21030
+ 8297 21031
+ 21020 21032
+ 1 21033
+ 21034 127
* 5 9610
* 17 9610
+ 21037 9205
+ 17 21038
+ 1189 21039
+ 21036 21040
+ 5 21041
+ 21042 142
= 21043 1
+ 21033 127
+ 1 21045
+ 21041 142
+ 5 21047
= 21048 8
= 21047 1
+ 21032 127
+ 21020 21051
+ 21040 142
+ 21036 21053
+ 21036 1
= 21054 21055
= 21053 1
+ 21031 127
+ 8297 21058
+ 21039 142
+ 1189 21060
= 21061 9141
= 21060 1
+ 21030 127
+ 5 21064
+ 21038 142
+ 17 21066
= 21067 25
+ 21038 1
+ 21037 9206
= 21069 21070
* 127 4941
+ 21072 5
+ 21073 1
+ 21072 8
= 21074 21075
all 21076
spec 23 21021 2238
spec 21077 624 21078
spec 21071 127 21079
refl 21065
law 21081
subst 21068 21064 21023 21080 21082
+ 21039 1
+ 17 21069
= 21084 21085
spec 11930 21030 11931
spec 21086 127 21087
subst 21063 21065 21024 21083 21088
refl 21059
law 21090
subst 21062 21058 21024 21089 21091
+ 21040 1
+ 1189 21084
= 21093 21094
+ 11995 1
+ 11495 8
= 21096 21097
all 21098
spec 23 8297 2238
spec 21099 21031 21100
spec 21095 127 21101
subst 21057 21059 21025 21092 21102
refl 21052
law 21104
subst 21056 21051 21025 21103 21105
+ 21041 1
+ 21036 21093
= 21107 21108
* 17 4941
+ 21110 5
+ 21111 1
+ 21110 8
= 21112 21113
all 21114
spec 23 21020 2238
spec 21115 21032 21116
spec 21109 127 21117
subst 21050 21052 21026 21106 21118
refl 21046
law 21120
subst 21049 21045 21026 21119 21121
+ 21042 1
+ 5 21107
= 21123 21124
spec 22 21033 6869
spec 21125 127 21126
subst 21044 21046 21027 21122 21127
= 21003 9157
= 21002 1
+ 9592 348
+ 51 21131
* 13 21132
+ 9610 413
+ 51 21134
* 8601 21135
= 21136 1
+ 21020 8297
+ 1 21138
+ 21139 21031
+ 21036 1189
+ 5 21141
+ 21142 21039
= 21143 1
+ 21138 21031
+ 1 21145
+ 21141 21039
+ 5 21147
= 21148 8
+ 21141 1
+ 21036 9141
= 21150 21151
spec 21115 8297 21116
spec 21152 21031 21153
refl 21146
law 21155
subst 21149 21145 21033 21154 21156
+ 21142 1
+ 5 21150
= 21158 21159
spec 22 21138 6869
spec 21160 21031 21161
subst 21144 21146 21034 21157 21162
* 1 21132
* 5 21132
+ 21164 21165
* 5 21135
* 17 21135
+ 21167 21168
= 21169 1
+ 21139 21165
+ 21142 21168
= 21172 21158
= 21168 1
* 5 21131
+ 12521 21175
* 17 21134
+ 9977 21177
= 21178 1
+ 5 21175
+ 17 21177
= 21181 25
* 17 13968
+ 21037 70
= 21183 21184
* 127 8
+ 163 302
= 21186 21187
all 21188
spec 74 5 2238
spec 21189 9592 21190
spec 21185 348 21191
refl 21180
law 21193
subst 21182 21175 21030 21192 21194
+ 1 21177
= 21178 21196
refl 21176
law 21198
subst 21197 12521 5 12634 21199
subst 21179 21180 21031 21195 21200
* 17 246
+ 9977 70
= 21202 21203
spec 21189 51 21190
spec 21204 21131 21205
subst 21174 21176 21031 21201 21206
refl 21171
law 21208
subst 21173 21165 21031 21207 21209
+ 1 21168
= 21169 21211
= 21167 1
* 1 21131
+ 52 21214
* 5 21134
+ 12521 21216
= 21217 1
+ 1 21214
+ 5 21216
= 21220 8
* 5 13968
+ 21036 59
= 21222 21223
spec 73 9592 11949
spec 21224 348 21225
refl 21219
law 21227
subst 21221 21214 21138 21226 21228
+ 1 21216
= 21217 21230
spec 53 1 2238
refl 21215
law 21233
subst 21231 52 1 21232 21234
subst 21218 21219 21139 21229 21235
* 5 246
+ 12521 59
= 21237 21238
spec 73 51 11949
spec 21239 21131 21240
subst 21213 21215 21139 21236 21241
refl 21166
law 21243
subst 21212 21164 21139 21242 21244
subst 21170 21171 21140 21210 21245
* 8601 1
+ 59 70
= 21247 21248
spec 80 1 2238
spec 79 5 21250
spec 21249 21132 21251
subst 21137 21166 21140 21246 21252
subst 21137 21140 21034 21163 21253
* 13 19593
* 8601 19620
= 21256 21247
= 19620 1
+ 21131 51
+ 21134 51
= 21260 1
+ 51 348
+ 9592 21262
+ 9610 246
+ 51 13968
= 21264 21265
+ 4941 8
+ 4941 1
+ 5 21268
= 21267 21269
all 21270
spec 34 9592 2238
spec 21271 51 21272
spec 21266 348 21273
+ 9592 16619
+ 413 51
+ 9610 21276
= 21277 13968
spec 11815 51 11816
refl 21275
law 21280
subst 21278 16619 21262 21279 21281
+ 21134 1
+ 9610 8781
= 21283 21284
+ 4941 5
+ 21286 1
= 21287 21267
all 21288
spec 23 9592 2238
spec 21289 348 21290
spec 21285 51 21291
subst 21261 21275 21263 21282 21292
subst 21261 21263 21132 21274 21293
s 21131
= 1 21260
+ 21131 0
s 21297
+ 21134 0
s 21299
= 21300 208
add0 21131
law 21302
refl 21298
law 21304
subst 21301 21297 21131 21303 21305
addS 21131 0
law 21307
subst 21261 21298 21295 21306 21308
refl 21259
law 21310
subst 21296 21259 21295 21309 21311
= 19620 208
= 19619 1
* 16610 348
* 21262 413
= 21316 1
+ 348 9592
spec 11815 9592 11816
+ 20680 9592
+ 8426 9610
+ 1 9610
= 21321 21322
spec 56 348 2238
refl 21320
law 21325
subst 21323 20680 348 21324 21326
* 21262 1
+ 55 351
= 21328 21329
spec 3173 142 3174
spec 21330 348 21331
subst 21317 21320 21318 21327 21332
subst 21317 21318 21131 21319 21333
= 19619 9175
= 488 1
= 1 16619
= 16619 1
s 9062
= 16230 208
add0 142
law 21341
refl 21339
law 21343
subst 21340 9062 142 21342 21344
addS 142 0
law 21346
subst 21338 21339 486 21345 21347
refl 16617
law 21349
subst 21337 16617 486 21348 21350
subst 21336 16617 16610 16622 21351
refl 19592
law 21353
subst 21335 486 16610 21352 21354
subst 21314 21315 21131 21334 21355
refl 19593
law 21357
subst 21313 19592 21131 21356 21358
subst 21258 21295 21259 21312 21359
subst 21258 21259 21132 21294 21360
refl 21255
law 21362
subst 21257 19593 21132 21361 21363
= 21002 19625
refl 20998
law 21366
subst 21365 8 13 14655 21367
subst 21130 21255 21133 21364 21368
subst 21130 21133 21034 21254 21369
refl 20999
law 21371
subst 21129 20998 21034 21370 21372
subst 21029 21035 21027 21128 21373
subst 21028 20999 21027 21374 21372
+ 21024 21139
+ 9205 142
+ 21037 21377
+ 17 21378
+ 21379 21142
= 21380 1
+ 8297 21023
+ 21020 21382
+ 1 21383
+ 5 21384
+ 1189 21378
+ 21036 21386
+ 5 21387
+ 17 21388
= 21389 1
+ 5 21383
+ 1 21391
+ 17 21387
+ 5 21393
= 21394 8
= 21393 1
+ 5 21382
+ 21020 21397
+ 17 21386
+ 21036 21399
= 21400 21055
+ 17 9141
+ 1189 25
= 21402 21403
spec 11878 8297 11879
spec 21404 21023 21405
refl 21398
law 21407
subst 21401 21397 21025 21406 21408
+ 17 21055
+ 21036 25
= 21410 21411
spec 11878 21020 11879
spec 21412 21382 21413
subst 21396 21398 21026 21409 21414
refl 21392
law 21416
subst 21395 21391 21026 21415 21417
spec 11878 1 11879
spec 32 21383 21419
subst 21390 21392 21027 21418 21420
+ 21023 21139
+ 5 21422
+ 21378 21142
+ 17 21424
= 21425 25
= 21424 1
+ 8297 21022
+ 21020 21428
+ 1 21429
+ 21021 21430
+ 1189 21377
+ 21036 21432
+ 5 21433
+ 21037 21434
= 21435 1
+ 21021 21429
+ 1 21437
+ 21037 21433
+ 5 21439
= 21440 8
= 21439 1
+ 21021 21428
+ 21020 21443
+ 21037 21432
+ 21036 21445
= 21446 21055
+ 21037 9141
+ 21037 1
+ 1189 21449
= 21448 21450
+ 21072 1
+ 5 21452
= 21075 21453
all 21454
spec 34 21021 2238
spec 21455 8297 21456
spec 21451 21022 21457
refl 21444
law 21459
subst 21447 21443 21382 21458 21460
+ 21037 21055
+ 21036 21449
= 21462 21463
spec 21455 21020 21456
spec 21464 21428 21465
subst 21442 21444 21383 21461 21466
refl 21438
law 21468
subst 21441 21437 21383 21467 21469
+ 21037 8
+ 5 21449
= 21471 21472
spec 21455 1 21456
spec 21473 21429 21474
subst 21436 21438 21384 21470 21475
+ 21022 21139
+ 21021 21477
+ 21377 21142
+ 21037 21479
= 21480 21449
= 21479 1
+ 21020 9139
+ 1 21483
+ 624 21484
+ 1189 142
+ 21036 21486
+ 5 21487
+ 9205 21488
= 21489 1
+ 624 21483
+ 1 21491
+ 9205 21487
+ 5 21493
= 21494 8
= 21493 1
+ 624 9139
+ 21020 21497
+ 9205 21486
+ 21036 21499
= 21500 21055
+ 9205 9141
+ 1189 9206
= 21502 21503
+ 17850 8
+ 17850 1
+ 5 21506
= 21505 21507
all 21508
spec 34 624 2238
spec 21509 8297 21510
spec 21504 127 21511
refl 21498
law 21513
subst 21501 21497 21428 21512 21514
+ 9205 21055
+ 21036 9206
= 21516 21517
spec 21509 21020 21510
spec 21518 9139 21519
subst 21496 21498 21429 21515 21520
refl 21492
law 21522
subst 21495 21491 21429 21521 21523
+ 9205 8
+ 5 9206
= 21525 21526
spec 21509 1 21510
spec 21527 21483 21528
subst 21490 21492 21430 21524 21529
+ 127 21139
+ 624 21531
+ 142 21142
+ 9205 21533
= 21534 9206
= 21533 1
+ 127 21138
+ 1 21537
+ 142 21141
+ 5 21539
= 21540 8
= 21539 1
+ 21020 9152
+ 21036 9154
= 21544 21055
refl 21543
law 21546
subst 21545 9152 9139 9160 21547
+ 142 21055
+ 21036 143
= 21549 21550
+ 348 8
+ 5 8756
= 21552 21553
all 21554
spec 34 127 2238
spec 21555 21020 21556
spec 21551 8297 21557
subst 21542 21543 21483 21548 21558
refl 21538
law 21560
subst 21541 21537 21483 21559 21561
spec 21555 1 21556
spec 9147 21138 21563
subst 21536 21538 21484 21562 21564
refl 21532
law 21566
subst 21535 21531 21484 21565 21567
+ 21377 1
+ 9205 143
= 21569 21570
+ 17850 5
+ 21572 1
= 21573 21505
all 21574
spec 23 624 2238
spec 21575 127 21576
spec 21571 21139 21577
subst 21482 21532 21485 21568 21578
subst 21482 21485 21430 21530 21579
refl 21478
law 21581
subst 21481 21477 21430 21580 21582
+ 21378 1
+ 21037 21569
= 21584 21585
spec 21077 21022 21078
spec 21586 21139 21587
subst 21427 21478 21431 21583 21588
subst 21427 21431 21384 21476 21589
refl 21423
law 21591
subst 21426 21422 21384 21590 21592
+ 21379 1
+ 17 21584
= 21594 21595
spec 11930 21023 11931
spec 21596 21139 21597
subst 21381 21423 21385 21593 21598
subst 21381 21385 21027 21421 21599
+ 21024 20163
+ 21379 21012
= 21602 21594
= 21012 1
* 21132 1
* 21135 5
= 21606 1
* 21131 1
+ 55 21608
* 21134 5
+ 590 21610
= 21611 1
+ 1 21608
+ 5 21610
= 21614 8
= 21610 1
+ 10476 351
* 9610 5
+ 21618 414
= 21619 1
+ 21020 351
+ 21036 414
= 21622 21055
refl 21621
law 21624
subst 21623 351 8297 9178 21625
= 21619 14914
= 21618 1
* 142 8297
* 348 1189
= 21630 1
* 8260 348
* 624 1
* 5 351
= 21633 21634
spec 85 142 10546
spec 21635 348 21636
* 568 348
* 349 413
= 21639 9175
spec 10425 1 10426
refl 21638
law 21642
subst 21640 568 8260 21641 21643
= 1 21639
spec 10649 1 10650
spec 10461 348 21646
subst 21645 21638 21629 21647 21643
subst 21631 21638 21632 21644 21648
subst 21631 21632 21020 21637 21649
* 348 414
= 21651 351
refl 10477
law 21653
subst 21652 351 8297 9178 21654
* 9610 1
* 348 416
= 21656 21657
spec 10649 348 10650
spec 21658 1 21659
subst 21628 10477 21629 21655 21660
subst 21628 21629 21020 21650 21661
refl 21617
law 21663
subst 21627 10476 21020 21662 21664
subst 21620 21621 21138 21626 21665
* 21134 1
+ 21656 416
= 21667 21668
* 21286 1
* 4941 1
+ 21671 59
= 21670 21672
all 21673
spec 80 9592 2238
spec 21674 348 21675
spec 21669 1 21676
subst 21616 21617 21138 21666 21677
refl 21613
law 21679
subst 21615 21608 21138 21678 21680
+ 1 21610
= 21611 21682
refl 21609
law 21684
subst 21683 55 1 6791 21685
subst 21612 21613 21139 21681 21686
* 21135 1
+ 55 21667
= 21688 21689
spec 3173 21131 3174
spec 21690 1 21691
subst 21607 21609 21139 21687 21692
= 21012 64
subst 21694 19593 21132 21361 21015
subst 21604 21605 21139 21693 21695
refl 21601
law 21697
subst 21603 20163 21139 21696 21698
+ 1 21012
= 21018 21700
= 21009 1
= 21009 9157
= 21008 1
= 21008 70
refl 21005
law 21706
subst 21705 19593 21132 21361 21707
subst 21704 21165 21031 21207 21708
refl 21006
law 21710
subst 21703 21005 21031 21709 21711
subst 21702 21058 21024 21089 21712
+ 21006 20163
refl 21714
law 21715
subst 21701 21006 21024 21713 21716
subst 21019 21601 21376 21699 21717
subst 21019 21376 21027 21600 21718
subst 21019 21027 20999 21375 21719
subst 21011 20163 17 21017 21720
subst 21004 21006 413 21007 21721
mp 21000 21001 21722
intro 21723
mp 20997 2238 21724
intro 21725
gen 21726
mp 20991 2238 21727
intro 21728
dne 21729
mp 20988 2238 21730
intro 21731
gen 21732
mp 848 20984 21733
intro 21734
dne 21735
mp 862 20978 21736
intro 21737
intro 21738
intro 21739
gen 21740
gen 21741
gen 21742
gen 21743
gen 21744
mp 872 20971 21745
intro 21746
* 1018 514
+ 127 21748
= 21749 1
* 1 10149
* 17 1530
* 1 21752
+ 17 399
+ 5 21754
+ 21753 21755
+ 10529 21756
+ 21751 21757
+ 64 21758
* 5 514
+ 21760 127
* 21761 486
+ 21762 17
= 1 21763
= 21763 1
+ 21753 21754
+ 10529 21766
+ 21751 21767
+ 64 21768
+ 21769 5
* 5 397
* 127 2747
* 5 21772
+ 127 2045
+ 21773 21774
+ 10429 21775
+ 21771 21776
+ 10370 21777
+ 21778 17
= 21779 1
+ 21768 5
+ 64 21781
+ 21777 17
+ 10370 21783
= 21784 11799
= 21783 1
+ 21767 5
+ 21751 21787
+ 21776 17
+ 21771 21789
+ 21771 1
= 21790 21791
= 21789 1
+ 21766 5
+ 10529 21794
+ 21775 17
+ 10429 21796
+ 10429 1
= 21797 21798
= 21796 1
+ 21754 5
+ 21753 21801
+ 21774 17
+ 21773 21803
+ 21773 1
= 21804 21805
= 21803 1
+ 5 399
+ 17 21808
+ 127 25
+ 17 128
= 21810 21811
spec 9148 5 9149
spec 21812 399 21813
+ 17 12108
+ 2045 17
+ 127 21816
= 21817 128
+ 2045 1
+ 1 2045
= 21819 21820
spec 15 399 2238
spec 21821 5 21822
refl 21815
law 21824
subst 21818 12108 21808 21823 21825
+ 21774 1
+ 127 21819
= 21827 21828
spec 9168 399 9169
spec 21829 5 21830
subst 21807 21815 21809 21826 21831
subst 21807 21809 21755 21814 21832
refl 21802
law 21834
subst 21806 21801 21755 21833 21835
+ 21775 1
+ 21773 21827
= 21837 21838
* 142 4416
* 17 21840
+ 21841 5
+ 21842 1
+ 21841 8
= 21843 21844
all 21845
spec 23 21753 2238
spec 21846 21754 21847
spec 21839 5 21848
subst 21800 21802 21756 21836 21849
refl 21795
law 21851
subst 21799 21794 21756 21850 21852
+ 21776 1
+ 10429 21837
= 21854 21855
+ 11380 5
+ 21857 1
+ 11380 8
= 21858 21859
all 21860
spec 23 10529 2238
spec 21861 21766 21862
spec 21856 5 21863
subst 21793 21795 21757 21853 21864
refl 21788
law 21866
subst 21792 21787 21757 21865 21867
+ 21777 1
+ 21771 21854
= 21869 21870
* 17 1149
+ 21872 5
+ 21873 1
+ 21872 8
= 21874 21875
all 21876
spec 23 21751 2238
spec 21877 21767 21878
spec 21871 5 21879
subst 21786 21788 21758 21868 21880
refl 21782
law 21882
subst 21785 21781 21758 21881 21883
+ 21778 1
+ 10370 21869
= 21885 21886
spec 12112 21768 12113
spec 21887 5 21888
subst 21780 21782 21759 21884 21889
= 21763 42
= 21762 1
+ 10529 17
+ 64 21893
* 21894 16561
+ 10429 127
+ 10370 21896
* 21897 16610
= 21898 1
+ 64 21751
+ 21900 21767
+ 10370 21771
+ 21902 1
+ 10370 21791
= 21903 21904
spec 12112 21751 12113
spec 21905 21767 21906
* 64 16561
* 21893 16561
+ 21908 21909
* 10370 16610
* 21896 16610
+ 21911 21912
= 21913 1
+ 21900 21909
+ 21902 21912
= 21916 21903
= 21912 1
+ 10529 21753
+ 21919 21754
+ 10429 21773
+ 21921 1
+ 10429 21805
= 21922 21923
spec 21861 21753 21862
spec 21924 21754 21925
* 10529 16561
* 17 16561
+ 21927 21928
* 10429 16610
* 127 16610
+ 21930 21931
= 21932 1
+ 21919 21928
+ 21921 21931
= 21935 21922
= 21931 1
+ 9977 399
+ 12500 2045
= 21939 21820
refl 21938
law 21941
subst 21940 9977 17 9978 21942
* 127 246
+ 12500 302
= 21944 21945
* 142 8
+ 523 568
= 21947 21948
all 21949
spec 74 17 2238
spec 21950 51 21951
spec 21946 127 21952
subst 21937 21938 21754 21943 21953
refl 21934
law 21955
subst 21936 21928 21754 21954 21956
+ 1 21931
= 21932 21958
= 21930 1
* 10529 51
* 10529 127
+ 21961 21962
* 10429 51
* 10429 142
+ 21964 21965
= 21966 1
+ 10529 21962
+ 10429 21965
= 21969 21798
= 21965 1
* 399 127
* 1 21972
* 2045 142
* 5 21974
= 21975 59
spec 10598 127 10599
refl 21973
law 21978
subst 21976 21972 21752 21977 21979
* 10429 1
* 5 10596
= 21981 21982
spec 85 399 10546
spec 21983 127 21984
subst 21971 21973 21753 21980 21985
refl 21968
law 21987
subst 21970 21962 21753 21986 21988
+ 1 21965
= 21966 21990
spec 53 10529 2238
refl 21963
law 21993
subst 21991 21961 10529 21992 21994
subst 21967 21968 21919 21989 21995
* 10429 246
+ 21964 21981
= 21997 21998
* 11380 8
* 11380 5
* 11380 1
+ 22001 22002
= 22000 22003
all 22004
spec 74 10529 2238
spec 22005 51 22006
spec 21999 127 22007
subst 21960 21963 21919 21996 22008
refl 21929
law 22010
subst 21959 21927 21919 22009 22011
subst 21933 21934 21920 21957 22012
* 21896 1
+ 21981 302
= 22014 22015
* 21857 1
+ 22002 59
= 22017 22018
all 22019
spec 80 10529 2238
spec 22020 17 22021
spec 22016 16561 22022
subst 21918 21929 21920 22013 22023
subst 21918 21920 21767 21926 22024
refl 21915
law 22026
subst 21917 21909 21767 22025 22027
+ 1 21912
= 21913 22029
= 21911 1
* 64 51
* 64 127
+ 22032 22033
* 10370 51
* 10370 142
+ 22035 22036
= 22037 1
+ 64 22033
+ 10370 22036
= 22040 11799
* 10370 1
* 5 70
= 22042 22043
spec 85 5 10546
spec 22044 127 22045
refl 22039
law 22047
subst 22041 22033 21751 22046 22048
+ 1 22036
= 22037 22050
spec 53 64 2238
refl 22034
law 22053
subst 22051 22032 64 22052 22054
subst 22038 22039 21900 22049 22055
* 10370 246
+ 22035 22042
= 22057 22058
* 399 8
* 399 5
+ 22061 10568
= 22060 22062
all 22063
spec 74 64 2238
spec 22064 51 22065
spec 22059 127 22066
subst 22031 22034 21900 22056 22067
refl 21910
law 22069
subst 22030 21908 21900 22068 22070
subst 21914 21915 21901 22028 22071
* 21897 1
+ 22042 22014
= 22073 22074
* 12108 1
+ 10568 59
= 22076 22077
all 22078
spec 80 64 2238
spec 22079 21893 22080
spec 22075 16561 22081
subst 21899 21910 21901 22072 22082
subst 21899 21901 21769 21907 22083
* 21894 258
* 21897 486
= 22086 22073
= 486 1
spec 9158 51 9159
= 1 16617
= 16617 1
= 21339 208
add0 127
law 22093
refl 16590
law 22095
subst 22092 8898 127 22094 22096
addS 127 0
law 22098
subst 22091 16590 258 22097 22099
refl 16586
law 22101
subst 22090 16586 258 22100 22102
subst 22088 16586 16561 22089 22103
refl 22085
law 22105
subst 22087 258 16561 22104 22106
* 1 486
= 21762 22108
= 21761 1
+ 64 10529
+ 22111 17
+ 10370 10429
+ 22113 1
+ 10370 21798
= 22114 22115
spec 12112 10529 12113
spec 22116 17 22117
= 21761 8549
= 21760 1
* 1 21808
spec 11948 399 11950
= 21760 59
= 514 1
= 514 42
refl 828
law 22126
subst 22125 383 399 10538 22127
subst 22124 12108 21808 21823 22128
refl 831
law 22130
subst 22123 828 21808 22129 22131
subst 22120 22121 22111 22122 22132
refl 832
law 22134
subst 22119 831 22111 22133 22135
subst 22110 22112 21894 22118 22136
refl 833
law 22138
subst 22109 832 21894 22137 22139
subst 21892 22085 21895 22107 22140
subst 21892 21895 21769 22084 22141
refl 834
law 22143
subst 21891 833 21769 22142 22144
subst 21765 21770 21759 21890 22145
subst 21764 834 21759 22146 22144
+ 21753 21808
+ 10529 22148
+ 21751 22149
+ 64 22150
+ 17 22151
+ 17 2045
+ 21773 22153
+ 10429 22154
+ 21771 22155
+ 10370 22156
+ 127 22157
= 22158 1
+ 17 22150
+ 64 22160
+ 127 22156
+ 10370 22162
= 22163 11799
= 22162 1
+ 17 22149
+ 21751 22166
+ 127 22155
+ 21771 22168
= 22169 21791
= 22168 1
+ 17 22148
+ 10529 22172
+ 127 22154
+ 10429 22174
= 22175 21798
= 22174 1
+ 21753 21809
+ 127 22153
+ 21773 22179
= 22180 21805
refl 22178
law 22182
subst 22181 21809 21755 21814 22183
+ 127 21805
+ 21773 128
= 22185 22186
spec 9148 21753 9149
spec 22187 21808 22188
subst 22177 22178 21756 22184 22189
refl 22173
law 22191
subst 22176 22172 21756 22190 22192
+ 127 21798
+ 10429 128
= 22194 22195
spec 9148 10529 9149
spec 22196 22148 22197
subst 22171 22173 21757 22193 22198
refl 22167
law 22200
subst 22170 22166 21757 22199 22201
+ 127 21791
+ 21771 128
= 22203 22204
spec 9148 21751 9149
spec 22205 22149 22206
subst 22165 22167 21758 22202 22207
refl 22161
law 22209
subst 22164 22160 21758 22208 22210
+ 127 11799
+ 10370 128
= 22212 22213
spec 9148 64 9149
spec 22214 22150 22215
subst 22159 22161 21759 22211 22216
= 21749 128
= 21748 1
+ 1 1310
+ 51 22220
* 22221 21808
+ 5 10150
+ 51 22223
* 22224 22153
= 22225 1
+ 21751 21919
+ 64 22227
+ 21808 22228
+ 21771 21921
+ 10370 22230
+ 22153 22231
= 22232 1
+ 21753 399
+ 10529 22234
+ 21751 22235
+ 64 22236
+ 5 22237
+ 21773 2045
+ 10429 22239
+ 21771 22240
+ 10370 22241
+ 17 22242
= 22243 1
+ 5 22236
+ 64 22245
+ 17 22241
+ 10370 22247
= 22248 11799
= 22247 1
+ 5 22235
+ 21751 22251
+ 17 22240
+ 21771 22253
= 22254 21791
= 22253 1
+ 5 22234
+ 10529 22257
+ 17 22239
+ 10429 22259
= 22260 21798
+ 17 21805
+ 21773 25
= 22262 22263
spec 11878 21753 11879
spec 22264 399 22265
refl 22258
law 22267
subst 22261 22257 22148 22266 22268
+ 17 21798
+ 10429 25
= 22270 22271
spec 11878 10529 11879
spec 22272 22234 22273
subst 22256 22258 22149 22269 22274
refl 22252
law 22276
subst 22255 22251 22149 22275 22277
+ 17 21791
+ 21771 25
= 22279 22280
spec 11878 21751 11879
spec 22281 22235 22282
subst 22250 22252 22150 22278 22283
refl 22246
law 22285
subst 22249 22245 22150 22284 22286
spec 11887 22236 11888
subst 22244 22246 22151 22287 22288
+ 399 22228
+ 5 22290
+ 2045 22231
+ 17 22292
= 22293 25
= 22292 1
+ 399 22227
+ 64 22296
+ 2045 22230
+ 10370 22298
= 22299 11799
= 22298 1
+ 399 21919
+ 21751 22302
+ 2045 21921
+ 21771 22304
= 22305 21791
= 22304 1
+ 399 21753
+ 10529 22308
+ 2045 21773
+ 10429 22310
= 22311 21798
spec 21821 21753 21822
refl 22309
law 22314
subst 22312 22308 22234 22313 22315
+ 2045 21798
+ 10429 21819
= 22317 22318
+ 9592 8
+ 5 13964
= 22320 22321
all 22322
spec 34 399 2238
spec 22323 10529 22324
spec 22319 21753 22325
subst 22307 22309 22235 22316 22326
refl 22303
law 22328
subst 22306 22302 22235 22327 22329
+ 2045 21791
+ 21771 21819
= 22331 22332
spec 22323 21751 22324
spec 22333 21919 22334
subst 22301 22303 22236 22330 22335
refl 22297
law 22337
subst 22300 22296 22236 22336 22338
+ 2045 11799
+ 10370 21819
= 22340 22341
spec 22323 64 22324
spec 22342 22227 22343
subst 22295 22297 22237 22339 22344
refl 22291
law 22346
subst 22294 22290 22237 22345 22347
+ 22153 1
+ 17 21819
= 22349 22350
spec 11930 399 11931
spec 22351 22228 22352
subst 22233 22291 22238 22348 22353
subst 22233 22238 22151 22289 22354
* 51 21808
* 22220 21808
+ 22356 22357
* 51 22153
* 22223 22153
+ 22359 22360
= 22361 1
+ 21808 22357
+ 22153 22360
= 22364 22349
= 22360 1
+ 21751 21753
+ 22111 22367
+ 21771 21773
+ 22113 22369
= 22370 1
+ 10529 22367
+ 64 22372
+ 10429 22369
+ 10370 22374
= 22375 11799
+ 10429 21791
+ 21771 21798
= 22377 22378
+ 11380 1
+ 5 22380
= 21859 22381
all 22382
spec 34 10529 2238
spec 22383 21751 22384
spec 22379 21753 22385
refl 22373
law 22387
subst 22376 22372 22227 22386 22388
spec 22116 22367 22117
subst 22371 22373 22228 22389 22390
* 1310 21808
+ 22121 22392
* 5 22153
* 10150 22153
+ 22394 22395
= 22396 1
+ 22111 22392
+ 22113 22395
= 22399 22114
= 22395 1
* 1310 5
* 1310 399
+ 22402 22403
* 10150 17
* 10150 2045
+ 22405 22406
= 22407 1
+ 21751 22403
+ 21771 22406
= 22410 21791
= 22406 1
* 127 399
* 1 22413
* 142 2045
* 5 22415
= 22416 59
= 22415 1
* 383 127
* 513 142
= 22420 8260
refl 22419
law 22422
subst 22421 383 399 10538 22423
= 1 22420
* 142 302
= 10516 22426
spec 10462 17 10463
spec 22427 127 22428
subst 22425 22419 22413 22429 22423
subst 22418 22419 21972 22424 22430
subst 22418 21972 21752 21977 22431
refl 22414
law 22433
subst 22417 22413 21752 22432 22434
spec 10545 399 10547
subst 22412 22414 21753 22435 22436
refl 22409
law 22438
subst 22411 22403 21753 22437 22439
+ 1 22406
= 22407 22441
= 22405 1
* 1 163
* 5 161
= 22445 59
refl 22444
law 22447
subst 22446 163 10149 10452 22448
spec 10545 5 10547
subst 22443 22444 21751 22449 22450
refl 22404
law 22452
subst 22442 22402 21751 22451 22453
subst 22408 22409 22367 22440 22454
* 10150 25
+ 22405 10543
= 22456 22457
* 1940 8
* 1940 5
* 1940 1
+ 22460 22461
= 22459 22462
all 22463
spec 74 1310 2238
spec 22464 5 22465
spec 22458 399 22466
subst 22401 22404 22367 22455 22467
refl 22398
law 22469
subst 22400 22392 22367 22468 22470
+ 1 22395
= 22396 22472
refl 22393
law 22474
subst 22473 22121 22111 22122 22475
subst 22397 22398 22368 22471 22476
* 22223 1
+ 59 10543
= 22478 22479
spec 79 1310 21250
spec 22480 21808 22481
subst 22366 22393 22368 22477 22482
subst 22366 22368 22228 22391 22483
refl 22363
law 22485
subst 22365 22357 22228 22484 22486
+ 1 22360
= 22361 22488
= 22359 1
* 51 399
+ 590 22491
* 51 2045
+ 8435 22493
= 22494 1
+ 5 22491
+ 17 22493
= 22497 25
spec 56 399 2238
refl 22496
law 22500
subst 22498 22491 399 22499 22501
+ 1 22493
= 22494 22503
refl 22492
law 22505
subst 22504 590 5 11972 22506
subst 22495 22496 21808 22502 22507
spec 11979 399 11980
subst 22490 22492 21808 22508 22509
refl 22358
law 22511
subst 22489 22356 21808 22510 22512
subst 22362 22363 22229 22487 22513
* 22224 1
+ 55 22478
= 22515 22516
spec 3173 22220 3174
spec 22517 21808 22518
subst 22226 22358 22229 22514 22519
subst 22226 22229 22151 22355 22520
* 22221 828
* 22224 514
= 22523 22515
refl 22522
law 22525
subst 22524 828 21808 22129 22526
* 1 514
= 21748 22528
= 1018 1
+ 22220 51
+ 22223 51
= 22532 1
+ 51 1310
+ 1 22534
+ 5 246
= 22536 2864
spec 34 1 2238
spec 33 51 22538
spec 22537 1310 22539
+ 1310 51
+ 1 22541
+ 10150 51
+ 5 22543
= 22544 8
+ 10150 1
+ 1 10150
= 22546 22547
spec 15 1310 2238
spec 22548 51 22549
refl 22542
law 22551
subst 22545 22541 22534 22550 22552
+ 22223 1
+ 5 22546
= 22554 22555
spec 22 1310 6869
spec 22556 51 22557
subst 22533 22542 22535 22553 22558
subst 22533 22535 22221 22540 22559
s 22220
= 1 22532
+ 22220 0
s 22563
+ 22223 0
s 22565
= 22566 208
add0 22220
law 22568
refl 22564
law 22570
subst 22567 22563 22220 22569 22571
addS 22220 0
law 22573
subst 22533 22564 22561 22572 22574
refl 22531
law 22576
subst 22562 22531 22561 22575 22577
= 1018 208
= 493 1
* 16561 1
* 16610 5
= 22582 1
+ 55 302
+ 590 523
= 22585 1
+ 1 302
+ 5 523
= 22588 8
refl 22587
law 22590
subst 22589 302 1310 10552 22591
+ 1 523
= 22585 22593
refl 22584
law 22595
subst 22594 55 1 6791 22596
subst 22586 22587 22220 22592 22597
* 16610 1
+ 55 568
= 22599 22600
spec 3173 127 3174
spec 22601 1 22602
subst 22583 22584 22220 22598 22603
= 493 64
refl 263
law 22606
subst 22605 258 16561 22104 22607
subst 22580 22581 22220 22604 22608
refl 827
law 22610
subst 22579 263 22220 22609 22611
subst 22530 22561 22531 22578 22612
subst 22530 22531 22221 22560 22613
refl 829
law 22615
subst 22529 827 22221 22614 22616
subst 22219 22522 22222 22527 22617
subst 22219 22222 22151 22521 22618
refl 830
law 22620
subst 22218 829 22151 22619 22621
subst 21750 22152 21759 22217 22622
subst 21750 21759 834 22147 22623
gen 22624
gen 22625
gen 22626
gen 22627
mp 839 21747 22628
intro 22629
imp 280 20567
all 22631
imp 22632 89
all 22633
imp 22634 89
imp 219 22635
all 22636
spec 22636 1 2238
spec 107 1 2238
mp 107 22638 22639
intro 22640
imp 262 20567
all 22642
imp 22643 89
all 22644
imp 22645 89
imp 330 22646
imp 22636 22647
all 22648
= 7 0
imp 22650 89
all 22651
imp 22652 89
imp 22653 817
all 22654
imp 22655 89
all 22656
imp 22657 89
imp 112 22658
ind 22636
* 6 127
s 22661
* 22662 1
* 610 0
s 22664
= 22663 22665
imp 22666 89
all 22667
imp 22668 89
imp 22653 22669
all 22670
spec 22656 0 2238
spec 196 1 2238
imp 112 201
imp 608 22674
spec 8608 0 8609
spec 22675 1 22676
mp 22653 22677 2238
mp 112 22678 15009
mp 195 22673 22679
intro 22680
dne 22681
intro 22682
gen 22683
mp 22671 22672 22684
intro 22685
intro 22686
mp 22659 22660 22687
spec 20122 5 20123
mp 117 22689 20125
mp 330 22690 2238
mp 219 2238 22691
* 19620 17
s 22693
= 20577 22694
imp 22695 89
all 22696
imp 22697 89
imp 10794 22698
all 22699
imp 22700 89
all 22701
imp 22702 89
* 771 5
= 22704 20770
imp 22705 89
all 22706
imp 22707 89
imp 22708 89
all 22709
* 892 5
= 22711 20781
imp 22712 89
all 22713
imp 22714 89
imp 22715 89
all 22716
imp 22717 89
imp 455 22718
imp 8755 22719
imp 19618 22720
imp 2067 22721
imp 19201 2552
imp 250 22723
all 22724
* 1037 5
s 20806
= 22726 22727
imp 22728 89
all 22729
imp 22730 89
imp 22731 89
all 22732
imp 22733 89
imp 330 22734
imp 10781 22735
imp 22725 22736
imp 2540 22737
all 22738
imp 755 2569
imp 250 22740
all 22741
* 1070 5
* 18912 1
s 22744
= 22743 22745
imp 22746 89
all 22747
imp 22748 89
imp 22749 89
all 22750
imp 22751 89
imp 330 22752
imp 766 22753
imp 22742 22754
imp 2582 22755
all 22756
all 22757
spec 787 127 2238
spec 22758 17 22759
spec 22739 17 22760
spec 22722 5 22761
mp 751 22762 2238
mp 762 22763 2238
mp 8751 22764 8800
mp 1092 22765 2238
= 7 488
imp 22767 89
all 22768
imp 22769 89
* 20911 17
s 22771
= 20939 22772
imp 22773 89
all 22774
imp 22775 89
imp 22770 22776
all 22777
imp 22778 89
all 22779
imp 22780 89
= 7 1141
imp 22782 89
all 22783
imp 22784 89
* 19876 1
* 19907 17
s 22787
= 22786 22788
imp 22789 89
all 22790
imp 22791 89
imp 22785 22792
all 22793
imp 22794 89
all 22795
imp 22796 89
* 142 22772
+ 22798 17
* 20911 22799
s 22800
= 20939 22801
imp 22802 89
all 22803
imp 22804 89
imp 22770 22805
all 22806
* 17 20770
+ 22808 1
spec 22795 22809 2238
* 1070 1
= 22811 5
imp 22812 89
all 22813
imp 22814 89
s 21012
* 20626 22816
* 127 22816
+ 22818 5
* 19620 22819
s 22820
= 1 22801
* 20911 1
s 22823
* 142 22824
+ 22825 1
* 20911 22826
s 22827
* 20913 22824
= 22828 22829
* 19907 1
s 22831
* 5 22832
+ 22833 1
* 19907 22834
s 22835
* 19907 5
s 22837
* 22838 22832
= 22836 22839
all 22840
spec 798 19620 2238
spec 22841 127 22842
spec 22830 5 22843
refl 22821
law 22845
subst 22822 22821 22817 22844 22846
imp 5288 89
* 20913 22772
= 20939 22849
imp 22850 89
all 22851
imp 22852 89
* 19907 348
s 22854
= 22811 22855
imp 22856 89
all 22857
imp 22858 89
* 22855 5
= 22811 22860
imp 22861 89
all 22862
imp 22863 89
imp 22859 22864
= 20863 17
imp 22866 89
all 22867
imp 22868 89
= 20863 69
imp 22870 89
all 22871
imp 22872 89
imp 22869 22873
all 22874
* 208 413
s 22876
spec 678 22877 2238
spec 22875 20626 22878
spec 22865 22816 22879
= 22786 22855
imp 22881 89
all 22882
imp 22883 89
imp 2244 22884
spec 22885 1 2238
spec 225 1 2238
spec 224 142 22887
spec 680 142 10795
mp 22770 22889 2238
mp 19049 22888 22890
mp 22848 22891 2238
mp 522 22886 22892
mp 20943 22880 22893
mp 22853 2238 22894
intro 22895
* 19907 127
s 22897
* 22855 22898
= 22786 22899
imp 22900 89
all 22901
imp 22902 89
subst 1591 1 142 2238 8902
* 1141 1042
s 22905
* 22906 1
= 22907 5
imp 22908 89
all 22909
imp 22910 89
* 22816 20626
= 1 22849
* 20913 1
* 1 20913
= 22914 22915
spec 66 20626 2238
spec 22916 22816 22917
refl 22817
law 22919
subst 22913 22817 22912 22918 22920
* 18882 1
= 22922 22772
imp 22923 89
all 22924
imp 22925 89
= 22907 22898
imp 22927 89
all 22928
imp 22929 89
* 22898 5
= 22907 22931
imp 22932 89
all 22933
imp 22934 89
imp 22930 22935
* 4606 1075
s 22937
* 22938 1
= 22939 17
imp 22940 89
all 22941
imp 22942 89
= 22939 69
imp 22944 89
all 22945
imp 22946 89
imp 22943 22947
all 22948
spec 678 18853 2238
spec 22949 22816 22950
spec 22936 20626 22951
* 18853 17
= 22953 22816
spec 22924 17 2238
mp 22954 22955 2238
intro 22956
mp 22926 22952 22957
subst 22911 22912 22817 22921 22958
subst 22903 142 1 22904 22959
mp 22853 2238 22960
intro 22961
mp 22848 22896 22962
intro 22963
dne 22964
subst 22815 22817 22821 22847 22965
intro 22966
gen 22967
mp 22807 22810 22968
intro 22969
mp 22797 2238 22970
intro 22971
gen 22972
mp 22707 2238 22973
intro 22974
dne 22975
mp 22781 2238 22976
intro 22977
gen 22978
mp 22710 22766 22979
intro 22980
dne 22981
mp 22703 2238 22982
intro 22983
gen 22984
mp 22634 22692 22985
intro 22986
dne 22987
intro 22988
intro 22989
gen 22990
mp 22649 22688 22991
mp 22637 22641 22992
intro 22993
intro 22994
gen 22995
gen 22996
mp 826 22630 22997
intro 22998
s 163
* 17 23000
+ 23001 5
* 127 23002
s 23003
= 23004 1
* 5 1571
* 1 23006
+ 5114 10370
+ 23007 23008
+ 51 23009
s 383
* 23011 23000
= 1 23012
= 23012 1
+ 51 10370
+ 51 5114
* 23015 23016
+ 51 399
+ 51 10149
* 23018 23019
= 23020 1
+ 23007 10370
+ 23016 23022
* 5 21752
+ 23024 399
+ 23019 23025
= 23026 1
+ 5114 23022
+ 51 23028
+ 10149 23025
+ 51 23030
= 23031 246
+ 23024 1
+ 10149 23033
+ 23024 12379
= 23034 23035
+ 397 8
+ 397 1
+ 5 23038
= 23037 23039
all 23040
spec 34 5114 2238
spec 23041 23007 23042
spec 23036 10370 23043
refl 23029
law 23045
subst 23032 23028 23009 23044 23046
+ 23019 1
+ 51 12379
= 23048 23049
spec 2866 5114 2867
spec 23050 23022 23051
subst 23027 23029 23010 23047 23052
* 51 23016
* 10370 23016
+ 23054 23055
* 51 23019
* 399 23019
+ 23057 23058
= 23059 1
+ 23016 23055
+ 23019 23058
= 23062 23048
= 23058 1
+ 10370 23007
+ 399 1
+ 1 399
= 23066 23067
spec 15 10370 2238
spec 23068 23007 23069
* 10370 5114
+ 22035 23071
* 399 51
* 399 10149
+ 23073 23074
= 23075 1
+ 10370 23071
+ 399 23074
= 23078 23066
= 23074 1
* 1 1571
* 5 23081
* 5 1530
* 17 23083
= 23084 1
* 64 1571
spec 22044 1571 22045
* 59 1571
* 69 1530
* 1 1530
= 23089 23090
refl 23088
law 23092
subst 23091 59 64 5117 23093
= 1 23089
spec 10444 1 10445
spec 84 1571 23096
subst 23095 23088 23082 23097 23093
subst 23085 23088 23086 23094 23098
subst 23085 23086 23007 23087 23099
* 17 5114
* 5 23101
* 127 10149
* 17 23103
= 23104 70
= 23103 1
* 5114 17
spec 10575 17 10576
* 70 17
* 163 127
= 23110 1310
refl 23109
law 23112
subst 23111 70 5114 10066 23113
= 1 23110
spec 10443 17 10586
subst 23115 23109 23101 23116 23113
subst 23106 23109 23107 23114 23117
subst 23106 23107 23081 23108 23118
refl 23102
law 23120
subst 23105 23101 23081 23119 23121
= 10568 10591
spec 10444 17 10445
spec 23123 5114 23124
subst 23080 23102 23082 23122 23125
subst 23080 23082 23007 23100 23126
refl 23077
law 23128
subst 23079 23071 23007 23127 23129
+ 1 23074
= 23075 23131
spec 53 10370 2238
refl 23072
law 23134
subst 23132 22035 10370 23133 23135
subst 23076 23077 23065 23130 23136
* 399 246
+ 23073 10568
= 23138 23139
* 2045 8
+ 10431 10596
= 23141 23142
all 23143
spec 74 10370 2238
spec 23144 51 23145
spec 23140 5114 23146
subst 23064 23072 23065 23137 23147
subst 23064 23065 23022 23070 23148
refl 23061
law 23150
subst 23063 23055 23022 23149 23151
+ 1 23058
= 23059 23153
= 23057 1
* 51 5114
+ 3098 23156
* 51 10149
+ 3098 23158
= 23159 1
+ 51 23156
+ 51 23158
= 23162 246
spec 56 5114 2238
refl 23161
law 23165
subst 23163 23156 5114 23164 23166
+ 1 23158
= 23159 23168
refl 23157
law 23170
subst 23169 3098 51 3115 23171
subst 23160 23161 23016 23167 23172
spec 3127 5114 3133
subst 23155 23157 23016 23173 23174
refl 23056
law 23176
subst 23154 23054 23016 23175 23177
subst 23060 23061 23023 23152 23178
* 23018 1
+ 55 10568
= 23180 23181
spec 3173 10370 3174
spec 23182 23016 23183
subst 23021 23056 23023 23179 23184
subst 23021 23023 23010 23053 23185
* 23015 789
* 23018 23000
= 23188 23180
= 23000 1
+ 5114 51
+ 1 10149
= 12379 23192
spec 15 5114 2238
spec 23193 51 23194
s 5114
+ 10149 51
= 1 23197
= 23197 1
+ 5114 0
s 23200
+ 10149 0
s 23202
= 23203 208
add0 5114
law 23205
refl 23201
law 23207
subst 23204 23200 5114 23206 23208
addS 5114 0
law 23210
subst 23199 23201 23196 23209 23211
refl 23191
law 23213
subst 23198 23191 23196 23212 23214
= 23000 208
refl 789
law 23217
subst 23216 70 5114 10066 23218
subst 23190 23196 23191 23215 23219
subst 23190 23191 23016 23195 23220
refl 23187
law 23222
subst 23189 789 23016 23221 23223
* 1 23000
= 23012 23225
= 23011 1
+ 10370 51
spec 23068 51 23069
s 10370
+ 399 51
= 1 23231
= 23231 1
+ 10370 0
s 23234
+ 399 0
s 23236
= 23237 208
add0 10370
law 23239
refl 23235
law 23241
subst 23238 23234 10370 23240 23242
addS 10370 0
law 23244
subst 23233 23235 23230 23243 23245
refl 23228
law 23247
subst 23232 23228 23230 23246 23248
= 23011 208
spec 10064 5 10065
refl 794
law 23252
subst 23250 69 10370 23251 23253
subst 23227 23230 23228 23249 23254
subst 23227 23228 23015 23229 23255
refl 795
law 23257
subst 23226 794 23015 23256 23258
subst 23014 23187 23017 23224 23259
subst 23014 23017 23010 23186 23260
subst 23013 795 23010 23261 23258
+ 23009 51
+ 10149 399
+ 23024 23264
+ 23265 51
= 23266 1
+ 51 23008
+ 23007 23268
+ 23024 246
+ 51 23033
= 23270 23271
* 17 21772
+ 23273 8
+ 23273 1
+ 5 23275
= 23274 23276
all 23277
spec 34 23007 2238
spec 23278 51 23279
spec 23272 23008 23280
+ 23008 51
+ 23007 23282
+ 23264 51
+ 23024 23284
= 23285 23033
= 23284 1
+ 5114 23015
+ 10149 246
= 23289 23049
spec 23041 51 23042
spec 23290 10370 23291
+ 5114 23228
+ 10149 23231
= 23294 12379
refl 23293
law 23296
subst 23295 23228 23015 23229 23297
+ 23264 1
+ 10149 23066
= 23299 23300
+ 397 5
+ 23302 1
= 23303 23037
all 23304
spec 23 5114 2238
spec 23305 10370 23306
spec 23301 51 23307
subst 23287 23293 23288 23298 23308
subst 23287 23288 23268 23292 23309
refl 23283
law 23311
subst 23286 23282 23268 23310 23312
+ 23265 1
+ 23024 23299
= 23314 23315
+ 23273 5
+ 23317 1
= 23318 23274
all 23319
spec 23 23007 2238
spec 23320 23008 23321
spec 23316 51 23322
subst 23267 23283 23269 23313 23323
subst 23267 23269 23010 23281 23324
s 23009
= 1 23266
+ 23009 0
s 23328
+ 23265 0
s 23330
= 23331 208
add0 23009
law 23333
refl 23329
law 23335
subst 23332 23328 23009 23334 23336
addS 23009 0
law 23338
subst 23267 23329 23326 23337 23339
refl 23263
law 23341
subst 23327 23263 23326 23340 23342
= 23004 208
= 23003 1
* 1 10370
+ 23346 5
+ 1 23347
* 17 23348
* 5 399
+ 23350 17
+ 5 23351
* 127 23352
= 23353 1
* 17 23347
+ 70 23355
* 127 23351
+ 163 23357
= 23358 1
+ 5114 23355
+ 10149 23357
= 23361 12379
= 23357 1
* 17 23346
+ 23364 69
* 127 23350
+ 23366 383
= 23367 1
+ 23007 69
+ 23024 383
= 23370 23033
refl 23369
law 23372
subst 23371 69 10370 23251 23373
+ 1 383
= 23367 23375
= 23366 1
* 17 10370
* 1 23378
* 5 22413
= 23380 59
= 22413 1
* 10370 17
spec 23123 17 23124
* 69 17
= 22419 1310
refl 23385
law 23387
subst 23386 69 10370 23251 23388
= 1 22419
= 1904 10523
spec 10584 5 10585
spec 23391 17 23392
subst 23390 23385 23378 23393 23388
subst 23382 23385 23383 23389 23394
subst 23382 23383 23006 23384 23395
refl 23379
law 23397
subst 23381 23378 23006 23396 23398
* 5114 10370
spec 10575 10370 10576
* 70 10370
* 163 399
= 23403 10529
refl 23402
law 23405
subst 23404 70 5114 10066 23406
= 1 23403
spec 10443 10370 10586
subst 23408 23402 23364 23409 23406
subst 23377 23402 23400 23407 23410
subst 23377 23400 23379 23401 23411
subst 23377 23379 23007 23399 23412
refl 23365
law 23414
subst 23376 23364 23007 23413 23415
subst 23368 23369 23022 23374 23416
+ 23350 1
* 127 23418
+ 23366 302
= 23419 23420
spec 21950 23346 21951
spec 23421 5 23422
subst 23363 23365 23022 23417 23423
refl 23360
law 23425
subst 23362 23355 23022 23424 23426
+ 1 23357
= 23358 23428
refl 23356
law 23430
subst 23429 70 5114 10066 23431
subst 23359 23360 23028 23427 23432
spec 21950 1 21951
spec 21188 23347 23434
subst 23354 23356 23028 23433 23435
subst 23354 23028 23009 23044 23436
= 23003 302
= 23002 1
+ 23347 1
+ 23351 5
= 23441 1
+ 23346 13
+ 23350 8
+ 5 23418
= 23444 23445
* 17 2045
+ 23447 8
+ 23447 1
+ 5 23449
= 23448 23450
all 23451
spec 34 23346 2238
spec 23452 1 23453
spec 23446 5 23454
+ 23346 8
+ 23350 18
= 23457 23418
refl 23456
law 23459
subst 23458 8 13 14655 23460
+ 23351 1
+ 23350 25
= 23462 23463
+ 23447 5
+ 23465 1
= 23466 23448
all 23467
spec 23 23346 2238
spec 23468 5 23469
spec 23464 1 23470
subst 23442 23456 23443 23461 23471
subst 23442 23443 23348 23455 23472
= 23002 13
= 23001 1
* 5 23016
* 17 23019
= 23477 1
+ 5 23346
spec 8547 23346 12195
* 5 5114
+ 12521 23481
* 17 10149
+ 9977 23483
= 23484 1
+ 5 23481
+ 17 23483
= 23487 25
= 23483 1
* 64 17
spec 22044 17 22045
* 59 17
* 69 127
= 23493 1310
refl 23492
law 23495
subst 23494 59 64 5117 23496
= 1 23493
spec 84 17 23096
subst 23498 23492 23481 23499 23496
subst 23489 23492 23490 23497 23500
subst 23489 23490 23346 23491 23501
refl 23486
law 23503
subst 23488 23481 23346 23502 23504
+ 1 23483
= 23484 23506
refl 23482
law 23508
subst 23507 12521 5 12634 23509
subst 23485 23486 23479 23505 23510
spec 21204 5114 21205
subst 23478 23482 23479 23511 23512
subst 23478 23479 23347 23480 23513
= 23001 70
refl 790
law 23516
subst 23515 789 23016 23221 23517
subst 23475 23476 23347 23514 23518
refl 791
law 23520
subst 23474 790 23347 23519 23521
subst 23439 23440 23348 23473 23522
refl 792
law 23524
subst 23438 791 23348 23523 23525
subst 23345 23349 23009 23437 23526
refl 793
law 23528
subst 23344 792 23009 23527 23529
subst 23005 23326 23263 23343 23530
subst 23005 23263 23010 23325 23531
subst 23005 23010 795 23262 23532
gen 23533
gen 23534
gen 23535
mp 799 22999 23536
intro 23537
* 18235 5
* 18853 1
s 23540
= 23539 23541
imp 23542 89
all 23543
imp 23544 89
imp 23545 89
all 23546
imp 23547 89
= 58 348
imp 23549 89
all 23550
spec 19617 208 2238
spec 256 1 2238
mp 256 23552 23553
spec 8600 127 8610
+ 208 5
= 23556 17
spec 278 5 2238
+ 6 17
= 23559 1
+ 51 13
+ 183 5
= 1 23562
= 23562 1
+ 16559 5
= 23565 1
+ 51 18
= 23567 246
refl 2864
law 23569
subst 23568 8 13 14655 23570
+ 16559 1
+ 51 25
= 23572 23573
spec 2866 5 2867
spec 23574 1 23575
subst 23566 2864 23561 23571 23576
= 23562 13
= 183 1
spec 8547 51 12195
= 1 16584
= 16584 1
= 16589 208
refl 12018
law 23584
subst 23583 9027 5 9030 23585
addS 5 0
law 23587
subst 23582 12018 6 23586 23588
refl 12014
law 23590
subst 23581 12014 6 23589 23591
subst 23579 12014 2862 23580 23592
refl 7
law 23594
subst 23578 6 2862 23593 23595
subst 23564 2863 23561 23577 23596
subst 23563 7 23561 23597 23595
+ 246 5
spec 2866 1 2867
spec 2865 5 23600
= 23559 42
refl 23556
law 23603
subst 23602 208 246 12031 23604
subst 23560 23599 23561 23601 23605
subst 23560 23561 7 23598 23606
subst 23560 7 17 2238 23607
mp 23557 23558 23608
intro 23609
mp 280 23555 23610
mp 1790 23611 2238
mp 455 23554 23612
* 19759 5
s 22922
= 23614 23615
imp 23616 89
all 23617
imp 23618 89
imp 23619 89
all 23620
imp 23621 89
* 18235 1
* 18234 18234
* 18234 23624
s 23625
= 23623 23626
imp 23627 89
all 23628
= 246 18234
imp 23630 89
all 23631
imp 23632 89
spec 739 767 2238
= 246 493
imp 23635 89
all 23636
imp 23637 89
imp 250 23638
imp 20717 23639
spec 666 183 2238
spec 23640 348 23641
mp 20713 23642 20748
mp 2540 23643 2238
mp 23633 23634 23644
* 488 1042
s 23646
* 23647 5
s 22907
= 23648 23649
imp 23650 89
all 23651
imp 23652 89
imp 23653 89
all 23654
imp 23655 89
* 486 17
* 486 19758
* 23657 23658
+ 23659 5
* 19759 23660
= 23661 23615
imp 23662 89
all 23663
imp 23664 89
* 258 18234
* 15892 23666
+ 23667 1
spec 23654 23668 2238
* 18235 23668
* 18853 23667
s 23671
= 23670 23672
spec 23663 23667 2238
= 23661 1
* 18235 23667
+ 23676 23623
* 19759 23659
+ 23678 23614
= 23679 1
+ 23676 23626
* 19758 19758
* 19758 23682
s 23683
+ 23678 23684
= 23685 1
* 891 23667
s 23687
+ 23676 23688
* 18791 23659
s 23690
+ 23678 23691
= 23692 1
+ 18235 891
* 23694 23667
s 23695
+ 19759 18791
* 23697 23659
s 23698
* 1 23659
s 23700
= 23699 23701
= 1 18882
= 18882 1
+ 258 183
* 23705 413
s 23706
+ 486 258
* 23708 897
s 23709
= 23710 1
+ 18234 891
s 23712
= 1 23697
+ 19759 1
+ 19758 1
s 23716
= 23715 23717
spec 11 18234 2238
spec 23718 891 23719
refl 23694
law 23721
subst 23714 23694 23713 23720 23722
= 23710 208
* 23708 1
+ 496 263
= 23725 23726
+ 488 5
* 23728 1
+ 20349 59
= 23729 23730
all 23731
spec 80 258 2238
spec 23732 183 23733
spec 23727 413 23734
refl 23707
law 23736
subst 23724 23706 23712 23735 23737
subst 23711 23713 23694 23723 23738
s 11487
= 18882 23740
+ 258 17
s 23742
= 1 23708
addS 258 17
law 23745
refl 23705
law 23747
subst 23744 23705 23743 23746 23748
= 488 208
+ 486 127
= 1 23751
refl 23742
law 23753
subst 23752 23742 142 2238 23754
refl 486
law 23756
subst 23750 142 23742 23755 23757
subst 21336 23743 23705 23749 23758
refl 18853
law 23760
subst 23741 486 23705 23759 23761
subst 23704 23707 23694 23739 23762
subst 23703 18853 23694 23763 23761
refl 23696
law 23765
subst 23702 23694 18853 23764 23766
+ 23676 23687
s 23768
+ 23678 23690
s 23770
= 23771 208
= 1 23698
* 23697 1
* 19759 1
* 18791 1
+ 23775 23776
= 23774 23777
+ 23647 5
* 23779 1
* 23647 1
+ 23781 59
= 23780 23782
all 23783
spec 80 18235 2238
spec 23784 891 23785
spec 23778 23667 23786
refl 23695
law 23788
subst 23773 23695 23768 23787 23789
refl 23769
law 23791
subst 23772 23768 23695 23790 23792
addS 23676 23687
law 23794
subst 23693 23769 23696 23793 23795
subst 23693 23696 23672 23767 23796
+ 23678 208
= 23685 23798
= 1 23690
= 23690 1
* 183 15892
* 413 23666
* 23802 23803
* 897 23658
* 1 23805
= 23806 23683
* 258 23657
= 1 23808
= 23808 1
* 183 5
* 258 23811
* 258 17
* 486 23813
= 23814 496
refl 23812
law 23816
subst 23815 23811 413 2238 23817
+ 23350 10149
+ 10370 23819
+ 5 23820
= 1 23814
= 23814 1
+ 5 10370
* 16561 23824
* 16610 21754
= 23826 1
+ 23824 23819
+ 21754 1
+ 17 23066
= 23829 23830
spec 11930 10370 11931
spec 23831 23819 23832
* 51 23824
* 127 23824
+ 23834 23835
* 51 21754
* 142 21754
+ 23837 23838
= 23839 1
+ 23824 23835
+ 21754 23838
= 23842 23829
= 23838 1
+ 10149 23350
+ 1 397
= 23038 23846
spec 15 10149 2238
spec 23847 23350 23848
* 127 10370
+ 163 23850
* 142 399
+ 161 23852
= 23853 1
+ 10149 23850
+ 397 23852
= 23856 23038
= 23852 1
* 5 383
* 17 513
= 23860 70
refl 23859
law 23862
subst 23861 383 399 10538 23863
* 10149 17
spec 10440 17 10446
* 163 17
* 161 127
= 23868 1310
refl 23867
law 23870
subst 23869 163 10149 10452 23871
= 1 23868
spec 10458 17 10464
subst 23873 23867 23850 23874 23871
subst 23858 23867 23865 23872 23875
subst 23858 23865 23859 23866 23876
subst 23858 23859 23350 23864 23877
refl 23855
law 23879
subst 23857 23850 23350 23878 23880
+ 1 23852
= 23853 23882
refl 23851
law 23884
subst 23883 163 10149 10452 23885
subst 23854 23855 23845 23881 23886
* 142 25
+ 161 568
= 23888 23889
* 348 8
+ 349 351
= 23891 23892
all 23893
spec 74 127 2238
spec 23894 5 23895
spec 23890 10370 23896
subst 23844 23851 23845 23887 23897
subst 23844 23845 23819 23849 23898
refl 23841
law 23900
subst 23843 23835 23819 23899 23901
+ 1 23838
= 23839 23903
= 23837 1
* 51 10370
+ 590 23906
+ 8435 22491
= 23908 1
+ 5 23906
+ 17 22491
= 23911 25
spec 56 10370 2238
refl 23910
law 23914
subst 23912 23906 10370 23913 23915
+ 1 22491
= 23908 23917
refl 23907
law 23919
subst 23918 590 5 11972 23920
subst 23909 23910 23824 23916 23921
spec 11979 10370 11980
subst 23905 23907 23824 23922 23923
refl 23836
law 23925
subst 23904 23834 23824 23924 23926
subst 23840 23841 23828 23902 23927
spec 22601 23824 22602
subst 23827 23836 23828 23928 23929
subst 23827 23828 23821 23833 23930
* 16561 23811
* 16610 23813
= 23933 22599
= 23813 1
* 16559 5
* 16561 17
= 23937 1
+ 590 69
+ 8435 383
= 23940 1
+ 5 69
+ 17 383
= 23943 25
refl 23942
law 23945
subst 23944 69 10370 23251 23946
= 23940 23375
refl 23939
law 23949
subst 23948 590 5 11972 23950
subst 23941 23942 23824 23947 23951
= 22581 22584
spec 3173 17 3174
spec 23953 5 23954
subst 23938 23939 23824 23952 23955
= 23813 5114
refl 23811
law 23958
subst 23957 183 16559 16601 23959
subst 23935 23936 23824 23956 23960
refl 23932
law 23962
subst 23934 23811 23824 23961 23963
* 1 23813
= 23814 23965
subst 23966 258 16561 22104 23817
subst 23823 23932 23825 23964 23967
subst 23823 23825 23821 23931 23968
subst 23822 23812 23821 23969 23817
+ 5 10149
* 16559 23971
+ 17 397
* 16561 23973
= 23974 1
+ 10370 23350
+ 23971 23976
+ 399 23447
+ 23973 23978
= 23979 1
+ 10149 23976
+ 5 23981
+ 397 23978
+ 17 23983
= 23984 25
= 23983 1
+ 10370 23845
+ 397 23447
+ 399 23988
= 23989 23066
refl 23987
law 23991
subst 23990 23845 23819 23849 23992
+ 397 23066
+ 399 23038
= 23994 23995
+ 1149 8
+ 1149 1
+ 5 23998
= 23997 23999
all 24000
spec 34 10149 2238
spec 24001 10370 24002
spec 23996 23350 24003
subst 23986 23987 23820 23993 24004
refl 23982
law 24006
subst 23985 23981 23820 24005 24007
+ 23973 1
+ 17 23038
= 24009 24010
spec 11930 10149 11931
spec 24011 23976 24012
subst 23980 23982 23821 24008 24013
* 51 23971
* 17 23971
+ 24015 24016
* 51 23973
* 127 23973
+ 24018 24019
= 24020 1
+ 23971 24016
+ 23973 24019
= 24023 24009
= 24019 1
+ 69 23483
* 127 397
+ 383 24027
= 24028 1
+ 10370 23483
+ 399 24027
= 24031 23066
= 24027 1
* 10370 127
spec 23123 127 23124
* 383 142
= 24036 8260
refl 23493
law 24038
subst 24037 69 10370 23251 24039
= 1 24036
spec 23391 127 23392
subst 24041 23493 23483 24042 24039
subst 24033 23493 24034 24040 24043
subst 24033 24034 23350 24035 24044
refl 24030
law 24046
subst 24032 23483 23350 24045 24047
+ 1 24027
= 24028 24049
refl 24026
law 24051
subst 24050 69 10370 23251 24052
subst 24029 24030 23976 24048 24053
* 127 25
+ 383 302
= 24055 24056
spec 21950 5 21951
spec 24057 10149 24058
subst 24025 24026 23976 24054 24059
refl 24022
law 24061
subst 24024 24016 23976 24060 24062
+ 1 24019
= 24020 24064
= 24018 1
+ 590 23158
* 51 397
+ 8435 24068
= 24069 1
+ 5 23158
+ 17 24068
= 24072 25
spec 56 10149 2238
refl 24071
law 24075
subst 24073 23158 10149 24074 24076
+ 1 24068
= 24069 24078
refl 24067
law 24080
subst 24079 590 5 11972 24081
subst 24070 24071 23971 24077 24082
spec 11979 10149 11980
subst 24066 24067 23971 24083 24084
refl 24017
law 24086
subst 24065 24015 23971 24085 24087
subst 24021 24022 23977 24063 24088
spec 23953 23971 23954
subst 23975 24017 23977 24089 24090
subst 23975 23977 23821 24014 24091
* 16559 15892
* 16561 23657
= 24094 22581
= 23657 1
* 16561 5
* 16610 17
= 24098 1
+ 590 163
+ 8435 161
= 24101 1
+ 5 163
+ 17 161
= 24104 25
refl 24103
law 24106
subst 24105 163 10149 10452 24107
+ 1 161
= 24101 24109
refl 24100
law 24111
subst 24110 590 5 11972 24112
subst 24102 24103 23971 24108 24113
spec 22601 5 22602
subst 24099 24100 23971 24114 24115
= 23657 5114
refl 15892
law 24118
subst 24117 258 16561 22104 24119
subst 24096 24097 23971 24116 24120
refl 24093
law 24122
subst 24095 15892 23971 24121 24123
* 1 23657
= 23808 24125
refl 23802
law 24127
subst 24126 183 16559 16601 24128
subst 23810 24093 23972 24124 24129
subst 23810 23972 23821 24092 24130
subst 23810 23821 23812 23970 24131
subst 23810 23812 18234 23818 24132
subst 23809 23802 18234 24133 24128
* 19758 1
= 24135 23683
= 1 23805
= 23805 1
* 413 258
* 24139 18234
* 897 486
* 24141 19758
* 1 19758
= 24142 24143
spec 11488 258 11489
refl 24140
law 24146
subst 24144 24139 18234 24145 24147
= 1 24142
* 24141 1
* 897 496
= 24150 24151
spec 11513 258 11514
spec 24152 18234 24153
subst 24149 24140 23803 24154 24147
subst 24138 24140 23624 24148 24155
refl 23803
law 24157
subst 24137 23803 23624 24156 24158
refl 23625
law 24160
subst 24136 23624 23803 24159 24161
subst 23807 18234 23802 24134 24162
* 23657 1
* 18791 24164
* 23808 2246
= 24165 24166
* 18837 59
* 493 1762
= 24168 24169
all 24170
* 17230 59
* 1283 70
= 24172 24173
all 24174
all 24175
spec 746 183 2238
spec 24176 413 24177
spec 24171 15892 24178
spec 24167 23666 24179
subst 23801 23804 23625 24163 24180
refl 23687
law 24182
subst 23800 23687 23625 24181 24183
refl 23681
law 24185
subst 23799 23625 23687 24184 24186
subst 23686 23689 23672 23797 24187
+ 23678 1
= 23679 24189
refl 23677
law 24191
subst 24190 23623 23626 2238 24192
subst 23680 23681 23672 24188 24193
+ 23659 1
* 19759 24195
+ 23678 23775
= 24196 24197
* 23647 8
+ 23648 23781
= 24199 24200
all 24201
spec 74 18235 2238
spec 24202 23667 24203
spec 24198 1 24204
subst 23675 23677 23672 24194 24205
mp 23673 23674 24206
intro 24207
mp 23665 23669 24208
intro 24209
mp 23656 2238 24210
intro 24211
gen 24212
mp 23629 23645 24213
intro 24214
dne 24215
mp 23622 2238 24216
intro 24217
gen 24218
mp 23551 23613 24219
intro 24220
dne 24221
mp 23548 2238 24222
intro 24223
gen 24224
mp 329 2238 24225
intro 24226
dne 24227
intro 24228
intro 24229
intro 24230
intro 24231
gen 24232
gen 24233
gen 24234
gen 24235
mp 788 23538 24236
intro 24237
* 513 69
= 24239 1
* 127 83
* 127 69
* 142 24242
= 24243 1
* 127 22043
* 161 163
= 1 24246
spec 10458 70 10464
refl 742
law 24249
subst 24247 742 24245 24248 24250
= 24243 568
= 24242 1
* 17 163
= 1 24254
= 24254 1
= 24254 70
refl 22043
law 24258
subst 24257 70 5114 10066 24259
subst 24256 23481 23346 23502 24260
subst 24255 22043 23346 24261 24259
* 17 64
= 23850 1
* 1 69
= 23859 59
refl 24265
law 24267
subst 24266 69 10370 23251 24268
* 5114 5
spec 10575 5 10576
* 70 5
= 23867 5114
refl 24272
law 24274
subst 24273 70 5114 10066 24275
= 1 23867
spec 10443 5 10586
subst 24277 24272 24263 24278 24275
subst 24264 24272 24270 24276 24279
subst 24264 24270 24265 24271 24280
subst 24264 24265 23346 24269 24281
= 24242 302
refl 83
law 24284
subst 24283 59 64 5117 24285
subst 24253 24263 23346 24282 24286
subst 24253 23346 22043 24262 24287
refl 24241
law 24289
subst 24252 83 22043 24288 24290
subst 24244 24245 742 24251 24291
spec 22427 59 22428
subst 24240 24241 742 24292 24293
gen 24294
gen 24295
gen 24296
gen 24297
mp 747 24238 24298
intro 24299
spec 251 1 2238
mp 250 24301 2238
* 183 1
* 17 1571
s 24304
= 24303 24305
imp 24306 89
all 24307
imp 24308 89
s 59
* 6 24310
= 24311 734
spec 24307 24310 2238
s 64
* 208 24314
* 1 1
* 1 24316
s 24317
= 24315 24318
subst 321 5 208 2238 5617
* 6 5
s 24321
* 18471 24322
= 24323 1
+ 24316 24317
+ 24316 24325
+ 24316 24326
+ 1 24327
+ 1 24328
+ 1 24329
+ 51 24330
+ 51 24331
* 208 208
* 208 24333
s 24334
* 6 6
* 6 24336
s 24337
= 1 24338
= 24338 1
+ 24331 51
+ 732 733
+ 732 24342
+ 732 24343
+ 5 24344
+ 5 24345
+ 5 24346
+ 51 24347
+ 24348 51
= 24349 1
+ 24330 51
+ 51 24351
+ 24347 51
+ 51 24353
= 24354 246
= 24353 1
+ 51 24329
+ 1 24357
spec 22537 24329 22539
+ 24329 51
+ 1 24360
+ 24346 51
+ 5 24362
= 24363 8
= 24362 1
+ 51 24328
+ 1 24366
spec 22537 24328 22539
+ 24328 51
+ 1 24369
+ 24345 51
+ 5 24371
= 24372 8
= 24371 1
+ 51 24327
+ 1 24375
spec 22537 24327 22539
+ 24327 51
+ 1 24378
+ 24344 51
+ 5 24380
= 24381 8
= 24380 1
+ 51 24326
+ 24316 24384
+ 732 246
+ 732 1
+ 51 24387
= 24386 24388
+ 1571 8
+ 1571 1
+ 5 24391
= 24390 24392
all 24393
spec 34 24316 2238
spec 24394 51 24395
spec 24389 24326 24396
+ 24326 51
+ 24316 24398
+ 24343 51
+ 732 24400
= 24401 24387
= 24400 1
+ 51 24325
+ 24316 24404
spec 24389 24325 24396
+ 24325 51
+ 24316 24407
+ 24342 51
+ 732 24409
= 24410 24387
= 24409 1
+ 51 24317
+ 24316 24413
spec 24389 24317 24396
+ 24317 51
+ 24316 24416
+ 733 51
+ 732 24418
= 24419 24387
+ 733 1
+ 1 733
= 24421 24422
spec 15 24317 2238
spec 24423 51 24424
refl 24417
law 24426
subst 24420 24416 24413 24425 24427
+ 24342 1
+ 732 24421
= 24429 24430
+ 1571 5
+ 24432 1
= 24433 24390
all 24434
spec 23 24316 2238
spec 24435 24317 24436
spec 24431 51 24437
subst 24412 24417 24414 24428 24438
subst 24412 24414 24404 24415 24439
refl 24408
law 24441
subst 24411 24407 24404 24440 24442
+ 24343 1
+ 732 24429
= 24444 24445
spec 24435 24325 24436
spec 24446 51 24447
subst 24403 24408 24405 24443 24448
subst 24403 24405 24384 24406 24449
refl 24399
law 24451
subst 24402 24398 24384 24450 24452
+ 24344 1
+ 732 24444
= 24454 24455
spec 24435 24326 24436
spec 24456 51 24457
subst 24383 24399 24385 24453 24458
subst 24383 24385 24375 24397 24459
refl 24379
law 24461
subst 24382 24378 24375 24460 24462
+ 24345 1
+ 5 24454
= 24464 24465
spec 22 24327 6869
spec 24466 51 24467
subst 24374 24379 24376 24463 24468
subst 24374 24376 24366 24377 24469
refl 24370
law 24471
subst 24373 24369 24366 24470 24472
+ 24346 1
+ 5 24464
= 24474 24475
spec 22 24328 6869
spec 24476 51 24477
subst 24365 24370 24367 24473 24478
subst 24365 24367 24357 24368 24479
refl 24361
law 24481
subst 24364 24360 24357 24480 24482
+ 24347 1
+ 5 24474
= 24484 24485
spec 22 24329 6869
spec 24486 51 24487
subst 24356 24361 24358 24483 24488
subst 24356 24358 24331 24359 24489
refl 24352
law 24491
subst 24355 24351 24331 24490 24492
+ 24348 1
+ 51 24484
= 24494 24495
spec 2866 24330 2867
spec 24496 51 24497
subst 24350 24352 24332 24493 24498
s 24331
= 1 24349
+ 24331 0
s 24502
+ 24348 0
s 24504
= 24505 208
add0 24331
law 24507
refl 24503
law 24509
subst 24506 24502 24331 24508 24510
addS 24331 0
law 24512
subst 24350 24503 24500 24511 24513
refl 24341
law 24515
subst 24501 24341 24500 24514 24516
= 24338 208
= 24337 1
+ 1 24316
+ 1 24520
+ 51 24521
* 246 24522
+ 5 732
+ 5 24524
+ 51 24525
* 2862 24526
= 24527 1
+ 1 24326
+ 24522 24529
+ 5 24343
+ 24526 24531
= 24532 1
+ 24521 24529
+ 51 24534
+ 24525 24531
+ 51 24536
= 24537 246
= 24536 1
+ 24520 24529
+ 1 24540
+ 24524 24531
+ 5 24542
= 24543 8
= 24542 1
+ 24316 24529
+ 1 24546
+ 732 24531
+ 5 24548
= 24549 8
+ 732 8
+ 5 24387
= 24551 24552
spec 24394 1 24395
spec 24553 24326 24554
refl 24547
law 24556
subst 24550 24546 24328 24555 24557
+ 24524 1
= 24559 24552
spec 22 24316 6869
spec 24560 24529 24561
subst 24545 24547 24329 24558 24562
refl 24541
law 24564
subst 24544 24540 24329 24563 24565
+ 24525 1
+ 5 24559
= 24567 24568
spec 22 24520 6869
spec 24569 24529 24570
subst 24539 24541 24330 24566 24571
refl 24535
law 24573
subst 24538 24534 24330 24572 24574
+ 24526 1
+ 51 24567
= 24576 24577
spec 2866 24521 2867
spec 24578 24529 24579
subst 24533 24535 24331 24575 24580
* 51 24522
* 1 24522
+ 24582 24583
* 51 24526
* 5 24526
+ 24585 24586
= 24587 1
+ 24522 24583
+ 24526 24586
= 24590 24576
= 24586 1
* 1 24521
+ 52 24593
* 5 24525
+ 12521 24595
= 24596 1
+ 1 24593
+ 5 24595
= 24599 8
= 24595 1
* 1 24520
+ 24316 24602
* 5 24524
+ 732 24604
= 24605 24387
* 5 8
+ 732 59
= 24607 24608
spec 73 1 11949
spec 24609 24316 24610
refl 24603
law 24612
subst 24606 24602 24325 24611 24613
spec 24609 24520 24610
subst 24601 24603 24326 24614 24615
refl 24598
law 24617
subst 24600 24593 24326 24616 24618
+ 1 24595
= 24596 24620
refl 24594
law 24622
subst 24621 52 1 21232 24623
subst 24597 24598 24529 24619 24624
spec 21239 24521 21240
subst 24592 24594 24529 24625 24626
refl 24589
law 24628
subst 24591 24583 24529 24627 24629
+ 1 24586
= 24587 24631
= 24585 1
* 51 24521
+ 3098 24634
* 51 24525
+ 3098 24636
= 24637 1
+ 51 24634
+ 51 24636
= 24640 246
= 24636 1
* 51 24520
+ 55 24643
* 51 24524
+ 590 24645
= 24646 1
+ 1 24643
+ 5 24645
= 24649 8
= 24645 1
* 51 24316
+ 55 24652
* 51 732
+ 590 24654
= 24655 1
+ 1 24652
+ 5 24654
= 24658 8
spec 56 24316 2238
refl 24657
law 24661
subst 24659 24652 24316 24660 24662
+ 1 24654
= 24655 24664
refl 24653
law 24666
subst 24665 55 1 6791 24667
subst 24656 24657 24520 24663 24668
spec 3130 24316 6899
subst 24651 24653 24520 24669 24670
refl 24648
law 24672
subst 24650 24643 24520 24671 24673
+ 1 24645
= 24646 24675
refl 24644
law 24677
subst 24676 55 1 6791 24678
subst 24647 24648 24521 24674 24679
spec 3130 24520 6899
subst 24642 24644 24521 24680 24681
refl 24639
law 24683
subst 24641 24634 24521 24682 24684
+ 1 24636
= 24637 24686
refl 24635
law 24688
subst 24687 3098 51 3115 24689
subst 24638 24639 24522 24685 24690
spec 3127 24521 3133
subst 24633 24635 24522 24691 24692
refl 24584
law 24694
subst 24632 24582 24522 24693 24695
subst 24588 24589 24530 24630 24696
spec 3172 24522 11987
subst 24528 24584 24530 24697 24698
subst 24528 24530 24331 24581 24699
* 246 24333
* 2862 24336
= 24702 3170
= 24336 1
* 246 246
* 2862 2862
= 24706 1
+ 246 24520
spec 2865 24520 23600
* 1 246
+ 3125 24710
* 51 2862
* 5 2862
+ 24712 24713
= 24714 1
+ 246 24710
+ 2862 24713
= 24717 2863
= 24713 1
+ 52 24316
+ 12521 732
+ 1 732
= 24721 24722
refl 24720
law 24724
subst 24723 52 1 21232 24725
spec 21239 1 21240
subst 24719 24720 24520 24726 24727
refl 24716
law 24729
subst 24718 24710 24520 24728 24730
+ 1 24713
= 24714 24732
= 24712 1
+ 3098 590
= 24735 1
+ 51 55
+ 51 590
= 24738 246
refl 24737
law 24740
subst 24739 55 1 6791 24741
= 24735 6795
refl 3126
law 24744
subst 24743 3098 51 3115 24745
subst 24736 24737 246 24742 24746
spec 3127 1 3133
subst 24734 3126 246 24747 24748
refl 24711
law 24750
subst 24733 3125 246 24749 24751
subst 24715 24716 24708 24731 24752
spec 3172 246 11987
subst 24707 24711 24708 24753 24754
subst 24707 24708 24522 24709 24755
* 246 208
* 2862 6
= 24758 3170
refl 24757
law 24760
subst 24759 208 246 12031 24761
* 1 6
= 24336 24763
refl 24333
law 24765
subst 24764 208 246 12031 24766
subst 24704 24757 24705 24762 24767
subst 24704 24705 24522 24756 24768
refl 24701
law 24770
subst 24703 24333 24522 24769 24771
* 1 24336
= 24337 24773
refl 24334
law 24775
subst 24774 208 246 12031 24776
subst 24519 24701 24523 24772 24777
subst 24519 24523 24331 24700 24778
refl 24335
law 24780
subst 24518 24334 24331 24779 24781
subst 24340 24500 24341 24517 24782
subst 24340 24341 24332 24499 24783
subst 24339 24335 24332 24784 24781
+ 51 24520
* 2860 24786
+ 51 2862
+ 51 24524
* 24788 24789
= 24790 1
+ 1 24529
+ 51 24792
+ 24786 24793
+ 5 24531
+ 51 24795
+ 24789 24796
= 24797 1
+ 24520 24793
+ 51 24799
+ 24524 24796
+ 51 24801
= 24802 246
= 24801 1
+ 24316 24793
+ 1 24805
+ 732 24796
+ 5 24807
= 24808 8
= 24807 1
+ 24316 24792
+ 51 24811
+ 732 24795
+ 51 24813
= 24814 246
= 24813 1
spec 24553 24529 24554
subst 24816 24547 24329 24558 24817
refl 24812
law 24819
subst 24815 24811 24329 24818 24820
spec 24389 24792 24396
subst 24810 24812 24357 24821 24822
refl 24806
law 24824
subst 24809 24805 24357 24823 24825
spec 24560 24793 24561
subst 24804 24806 24358 24826 24827
subst 24804 24358 24331 24359 24828
refl 24800
law 24830
subst 24803 24799 24331 24829 24831
+ 24789 1
+ 51 24559
= 24833 24834
spec 2866 24520 2867
spec 24835 24793 24836
subst 24798 24800 24332 24832 24837
* 51 24786
* 246 24786
+ 24839 24840
* 51 24789
* 2862 24789
+ 24842 24843
= 24844 1
+ 24786 24840
+ 24789 24843
= 24847 24833
= 24843 1
+ 1 24325
+ 24786 24850
+ 5 24342
+ 24789 24852
= 24853 1
+ 24520 24850
+ 51 24855
+ 24524 24852
+ 51 24857
= 24858 246
= 24857 1
+ 24316 24850
+ 1 24861
+ 732 24852
+ 5 24863
= 24864 8
spec 24553 24325 24554
refl 24862
law 24867
subst 24865 24861 24529 24866 24868
spec 24560 24850 24561
subst 24860 24862 24792 24869 24870
refl 24856
law 24872
subst 24859 24855 24792 24871 24873
spec 24835 24850 24836
subst 24854 24856 24793 24874 24875
* 1 24786
+ 24839 24877
* 5 24789
+ 24842 24879
= 24880 1
+ 24786 24877
+ 24789 24879
= 24883 24833
= 24879 1
+ 52 24602
+ 12521 24604
= 24887 1
+ 1 24602
+ 5 24604
= 24890 8
refl 24889
law 24892
subst 24891 24602 24325 24611 24893
+ 1 24604
= 24887 24895
refl 24886
law 24897
subst 24896 52 1 21232 24898
subst 24888 24889 24850 24894 24899
spec 21239 24520 21240
subst 24885 24886 24850 24900 24901
refl 24882
law 24903
subst 24884 24877 24850 24902 24904
+ 1 24879
= 24880 24906
= 24842 1
+ 3098 24643
+ 3098 24645
= 24910 1
+ 51 24643
+ 51 24645
= 24913 246
refl 24912
law 24915
subst 24914 24643 24520 24671 24916
= 24910 24675
refl 24909
law 24919
subst 24918 3098 51 3115 24920
subst 24911 24912 24786 24917 24921
spec 3127 24520 3133
subst 24908 24909 24786 24922 24923
refl 24878
law 24925
subst 24907 24839 24786 24924 24926
subst 24881 24882 24851 24905 24927
spec 3172 24786 11987
subst 24849 24878 24851 24928 24929
subst 24849 24851 24793 24876 24930
refl 24846
law 24932
subst 24848 24840 24793 24931 24933
+ 1 24843
= 24844 24935
refl 24841
law 24937
subst 24936 24839 24786 24924 24938
subst 24845 24846 24794 24934 24939
* 24788 1
+ 55 3170
= 24941 24942
spec 3173 246 3174
spec 24943 24786 24944
subst 24791 24841 24794 24940 24945
subst 24791 24794 24332 24838 24946
* 208 1
s 24948
* 2860 24949
* 24788 24322
= 24951 24941
= 24322 1
+ 24520 51
+ 24524 51
= 24955 1
+ 51 24316
+ 1 24957
spec 22537 24316 22539
+ 24316 51
+ 1 24960
+ 732 51
+ 5 24962
= 24963 8
= 24387 24722
spec 15 24316 2238
spec 24965 51 24966
refl 24961
law 24968
subst 24964 24960 24957 24967 24969
spec 24560 51 24561
subst 24956 24961 24958 24970 24971
subst 24956 24958 24786 24959 24972
s 24520
= 1 24955
+ 24520 0
s 24976
+ 24524 0
s 24978
= 24979 208
add0 24520
law 24981
refl 24977
law 24983
subst 24980 24976 24520 24982 24984
addS 24520 0
law 24986
subst 24956 24977 24974 24985 24987
refl 24954
law 24989
subst 24975 24954 24974 24988 24990
= 24322 208
= 24321 1
* 246 1
* 2862 5
= 24995 1
+ 55 24316
+ 590 732
= 24998 24722
refl 24997
law 25000
subst 24999 55 1 6791 25001
spec 3172 1 11987
subst 24996 24997 24520 25002 25003
= 24321 64
refl 24948
law 25006
subst 25005 208 246 12031 25007
subst 24993 24994 24520 25004 25008
refl 24949
law 25010
subst 24992 24948 24520 25009 25011
subst 24953 24974 24954 24991 25012
subst 24953 24954 24786 24973 25013
refl 24950
law 25015
subst 24952 24949 24786 25014 25016
* 1 24322
= 24323 25018
s 208
= 18471 1
+ 246 51
+ 2862 51
= 25023 1
+ 51 12011
+ 51 12014
= 25026 246
refl 25025
law 25028
subst 25027 12011 246 12013 25029
spec 2865 51 23600
subst 25024 25025 2860 25030 25031
s 246
= 1 25023
+ 246 0
s 25035
+ 2862 0
s 25037
= 25038 208
add0 246
law 25040
refl 25036
law 25042
subst 25039 25035 246 25041 25043
addS 246 0
law 25045
subst 25024 25036 25033 25044 25046
refl 25022
law 25048
subst 25034 25022 25033 25047 25049
= 18471 208
refl 25020
law 25052
subst 25051 208 246 12031 25053
subst 25021 25033 25022 25050 25054
subst 25021 25022 2860 25032 25055
* 25020 24949
refl 25057
law 25058
subst 25019 25020 2860 25056 25059
subst 24324 24950 24787 25017 25060
subst 24324 24787 24332 24947 25061
subst 24324 24332 24335 24785 25062
subst 24319 208 5 24320 25063
mp 24312 24313 25064
intro 25065
mp 24309 2238 25066
intro 25067
gen 25068
mp 211 24302 25069
intro 25070
dne 25071
intro 25072
gen 25073
mp 740 24300 25074
intro 25075
imp 720 89
all 25077
= 20143 17
imp 25079 89
all 25080
imp 25081 89
imp 25082 89
imp 969 25083
imp 25084 89
imp 25085 89
all 25086
imp 25087 89
spec 275 12147 2238
spec 25088 17 25089
imp 977 89
all 25091
imp 25092 89
spec 25091 1 2238
imp 20150 977
* 768 1
+ 25096 5
= 25097 413
imp 25098 89
all 25099
imp 25100 89
imp 25101 89
imp 17952 25102
imp 25103 89
imp 25104 17961
all 25105
= 713 897
imp 25107 89
all 25108
imp 25109 89
imp 25110 89
imp 614 25111
imp 25112 89
= 897 616
imp 25114 89
all 25115
imp 25116 89
imp 25117 89
imp 614 25118
imp 25119 89
imp 25113 25120
all 25121
all 25122
spec 724 127 2238
spec 25123 17 25124
spec 25106 5 25125
spec 25095 1 25126
mp 720 25127 2238
mp 623 25094 25128
intro 25129
mp 25093 2238 25130
intro 25131
gen 25132
mp 25078 25090 25133
intro 25134
dne 25135
gen 25136
gen 25137
gen 25138
mp 731 25076 25139
intro 25140
mp 719 2238 20289
intro 25142
dne 25143
mp 614 2238 25144
mp 717 2238 2238
intro 25146
intro 25147
mp 719 2238 25148
intro 25149
dne 25150
spec 847 1 2238
= 348 1
= 1 20302
subst 25154 713 142 2238 20312
subst 25153 713 616 20313 25155
mp 617 25152 25156
intro 25157
mp 849 2238 25158
intro 25159
gen 25160
mp 716 25151 25161
intro 25162
dne 25163
mp 620 25145 25164
intro 25165
intro 25166
gen 25167
gen 25168
gen 25169
gen 25170
mp 725 25141 25171
intro 25172
= 8 258
imp 25174 89
all 25175
imp 25176 89
imp 25177 697
imp 250 25178
all 25179
imp 25180 701
imp 25181 89
imp 25182 89
imp 250 25183
imp 25184 89
imp 25185 89
all 25186
imp 25187 89
imp 709 25188
all 25189
imp 1655 697
imp 250 25191
all 25192
imp 25193 215
imp 25194 89
imp 25195 89
imp 250 25196
imp 25197 89
imp 25198 89
all 25199
imp 25200 89
ind 709
= 59 183
imp 25203 89
all 25204
imp 25205 89
imp 1655 25206
imp 250 25207
all 25208
imp 117 89
imp 25209 25210
imp 25211 89
imp 25212 89
imp 256 25213
imp 25214 89
spec 25199 208 2238
mp 256 2238 23553
= 246 0
imp 25218 89
all 25219
imp 25220 89
spec 196 0 2238
spec 3248 1 3249
spec 3247 0 25223
mp 250 25224 2238
mp 1655 25225 2238
mp 25221 25222 25226
intro 25227
dne 25228
intro 25229
intro 25230
gen 25231
mp 25209 2238 25232
mp 117 25233 20125
intro 25234
mp 25212 25217 25235
intro 25236
mp 25215 25216 25237
intro 25238
mp 25201 25202 25239
= 8 486
imp 25241 89
all 25242
imp 25243 89
imp 25244 697
imp 250 25245
all 25246
imp 988 89
imp 25247 25248
imp 25249 89
imp 25250 89
imp 250 25251
imp 25252 89
imp 25253 89
all 25254
imp 25255 89
* 5 183
= 246 25257
imp 25258 89
all 25259
imp 25260 89
* 17 258
= 59 25262
imp 25263 89
all 25264
imp 25265 89
imp 25177 25266
imp 250 25267
all 25268
= 128 25257
imp 25270 89
all 25271
imp 25272 89
imp 25273 89
imp 25269 25274
imp 25275 89
imp 25276 89
imp 25261 25277
imp 25278 89
spec 25254 24763 2238
= 246 183
imp 25281 89
all 25282
imp 25283 89
spec 665 6 9557
mp 250 25285 2238
spec 256 5 2238
mp 25284 25286 25287
mp 25261 2238 25288
= 1 183
imp 25290 89
= 70 163
imp 25292 89
all 25293
imp 25294 89
imp 1628 25295
spec 677 5 9717
spec 25296 183 25297
imp 755 803
imp 250 25299
spec 25300 1 2238
mp 250 25301 2238
spec 680 17 10795
spec 224 183 22887
mp 25177 25304 2238
mp 25291 25305 2238
mp 262 25303 25306
mp 693 25302 25307
mp 697 25298 25308
mp 25266 2238 25309
intro 25310
= 64 25257
spec 25264 5 2238
= 5114 25262
subst 1591 1 183 2238 8902
* 1 258
= 263 25316
spec 66 183 2238
spec 25317 5 25318
subst 25314 183 1 25315 25319
mp 25312 25313 25320
intro 25321
mp 25266 2238 25322
intro 25323
mp 25291 25311 25324
intro 25325
dne 25326
intro 25327
intro 25328
gen 25329
mp 25269 2238 25330
= 8 25257
imp 25332 89
all 25333
imp 25334 89
spec 15142 1 15143
spec 8694 24763 25336
mp 136 25337 2238
spec 688 1 2238
spec 687 6 25339
mp 25284 25340 25287
mp 25335 25338 25341
mp 25273 25331 25342
intro 25343
mp 25276 25289 25344
intro 25345
mp 25279 25280 25346
intro 25347
intro 25348
mp 136 2238 2238
intro 25350
intro 25351
mp 702 2238 25352
intro 25353
dne 25354
mp 136 25349 25355
intro 25356
mp 700 2238 2238
intro 25358
intro 25359
mp 702 2238 25360
intro 25361
dne 25362
mp 700 25357 25363
intro 25364
mp 703 2238 2238
intro 25366
intro 25367
mp 705 2238 25368
intro 25369
dne 25370
mp 703 25365 25371
intro 25372
mp 705 2238 19469
intro 25374
dne 25375
mp 250 25373 25376
intro 25377
mp 706 25378 2238
mp 25256 2238 25379
intro 25380
gen 25381
mp 708 2238 25382
intro 25383
dne 25384
intro 25385
gen 25386
mp 25190 25240 25387
gen 25388
mp 711 25173 25389
intro 25390
+ 9977 1
= 25392 69
imp 25393 89
all 25394
imp 25395 89
= 25 9977
imp 25397 89
all 25398
imp 25399 89
= 128 12500
imp 25401 89
all 25402
imp 25403 89
+ 12500 1
= 25405 5
imp 25406 89
all 25407
imp 25408 89
imp 25409 136
imp 25404 25410
spec 8695 12521 8696
spec 25411 59 25412
= 5 12521
imp 530 136
spec 125 5 2238
spec 25415 12521 25416
= 1 9977
refl 12521
law 25419
subst 25418 12521 5 12634 25420
mp 25414 25417 25421
mp 25400 25413 25422
= 25405 163
imp 25424 89
all 25425
imp 25426 89
imp 250 25427
imp 8751 25428
= 162 523
imp 25430 89
all 25431
imp 25432 89
imp 123 25433
imp 8755 25434
all 25435
= 8756 127
imp 25437 89
all 25438
imp 25439 89
= 14815 163
imp 25441 89
all 25442
imp 25443 89
imp 123 25444
imp 25440 25445
all 25446
all 25447
spec 172 5 2238
spec 25448 5 25449
spec 25436 51 25450
spec 25429 1 25451
mp 10679 25452 10701
mp 250 25453 2238
mp 25396 25423 25454
intro 25455
gen 25456
gen 25457
mp 689 25391 25458
intro 25459
+ 16584 1
= 25461 12014
imp 25462 89
all 25463
imp 25464 89
= 9166 18
imp 25466 89
all 25467
imp 25468 89
imp 25469 8692
all 25470
spec 181 5 2238
spec 25471 1 25472
spec 179 51 25473
= 184 12014
imp 25475 89
all 25476
imp 25477 89
= 25461 183
imp 25479 89
all 25480
imp 25481 89
+ 16586 1
= 25483 258
imp 25484 89
all 25485
imp 25486 89
= 25483 5
imp 25488 89
all 25489
imp 25490 89
imp 3871 25491
imp 25487 25492
+ 16617 1
= 25494 17
imp 25495 89
all 25496
imp 25497 89
= 25494 5
imp 25499 89
all 25500
imp 25501 89
imp 123 25502
imp 25498 25503
all 25504
spec 140 12014 2238
spec 25505 6 25506
spec 25493 12011 25507
= 12014 6
imp 23582 25491
spec 125 12014 2238
spec 25510 6 25511
refl 6
law 25513
subst 25290 6 2862 23593 25514
subst 23582 2862 6 25515 23580
mp 25509 25512 25516
mp 25482 25508 25517
= 7 12014
imp 25519 89
all 25520
imp 25521 89
= 508 183
imp 25523 89
all 25524
imp 25525 89
imp 201 3871
imp 25526 25527
spec 3884 208 3885
spec 25528 12011 25529
mp 188 25530 2238
= 208 12011
imp 12010 201
spec 125 208 2238
spec 25533 12011 25534
subst 12015 12011 246 12013 12029
subst 12010 246 12011 25536 12031
mp 25532 25535 25537
mp 25522 25531 25538
mp 25478 25518 25539
mp 25465 25474 25540
intro 25541
gen 25542
gen 25543
mp 682 25460 25544
intro 25545
= 568 383
imp 25547 89
all 25548
imp 25549 89
* 127 64
= 25551 69
spec 25548 64 2238
* 142 10370
= 25554 1
* 302 5
* 523 17
= 25557 5114
refl 25556
law 25559
subst 25558 302 17 2238 25560
= 1 25557
spec 10558 5 10559
subst 25562 25556 25551 25563 25560
subst 25555 25556 69 25561 25564
mp 25552 25553 25565
intro 25566
mp 25550 2238 25567
intro 25568
gen 25569
mp 670 2238 25570
intro 25571
dne 25572
intro 25573
gen 25574
gen 25575
gen 25576
mp 679 25546 25577
intro 25578
+ 3098 1
= 25580 69
imp 25581 89
all 25582
imp 25583 89
= 246 3098
imp 25585 89
all 25586
imp 25587 89
= 25580 5
imp 25589 89
all 25590
imp 25591 89
imp 25592 250
imp 25588 25593
spec 3248 3098 3249
spec 25594 59 25595
= 51 3098
imp 7943 250
spec 125 51 2238
spec 25598 3098 25599
= 1 3098
refl 3098
law 25602
subst 25601 3098 51 3115 25603
mp 25597 25600 25604
mp 25588 25596 25605
= 25580 163
imp 25607 89
all 25608
imp 25609 89
imp 250 25610
imp 301 25611
= 20728 523
imp 25613 89
all 25614
imp 25615 89
imp 123 25616
imp 751 25617
all 25618
spec 20743 5 20744
spec 25619 51 25620
spec 25612 1 25621
mp 326 25622 2238
mp 250 25623 2238
mp 25584 25606 25624
intro 25625
intro 25626
gen 25627
gen 25628
mp 667 25579 25629
intro 25630
= 51 597
imp 25632 89
all 25633
imp 25634 89
imp 25635 89
imp 595 25636
imp 25637 89
= 51 616
imp 25639 89
all 25640
imp 25641 89
imp 25642 89
imp 614 25643
imp 25644 89
s 10150
+ 25646 1
= 25647 629
imp 25648 89
all 25649
imp 25650 89
+ 634 10150
= 51 25652
imp 25653 89
all 25654
imp 25655 89
imp 25656 89
imp 25651 25657
imp 25658 89
imp 25645 25659
imp 608 25660
all 25661
all 25662
imp 25638 89
imp 25663 25664
imp 25665 89
imp 25666 89
imp 25638 25667
imp 25668 89
imp 25669 89
all 25670
imp 25671 89
spec 656 51 2238
s 3098
= 589 25674
imp 25675 89
all 25676
imp 25677 89
* 1 25674
+ 25679 51
= 51 25680
imp 25681 89
all 25682
imp 25683 89
imp 25684 89
imp 25678 25685
imp 25686 89
* 183 51
s 25688
= 7 25689
imp 25690 89
all 25691
imp 25692 89
* 1 25689
+ 25694 5
= 51 25695
imp 25696 89
all 25697
imp 25698 89
imp 25699 89
imp 25693 25700
imp 25701 89
s 10149
+ 25703 1
* 627 51
s 25705
= 25704 25706
imp 25707 89
all 25708
imp 25709 89
* 1 25706
+ 25711 10149
= 51 25712
imp 25713 89
all 25714
imp 25715 89
imp 25716 89
imp 25710 25717
imp 25718 89
imp 25702 25719
imp 608 25720
all 25721
all 25722
imp 25687 89
imp 25723 25724
imp 25725 89
imp 25726 89
imp 25687 25727
imp 25728 89
spec 25670 51 2238
= 6976 25674
spec 25676 0 2238
= 1 25674
= 25674 1
= 25674 208
refl 25674
law 25736
subst 25735 3098 51 3115 25737
subst 25734 588 2829 3038 25738
subst 25733 25674 2829 25739 25737
subst 6979 2829 25674 25740 6985
mp 25731 25732 25741
intro 25742
mp 25678 2238 25743
* 0 25674
+ 25745 51
= 51 25746
spec 25682 0 2238
= 1 25746
= 25746 1
+ 0 51
spec 3 51 2238
= 25746 12011
= 25745 1
* 0 2829
spec 49 2829 2238
= 25745 48
refl 25745
law 25758
subst 25757 25674 2829 25739 25759
subst 25754 25755 0 25756 25760
refl 25746
law 25762
subst 25753 25745 0 25761 25763
subst 25750 25751 51 25752 25764
subst 25749 25746 51 25765 25763
mp 25747 25748 25766
intro 25767
mp 25684 25744 25768
intro 25769
mp 25687 2238 25770
mp 25723 2238 19549
mp 25687 25772 25770
intro 25773
mp 25726 25771 25774
intro 25775
mp 25729 25730 25776
intro 25777
mp 25672 25673 25778
intro 25779
gen 25780
mp 659 25631 25781
intro 25782
= 11023 12829
imp 25784 89
all 25785
imp 25786 89
imp 25787 89
all 25788
imp 25789 89
+ 413 2355
+ 348 1762
= 25791 25792
imp 25793 89
all 25794
imp 25795 89
imp 25796 89
all 25797
imp 25798 89
* 897 383
+ 348 25800
= 25801 12829
imp 25802 89
all 25803
imp 25804 89
spec 25797 69 2238
* 413 69
+ 142 25807
+ 127 13580
= 25808 25809
spec 25803 70 2238
= 25801 1
* 1834 5
+ 142 25813
* 1768 17
+ 348 25815
= 25816 1
+ 127 10267
* 1768 5
+ 142 25819
= 25820 1
* 1 9205
+ 25822 127
* 897 163
+ 142 25824
= 1 25825
= 25825 1
+ 127 25822
spec 9158 25822 9159
= 25825 143
= 25824 1
* 413 5114
* 897 10149
= 25833 1
* 1 1834
* 5 1768
= 25836 59
refl 25835
law 25838
subst 25837 1834 9205 11490 25839
* 9175 17
* 1110 1
* 5 2246
= 25842 25843
spec 85 413 10546
spec 25844 17 25845
* 416 17
* 1772 127
= 25848 1310
spec 11488 1 11489
refl 25847
law 25851
subst 25849 416 9175 25850 25852
= 1 25848
spec 11513 1 11514
spec 13584 17 25855
subst 25854 25847 25832 25856 25852
subst 25834 25847 25841 25853 25857
subst 25834 25841 25835 25846 25858
subst 25834 25835 25822 25840 25859
= 25824 2246
refl 13580
law 25862
subst 25861 70 5114 10066 25863
subst 25831 25832 25822 25860 25864
refl 25809
law 25866
subst 25830 13580 25822 25865 25867
subst 25827 25828 25823 25829 25868
subst 25826 25809 25823 25869 25867
= 25820 143
= 25819 1
* 17850 5
= 25873 1
* 17 9175
* 127 1110
= 25876 1
* 5114 413
spec 10575 413 10576
* 70 413
* 163 897
= 25881 11487
refl 25880
law 25883
subst 25882 70 5114 10066 25884
= 1 25881
spec 10443 413 10586
subst 25886 25880 25875 25887 25884
subst 25877 25880 25878 25885 25888
subst 25877 25878 25822 25879 25889
* 127 1772
= 25891 302
refl 13568
law 25893
subst 25892 416 9175 25850 25894
* 17850 1
* 127 2246
= 25896 25897
spec 10584 413 10585
spec 25898 1 25899
subst 25874 13568 25875 25895 25900
subst 25874 25875 25822 25890 25901
= 25819 64
refl 10267
law 25904
subst 25903 1834 9205 11490 25905
subst 25872 13567 25822 25902 25906
refl 25818
law 25908
subst 25871 10267 25822 25907 25909
subst 25821 25828 25823 25829 25910
subst 25821 25823 25809 25870 25911
+ 142 64
= 8983 25913
= 1 1768
refl 1834
law 25916
subst 25915 1834 348 2238 25917
subst 25914 348 1834 25918 9188
subst 9185 25818 25809 25912 25919
subst 9212 352 25809 25920 2238
+ 348 5114
= 25816 25922
refl 25814
law 25924
subst 25923 1834 348 2238 25925
subst 25817 350 25809 25921 25926
+ 11480 142
= 1 25816
+ 142 11480
spec 9215 11480 9216
= 25816 8756
= 25815 1
* 9205 5
* 17850 17
= 25935 1
* 17 1189
* 127 11495
= 25938 1
* 10370 413
spec 23123 413 23124
* 69 413
* 383 897
= 25943 11487
refl 25942
law 25945
subst 25944 69 10370 23251 25946
= 1 25943
spec 23391 413 23392
subst 25948 25942 25937 25949 25946
subst 25939 25942 25940 25947 25950
subst 25939 25940 11480 25941 25951
* 17 414
* 127 4828
= 25954 302
refl 25953
law 25956
subst 25955 414 1189 11502 25957
spec 25898 5 25899
subst 25936 25953 25937 25958 25959
subst 25936 25937 11480 25952 25960
= 25815 5114
refl 25813
law 25963
subst 25962 1834 9205 11490 25964
subst 25933 25934 11480 25961 25965
subst 25932 25813 11480 25966 25925
subst 25817 25930 25928 25931 25967
subst 25929 25814 25928 25968 25925
= 25801 8756
= 25800 1
= 25800 2246
refl 25807
law 25973
subst 25972 69 10370 23251 25974
subst 25971 11329 11480 11520 25975
refl 25808
law 25977
subst 25970 25807 11480 25976 25978
subst 25812 25930 25928 25931 25979
subst 25812 25928 25814 25969 25980
subst 25812 25814 25809 25927 25981
mp 25810 25811 25982
intro 25983
mp 25805 25806 25984
intro 25985
mp 25799 2238 25986
intro 25987
gen 25988
mp 355 2238 25989
intro 25990
dne 25991
mp 25790 2238 25992
intro 25993
gen 25994
mp 358 2238 25995
intro 25996
dne 25997
mp 8990 2238 25998
intro 25999
gen 26000
mp 571 2238 26001
intro 26002
dne 26003
intro 26004
intro 26005
gen 26006
gen 26007
gen 26008
gen 26009
mp 587 25783 26010
intro 26011
imp 295 206
= 15121 142
imp 26014 89
imp 455 26015
imp 26016 89
imp 26017 89
all 26018
imp 26019 89
imp 301 26020
imp 26021 89
imp 26013 26022
imp 26023 89
imp 26024 89
all 26025
= 281 348
imp 26027 89
imp 280 26028
imp 26029 89
imp 26030 89
all 26031
imp 26032 89
imp 326 26033
imp 26034 89
imp 473 26035
imp 26036 89
imp 26037 89
all 26038
imp 26039 89
spec 481 17 2238
spec 26040 5 26041
+ 348 568
= 573 26043
imp 26044 89
all 26045
imp 26046 89
imp 26047 89
all 26048
imp 26049 89
spec 26048 1 2238
+ 127 8489
= 8491 26052
spec 558 0 2238
= 555 1
+ 163 17
= 26056 1
+ 142 12512
= 1 26058
= 26058 1
= 26058 143
refl 26052
law 26062
subst 26061 8489 0 12620 26063
subst 26060 8898 127 22094 26064
subst 26059 26052 127 26065 26063
imp 295 5138
+ 302 17
= 26068 142
imp 26069 89
all 26070
imp 26071 89
imp 26072 89
imp 1092 26073
imp 26074 89
imp 301 26075
imp 26076 89
imp 26067 26077
imp 26078 89
imp 1865 320
= 162 348
imp 26081 89
imp 522 26082
imp 26083 89
imp 26084 89
all 26085
imp 26086 89
imp 751 26087
imp 26088 89
imp 26080 26089
imp 26090 89
imp 1865 5288
= 12662 348
imp 26093 89
all 26094
imp 26095 89
imp 26096 89
imp 455 26097
imp 26098 89
imp 751 26099
imp 26100 89
imp 26092 26101
imp 26102 89
imp 26103 26014
imp 26091 26104
imp 10312 320
= 14815 413
imp 26107 89
imp 2244 26108
imp 26109 89
imp 26110 89
all 26111
imp 26112 89
imp 2067 26113
imp 26114 89
imp 26106 26115
imp 26116 89
imp 10312 5302
= 11068 413
imp 26119 89
all 26120
imp 26121 89
imp 26122 89
imp 522 26123
imp 26124 89
imp 2067 26125
imp 26126 89
imp 26118 26127
imp 26128 89
imp 26129 525
imp 26117 26130
all 26131
= 456 897
imp 26133 89
imp 455 26134
imp 26135 89
imp 26136 89
all 26137
imp 26138 89
imp 301 26139
imp 26140 89
imp 451 26141
imp 26142 89
imp 295 20066
= 303 897
imp 26145 89
all 26146
imp 26147 89
imp 26148 89
imp 280 26149
imp 26150 89
imp 301 26151
imp 26152 89
imp 26144 26153
imp 26154 89
= 281 413
imp 26155 26156
imp 26143 26157
all 26158
all 26159
spec 553 127 2238
spec 26160 17 26161
spec 26132 1 26162
spec 26105 5 26163
mp 26024 26164 2238
mp 26079 26165 2238
subst 26057 127 26052 26066 26166
+ 5114 5
= 1 26056
= 26056 42
refl 331
law 26171
subst 26170 70 5114 10066 26172
subst 26169 331 26168 26173 26172
+ 5 5114
spec 8547 5114 12195
= 555 25
refl 8491
law 26178
subst 26177 70 5114 10066 26179
subst 26055 26175 26168 26176 26180
subst 26055 26168 331 26174 26181
subst 26055 331 26052 26167 26182
mp 26053 26054 26183
intro 26184
mp 560 26051 26185
intro 26186
mp 26050 2238 26187
intro 26188
gen 26189
mp 26026 26042 26190
intro 26191
dne 26192
intro 26193
gen 26194
gen 26195
gen 26196
mp 567 26012 26197
intro 26198
imp 1865 295
+ 513 1
= 26201 348
imp 26202 89
imp 522 26203
imp 26204 89
imp 26205 89
all 26206
imp 26207 89
imp 751 26208
imp 26209 89
imp 26200 26210
imp 26211 89
imp 26103 460
imp 26212 26213
imp 751 26214
imp 26129 528
imp 26117 26216
imp 2067 26217
all 26218
imp 26156 89
imp 280 26220
imp 26221 89
imp 26155 26222
imp 26143 26223
imp 301 26224
all 26225
all 26226
spec 547 127 2238
spec 26227 17 26228
spec 26219 5 26229
spec 26215 1 26230
mp 301 26231 10820
mp 467 26232 2238
mp 314 26233 2238
mp 282 2238 2238
intro 26235
intro 26236
mp 284 26234 26237
intro 26238
dne 26239
mp 282 2238 26240
intro 26241
= 828 1
mp 297 2238 2238
intro 26244
intro 26245
mp 313 2238 26246
intro 26247
dne 26248
mp 295 26249 2238
spec 3 1 2238
= 828 13
= 383 1
spec 49 5 2238
= 383 5114
refl 69
law 26256
subst 26255 17 0 2238 26257
subst 26253 8078 0 26254 26258
refl 281
law 26260
subst 26252 69 0 26259 26261
subst 26243 2 1 26251 26262
subst 26243 1 127 26250 26263
mp 282 2238 26264
intro 26265
mp 1913 26242 26266
intro 26267
dne 26268
intro 26269
intro 26270
gen 26271
gen 26272
gen 26273
gen 26274
mp 554 26199 26275
intro 26276
mp 464 2238 2238
intro 26278
intro 26279
mp 466 2238 26280
intro 26281
dne 26282
mp 301 26283 2238
= 828 142
imp 26285 89
imp 1871 26286
imp 26287 89
= 1872 348
imp 26289 89
all 26290
imp 26291 89
imp 26292 89
imp 1871 26293
imp 26294 89
imp 512 26290
imp 26296 89
+ 5166 1
= 26298 413
imp 26299 89
imp 2244 26300
imp 26301 89
imp 1866 89
imp 8891 26303
+ 513 5
= 26305 348
imp 26306 89
imp 890 26307
imp 26308 89
+ 5166 17
= 26310 413
imp 26311 89
imp 12809 26312
imp 26313 89
= 14782 413
imp 26315 89
imp 2244 26316
imp 26317 89
= 142 5
imp 26319 531
imp 26320 89
imp 26318 26321
imp 26314 26322
= 487 897
imp 26324 89
all 26325
imp 26326 89
+ 5184 127
= 26328 897
imp 26329 89
imp 26327 26330
imp 26331 89
+ 414 1
= 26333 897
imp 26334 89
imp 2354 26335
imp 26336 89
imp 20340 8892
imp 26338 89
imp 26337 26339
imp 26332 26340
all 26341
+ 4591 17
= 26343 1042
imp 26344 89
imp 3822 26345
imp 26346 89
+ 1772 1
= 26348 1042
imp 26349 89
imp 2461 26350
imp 26351 89
= 413 5
imp 26353 531
imp 26354 89
imp 26352 26355
imp 26347 26356
all 26357
all 26358
= 11761 1075
imp 26360 89
imp 18233 26361
imp 26362 89
+ 2355 1
= 26364 1075
imp 26365 89
imp 2625 26366
imp 26367 89
imp 26368 533
imp 26363 26369
all 26370
all 26371
all 26372
= 514 2305
imp 26374 89
imp 512 26375
imp 26376 89
= 524 2305
imp 26378 89
imp 522 26379
imp 26380 89
imp 26381 533
imp 26377 26382
all 26383
all 26384
all 26385
all 26386
spec 540 348 2238
spec 26387 142 26388
spec 26373 127 26389
spec 26359 5 26390
spec 26342 1 26391
spec 26323 17 26392
mp 26309 26393 2238
mp 26297 26394 2238
mp 1866 2238 2238
intro 26396
intro 26397
mp 26304 26395 26398
intro 26399
dne 26400
subst 26302 5 17 26401 2238
intro 26402
mp 512 2238 2238
mp 26289 26404 2238
intro 26405
mp 26297 26403 26406
mp 518 2238 26407
intro 26408
gen 26409
mp 26291 2238 26410
intro 26411
dne 26412
intro 26413
mp 26292 2238 2238
intro 26415
intro 26416
mp 26294 2238 26417
intro 26418
dne 26419
mp 26292 26414 26420
intro 26421
mp 1871 2238 2238
intro 26423
intro 26424
mp 26294 2238 26425
intro 26426
dne 26427
mp 1871 26422 26428
intro 26429
imp 1865 10869
imp 751 26295
imp 26432 89
imp 26431 26433
mp 26432 2238 2238
intro 26435
intro 26436
mp 26434 2238 26437
intro 26438
dne 26439
mp 751 26440 2238
mp 26295 26430 26441
intro 26442
mp 457 2238 2238
intro 26444
intro 26445
mp 459 2238 26446
intro 26447
dne 26448
mp 457 26443 26449
intro 26450
mp 459 2238 13316
intro 26452
dne 26453
mp 455 26451 26454
intro 26455
mp 460 26456 2238
mp 26288 2238 26457
intro 26458
gen 26459
mp 462 26284 26460
intro 26461
dne 26462
intro 26463
intro 26464
intro 26465
gen 26466
gen 26467
gen 26468
gen 26469
mp 548 26277 26470
intro 26471
= 348 208
imp 26473 89
all 26474
spec 251 142 2238
imp 3881 250
imp 20717 26477
spec 3248 183 3249
spec 26478 142 26479
imp 112 256
spec 190 0 2238
spec 26481 17 26482
mp 10813 26483 10815
mp 20713 26480 26484
intro 26404
intro 26486
mp 517 2238 26487
intro 26488
dne 26489
mp 512 26485 26490
mp 2067 26476 26491
= 142 17
imp 529 89
imp 26493 26494
imp 26495 89
= 487 6
imp 26497 89
all 26498
imp 26499 89
* 208 142
+ 26501 127
= 26502 413
imp 26503 89
imp 26500 26504
imp 26505 89
* 208 17
+ 26507 5
= 26508 413
imp 26509 89
imp 188 26510
imp 26511 89
imp 19201 25153
imp 12813 26513
spec 229 142 2238
spec 26514 17 26515
+ 22661 17
= 26517 897
+ 58 142
= 26519 897
imp 26520 755
imp 26518 26521
imp 25526 26522
= 487 258
imp 26524 89
all 26525
imp 26526 89
+ 23811 127
= 26528 1042
+ 24303 348
= 26530 1042
imp 26531 219
imp 26529 26532
imp 26527 26533
all 26534
= 3985 486
imp 26536 89
all 26537
imp 26538 89
+ 15892 142
= 26540 1075
= 940 1075
imp 26542 219
imp 26541 26543
imp 26539 26544
all 26545
all 26546
= 494 2261
= 497 2261
imp 26549 219
imp 26548 26550
imp 492 26551
all 26552
all 26553
all 26554
all 26555
spec 506 413 2238
spec 26556 1 26557
spec 20417 5 26558
spec 26547 127 26559
spec 26535 17 26560
spec 26523 142 26561
mp 188 26562 2238
mp 26509 26563 2238
mp 26503 26564 2238
mp 25440 26516 26565
= 3985 183
imp 26567 89
all 26568
imp 26569 89
+ 20559 142
= 26571 897
+ 58 17
= 26573 897
imp 26574 19201
imp 26572 26575
imp 26570 26576
= 3959 258
imp 26578 89
all 26579
imp 26580 89
+ 23811 348
= 26582 1042
+ 24303 127
= 26584 1042
imp 26585 219
imp 26583 26586
imp 26581 26587
all 26588
= 4607 486
imp 26590 89
all 26591
imp 26592 89
+ 15892 413
= 26594 1075
imp 26595 26543
imp 26593 26596
all 26597
all 26598
spec 20417 127 26558
spec 26599 5 26600
spec 26589 142 26601
spec 26577 17 26602
mp 26500 26603 2238
mp 26503 26604 2238
mp 26509 26605 2238
mp 20665 26566 26606
mp 26493 2238 26607
+ 26501 5
= 26502 26609
= 9157 42
imp 26611 26493
spec 20342 5 20343
spec 26612 26501 26613
= 26571 1
= 26517 26573
subst 5302 142 17 26607 20305
refl 26508
law 26618
subst 26616 17 142 26617 26619
= 1 26517
subst 26621 26508 413 2238 26619
subst 18558 26508 26609 26620 26622
subst 26615 413 26609 26623 2238
mp 26610 26614 26624
mp 529 26608 26625
intro 26626
intro 26627
mp 26509 2238 2238
intro 26629
intro 26630
mp 26511 2238 26631
intro 26632
dne 26633
mp 26509 26628 26634
intro 26635
mp 188 2238 2238
intro 26637
intro 26638
mp 26511 2238 26639
intro 26640
dne 26641
mp 188 26636 26642
intro 26643
+ 1310 17
= 26645 897
imp 26646 89
imp 3871 26647
imp 26648 89
subst 26649 348 208 2238 2238
mp 26512 26644 26650
intro 26651
mp 26503 2238 2238
intro 26653
intro 26654
mp 26505 2238 26655
intro 26656
dne 26657
mp 26503 26652 26658
intro 26659
mp 26500 2238 2238
intro 26661
intro 26662
mp 26505 2238 26663
intro 26664
dne 26665
mp 26500 26660 26666
intro 26667
= 3985 5
imp 26669 89
all 26670
imp 26671 89
+ 8297 142
= 26673 897
imp 26674 89
imp 26672 26675
imp 26676 89
subst 26677 348 208 2238 2238
mp 26506 26668 26678
mp 26496 2238 26679
intro 26680
gen 26681
mp 26475 26492 26682
intro 26683
dne 26684
intro 26685
intro 26686
gen 26687
gen 26688
gen 26689
gen 26690
gen 26691
gen 26692
mp 541 26472 26693
intro 26694
s 20346
+ 26696 1
= 26697 20346
imp 26698 89
all 26699
imp 26700 89
spec 196 494 2238
+ 20361 1
= 26703 20346
imp 26704 89
all 26705
imp 26706 89
= 26697 20361
imp 26708 89
all 26709
imp 26710 89
+ 17577 348
s 26712
+ 26713 1
* 1141 17
+ 26715 142
= 26714 26716
imp 26717 89
all 26718
imp 26719 89
+ 26716 1
= 26721 5
imp 26722 89
all 26723
imp 26724 89
= 26714 5
imp 26726 89
all 26727
imp 26728 89
imp 26725 26729
imp 26720 26730
* 4606 142
+ 26732 413
s 26733
+ 26734 1
= 26735 17
imp 26736 89
all 26737
imp 26738 89
= 26735 5
imp 26740 89
all 26741
imp 26742 89
imp 123 26743
imp 26739 26744
all 26745
s 494
spec 140 26747 2238
spec 26746 497 26748
spec 26731 494 26749
+ 17230 488
+ 26751 1
= 26752 20361
imp 26753 89
all 26754
imp 26755 89
= 26697 26751
imp 26757 89
all 26758
imp 26759 89
+ 17577 1141
= 26714 26761
imp 26762 89
all 26763
imp 26764 89
+ 26761 1
= 26766 5
imp 26767 89
all 26768
imp 26769 89
imp 26770 26729
imp 26765 26771
+ 493 486
spec 26746 26773 26748
spec 26772 497 26774
+ 17230 486
+ 26776 1
= 26777 26751
imp 26778 89
all 26779
imp 26780 89
= 26697 26776
imp 26782 89
all 26783
imp 26784 89
+ 17577 488
= 26714 26786
imp 26787 89
all 26788
imp 26789 89
+ 26786 1
= 26791 5
imp 26792 89
all 26793
imp 26794 89
imp 26795 26729
imp 26790 26796
+ 493 258
spec 26746 26798 26748
spec 26797 26773 26799
= 26747 26798
= 26696 1
imp 26802 26729
spec 125 26747 2238
spec 26803 26798 26804
= 1 26776
addS 493 127
law 26807
refl 26798
law 26809
subst 26806 26798 26747 26808 26810
mp 26801 26805 26811
mp 26785 26800 26812
+ 17230 1
= 26814 17230
imp 26815 89
all 26816
imp 26817 89
+ 17577 1
= 26819 17577
imp 26820 89
all 26821
imp 26822 89
+ 17577 5
= 26791 26824
imp 26825 89
all 26826
imp 26827 89
imp 26672 26828
imp 26823 26829
+ 26732 1
= 26831 26732
imp 26832 89
all 26833
imp 26834 89
+ 26732 17
+ 26836 1
+ 26732 5
= 26837 26838
imp 26839 89
all 26840
imp 26841 89
imp 123 26842
imp 26835 26843
all 26844
+ 18631 1
= 26846 127
imp 26847 89
all 26848
imp 26849 89
+ 18631 17
+ 26851 1
= 26852 150
imp 26853 89
all 26854
imp 26855 89
imp 123 26856
imp 26850 26857
all 26858
all 26859
spec 159 493 2238
spec 26860 493 26861
spec 26845 258 26862
spec 26830 486 26863
spec 107 493 2238
mp 26818 26864 26865
mp 492 26866 2238
mp 26781 26813 26867
mp 26760 26775 26868
+ 1283 1
= 26870 20361
imp 26871 89
all 26872
imp 26873 89
= 26752 1283
imp 26875 89
all 26876
imp 26877 89
= 26766 26715
imp 26879 89
all 26880
imp 26881 89
+ 26715 1
= 26883 5
imp 26884 89
all 26885
imp 26886 89
imp 26887 26770
imp 26882 26888
+ 26732 4606
+ 26890 1
= 26891 17
imp 26892 89
all 26893
imp 26894 89
= 26891 5
imp 26896 89
all 26897
imp 26898 89
imp 123 26899
imp 26895 26900
all 26901
spec 140 26773 2238
spec 26902 496 26903
spec 26889 497 26904
* 488 183
+ 26906 1
= 26907 1283
imp 26908 89
all 26909
imp 26910 89
= 26752 26906
imp 26912 89
all 26913
imp 26914 89
* 1141 258
= 26766 26916
imp 26917 89
all 26918
imp 26919 89
+ 26916 1
= 26921 5
imp 26922 89
all 26923
imp 26924 89
imp 26925 26770
imp 26920 26926
* 486 6
spec 26902 26928 26903
spec 26927 496 26929
= 26773 26928
= 26751 1
imp 26932 26770
spec 125 26773 2238
spec 26933 26928 26934
= 1 26906
mulS 486 5
law 26937
refl 26928
law 26939
subst 26936 26928 26773 26938 26940
mp 26931 26935 26941
mp 26915 26930 26942
= 26921 1435
imp 26944 89
all 26945
imp 26946 89
imp 3871 26947
imp 17576 26948
= 4607 4606
imp 26950 89
all 26951
imp 26952 89
* 4606 17
+ 26954 1
= 26955 9347
imp 26956 89
all 26957
imp 26958 89
imp 123 26959
imp 26953 26960
all 26961
= 3309 127
imp 26963 89
all 26964
imp 26965 89
* 3308 17
+ 26967 1
= 26968 163
imp 26969 89
all 26970
imp 26971 89
imp 123 26972
imp 26966 26973
all 26974
all 26975
spec 172 486 2238
spec 26976 486 26977
spec 26962 6 26978
spec 26949 1 26979
mp 17572 26980 17610
mp 201 26981 2238
mp 26911 26943 26982
mp 26878 26905 26983
= 497 497
spec 26872 17 2238
mp 26985 26986 20475
intro 26987
mp 26874 26984 26988
mp 26756 26869 26989
mp 26711 26750 26990
= 497 494
= 20361 1
imp 26993 26725
spec 125 497 2238
spec 26994 494 26995
= 1 20346
refl 494
law 26998
subst 26997 494 348 2238 26999
subst 26993 348 494 27000 2238
mp 26992 26996 27001
mp 26707 26991 27002
mp 26701 26702 27003
intro 27004
imp 219 89
spec 484 1 2238
spec 483 5 27007
mp 27006 27008 2238
mp 201 27005 27009
intro 27010
dne 27011
intro 27012
intro 27013
intro 27014
gen 27015
gen 27016
gen 27017
gen 27018
gen 27019
gen 27020
mp 507 26695 27021
intro 27022
spec 224 5 22887
mp 219 27024 14894
spec 25415 1 25416
subst 1591 1 5 2238 8902
mp 119 27026 27027
mp 123 2238 27028
intro 27029
mp 1592 27025 27030
intro 27031
gen 27032
gen 27033
mp 485 27023 27034
intro 27035
= 281 142
imp 27037 89
imp 280 27038
imp 27039 89
imp 27040 89
all 27041
imp 27042 89
imp 27043 89
all 27044
imp 27045 89
imp 250 27046
spec 293 5 2238
spec 27047 1 27048
mp 250 27049 15158
imp 26026 89
imp 1865 206
imp 528 89
all 27053
imp 27054 89
imp 751 27055
imp 27056 89
imp 27052 27057
imp 27058 89
imp 27059 89
all 27060
imp 27061 89
spec 27060 5 2238
imp 460 26212
imp 528 26117
all 27065
imp 26222 26143
all 27067
all 27068
spec 471 127 2238
spec 27069 17 27070
spec 27066 5 27071
spec 27064 1 27072
mp 285 27073 2238
mp 467 27063 27074
intro 27075
mp 27062 2238 27076
intro 27077
gen 27078
mp 287 2238 27079
intro 27080
dne 27081
mp 27051 2238 27082
intro 27083
gen 27084
mp 290 27050 27085
intro 27086
dne 27087
mp 480 2238 27088
intro 27089
= 0 0
imp 206 27091
+ 8497 1
= 27093 17
imp 27094 89
imp 330 27095
imp 27096 89
imp 27097 89
all 27098
imp 27099 89
imp 250 27100
imp 27101 89
imp 27092 27102
imp 27103 89
spec 478 0 2238
intro 8015
mp 27092 2238 27106
mp 250 9519 2238
mp 6581 27108 8903
intro 27109
dne 27110
intro 27111
mp 27101 27107 27112
intro 27113
mp 27104 27105 27114
intro 27115
mp 480 2238 27116
intro 27117
mp 207 27090 27118
intro 27119
dne 27120
gen 27121
gen 27122
mp 482 27036 27123
intro 27124
spec 6583 17 6584
imp 201 250
imp 25284 27127
spec 3248 208 3249
spec 27128 17 27129
spec 26481 1 26482
mp 112 27131 15009
mp 256 27130 27132
mp 284 2238 10824
intro 27134
dne 27135
mp 280 27133 27136
mp 301 27126 27137
mp 10808 27138 13351
intro 27139
dne 27140
intro 27141
mp 451 2238 27142
spec 461 1 2238
mp 285 27144 2238
intro 27145
intro 27146
mp 464 27143 27147
intro 27148
intro 27149
gen 27150
gen 27151
gen 27152
gen 27153
mp 472 27125 27154
intro 27155
+ 513 414
= 27157 436
imp 27158 89
all 27159
imp 27160 89
imp 27161 89
all 27162
imp 27163 89
+ 513 416
= 435 27165
imp 27166 89
all 27167
imp 27168 89
imp 27169 89
all 27170
imp 27171 89
+ 13088 1772
+ 5166 2246
= 27173 27174
imp 27175 89
all 27176
imp 27177 89
imp 27178 89
all 27179
imp 27180 89
+ 5166 1772
= 27182 5389
imp 27183 89
all 27184
imp 27185 89
imp 27186 89
all 27187
imp 27188 89
= 27173 5389
imp 27190 89
all 27191
imp 27192 89
imp 27193 89
all 27194
imp 27195 89
imp 27189 27196
imp 27181 27197
+ 11468 2355
= 27199 11043
imp 27200 89
all 27201
imp 27202 89
imp 27203 89
all 27204
imp 27205 89
= 27199 5404
imp 27207 89
all 27208
imp 27209 89
imp 27210 89
all 27211
imp 27212 89
imp 5411 27213
imp 27206 27214
all 27215
= 11390 11311
imp 27217 89
all 27218
imp 27219 89
imp 27220 89
all 27221
imp 27222 89
imp 11318 27223
imp 11397 27224
all 27225
all 27226
spec 380 142 2238
spec 27227 163 27228
spec 27216 69 27229
spec 27198 70 27230
+ 1834 1772
+ 1792 2246
= 27232 27233
imp 27234 89
all 27235
imp 27236 89
imp 27237 89
all 27238
imp 27239 89
imp 9282 27240
+ 4828 2355
+ 383 1762
= 27242 27243
imp 27244 89
all 27245
imp 27246 89
imp 27247 89
all 27248
imp 27249 89
imp 12854 27250
all 27251
= 2583 11571
imp 27253 89
all 27254
imp 27255 89
imp 27256 89
all 27257
imp 27258 89
imp 11397 27259
all 27260
all 27261
spec 395 142 2238
spec 27262 127 27263
spec 27252 17 27264
spec 27241 5 27265
mp 424 27266 2238
mp 27172 27231 27267
+ 397 1772
+ 399 2246
= 27269 27270
imp 27271 89
all 27272
imp 27273 89
imp 27274 89
all 27275
imp 27276 89
imp 9010 27277
+ 348 2355
= 27279 11043
imp 27280 89
all 27281
imp 27282 89
imp 27283 89
all 27284
imp 27285 89
+ 1940 2355
+ 399 1762
= 27287 27288
imp 27289 89
all 27290
imp 27291 89
imp 27292 89
all 27293
imp 27294 89
imp 27286 27295
all 27296
all 11408
spec 411 142 2238
spec 27298 5 27299
spec 27297 1 27300
spec 27278 17 27301
mp 433 27302 2238
mp 27164 27268 27303
intro 27304
intro 27305
gen 27306
gen 27307
gen 27308
gen 27309
gen 27310
mp 450 27156 27311
intro 27312
+ 1149 414
+ 2045 416
= 27314 27315
imp 27316 89
all 27317
imp 27318 89
imp 27319 89
all 27320
imp 27321 89
+ 10117 1772
+ 9592 2246
= 27323 27324
imp 27325 89
all 27326
imp 27327 89
imp 27328 89
all 27329
imp 27330 89
* 413 383
+ 1149 27332
= 27333 27315
imp 27334 89
all 27335
imp 27336 89
spec 27329 69 2238
+ 397 10634
+ 399 10644
= 27339 27340
spec 27335 70 2238
= 27333 1
* 17 350
* 127 9126
= 27345 1
* 17 352
* 127 8983
= 27348 1
* 1 1940
+ 27350 399
* 413 163
+ 2045 27352
= 1 27353
= 27353 1
+ 399 27350
spec 21821 27350 21822
= 27353 21819
= 27352 1
* 348 5114
* 413 10149
= 27361 1
* 1 1792
* 5 1791
= 27364 59
spec 9176 17 9177
refl 27363
law 27367
subst 27365 1792 1940 27366 27368
* 8297 17
* 1189 1
* 5 416
= 27371 27372
spec 85 348 10546
spec 27373 17 27374
* 351 17
* 414 127
= 27377 1310
refl 27376
law 27379
subst 27378 351 8297 9178 27380
= 1 27377
spec 13585 1 13586
spec 10648 17 27383
subst 27382 27376 27360 27384 27380
subst 27362 27376 27370 27381 27385
subst 27362 27370 27363 27375 27386
subst 27362 27363 27350 27369 27387
= 27352 416
refl 10644
law 27390
subst 27389 70 5114 10066 27391
subst 27359 27360 27350 27388 27392
refl 27340
law 27394
subst 27358 10644 27350 27393 27395
subst 27355 27356 27351 27357 27396
subst 27354 27340 27351 27397 27395
* 17 9139
* 127 21486
= 27400 1
* 17 8297
+ 27402 399
* 127 1189
+ 27404 2045
= 27405 21820
= 27404 1
* 5114 348
spec 10575 348 10576
* 70 348
* 163 413
= 27411 9175
refl 27410
law 27413
subst 27412 70 5114 10066 27414
= 1 27411
spec 10443 348 10586
subst 27416 27410 27402 27417 27414
subst 27407 27410 27408 27415 27418
subst 27407 27408 27350 27409 27419
refl 27403
law 27421
subst 27406 27402 27350 27420 27422
* 127 9141
+ 27404 302
= 27424 27425
spec 21950 8297 21951
spec 27426 127 27427
subst 27401 27403 27351 27423 27428
= 27348 302
refl 27347
law 27431
subst 27430 352 9139 9190 27432
subst 27349 27399 27351 27429 27433
subst 27349 27351 27340 27398 27434
= 27345 302
refl 27344
law 27437
subst 27436 350 352 2238 27438
subst 27346 27347 27340 27435 27439
* 5 1940
+ 27441 397
= 1 27345
* 17 9203
+ 9205 348
* 127 27445
= 27446 1
* 17 624
+ 27448 397
* 127 9205
+ 27450 1149
= 27451 13651
= 27450 1
* 10370 348
spec 23123 348 23124
* 69 348
* 383 413
= 27457 9175
refl 27456
law 27459
subst 27458 69 10370 23251 27460
= 1 27457
spec 23391 348 23392
subst 27462 27456 27448 27463 27460
subst 27453 27456 27454 27461 27464
subst 27453 27454 27441 27455 27465
refl 27449
law 27467
subst 27452 27448 27441 27466 27468
* 127 9206
+ 27450 302
= 27470 27471
spec 21950 624 21951
spec 27472 142 27473
subst 27447 27449 27442 27469 27474
subst 27436 350 9203 9223 27438
subst 27346 27444 27442 27475 27476
subst 27443 27344 27442 27477 27438
+ 397 27441
= 23998 13651
spec 15 397 2238
spec 27480 27441 27481
= 27333 23998
= 27332 1
* 348 10370
* 413 399
= 27486 1
* 5 1792
* 17 1791
= 27489 70
refl 27488
law 27491
subst 27490 1792 1940 27366 27492
* 624 17
spec 13569 17 13570
* 349 17
* 1834 127
= 27497 1310
refl 27496
law 27499
subst 27498 349 624 9219 27500
= 1 27497
spec 13581 17 13587
subst 27502 27496 27485 27503 27500
subst 27487 27496 27494 27501 27504
subst 27487 27494 27488 27495 27505
subst 27487 27488 27441 27493 27506
= 27332 416
refl 10634
law 27509
subst 27508 69 10370 23251 27510
subst 27484 27485 27441 27507 27511
refl 27339
law 27513
subst 27483 10634 27441 27512 27514
subst 27343 27479 27442 27482 27515
subst 27343 27442 27344 27478 27516
subst 27343 27344 27340 27440 27517
mp 27341 27342 27518
intro 27519
mp 27337 27338 27520
intro 27521
mp 27331 2238 27522
intro 27523
gen 27524
mp 355 2238 27525
intro 27526
dne 27527
mp 27322 2238 27528
intro 27529
gen 27530
mp 358 2238 27531
intro 27532
dne 27533
intro 27534
gen 27535
gen 27536
gen 27537
gen 27538
mp 412 27313 27539
intro 27540
+ 434 27332
= 27542 27165
imp 27543 89
all 27544
imp 27545 89
spec 27179 69 2238
+ 161 10634
+ 383 10644
= 27548 27549
spec 27544 70 2238
= 27542 1
* 350 17
* 9126 127
= 27554 1
* 352 17
* 8983 127
= 27557 1
+ 513 27352
= 1 27559
= 27559 1
+ 1 27352
= 27559 27562
refl 27549
law 27564
subst 27563 383 399 10538 27565
subst 27561 27340 27356 27396 27566
subst 27561 27356 27351 27357 27567
subst 27560 27549 27351 27568 27565
* 9139 17
* 21486 127
= 27571 1
+ 27370 383
* 1189 127
+ 27574 513
= 27575 1
+ 27350 383
* 5 8330
+ 27578 513
+ 27578 1
= 27579 27580
refl 27577
law 27582
subst 27581 383 399 10538 27583
= 27575 13075
= 27574 1
subst 27586 27363 27350 27369 27375
refl 27573
law 27588
subst 27585 27370 27350 27587 27589
subst 27576 27577 27351 27584 27590
* 21486 1
+ 27371 568
= 27592 27593
* 11995 1
+ 11496 59
= 27595 27596
all 27597
spec 80 8297 2238
spec 27598 127 27599
spec 27594 17 27600
subst 27572 27573 27351 27591 27601
= 27557 1310
refl 27556
law 27604
subst 27603 352 9139 9190 27605
subst 27558 27570 27351 27602 27606
subst 27558 27351 27549 27569 27607
= 27554 1310
refl 27553
law 27610
subst 27609 350 352 2238 27611
subst 27555 27556 27549 27608 27612
= 1 27554
* 9203 17
* 27445 127
= 27616 1
+ 27494 161
* 9205 127
+ 27619 434
= 27620 1
+ 27441 161
* 17 8330
+ 27623 434
+ 27623 1
= 27624 27625
refl 27622
law 27627
subst 27626 161 397 10427 27628
= 27620 1770
= 27619 1
subst 27631 27488 27441 27493 27495
refl 27618
law 27633
subst 27630 27494 27441 27632 27634
subst 27621 27622 27442 27629 27635
* 27445 1
+ 13567 351
= 27637 27638
* 21572 1
+ 25896 59
= 27640 27641
all 27642
spec 80 624 2238
spec 27643 142 27644
spec 27639 17 27645
subst 27617 27618 27442 27636 27646
subst 27609 350 9203 9223 27611
subst 27555 27615 27442 27647 27648
subst 27614 27553 27442 27649 27611
+ 1 27332
= 27542 27651
refl 27548
law 27653
subst 27652 161 397 10427 27654
subst 27552 27339 27479 27515 27655
subst 27552 27479 27442 27482 27656
subst 27552 27442 27553 27650 27657
subst 27552 27553 27549 27613 27658
mp 27550 27551 27659
intro 27660
mp 27546 27547 27661
intro 27662
mp 27181 2238 27663
intro 27664
gen 27665
mp 355 2238 27666
intro 27667
dne 27668
mp 27172 2238 27669
intro 27670
gen 27671
mp 358 2238 27672
intro 27673
dne 27674
intro 27675
gen 27676
gen 27677
gen 27678
gen 27679
mp 396 27541 27680
intro 27681
= 12847 25792
imp 27683 89
all 27684
imp 27685 89
imp 27686 89
all 27687
imp 27688 89
+ 1042 2292
+ 413 2294
= 27690 27691
imp 27692 89
all 27693
imp 27694 89
imp 27695 89
all 27696
imp 27697 89
* 1042 148
+ 897 27699
= 27700 25792
imp 27701 89
all 27702
imp 27703 89
spec 27696 150 2238
* 897 150
+ 413 27706
* 897 25
+ 142 27708
= 27707 27709
spec 27702 25 2238
= 27700 1
+ 9295 1772
+ 897 13065
+ 27714 1760
= 27715 1
+ 348 4828
+ 27717 1772
+ 413 11529
+ 27719 1760
= 27720 1
+ 11023 4828
+ 413 1760
+ 27723 11529
= 27724 1
+ 12829 4828
+ 27279 11529
= 27727 1
+ 11495 142
+ 11487 27729
* 1042 150
+ 348 27731
= 1 27732
= 27732 1
+ 11487 11495
+ 142 27735
+ 1264 11788
+ 348 27737
= 27738 1
+ 142 11495
+ 11487 27740
+ 348 11788
+ 1264 27742
+ 1264 1
= 27743 27744
spec 9215 11495 9216
refl 27741
law 27747
subst 27745 27740 27729 27746 27748
+ 348 27744
+ 1264 8756
= 27750 27751
spec 16577 11487 16578
spec 27752 11495 27753
subst 27739 27741 27730 27749 27754
= 27732 8756
= 27731 1
* 897 42
* 1042 2125
= 27759 1
+ 2246 4828
+ 2355 11529
= 27762 1
+ 11487 4828
+ 1264 11529
= 27765 27744
refl 27764
law 27767
subst 27766 4828 11495 12001 27768
= 27762 13146
refl 27761
law 27771
subst 27770 2246 11487 12137 27772
subst 27763 27764 27735 27769 27773
* 1042 8
+ 2355 1762
= 27775 27776
spec 12386 1 12387
spec 27777 17 27778
subst 27760 27761 27735 27774 27779
= 27731 1762
refl 27708
law 27782
subst 27781 25 42 8552 27783
subst 27757 27758 27735 27780 27784
refl 27709
law 27786
subst 27756 27708 27735 27785 27787
subst 27734 27736 27730 27755 27788
subst 27733 27709 27730 27789 27787
+ 11487 142
+ 27791 11495
+ 1264 348
+ 27793 11788
= 27794 1
+ 27793 1
= 27796 27751
+ 13563 5
+ 27798 1
+ 13563 8
= 27799 27800
all 27801
spec 23 11487 2238
spec 27802 142 27803
spec 27797 11495 27804
subst 27795 27741 27730 27749 27805
+ 27791 4828
+ 27793 11529
= 27808 27796
refl 27807
law 27810
subst 27809 4828 11495 12001 27811
= 27727 13146
= 27279 1
+ 142 11487
spec 9215 11487 9216
= 27279 8756
refl 12829
law 27818
subst 27817 2246 11487 12137 27819
subst 27814 27815 27791 27816 27820
refl 27726
law 27822
subst 27813 12829 27791 27821 27823
subst 27728 27807 27792 27812 27824
subst 27728 27792 27730 27806 27825
subst 27728 27730 27709 27790 27826
= 27724 13146
refl 27722
law 27829
subst 27828 11023 12829 2238 27830
subst 27725 27726 27709 27827 27831
+ 1110 11774
= 1 27724
+ 1110 348
+ 27835 11495
+ 13932 413
+ 27837 11788
= 27838 1
+ 1110 11809
+ 13932 11811
+ 13932 1
= 27841 27842
refl 27840
law 27844
subst 27843 11809 11774 11817 27845
+ 27837 1
+ 13932 8781
= 27847 27848
+ 13939 5
+ 27850 1
+ 13939 8
= 27851 27852
all 27853
spec 23 1110 2238
spec 27854 348 27855
spec 27849 11495 27856
subst 27839 27840 27833 27846 27857
+ 27835 4828
+ 27837 11529
= 27860 27847
refl 27859
law 27862
subst 27861 4828 11495 12001 27863
= 27723 1
+ 348 1110
spec 11815 1110 11816
= 27723 8781
spec 11999 5 12000
refl 11023
law 27870
subst 27868 1772 1110 27869 27871
subst 27865 27866 27835 27867 27872
subst 27828 11023 27835 27873 27830
subst 27725 27859 27836 27864 27874
subst 27725 27836 27833 27858 27875
subst 27834 27722 27833 27876 27830
+ 11774 1110
+ 12044 13932
= 27879 1
+ 11495 27835
+ 11788 27842
+ 13932 11902
= 27882 27883
spec 11918 1110 11919
spec 27884 348 27885
+ 11495 27866
+ 413 13932
+ 11788 27888
= 27889 11902
refl 27887
law 27891
subst 27890 27866 27835 27867 27892
spec 12082 1110 12088
subst 27880 27887 27881 27893 27894
subst 27880 27881 27833 27886 27895
+ 11774 1772
+ 12044 1760
= 27898 12080
refl 27897
law 27900
subst 27899 1772 1110 27869 27901
+ 1 1760
= 27720 27903
= 27719 1
= 27719 8781
refl 27717
law 27907
subst 27906 4828 11495 12001 27908
subst 27905 11809 11774 11817 27909
refl 27718
law 27911
subst 27904 27717 11774 27910 27912
subst 27721 27897 27878 27902 27913
subst 27721 27878 27833 27896 27914
subst 27721 27833 27722 27877 27915
subst 27721 27722 27709 27832 27916
= 27715 27903
refl 27713
law 27919
subst 27918 9295 27717 2238 27920
subst 27716 27718 27709 27917 27921
+ 17850 413
+ 1110 27923
= 1 27715
+ 27923 1110
* 142 1042
+ 27927 897
+ 27928 13932
= 27929 1
+ 1110 413
+ 17850 27931
+ 27927 27842
+ 27927 1
+ 13932 27934
= 27933 27935
* 348 1075
+ 27937 8
+ 27937 1
+ 5 27939
= 27938 27940
all 27941
spec 34 17850 2238
spec 27942 1110 27943
spec 27936 413 27944
+ 413 1110
+ 17850 27946
+ 897 13932
+ 27927 27948
= 27949 27934
spec 13762 1110 13763
refl 27947
law 27952
subst 27950 27946 27931 27951 27953
+ 27928 1
+ 27927 9453
= 27955 27956
+ 27937 5
+ 27958 1
= 27959 27938
all 27960
spec 23 17850 2238
spec 27961 413 27962
spec 27957 1110 27963
subst 27930 27947 27932 27954 27964
subst 27930 27932 27924 27945 27965
+ 27923 1772
+ 27928 1760
= 27968 27955
refl 27967
law 27970
subst 27969 1772 1110 27869 27971
= 27714 1
+ 413 17850
spec 13762 17850 13763
= 27714 9453
spec 11999 127 12000
refl 9295
law 27978
subst 27976 1768 17850 27977 27979
subst 27973 27974 27923 27975 27980
subst 27918 9295 27923 27981 27920
subst 27716 27967 27926 27972 27982
subst 27716 27926 27924 27966 27983
subst 27925 27713 27924 27984 27920
+ 1110 17850
+ 413 27986
+ 13932 27927
+ 897 27988
= 27989 1
+ 1110 27974
+ 897 27927
+ 13932 27992
= 27993 27842
refl 27991
law 27995
subst 27994 27974 27923 27975 27996
+ 897 27842
+ 13932 9453
= 27998 27999
spec 13775 1110 13776
spec 28000 17850 28001
subst 27990 27991 27924 27997 28002
= 27700 9453
= 27699 1
* 897 2125
* 1042 2077
= 28007 1
+ 1772 1768
+ 1760 13065
= 28010 1
+ 1110 1768
+ 13932 13065
= 28013 27842
refl 28012
law 28015
subst 28014 1768 17850 27977 28016
+ 1 13065
= 28010 28018
refl 28009
law 28020
subst 28019 1772 1110 27869 28021
subst 28011 28012 27986 28017 28022
* 1042 25
+ 1760 1762
= 28024 28025
spec 12386 5 12387
spec 28026 127 28027
subst 28008 28009 27986 28023 28028
= 27699 1762
refl 27706
law 28031
subst 28030 150 2125 13872 28032
subst 28005 28006 27986 28029 28033
refl 27707
law 28035
subst 28004 27706 27986 28034 28036
subst 27712 27987 27924 28003 28037
subst 27712 27924 27713 27985 28038
subst 27712 27713 27709 27922 28039
mp 27710 27711 28040
intro 28041
mp 27704 27705 28042
intro 28043
mp 27698 2238 28044
intro 28045
gen 28046
mp 25786 2238 28047
intro 28048
dne 28049
mp 27689 2238 28050
intro 28051
gen 28052
mp 25789 2238 28053
intro 28054
dne 28055
mp 12836 2238 28056
intro 28057
gen 28058
mp 355 2238 28059
intro 28060
dne 28061
mp 12828 2238 28062
intro 28063
gen 28064
mp 358 2238 28065
intro 28066
dne 28067
intro 28068
intro 28069
gen 28070
gen 28071
gen 28072
gen 28073
mp 381 27682 28074
intro 28075
imp 314 89
all 28077
imp 28078 89
imp 26103 89
all 28080
imp 28081 89
spec 28080 1 2238
imp 460 26103
imp 528 26129
all 28085
imp 26222 26155
all 28087
all 28088
spec 318 127 2238
spec 28089 17 28090
spec 28086 5 28091
spec 28084 1 28092
mp 285 28093 2238
mp 314 28083 28094
intro 28095
mp 28082 2238 28096
intro 28097
gen 28098
mp 287 2238 28099
intro 28100
dne 28101
mp 28079 2238 28102
intro 28103
gen 28104
mp 290 27050 28105
intro 28106
dne 28107
mp 345 2238 28108
intro 28109
= 5 5
imp 206 28111
+ 59 17
= 28113 17
imp 28114 89
all 28115
imp 28116 89
imp 28117 89
imp 201 28118
imp 28119 89
imp 250 28120
imp 28121 89
imp 28112 28122
imp 28123 89
spec 343 5 2238
intro 5617
mp 28112 2238 28126
mp 28121 28127 27112
intro 28128
mp 28124 28125 28129
intro 28130
mp 345 2238 28131
intro 28132
mp 207 28110 28133
intro 28134
dne 28135
gen 28136
gen 28137
mp 347 28076 28138
intro 28139
mp 297 2238 27142
mp 280 2238 27136
spec 305 5 2238
mp 284 2238 26237
intro 28144
dne 28145
mp 282 28143 28146
intro 28147
mp 307 28142 28148
intro 28149
intro 28150
mp 311 28141 28151
intro 28152
intro 28153
gen 28154
gen 28155
gen 28156
gen 28157
mp 319 28140 28158
intro 28159
imp 26020 89
all 28161
imp 28162 89
imp 26033 89
all 28164
imp 28165 89
= 7 183
imp 28167 89
all 28168
imp 28169 89
+ 24303 5
= 28171 142
imp 28172 89
all 28173
imp 28174 89
imp 28175 89
imp 28170 28176
imp 28177 89
imp 28178 89
all 28179
spec 275 1 2238
spec 274 17 28181
+ 15892 1
= 28183 348
imp 28184 89
imp 10794 28185
imp 28186 89
imp 28187 89
all 28188
imp 28189 89
imp 28190 89
all 28191
imp 28192 89
+ 493 1
= 28194 413
imp 28195 89
imp 22770 28196
imp 28197 89
imp 28198 89
all 28199
imp 28200 89
imp 28201 89
all 28202
imp 28203 89
spec 28202 1 2238
imp 939 28173
imp 28206 89
spec 28188 5 2238
mp 28172 20519 2238
intro 28209
mp 28207 28208 28210
intro 28211
mp 28190 28205 28212
intro 28213
mp 28204 2238 28214
intro 28215
gen 28216
mp 28174 2238 28217
intro 28218
dne 28219
intro 28220
mp 28175 2238 2238
intro 28222
intro 28223
mp 28177 2238 28224
intro 28225
dne 28226
mp 28175 28221 28227
intro 28228
mp 28170 2238 2238
intro 28230
intro 28231
mp 28177 2238 28232
intro 28233
dne 28234
mp 28170 28229 28235
intro 28236
mp 28178 28237 2238
mp 28193 2238 28238
intro 28239
gen 28240
mp 28180 28182 28241
intro 28242
dne 28243
subst 28166 208 5 24320 28244
mp 28163 2238 28245
intro 28246
gen 28247
mp 211 24302 28248
intro 28249
dne 28250
intro 28251
gen 28252
gen 28253
mp 294 28160 28254
intro 28255
= 264 183
imp 28257 89
all 28258
imp 28259 89
imp 28260 89
imp 262 28261
imp 28262 89
imp 28263 89
all 28264
imp 28265 89
imp 274 28266
all 28267
= 28171 0
imp 28269 89
all 28270
imp 28271 89
imp 28272 89
imp 28170 28273
imp 28274 89
imp 28275 89
all 28276
imp 28277 89
ind 274
+ 58 0
= 28280 0
imp 28281 89
all 28282
imp 28283 89
imp 28284 89
imp 256 28285
imp 28286 89
spec 28276 0 2238
* 208 0
+ 28289 0
= 28290 0
spec 28282 0 2238
* 6 0
+ 28293 0
= 28294 1
mul0 208
law 28296
add0 28289
law 28298
subst 28295 28289 0 28297 28299
mp 28291 28292 28300
intro 28301
mp 28284 25217 28302
intro 28303
mp 28287 28288 28304
intro 28305
mp 28278 28279 28306
+ 496 5
= 28308 258
imp 28309 89
all 28310
imp 28311 89
imp 28312 89
imp 10794 28313
imp 28314 89
imp 28315 89
all 28316
imp 28317 89
mp 268 2238 2238
intro 28319
intro 28320
mp 270 2238 28321
intro 28322
dne 28323
+ 20349 5
= 28325 486
imp 28326 89
all 28327
imp 28328 89
imp 28329 89
imp 22770 28330
imp 28331 89
imp 28332 89
all 28333
imp 28334 89
= 6 258
imp 28336 89
= 18174 486
imp 28338 89
all 28339
imp 28340 89
+ 496 183
= 28342 258
imp 28343 89
all 28344
imp 28345 89
imp 28346 89
imp 28341 28347
imp 28348 89
spec 28333 6 2238
imp 23579 89
= 18179 5
imp 28352 89
all 28353
imp 28354 89
imp 28351 28355
imp 3871 28356
spec 225 6 2238
spec 28357 258 28358
mp 19503 28359 2238
mp 28337 28360 2238
mp 28341 2238 28361
+ 263 6
= 28363 183
spec 28344 1 2238
+ 493 183
= 28366 1
s 264
s 20334
= 28369 208
refl 28368
law 28371
subst 28370 264 17 2238 28372
addS 263 5
law 28374
subst 28367 28368 183 28373 28375
mp 28364 28365 28376
intro 28377
mp 28346 28362 28378
intro 28379
mp 28349 28350 28380
intro 28381
mp 28335 2238 28382
intro 28383
+ 496 0
= 28385 258
imp 28386 89
all 28387
imp 28388 89
imp 28389 89
imp 20717 28390
imp 28391 89
spec 28333 0 2238
spec 256 127 2238
mp 20717 2238 28394
* 258 208
+ 28396 0
= 28397 183
spec 28387 208 2238
+ 26928 0
= 28400 1
+ 263 258
= 26773 1
+ 64 1
+ 64 183
= 28404 28405
= 1 486
subst 25290 6 258 2238 25514
refl 258
law 28409
subst 28407 258 6 28408 28410
+ 58 6
refl 28412
law 28413
subst 28406 6 258 28411 28414
subst 28403 28363 183 28376 28415
mulS 258 1
law 28417
add0 28396
law 28419
subst 28401 28396 28402 28418 28420
subst 28401 28402 183 28416 28421
mp 28398 28399 28422
intro 28423
mp 28389 28395 28424
intro 28425
mp 28392 28393 28426
intro 28427
mp 28335 2238 28428
intro 28429
mp 28337 28384 28430
intro 28431
dne 28432
mp 28335 2238 28433
intro 28434
gen 28435
mp 267 28324 28436
intro 28437
dne 28438
intro 28439
mp 270 2238 20503
intro 28441
dne 28442
mp 262 28440 28443
mp 28318 2238 28444
intro 28445
gen 28446
mp 273 2238 28447
intro 28448
dne 28449
intro 28450
gen 28451
mp 28268 28307 28452
gen 28453
mp 276 28256 28454
intro 28455
gen 27132
mp 257 28456 28457
intro 28458
spec 213 1 2238
mp 207 28460 27110
intro 28461
gen 28462
mp 252 28459 28463
intro 28464
imp 132 89
= 236 235
= 235 10406
imp 28468 10844
imp 1790 28469
= 10406 236
imp 28471 529
imp 8692 28472
all 28473
spec 241 5 2238
spec 28474 17 28475
spec 28470 1 28476
imp 25248 755
spec 221 17 2238
spec 28478 5 28479
mp 28466 28480 2238
mp 766 28477 28481
* 127 6
= 1 28483
refl 235
law 28485
subst 28484 235 236 2238 28486
mp 28467 28482 28487
subst 321 5 17 28488 5617
mp 37 2238 28489
intro 28490
= 10406 235
imp 28492 17107
imp 147 28493
* 142 208
= 28495 236
imp 28496 26319
imp 14698 28497
all 28498
spec 241 17 2238
spec 28499 5 28500
spec 28494 1 28501
mp 132 28502 2238
mp 237 28503 2238
mp 37 2238 28504
intro 28505
mp 28466 28491 28506
intro 28507
dne 28508
intro 28509
gen 28510
gen 28511
gen 28512
mp 245 28465 28513
intro 28514
= 24763 0
= 142 143
= 1 9062
refl 8898
law 28519
subst 28518 8898 127 22094 28520
subst 28517 0 1 8903 28521
subst 3990 128 17 2238 28522
intro 28523
= 28404 0
= 11799 0
imp 28526 206
spec 233 64 2238
spec 28527 1 28528
+ 10370 5
= 28530 1
= 1 25257
mulS 1 5
law 28533
refl 24763
law 28535
subst 28532 24763 28404 28534 28536
subst 28531 24763 0 2238 28537
mp 28525 28529 28538
mp 206 28524 28539
intro 28540
+ 28483 24763
+ 28483 0
= 28542 28543
+ 1 25257
= 28545 6980
= 25257 0
imp 28546 28547
+ 1 25262
= 28549 13
= 25262 5
imp 28550 28551
all 28552
spec 46 24763 2238
spec 28553 0 28554
spec 28548 28483 28555
* 142 183
+ 28557 25257
= 28558 1
* 128 6
* 8761 183
= 28561 1
* 17 6
* 127 183
= 28564 1
+ 28557 0
= 1 28566
add0 28483
law 28568
refl 28543
law 28570
subst 28567 28543 28483 28569 28571
= 1 28557
refl 28483
law 28574
subst 28573 28483 28563 2238 28575
subst 28565 28483 28543 28572 28576
* 1 183
= 28561 28578
refl 28560
law 28580
subst 28579 128 17 2238 28581
subst 28562 28563 28543 28577 28582
+ 10149 127
+ 64 28584
+ 1 28585
= 1 28561
* 8549 2862
* 8515 16559
= 28589 1
+ 1 64
+ 28591 28584
+ 23824 1
+ 5 11799
= 28593 28594
spec 22 64 6869
spec 28595 28584 28596
* 1 2862
* 127 2862
+ 28598 28599
* 5 16559
* 142 16559
+ 28601 28602
= 28603 1
+ 28591 28599
+ 23824 28602
= 28606 28593
= 28602 1
+ 127 10149
spec 9158 10149 9159
+ 12500 163
+ 10009 161
= 28612 1
+ 127 163
+ 142 161
= 28615 143
refl 28614
law 28617
subst 28616 163 10149 10452 28618
= 28612 24109
spec 53 127 2238
refl 28611
law 28622
subst 28620 12500 127 28621 28623
subst 28613 28614 28609 28619 28624
* 142 246
+ 10009 568
= 28626 28627
spec 23894 51 23895
spec 28628 5 28629
subst 28608 28611 28609 28625 28630
subst 28608 28609 28584 28610 28631
refl 28605
law 28633
subst 28607 28599 28584 28632 28634
+ 1 28602
= 28603 28636
= 28601 1
+ 52 64
+ 12521 10370
= 28640 12199
refl 28639
law 28642
subst 28641 52 1 21232 28643
spec 21239 5 21240
subst 28638 28639 28591 28644 28645
refl 28600
law 28647
subst 28637 28598 28591 28646 28648
subst 28604 28605 28592 28635 28649
* 8515 1
+ 59 568
= 28651 28652
spec 79 127 21250
spec 28653 2862 28654
subst 28590 28600 28592 28650 28655
subst 28590 28592 28586 28597 28656
* 8549 6
* 8515 183
= 28659 28651
refl 28658
law 28661
subst 28660 6 2862 23593 28662
spec 9158 1 9159
subst 28579 128 8549 28664 28581
subst 28562 28658 28588 28663 28665
subst 28562 28588 28586 28657 28666
subst 28587 28560 28586 28667 28581
+ 28584 28591
+ 397 142
+ 28670 23824
= 28671 1
+ 64 127
+ 1 28673
+ 10149 28674
+ 10370 142
+ 5 28676
+ 397 28677
= 28678 1
+ 10149 28673
+ 1 28680
+ 397 28676
+ 5 28682
= 28683 8
+ 397 11799
+ 10370 23038
= 28685 28686
spec 24001 64 24002
spec 28687 127 28688
refl 28681
law 28690
subst 28684 28680 28585 28689 28691
spec 24001 1 24002
spec 23040 28673 28693
subst 28679 28681 28586 28692 28694
+ 127 28591
+ 10149 28696
+ 142 23824
+ 397 28698
= 28699 23038
= 28698 1
+ 127 64
+ 1 28702
+ 142 10370
+ 5 28704
= 28705 8
spec 9158 64 9159
refl 28703
law 28708
subst 28706 28702 28673 28707 28709
spec 9147 64 21563
subst 28701 28703 28674 28710 28711
refl 28697
law 28713
subst 28700 28696 28674 28712 28714
+ 28670 1
+ 397 143
= 28716 28717
+ 1149 5
+ 28719 1
= 28720 23997
all 28721
spec 23 10149 2238
spec 28722 127 28723
spec 28718 28591 28724
subst 28672 28697 28675 28715 28725
subst 28672 28675 28586 28695 28726
+ 28584 24763
+ 28670 25257
= 28729 28716
= 25257 1
= 25257 59
subst 28732 6 2862 23593 28536
subst 28731 28598 28591 28646 28733
refl 28728
law 28735
subst 28730 24763 28591 28734 28736
= 28558 28545
= 28557 1
= 28557 568
subst 28740 6 2862 23593 28575
subst 28739 28599 28584 28632 28741
refl 28542
law 28743
subst 28738 28483 28584 28742 28744
subst 28559 28728 28669 28737 28745
subst 28559 28669 28586 28727 28746
subst 28559 28586 28560 28668 28747
subst 28559 28560 28543 28583 28748
mp 28544 28556 28749
mp 28516 28541 28750
mp 17107 2238 28751
intro 28752
gen 28753
mp 131 2238 28754
intro 28755
dne 28756
intro 28757
intro 28758
gen 28759
gen 28760
gen 28761
mp 242 28515 28762
intro 28763
+ 5 208
= 28765 0
= 208 0
imp 28766 28767
imp 232 28768
all 28769
= 6980 0
imp 28771 27091
ind 232
mp 28772 28773 27106
= 9 0
nz 8
law 28776
s 18
= 28778 1
+ 17 6
= 1 28780
addS 5 1
law 28782
refl 28765
law 28784
subst 28781 28765 9 28783 28785
subst 28779 28765 0 2238 28786
mp 28775 28777 28787
intro 28788
dne 28789
intro 28790
intro 28791
gen 28792
mp 28770 28774 28793
gen 28794
mp 234 28764 28795
intro 28796
spec 3884 1 3885
spec 8607 5 28798
spec 18459 1 18460
mp 123 28800 2238
mp 202 28801 2238
mp 201 28799 28802
mp 219 28803 2238
mp 5587 5588 28804
intro 28805
dne 28806
intro 28807
intro 28808
gen 28809
gen 28810
mp 230 28797 28811
intro 28812
mp 207 28460 2238
= 487 127
imp 28815 89
all 28816
imp 28817 89
spec 28816 1 2238
+ 486 5
= 28820 1
= 1 148
refl 150
law 28823
subst 28822 150 17 2238 28824
subst 296 17 150 28825 12591
= 28820 143
+ 51 8549
+ 127 208
+ 142 6
= 1 28830
= 28830 1
+ 142 2862
= 28833 1
+ 51 8761
= 28835 246
refl 16613
law 28837
subst 28836 128 8549 28664 28838
+ 142 246
+ 51 143
= 28840 28841
spec 21555 51 21556
spec 28842 1 28843
subst 28834 16613 28828 28839 28844
= 28830 143
refl 28829
law 28847
subst 28846 208 246 12031 28848
subst 28832 16612 28828 28845 28849
subst 28831 28829 28828 28850 28848
+ 16561 1
+ 16610 5
= 28853 1
+ 16610 1
= 28855 28841
spec 2866 127 2867
spec 28856 1 28857
subst 28854 16613 28828 28839 28858
= 28820 13
refl 508
law 28861
subst 28860 258 16561 22104 28862
subst 28821 28852 28828 28859 28863
subst 28821 28828 28829 28851 28864
subst 28827 208 5 24320 28865
subst 28821 150 17 28826 28866
mp 8602 28819 28867
intro 28868
mp 28818 2238 28869
intro 28870
gen 28871
mp 211 28814 28872
intro 28873
dne 28874
mp 8605 2238 28875
intro 28876
= 127 128
subst 28878 0 1 8903 8911
subst 8891 25 5 2238 28879
mp 37 2238 28880
intro 28881
dne 28882
mp 8605 2238 28883
intro 28884
mp 207 28877 28885
intro 28886
dne 28887
mp 8605 2238 28888
intro 28889
gen 28890
mp 122 2238 28891
intro 28892
dne 28893
intro 28894
intro 28895
gen 28896
gen 28897
mp 226 28813 28898
intro 28899
imp 201 89
= 8 183
imp 28902 89
all 28903
imp 28904 89
imp 28901 28905
all 28906
imp 221 28907
all 28908
imp 112 89
imp 28910 1655
all 28911
ind 221
mp 112 2238 15009
intro 28914
dne 28915
intro 28916
gen 28917
mp 28912 28913 28918
spec 190 1 2238
spec 189 17 28920
spec 28478 1 2238
imp 988 26500
spec 190 17 2238
spec 28923 1 28924
mp 136 28925 2238
subst 3881 208 5 24320 28926
mp 8605 2238 28927
intro 28928
mp 701 28922 28929
mp 693 28921 28930
subst 25244 208 5 24320 28931
mp 10710 2238 28932
intro 28933
gen 28934
mp 211 28814 28935
intro 28936
dne 28937
mp 28905 2238 28938
intro 28939
spec 112 6 2238
subst 25177 0 1 8903 28941
mp 28905 2238 28942
intro 28943
mp 207 28940 28944
intro 28945
dne 28946
intro 28947
gen 28948
intro 28949
gen 28950
mp 28909 28919 28951
mp 222 28900 28952
intro 28953
imp 28767 89
= 6 208
imp 28956 89
all 28957
imp 28958 89
imp 28955 28959
imp 213 28960
all 28961
imp 27091 89
= 0 208
imp 28964 89
all 28965
imp 28966 89
imp 28963 28967
ind 213
mp 27091 2238 8015
intro 28970
dne 28971
intro 28972
mp 28968 28969 28973
= 208 208
spec 28957 1 2238
refl 208
law 28977
mp 28975 28976 28978
intro 28979
intro 28980
intro 28981
gen 28982
mp 28962 28974 28983
mp 214 28954 28984
intro 28985
mp 201 28799 2238
spec 125 1 2238
spec 124 5 28988
subst 321 5 1 2238 5617
mp 1591 28989 28990
mp 219 28987 28991
mp 5587 5588 28992
intro 28993
intro 28994
gen 28995
gen 28996
mp 205 28986 28997
intro 28998
nz 1
law 29000
= 28765 9027
+ 1 6
= 29003 6980
= 6 0
imp 29004 29005
+ 1 183
= 29007 13
= 183 5
imp 29008 29009
all 29010
spec 46 208 2238
spec 29011 0 29012
spec 29006 5 29013
= 28780 1
subst 23564 5 9027 9033 2238
+ 17 2862
= 29017 1
+ 17 246
= 29019 23573
spec 11878 51 11879
spec 29020 1 29021
subst 29018 2864 23561 23571 29022
= 28780 25
subst 29024 208 246 12031 28785
subst 29015 22536 23561 29023 29025
subst 29015 23561 7 23598 29026
subst 29015 7 9027 29016 29027
mp 29002 29014 29028
mp 28767 29001 29029
mp 89 2238 29030
intro 29031
gen 29032
mp 194 2238 29033
intro 29034
dne 29035
intro 29036
gen 29037
mp 197 28999 29038
intro 29039
spec 25524 1 2238
+ 258 5
= 29042 208
subst 321 5 25 8877 5617
= 29042 1
+ 51 42
s 25
s 150
= 1 29048
= 29048 1
+ 42 51
+ 2125 51
= 29052 1
+ 1 16559
spec 22537 17 22539
+ 1 16584
+ 5 16586
= 29057 8
refl 29056
law 29059
subst 29058 16584 16559 16585 29060
= 8629 11876
spec 22 17 6869
spec 29062 51 29063
subst 29053 29056 29054 29061 29064
subst 29053 29054 29046 29055 29065
s 42
= 1 29052
+ 42 0
s 29069
+ 2125 0
s 29071
= 29072 208
add0 42
law 29074
refl 29070
law 29076
subst 29073 29069 42 29075 29077
addS 42 0
law 29079
subst 29053 29070 29067 29078 29080
refl 29051
law 29082
subst 29068 29051 29067 29081 29083
= 29048 208
refl 29047
law 29086
subst 29085 25 42 8552 29087
subst 29050 29067 29051 29084 29088
subst 29050 29051 29046 29066 29089
subst 29049 29047 29046 29090 29087
+ 16561 5
= 29092 1
+ 51 150
= 29094 246
refl 23573
law 29096
subst 29095 25 42 8552 29097
= 28852 16613
spec 2866 17 2867
spec 29099 1 29100
subst 29093 23573 29046 29098 29101
= 29042 13
refl 184
law 29104
subst 29103 183 16559 16601 29105
subst 29045 23572 29046 29102 29106
subst 29045 29046 29047 29091 29107
subst 29043 25 5 29044 29108
mp 185 29041 29109
intro 29110
mp 25526 2238 29111
intro 29112
gen 29113
mp 122 2238 29114
intro 29115
dne 29116
intro 29117
gen 29118
gen 29119
mp 191 29040 29120
intro 29121
spec 145 1 2238
+ 128 5
= 29124 18
= 9166 128
= 8761 127
imp 29126 29127
= 8773 8
= 8772 5
imp 29129 29130
all 29131
spec 40 128 2238
spec 29132 17 29133
spec 29128 5 29134
+ 8761 17
= 29136 1
+ 1 2125
+ 148 5
= 1 29139
= 29139 1
+ 2077 5
= 29142 1
+ 5 8549
spec 32 127 21419
+ 17 8761
= 29146 25
refl 11876
law 29148
subst 29147 128 8549 28664 29149
+ 17 143
= 8638 29151
spec 11930 127 11931
spec 29152 1 29153
subst 29143 11876 29144 29150 29154
subst 29143 29144 29138 29145 29155
= 29139 13
refl 174
law 29158
subst 29157 150 2125 13872 29159
subst 29141 8629 29138 29156 29160
subst 29140 174 29138 29161 29159
+ 8549 5
+ 8515 17
= 29164 1
+ 1 150
+ 5 148
= 29167 8
refl 29166
law 29169
subst 29168 150 2125 13872 29170
+ 8515 1
= 29172 9146
spec 22 127 6869
spec 29173 5 29174
subst 29165 29166 29138 29171 29175
= 29136 42
refl 29124
law 29178
subst 29177 128 8549 28664 29179
subst 29137 29163 29138 29176 29180
subst 29137 29138 174 29162 29181
subst 29137 174 18 2238 29182
mp 29125 29135 29183
mp 129 29123 29184
intro 29185
mp 147 2238 29186
intro 29187
gen 29188
mp 177 2238 29189
intro 29190
dne 29191
intro 29192
gen 29193
gen 29194
gen 29195
mp 182 29122 29196
intro 29197
+ 434 1
= 29199 161
imp 29200 89
all 29201
imp 29202 89
+ 13088 1
= 29204 434
imp 29205 89
all 29206
imp 29207 89
+ 10149 568
+ 434 29209
= 29210 161
spec 29206 29209 2238
+ 397 64
+ 13088 29213
= 29214 1310
= 1 8786
refl 858
law 29217
subst 29216 858 142 2238 29218
subst 5302 142 858 29219 20305
* 8786 5
+ 397 29221
+ 13088 29222
* 8786 1
= 29223 29224
= 1 8761
refl 128
law 29227
subst 29226 128 17 2238 29228
subst 296 17 128 29229 12591
= 29223 1
+ 10149 1149
+ 8297 29232
+ 64 29233
* 858 128
* 8786 8761
= 1 29236
= 29236 1
* 8522 8549
+ 17 413
* 29240 8515
= 29241 1
+ 64 10149
+ 8297 1149
+ 29243 29244
+ 10370 397
+ 1189 10117
+ 29246 29247
= 29248 1
+ 10149 29244
+ 64 29250
+ 397 29247
+ 10370 29252
= 29253 11799
+ 397 9141
+ 1189 23038
= 29255 29256
spec 24001 8297 24002
spec 29257 1149 29258
refl 29251
law 29260
subst 29254 29250 29233 29259 29261
+ 29246 1
= 29263 28686
spec 12112 10149 12113
spec 29264 29244 29265
subst 29249 29251 29234 29262 29266
* 5 8549
* 348 8549
+ 29268 29269
* 17 8515
* 413 8515
+ 29271 29272
= 29273 1
+ 29243 29269
+ 29246 29272
= 29276 29263
= 29272 1
+ 351 434
+ 414 13088
= 29280 1
+ 8297 434
+ 1189 13088
= 29283 9141
refl 29282
law 29285
subst 29284 434 1149 13719 29286
+ 1 13088
= 29280 29288
refl 29279
law 29290
subst 29289 351 8297 9178 29291
subst 29281 29282 29244 29287 29292
* 413 8
+ 414 416
= 29294 29295
spec 14945 1 14946
spec 29296 127 29297
subst 29278 29279 29244 29293 29298
refl 29275
law 29300
subst 29277 29269 29244 29299 29301
+ 1 29272
= 29273 29303
= 29271 1
+ 59 10149
+ 69 397
= 29307 23846
refl 29306
law 29309
subst 29308 59 64 5117 29310
spec 21189 1 21190
spec 72 127 29312
subst 29305 29306 29243 29311 29313
refl 29270
law 29315
subst 29304 29268 29243 29314 29316
subst 29274 29275 29245 29302 29317
* 29240 1
+ 70 416
= 29319 29320
* 150 1
+ 302 59
= 29322 29323
all 29324
spec 80 5 2238
spec 29325 348 29326
spec 29321 8549 29327
subst 29242 29270 29245 29318 29328
subst 29242 29245 29234 29267 29329
* 8522 128
* 29240 8761
= 29332 29319
refl 29331
law 29334
subst 29333 128 8549 28664 29335
* 1 8761
= 29236 29337
spec 11815 5 11816
refl 29235
law 29340
subst 29338 858 8522 29339 29341
subst 29238 29331 29239 29336 29342
subst 29238 29239 29234 29330 29343
subst 29237 29235 29234 29344 29341
+ 8297 10149
+ 64 29346
+ 1149 29347
+ 1189 397
+ 10370 29349
+ 10117 29350
= 29351 1
+ 1149 29346
+ 64 29353
+ 10117 29349
+ 10370 29355
= 29356 11799
= 29355 1
+ 1149 10149
+ 8297 29359
+ 10117 397
+ 1189 29361
= 29362 9141
+ 10117 1
+ 1 10117
= 29364 29365
spec 15 1149 2238
spec 29366 10149 29367
refl 29360
law 29369
subst 29363 29359 29232 29368 29370
+ 10117 9141
+ 1189 29364
= 29372 29373
+ 10220 8
+ 10220 1
+ 5 29376
= 29375 29377
all 29378
spec 34 1149 2238
spec 29379 8297 29380
spec 29374 10149 29381
subst 29358 29360 29233 29371 29382
refl 29354
law 29384
subst 29357 29353 29233 29383 29385
+ 10117 11799
+ 10370 29364
= 29387 29388
spec 29379 64 29380
spec 29389 29346 29390
subst 29352 29354 29234 29386 29391
* 858 1
+ 10149 29393
+ 1149 29394
+ 10117 29222
= 29396 29364
= 29222 1
+ 64 8297
+ 10149 29399
+ 10370 1189
+ 397 29401
= 29402 1
+ 10149 8297
+ 64 29404
+ 397 1189
+ 10370 29406
= 29407 11799
spec 23847 8297 23848
refl 29405
law 29410
subst 29408 29404 29346 29409 29411
spec 28687 8297 28688
subst 29403 29405 29347 29412 29413
= 29222 23038
= 29221 1
* 8522 1
* 29240 5
= 29418 1
+ 59 351
+ 69 414
= 29421 1
+ 64 351
+ 10370 414
= 29424 11799
refl 29423
law 29426
subst 29425 351 8297 9178 29427
= 29421 14914
refl 29420
law 29430
subst 29429 59 64 5117 29431
subst 29422 29423 29399 29428 29432
spec 29321 1 29327
subst 29419 29420 29399 29433 29434
= 29221 64
refl 29393
law 29437
subst 29436 858 8522 29339 29438
subst 29416 29417 29399 29435 29439
refl 29394
law 29441
subst 29415 29393 29399 29440 29442
subst 29398 29400 29347 29414 29443
refl 29395
law 29445
subst 29397 29394 29347 29444 29446
+ 1 29222
= 29223 29448
+ 434 29394
refl 29450
law 29451
subst 29449 434 1149 13719 29452
subst 29231 29395 29348 29447 29453
subst 29231 29348 29234 29392 29454
subst 29231 29234 29235 29345 29455
subst 29225 128 17 29230 29456
subst 29215 858 142 29220 29457
mp 29211 29212 29458
intro 29459
mp 29208 2238 29460
intro 29461
gen 29462
mp 131 2238 29463
intro 29464
dne 29465
mp 29203 2238 29466
intro 29467
gen 29468
mp 146 2238 29469
intro 29470
dne 29471
intro 29472
intro 29473
gen 29474
gen 29475
gen 29476
gen 29477
mp 173 29198 29478
intro 29479
+ 16552 1
= 29481 148
imp 29482 89
all 29483
imp 29484 89
+ 1392 1
= 29486 16552
imp 29487 89
all 29488
imp 29489 89
+ 16552 8
= 29491 148
spec 29488 8 2238
+ 1392 18
= 29494 8549
= 29494 8787
= 29494 1
+ 5 9097
+ 1 29498
+ 858 128
+ 8786 8761
= 1 29501
= 29501 1
+ 8522 8549
+ 29240 8515
= 29505 1
+ 1 9097
+ 5 29507
spec 32 9097 21419
+ 348 8549
+ 5 29510
+ 413 8515
+ 17 29512
= 29513 25
= 29512 1
+ 1 16552
+ 5 1392
= 29517 8
spec 11815 127 11816
refl 29516
law 29520
subst 29518 16552 9097 29519 29521
spec 11827 1 11828
spec 16576 127 29523
subst 29515 29516 29507 29522 29524
refl 29511
law 29526
subst 29514 29510 29507 29525 29527
+ 29240 1
= 29529 11822
spec 11930 348 11931
spec 29530 8549 29531
subst 29506 29511 29508 29528 29532
subst 29506 29508 29499 29509 29533
+ 8522 128
+ 29240 8761
= 29536 29529
refl 29535
law 29538
subst 29537 128 8549 28664 29539
+ 1 8761
= 29501 29541
refl 29500
law 29543
subst 29542 858 8522 29339 29544
subst 29503 29535 29504 29540 29545
subst 29503 29504 29499 29534 29546
subst 29502 29500 29499 29547 29544
+ 9097 13
+ 9107 8601
= 29550 1
+ 1 8522
+ 127 29552
+ 5 29240
+ 142 29554
= 29555 1
+ 127 8522
+ 1 29557
+ 142 29240
+ 5 29559
= 29560 8
+ 142 25
= 29562 29151
spec 21555 5 21556
spec 29563 348 29564
refl 29558
law 29566
subst 29561 29557 29498 29565 29567
spec 9147 8522 21563
subst 29556 29558 29499 29568 29569
+ 348 13
+ 127 29571
+ 413 8601
+ 142 29573
= 29574 143
= 29573 1
+ 1 858
+ 5 8786
= 29578 8
refl 29577
law 29580
subst 29579 858 8522 29339 29581
spec 16576 5 29523
subst 29576 29577 29552 29582 29583
refl 29572
law 29585
subst 29575 29571 29552 29584 29586
+ 9107 1
+ 142 8781
= 29588 29589
= 14690 21552
all 29591
spec 23 127 2238
spec 29592 348 29593
spec 29590 13 29594
subst 29551 29572 29553 29587 29595
subst 29551 29553 29499 29570 29596
+ 9097 8
+ 9107 18
= 29599 29588
refl 29598
law 29601
subst 29600 8 13 14655 29602
+ 1 18
= 29494 29604
refl 29491
law 29606
subst 29605 16552 9097 29519 29607
subst 29497 29598 29549 29603 29608
subst 29497 29549 29499 29597 29609
subst 29497 29499 29500 29548 29610
subst 29496 128 17 29230 29611
subst 29495 858 142 29220 29612
mp 29492 29493 29613
intro 29614
mp 29490 2238 29615
intro 29616
gen 29617
mp 131 2238 29618
intro 29619
dne 29620
mp 29485 2238 29621
intro 29622
gen 29623
mp 146 2238 29624
intro 29625
dne 29626
intro 29627
intro 29628
gen 29629
gen 29630
gen 29631
gen 29632
mp 160 29480 29633
intro 29634
= 9145 17
spec 25438 8 2238
+ 348 18
= 29638 1
= 29638 13
= 1 8772
subst 29641 8761 127 2238 19126
refl 127
law 29643
subst 5288 127 8761 29642 29644
+ 1 8515
+ 8772 5
= 1 29647
= 29647 1
+ 8650 5
= 29650 1
+ 5 9157
spec 32 142 21419
+ 17 858
= 29654 25
spec 9215 1 9216
refl 9146
law 29657
subst 29655 143 9157 29656 29658
+ 17 8756
= 8651 29660
spec 11930 142 11931
spec 29661 1 29662
subst 29651 9146 29652 29659 29663
subst 29651 29652 29646 29653 29664
= 29647 13
spec 9215 5 9216
refl 9166
law 29668
subst 29666 8761 8515 29667 29669
subst 29649 29172 29646 29665 29670
subst 29648 9166 29646 29671 29669
+ 142 13
+ 348 8601
= 29674 1
+ 5 8772
= 29676 8
refl 29541
law 29678
subst 29677 8761 8515 29667 29679
spec 16577 1 16578
spec 21554 5 29681
subst 29675 29541 29646 29680 29682
= 29638 8756
refl 9145
law 29685
subst 29684 8 13 14655 29686
subst 29639 29673 29646 29683 29687
subst 29639 29646 9166 29672 29688
subst 29640 8761 127 29645 29689
subst 29639 128 17 29230 29690
mp 29636 29637 29691
intro 29692
mp 25440 2238 29693
intro 29694
gen 29695
mp 131 2238 29696
intro 29697
dne 29698
mp 8692 2238 29699
intro 29700
gen 29701
mp 131 2238 29702
intro 29703
dne 29704
intro 29705
intro 29706
gen 29707
gen 29708
gen 29709
mp 141 29635 29710
intro 29711
= 9027 1
spec 121 0 2238
= 8897 1
subst 29715 5 1 2238 9030
mp 29713 29714 29716
intro 29717
intro 29718
gen 29719
gen 29720
mp 126 29712 29721
intro 29722
= 12011 208
spec 115 51 2238
= 1 6
subst 29726 208 246 12031 28978
subst 12016 246 208 29727 12013
mp 29724 29725 29728
intro 29729
gen 29730
mp 118 29723 29731
intro 29732
spec 110 1 2238
mp 3 29734 26251
intro 29735
gen 29736
mp 113 29733 29737
intro 29738
= 6980 1
spec 105 0 2238
mp 29740 29741 12021
intro 29742
gen 29743
mp 108 29739 29744
intro 29745
= 6147 0
spec 100 0 2238
mul0 1
law 29749
mp 29747 29748 29750
intro 29751
gen 29752
mp 103 29746 29753
intro 29754
spec 95 1 2238
mp 56 29756 6791
intro 29757
gen 29758
mp 98 29755 29759
intro 29760
spec 90 51 2238
mp 53 29762 21232
intro 29763
gen 29764
mp 93 29761 29765
intro 29766
* 69 208
* 17 236
= 29768 29769
imp 84 29770
all 29771
* 59 0
* 5 6147
= 29773 29774
ind 84
* 69 0
= 29777 1
= 8489 70
= 1 8497
refl 6147
law 29781
subst 29780 6147 0 29750 29782
refl 8497
law 29784
subst 29779 0 6147 29783 29785
= 1 8489
subst 29787 8497 0 12613 29785
subst 6581 8497 29774 29786 29788
mul0 59
law 29790
subst 29778 0 29774 29789 29791
mp 29775 29776 29792
* 383 6
= 29794 1
+ 82 69
* 383 5
+ 29797 383
= 29798 1
+ 83 69
+ 24242 383
= 29801 1
+ 59 5
* 17 29803
+ 69 17
* 127 29805
= 29806 302
= 1 28563
mulS 5 1
law 29809
refl 236
law 29811
subst 29808 236 29803 29810 29812
refl 29804
law 29814
subst 29807 29803 236 29813 29815
= 1 29806
* 127 281
+ 24242 302
= 29818 29819
spec 21950 59 21951
spec 29820 5 29821
subst 29817 29804 29800 29822 29815
subst 29802 29804 29769 29816 29823
= 29798 23375
refl 29796
law 29826
subst 29825 82 83 2238 29827
subst 29799 29800 29769 29824 29828
mulS 69 1
law 29830
subst 29795 29796 29769 29829 29831
intro 29832
gen 29833
mp 29772 29793 29834
gen 29835
gen 29836
mp 87 29767 29837
intro 29838
* 2098 5
= 29840 1
* 1 18
* 5 2098
= 29843 1
+ 5114 64
+ 10149 10370
= 29846 1
+ 70 64
+ 163 10370
= 29849 15121
spec 66 1 2238
spec 65 5 29851
refl 29848
law 29853
subst 29850 64 59 29852 29854
= 29846 12199
spec 65 17 29851
refl 29845
law 29858
subst 29856 5114 70 29857 29859
subst 29847 29848 77 29855 29860
* 5 128
+ 10149 59
= 29862 29863
spec 73 17 11949
spec 29864 5 29865
subst 29844 29845 77 29861 29866
* 2098 1
* 1 2098
= 29868 29869
spec 66 18 2238
spec 29870 1 29871
subst 29841 29842 77 29867 29872
gen 29873
gen 29874
gen 29875
mp 81 29839 29876
intro 29877
* 17 28765
+ 69 235
= 29879 29880
imp 72 29881
all 29882
* 5 6980
+ 59 8497
= 29884 29885
ind 72
* 17 9027
= 29888 1
= 69 1
+ 59 0
+ 69 0
= 29892 281
refl 29891
law 29894
subst 29893 0 8497 29788 29895
= 1 29892
add0 59
law 29898
subst 29897 29891 59 29899 29895
subst 29890 29891 29885 29896 29900
= 29888 70
refl 29884
law 29903
subst 29902 6980 1 12021 29904
subst 29889 59 29885 29901 29905
mp 29886 29887 29906
* 127 28780
= 29908 1
* 17 9
* 127 28778
= 29911 1
+ 68 17
* 127 18
+ 29914 127
= 29915 1
+ 71 17
+ 383 163
+ 29918 127
= 29919 1
+ 70 17
+ 69 29921
+ 163 127
+ 383 29923
= 29924 456
mulS 17 1
law 29926
subst 28484 235 29921 29927 28486
refl 29922
law 29929
subst 29925 29921 235 29928 29930
+ 29918 1
+ 383 15121
= 29932 29933
+ 26305 1
+ 513 8
= 29935 29936
all 29937
spec 23 69 2238
spec 29938 70 29939
spec 29934 17 29940
subst 29920 29922 29880 29931 29941
= 29915 8549
refl 29913
law 29944
subst 29943 68 71 2238 29945
subst 29916 29917 29880 29942 29946
mulS 17 8
law 29948
subst 29912 29913 29880 29947 29949
= 29908 302
refl 29879
law 29952
subst 29951 28765 9 28783 29953
subst 29909 29910 29880 29950 29954
intro 29955
gen 29956
mp 29883 29907 29957
gen 29958
gen 29959
mp 75 29878 29960
intro 29961
= 236 12147
imp 65 29963
all 29964
= 6147 48
ind 65
= 8497 1
subst 29968 0 48 8093 29750
mp 29966 29967 29969
= 28563 1
= 29805 1
= 1 11768
spec 62 1 2238
spec 61 5 29974
subst 29973 12147 12173 29975 12209
= 29805 42
refl 29803
law 29978
subst 29977 59 64 2238 29979
subst 29972 12173 12147 29976 29980
subst 29971 29803 12147 29981 29810
intro 29982
gen 29983
mp 29965 29970 29984
gen 29985
mp 67 29962 29986
intro 29987
* 6 208
+ 236 208
= 29989 29990
imp 61 29991
all 29992
+ 6147 0
= 28289 29994
ind 61
= 28293 1
+ 8497 0
= 1 29998
add0 6147
law 30000
refl 29994
law 30002
subst 29999 29994 6147 30001 30003
subst 6581 6147 29994 30004 29783
subst 29997 0 29994 30005 28297
mp 29995 29996 30006
* 183 6
= 30008 1
+ 23811 183
= 30010 1
+ 60 6
+ 69 5
+ 30013 183
= 30014 1
+ 60 5
s 30016
+ 30013 17
s 30018
= 30019 1
+ 29803 1
s 30021
+ 29805 5
s 30023
= 30024 1
+ 29803 208
+ 29805 6
= 30027 29003
refl 30026
law 30029
subst 30028 29803 236 29813 30030
= 1 30027
addS 29803 1
law 30033
subst 30032 30026 30022 30034 30030
subst 30025 30026 29990 30031 30035
= 30019 208
+ 30013 1
+ 281 5
= 30038 30039
+ 828 1
+ 456 5
= 30041 30042
all 30043
spec 29 59 2238
spec 30044 1 30045
spec 30040 5 30046
refl 30017
law 30048
subst 30037 30016 30021 30047 30049
subst 30020 30022 29990 30036 30050
addS 60 5
law 30052
subst 30015 30017 29990 30051 30053
= 30010 29007
subst 30055 58 60 2238 28414
subst 30011 30012 29990 30054 30056
mulS 6 1
law 30058
subst 30009 28412 29990 30057 30059
intro 30060
gen 30061
mp 29993 30007 30062
gen 30063
mp 63 29988 30064
intro 30065
* 51 208
= 30067 208
imp 56 30068
all 30069
* 51 0
= 30071 0
ind 56
mul0 51
law 30074
mp 30072 30073 30075
* 51 6
= 30077 1
+ 55 51
+ 590 51
= 30080 1
+ 55 0
s 30082
+ 590 0
s 30084
= 30085 1
s 55
= 591 208
refl 30087
law 30089
subst 30088 55 1 2238 30090
= 30085 208
add0 55
law 30093
refl 30083
law 30095
subst 30092 30082 55 30094 30096
subst 30086 30087 208 30091 30097
addS 55 0
law 30099
subst 30081 30083 208 30098 30100
mulS 51 1
law 30102
subst 30078 30079 208 30101 30103
intro 30104
gen 30105
mp 30070 30076 30106
mp 57 30066 30107
intro 30108
= 12521 1
+ 6147 1
+ 8497 5
= 30112 1
= 30112 13
refl 30111
law 30115
subst 30114 6147 0 29750 30116
subst 30113 2 1 26251 30117
mulS 1 0
law 30119
subst 30110 30111 1 30118 30120
gen 30121
mp 54 30109 30122
intro 30123
* 0 208
= 30125 0
imp 49 30126
all 30127
* 0 0
= 30129 0
ind 49
mul0 0
law 30132
mp 30130 30131 30133
* 0 6
= 30135 1
+ 48 0
+ 8078 0
= 30138 1
add0 48
law 30140
subst 30139 48 0 2238 30141
mulS 0 1
law 30143
subst 30136 30137 0 30142 30144
intro 30145
gen 30146
mp 30128 30134 30147
mp 50 30124 30148
intro 30149
= 128 25
imp 30151 17107
= 143 8
imp 30153 26319
all 30154
spec 40 17 2238
spec 30155 5 30156
spec 30152 1 30157
= 2125 1
spec 14 5 12012
subst 30159 13 8 30160 2238
subst 8884 42 8 30161 8552
mp 36 30158 30162
intro 30163
gen 30164
gen 30165
gen 30166
mp 47 30150 30167
intro 30168
+ 17 208
= 30170 28765
imp 30171 37
imp 38 30172
all 30173
= 9027 6980
imp 30175 119
ind 38
subst 29715 6980 1 12021 2238
subst 530 9027 1 30178 9033
intro 30179
mp 30176 30177 30180
= 29047 9
inj 25 8
law 30183
+ 127 6
= 30185 1
subst 30186 28765 9 28783 2238
= 1 30185
addS 17 1
law 30189
refl 30170
law 30191
subst 30188 30170 29047 30190 30192
subst 29050 30170 9 30187 30193
mp 30182 30184 30194
mp 36 2238 30195
intro 30196
intro 30197
gen 30198
mp 30174 30181 30199
gen 30200
gen 30201
mp 41 30169 30202
intro 30203
+ 127 18
= 30205 1
+ 2098 5
= 30207 1
+ 8601 1
= 2115 21811
spec 11930 17 11931
spec 30210 1 30211
= 30207 13
refl 19
law 30214
subst 30213 18 8601 8615 30215
subst 30208 30209 31 30212 30216
= 1 30207
+ 2098 1
= 30219 21810
spec 9168 5 9169
spec 30220 1 30221
subst 30218 19 20 30222 30215
subst 30206 19 31 30217 30223
gen 30224
gen 30225
gen 30226
mp 35 30204 30227
intro 30228
+ 17 13
+ 150 17
= 1 30231
spec 9168 1 9169
spec 11929 5 30233
refl 26
law 30235
subst 30232 26 30230 30234 30236
= 30205 128
refl 20
law 30239
subst 30238 8 13 14655 30240
subst 30206 30230 26 30237 30241
subst 30208 20 26 30242 30222
gen 30243
gen 30244
gen 30245
mp 30 30229 30246
intro 30247
+ 18 208
+ 17 28765
= 30249 30250
imp 21 30251
all 30252
+ 8 0
+ 5 6980
= 30254 30255
ind 21
+ 18 0
= 30258 1
= 18 25
= 1 9027
refl 6980
law 30262
subst 30261 6980 1 12021 30263
subst 30260 1 6980 30264 9035
add0 8
law 30266
subst 30259 8 30255 30265 30267
mp 30256 30257 30268
+ 2098 6
= 30270 1
s 19
s 30207
= 30273 1
s 20
s 30205
= 30276 1
+ 17 9
+ 127 28778
= 30279 128
refl 30278
law 30281
subst 30280 9 28765 28786 30282
= 1 30279
addS 17 8
law 30285
subst 30284 30278 30275 30286 30282
subst 30277 30278 30250 30283 30287
= 30273 208
refl 30272
law 30290
subst 30289 19 20 2238 30291
subst 30274 30275 30250 30288 30292
addS 18 1
law 30294
subst 30271 30272 30250 30293 30295
intro 30296
gen 30297
mp 30253 30269 30298
gen 30299
gen 30300
mp 24 30248 30301
intro 30302
= 28765 23556
imp 14 30304
all 30305
= 6980 2
ind 14
= 1 12602
refl 2
law 30310
subst 30309 2 1 26251 30311
subst 29713 1 2 30312 12021
mp 30307 30308 30313
s 13
= 1 23559
spec 11 1 2238
spec 10 5 30317
subst 30316 23556 30315 30318 23604
= 28778 208
refl 9
law 30321
subst 30320 8 13 2238 30322
subst 28779 30315 23556 30319 30323
subst 29015 9 23556 30324 28783
intro 30325
gen 30326
mp 30306 30314 30327
gen 30328
mp 16 30303 30329
intro 30330
+ 6 208
s 28765
= 30332 30333
imp 10 30334
all 30335
+ 208 0
= 30337 12017
ind 10
+ 6 0
= 30340 1
subst 28956 1 6980 30264 28978
add0 208
law 30343
subst 30341 208 12017 30342 30344
mp 30338 30339 30345
+ 183 6
= 30347 1
s 7
s 23562
= 30350 1
s 9
s 28778
= 30353 208
refl 30352
law 30355
subst 30354 9 28765 28786 30356
= 30350 208
refl 30349
law 30359
subst 30358 7 9 2238 30360
subst 30351 30352 30333 30357 30361
addS 6 1
law 30363
subst 30348 30349 30333 30362 30364
intro 30365
gen 30366
mp 30336 30346 30367
gen 30368
mp 12 30331 30369
intro 30370
+ 0 208
= 30372 208
imp 3 30373
all 30374
= 12606 0
ind 3
mp 30376 30377 12608
+ 0 6
= 30379 1
s 2
s 12602
= 30382 208
refl 30381
law 30384
subst 30383 2 1 2238 30385
addS 0 1
law 30387
subst 30380 30381 208 30386 30388
intro 30389
gen 30390
mp 30375 30378 30391
mp 4 30371 30392"
run_cmd PeanisMeta.Checked.install ``target ``certificate `CyclicTwoPowPA.Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n1) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n2 * n3) + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n1) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, ((((n4 * n5) + (n1 * n6)) = ((Nat.succ 0) + (n1 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((n7 + (n1 * n8)) = (n4 + (n1 * n9))) → False)) → False) → False)) → False) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n3)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((n7 + (n1 * n8)) = (n4 + (n1 * n9))) → False)) → False) → False)) → False) → False)) → False)) → False))) → False)) → False) → False)) → False) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n4) = n0)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n1)))))))) → (((∃ n4 : Nat, (((Nat.succ n2) + n4) = n1)) ∧ ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((n2 * n3) + (n1 * n4)) = ((Nat.succ 0) + (n1 * n5))))))) → (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n4) + n6) = n1)) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (∃ n6 : Nat, (∃ n7 : Nat, (((n4 * n5) + (n1 * n6)) = ((Nat.succ 0) + (n1 * n7))))))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n2)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n2))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, ((n7 + (n1 * n8)) = (n4 + (n1 * n9))))) → False)) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n3)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n3))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))))))) ∧ (∃ n8 : Nat, (∃ n9 : Nat, ((n7 + (n1 * n8)) = (n4 + (n1 * n9))))))) → False))))))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent
#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [ ``verified, ``paProof, ``paSound, ``paConsistent, ``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay

end CyclicTwoPowPA
