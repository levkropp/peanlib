-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact Replay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

namespace CyclicZeroPA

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
  peanis_table% "v n3
v n2
* 0 1
z
= 2 3
v n1
v n0
* 5 6
= 7 3
* 0 5
* 1 6
+ 9 10
+ 11 3
* 1 5
* 0 6
+ 13 14
s 3
+ 15 16
= 12 17
s 5
+ 19 6
s 16
= 20 21
bot
imp 22 23
all 24
imp 25 23
= 6 3
v n4
+ 28 3
+ 0 16
= 29 30
imp 31 23
imp 27 32
imp 33 23
imp 34 23
= 6 16
+ 28 16
+ 0 3
= 37 38
imp 39 23
imp 36 40
imp 41 23
imp 35 42
imp 43 23
imp 26 44
imp 45 23
imp 46 23
all 47
imp 48 23
imp 18 49
imp 8 50
imp 4 51
all 52
all 53
all 54
all 55"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 5 1
= 25 5
imp 91 80
all 92
imp 93 80
imp 90 94
all 95
all 96
v n3
+ 98 1
= 99 17
imp 100 80
all 101
imp 102 80
= 99 5
imp 104 80
all 105
imp 106 80
imp 94 107
imp 103 108
all 109
all 110
all 111
v n4
+ 113 1
= 114 98
imp 115 80
all 116
imp 117 80
* 113 17
+ 119 1
* 98 5
= 120 121
imp 122 80
all 123
imp 124 80
imp 94 125
imp 118 126
all 127
all 128
all 129
all 130
s 17
+ 132 1
= 133 6
imp 134 80
all 135
imp 136 80
imp 94 137
all 138
all 139
= 7 5
imp 141 80
all 142
imp 143 80
imp 144 80
all 145
= 133 5
imp 147 80
all 148
imp 149 80
imp 90 80
imp 150 151
all 152
all 153
= 1 0
imp 155 80
s 1
= 5 157
imp 158 80
all 159
imp 160 80
imp 156 161
all 162
imp 94 80
= 8 17
imp 165 80
all 166
imp 167 80
imp 164 168
all 169
all 170
imp 151 150
imp 94 172
all 173
all 174
imp 168 90
imp 94 176
all 177
all 178
= 8 0
imp 180 155
all 181
all 182
* 17 157
* 5 157
= 184 185
imp 186 37
imp 103 187
all 188
all 189
all 190
all 187
all 192
all 193
= 56 0
= 5 0
imp 156 196
imp 195 197
all 198
all 199
+ 51 1
= 201 6
imp 202 80
all 203
imp 204 80
all 205
= 56 51
= 5 51
imp 207 208
all 209
all 210
= 98 0
imp 212 80
s 51
= 7 214
imp 215 80
all 216
imp 217 80
+ 113 0
+ 98 51
= 219 220
imp 221 80
imp 155 222
imp 223 80
imp 224 80
= 1 51
+ 113 51
+ 98 0
= 227 228
imp 229 80
imp 226 230
imp 231 80
imp 225 232
imp 233 80
imp 218 234
imp 235 80
imp 236 80
all 237
imp 238 80
hyp
= 17 0
+ 121 48
+ 242 0
* 0 5
* 98 1
+ 244 245
+ 246 51
= 243 247
v n5
+ 249 0
+ 5 51
= 250 251
imp 252 80
imp 155 253
imp 254 80
imp 255 80
+ 249 51
+ 5 0
= 257 258
imp 259 80
imp 226 260
imp 261 80
imp 256 262
imp 263 80
imp 218 264
imp 265 80
imp 266 80
all 267
imp 268 80
= 1 98
refl 17
law 271
subst 270 17 0 240 272
imp 196 80
+ 0 51
= 219 275
imp 276 80
imp 155 277
imp 278 80
imp 279 80
+ 0 0
= 227 281
imp 282 80
imp 226 283
imp 284 80
imp 280 285
imp 286 80
imp 218 287
imp 288 80
imp 289 80
all 290
imp 291 80
* 0 0
+ 121 293
+ 294 0
* 98 0
+ 244 296
+ 297 51
= 295 298
= 121 51
= 201 214
imp 301 80
all 302
imp 303 80
= 0 0
= 228 275
imp 306 80
imp 305 307
imp 308 80
imp 309 80
= 0 51
= 220 281
imp 312 80
imp 311 313
imp 314 80
imp 310 315
imp 316 80
imp 304 317
imp 318 80
spec 290 0 240
+ 51 51
= 321 214
spec 302 51 240
= 1 214
= 1 321
= 321 1
+ 51 0
s 327
= 328 157
add0 51
law 330
refl 328
law 332
subst 329 327 51 331 333
addS 51 0
law 335
subst 326 328 214 334 336
refl 321
law 338
subst 325 321 214 337 339
refl 214
law 341
subst 324 214 321 340 342
mp 322 323 343
intro 344
mp 304 240 345
refl 0
law 347
mp 305 240 348
+ 1 0
= 350 275
= 1 113
* 113 1
= 353 51
= 113 51
imp 354 355
spec 210 98 240
spec 356 5 357
mp 300 358 240
refl 98
law 360
subst 352 98 51 359 361
= 327 1
= 1 275
spec 3 51 240
refl 275
law 366
subst 364 275 51 365 367
subst 363 51 275 368 331
subst 351 51 98 362 369
mp 306 349 370
intro 371
mp 309 240 372
intro 373
dne 374
intro 375
mp 316 346 376
intro 377
mp 319 320 378
intro 379
intro 380
= 119 1
+ 119 293
+ 383 0
= 384 1
* 0 17
* 113 0
+ 386 387
+ 388 51
= 389 1
+ 1 51
= 389 391
= 388 1
add0 0
law 394
+ 0 296
+ 0 387
= 397 2
mul0 98
law 399
refl 396
law 401
subst 398 296 0 400 402
+ 1 387
= 388 404
spec 49 5 240
refl 297
law 407
subst 405 244 0 406 408
subst 393 396 281 403 409
subst 393 281 0 395 410
refl 298
law 412
subst 392 297 0 411 413
subst 390 275 51 365 414
subst 385 298 51 415 240
* 5 98
= 1 384
+ 417 0
add0 417
law 420
= 384 350
= 383 1
+ 417 293
* 17 113
+ 425 293
+ 425 1
= 426 427
mul0 0
law 429
refl 424
law 431
subst 428 293 0 430 432
+ 1 293
= 383 434
* 1 113
= 353 436
spec 63 98 240
spec 437 5 438
refl 294
law 440
subst 435 121 417 439 441
subst 423 424 419 433 442
subst 423 419 417 421 443
refl 295
law 445
subst 422 294 417 444 446
subst 385 419 417 421 447
subst 418 295 417 448 446
subst 382 417 295 449 439
subst 382 295 51 416 450
mp 300 381 451
intro 452
+ 119 48
+ 454 0
+ 386 353
+ 456 51
= 455 457
subst 458 1 0 240 240
mp 299 453 459
intro 460
= 61 0
spec 199 1 240
spec 198 5 463
* 5 17
= 465 1
= 1 66
* 1 17
= 67 468
spec 63 5 240
spec 469 1 470
refl 56
law 472
subst 467 56 61 471 473
subst 466 56 0 240 474
mp 462 464 475
mp 274 476 240
mp 155 461 477
mp 292 240 478
intro 479
+ 296 48
+ 481 0
+ 293 245
+ 483 51
= 482 484
+ 245 51
= 0 486
s 245
= 0 488
* 113 5
s 490
= 201 491
imp 492 80
all 493
imp 494 80
= 201 5
imp 496 80
all 497
imp 498 80
= 0 1
imp 500 80
imp 499 501
spec 153 0 240
spec 502 488 503
spec 205 245 240
mp 495 504 505
+ 490 51
= 507 1
* 1 98
+ 51 509
= 1 491
= 491 1
+ 509 51
* 5 113
+ 514 1
+ 1 514
= 515 516
spec 15 509 240
spec 517 51 518
s 509
+ 514 51
= 1 521
= 521 1
+ 509 0
s 524
+ 514 0
s 526
= 527 157
add0 509
law 529
refl 525
law 531
subst 528 524 509 530 532
addS 509 0
law 534
subst 523 525 520 533 535
refl 513
law 537
subst 522 513 520 536 538
= 491 157
spec 437 1 438
refl 488
law 542
subst 540 245 509 541 543
subst 512 520 513 539 544
subst 512 513 510 519 545
subst 511 488 510 546 543
= 507 391
refl 486
law 549
subst 548 245 509 541 550
subst 508 513 510 519 551
subst 508 510 488 547 552
subst 500 486 488 553 240
mp 489 506 554
intro 555
dne 556
intro 557
+ 387 244
+ 559 0
= 560 1
+ 293 490
+ 562 51
= 563 1
= 1 507
subst 565 486 510 552 550
= 563 391
= 562 1
+ 0 509
spec 3 509 240
+ 0 245
+ 0 490
= 572 2
refl 571
law 574
subst 573 245 509 541 575
+ 1 490
= 562 577
refl 483
law 579
subst 578 293 0 430 580
subst 568 571 569 576 581
subst 568 569 509 570 582
refl 484
law 584
subst 567 483 509 583 585
subst 564 513 510 519 586
subst 564 510 486 566 587
subst 561 484 486 588 240
= 1 560
= 560 350
= 559 1
+ 0 48
+ 0 244
= 594 2
spec 49 1 240
refl 593
law 597
subst 595 48 0 596 598
+ 1 244
= 559 600
refl 481
law 602
subst 601 296 0 400 603
subst 592 593 281 599 604
subst 592 281 0 395 605
refl 482
law 607
subst 591 481 0 606 608
subst 561 281 0 395 609
subst 590 482 0 610 608
subst 500 482 486 589 611
mp 487 558 612
intro 613
+ 353 244
+ 615 0
+ 48 490
+ 617 51
= 616 618
subst 619 5 0 240 240
mp 485 614 620
mp 292 240 621
intro 622
mp 274 480 623
intro 624
dne 625
subst 269 0 17 273 626
intro 627
+ 119 61
+ 629 0
+ 468 490
+ 631 51
= 630 632
subst 633 17 0 240 240
mp 248 628 634
intro 635
* 17 98
= 637 0
= 245 0
imp 156 212
imp 639 640
spec 199 17 240
spec 641 98 642
* 98 113
= 644 1
* 98 17
* 113 98
= 1 647
spec 437 17 438
refl 646
law 650
subst 648 646 637 649 651
subst 645 646 0 240 652
mp 638 643 653
mp 213 654 240
mp 241 636 655
mp 239 240 656
intro 657
+ 244 67
+ 659 0
+ 66 48
+ 661 51
= 660 662
= 258 227
imp 664 80
imp 155 665
imp 666 80
imp 667 80
= 251 219
imp 669 80
imp 226 670
imp 671 80
imp 668 672
imp 673 80
imp 218 674
imp 675 80
imp 676 80
all 677
imp 678 80
subst 352 98 0 240 361
= 281 220
imp 681 80
imp 155 682
imp 683 80
imp 684 80
= 275 228
imp 686 80
imp 226 687
imp 688 80
imp 685 689
imp 690 80
imp 218 691
imp 692 80
imp 693 80
all 694
imp 695 80
* 17 0
+ 244 697
+ 698 0
+ 66 293
+ 700 51
= 699 701
+ 66 51
= 0 703
s 66
= 0 705
s 646
= 201 707
imp 708 80
all 709
imp 710 80
spec 502 705 503
spec 205 66 240
mp 711 712 713
+ 646 51
= 715 1
+ 51 465
= 1 707
= 707 1
+ 465 51
+ 637 1
+ 1 637
= 721 722
spec 15 465 240
spec 723 51 724
s 465
+ 637 51
= 1 727
= 727 1
+ 465 0
s 730
+ 637 0
s 732
= 733 157
add0 465
law 735
refl 731
law 737
subst 734 730 465 736 738
addS 465 0
law 740
subst 729 731 726 739 741
refl 720
law 743
subst 728 720 726 742 744
= 707 157
= 245 509
spec 63 17 240
spec 747 5 748
refl 705
law 750
subst 746 66 465 749 751
subst 719 726 720 745 752
subst 719 720 717 725 753
subst 718 705 717 754 751
= 715 391
refl 703
law 757
subst 756 66 465 749 758
subst 716 720 717 725 759
subst 716 717 705 755 760
subst 500 703 705 761 240
mp 706 714 762
intro 763
dne 764
intro 765
+ 386 296
+ 767 0
= 768 1
+ 646 293
+ 770 51
= 771 1
= 1 715
subst 773 703 717 760 758
= 771 391
= 770 1
+ 465 293
+ 637 293
= 778 721
refl 777
law 780
subst 779 293 0 430 781
= 770 434
refl 700
law 784
subst 783 66 465 749 785
subst 776 777 730 782 786
subst 776 730 465 736 787
refl 701
law 789
subst 775 700 465 788 790
subst 772 720 717 725 791
subst 772 717 703 774 792
subst 769 701 703 793 240
= 1 768
= 768 350
= 767 1
+ 0 697
= 396 2
mul0 17
law 800
refl 798
law 802
subst 799 697 0 801 803
+ 1 296
= 767 805
refl 698
law 807
subst 806 244 0 406 808
subst 797 798 281 804 809
subst 797 281 0 395 810
refl 699
law 812
subst 796 698 0 811 813
subst 769 281 0 395 814
subst 795 699 0 815 813
subst 500 699 703 794 816
mp 704 766 817
intro 818
+ 386 245
+ 820 0
+ 646 48
+ 822 51
= 821 823
subst 824 1 0 240 240
mp 702 819 825
intro 826
mp 155 827 477
mp 696 240 828
intro 829
+ 293 67
+ 831 0
+ 697 48
+ 833 51
= 832 834
= 67 51
+ 214 1
= 837 214
imp 838 80
all 839
imp 840 80
= 51 0
+ 17 51
= 281 843
imp 844 80
imp 842 845
imp 846 80
imp 847 80
= 51 51
+ 17 0
= 275 850
imp 851 80
imp 849 852
imp 853 80
imp 848 854
imp 855 80
imp 841 856
imp 857 80
spec 694 51 240
+ 214 0
= 860 214
spec 839 0 240
= 860 1
+ 321 0
add0 321
law 865
= 860 350
refl 860
law 868
subst 867 214 321 340 869
subst 863 864 321 866 870
subst 863 321 214 343 871
mp 861 862 872
intro 873
mp 841 240 874
refl 51
law 876
mp 849 240 877
= 275 350
= 245 51
= 98 51
imp 880 881
spec 210 17 240
spec 882 1 883
mp 836 884 240
subst 270 17 51 885 272
= 275 1
= 1 327
refl 327
law 889
subst 888 327 51 331 890
subst 887 51 327 891 365
subst 879 51 17 886 892
mp 851 878 893
intro 894
intro 895
mp 855 875 896
intro 897
mp 858 859 898
intro 899
intro 900
= 121 1
+ 293 121
+ 903 0
= 904 1
+ 296 244
+ 906 51
= 907 1
= 907 391
= 906 1
= 906 600
refl 833
law 912
subst 911 697 0 801 913
subst 910 593 281 599 914
subst 910 281 0 395 915
refl 834
law 917
subst 909 833 0 916 918
subst 908 275 51 365 919
subst 905 834 51 920 240
= 1 904
+ 468 0
add0 468
law 924
= 904 350
= 903 1
+ 0 468
spec 3 468 240
+ 0 67
+ 0 121
= 931 2
spec 747 1 748
refl 930
law 934
subst 932 67 468 933 935
+ 1 121
= 903 937
refl 831
law 939
subst 938 293 0 430 940
subst 927 930 928 936 941
subst 927 928 468 929 942
refl 832
law 944
subst 926 831 468 943 945
subst 905 923 468 925 946
subst 922 832 468 947 945
subst 902 468 832 948 933
subst 902 832 51 921 949
mp 836 901 950
intro 951
+ 48 121
+ 953 0
+ 245 244
+ 955 51
= 954 956
subst 957 5 0 240 240
mp 835 952 958
mp 696 240 959
intro 960
mp 274 830 961
intro 962
dne 963
subst 679 0 98 680 964
intro 965
+ 468 121
+ 967 0
+ 646 61
+ 969 51
= 968 970
subst 971 98 0 240 240
mp 663 966 972
mp 239 240 973
intro 974
mp 213 658 975
intro 976
dne 977
intro 978
intro 979
intro 980
gen 981
gen 982
gen 983
gen 984
intro 985
= 201 17
imp 987 80
all 988
imp 989 80
= 25 51
imp 991 80
all 992
imp 993 80
= 8 98
imp 995 80
all 996
imp 997 80
= 17 1
imp 998 999
imp 107 1000
spec 178 5 240
spec 1001 51 1002
+ 66 1
= 1004 51
imp 1005 80
all 1006
imp 1007 80
= 25 66
imp 1009 80
all 1010
imp 1011 80
= 99 646
imp 1013 80
all 1014
imp 1015 80
+ 646 1
= 1017 5
imp 1018 80
all 1019
imp 1020 80
imp 1021 107
imp 1016 1022
= 114 17
imp 1024 80
all 1025
imp 1026 80
= 114 5
imp 1028 80
all 1029
imp 1030 80
imp 94 1031
imp 1027 1032
all 1033
spec 111 5 240
spec 1034 56 1035
spec 1023 51 1036
* 17 51
+ 1038 1
= 1039 66
imp 1040 80
all 1041
imp 1042 80
= 25 1038
imp 1044 80
all 1045
imp 1046 80
* 98 51
= 99 1048
imp 1049 80
all 1050
imp 1051 80
+ 1048 1
= 1053 5
imp 1054 80
all 1055
imp 1056 80
imp 1057 107
imp 1052 1058
* 5 51
spec 1034 1060 1035
spec 1059 56 1061
= 5 1060
imp 999 107
spec 96 5 240
spec 1064 1060 1065
= 1 1038
spec 53 5 240
refl 1060
law 1069
subst 1067 1060 5 1068 1070
mp 1063 1066 1071
mp 1047 1062 1072
= 25 17
imp 1074 80
all 1075
imp 1076 80
= 99 98
imp 1078 80
all 1079
imp 1080 80
= 1053 121
imp 1082 80
all 1083
imp 1084 80
imp 499 1085
imp 1081 1086
= 114 113
imp 1088 80
all 1089
imp 1090 80
= 120 490
imp 1092 80
all 1093
imp 1094 80
imp 94 1095
imp 1091 1096
all 1097
+ 249 1
= 1099 98
imp 1100 80
all 1101
imp 1102 80
* 249 17
+ 1104 1
= 1105 121
imp 1106 80
all 1107
imp 1108 80
imp 94 1109
imp 1103 1110
all 1111
all 1112
spec 130 5 240
spec 1113 5 1114
spec 1098 51 1115
spec 1087 1 1116
spec 83 5 240
mp 1077 1117 1118
imp 501 499
imp 88 1120
spec 174 0 240
spec 1121 1 1122
spec 88 1 240
mp 88 1123 1124
= 201 51
imp 1126 80
all 1127
imp 1128 80
spec 502 51 503
spec 205 0 240
mp 1129 1130 1131
* 5 0
subst 836 1 0 240 240
= 1 697
mul0 5
law 1136
refl 1133
law 1138
subst 1135 1133 0 1137 1139
subst 500 1133 51 1134 1140
mp 311 1132 1141
intro 1142
subst 155 0 1 240 348
mp 155 1143 1144
intro 1145
mp 501 1125 1146
mp 499 1119 1147
mp 1043 1073 1148
mp 1012 1037 1149
= 66 1
imp 1151 1021
spec 96 56 240
spec 1152 51 1153
mp 207 1154 240
mp 1008 1150 1155
mp 994 1003 1156
= 0 5
imp 1158 80
= 2 17
imp 1160 80
all 1161
imp 1162 80
spec 1121 5 1122
spec 88 5 240
mp 1163 1164 1165
= 61 51
subst 1167 5 0 240 240
= 1 244
refl 48
law 1170
subst 1169 48 0 596 1171
subst 500 48 51 1168 1172
mp 311 1132 1173
intro 1174
subst 155 0 5 240 348
mp 196 1175 1176
intro 1177
mp 1159 1166 1178
mp 990 1157 1179
intro 1180
gen 1181
gen 1182
mp 211 986 1183
intro 1184
imp 88 205
spec 139 0 240
spec 1186 1 1187
mp 88 1188 1124
gen 1189
mp 206 1185 1190
intro 1191
spec 162 1 240
mp 156 1193 240
* 0 157
= 184 1195
* 98 157
= 1197 1195
imp 1198 212
* 113 157
= 1200 185
= 113 5
imp 1201 1202
all 1203
spec 193 17 240
spec 1204 0 1205
spec 1199 1 1206
mp 1196 1207 240
intro 1208
* 98 6
= 1210 1
= 646 1
* 0 6
= 1 1213
spec 49 157 240
refl 1195
law 1216
subst 1214 1195 0 1215 1217
subst 1212 0 1195 1218 240
= 1210 245
= 1 17
refl 5
law 1222
subst 1221 5 157 240 1223
refl 184
law 1225
subst 1220 157 5 1224 1226
subst 1211 66 1195 1219 1227
mp 1196 1209 1228
mp 241 240 1229
intro 1230
gen 1231
mp 160 1194 1232
intro 1233
dne 1234
intro 1235
intro 1236
gen 1237
gen 1238
mp 200 1192 1239
intro 1240
imp 103 80
= 185 184
= 25 98
imp 1244 80
all 1245
imp 1246 80
= 99 113
imp 1248 80
all 1249
imp 1250 80
= 184 1197
= 17 98
imp 1252 1253
imp 1251 1254
= 1197 185
= 98 5
imp 1256 1257
imp 1027 1258
all 1259
spec 190 5 240
spec 1260 17 1261
spec 1255 1 1262
imp 1031 80
= 8 113
imp 1265 80
all 1266
imp 1267 80
imp 1264 1268
spec 170 17 240
spec 1269 5 1270
mp 1242 1271 240
mp 1247 1263 1272
= 1 1210
subst 1274 184 185 240 1226
mp 1243 1273 1275
subst 1221 5 17 1276 1223
mp 37 240 1277
intro 1278
= 1197 184
= 98 17
imp 1280 1281
imp 118 1282
= 1099 17
imp 1284 80
all 1285
imp 1286 80
imp 1287 1203
all 1288
spec 190 17 240
spec 1289 5 1290
spec 1283 1 1291
mp 103 1292 240
mp 186 1293 240
mp 37 240 1294
intro 1295
mp 1242 1279 1296
intro 1297
dne 1298
intro 1299
gen 1300
gen 1301
gen 1302
mp 194 1241 1303
intro 1304
* 1 6
= 1306 0
= 113 1
= 113 114
= 1 5
refl 1
law 1311
subst 1310 1 0 240 1312
= 1 219
add0 98
law 1315
refl 228
law 1317
subst 1314 228 98 1316 1318
subst 1309 0 1 1313 1319
subst 1308 99 17 240 1320
intro 1321
+ 61 1
= 1323 0
+ 465 1
= 1325 0
imp 1326 155
spec 182 61 240
spec 1327 1 1328
+ 465 5
= 1330 1
* 5 132
= 1 1332
mulS 1 5
law 1334
refl 1306
law 1336
subst 1333 1306 1323 1335 1337
subst 1331 1306 0 240 1338
mp 1324 1329 1339
mp 155 1322 1340
intro 1341
+ 1210 1306
+ 1210 0
= 1343 1344
+ 1 1332
= 1346 350
= 1332 0
imp 1347 1348
s 98
* 17 1350
+ 1 1351
= 1352 13
= 1351 5
imp 1353 1354
all 1355
spec 46 1306 240
spec 1356 0 1357
spec 1349 1210 1358
* 113 132
+ 1360 1332
= 1361 1
* 99 6
+ 113 5
* 1364 132
= 1365 1
* 17 6
* 98 132
= 1368 1
+ 1360 0
= 1 1370
add0 1210
law 1372
refl 1344
law 1374
subst 1371 1344 1210 1373 1375
= 1 1360
refl 1210
law 1378
subst 1377 1210 1367 240 1379
subst 1369 1210 1344 1376 1380
* 1 132
= 1365 1382
refl 1363
law 1384
subst 1383 99 17 240 1385
subst 1366 1367 1344 1381 1386
+ 417 98
+ 61 1388
+ 1 1389
= 1 1365
+ 1 98
+ 51 5
* 1392 1393
+ 5 113
+ 51 17
* 1395 1396
= 1397 1
+ 1 61
+ 1399 1388
+ 5 465
+ 1401 1
+ 5 1325
= 1402 1403
spec 23 1 240
spec 22 61 1405
spec 1404 1388 1406
* 1 1393
* 98 1393
+ 1408 1409
* 5 1396
* 113 1396
+ 1411 1412
= 1413 1
+ 1399 1409
+ 1401 1412
= 1416 1402
= 1412 1
+ 98 417
+ 1 113
= 114 1420
spec 15 98 240
spec 1421 417 1422
+ 1048 121
* 113 51
+ 1425 119
= 1426 1
+ 98 121
+ 113 119
= 1429 114
refl 1428
law 1431
subst 1430 121 417 439 1432
+ 1 119
= 1426 1434
spec 53 98 240
refl 1424
law 1437
subst 1435 1048 98 1436 1438
subst 1427 1428 1419 1433 1439
* 113 201
+ 1425 353
= 1441 1442
* 249 8
* 249 5
* 249 1
+ 1445 1446
= 1444 1447
all 1448
spec 71 98 240
spec 1449 51 1450
spec 1443 5 1451
subst 1418 1424 1419 1440 1452
subst 1418 1419 1388 1423 1453
refl 1415
law 1455
subst 1417 1409 1388 1454 1456
+ 1 1412
= 1413 1458
= 1411 1
+ 52 61
+ 1060 465
+ 1 465
= 1462 1463
spec 53 1 240
refl 1461
law 1466
subst 1464 52 1 1465 1467
* 5 201
+ 1060 56
= 1469 1470
spec 71 1 240
spec 70 51 1472
spec 1471 5 1473
subst 1460 1461 1399 1468 1474
refl 1410
law 1476
subst 1459 1408 1399 1475 1477
subst 1414 1415 1400 1457 1478
* 1395 1
+ 56 353
= 1480 1481
spec 77 1 240
spec 76 98 1483
spec 1482 1393 1484
subst 1398 1410 1400 1479 1485
subst 1398 1400 1390 1407 1486
* 1392 6
* 1395 132
= 1489 1480
= 132 1
= 25 42
spec 15 5 240
spec 1492 51 1493
= 1 843
= 843 1
s 258
s 850
= 1498 157
add0 5
law 1500
refl 1497
law 1502
subst 1499 258 5 1501 1503
addS 5 0
law 1505
subst 1496 1497 6 1504 1506
refl 251
law 1508
subst 1495 251 6 1507 1509
subst 1491 251 1393 1494 1510
refl 1488
law 1512
subst 1490 6 1393 1511 1513
spec 1421 1 1422
subst 1383 99 1392 1515 1385
subst 1366 1488 1394 1514 1516
subst 1366 1394 1390 1487 1517
subst 1391 1363 1390 1518 1385
+ 1388 1399
+ 425 113
+ 1521 1401
= 1522 1
+ 61 98
+ 1 1524
+ 417 1525
+ 465 113
+ 5 1527
+ 425 1528
= 1529 1
+ 417 1524
+ 1 1531
+ 425 1527
+ 5 1533
= 1534 8
+ 425 1325
+ 465 427
= 1536 1537
* 98 249
+ 1539 8
+ 1539 1
+ 5 1541
= 1540 1542
all 1543
spec 34 417 240
spec 1544 61 1545
spec 1538 98 1546
refl 1532
law 1548
subst 1535 1531 1389 1547 1549
+ 425 8
+ 5 427
= 1551 1552
spec 1544 1 1545
spec 1553 1524 1554
subst 1530 1532 1390 1550 1555
+ 98 1399
+ 417 1557
+ 113 1401
+ 425 1559
= 1560 427
= 1559 1
+ 98 61
+ 1 1563
+ 113 465
+ 5 1565
= 1566 8
spec 1421 61 1422
refl 1564
law 1569
subst 1567 1563 1524 1568 1570
+ 113 8
+ 5 114
= 1572 1573
+ 249 8
+ 5 1099
= 1575 1576
all 1577
spec 34 98 240
spec 1578 1 1579
spec 1574 61 1580
subst 1562 1564 1525 1571 1581
refl 1558
law 1583
subst 1561 1557 1525 1582 1584
+ 1521 1
+ 425 114
= 1586 1587
+ 1539 5
+ 1589 1
= 1590 1540
all 1591
spec 23 417 240
spec 1592 98 1593
spec 1588 1399 1594
subst 1523 1558 1526 1585 1595
subst 1523 1526 1390 1556 1596
+ 1388 1306
+ 1521 1332
= 1599 1586
= 1332 1
= 1332 56
subst 1602 6 1393 1511 1337
subst 1601 1408 1399 1475 1603
refl 1598
law 1605
subst 1600 1306 1399 1604 1606
= 1361 1346
= 1360 1
= 1360 353
subst 1610 6 1393 1511 1379
subst 1609 1409 1388 1454 1611
refl 1343
law 1613
subst 1608 1210 1388 1612 1614
subst 1362 1598 1520 1607 1615
subst 1362 1520 1390 1597 1616
subst 1362 1390 1363 1519 1617
subst 1362 1363 1344 1387 1618
mp 1345 1359 1619
mp 1307 1342 1620
mp 1281 240 1621
intro 1622
gen 1623
mp 102 240 1624
intro 1625
dne 1626
intro 1627
intro 1628
gen 1629
gen 1630
gen 1631
mp 191 1305 1632
intro 1633
+ 5 157
= 1635 0
= 157 0
imp 1636 1637
imp 181 1638
all 1639
= 350 0
imp 1641 305
ind 181
intro 348
mp 1642 1643 1644
= 9 0
nz 8
law 1647
s 18
= 1649 1
+ 17 6
= 1 1651
addS 5 1
law 1653
refl 1635
law 1655
subst 1652 1635 9 1654 1656
subst 1650 1635 0 240 1657
mp 1646 1648 1658
intro 1659
dne 1660
intro 1661
intro 1662
gen 1663
mp 1640 1645 1664
gen 1665
mp 183 1634 1666
intro 1667
= 133 17
imp 1669 80
all 1670
imp 1671 80
spec 145 5 240
+ 1350 1
= 1674 17
imp 1675 80
all 1676
imp 1677 80
= 1674 5
imp 1679 80
all 1680
imp 1681 80
imp 94 1682
imp 1678 1683
s 113
+ 1685 1
= 1686 17
imp 1687 80
all 1688
imp 1689 80
= 1686 5
imp 1691 80
all 1692
imp 1693 80
imp 94 1694
imp 1690 1695
all 1696
spec 111 6 240
spec 1697 1 1698
spec 1684 5 1699
imp 999 80
imp 1701 1682
imp 107 1702
spec 174 5 240
spec 1703 1 1704
mp 94 1705 240
mp 151 1706 240
mp 150 1700 1707
mp 168 1708 240
mp 1672 1673 1709
intro 1710
dne 1711
intro 1712
intro 1713
gen 1714
gen 1715
mp 179 1668 1716
intro 1717
= 1686 98
imp 1719 80
all 1720
imp 1721 80
spec 1720 1 240
+ 1685 5
= 1724 1
+ 98 5
+ 113 17
= 1 1727
refl 1726
law 1729
subst 1728 1726 17 240 1730
subst 270 17 1726 1731 272
= 1724 114
+ 51 1392
+ 98 157
+ 113 6
= 1 1736
= 1736 1
+ 98 201
+ 113 1393
= 1740 1
+ 51 99
+ 51 1364
= 1743 201
refl 1742
law 1745
subst 1744 99 1392 1515 1746
+ 113 201
+ 51 114
= 1748 1749
spec 1578 51 1579
spec 1750 1 1751
subst 1741 1742 1734 1747 1752
= 1736 114
= 6 1
spec 15 1 240
spec 14 51 1756
= 1 251
= 251 1
s 350
= 1497 157
add0 1
law 1762
refl 1760
law 1764
subst 1761 350 1 1763 1765
addS 1 0
law 1767
subst 1759 1760 157 1766 1768
refl 391
law 1770
subst 1758 391 157 1769 1771
subst 1755 391 201 1757 1772
refl 1735
law 1774
subst 1754 157 201 1773 1775
subst 1738 1739 1734 1753 1776
subst 1737 1735 1734 1777 1775
+ 51 98
+ 1779 1
+ 51 113
+ 1781 5
= 1782 1
+ 1781 1
= 1784 1749
+ 1393 1
+ 51 8
= 1786 1787
all 1788
spec 23 51 240
spec 1789 98 1790
spec 1785 1 1791
subst 1783 1742 1734 1747 1792
= 1724 13
= 1685 1
spec 1421 51 1422
= 1 227
= 227 1
s 228
s 219
= 1800 157
refl 1799
law 1802
subst 1801 228 98 1316 1803
addS 98 0
law 1805
subst 1798 1799 1350 1804 1806
refl 220
law 1808
subst 1797 220 1350 1807 1809
subst 1795 220 1779 1796 1810
refl 1674
law 1812
subst 1794 1350 1779 1811 1813
subst 1725 1780 1734 1793 1814
subst 1725 1734 1735 1778 1815
subst 1733 157 5 1224 1816
subst 1725 1726 17 1732 1817
mp 1675 1723 1818
intro 1819
mp 1722 240 1820
intro 1821
gen 1822
mp 160 1194 1823
intro 1824
dne 1825
mp 1678 240 1826
intro 1827
= 98 1
= 98 99
= 1 228
add0 17
law 1832
refl 850
law 1834
subst 1831 850 17 1833 1835
subst 1830 0 1 1313 1836
subst 1829 25 5 240 1837
mp 37 240 1838
intro 1839
dne 1840
mp 1678 240 1841
intro 1842
mp 156 1828 1843
intro 1844
dne 1845
mp 1678 240 1846
intro 1847
gen 1848
mp 93 240 1849
intro 1850
dne 1851
intro 1852
intro 1853
gen 1854
gen 1855
mp 175 1718 1856
intro 1857
imp 150 80
= 8 132
imp 1860 80
all 1861
imp 1862 80
imp 1859 1863
all 1864
imp 170 1865
all 1866
imp 88 80
imp 180 80
all 1869
imp 1870 80
imp 1868 1871
all 1872
ind 170
mp 88 240 1124
intro 1875
dne 1876
intro 1877
gen 1878
mp 1873 1874 1879
= 25 1350
imp 1881 80
all 1882
imp 1883 80
= 8 1685
imp 1885 80
all 1886
imp 1887 80
spec 139 1 240
spec 138 17 1889
imp 107 80
spec 1269 1 240
= 1686 6
imp 1893 80
all 1894
imp 1895 80
imp 1031 1896
spec 139 17 240
spec 1897 1 1898
mp 107 1899 240
subst 1694 157 5 1224 1900
mp 1678 240 1901
intro 1902
mp 1891 1892 1903
mp 998 1890 1904
subst 1888 157 5 1224 1905
mp 1884 240 1906
intro 1907
gen 1908
mp 160 1194 1909
intro 1910
dne 1911
mp 1863 240 1912
intro 1913
= 8 1350
imp 1915 80
all 1916
imp 1917 80
spec 88 6 240
subst 1918 0 1 1313 1919
mp 1863 240 1920
intro 1921
mp 156 1914 1922
intro 1923
dne 1924
intro 1925
gen 1926
intro 1927
gen 1928
mp 1867 1880 1929
mp 171 1858 1930
intro 1931
imp 1637 80
= 6 157
imp 1934 80
all 1935
imp 1936 80
imp 1933 1937
imp 162 1938
all 1939
imp 305 80
= 0 157
imp 1942 80
all 1943
imp 1944 80
imp 1941 1945
ind 162
intro 349
dne 1948
intro 1949
mp 1946 1947 1950
= 157 157
spec 1935 1 240
refl 157
law 1954
mp 1952 1953 1955
intro 1956
intro 1957
intro 1958
gen 1959
mp 1940 1951 1960
mp 163 1932 1961
intro 1962
mp 150 1700 240
spec 96 1 240
spec 95 5 1965
subst 1221 5 1 240 1223
mp 1310 1966 1967
mp 168 1964 1968
mp 1672 1673 1969
intro 1970
intro 1971
gen 1972
gen 1973
mp 154 1963 1974
intro 1975
nz 1
law 1977
= 1635 258
+ 1 6
= 1980 350
= 6 0
imp 1981 1982
+ 1 132
= 1984 13
= 132 5
imp 1985 1986
all 1987
spec 46 157 240
spec 1988 0 1989
spec 1983 5 1990
= 1651 1
+ 132 5
= 1993 1
= 1 850
refl 258
law 1996
subst 1995 258 5 1501 1997
subst 1994 5 258 1998 240
+ 51 13
= 1 1993
+ 1396 5
= 2002 1
+ 51 18
= 2004 201
spec 1492 1 1493
refl 1787
law 2007
subst 2005 8 13 2006 2008
+ 1396 1
+ 51 25
= 2010 2011
spec 1789 5 1790
spec 2012 1 2013
subst 2003 1787 2000 2009 2014
= 1993 13
refl 7
law 2017
subst 2016 6 1393 1511 2018
subst 1994 1786 2000 2015 2019
subst 2001 7 2000 2020 2018
+ 5 201
+ 17 1393
= 2023 1
+ 17 201
= 2025 2011
+ 98 8
+ 5 99
= 2027 2028
all 2029
spec 34 5 240
spec 2030 51 2031
spec 2026 1 2032
subst 2024 1787 2000 2009 2033
= 1651 25
subst 2035 157 201 1773 1656
subst 1992 2022 2000 2034 2036
subst 1992 2000 7 2021 2037
subst 1992 7 258 1999 2038
mp 1979 1991 2039
mp 1637 1978 2040
mp 80 240 2041
intro 2042
gen 2043
mp 143 240 2044
intro 2045
dne 2046
intro 2047
gen 2048
mp 146 1976 2049
intro 2050
= 1674 132
imp 2052 80
all 2053
imp 2054 80
spec 2053 1 240
+ 1350 5
= 2057 157
= 1 1726
refl 25
law 2060
subst 2059 25 5 240 2061
subst 1221 5 25 2062 1223
= 2057 1
+ 51 42
s 25
s 1726
= 1 2067
= 2067 1
+ 42 51
+ 5 98
+ 2071 51
= 2072 1
+ 1 1396
= 2022 1787
spec 34 1 240
spec 33 51 2076
spec 2075 17 2077
+ 1 843
+ 5 220
= 2080 8
= 99 1392
spec 15 17 240
spec 2082 51 2083
refl 2079
law 2085
subst 2081 843 1396 2084 2086
+ 2071 1
= 2088 2028
spec 22 17 1405
spec 2089 51 2090
subst 2073 2079 2074 2087 2091
subst 2073 2074 2065 2078 2092
s 42
= 1 2072
+ 42 0
s 2096
+ 2071 0
s 2098
= 2099 157
add0 42
law 2101
refl 2097
law 2103
subst 2100 2096 42 2102 2104
addS 42 0
law 2106
subst 2073 2097 2094 2105 2107
refl 2070
law 2109
subst 2095 2070 2094 2108 2110
= 2067 157
spec 2082 1 2083
refl 2066
law 2114
subst 2112 25 42 2113 2115
subst 2069 2094 2070 2111 2116
subst 2069 2070 2065 2093 2117
subst 2068 2066 2065 2118 2115
+ 1779 5
= 2120 1
+ 51 1726
= 2122 201
refl 2011
law 2124
subst 2123 25 42 2113 2125
= 1780 1742
spec 1789 17 1790
spec 2127 1 2128
subst 2121 2011 2065 2126 2129
= 2057 13
= 1350 1
= 1 220
= 220 1
= 1799 157
refl 1498
law 2136
subst 2135 850 17 1833 2137
addS 17 0
law 2139
subst 2134 1498 132 2138 2140
refl 843
law 2142
subst 2133 843 132 2141 2143
subst 2132 843 1396 2084 2144
refl 133
law 2146
subst 2131 132 1396 2145 2147
subst 2064 2010 2065 2130 2148
subst 2064 2065 2066 2119 2149
subst 2058 25 5 2063 2150
mp 134 2056 2151
intro 2152
mp 2055 240 2153
intro 2154
gen 2155
mp 93 240 2156
intro 2157
dne 2158
intro 2159
gen 2160
gen 2161
mp 140 2051 2162
intro 2163
* 249 98
+ 2165 1
= 2166 119
imp 2167 80
all 2168
imp 2169 80
v n6
* 2171 113
+ 2172 1
= 2173 2165
imp 2174 80
all 2175
imp 2176 80
+ 417 353
+ 2165 2178
= 2179 119
spec 2175 2178 240
+ 425 61
+ 2172 2182
= 2183 509
+ 249 5
= 1 249
+ 2171 17
= 1 2187
refl 2185
law 2189
subst 2188 2185 113 240 2190
refl 113
law 2192
subst 2186 113 2185 2191 2193
* 2187 5
+ 425 2195
+ 2172 2196
* 2187 1
= 2197 2198
= 1 1364
refl 99
law 2201
subst 2200 99 17 240 2202
subst 270 17 99 2203 272
= 2197 1
* 1 249
+ 417 1539
+ 2206 2207
+ 61 2208
* 2185 99
* 2187 1364
= 1 2211
= 2211 1
+ 5 249
* 2214 1392
+ 17 2171
* 2216 1395
= 2217 1
+ 61 417
+ 2206 1539
+ 2219 2220
+ 465 425
* 5 2171
* 113 2171
+ 2223 2224
+ 2222 2225
= 2226 1
+ 417 2220
+ 61 2228
+ 425 2225
+ 465 2230
= 2231 1325
+ 2223 1
+ 425 2233
+ 2223 427
= 2234 2235
spec 1544 2206 1545
spec 2236 1539 2237
refl 2229
law 2239
subst 2232 2228 2208 2238 2240
+ 2222 1
= 2242 1537
+ 637 5
+ 2244 1
+ 637 8
= 2245 2246
all 2247
spec 23 61 240
spec 2248 417 2249
spec 2243 2220 2250
subst 2227 2229 2209 2241 2251
* 5 1392
* 249 1392
+ 2253 2254
* 17 1395
* 2171 1395
+ 2256 2257
= 2258 1
+ 2219 2254
+ 2222 2257
= 2261 2242
= 2257 1
+ 1446 2165
* 2171 5
+ 2265 2172
= 2266 1
+ 2206 2165
+ 2223 2172
= 2269 2233
* 2171 1
* 1 2171
= 2271 2272
spec 63 249 240
spec 2273 98 2274
refl 2268
law 2276
subst 2270 2165 1539 2275 2277
+ 1 2172
= 2266 2279
spec 2273 1 2274
refl 2264
law 2282
subst 2280 1446 2206 2281 2283
subst 2267 2268 2220 2278 2284
* 2171 8
+ 2265 2271
= 2286 2287
v n7
* 2289 8
* 2289 5
* 2289 1
+ 2291 2292
= 2290 2293
all 2294
spec 71 249 240
spec 2295 1 2296
spec 2288 98 2297
subst 2263 2264 2220 2285 2298
refl 2260
law 2300
subst 2262 2254 2220 2299 2301
+ 1 2257
= 2258 2303
= 2256 1
+ 56 417
+ 66 425
+ 1 425
= 2307 2308
refl 2306
law 2310
subst 2309 56 61 471 2311
* 98 8
+ 121 245
= 2313 2314
all 2315
spec 71 5 240
spec 2316 1 2317
spec 69 98 2318
subst 2305 2306 2219 2312 2319
refl 2255
law 2321
subst 2304 2253 2219 2320 2322
subst 2259 2260 2221 2302 2323
* 2216 1
+ 67 2271
= 2325 2326
* 1726 1
+ 245 56
= 2328 2329
all 2330
spec 77 5 240
spec 2331 249 2332
spec 2327 1392 2333
subst 2218 2255 2221 2324 2334
subst 2218 2221 2209 2252 2335
* 2214 99
* 2216 1364
= 2338 2325
refl 2337
law 2340
subst 2339 99 1392 1515 2341
* 1 1364
= 2211 2343
+ 2171 1
+ 1 2171
= 2345 2346
spec 15 249 240
spec 2347 5 2348
refl 2210
law 2350
subst 2344 2185 2214 2349 2351
subst 2213 2337 2215 2342 2352
subst 2213 2215 2209 2336 2353
subst 2212 2210 2209 2354 2351
+ 2206 417
+ 61 2356
+ 1539 2357
+ 2223 425
+ 465 2359
+ 2224 2360
= 2361 1
+ 1539 2356
+ 61 2363
+ 2224 2359
+ 465 2365
= 2366 1325
= 2365 1
+ 1539 417
+ 2206 2369
+ 2224 425
+ 2223 2371
= 2372 2233
+ 2224 1
+ 1 2224
= 2374 2375
spec 15 1539 240
spec 2376 417 2377
refl 2370
law 2379
subst 2373 2369 2207 2378 2380
+ 2224 2233
+ 2223 2374
= 2382 2383
* 249 2289
+ 2385 8
+ 2385 1
+ 5 2387
= 2386 2388
all 2389
spec 34 1539 240
spec 2390 2206 2391
spec 2384 417 2392
subst 2368 2370 2208 2381 2393
refl 2364
law 2395
subst 2367 2363 2208 2394 2396
+ 2224 1325
+ 465 2374
= 2398 2399
spec 2390 61 2391
spec 2400 2356 2401
subst 2362 2364 2209 2397 2402
* 2185 1
+ 417 2404
+ 1539 2405
+ 2224 2196
= 2407 2374
= 2196 1
+ 61 2206
+ 417 2410
+ 465 2223
+ 425 2412
= 2413 1
+ 417 2206
+ 61 2415
+ 425 2223
+ 465 2417
= 2418 1325
= 427 2308
spec 15 417 240
spec 2420 2206 2421
refl 2416
law 2423
subst 2419 2415 2356 2422 2424
spec 1538 2206 1546
subst 2414 2416 2357 2425 2426
= 2196 427
= 2195 1
* 2214 1
* 2216 5
= 2431 1
+ 56 1446
+ 66 2265
= 2434 1
+ 61 1446
+ 465 2265
= 2437 1325
refl 2436
law 2439
subst 2438 1446 2206 2281 2440
+ 1 2265
= 2434 2442
refl 2433
law 2444
subst 2443 56 61 471 2445
subst 2435 2436 2410 2441 2446
spec 2327 1 2333
subst 2432 2433 2410 2447 2448
= 2195 61
refl 2404
law 2451
subst 2450 2185 2214 2349 2452
subst 2429 2430 2410 2449 2453
refl 2405
law 2455
subst 2428 2404 2410 2454 2456
subst 2409 2411 2357 2427 2457
refl 2406
law 2459
subst 2408 2405 2357 2458 2460
+ 1 2196
= 2197 2462
+ 2165 2405
refl 2464
law 2465
subst 2463 2165 1539 2275 2466
subst 2205 2406 2358 2461 2467
subst 2205 2358 2209 2403 2468
subst 2205 2209 2210 2355 2469
subst 2199 99 17 2204 2470
subst 2184 2185 113 2194 2471
mp 2180 2181 2472
intro 2473
mp 2177 240 2474
intro 2475
gen 2476
mp 102 240 2477
intro 2478
dne 2479
mp 2170 240 2480
intro 2481
gen 2482
mp 117 240 2483
intro 2484
dne 2485
intro 2486
intro 2487
gen 2488
gen 2489
gen 2490
gen 2491
mp 131 2164 2492
intro 2493
= 1572 17
spec 1101 8 240
+ 249 18
= 2497 1
= 2497 13
+ 249 17
= 1 2500
refl 1364
law 2502
subst 2501 1364 98 240 2503
subst 352 98 1364 2504 361
+ 1 1395
+ 1364 1
+ 2500 5
= 1 2508
= 2508 1
+ 1395 1
+ 17 249
+ 2512 5
= 2513 1
+ 5 1420
spec 2030 1 2031
spec 32 113 2516
+ 17 2185
= 2518 25
+ 1 249
= 1099 2520
spec 15 113 240
spec 2521 1 2522
refl 1573
law 2524
subst 2519 114 1420 2523 2525
+ 2512 1
+ 17 1099
= 2527 2528
+ 1726 1
= 2530 2027
all 2531
spec 23 5 240
spec 2532 113 2533
spec 2529 1 2534
subst 2514 1573 2515 2526 2535
subst 2514 2515 2506 2517 2536
= 2508 13
spec 2521 5 2522
refl 2507
law 2540
subst 2538 1364 1395 2539 2541
subst 2510 2511 2506 2537 2542
subst 2509 2507 2506 2543 2541
+ 113 13
+ 5 17
+ 249 2546
= 2547 1
+ 1 1364
+ 5 2500
= 2550 8
refl 2549
law 2552
subst 2551 1364 1395 2539 2553
+ 2171 8
+ 5 2345
= 2555 2556
all 2557
spec 34 113 240
spec 2558 1 2559
spec 1577 5 2560
subst 2548 2549 2506 2554 2561
= 2497 1099
refl 1572
law 2564
subst 2563 8 13 2006 2565
subst 2498 2545 2506 2562 2566
subst 2498 2506 2507 2544 2567
subst 2499 1364 98 2505 2568
subst 2498 99 17 2204 2569
mp 2495 2496 2570
intro 2571
mp 1103 240 2572
intro 2573
gen 2574
mp 102 240 2575
intro 2576
dne 2577
mp 1027 240 2578
intro 2579
gen 2580
mp 102 240 2581
intro 2582
dne 2583
intro 2584
intro 2585
gen 2586
gen 2587
gen 2588
mp 112 2494 2589
intro 2590
= 258 1
spec 92 0 240
= 850 1
subst 2594 5 1 240 1501
mp 2592 2593 2595
intro 2596
intro 2597
gen 2598
gen 2599
mp 97 2591 2600
intro 2601
spec 86 1 240
spec 3 1 240
mp 3 2603 2604
intro 2605
gen 2606
mp 89 2602 2607
intro 2608
= 350 1
spec 81 0 240
mp 2610 2611 1763
intro 2612
gen 2613
mp 84 2609 2614
intro 2615
+ 98 17
* 2617 5
= 2618 1
* 1 18
* 5 2617
= 2621 1
+ 468 61
+ 417 465
= 2624 1
+ 67 61
+ 121 465
+ 121 1
= 2627 2628
spec 63 1 240
spec 62 5 2630
refl 2626
law 2632
subst 2629 61 56 2631 2633
= 2624 1463
spec 62 17 2630
refl 2623
law 2637
subst 2635 468 67 2636 2638
subst 2625 2626 74 2634 2639
* 5 99
+ 417 56
= 2641 2642
spec 70 17 1472
spec 2643 5 2644
subst 2622 2623 74 2640 2645
* 2617 1
* 1 2617
= 2647 2648
spec 63 18 240
spec 2649 1 2650
subst 2619 2620 74 2646 2651
gen 2652
gen 2653
gen 2654
mp 78 2616 2655
intro 2656
* 17 1635
+ 66 184
= 2658 2659
imp 69 2660
all 2661
* 5 350
+ 56 1133
= 2663 2664
ind 69
* 17 258
= 2667 1
+ 56 0
+ 66 0
= 2670 1004
refl 2669
law 2672
subst 2671 0 1133 1140 2673
= 1 2670
add0 56
law 2676
subst 2675 2669 56 2677 2673
subst 1151 2669 2664 2674 2678
= 2667 67
refl 2663
law 2681
subst 2680 350 1 1763 2682
subst 2668 56 2664 2679 2683
mp 2665 2666 2684
* 98 1651
= 2686 1
* 17 9
* 98 1649
= 2689 1
+ 65 17
* 98 18
+ 2692 98
= 2693 1
+ 68 17
+ 646 121
+ 2696 98
= 2697 1
+ 67 17
+ 66 2699
+ 121 98
+ 646 2701
= 2702 1017
mulS 17 1
law 2704
subst 1274 184 2699 2705 1226
refl 2700
law 2707
subst 2703 2699 184 2706 2708
+ 2696 1
+ 646 2628
= 2710 2711
+ 647 5
+ 2713 1
+ 647 8
= 2714 2715
all 2716
spec 23 66 240
spec 2717 67 2718
spec 2712 17 2719
subst 2698 2700 2659 2709 2720
= 2693 1392
refl 2691
law 2723
subst 2722 65 68 240 2724
subst 2694 2695 2659 2721 2725
mulS 17 8
law 2727
subst 2690 2691 2659 2726 2728
= 2686 245
refl 2658
law 2731
subst 2730 1635 9 1654 2732
subst 2687 2688 2659 2729 2733
intro 2734
gen 2735
mp 2662 2685 2736
gen 2737
gen 2738
mp 72 2657 2739
intro 2740
* 157 5
= 185 2742
imp 62 2743
all 2744
* 1 0
= 2746 48
ind 62
= 1133 1
mul0 1
law 2750
subst 2749 0 48 1172 2751
mp 2747 2748 2752
= 1367 1
+ 56 5
+ 66 17
= 2756 1
+ 61 5
* 6 17
= 1 2759
spec 59 1 240
spec 58 5 2761
refl 2742
law 2763
subst 2760 2742 2758 2762 2764
= 2756 42
refl 2755
law 2767
subst 2766 56 61 240 2768
subst 2757 2758 2742 2765 2769
mulS 5 1
law 2771
subst 2754 2755 2742 2770 2772
intro 2773
gen 2774
mp 2745 2753 2775
gen 2776
mp 64 2741 2777
intro 2778
* 6 157
+ 185 157
= 2780 2781
imp 58 2782
all 2783
* 157 0
+ 2746 0
= 2785 2786
ind 58
* 6 0
= 2789 1
+ 1133 0
= 1 2791
add0 2746
law 2793
refl 2786
law 2795
subst 2792 2786 2746 2794 2796
= 1 1133
refl 2746
law 2799
subst 2798 2746 0 2751 2800
subst 500 2746 2786 2797 2801
mul0 157
law 2803
subst 2790 0 2786 2802 2804
mp 2787 2788 2805
* 132 6
= 2807 1
+ 55 6
* 132 5
+ 2810 132
= 2811 1
+ 57 6
+ 66 5
+ 2814 132
= 2815 1
+ 57 5
s 2817
+ 2814 17
s 2819
= 2820 1
+ 2755 1
s 2822
+ 2756 5
s 2824
= 2825 1
+ 2755 157
+ 2756 6
= 2828 1980
= 1 1367
refl 185
law 2831
subst 2830 185 2755 2772 2832
refl 2827
law 2834
subst 2829 2755 185 2833 2835
= 1 2828
addS 2755 1
law 2838
subst 2837 2827 2823 2839 2835
subst 2826 2827 2781 2836 2840
= 2820 157
+ 2814 1
+ 1004 5
= 2843 2844
+ 646 5
+ 2846 1
+ 1017 5
= 2847 2848
all 2849
spec 29 56 240
spec 2850 1 2851
spec 2845 5 2852
refl 2818
law 2854
subst 2842 2817 2822 2853 2855
subst 2821 2823 2781 2841 2856
addS 57 5
law 2858
subst 2816 2818 2781 2857 2859
= 2811 1984
refl 2809
law 2862
subst 2861 55 57 240 2863
subst 2812 2813 2781 2860 2864
mulS 6 1
law 2866
subst 2808 2809 2781 2865 2867
intro 2868
gen 2869
mp 2784 2806 2870
gen 2871
mp 60 2779 2872
intro 2873
= 1060 1
+ 2746 1
+ 1133 5
= 2877 1
= 2877 13
refl 2876
law 2880
subst 2879 2746 0 2751 2881
subst 2878 2 1 2604 2882
mulS 1 0
law 2884
subst 2875 2876 1 2883 2885
gen 2886
mp 54 2874 2887
intro 2888
= 1195 0
imp 49 2890
all 2891
= 293 0
ind 49
mp 2893 2894 430
= 1213 1
+ 48 0
+ 244 0
= 2898 1
add0 48
law 2900
subst 2899 48 0 240 2901
mulS 0 1
law 2903
subst 2896 2897 0 2902 2904
intro 2905
gen 2906
mp 2892 2895 2907
mp 50 2889 2908
intro 2909
= 99 25
imp 2911 1281
= 114 8
imp 2913 1202
all 2914
spec 40 17 240
spec 2915 5 2916
spec 2912 1 2917
= 1726 1
= 2071 1
spec 14 5 1756
subst 2920 13 8 2921 240
subst 2919 42 8 2922 2113
mp 36 2918 2923
intro 2924
gen 2925
gen 2926
gen 2927
mp 47 2910 2928
intro 2929
+ 17 157
= 2931 1635
imp 2932 37
imp 38 2933
all 2934
= 258 350
imp 2936 90
ind 38
subst 2594 350 1 1763 240
subst 999 258 1 2939 1998
intro 2940
mp 2937 2938 2941
= 2066 9
inj 25 8
law 2944
+ 98 6
= 2946 1
subst 2947 1635 9 1654 240
= 1 2946
addS 17 1
law 2950
refl 2931
law 2952
subst 2949 2931 2066 2951 2953
subst 2069 2931 9 2948 2954
mp 2943 2945 2955
mp 36 240 2956
intro 2957
intro 2958
gen 2959
mp 2935 2942 2960
gen 2961
gen 2962
mp 41 2930 2963
intro 2964
+ 98 18
= 2966 1
+ 2617 5
= 2968 1
+ 2546 1
+ 17 98
+ 2971 1
+ 17 99
= 2972 2973
spec 2532 17 2533
spec 2974 1 2975
= 2968 13
spec 2082 5 2083
refl 19
law 2979
subst 2977 18 2546 2978 2980
subst 2969 2970 31 2976 2981
= 1 2968
+ 2617 1
+ 98 25
= 2984 2985
= 2507 1572
all 2987
spec 23 17 240
spec 2988 5 2989
spec 2986 1 2990
subst 2983 19 20 2991 2980
subst 2967 19 31 2982 2992
gen 2993
gen 2994
gen 2995
mp 35 2965 2996
intro 2997
+ 17 13
+ 1726 17
= 1 3000
spec 2988 1 2989
spec 2531 5 3002
refl 26
law 3004
subst 3001 26 2999 3003 3005
= 2966 99
refl 20
law 3008
subst 3007 8 13 2006 3009
subst 2967 2999 26 3006 3010
subst 2969 20 26 3011 2991
gen 3012
gen 3013
gen 3014
mp 30 2998 3015
intro 3016
+ 18 157
+ 17 1635
= 3018 3019
imp 21 3020
all 3021
+ 8 0
+ 5 350
= 3023 3024
ind 21
+ 18 0
= 3027 1
= 18 25
= 1 258
refl 350
law 3031
subst 3030 350 1 1763 3032
refl 8
law 3034
subst 3029 1 350 3033 3035
add0 8
law 3037
subst 3028 8 3024 3036 3038
mp 3025 3026 3039
+ 2617 6
= 3041 1
s 19
s 2968
= 3044 1
s 20
s 2966
= 3047 1
+ 17 9
+ 98 1649
= 3050 99
refl 3049
law 3052
subst 3051 9 1635 1657 3053
= 1 3050
addS 17 8
law 3056
subst 3055 3049 3046 3057 3053
subst 3048 3049 3019 3054 3058
= 3044 157
refl 3043
law 3061
subst 3060 19 20 240 3062
subst 3045 3046 3019 3059 3063
addS 18 1
law 3065
subst 3042 3043 3019 3064 3066
intro 3067
gen 3068
mp 3022 3040 3069
gen 3070
gen 3071
mp 24 3017 3072
intro 3073
+ 157 5
= 1635 3075
imp 14 3076
all 3077
= 350 2
ind 14
+ 0 5
= 1 3081
refl 2
law 3083
subst 3082 2 1 2604 3084
subst 2592 1 2 3085 1763
mp 3079 3080 3086
s 13
+ 6 17
= 1 3089
spec 11 1 240
spec 10 5 3091
refl 3075
law 3093
subst 3090 3075 3088 3092 3094
= 1649 157
refl 9
law 3097
subst 3096 8 13 240 3098
subst 1650 3088 3075 3095 3099
subst 1992 9 3075 3100 1654
intro 3101
gen 3102
mp 3078 3087 3103
gen 3104
mp 16 3074 3105
intro 3106
+ 6 157
s 1635
= 3108 3109
imp 10 3110
all 3111
+ 157 0
= 3113 1760
ind 10
+ 6 0
= 3116 1
subst 1934 1 350 3033 1955
add0 157
law 3119
subst 3117 157 1760 3118 3120
mp 3114 3115 3121
+ 132 6
= 3123 1
s 7
s 1993
= 3126 1
s 9
s 1649
= 3129 157
refl 3128
law 3131
subst 3130 9 1635 1657 3132
= 3126 157
refl 3125
law 3135
subst 3134 7 9 240 3136
subst 3127 3128 3109 3133 3137
addS 6 1
law 3139
subst 3124 3125 3109 3138 3140
intro 3141
gen 3142
mp 3112 3122 3143
gen 3144
mp 12 3107 3145
intro 3146
+ 0 157
= 3148 157
imp 3 3149
all 3150
= 281 0
ind 3
mp 3152 3153 395
+ 0 6
= 3155 1
s 2
s 3081
= 3158 157
refl 3157
law 3160
subst 3159 2 1 240 3161
addS 0 1
law 3163
subst 3156 3157 157 3162 3164
intro 3165
gen 3166
mp 3151 3154 3167
mp 4 3147 3168"
run_cmd PeanisMeta.Checked.install ``target ``certificate `CyclicZeroPA.Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((((n0 * n2) + (n1 * n3)) + 0) = (((n1 * n2) + (n0 * n3)) + (Nat.succ 0))) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((((n4 = 0) → (((n0 + 0) = (n1 + (Nat.succ 0))) → False)) → False) → False) → (((n4 = (Nat.succ 0)) → (((n0 + (Nat.succ 0)) = (n1 + 0)) → False)) → False)) → False)) → False) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((((n0 * n2) + (n1 * n3)) + 0) = (((n1 * n2) + (n0 * n3)) + (Nat.succ 0))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((n4 = 0) ∧ ((n0 + 0) = (n1 + (Nat.succ 0)))) → False) → ((n4 = (Nat.succ 0)) ∧ ((n0 + (Nat.succ 0)) = (n1 + 0))))))))))))) :=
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

end CyclicZeroPA
