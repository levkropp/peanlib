-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact Replay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

namespace CyclicPA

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
v n0
+ 1 2
= 3 1
bot
imp 4 5
all 6
imp 7 5
* 0 0
v n1
* 1 10
+ 9 11
* 1 2
+ 1 13
= 12 14
imp 15 5
all 16
imp 17 5
imp 18 5
all 19
imp 20 5
imp 21 5
imp 8 22
imp 23 5
imp 24 5
imp 8 25
imp 26 5
v n2
s 28
+ 29 2
= 30 1
imp 31 5
all 32
imp 33 5
s 10
+ 35 2
= 36 1
imp 37 5
all 38
imp 39 5
v n3
* 41 28
+ 42 11
= 43 14
imp 44 5
all 45
imp 46 5
imp 47 5
all 48
imp 49 5
imp 50 5
imp 40 51
imp 52 5
imp 53 5
imp 34 54
imp 55 5
s 1
= 30 57
imp 58 5
all 59
imp 60 5
+ 57 2
s 11
= 62 63
imp 64 5
all 65
imp 66 5
* 2 63
+ 68 1
= 28 69
imp 70 5
all 71
imp 72 5
imp 73 5
imp 67 74
imp 75 5
v n6
= 30 77
imp 78 5
all 79
imp 80 5
* 29 41
s 82
= 36 83
imp 84 5
all 85
imp 86 5
v n4
* 2 83
+ 89 10
= 88 90
imp 91 5
all 92
imp 93 5
imp 94 5
imp 87 95
imp 96 5
* 10 0
s 98
+ 99 2
s 29
* 101 41
s 102
= 100 103
imp 104 5
all 105
imp 106 5
* 2 103
+ 108 98
= 88 109
imp 110 5
all 111
imp 112 5
imp 113 5
imp 107 114
imp 115 5
imp 97 116
imp 81 117
all 118
all 119
s 41
+ 121 2
s 88
* 123 10
s 124
= 122 125
imp 126 5
all 127
imp 128 5
* 2 125
+ 130 41
= 28 131
imp 132 5
all 133
imp 134 5
imp 135 5
imp 129 136
imp 137 5
imp 138 5
imp 120 139
imp 140 5
imp 141 5
imp 76 142
imp 143 5
imp 144 5
all 145
imp 146 5
imp 147 5
all 148
imp 149 5
+ 28 11
v n5
+ 152 13
= 151 153
imp 154 5
all 155
imp 156 5
imp 157 5
all 158
imp 159 5
imp 160 5
imp 150 161
imp 162 5
imp 163 5
imp 61 164
imp 165 5
imp 166 5
all 167
imp 168 5
imp 169 5
all 170
imp 171 5
imp 56 172
all 173
all 174
imp 175 5
imp 27 176
imp 177 5
= 62 57
imp 179 5
all 180
imp 181 5
* 1 1
* 57 10
+ 183 184
* 57 2
+ 1 186
= 185 187
imp 188 5
all 189
imp 190 5
imp 191 5
all 192
imp 193 5
imp 194 5
imp 182 195
imp 196 5
imp 197 5
imp 182 198
imp 199 5
= 36 57
imp 201 5
all 202
imp 203 5
+ 42 184
= 205 187
imp 206 5
all 207
imp 208 5
imp 209 5
all 210
imp 211 5
imp 212 5
imp 204 213
imp 214 5
imp 215 5
imp 61 216
imp 217 5
* 10 1
s 219
+ 220 2
= 221 103
imp 222 5
all 223
imp 224 5
+ 108 219
= 88 226
imp 227 5
all 228
imp 229 5
imp 230 5
imp 225 231
imp 232 5
imp 97 233
imp 81 234
all 235
all 236
imp 237 139
imp 238 5
imp 239 5
imp 76 240
imp 241 5
imp 242 5
all 243
imp 244 5
imp 245 5
all 246
imp 247 5
+ 28 184
+ 152 186
= 249 250
imp 251 5
all 252
imp 253 5
imp 254 5
all 255
imp 256 5
imp 257 5
imp 248 258
imp 259 5
imp 260 5
imp 61 261
imp 262 5
imp 263 5
all 264
imp 265 5
imp 266 5
all 267
imp 268 5
imp 218 269
all 270
all 271
imp 272 5
imp 200 273
imp 274 5
s 57
s 276
+ 277 2
= 278 277
imp 279 5
all 280
imp 281 5
* 276 276
* 277 10
+ 283 284
* 277 2
+ 1 286
= 285 287
imp 288 5
all 289
imp 290 5
imp 291 5
all 292
imp 293 5
imp 294 5
imp 282 295
imp 296 5
imp 297 5
imp 282 298
imp 299 5
= 30 277
imp 301 5
all 302
imp 303 5
= 36 277
imp 305 5
all 306
imp 307 5
+ 42 284
= 309 287
imp 310 5
all 311
imp 312 5
imp 313 5
all 314
imp 315 5
imp 316 5
imp 308 317
imp 318 5
imp 319 5
imp 304 320
imp 321 5
* 10 276
s 323
+ 324 2
= 325 103
imp 326 5
all 327
imp 328 5
+ 108 323
= 88 330
imp 331 5
all 332
imp 333 5
imp 334 5
imp 329 335
imp 336 5
imp 97 337
imp 81 338
all 339
all 340
imp 341 139
imp 342 5
imp 343 5
imp 76 344
imp 345 5
imp 346 5
all 347
imp 348 5
imp 349 5
all 350
imp 351 5
+ 28 284
+ 152 286
= 353 354
imp 355 5
all 356
imp 357 5
imp 358 5
all 359
imp 360 5
imp 361 5
imp 352 362
imp 363 5
imp 364 5
imp 61 365
imp 366 5
imp 367 5
all 368
imp 369 5
imp 370 5
all 371
imp 372 5
imp 322 373
all 374
all 375
imp 376 5
imp 300 377
imp 378 5
s 277
s 380
s 381
s 382
= 30 383
imp 384 5
all 385
imp 386 5
= 36 383
imp 388 5
all 389
imp 390 5
* 383 10
+ 42 392
* 383 2
+ 1 394
= 393 395
imp 396 5
all 397
imp 398 5
imp 399 5
all 400
imp 401 5
imp 402 5
imp 391 403
imp 404 5
imp 405 5
imp 387 406
imp 407 5
* 28 28
+ 409 392
= 410 395
imp 411 5
all 412
imp 413 5
imp 414 5
all 415
imp 416 5
imp 417 5
imp 391 418
imp 419 5
imp 420 5
imp 391 421
imp 422 5
v n9
* 10 424
s 425
+ 426 2
= 427 103
imp 428 5
all 429
imp 430 5
+ 108 425
= 88 432
imp 433 5
all 434
imp 435 5
imp 436 5
imp 431 437
imp 438 5
imp 97 439
imp 81 440
all 441
all 442
imp 443 139
imp 444 5
imp 445 5
imp 76 446
imp 447 5
imp 448 5
all 449
imp 450 5
imp 451 5
all 452
imp 453 5
+ 28 392
+ 88 394
= 455 456
imp 457 5
all 458
imp 459 5
imp 460 5
all 461
imp 462 5
imp 463 5
imp 454 464
v n8
* 10 466
s 467
+ 468 2
= 469 103
imp 470 5
all 471
imp 472 5
+ 108 467
= 88 474
imp 475 5
all 476
imp 477 5
imp 478 5
imp 473 479
imp 480 5
imp 97 481
imp 81 482
all 483
all 484
imp 485 139
imp 486 5
imp 487 5
imp 76 488
imp 489 5
imp 490 5
all 491
imp 492 5
imp 493 5
all 494
imp 495 5
imp 496 464
imp 497 5
imp 465 498
imp 499 5
all 500
all 501
imp 502 5
imp 423 503
imp 504 5
imp 505 5
all 506
imp 507 5
imp 408 508
all 509
all 510
imp 511 5
imp 379 512
imp 513 5
imp 514 5
imp 275 515
imp 516 5
imp 517 5
imp 178 518
imp 519 5"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
s 51
+ 221 1
* 51 5
s 223
= 222 224
imp 225 89
all 226
imp 227 89
* 1 224
+ 229 51
= 17 230
imp 231 89
all 232
imp 233 89
imp 234 89
imp 228 235
imp 236 89
= 174 0
imp 238 89
all 239
imp 240 89
* 173 117
s 242
= 7 243
imp 244 89
all 245
imp 246 89
* 1 243
+ 248 5
= 132 249
imp 250 89
all 251
imp 252 89
imp 253 89
imp 247 254
imp 255 89
v n5
* 5 257
s 258
+ 259 1
s 173
* 261 117
s 262
= 260 263
imp 264 89
all 265
imp 266 89
* 1 263
+ 268 258
= 132 269
imp 270 89
all 271
imp 272 89
imp 273 89
imp 267 274
imp 275 89
imp 256 276
imp 241 277
all 278
all 279
imp 237 89
imp 280 281
imp 282 89
imp 283 89
imp 237 284
imp 285 89
imp 286 89
all 287
imp 288 89
imp 289 89
all 290
imp 291 89
all 292
+ 51 1
= 294 51
imp 295 89
all 296
imp 297 89
* 0 0
+ 299 223
+ 51 55
= 300 301
imp 302 89
all 303
imp 304 89
imp 305 89
all 306
imp 307 89
imp 308 89
imp 298 309
imp 310 89
imp 311 89
imp 298 312
imp 313 89
= 174 51
imp 315 89
all 316
imp 317 89
= 7 51
imp 319 89
all 320
imp 321 89
* 117 17
+ 323 223
= 324 301
imp 325 89
all 326
imp 327 89
imp 328 89
all 329
imp 330 89
imp 331 89
imp 322 332
imp 333 89
imp 334 89
imp 318 335
imp 336 89
= 174 221
imp 338 89
all 339
imp 340 89
v n6
= 174 342
imp 343 89
all 344
imp 345 89
* 5 0
s 347
+ 348 1
= 349 263
imp 350 89
all 351
imp 352 89
+ 268 347
= 132 354
imp 355 89
all 356
imp 357 89
imp 358 89
imp 353 359
imp 360 89
imp 256 361
imp 346 362
all 363
all 364
s 117
+ 366 1
s 132
* 368 5
s 369
= 367 370
imp 371 89
all 372
imp 373 89
* 1 370
+ 375 117
= 17 376
imp 377 89
all 378
imp 379 89
imp 380 89
imp 374 381
imp 382 89
imp 383 89
imp 365 384
imp 385 89
imp 386 89
imp 237 387
imp 388 89
imp 389 89
all 390
imp 391 89
imp 392 89
all 393
imp 394 89
+ 17 223
+ 257 55
= 396 397
imp 398 89
all 399
imp 400 89
imp 401 89
all 402
imp 403 89
imp 404 89
imp 395 405
imp 406 89
imp 407 89
imp 341 408
imp 409 89
imp 410 89
all 411
imp 412 89
imp 413 89
all 414
imp 415 89
imp 337 416
all 417
all 418
imp 419 89
imp 314 420
imp 421 89
= 294 5
imp 423 89
all 424
imp 425 89
= 25 69
imp 427 89
all 428
imp 429 89
imp 426 430
all 431
all 432
= 70 5
imp 434 89
all 435
imp 436 89
imp 197 113
imp 437 438
all 439
all 440
= 8 0
imp 442 89
all 443
imp 444 89
imp 445 196
all 446
* 117 1
= 448 17
imp 449 89
all 450
imp 451 89
= 448 18
imp 453 89
all 454
imp 455 89
= 448 5
imp 457 89
all 458
imp 459 89
imp 456 460
imp 452 461
all 462
all 463
all 464
imp 456 452
imp 460 466
all 467
all 468
all 469
+ 17 153
+ 0 448
= 471 472
imp 473 89
all 474
imp 475 89
imp 476 89
all 477
imp 478 89
imp 479 437
all 480
all 481
+ 17 132
* 257 5
+ 483 484
+ 17 117
* 257 1
+ 486 487
= 485 488
imp 489 89
all 490
imp 491 89
imp 492 89
all 493
imp 494 89
+ 132 484
+ 117 487
= 496 497
imp 498 89
all 499
imp 500 89
imp 501 89
all 502
imp 503 89
imp 495 504
all 505
all 506
all 507
all 508
* 132 5
+ 117 510
* 132 1
+ 17 512
= 511 513
imp 514 89
all 515
imp 516 89
imp 517 89
all 518
imp 519 89
+ 17 510
+ 117 512
= 521 522
imp 523 89
all 524
imp 525 89
imp 526 89
all 527
imp 528 89
imp 520 529
all 530
all 531
all 532
imp 504 495
all 534
all 535
all 536
all 537
imp 437 479
all 539
all 540
+ 117 17
+ 542 512
= 511 543
imp 544 89
all 545
imp 546 89
imp 547 89
all 548
imp 549 89
imp 550 460
imp 460 550
imp 552 89
imp 551 553
imp 554 89
all 555
all 556
all 557
+ 486 1
= 559 5
imp 560 89
all 561
imp 562 89
imp 191 563
imp 520 564
all 565
all 566
all 567
= 7 17
imp 569 89
all 570
imp 571 89
imp 205 572
all 573
all 574
+ 5 117
= 174 576
imp 577 89
all 578
imp 579 89
imp 580 113
imp 520 581
all 582
all 583
all 584
= 174 117
imp 586 89
all 587
imp 588 89
= 7 117
imp 590 89
all 591
imp 592 89
imp 593 109
imp 589 594
imp 520 595
all 596
all 597
all 598
+ 117 484
+ 17 487
= 600 601
imp 602 89
all 603
imp 604 89
imp 605 89
all 606
imp 607 89
= 496 601
imp 609 89
all 610
imp 611 89
imp 612 89
all 613
imp 614 89
imp 608 615
imp 504 616
all 617
all 618
all 619
all 620
= 512 117
imp 622 89
all 623
imp 624 89
imp 520 608
imp 625 626
all 627
all 628
all 629
all 630
= 222 221
imp 632 89
all 633
imp 634 89
* 51 51
* 221 5
+ 636 637
* 221 1
+ 51 639
= 638 640
imp 641 89
all 642
imp 643 89
imp 644 89
all 645
imp 646 89
imp 647 89
imp 635 648
imp 649 89
imp 650 89
imp 635 651
imp 652 89
= 7 221
imp 654 89
all 655
imp 656 89
+ 323 637
= 658 640
imp 659 89
all 660
imp 661 89
imp 662 89
all 663
imp 664 89
imp 665 89
imp 657 666
imp 667 89
imp 668 89
imp 341 669
imp 670 89
* 5 51
s 672
+ 673 1
= 674 263
imp 675 89
all 676
imp 677 89
+ 268 672
= 132 679
imp 680 89
all 681
imp 682 89
imp 683 89
imp 678 684
imp 685 89
imp 256 686
imp 346 687
all 688
all 689
imp 690 384
imp 691 89
imp 692 89
imp 237 693
imp 694 89
imp 695 89
all 696
imp 697 89
imp 698 89
all 699
imp 700 89
+ 17 637
+ 257 639
= 702 703
imp 704 89
all 705
imp 706 89
imp 707 89
all 708
imp 709 89
imp 710 89
imp 701 711
imp 712 89
imp 713 89
imp 341 714
imp 715 89
imp 716 89
all 717
imp 718 89
imp 719 89
all 720
imp 721 89
imp 671 722
all 723
all 724
imp 725 89
imp 653 726
imp 727 89
= 294 6
imp 729 89
all 730
imp 731 89
all 732
= 294 17
imp 734 89
all 735
imp 736 89
= 294 69
imp 738 89
all 739
imp 740 89
imp 426 741
imp 737 742
all 743
all 744
= 448 69
imp 746 89
all 747
imp 748 89
imp 452 749
all 750
all 751
all 752
imp 178 113
all 754
all 755
= 8 117
imp 757 89
all 758
imp 759 89
= 59 17
imp 761 89
all 762
imp 763 89
imp 760 764
imp 426 765
all 766
imp 126 89
imp 767 768
imp 769 89
imp 770 89
imp 426 771
imp 772 89
imp 773 89
all 774
imp 775 89
all 776
all 777
= 7 366
imp 779 89
all 780
imp 781 89
* 366 1
+ 783 5
= 784 17
imp 785 89
all 786
imp 787 89
imp 788 89
imp 782 789
imp 790 89
imp 791 89
all 792
imp 793 89
all 794
all 795
* 243 1
+ 797 5
= 798 132
imp 799 89
all 800
imp 801 89
imp 802 89
imp 247 803
imp 804 89
imp 805 256
all 806
all 807
all 808
all 809
imp 256 89
all 811
imp 812 89
all 813
all 814
all 815
imp 426 202
all 817
* 5 5
* 5 819
s 820
= 58 821
imp 822 89
all 823
imp 824 89
imp 426 825
all 826
* 323 59
* 153 70
= 828 829
all 830
all 831
all 832
all 833
= 294 132
imp 835 89
all 836
imp 837 89
= 8 132
imp 839 89
all 840
imp 841 89
= 59 257
imp 843 89
all 844
imp 845 89
imp 842 846
imp 426 847
all 848
= 25 117
imp 850 89
all 851
imp 852 89
* 173 257
s 854
* 855 5
* 366 257
s 857
* 858 1
s 859
= 856 860
imp 861 89
all 862
imp 863 89
imp 864 89
all 865
imp 866 89
imp 572 867
imp 853 868
imp 849 869
imp 838 870
all 871
all 872
all 873
all 874
s 70
* 5 876
+ 877 1
* 17 878
s 879
s 69
* 881 876
= 880 882
all 883
all 884
all 885
= 59 117
imp 887 89
all 888
imp 889 89
imp 209 890
imp 426 891
all 892
* 6 132
s 894
* 895 1
* 366 132
s 897
* 898 17
s 899
= 896 900
imp 901 89
all 902
imp 903 89
imp 593 904
all 905
imp 906 89
all 907
imp 908 89
imp 893 909
imp 737 910
all 911
all 912
s 783
+ 323 5
* 914 915
+ 17 916
* 1 915
+ 918 17
* 919 366
+ 920 5
= 917 921
all 922
all 923
all 924
all 925
= 174 898
imp 927 89
all 928
imp 929 89
* 1 898
+ 931 17
= 257 932
imp 933 89
all 934
imp 935 89
imp 936 89
imp 930 937
imp 938 89
* 898 1
= 940 5
imp 941 89
all 942
imp 943 89
+ 257 5
= 945 932
imp 946 89
all 947
imp 948 89
imp 949 89
imp 930 950
imp 951 89
imp 944 952
imp 939 953
all 954
all 955
all 956
all 957
all 958
= 294 117
imp 960 89
all 961
imp 962 89
= 59 132
imp 964 89
all 965
imp 966 89
imp 760 967
imp 426 968
all 969
= 5 932
imp 971 89
all 972
imp 973 89
imp 974 89
imp 930 975
imp 976 89
= 174 257
imp 978 89
all 979
imp 980 89
* 173 342
s 982
= 7 983
imp 984 89
all 985
imp 986 89
v n7
* 1 983
+ 989 5
= 988 990
imp 991 89
all 992
imp 993 89
imp 994 89
imp 987 995
imp 996 89
= 117 990
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 987 1002
imp 1003 89
imp 997 1004
imp 981 1005
all 1006
all 1007
imp 1008 89
imp 977 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
imp 760 1014
imp 970 1015
imp 963 1016
all 1017
all 1018
all 1019
all 1020
imp 256 842
all 1022
all 1023
all 1024
all 1025
+ 368 1
s 257
= 1027 1028
imp 1029 89
all 1030
imp 1031 89
+ 369 117
= 1033 257
* 368 1
+ 1035 17
= 1036 257
imp 1037 209
imp 1034 1038
imp 1032 1039
all 1040
all 1041
all 1042
all 1043
all 1044
all 1045
= 174 366
imp 1047 89
all 1048
imp 1049 89
+ 783 17
= 1051 132
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1050 1056
imp 1057 89
= 784 132
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 782 1063
imp 1064 89
imp 1065 109
imp 1058 1066
all 1067
all 1068
all 1069
all 1070
imp 256 805
all 1072
all 1073
all 1074
all 1075
= 7 898
imp 1077 89
all 1078
imp 1079 89
+ 931 5
= 257 1081
imp 1082 89
all 1083
imp 1084 89
imp 1085 89
imp 1080 1086
imp 1087 89
imp 1088 109
imp 939 1089
all 1090
all 1091
all 1092
all 1093
all 1094
= 133 5
imp 1096 89
all 1097
imp 1098 89
* 173 132
s 1100
= 7 1101
imp 1102 89
all 1103
imp 1104 89
* 1 1101
+ 1106 5
= 117 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 1105 1112
imp 1113 89
imp 997 1114
imp 981 1115
all 1116
all 1117
imp 1118 89
all 1119
imp 1120 89
imp 1099 1121
imp 767 1122
imp 426 1123
all 1124
all 1125
all 1126
all 1127
* 173 988
s 1129
= 7 1130
imp 1131 89
all 1132
imp 1133 89
v n8
* 1 1130
+ 1136 5
= 1135 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1134 1142
imp 1143 89
imp 1144 256
imp 346 1145
all 1146
all 1147
imp 1148 89
imp 383 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
all 1157
all 1158
all 1159
all 1160
* 173 1135
s 1162
= 7 1163
imp 1164 89
all 1165
imp 1166 89
v n9
* 1 1163
+ 1169 5
= 1168 1170
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
imp 1167 1175
imp 1176 89
imp 1177 997
imp 981 1178
all 1179
all 1180
= 257 1107
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1105 1186
imp 1187 89
imp 1188 997
imp 589 1189
imp 1181 1190
all 1191
all 1192
all 1193
all 1194
all 1195
all 1196
all 1197
* 5 988
s 1199
+ 1200 1
= 1201 263
imp 1202 89
all 1203
imp 1204 89
+ 268 1199
= 132 1206
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
imp 1205 1211
imp 1212 89
imp 256 1213
imp 346 1214
all 1215
all 1216
imp 1217 384
imp 1218 89
imp 1219 89
imp 237 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
s 342
= 174 1229
imp 1230 89
all 1231
imp 1232 89
imp 1233 1214
all 1234
all 1235
* 117 257
s 1237
+ 1238 1
s 368
* 1240 5
s 1241
= 1239 1242
imp 1243 89
all 1244
imp 1245 89
* 1 1242
+ 1247 1237
= 17 1248
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
imp 1246 1253
imp 1254 89
imp 1255 89
imp 1236 1256
imp 1257 89
imp 1258 89
imp 237 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
all 1265
imp 1266 89
imp 1228 1267
all 1268
all 1269
all 1270
imp 318 277
all 1272
all 1273
s 637
= 367 1275
imp 1276 89
all 1277
imp 1278 89
* 1 1275
+ 1280 117
= 17 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
imp 1279 1286
imp 1287 89
imp 1288 89
imp 1274 1289
imp 1290 89
imp 1291 89
imp 237 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
all 1300
s 221
s 1302
+ 1303 1
= 1304 1303
imp 1305 89
all 1306
imp 1307 89
* 1302 1302
* 1303 5
+ 1309 1310
* 1303 1
+ 51 1312
= 1311 1313
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
imp 1308 1321
imp 1322 89
imp 1323 89
imp 1308 1324
imp 1325 89
= 174 1303
imp 1327 89
all 1328
imp 1329 89
= 7 1303
imp 1331 89
all 1332
imp 1333 89
+ 323 1310
= 1335 1313
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
imp 1334 1343
imp 1344 89
imp 1345 89
imp 1330 1346
imp 1347 89
* 5 1302
s 1349
+ 1350 1
= 1351 263
imp 1352 89
all 1353
imp 1354 89
+ 268 1349
= 132 1356
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
imp 1355 1361
imp 1362 89
imp 256 1363
imp 346 1364
all 1365
all 1366
imp 1367 384
imp 1368 89
imp 1369 89
imp 237 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
+ 17 1310
+ 257 1312
= 1379 1380
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 1378 1388
imp 1389 89
imp 1390 89
imp 341 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1348 1399
all 1400
all 1401
imp 1402 89
imp 1326 1403
imp 1404 89
s 1303
s 1406
s 1407
s 1408
= 7 1409
imp 1410 89
all 1411
imp 1412 89
* 17 17
* 1409 5
+ 1414 1415
* 1409 1
+ 51 1417
= 1416 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
imp 1413 1426
imp 1427 89
imp 1428 89
imp 1413 1429
imp 1430 89
= 1 51
imp 1432 89
= 1 17
imp 1434 89
= 1 5
imp 1436 89
imp 1437 89
imp 1435 1438
imp 1439 89
imp 1440 89
imp 1433 1441
imp 1442 89
imp 1443 89
imp 1431 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
all 1449
all 1450
* 5 342
s 1452
+ 1453 1
= 1454 263
imp 1455 89
all 1456
imp 1457 89
+ 268 1452
= 132 1459
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
imp 1458 1464
imp 1465 89
imp 256 1466
imp 241 1467
all 1468
all 1469
= 367 224
imp 1471 89
all 1472
imp 1473 89
+ 229 117
= 17 1475
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
imp 1474 1480
imp 1481 89
imp 1482 89
imp 1470 1483
imp 1484 89
imp 1485 89
imp 237 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 1494 1432
all 1495
all 1496
+ 17 448
= 471 1498
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
all 1505
all 1506
= 367 1242
imp 1508 89
all 1509
imp 1510 89
+ 1247 117
= 17 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
imp 1511 1517
imp 1518 89
imp 1519 89
imp 1236 1520
imp 1521 89
imp 1522 89
imp 237 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
= 174 988
imp 1532 89
all 1533
imp 1534 89
* 5 1135
s 1536
+ 1537 1
= 1538 263
imp 1539 89
all 1540
imp 1541 89
+ 268 1536
= 132 1543
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
imp 1542 1548
imp 1549 89
imp 256 1550
imp 1535 1551
all 1552
all 1553
* 1028 5
s 1555
= 367 1556
imp 1557 89
all 1558
imp 1559 89
* 1 1556
+ 1561 117
= 17 1562
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1560 1567
imp 1568 89
imp 1569 89
imp 1554 1570
imp 1571 89
imp 1572 89
imp 237 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
* 1 117
= 5 1582
imp 1583 89
imp 1581 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1531 1589
all 1590
all 1591
all 1592
+ 151 484
+ 323 487
= 1594 1595
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
imp 504 1602
all 1603
all 1604
all 1605
all 1606
= 174 1409
imp 1608 89
all 1609
imp 1610 89
+ 323 1415
= 1612 1418
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
imp 1413 1620
imp 1621 89
imp 1622 89
imp 1611 1623
imp 1624 89
* 117 117
+ 1626 1415
= 1627 1418
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 1625 1634
all 1635
all 1636
imp 346 1551
all 1638
all 1639
imp 1640 384
imp 1641 89
imp 1642 89
imp 237 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
+ 17 1415
= 1652 1418
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
+ 257 1417
= 1652 1661
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 1660 1668
imp 1651 1669
all 1670
all 1671
imp 1625 1672
all 1673
all 1674
* 5 1168
s 1676
+ 1677 1
= 1678 263
imp 1679 89
all 1680
imp 1681 89
+ 268 1676
= 132 1683
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
imp 1682 1688
imp 1689 89
imp 256 1690
imp 346 1691
all 1692
all 1693
imp 1694 384
imp 1695 89
imp 1696 89
imp 237 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
+ 132 1417
= 1652 1706
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
imp 1705 1714
imp 1651 1714
imp 1716 89
imp 1715 1717
imp 1718 89
all 1719
all 1720
imp 1721 89
imp 1431 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1625 1727
all 1728
all 1729
imp 1730 89
imp 1405 1731
imp 1732 89
imp 1733 89
imp 728 1734
imp 1735 89
hyp
mp 422 1737 1737
mp 728 1737 1737
mp 1405 1737 1737
= 367 1409
imp 1741 89
all 1742
imp 1743 89
+ 151 1415
= 1745 1418
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 1413 1753
imp 1754 89
imp 1755 89
imp 1744 1756
imp 1757 89
v n10
* 5 1759
s 1760
+ 1761 1
= 1762 263
imp 1763 89
all 1764
imp 1765 89
+ 268 1760
= 132 1767
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
imp 1766 1772
imp 1773 89
imp 256 1774
imp 346 1775
all 1776
all 1777
imp 1778 384
imp 1779 89
imp 1780 89
imp 237 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1789 1714
imp 1790 1717
imp 1791 89
all 1792
all 1793
imp 1794 89
imp 1431 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
imp 1758 1800
spec 1729 5 1737
spec 1801 1 1802
mp 1625 1803 1737
intro 1804
gen 1805
gen 1806
mp 1730 1740 1807
intro 1808
mp 1733 1739 1809
intro 1810
mp 1736 1738 1811
intro 1812
intro 1813
= 1 117
imp 1815 89
imp 1816 1438
imp 1817 89
imp 1818 89
imp 1433 1819
imp 1820 89
imp 1821 89
imp 1431 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
spec 1450 5 1737
spec 1827 1 1828
imp 1715 89
imp 1790 1830
imp 1831 89
all 1832
all 1833
imp 1834 89
imp 1431 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
spec 1838 1 1737
mp 1431 1737 1737
= 17 132
+ 1028 1
= 1844 1409
imp 1845 89
all 1846
imp 1847 89
+ 132 1415
+ 342 1417
= 1849 1850
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
+ 257 1415
+ 17 1417
= 1858 1859
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
= 1027 1409
imp 1867 89
all 1868
imp 1869 89
= 117 1
imp 1413 1871
imp 1870 1872
imp 1866 1873
+ 117 1415
= 1875 1859
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1413 109
imp 1611 1883
imp 1882 1884
all 1885
spec 598 1409 1737
spec 1886 17 1887
spec 1874 132 1888
= 1652 1850
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
= 1849 1859
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
+ 117 1417
= 1858 1904
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1882 1866
imp 1911 1912
+ 342 1415
= 1914 1904
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
= 1914 1859
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
imp 1882 1928
imp 1921 1929
all 1930
= 1849 1904
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1882 1903
imp 1938 1939
all 1940
all 1941
spec 620 1409 1737
spec 1942 17 1943
spec 1931 1 1944
spec 1913 132 1945
= 1652 1904
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1882 1953
all 1954
spec 532 1409 1737
spec 1955 1 1956
spec 1954 17 1957
mp 1713 1958 1737
mp 1903 1946 1959
imp 1535 1775
all 1961
all 1962
imp 1963 1570
imp 1964 89
imp 1965 89
imp 237 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
+ 988 1417
= 1652 1975
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 1660 1982
imp 1974 1983
v n11
* 5 1985
s 1986
+ 1987 1
= 1988 263
imp 1989 89
all 1990
imp 1991 89
+ 268 1986
= 132 1993
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
imp 1992 1998
imp 1999 89
imp 256 2000
imp 346 2001
all 2002
all 2003
imp 2004 384
imp 2005 89
imp 2006 89
imp 237 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
+ 1135 1417
= 1652 2016
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 1660 2023
imp 2015 2024
all 2025
* 342 257
+ 2027 1415
= 2028 1418
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 1870 2036
imp 2037 89
imp 2038 89
imp 1848 2039
imp 2040 89
+ 1229 1
= 2042 1409
imp 2043 89
all 2044
imp 2045 89
* 988 17
+ 2047 1415
= 2048 1418
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
imp 1413 2056
imp 2057 89
imp 2058 89
imp 2046 2059
imp 2060 89
v n12
* 5 2062
s 2063
+ 2064 1
= 2065 263
imp 2066 89
all 2067
imp 2068 89
+ 268 2063
= 132 2070
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
imp 2069 2075
imp 2076 89
imp 256 2077
imp 346 2078
all 2079
all 2080
imp 2081 384
imp 2082 89
imp 2083 89
imp 237 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
+ 1168 1417
= 1652 2093
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 1660 2100
imp 2092 2101
all 2102
all 2103
imp 2061 2104
spec 1674 132 1737
spec 2105 117 2106
mp 2041 2107 1737
spec 2026 5 2108
spec 1984 1 2109
mp 1705 2110 1737
mp 1660 2111 1737
mp 1896 1960 2112
mp 1857 1889 2113
* 132 132
+ 2115 1415
= 2116 1418
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
imp 1744 2124
imp 2125 89
imp 2126 89
imp 1744 2127
mp 1744 1737 1737
intro 2129
intro 2130
mp 2128 1737 2131
intro 2132
dne 2133
mp 1744 2114 2134
mp 1848 1737 1737
intro 2136
intro 2137
mp 2040 1737 2138
intro 2139
dne 2140
mp 1848 2135 2141
mp 1843 1737 2142
intro 2143
mp 1714 1737 2144
intro 2145
= 17 51
= 222 1409
imp 2148 89
all 2149
imp 2150 89
= 1849 1418
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
spec 1874 51 1888
spec 1913 51 1945
mp 1903 2160 1959
mp 1659 2161 1737
mp 2158 2159 2162
mp 1744 2163 2134
+ 221 1407
= 2165 1409
spec 2149 1407 1737
= 2165 1
+ 51 51
+ 51 2169
+ 51 2170
+ 51 2171
+ 51 2172
+ 51 2173
+ 51 2174
= 1 1409
= 1409 1
+ 2174 51
= 2178 1
+ 2173 51
+ 51 2180
= 2181 294
= 2180 1
+ 2172 51
+ 51 2184
= 2185 294
= 2184 1
+ 2171 51
+ 51 2188
= 2189 294
= 2188 1
+ 2170 51
+ 51 2192
= 2193 294
= 2192 1
+ 2169 51
+ 51 2196
= 2197 294
+ 2169 1
+ 51 294
= 2199 2200
+ 51 5
+ 2202 1
+ 51 8
= 2203 2204
all 2205
spec 23 51 1737
spec 2206 51 2207
spec 2201 51 2208
refl 2197
law 2210
subst 2198 2196 2170 2209 2211
+ 2170 1
+ 51 2199
= 2213 2214
spec 2206 2169 2207
spec 2215 51 2216
subst 2195 2197 2171 2212 2217
refl 2193
law 2219
subst 2194 2192 2171 2218 2220
+ 2171 1
+ 51 2213
= 2222 2223
spec 2206 2170 2207
spec 2224 51 2225
subst 2191 2193 2172 2221 2226
refl 2189
law 2228
subst 2190 2188 2172 2227 2229
+ 2172 1
+ 51 2222
= 2231 2232
spec 2206 2171 2207
spec 2233 51 2234
subst 2187 2189 2173 2230 2235
refl 2185
law 2237
subst 2186 2184 2173 2236 2238
+ 2173 1
+ 51 2231
= 2240 2241
spec 2206 2172 2207
spec 2242 51 2243
subst 2183 2185 2174 2239 2244
refl 2181
law 2246
subst 2182 2180 2174 2245 2247
+ 2174 1
+ 51 2240
= 2249 2250
spec 2206 2173 2207
spec 2251 51 2252
subst 2179 2181 2175 2248 2253
s 2174
= 1 2178
+ 2174 0
s 2257
= 2258 198
add0 2174
law 2260
refl 2258
law 2262
subst 2259 2257 2174 2261 2263
addS 2174 0
law 2265
subst 2179 2258 2255 2264 2266
refl 2178
law 2268
subst 2256 2178 2255 2267 2269
= 1409 198
= 1408 1
s 2173
= 1 2180
+ 2173 0
s 2275
= 2276 198
add0 2173
law 2278
refl 2276
law 2280
subst 2277 2275 2173 2279 2281
addS 2173 0
law 2283
subst 2183 2276 2273 2282 2284
refl 2180
law 2286
subst 2274 2180 2273 2285 2287
= 1408 198
= 1407 1
s 2172
= 1 2184
+ 2172 0
s 2293
= 2294 198
add0 2172
law 2296
refl 2294
law 2298
subst 2295 2293 2172 2297 2299
addS 2172 0
law 2301
subst 2187 2294 2291 2300 2302
refl 2184
law 2304
subst 2292 2184 2291 2303 2305
= 1407 198
= 1406 1
s 2171
= 1 2188
+ 2171 0
s 2311
= 2312 198
add0 2171
law 2314
refl 2312
law 2316
subst 2313 2311 2171 2315 2317
addS 2171 0
law 2319
subst 2191 2312 2309 2318 2320
refl 2188
law 2322
subst 2310 2188 2309 2321 2323
= 1406 198
= 1303 1
s 2170
= 1 2192
+ 2170 0
s 2329
= 2330 198
add0 2170
law 2332
refl 2330
law 2334
subst 2331 2329 2170 2333 2335
addS 2170 0
law 2337
subst 2195 2330 2327 2336 2338
refl 2192
law 2340
subst 2328 2192 2327 2339 2341
= 1303 198
= 1302 1
s 2169
= 1 2196
= 2196 1
+ 2169 0
s 2348
= 2349 198
add0 2169
law 2351
refl 2349
law 2353
subst 2350 2348 2169 2352 2354
addS 2169 0
law 2356
subst 2347 2349 2345 2355 2357
refl 2196
law 2359
subst 2346 2196 2345 2358 2360
= 1302 198
= 1 2169
= 2169 1
+ 51 0
s 2365
= 2366 198
add0 51
law 2368
refl 2366
law 2370
subst 2367 2365 51 2369 2371
addS 51 0
law 2373
subst 2364 2366 221 2372 2374
refl 2169
law 2376
subst 2363 2169 221 2375 2377
refl 1302
law 2379
subst 2362 221 2169 2378 2380
subst 2344 2345 2196 2361 2381
subst 2344 2196 2170 2209 2382
refl 1303
law 2384
subst 2343 1302 2170 2383 2385
subst 2326 2327 2192 2342 2386
subst 2326 2192 2171 2218 2387
refl 1406
law 2389
subst 2325 1303 2171 2388 2390
subst 2308 2309 2188 2324 2391
subst 2308 2188 2172 2227 2392
refl 1407
law 2394
subst 2307 1406 2172 2393 2395
subst 2290 2291 2184 2306 2396
subst 2290 2184 2173 2236 2397
refl 1408
law 2399
subst 2289 1407 2173 2398 2400
subst 2272 2273 2180 2288 2401
subst 2272 2180 2174 2245 2402
refl 1409
law 2404
subst 2271 1408 2174 2403 2405
subst 2177 2255 2178 2270 2406
subst 2177 2178 2175 2254 2407
subst 2176 1409 2175 2408 2405
+ 2169 2173
spec 2201 2173 2208
+ 2169 1407
= 2412 2199
refl 2412
law 2414
subst 2413 1407 2173 2398 2415
+ 1 1407
= 2165 2417
refl 2165
law 2419
subst 2418 221 2169 2378 2420
subst 2168 2412 2410 2416 2421
subst 2168 2410 2175 2411 2422
subst 2168 2175 1409 2409 2423
mp 2166 2167 2424
intro 2425
mp 2151 2164 2426
mp 2147 1737 2427
intro 2428
mp 1714 1737 2429
intro 2430
mp 1660 2146 2431
intro 2432
dne 2433
intro 2434
mp 1715 1737 2435
= 17 117
= 1849 1661
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
spec 1874 117 1888
spec 1913 117 1945
mp 1903 2446 1959
imp 1535 1691
all 2448
all 2449
imp 2450 1570
imp 2451 89
imp 2452 89
imp 237 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 1660 1896
imp 2461 2462
imp 1789 1983
all 2464
* 257 342
+ 2466 1415
= 2467 1418
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
imp 1848 2475
imp 2476 89
imp 2477 89
imp 1870 2478
imp 2479 89
* 342 17
+ 2481 1415
= 2482 1418
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
imp 1413 2490
imp 2491 89
imp 2492 89
imp 1848 2493
imp 2494 89
all 2026
imp 2495 2496
spec 1674 117 1737
spec 2497 132 2498
mp 2038 1737 1737
intro 2500
intro 2501
mp 2040 1737 2502
intro 2503
dne 2504
mp 1870 1737 1737
intro 2506
intro 2507
mp 2037 2505 2508
intro 2509
dne 2510
mp 1870 1737 2511
mp 1848 1737 2141
* 132 117
* 117 132
* 1 257
= 487 2516
spec 66 132 1737
spec 2517 117 2518
mp 2035 1737 1737
intro 2520
intro 2521
mp 2037 2505 2522
intro 2523
dne 2524
subst 1659 2514 2515 2519 2525
mp 2474 2513 2526
intro 2527
mp 2477 2512 2528
intro 2529
mp 2480 2499 2530
spec 2465 5 2531
spec 2463 1 2532
mp 1651 2533 1737
mp 1660 2534 1737
mp 1668 2447 2535
mp 2444 2445 2536
mp 1744 2537 2134
mp 1870 2538 2511
mp 2437 1737 2539
intro 2540
mp 1714 1737 2541
intro 2542
mp 1660 2543 2431
intro 2544
dne 2545
intro 2546
mp 1716 2436 2547
intro 2548
gen 2549
gen 2550
mp 1721 1842 2551
intro 2552
mp 1724 1841 2553
intro 2554
intro 2555
mp 1437 1737 1737
intro 2557
intro 2558
mp 1439 1737 2559
intro 2560
dne 2561
mp 1437 2556 2562
intro 2563
mp 1435 1737 1737
intro 2565
intro 2566
mp 1439 1737 2567
intro 2568
dne 2569
mp 1435 2564 2570
intro 2571
mp 1440 1737 1737
intro 2573
intro 2574
mp 1442 1737 2575
intro 2576
dne 2577
mp 1440 2572 2578
intro 2579
mp 1433 1737 1737
intro 2581
intro 2582
mp 1442 1737 2583
intro 2584
dne 2585
mp 1433 2580 2586
intro 2587
mp 1443 1737 1737
intro 2589
intro 2590
mp 1445 1737 2591
intro 2592
dne 2593
mp 1443 2588 2594
intro 2595
intro 1842
intro 2597
mp 1445 1737 2598
intro 2599
dne 2600
mp 1431 2596 2601
intro 2602
mp 1446 2603 1737
mp 1840 1737 2604
intro 2605
gen 2606
mp 1448 1829 2607
intro 2608
dne 2609
intro 2610
gen 2611
gen 2612
mp 1730 1814 2613
intro 2614
imp 1233 1551
all 2616
all 2617
imp 2618 1520
imp 2619 89
imp 2620 89
imp 237 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 1669
all 2630
imp 1671 2631
all 2632
imp 241 1214
all 2634
all 2635
imp 2636 1483
imp 2637 89
imp 2638 89
imp 237 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 1660 1713
imp 2647 2648
all 2649
ind 1671
imp 241 1551
all 2652
all 2653
imp 2654 1483
imp 2655 89
imp 2656 89
imp 237 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2665 1432
spec 1496 17 1737
spec 2666 1 2667
mp 2647 2668 1737
= 1652 1859
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
spec 1506 1409 1737
spec 2676 1 2677
subst 1882 1 51 2669 2678
mp 1659 1737 2679
intro 2680
dne 2681
intro 2682
intro 2683
gen 2684
mp 2650 2651 2685
* 1 132
= 5 2687
imp 2688 89
imp 2461 2689
imp 2690 89
imp 2691 89
all 2692
s 988
= 174 2694
imp 2695 89
all 2696
imp 2697 89
imp 2698 1691
all 2699
all 2700
s 1028
* 2702 5
s 2703
= 367 2704
imp 2705 89
all 2706
imp 2707 89
* 1 2704
+ 2709 117
= 17 2710
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
imp 2708 2715
imp 2716 89
imp 2717 89
imp 2701 2718
imp 2719 89
imp 2720 89
imp 237 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
= 174 1135
imp 2730 89
all 2731
imp 2732 89
imp 2733 1775
all 2734
all 2735
* 1229 5
s 2737
= 367 2738
imp 2739 89
all 2740
imp 2741 89
* 1 2738
+ 2743 117
= 17 2744
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
imp 2742 2749
imp 2750 89
imp 2751 89
imp 2736 2752
imp 2753 89
imp 2754 89
imp 237 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
= 5 2516
imp 2764 89
imp 2763 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2729 2770
imp 1233 1775
all 2772
all 2773
imp 2774 1520
imp 2775 89
imp 2776 89
imp 237 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 1535 2001
all 2786
all 2787
imp 2788 1570
imp 2789 89
imp 2790 89
imp 237 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
* 1 342
= 5 2800
imp 2801 89
imp 2799 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2785 2807
all 2808
spec 1592 117 1737
spec 2809 5 2810
spec 2771 1 2811
mp 2629 2812 1737
= 1875 1418
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
= 1875 1850
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2821 2828
refl 51
law 2830
refl 5
law 2832
subst 1434 5 2687 1737 2833
* 342 342
+ 2835 1415
= 2836 1418
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
* 17 342
+ 2844 1415
+ 2835 1417
= 2845 2846
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
* 117 988
+ 2854 1415
* 988 988
+ 2856 1417
= 2855 2857
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
+ 2856 1415
= 2865 1859
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
= 2855 1859
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2872 2879
imp 2864 2880
* 132 1135
+ 2882 1415
= 2883 1904
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
= 2883 1859
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 1882 2897
imp 2890 2898
all 2899
spec 1942 2687 1943
spec 2900 2115 2901
spec 2881 51 2902
= 1875 1975
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
+ 2047 1417
= 1612 2911
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2910 2918
+ 323 1417
= 1745 2920
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 1938 2927
all 2928
all 2929
spec 1606 1409 1737
spec 2930 1 2931
spec 2929 132 2932
spec 2919 132 2933
imp 2763 1983
spec 2935 1 1737
mp 2461 2936 1737
mp 1660 2937 1737
mp 1896 2934 2938
mp 2853 2903 2939
= 2865 1418
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2061 2947
spec 1636 132 1737
spec 2948 117 2949
mp 2041 2950 1737
mp 2843 2940 2951
subst 1659 2687 5 2834 2952
subst 1903 51 51 2831 2953
mp 2820 1737 2954
intro 2955
dne 2956
intro 2957
mp 2829 1737 2958
intro 2959
* 51 132
spec 56 132 1737
* 51 988
+ 2963 1417
= 1652 2964
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
* 51 17
+ 2972 1417
= 1612 2973
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2820 2980
spec 2929 51 2932
spec 2981 132 2982
mp 1659 2983 1737
subst 2971 2687 5 2834 2984
subst 1903 2961 132 2962 2985
intro 2986
mp 2829 1737 2987
intro 2988
mp 1660 2960 2989
intro 2990
dne 2991
intro 2992
mp 2688 1737 1737
intro 2994
intro 2995
mp 2690 1737 2996
intro 2997
dne 2998
mp 2688 2993 2999
intro 3000
mp 2461 1737 1737
intro 3002
intro 3003
mp 2690 1737 3004
intro 3005
dne 3006
mp 2461 3001 3007
intro 3008
mp 2691 3009 1737
mp 2829 1737 3010
intro 3011
gen 3012
mp 2693 2813 3013
intro 3014
dne 3015
intro 3016
gen 3017
intro 3018
gen 3019
mp 2633 2686 3020
intro 3021
gen 3022
gen 3023
mp 1675 2615 3024
intro 3025
= 5 0
imp 3027 89
= 5 51
imp 3029 89
= 222 17
imp 3031 89
all 3032
imp 3033 89
= 5 221
imp 3035 89
+ 1302 1
= 3037 17
imp 3038 89
all 3039
imp 3040 89
= 5 1302
imp 3042 89
= 1304 17
imp 3044 89
all 3045
imp 3046 89
= 5 1303
imp 3048 89
+ 1406 1
= 3050 17
imp 3051 89
all 3052
imp 3053 89
= 5 1406
imp 3055 89
+ 1407 1
= 3057 17
imp 3058 89
all 3059
imp 3060 89
= 5 1407
imp 3062 89
+ 1408 1
= 3064 17
imp 3065 89
all 3066
imp 3067 89
= 5 1408
imp 3069 89
+ 1409 1
= 3071 17
imp 3072 89
all 3073
imp 3074 89
= 174 17
imp 3076 89
all 3077
imp 3078 89
spec 186 5 1737
= 3071 5
imp 3081 89
all 3082
imp 3083 89
= 367 5
imp 3085 89
all 3086
imp 3087 89
imp 3084 3088
imp 1744 3089
= 1027 17
imp 3091 89
all 3092
imp 3093 89
= 1027 5
imp 3095 89
all 3096
imp 3097 89
imp 113 3098
imp 3094 3099
all 3100
spec 130 6 1737
spec 3101 1409 3102
spec 3090 5 3103
mp 1611 3104 1737
mp 3075 3105 1737
mp 3079 3080 3106
intro 3107
dne 3108
intro 3109
= 1408 5
imp 3111 89
= 3064 5
imp 3113 89
all 3114
imp 3115 89
imp 2272 89
imp 3117 3084
imp 3116 3118
spec 215 1408 1737
spec 3119 5 3120
mp 3068 3121 1737
= 1 1408
subst 3123 1408 5 1737 2400
mp 3069 1737 3124
intro 3125
mp 3112 3122 3126
mp 3075 3110 3127
mp 1634 1737 3128
intro 3129
subst 1434 5 1408 1737 2833
* 1408 1408
* 1409 0
+ 3132 3133
= 3134 1418
imp 3135 89
all 3136
imp 3137 89
+ 3132 1415
= 3139 1418
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
spec 3144 0 1737
* 1409 1407
+ 51 3146
= 3134 3147
spec 3136 1407 1737
= 3134 1
+ 51 2175
+ 51 3151
+ 51 3152
+ 51 3153
+ 51 3154
+ 51 3155
+ 51 3156
+ 51 3157
+ 51 3158
+ 51 3159
+ 51 3160
+ 51 3161
+ 51 3162
+ 51 3163
+ 51 3164
+ 51 3165
+ 51 3166
+ 51 3167
+ 51 3168
+ 51 3169
+ 51 3170
+ 51 3171
+ 51 3172
+ 51 3173
+ 51 3174
+ 51 3175
+ 51 3176
+ 51 3177
+ 51 3178
+ 51 3179
+ 51 3180
+ 51 3181
+ 51 3182
+ 51 3183
+ 51 3184
+ 51 3185
+ 51 3186
+ 51 3187
+ 51 3188
+ 51 3189
+ 51 3190
= 1 3147
= 3147 294
= 3146 1
* 2175 2173
= 3195 1
+ 2173 3184
= 3197 1
+ 2172 3184
+ 51 3199
= 3200 294
= 3199 1
+ 2171 3184
+ 51 3203
= 3204 294
= 3203 1
+ 2170 3184
+ 51 3207
= 3208 294
= 3207 1
+ 2169 3184
+ 51 3211
= 3212 294
spec 2201 3184 2208
refl 3212
law 3215
subst 3213 3211 3186 3214 3216
spec 2215 3184 2216
subst 3210 3212 3187 3217 3218
refl 3208
law 3220
subst 3209 3207 3187 3219 3221
spec 2224 3184 2225
subst 3206 3208 3188 3222 3223
refl 3204
law 3225
subst 3205 3203 3188 3224 3226
spec 2233 3184 2234
subst 3202 3204 3189 3227 3228
refl 3200
law 3230
subst 3201 3199 3189 3229 3231
spec 2242 3184 2243
subst 3198 3200 3190 3232 3233
* 51 2173
* 2174 2173
+ 3235 3236
= 3237 1
+ 2173 3236
= 3239 2240
= 3236 1
+ 2173 3178
= 3242 1
+ 2172 3178
+ 51 3244
= 3245 294
= 3244 1
+ 2171 3178
+ 51 3248
= 3249 294
= 3248 1
+ 2170 3178
+ 51 3252
= 3253 294
= 3252 1
+ 2169 3178
+ 51 3256
= 3257 294
spec 2201 3178 2208
refl 3257
law 3260
subst 3258 3256 3180 3259 3261
spec 2215 3178 2216
subst 3255 3257 3181 3262 3263
refl 3253
law 3265
subst 3254 3252 3181 3264 3266
spec 2224 3178 2225
subst 3251 3253 3182 3267 3268
refl 3249
law 3270
subst 3250 3248 3182 3269 3271
spec 2233 3178 2234
subst 3247 3249 3183 3272 3273
refl 3245
law 3275
subst 3246 3244 3183 3274 3276
spec 2242 3178 2243
subst 3243 3245 3184 3277 3278
* 2173 2173
+ 3235 3280
= 3281 1
+ 2173 3280
= 3283 2240
= 3280 1
+ 2173 3172
= 3286 1
+ 2172 3172
+ 51 3288
= 3289 294
= 3288 1
+ 2171 3172
+ 51 3292
= 3293 294
= 3292 1
+ 2170 3172
+ 51 3296
= 3297 294
= 3296 1
+ 2169 3172
+ 51 3300
= 3301 294
spec 2201 3172 2208
refl 3301
law 3304
subst 3302 3300 3174 3303 3305
spec 2215 3172 2216
subst 3299 3301 3175 3306 3307
refl 3297
law 3309
subst 3298 3296 3175 3308 3310
spec 2224 3172 2225
subst 3295 3297 3176 3311 3312
refl 3293
law 3314
subst 3294 3292 3176 3313 3315
spec 2233 3172 2234
subst 3291 3293 3177 3316 3317
refl 3289
law 3319
subst 3290 3288 3177 3318 3320
spec 2242 3172 2243
subst 3287 3289 3178 3321 3322
* 2172 2173
+ 3235 3324
= 3325 1
+ 2173 3324
= 3327 2240
= 3324 1
+ 2173 3166
= 3330 1
+ 2172 3166
+ 51 3332
= 3333 294
= 3332 1
+ 2171 3166
+ 51 3336
= 3337 294
= 3336 1
+ 2170 3166
+ 51 3340
= 3341 294
= 3340 1
+ 2169 3166
+ 51 3344
= 3345 294
spec 2201 3166 2208
refl 3345
law 3348
subst 3346 3344 3168 3347 3349
spec 2215 3166 2216
subst 3343 3345 3169 3350 3351
refl 3341
law 3353
subst 3342 3340 3169 3352 3354
spec 2224 3166 2225
subst 3339 3341 3170 3355 3356
refl 3337
law 3358
subst 3338 3336 3170 3357 3359
spec 2233 3166 2234
subst 3335 3337 3171 3360 3361
refl 3333
law 3363
subst 3334 3332 3171 3362 3364
spec 2242 3166 2243
subst 3331 3333 3172 3365 3366
* 2171 2173
+ 3235 3368
= 3369 1
+ 2173 3368
= 3371 2240
= 3368 1
+ 2173 3160
= 3374 1
+ 2172 3160
+ 51 3376
= 3377 294
= 3376 1
+ 2171 3160
+ 51 3380
= 3381 294
= 3380 1
+ 2170 3160
+ 51 3384
= 3385 294
= 3384 1
+ 2169 3160
+ 51 3388
= 3389 294
spec 2201 3160 2208
refl 3389
law 3392
subst 3390 3388 3162 3391 3393
spec 2215 3160 2216
subst 3387 3389 3163 3394 3395
refl 3385
law 3397
subst 3386 3384 3163 3396 3398
spec 2224 3160 2225
subst 3383 3385 3164 3399 3400
refl 3381
law 3402
subst 3382 3380 3164 3401 3403
spec 2233 3160 2234
subst 3379 3381 3165 3404 3405
refl 3377
law 3407
subst 3378 3376 3165 3406 3408
spec 2242 3160 2243
subst 3375 3377 3166 3409 3410
* 2170 2173
+ 3235 3412
= 3413 1
+ 2173 3412
= 3415 2240
= 3412 1
+ 2173 3154
= 3418 1
+ 2172 3154
+ 51 3420
= 3421 294
= 3420 1
+ 2171 3154
+ 51 3424
= 3425 294
= 3424 1
+ 2170 3154
+ 51 3428
= 3429 294
= 3428 1
+ 2169 3154
+ 51 3432
= 3433 294
spec 2201 3154 2208
refl 3433
law 3436
subst 3434 3432 3156 3435 3437
spec 2215 3154 2216
subst 3431 3433 3157 3438 3439
refl 3429
law 3441
subst 3430 3428 3157 3440 3442
spec 2224 3154 2225
subst 3427 3429 3158 3443 3444
refl 3425
law 3446
subst 3426 3424 3158 3445 3447
spec 2233 3154 2234
subst 3423 3425 3159 3448 3449
refl 3421
law 3451
subst 3422 3420 3159 3450 3452
spec 2242 3154 2243
subst 3419 3421 3160 3453 3454
* 2169 2173
+ 3235 3456
= 3457 1
+ 2173 3456
= 3459 2240
= 3456 1
+ 2173 2173
= 3462 1
+ 2172 2173
+ 51 3464
= 3465 294
= 3464 1
+ 2171 2173
+ 51 3468
= 3469 294
= 3468 1
+ 2170 2173
+ 51 3472
= 3473 294
= 3472 1
+ 51 2410
= 3476 294
refl 3476
law 3478
subst 3477 2410 2175 2411 3479
spec 2215 2173 2216
subst 3475 3476 3151 3480 3481
refl 3473
law 3483
subst 3474 3472 3151 3482 3484
spec 2224 2173 2225
subst 3471 3473 3152 3485 3486
refl 3469
law 3488
subst 3470 3468 3152 3487 3489
spec 2233 2173 2234
subst 3467 3469 3153 3490 3491
refl 3465
law 3493
subst 3466 3464 3153 3492 3494
spec 2242 2173 2243
subst 3463 3465 3154 3495 3496
+ 3235 3235
= 3498 1
+ 2173 3235
= 3500 2240
= 3235 1
* 51 2172
+ 636 3503
= 3504 1
+ 51 3503
= 3506 294
= 3503 1
* 51 2171
+ 636 3509
= 3510 1
+ 51 3509
= 3512 294
= 3509 1
* 51 2170
+ 636 3515
= 3516 1
+ 51 3515
= 3518 294
= 3515 1
* 51 2169
+ 636 3521
= 3522 1
+ 51 3521
= 3524 294
= 3521 1
+ 636 636
= 3527 1
+ 51 636
= 3529 294
spec 56 51 1737
refl 3529
law 3532
subst 3530 636 51 3531 3533
+ 1 636
= 3527 3535
refl 3527
law 3537
subst 3536 636 51 3531 3538
subst 3528 3529 2169 3534 3539
* 51 294
+ 636 55
= 3541 3542
* 51 8
+ 223 55
= 3544 3545
all 3546
spec 74 51 1737
spec 3547 51 3548
spec 3543 51 3549
subst 3526 3527 2169 3540 3550
refl 3524
law 3552
subst 3525 3521 2169 3551 3553
+ 1 3521
= 3522 3555
refl 3522
law 3557
subst 3556 636 51 3531 3558
subst 3523 3524 2170 3554 3559
spec 3543 2169 3549
subst 3520 3522 2170 3560 3561
refl 3518
law 3563
subst 3519 3515 2170 3562 3564
+ 1 3515
= 3516 3566
refl 3516
law 3568
subst 3567 636 51 3531 3569
subst 3517 3518 2171 3565 3570
spec 3543 2170 3549
subst 3514 3516 2171 3571 3572
refl 3512
law 3574
subst 3513 3509 2171 3573 3575
+ 1 3509
= 3510 3577
refl 3510
law 3579
subst 3578 636 51 3531 3580
subst 3511 3512 2172 3576 3581
spec 3543 2171 3549
subst 3508 3510 2172 3582 3583
refl 3506
law 3585
subst 3507 3503 2172 3584 3586
+ 1 3503
= 3504 3588
refl 3504
law 3590
subst 3589 636 51 3531 3591
subst 3505 3506 2173 3587 3592
spec 3543 2172 3549
subst 3502 3504 2173 3593 3594
refl 3500
law 3596
subst 3501 3235 2173 3595 3597
+ 1 3235
= 3498 3599
refl 3498
law 3601
subst 3600 3235 2173 3595 3602
subst 3499 3500 3462 3598 3603
* 2169 1
+ 55 55
= 3605 3606
* 2202 1
+ 55 59
= 3608 3609
all 3610
spec 80 51 1737
spec 3611 51 3612
spec 3607 2173 3613
subst 3461 3498 3462 3604 3614
subst 3461 3462 3154 3497 3615
refl 3459
law 3617
subst 3460 3456 3154 3616 3618
+ 1 3456
= 3457 3620
refl 3457
law 3622
subst 3621 3235 2173 3595 3623
subst 3458 3459 3418 3619 3624
* 2170 1
+ 55 3605
= 3626 3627
spec 3611 2169 3612
spec 3628 2173 3629
subst 3417 3457 3418 3625 3630
subst 3417 3418 3160 3455 3631
refl 3415
law 3633
subst 3416 3412 3160 3632 3634
+ 1 3412
= 3413 3636
refl 3413
law 3638
subst 3637 3235 2173 3595 3639
subst 3414 3415 3374 3635 3640
* 2171 1
+ 55 3626
= 3642 3643
spec 3611 2170 3612
spec 3644 2173 3645
subst 3373 3413 3374 3641 3646
subst 3373 3374 3166 3411 3647
refl 3371
law 3649
subst 3372 3368 3166 3648 3650
+ 1 3368
= 3369 3652
refl 3369
law 3654
subst 3653 3235 2173 3595 3655
subst 3370 3371 3330 3651 3656
* 2172 1
+ 55 3642
= 3658 3659
spec 3611 2171 3612
spec 3660 2173 3661
subst 3329 3369 3330 3657 3662
subst 3329 3330 3172 3367 3663
refl 3327
law 3665
subst 3328 3324 3172 3664 3666
+ 1 3324
= 3325 3668
refl 3325
law 3670
subst 3669 3235 2173 3595 3671
subst 3326 3327 3286 3667 3672
* 2173 1
+ 55 3658
= 3674 3675
spec 3611 2172 3612
spec 3676 2173 3677
subst 3285 3325 3286 3673 3678
subst 3285 3286 3178 3323 3679
refl 3283
law 3681
subst 3284 3280 3178 3680 3682
+ 1 3280
= 3281 3684
refl 3281
law 3686
subst 3685 3235 2173 3595 3687
subst 3282 3283 3242 3683 3688
* 2174 1
+ 55 3674
= 3690 3691
spec 3611 2173 3612
spec 3692 2173 3693
subst 3241 3281 3242 3689 3694
subst 3241 3242 3184 3279 3695
refl 3239
law 3697
subst 3240 3236 3184 3696 3698
+ 1 3236
= 3237 3700
refl 3237
law 3702
subst 3701 3235 2173 3595 3703
subst 3238 3239 3197 3699 3704
* 2175 1
+ 55 3690
= 3706 3707
spec 3611 2174 3612
spec 3708 2173 3709
subst 3196 3237 3197 3705 3710
subst 3196 3197 3190 3234 3711
* 2175 1407
= 3713 3706
refl 3713
law 3715
subst 3714 1407 2173 2398 3716
* 1 1407
= 3146 3718
refl 3146
law 3720
subst 3719 1409 2175 2408 3721
subst 3194 3713 3195 3717 3722
subst 3194 3195 3190 3712 3723
refl 3147
law 3725
subst 3193 3146 3190 3724 3726
subst 3192 3147 3191 3727 3726
+ 3191 0
add0 3191
law 3730
+ 3191 3133
+ 3191 1
= 3732 3733
= 3133 1
* 2175 0
mul0 2175
law 3737
* 1 0
= 3133 3739
refl 3133
law 3741
subst 3740 1409 2175 2408 3742
subst 3735 3736 0 3738 3743
refl 3732
law 3745
subst 3734 3133 0 3744 3746
+ 1 3133
= 3134 3748
= 3132 1
* 2174 2174
= 3751 1
+ 2174 3184
= 3753 1
+ 51 3197
= 3755 294
refl 3755
law 3757
subst 3756 3197 3190 3234 3758
spec 2251 3184 2252
subst 3754 3755 3191 3759 3760
* 51 2174
* 2173 2174
+ 3762 3763
= 3764 1
+ 2174 3763
= 3766 2249
= 3763 1
+ 2174 3177
= 3769 1
+ 2173 3177
+ 51 3771
= 3772 294
= 3771 1
+ 2172 3177
+ 51 3775
= 3776 294
= 3775 1
+ 2171 3177
+ 51 3779
= 3780 294
= 3779 1
+ 2170 3177
+ 51 3783
= 3784 294
= 3783 1
+ 2169 3177
+ 51 3787
= 3788 294
spec 2201 3177 2208
refl 3788
law 3791
subst 3789 3787 3179 3790 3792
spec 2215 3177 2216
subst 3786 3788 3180 3793 3794
refl 3784
law 3796
subst 3785 3783 3180 3795 3797
spec 2224 3177 2225
subst 3782 3784 3181 3798 3799
refl 3780
law 3801
subst 3781 3779 3181 3800 3802
spec 2233 3177 2234
subst 3778 3780 3182 3803 3804
refl 3776
law 3806
subst 3777 3775 3182 3805 3807
spec 2242 3177 2243
subst 3774 3776 3183 3808 3809
refl 3772
law 3811
subst 3773 3771 3183 3810 3812
spec 2251 3177 2252
subst 3770 3772 3184 3813 3814
* 2172 2174
+ 3762 3816
= 3817 1
+ 2174 3816
= 3819 2249
= 3816 1
+ 2174 3170
= 3822 1
+ 2173 3170
+ 51 3824
= 3825 294
= 3824 1
+ 2172 3170
+ 51 3828
= 3829 294
= 3828 1
+ 2171 3170
+ 51 3832
= 3833 294
= 3832 1
+ 2170 3170
+ 51 3836
= 3837 294
= 3836 1
+ 2169 3170
+ 51 3840
= 3841 294
spec 2201 3170 2208
refl 3841
law 3844
subst 3842 3840 3172 3843 3845
spec 2215 3170 2216
subst 3839 3841 3173 3846 3847
refl 3837
law 3849
subst 3838 3836 3173 3848 3850
spec 2224 3170 2225
subst 3835 3837 3174 3851 3852
refl 3833
law 3854
subst 3834 3832 3174 3853 3855
spec 2233 3170 2234
subst 3831 3833 3175 3856 3857
refl 3829
law 3859
subst 3830 3828 3175 3858 3860
spec 2242 3170 2243
subst 3827 3829 3176 3861 3862
refl 3825
law 3864
subst 3826 3824 3176 3863 3865
spec 2251 3170 2252
subst 3823 3825 3177 3866 3867
* 2171 2174
+ 3762 3869
= 3870 1
+ 2174 3869
= 3872 2249
= 3869 1
+ 2174 3163
= 3875 1
+ 2173 3163
+ 51 3877
= 3878 294
= 3877 1
+ 2172 3163
+ 51 3881
= 3882 294
= 3881 1
+ 2171 3163
+ 51 3885
= 3886 294
= 3885 1
+ 2170 3163
+ 51 3889
= 3890 294
= 3889 1
+ 2169 3163
+ 51 3893
= 3894 294
spec 2201 3163 2208
refl 3894
law 3897
subst 3895 3893 3165 3896 3898
spec 2215 3163 2216
subst 3892 3894 3166 3899 3900
refl 3890
law 3902
subst 3891 3889 3166 3901 3903
spec 2224 3163 2225
subst 3888 3890 3167 3904 3905
refl 3886
law 3907
subst 3887 3885 3167 3906 3908
spec 2233 3163 2234
subst 3884 3886 3168 3909 3910
refl 3882
law 3912
subst 3883 3881 3168 3911 3913
spec 2242 3163 2243
subst 3880 3882 3169 3914 3915
refl 3878
law 3917
subst 3879 3877 3169 3916 3918
spec 2251 3163 2252
subst 3876 3878 3170 3919 3920
* 2170 2174
+ 3762 3922
= 3923 1
+ 2174 3922
= 3925 2249
= 3922 1
+ 2174 3156
= 3928 1
+ 2173 3156
+ 51 3930
= 3931 294
= 3930 1
+ 2172 3156
+ 51 3934
= 3935 294
= 3934 1
+ 2171 3156
+ 51 3938
= 3939 294
= 3938 1
+ 2170 3156
+ 51 3942
= 3943 294
= 3942 1
+ 2169 3156
+ 51 3946
= 3947 294
spec 2201 3156 2208
refl 3947
law 3950
subst 3948 3946 3158 3949 3951
spec 2215 3156 2216
subst 3945 3947 3159 3952 3953
refl 3943
law 3955
subst 3944 3942 3159 3954 3956
spec 2224 3156 2225
subst 3941 3943 3160 3957 3958
refl 3939
law 3960
subst 3940 3938 3160 3959 3961
spec 2233 3156 2234
subst 3937 3939 3161 3962 3963
refl 3935
law 3965
subst 3936 3934 3161 3964 3966
spec 2242 3156 2243
subst 3933 3935 3162 3967 3968
refl 3931
law 3970
subst 3932 3930 3162 3969 3971
spec 2251 3156 2252
subst 3929 3931 3163 3972 3973
* 2169 2174
+ 3762 3975
= 3976 1
+ 2174 3975
= 3978 2249
= 3975 1
+ 2174 2174
= 3981 1
+ 2173 2174
+ 51 3983
= 3984 294
= 3983 1
+ 2172 2174
+ 51 3987
= 3988 294
= 3987 1
+ 2171 2174
+ 51 3991
= 3992 294
= 3991 1
+ 2170 2174
+ 51 3995
= 3996 294
= 3995 1
+ 2169 2174
+ 51 3999
= 4000 294
spec 2201 2174 2208
refl 4000
law 4003
subst 4001 3999 3151 4002 4004
spec 2215 2174 2216
subst 3998 4000 3152 4005 4006
refl 3996
law 4008
subst 3997 3995 3152 4007 4009
spec 2224 2174 2225
subst 3994 3996 3153 4010 4011
refl 3992
law 4013
subst 3993 3991 3153 4012 4014
spec 2233 2174 2234
subst 3990 3992 3154 4015 4016
refl 3988
law 4018
subst 3989 3987 3154 4017 4019
spec 2242 2174 2243
subst 3986 3988 3155 4020 4021
refl 3984
law 4023
subst 3985 3983 3155 4022 4024
spec 2251 2174 2252
subst 3982 3984 3156 4025 4026
+ 3762 3762
= 4028 1
+ 2174 3762
= 4030 2249
= 3762 1
+ 636 3235
= 4033 1
+ 51 3235
= 4035 294
refl 4035
law 4037
subst 4036 3235 2173 3595 4038
= 4033 3599
refl 4033
law 4041
subst 4040 636 51 3531 4042
subst 4034 4035 2174 4039 4043
spec 3543 2173 3549
subst 4032 4033 2174 4044 4045
refl 4030
law 4047
subst 4031 3762 2174 4046 4048
+ 1 3762
= 4028 4050
refl 4028
law 4052
subst 4051 3762 2174 4046 4053
subst 4029 4030 3981 4049 4054
spec 3607 2174 3613
subst 3980 4028 3981 4055 4056
subst 3980 3981 3156 4027 4057
refl 3978
law 4059
subst 3979 3975 3156 4058 4060
+ 1 3975
= 3976 4062
refl 3976
law 4064
subst 4063 3762 2174 4046 4065
subst 3977 3978 3928 4061 4066
spec 3628 2174 3629
subst 3927 3976 3928 4067 4068
subst 3927 3928 3163 3974 4069
refl 3925
law 4071
subst 3926 3922 3163 4070 4072
+ 1 3922
= 3923 4074
refl 3923
law 4076
subst 4075 3762 2174 4046 4077
subst 3924 3925 3875 4073 4078
spec 3644 2174 3645
subst 3874 3923 3875 4079 4080
subst 3874 3875 3170 3921 4081
refl 3872
law 4083
subst 3873 3869 3170 4082 4084
+ 1 3869
= 3870 4086
refl 3870
law 4088
subst 4087 3762 2174 4046 4089
subst 3871 3872 3822 4085 4090
spec 3660 2174 3661
subst 3821 3870 3822 4091 4092
subst 3821 3822 3177 3868 4093
refl 3819
law 4095
subst 3820 3816 3177 4094 4096
+ 1 3816
= 3817 4098
refl 3817
law 4100
subst 4099 3762 2174 4046 4101
subst 3818 3819 3769 4097 4102
spec 3676 2174 3677
subst 3768 3817 3769 4103 4104
subst 3768 3769 3184 3815 4105
refl 3766
law 4107
subst 3767 3763 3184 4106 4108
+ 1 3763
= 3764 4110
refl 3764
law 4112
subst 4111 3762 2174 4046 4113
subst 3765 3766 3753 4109 4114
spec 3692 2174 3693
subst 3752 3764 3753 4115 4116
subst 3752 3753 3191 3761 4117
* 2174 1408
= 4119 3690
refl 4119
law 4121
subst 4120 1408 2174 2403 4122
* 1 1408
= 3132 4124
refl 3132
law 4126
subst 4125 1408 2174 2403 4127
subst 3750 4119 3751 4123 4128
subst 3750 3751 3191 4118 4129
refl 3134
law 4131
subst 3749 3132 3191 4130 4132
subst 3150 3732 3729 3747 4133
subst 3150 3729 3191 3731 4134
subst 3150 3191 3147 3728 4135
mp 3148 3149 4136
intro 4137
mp 3138 3145 4138
intro 4139
subst 1425 1408 5 3131 4140
mp 1634 1737 4141
intro 4142
mp 3070 3130 4143
intro 4144
dne 4145
intro 4146
= 1407 5
imp 4148 89
= 3057 5
imp 4150 89
all 4151
imp 4152 89
imp 2290 89
imp 4154 3116
imp 4153 4155
spec 215 1407 1737
spec 4156 5 4157
mp 3061 4158 1737
= 1 1407
subst 4160 1407 5 1737 2395
mp 3062 1737 4161
intro 4162
mp 4149 4159 4163
mp 3068 4147 4164
mp 1634 1737 4165
intro 4166
= 0 51
= 0 1
imp 4169 89
imp 426 4170
spec 194 0 1737
spec 4171 51 4172
= 2365 51
spec 296 0 1737
mp 4174 4175 2369
intro 4176
mp 298 4173 4177
= 294 221
imp 4179 89
all 4180
imp 4181 89
+ 0 637
= 4183 640
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
+ 17 639
= 4183 4191
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 657 4169
imp 4182 4199
imp 4198 4200
+ 117 637
= 4202 4191
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 657 109
imp 341 4210
imp 4209 4211
all 4212
spec 598 221 1737
spec 4213 0 4214
spec 4201 51 4215
* 1407 17
+ 4217 637
= 4218 640
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
+ 4217 639
= 4183 4226
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
* 1407 117
+ 4234 639
= 4183 4235
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
+ 4234 637
= 4243 4191
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4250 4198
imp 4242 4251
+ 117 639
= 4183 4253
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4209 4198
imp 4260 4261
all 4262
* 1407 1
+ 132 637
= 4265 4253
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
= 4265 4191
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4209 4279
imp 4272 4280
all 4281
all 4282
spec 620 221 1737
spec 4283 0 4284
spec 4263 4264 4285
spec 4252 51 4286
+ 0 639
= 4218 4288
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
= 702 4235
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4250 4302
= 702 4253
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4209 4310
all 4311
spec 532 221 1737
spec 4312 4264 4313
spec 4303 0 4314
* 1407 5
= 639 4316
imp 4317 89
all 4318
imp 4319 89
= 639 5
imp 4321 89
all 4322
imp 4323 89
= 702 4288
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 4324 4331
spec 540 221 1737
spec 4332 4264 4333
* 1302 1
* 221 4335
= 4336 4264
spec 4318 4335 1737
* 1302 5
* 221 4339
= 4340 1
+ 1 1
+ 1 4342
+ 1 4343
+ 1 4344
+ 1 4345
= 1 4316
= 4316 1
* 2173 5
= 4349 1
* 2172 5
+ 223 4351
= 4352 1
+ 1 3658
+ 5 4351
= 4355 8
= 4351 1
* 2171 5
+ 223 4358
= 4359 1
+ 1 3642
+ 5 4358
= 4362 8
= 4358 1
* 2170 5
+ 223 4365
= 4366 1
+ 1 3626
+ 5 4365
= 4369 8
= 4365 1
* 2169 5
+ 223 4372
= 4373 1
+ 1 3605
+ 5 4372
= 4376 8
= 4372 1
+ 223 223
= 4379 1
+ 1 55
+ 5 223
= 4382 8
spec 56 1 1737
refl 4381
law 4385
subst 4383 55 1 4384 4386
+ 1 223
= 4379 4388
refl 3606
law 4390
subst 4389 55 1 4384 4391
subst 4380 4381 4342 4387 4392
spec 3607 1 3613
subst 4378 3606 4342 4393 4394
refl 4375
law 4396
subst 4377 3605 4342 4395 4397
+ 1 4372
= 4373 4399
refl 3627
law 4401
subst 4400 55 1 4384 4402
subst 4374 4375 4343 4398 4403
spec 3628 1 3629
subst 4371 3627 4343 4404 4405
refl 4368
law 4407
subst 4370 3626 4343 4406 4408
+ 1 4365
= 4366 4410
refl 3643
law 4412
subst 4411 55 1 4384 4413
subst 4367 4368 4344 4409 4414
spec 3644 1 3645
subst 4364 3643 4344 4415 4416
refl 4361
law 4418
subst 4363 3642 4344 4417 4419
+ 1 4358
= 4359 4421
refl 3659
law 4423
subst 4422 55 1 4384 4424
subst 4360 4361 4345 4420 4425
spec 3660 1 3661
subst 4357 3659 4345 4426 4427
refl 4354
law 4429
subst 4356 3658 4345 4428 4430
+ 1 4351
= 4352 4432
refl 3675
law 4434
subst 4433 55 1 4384 4435
subst 4353 4354 4346 4431 4436
spec 3676 1 3677
subst 4350 3675 4346 4437 4438
= 4316 64
refl 4264
law 4441
subst 4440 1407 2173 2398 4442
subst 4348 3674 4346 4439 4443
subst 4347 4264 4346 4444 4442
* 2169 4343
+ 5 5
+ 5 4447
* 2169 4448
= 4449 1
+ 4343 4343
+ 4448 4448
= 4452 1
+ 4342 4343
+ 1 4454
+ 4447 4448
+ 5 4456
= 4457 8
+ 4447 1
+ 5 8
= 4459 4460
spec 23 1 1737
spec 22 1 4462
spec 4461 4343 4463
refl 4455
law 4465
subst 4458 4454 4345 4464 4466
+ 4448 1
+ 5 4459
= 4468 4469
spec 22 4342 4462
spec 4470 4343 4471
subst 4453 4455 4346 4467 4472
* 51 4343
+ 4474 4474
* 51 4448
+ 4476 4476
= 4477 1
+ 4343 4474
+ 4448 4476
= 4480 4468
= 4476 1
* 51 4342
+ 55 4483
* 51 4447
+ 223 4485
= 4486 1
+ 1 4483
+ 5 4485
= 4489 8
= 4485 1
spec 3547 1 3548
spec 3546 1 4492
subst 4491 3606 4342 4393 4493
refl 4488
law 4495
subst 4490 4483 4342 4494 4496
+ 1 4485
= 4486 4498
refl 4484
law 4500
subst 4499 55 1 4384 4501
subst 4487 4488 4343 4497 4502
spec 3546 4342 4492
subst 4482 4484 4343 4503 4504
refl 4479
law 4506
subst 4481 4474 4343 4505 4507
+ 1 4476
= 4477 4509
refl 4475
law 4511
subst 4510 4474 4343 4505 4512
subst 4478 4479 4451 4508 4513
spec 3607 4343 3613
subst 4450 4475 4451 4514 4515
subst 4450 4451 4346 4473 4516
* 2169 4335
* 2169 4339
= 4519 3605
= 4339 1
= 4339 64
refl 4335
law 4523
subst 4522 1302 2170 2383 4524
subst 4521 3626 4343 4406 4525
refl 4518
law 4527
subst 4520 4335 4343 4526 4528
* 1 4339
= 4340 4530
refl 4336
law 4532
subst 4531 221 2169 2378 4533
subst 4341 4518 4446 4529 4534
subst 4341 4446 4346 4517 4535
subst 4341 4346 4264 4445 4536
mp 4337 4338 4537
intro 4538
mp 4320 4334 4539
mp 4295 4315 4540
mp 4233 4287 4541
+ 4217 1415
= 4543 1418
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
all 4548
imp 4549 89
= 639 1409
imp 4551 89
all 4552
imp 4553 89
+ 4234 1415
= 4555 1859
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
imp 4562 4250
imp 4554 4563
imp 1882 4209
imp 4554 4565
all 4566
= 639 117
imp 4568 89
all 4569
imp 4570 89
imp 520 4209
imp 4571 4572
all 4573
all 4574
spec 630 221 1737
spec 4575 1409 4576
spec 4567 4264 4577
spec 4564 51 4578
* 221 1303
= 4580 1409
spec 4552 1303 1737
= 4580 1
* 2169 2171
= 4584 1
+ 2171 2171
= 4586 1
+ 2170 2171
+ 51 4588
= 4589 294
= 4588 1
+ 2169 2171
+ 51 4592
= 4593 294
spec 2201 2171 2208
refl 4593
law 4596
subst 4594 4592 2173 4595 4597
spec 2215 2171 2216
subst 4591 4593 2174 4598 4599
refl 4589
law 4601
subst 4590 4588 2174 4600 4602
spec 2224 2171 2225
subst 4587 4589 2175 4603 4604
+ 3509 3509
= 4606 1
+ 2171 3509
= 4608 2222
refl 4608
law 4610
subst 4609 3509 2171 3573 4611
= 4606 3577
refl 4606
law 4614
subst 4613 3509 2171 3573 4615
subst 4607 4608 4586 4612 4616
spec 3607 2171 3613
subst 4585 4606 4586 4617 4618
subst 4585 4586 2175 4605 4619
* 2169 1303
= 4621 3605
refl 4621
law 4623
subst 4622 1303 2171 2388 4624
* 1 1303
= 4580 4626
refl 4580
law 4628
subst 4627 221 2169 2378 4629
subst 4583 4621 4584 4625 4630
subst 4583 4584 2175 4620 4631
subst 4583 2175 1409 2409 4632
mp 4581 4582 4633
intro 4634
mp 4554 4579 4635
* 17 117
+ 4637 1415
= 4638 1418
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
mp 1622 1737 1737
intro 4646
intro 4647
mp 1624 1737 4648
intro 4649
dne 4650
mp 1619 1737 1737
intro 4652
intro 4653
mp 1621 4651 4654
intro 4655
dne 4656
subst 4645 5 1407 1737 4657
mp 4550 4636 4658
mp 4225 4542 4659
mp 4190 4216 4660
= 2169 221
spec 4180 51 1737
= 1 221
refl 221
law 4665
subst 4664 221 2169 2378 4666
mp 4662 4663 4667
intro 4668
mp 4182 4661 4669
+ 221 0
= 4671 221
spec 633 0 1737
= 4671 1
+ 1 0
= 4671 4675
refl 4671
law 4677
subst 4676 221 2169 2378 4678
subst 4674 2348 2169 2352 4679
subst 4674 2169 221 4667 4680
mp 4672 4673 4681
intro 4682
mp 635 4670 4683
mp 4168 4178 4684
intro 4685
dne 4686
mp 1634 1737 4687
intro 4688
mp 3063 4167 4689
intro 4690
dne 4691
intro 4692
= 1406 5
imp 4694 89
= 3050 5
imp 4696 89
all 4697
imp 4698 89
imp 2308 89
imp 4700 4153
imp 4699 4701
spec 215 1406 1737
spec 4702 5 4703
mp 3054 4704 1737
= 1 1406
subst 4706 1406 5 1737 2390
mp 3055 1737 4707
intro 4708
mp 4695 4705 4709
mp 3061 4693 4710
mp 1634 1737 4711
intro 4712
subst 1434 5 1406 1737 2833
* 1406 1406
+ 4715 3133
= 4716 1418
imp 4717 89
all 4718
imp 4719 89
+ 4715 1415
= 4721 1418
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
spec 4726 0 1737
* 1409 1302
+ 51 4728
= 4716 4729
spec 4718 1302 1737
= 4716 1
= 1 4729
= 4729 294
= 4728 1
* 2175 2170
= 4736 1
* 2174 2170
+ 3515 4738
= 4739 1
+ 2170 4738
= 4741 2213
= 4738 1
* 2173 2170
+ 3515 4744
= 4745 1
+ 2170 4744
= 4747 2213
= 4744 1
+ 2170 3157
= 4750 1
+ 2169 3157
+ 51 4752
= 4753 294
spec 2201 3157 2208
refl 4753
law 4756
subst 4754 4752 3159 4755 4757
spec 2215 3157 2216
subst 4751 4753 3160 4758 4759
* 2172 2170
+ 3515 4761
= 4762 1
+ 2170 4761
= 4764 2213
= 4761 1
* 2171 2170
+ 3515 4767
= 4768 1
+ 2170 4767
= 4770 2213
= 4767 1
+ 2170 3151
= 4773 1
+ 2169 3151
+ 51 4775
= 4776 294
spec 2201 3151 2208
refl 4776
law 4779
subst 4777 4775 3153 4778 4780
spec 2215 3151 2216
subst 4774 4776 3154 4781 4782
* 2170 2170
+ 3515 4784
= 4785 1
+ 2170 4784
= 4787 2213
= 4784 1
* 2169 2170
+ 3515 4790
= 4791 1
+ 2170 4790
= 4793 2213
= 4790 1
+ 2170 2170
= 4796 1
+ 2169 2170
+ 51 4798
= 4799 294
spec 2201 2170 2208
refl 4799
law 4802
subst 4800 4798 2172 4801 4803
spec 2215 2170 2216
subst 4797 4799 2173 4804 4805
+ 3515 3515
= 4807 1
+ 2170 3515
= 4809 2213
refl 4809
law 4811
subst 4810 3515 2170 3562 4812
= 4807 3566
refl 4807
law 4815
subst 4814 3515 2170 3562 4816
subst 4808 4809 4796 4813 4817
spec 3607 2170 3613
subst 4795 4807 4796 4818 4819
subst 4795 4796 2173 4806 4820
refl 4793
law 4822
subst 4794 4790 2173 4821 4823
+ 1 4790
= 4791 4825
refl 4791
law 4827
subst 4826 3515 2170 3562 4828
subst 4792 4793 3472 4824 4829
spec 3628 2170 3629
subst 4789 4791 3472 4830 4831
subst 4789 3472 3151 3482 4832
refl 4787
law 4834
subst 4788 4784 3151 4833 4835
+ 1 4784
= 4785 4837
refl 4785
law 4839
subst 4838 3515 2170 3562 4840
subst 4786 4787 4773 4836 4841
spec 3644 2170 3645
subst 4772 4785 4773 4842 4843
subst 4772 4773 3154 4783 4844
refl 4770
law 4846
subst 4771 4767 3154 4845 4847
+ 1 4767
= 4768 4849
refl 4768
law 4851
subst 4850 3515 2170 3562 4852
subst 4769 4770 3428 4848 4853
spec 3660 2170 3661
subst 4766 4768 3428 4854 4855
subst 4766 3428 3157 3440 4856
refl 4764
law 4858
subst 4765 4761 3157 4857 4859
+ 1 4761
= 4762 4861
refl 4762
law 4863
subst 4862 3515 2170 3562 4864
subst 4763 4764 4750 4860 4865
spec 3676 2170 3677
subst 4749 4762 4750 4866 4867
subst 4749 4750 3160 4760 4868
refl 4747
law 4870
subst 4748 4744 3160 4869 4871
+ 1 4744
= 4745 4873
refl 4745
law 4875
subst 4874 3515 2170 3562 4876
subst 4746 4747 3384 4872 4877
spec 3692 2170 3693
subst 4743 4745 3384 4878 4879
subst 4743 3384 3163 3396 4880
refl 4741
law 4882
subst 4742 4738 3163 4881 4883
+ 1 4738
= 4739 4885
refl 4739
law 4887
subst 4886 3515 2170 3562 4888
subst 4740 4741 3889 4884 4889
spec 3708 2170 3709
subst 4737 4739 3889 4890 4891
subst 4737 3889 3166 3901 4892
* 2175 1302
= 4894 3706
refl 4894
law 4896
subst 4895 1302 2170 2383 4897
* 1 1302
= 4728 4899
refl 4728
law 4901
subst 4900 1409 2175 2408 4902
subst 4735 4894 4736 4898 4903
subst 4735 4736 3166 4893 4904
refl 4729
law 4906
subst 4734 4728 3166 4905 4907
subst 4733 4729 3167 4908 4907
+ 3167 0
add0 3167
law 4911
+ 3167 3133
+ 3167 1
= 4913 4914
refl 4913
law 4916
subst 4915 3133 0 3744 4917
= 4716 3748
= 4715 1
* 2172 2172
= 4921 1
+ 2172 3162
= 4923 1
+ 2171 3162
+ 51 4925
= 4926 294
= 4925 1
+ 2170 3162
+ 51 4929
= 4930 294
= 4929 1
+ 2169 3162
+ 51 4933
= 4934 294
spec 2201 3162 2208
refl 4934
law 4937
subst 4935 4933 3164 4936 4938
spec 2215 3162 2216
subst 4932 4934 3165 4939 4940
refl 4930
law 4942
subst 4931 4929 3165 4941 4943
spec 2224 3162 2225
subst 4928 4930 3166 4944 4945
refl 4926
law 4947
subst 4927 4925 3166 4946 4948
spec 2233 3162 2234
subst 4924 4926 3167 4949 4950
* 2171 2172
+ 3503 4952
= 4953 1
+ 2172 4952
= 4955 2231
= 4952 1
+ 2172 3157
= 4958 1
+ 2171 3157
+ 51 4960
= 4961 294
= 4960 1
+ 51 4750
= 4964 294
refl 4964
law 4966
subst 4965 4750 3160 4760 4967
spec 2224 3157 2225
subst 4963 4964 3161 4968 4969
refl 4961
law 4971
subst 4962 4960 3161 4970 4972
spec 2233 3157 2234
subst 4959 4961 3162 4973 4974
* 2170 2172
+ 3503 4976
= 4977 1
+ 2172 4976
= 4979 2231
= 4976 1
+ 2172 3152
= 4982 1
+ 2171 3152
+ 51 4984
= 4985 294
= 4984 1
+ 2170 3152
+ 51 4988
= 4989 294
= 4988 1
+ 2169 3152
+ 51 4992
= 4993 294
spec 2201 3152 2208
refl 4993
law 4996
subst 4994 4992 3154 4995 4997
spec 2215 3152 2216
subst 4991 4993 3155 4998 4999
refl 4989
law 5001
subst 4990 4988 3155 5000 5002
spec 2224 3152 2225
subst 4987 4989 3156 5003 5004
refl 4985
law 5006
subst 4986 4984 3156 5005 5007
spec 2233 3152 2234
subst 4983 4985 3157 5008 5009
* 2169 2172
+ 3503 5011
= 5012 1
+ 2172 5011
= 5014 2231
= 5011 1
+ 2172 2172
= 5017 1
+ 2171 2172
+ 51 5019
= 5020 294
= 5019 1
+ 2170 2172
+ 51 5023
= 5024 294
= 5023 1
+ 2169 2172
+ 51 5027
= 5028 294
spec 2201 2172 2208
refl 5028
law 5031
subst 5029 5027 2174 5030 5032
spec 2215 2172 2216
subst 5026 5028 2175 5033 5034
refl 5024
law 5036
subst 5025 5023 2175 5035 5037
spec 2224 2172 2225
subst 5022 5024 3151 5038 5039
refl 5020
law 5041
subst 5021 5019 3151 5040 5042
spec 2233 2172 2234
subst 5018 5020 3152 5043 5044
+ 3503 3503
= 5046 1
+ 2172 3503
= 5048 2231
refl 5048
law 5050
subst 5049 3503 2172 3584 5051
= 5046 3588
refl 5046
law 5054
subst 5053 3503 2172 3584 5055
subst 5047 5048 5017 5052 5056
spec 3607 2172 3613
subst 5016 5046 5017 5057 5058
subst 5016 5017 3152 5045 5059
refl 5014
law 5061
subst 5015 5011 3152 5060 5062
+ 1 5011
= 5012 5064
refl 5012
law 5066
subst 5065 3503 2172 3584 5067
subst 5013 5014 4982 5063 5068
spec 3628 2172 3629
subst 4981 5012 4982 5069 5070
subst 4981 4982 3157 5010 5071
refl 4979
law 5073
subst 4980 4976 3157 5072 5074
+ 1 4976
= 4977 5076
refl 4977
law 5078
subst 5077 3503 2172 3584 5079
subst 4978 4979 4958 5075 5080
spec 3644 2172 3645
subst 4957 4977 4958 5081 5082
subst 4957 4958 3162 4975 5083
refl 4955
law 5085
subst 4956 4952 3162 5084 5086
+ 1 4952
= 4953 5088
refl 4953
law 5090
subst 5089 3503 2172 3584 5091
subst 4954 4955 4923 5087 5092
spec 3660 2172 3661
subst 4922 4953 4923 5093 5094
subst 4922 4923 3167 4951 5095
* 2172 1406
= 5097 3658
refl 5097
law 5099
subst 5098 1406 2172 2393 5100
* 1 1406
= 4715 5102
refl 4715
law 5104
subst 5103 1406 2172 2393 5105
subst 4920 5097 4921 5101 5106
subst 4920 4921 3167 5096 5107
refl 4716
law 5109
subst 4919 4715 3167 5108 5110
subst 4732 4913 4910 4918 5111
subst 4732 4910 3167 4912 5112
subst 4732 3167 4729 4909 5113
mp 4730 4731 5114
intro 5115
mp 4720 4727 5116
intro 5117
subst 1425 1406 5 4714 5118
mp 1634 1737 5119
intro 5120
mp 3056 4713 5121
intro 5122
dne 5123
intro 5124
= 1303 5
imp 5126 89
= 1304 5
imp 5128 89
all 5129
imp 5130 89
imp 2326 89
imp 5132 4699
imp 5131 5133
spec 215 1303 1737
spec 5134 5 5135
mp 3047 5136 1737
= 1 1303
subst 5138 1303 5 1737 2385
mp 3048 1737 5139
intro 5140
mp 5127 5137 5141
mp 3054 5125 5142
mp 1634 1737 5143
intro 5144
* 1303 17
+ 5146 637
= 5147 640
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
+ 5146 639
= 4183 5155
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
* 1303 117
+ 5163 639
= 4183 5164
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
+ 5163 637
= 5172 4191
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 5179 4198
imp 5171 5180
spec 4263 1312 4285
spec 5181 51 5182
= 5147 4288
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
= 702 5164
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
imp 5179 5197
spec 4312 1312 4313
spec 5198 0 5199
= 639 1310
imp 5201 89
all 5202
imp 5203 89
spec 4332 1312 4333
* 221 639
= 5206 1312
spec 5202 639 1737
* 221 637
= 5209 1
= 1 1310
= 1310 1
= 1310 64
refl 1312
law 5214
subst 5213 1303 2171 2388 5215
subst 5212 3642 4344 4417 5216
subst 5211 1312 4344 5217 5215
* 2169 4342
* 2169 4447
= 5220 1
+ 4342 4342
spec 4461 4342 4463
+ 4483 4483
+ 4485 4485
= 5225 1
+ 4342 4483
+ 4447 4485
= 5228 4459
refl 5227
law 5230
subst 5229 4483 4342 4494 5231
= 5225 4498
refl 5224
law 5234
subst 5233 4483 4342 4494 5235
subst 5226 5227 5222 5232 5236
spec 3607 4342 3613
subst 5221 5224 5222 5237 5238
subst 5221 5222 4344 5223 5239
* 2169 639
* 2169 637
= 5242 3605
= 637 1
= 637 64
refl 639
law 5246
subst 5245 221 2169 2378 5247
subst 5244 3605 4342 4395 5248
refl 5241
law 5250
subst 5243 639 4342 5249 5251
* 1 637
= 5209 5253
refl 5206
law 5255
subst 5254 221 2169 2378 5256
subst 5210 5241 5219 5252 5257
subst 5210 5219 4344 5240 5258
subst 5210 4344 1312 5218 5259
mp 5207 5208 5260
intro 5261
mp 5204 5205 5262
mp 5190 5200 5263
mp 5162 5183 5264
+ 5146 1415
= 5266 1418
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
+ 5163 1415
= 5274 1859
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 5281 5179
imp 4554 5282
spec 4567 1312 4577
spec 5283 51 5284
mp 4554 5285 4635
subst 4645 5 1303 1737 4657
mp 5273 5286 5287
mp 5154 5265 5288
mp 4190 4216 5289
mp 4182 5290 4669
mp 635 5291 4683
mp 4168 4178 5292
intro 5293
dne 5294
mp 1634 1737 5295
intro 5296
mp 3049 5145 5297
intro 5298
dne 5299
intro 5300
= 1302 5
imp 5302 89
= 3037 5
imp 5304 89
all 5305
imp 5306 89
imp 2344 89
imp 5308 5131
imp 5307 5309
spec 215 1302 1737
spec 5310 5 5311
mp 3041 5312 1737
= 1 1302
subst 5314 1302 5 1737 2380
mp 3042 1737 5315
intro 5316
mp 5303 5313 5317
mp 3047 5301 5318
mp 1634 1737 5319
intro 5320
subst 1434 5 1302 1737 2833
+ 1309 3133
= 5323 1418
imp 5324 89
all 5325
imp 5326 89
+ 1309 1415
= 5328 1418
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
spec 5333 0 1737
* 1409 51
+ 51 5335
= 5323 5336
spec 5325 51 1737
= 5323 1
= 1 5336
= 5336 294
= 5335 1
* 2175 51
= 5343 1
* 2174 51
+ 636 5345
= 5346 1
+ 51 5345
= 5348 294
= 5345 1
* 2173 51
+ 636 5351
= 5352 1
+ 51 5351
= 5354 294
= 5351 1
* 2172 51
+ 636 5357
= 5358 1
+ 51 5357
= 5360 294
= 5357 1
* 2171 51
+ 636 5363
= 5364 1
+ 51 5363
= 5366 294
= 5363 1
* 2170 51
+ 636 5369
= 5370 1
+ 51 5369
= 5372 294
= 5369 1
* 2169 51
+ 636 5375
= 5376 1
+ 51 5375
= 5378 294
= 5375 1
spec 3607 51 3613
subst 5380 3527 2169 3540 5381
refl 5378
law 5383
subst 5379 5375 2169 5382 5384
+ 1 5375
= 5376 5386
refl 5376
law 5388
subst 5387 636 51 3531 5389
subst 5377 5378 2170 5385 5390
spec 3628 51 3629
subst 5374 5376 2170 5391 5392
refl 5372
law 5394
subst 5373 5369 2170 5393 5395
+ 1 5369
= 5370 5397
refl 5370
law 5399
subst 5398 636 51 3531 5400
subst 5371 5372 2171 5396 5401
spec 3644 51 3645
subst 5368 5370 2171 5402 5403
refl 5366
law 5405
subst 5367 5363 2171 5404 5406
+ 1 5363
= 5364 5408
refl 5364
law 5410
subst 5409 636 51 3531 5411
subst 5365 5366 2172 5407 5412
spec 3660 51 3661
subst 5362 5364 2172 5413 5414
refl 5360
law 5416
subst 5361 5357 2172 5415 5417
+ 1 5357
= 5358 5419
refl 5358
law 5421
subst 5420 636 51 3531 5422
subst 5359 5360 2173 5418 5423
spec 3676 51 3677
subst 5356 5358 2173 5424 5425
refl 5354
law 5427
subst 5355 5351 2173 5426 5428
+ 1 5351
= 5352 5430
refl 5352
law 5432
subst 5431 636 51 3531 5433
subst 5353 5354 2174 5429 5434
spec 3692 51 3693
subst 5350 5352 2174 5435 5436
refl 5348
law 5438
subst 5349 5345 2174 5437 5439
+ 1 5345
= 5346 5441
refl 5346
law 5443
subst 5442 636 51 3531 5444
subst 5347 5348 2175 5440 5445
spec 3708 51 3709
subst 5344 5346 2175 5446 5447
= 5335 52
refl 5335
law 5450
subst 5449 1409 2175 2408 5451
subst 5342 5343 2175 5448 5452
refl 5336
law 5454
subst 5341 5335 2175 5453 5455
subst 5340 5336 3151 5456 5455
+ 3151 0
add0 3151
law 5459
+ 3151 3133
+ 3151 1
= 5461 5462
refl 5461
law 5464
subst 5463 3133 0 3744 5465
= 5323 3748
= 1309 1
* 2170 1302
= 5469 3626
refl 5469
law 5471
subst 5470 1302 2170 2383 5472
= 1309 4899
refl 1309
law 5475
subst 5474 1302 2170 2383 5476
subst 5468 5469 4784 5473 5477
subst 5468 4784 3151 4833 5478
refl 5323
law 5480
subst 5467 1309 3151 5479 5481
subst 5339 5461 5458 5466 5482
subst 5339 5458 3151 5460 5483
subst 5339 3151 5336 5457 5484
mp 5337 5338 5485
intro 5486
mp 5327 5334 5487
intro 5488
subst 1425 1302 5 5322 5489
mp 1634 1737 5490
intro 5491
mp 3043 5321 5492
intro 5493
dne 5494
intro 5495
= 221 5
imp 5497 89
= 222 5
imp 5499 89
all 5500
imp 5501 89
= 221 1
imp 5503 89
imp 5504 5307
imp 5502 5505
spec 215 221 1737
spec 5506 5 5507
mp 3034 5508 1737
subst 4664 221 5 1737 4666
mp 3035 1737 5510
intro 5511
mp 5498 5509 5512
mp 3041 5496 5513
mp 1634 1737 5514
intro 5515
* 221 17
+ 5517 637
= 5518 640
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
+ 5517 639
= 4183 5526
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
* 221 117
+ 5534 639
= 4183 5535
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
+ 5534 637
= 5543 4191
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
imp 5550 4198
imp 5542 5551
spec 4263 639 4285
spec 5552 51 5553
= 5518 4288
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
all 5559
imp 5560 89
= 702 5535
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5550 5568
spec 4312 639 4313
spec 5569 0 5570
= 639 637
imp 5572 89
all 5573
imp 5574 89
spec 4332 639 4333
* 221 55
= 5577 639
spec 5573 55 1737
* 221 223
= 5580 1
= 1 637
subst 5582 639 4342 5249 5247
* 2169 55
* 2169 223
= 5585 3605
refl 5584
law 5587
subst 5586 55 1 4384 5588
* 1 223
= 5580 5590
refl 5577
law 5592
subst 5591 221 2169 2378 5593
subst 5581 5584 3605 5589 5594
subst 5581 3605 4342 4395 5595
subst 5581 4342 639 5583 5596
mp 5578 5579 5597
intro 5598
mp 5575 5576 5599
mp 5561 5571 5600
mp 5533 5554 5601
+ 5517 1415
= 5603 1418
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
+ 5534 1415
= 5611 1859
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 5618 5550
imp 4554 5619
spec 4567 639 4577
spec 5620 51 5621
mp 4554 5622 4635
subst 4645 5 221 1737 4657
mp 5610 5623 5624
mp 5525 5602 5625
mp 4190 4216 5626
mp 4182 5627 4669
mp 635 5628 4683
mp 4168 4178 5629
intro 5630
dne 5631
mp 1634 1737 5632
intro 5633
mp 3036 5516 5634
intro 5635
dne 5636
intro 5637
= 51 5
imp 5639 89
= 51 1
imp 5641 89
imp 5642 5502
imp 426 5643
spec 215 51 1737
spec 5644 5 5645
mp 737 5646 1737
subst 1432 51 5 1737 2831
mp 3029 1737 5648
intro 5649
mp 5640 5647 5650
mp 3034 5638 5651
mp 1634 1737 5652
intro 5653
subst 1434 5 51 1737 2833
+ 636 3133
= 5656 1418
imp 5657 89
all 5658
imp 5659 89
+ 636 1415
= 5661 1418
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
spec 5666 0 1737
+ 51 3133
= 5656 5668
spec 5658 0 1737
= 5656 1
= 1 5668
= 5668 1
= 5668 294
refl 5668
law 5675
subst 5674 3133 0 3744 5676
subst 5673 2365 51 2369 5677
subst 5672 5668 51 5678 5676
= 5656 3748
refl 5656
law 5681
subst 5680 636 51 3531 5682
subst 5671 5668 2365 5677 5683
subst 5671 2365 51 2369 5684
subst 5671 51 5668 5679 5685
mp 5669 5670 5686
intro 5687
mp 5660 5667 5688
intro 5689
subst 1425 51 5 5655 5690
mp 1634 1737 5691
intro 5692
mp 3030 5654 5693
intro 5694
dne 5695
intro 5696
= 0 5
imp 5698 89
= 2 17
imp 5700 89
all 5701
imp 5702 89
imp 4170 426
imp 102 5704
spec 215 0 1737
spec 5705 5 5706
spec 102 5 1737
mp 5703 5707 5708
refl 0
law 5710
subst 196 0 5 1737 5711
mp 3027 1737 5712
intro 5713
mp 5699 5709 5714
mp 737 5697 5715
mp 1634 1737 5716
intro 5717
* 0 17
+ 5719 637
= 5720 640
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
+ 5719 639
= 4183 5728
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
* 0 117
+ 5736 639
= 4183 5737
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
+ 5736 637
= 5745 4191
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
imp 5752 4198
imp 5744 5753
spec 4263 48 4285
spec 5754 51 5755
= 5720 4288
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
= 702 5737
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 5752 5770
spec 4312 48 4313
spec 5771 0 5772
* 0 5
= 639 5774
imp 5775 89
all 5776
imp 5777 89
spec 4332 48 4333
* 221 48
= 5780 48
spec 5776 48 1737
* 221 5774
= 5783 1
= 1 5774
spec 49 1 1737
refl 48
law 5787
subst 5785 48 0 5786 5788
* 2169 0
mul0 2169
law 5791
* 2169 48
* 2169 5774
= 5794 3605
refl 5793
law 5796
subst 5795 48 0 5786 5797
* 1 5774
= 5783 5799
refl 5780
law 5801
subst 5800 221 2169 2378 5802
subst 5784 5793 5790 5798 5803
subst 5784 5790 0 5792 5804
subst 5784 0 48 5789 5805
mp 5781 5782 5806
intro 5807
mp 5778 5779 5808
mp 5763 5773 5809
mp 5735 5756 5810
+ 5719 1415
= 5812 1418
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
+ 5736 1415
= 5820 1859
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 5827 5752
imp 4554 5828
spec 4567 48 4577
spec 5829 51 5830
mp 4554 5831 4635
subst 4645 5 0 1737 4657
mp 5819 5832 5833
mp 5727 5811 5834
mp 4190 4216 5835
mp 4182 5836 4669
mp 635 5837 4683
mp 4168 4178 5838
intro 5839
dne 5840
mp 1634 1737 5841
intro 5842
mp 3028 5718 5843
intro 5844
dne 5845
intro 5846
mp 1611 1737 1737
intro 5848
intro 5849
mp 1624 1737 5850
intro 5851
dne 5852
mp 1611 5847 5853
intro 5854
gen 5855
gen 5856
mp 1637 3026 5857
intro 5858
* 257 117
* 342 5
+ 5860 5861
* 342 1
+ 2514 5863
= 5862 5864
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
* 342 132
* 988 5
+ 5872 5873
* 257 132
* 988 1
+ 5875 5876
= 5874 5877
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
* 342 323
+ 5860 5885
= 5886 5864
imp 5887 89
all 5888
imp 5889 89
spec 5882 69 1737
* 257 69
+ 151 5892
* 257 70
+ 323 5894
= 5893 5895
spec 5888 70 1737
= 5886 1
* 496 17
+ 257 2481
* 5900 117
= 5901 1
* 497 17
+ 132 5861
* 5904 117
= 5905 1
* 17 257
* 1 5907
+ 5908 4637
* 342 153
+ 2514 5910
= 1 5911
= 5911 1
+ 4637 5908
+ 2515 1
+ 1 2515
= 5915 5916
spec 15 4637 1737
spec 5917 5908 5918
+ 4637 5894
+ 2515 5910
= 5921 5915
= 5910 1
* 1 17
* 257 5924
* 5 117
* 342 5926
= 5927 1
* 257 17
* 1 5929
* 342 117
* 5 5931
= 5932 59
= 5863 2800
spec 66 257 1737
spec 5934 17 5935
refl 5930
law 5937
subst 5933 5929 5907 5936 5938
* 2516 17
* 1452 1
* 5 5863
= 5941 5942
spec 86 1 1737
spec 85 257 5944
spec 5943 17 5945
* 487 17
* 5861 117
= 5948 1582
spec 5934 1 5935
refl 5947
law 5951
subst 5949 487 2516 5950 5952
= 1 5948
* 5861 1
* 342 59
= 5955 5956
* 5873 1
* 988 59
= 5958 5959
all 5960
spec 86 257 1737
spec 5961 1 5962
spec 5957 17 5963
subst 5954 5947 5925 5964 5952
subst 5928 5947 5940 5953 5965
subst 5928 5940 5930 5946 5966
subst 5928 5930 5908 5939 5967
= 5910 5863
= 448 1582
spec 66 17 1737
spec 5970 1 5971
refl 5894
law 5973
subst 5969 70 5924 5972 5974
subst 5923 5925 5908 5968 5975
refl 5920
law 5977
subst 5922 5894 5908 5976 5978
+ 1 5910
= 5911 5980
= 512 2687
spec 66 117 1737
spec 5982 17 5983
refl 5895
law 5985
subst 5981 323 4637 5984 5986
subst 5913 5920 5914 5979 5987
subst 5913 5914 5909 5919 5988
subst 5912 5895 5909 5989 5986
+ 2516 117
* 5991 17
+ 1452 132
* 5993 117
= 5994 1
+ 5940 323
* 1452 117
+ 5997 2514
= 5998 1
+ 5908 323
* 117 342
* 5 6001
+ 6002 2514
+ 6002 1
= 6003 6004
refl 6000
law 6006
subst 6005 323 4637 5984 6007
+ 1 2514
= 5998 6009
= 5997 1
subst 6011 5930 5908 5939 5946
refl 5996
law 6013
subst 6010 5940 5908 6012 6014
subst 5999 6000 5909 6008 6015
* 5993 1
+ 5941 512
= 6017 6018
* 17 988
+ 6020 5
* 6021 1
* 6020 1
+ 6023 59
= 6022 6024
all 6025
spec 80 2516 1737
spec 6026 117 6027
spec 6019 17 6028
subst 5995 5996 5909 6016 6029
= 5905 1582
= 5904 1
+ 117 2516
+ 1 132
= 133 6034
spec 15 117 1737
spec 6035 2516 6036
= 5904 133
refl 497
law 6039
subst 6038 487 2516 5950 6040
subst 6032 6033 5991 6037 6041
refl 5903
law 6043
subst 6031 497 5991 6042 6044
subst 5906 5992 5909 6030 6045
subst 5906 5909 5895 5990 6046
= 5901 1582
refl 5899
law 6049
subst 6048 496 497 1737 6050
subst 5902 5903 5895 6047 6051
* 5 5907
* 17 132
+ 6053 6054
= 1 5901
+ 258 132
* 6057 17
+ 2844 257
* 6059 117
= 6060 1
* 258 17
+ 6062 151
* 2844 117
+ 6064 5860
= 6065 1
+ 6053 151
* 17 6001
+ 6068 5860
+ 6068 1
= 6069 6070
spec 2517 17 2518
refl 6067
law 6073
subst 6071 151 6054 6072 6074
+ 1 5860
= 6065 6076
= 6064 1
* 5 5929
* 17 5931
= 6080 70
refl 6079
law 6082
subst 6081 5929 5907 5936 6083
* 2844 1
* 17 5863
= 6085 6086
* 153 1
* 117 59
= 6088 6089
all 6090
spec 86 5 1737
spec 6091 257 6092
spec 6087 17 6093
subst 6078 6079 6053 6084 6094
refl 6063
law 6096
subst 6077 6062 6053 6095 6097
subst 6066 6067 6055 6075 6098
* 6059 1
+ 6085 487
= 6100 6101
+ 2854 5
* 6103 1
* 2854 1
+ 6105 59
= 6104 6106
all 6107
spec 80 258 1737
spec 6108 132 6109
spec 6102 17 6110
subst 6061 6063 6055 6099 6111
= 5900 1
+ 132 258
+ 257 1
+ 1 257
= 6115 6116
spec 15 132 1737
spec 6117 258 6118
= 5900 6115
spec 5934 5 5935
refl 496
law 6122
subst 6120 484 258 6121 6123
subst 6113 6114 6057 6119 6124
subst 6048 496 6057 6125 6050
subst 5902 6058 6055 6112 6126
subst 6056 5899 6055 6127 6050
+ 6054 6053
+ 1237 1
+ 1 1237
= 6130 6131
spec 15 6054 1737
spec 6132 6053 6133
+ 6054 5892
+ 1237 5885
= 6136 6130
= 5885 1
* 5 17
* 257 6139
* 342 4637
= 6141 1
* 484 17
* 2481 117
= 6144 1582
refl 6143
law 6146
subst 6145 484 258 6121 6147
= 1 6144
* 2481 1
* 342 70
= 6150 6151
spec 5961 5 5962
spec 6152 17 6153
subst 6149 6143 6140 6154 6147
subst 6142 6143 6062 6148 6155
subst 6142 6062 6079 6094 6156
subst 6142 6079 6053 6084 6157
= 5885 5863
spec 5970 5 5971
refl 5892
law 6161
subst 6159 69 6139 6160 6162
subst 6138 6140 6053 6158 6163
refl 6135
law 6165
subst 6137 5892 6053 6164 6166
+ 1 5885
= 5886 6168
refl 5893
law 6170
subst 6169 151 6054 6072 6171
subst 5898 6135 6129 6167 6172
subst 5898 6129 6055 6134 6173
subst 5898 6055 5899 6128 6174
subst 5898 5899 5895 6052 6175
mp 5896 5897 6176
intro 6177
mp 5890 5891 6178
intro 6179
mp 5884 1737 6180
intro 6181
gen 6182
mp 500 1737 6183
intro 6184
dne 6185
mp 5871 1737 6186
intro 6187
gen 6188
mp 503 1737 6189
intro 6190
dne 6191
intro 6192
gen 6193
gen 6194
gen 6195
gen 6196
mp 1607 5859 6197
intro 6198
imp 2733 1691
all 6200
all 6201
imp 6202 2752
imp 6203 89
imp 6204 89
imp 237 6205
imp 6206 89
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
all 6211
imp 6212 89
= 17 2687
imp 6214 89
imp 6213 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
= 174 1168
imp 6221 89
all 6222
imp 6223 89
imp 6224 1775
all 6225
all 6226
* 2694 5
s 6228
= 367 6229
imp 6230 89
all 6231
imp 6232 89
* 1 6229
+ 6234 117
= 17 6235
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 6233 6240
imp 6241 89
imp 6242 89
imp 6227 6243
imp 6244 89
imp 6245 89
imp 237 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
= 117 2516
imp 6255 89
imp 6254 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
* 1028 17
s 6262
= 7 6263
imp 6264 89
all 6265
imp 6266 89
* 1 6263
+ 6268 5
= 117 6269
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
imp 6267 6274
imp 6275 89
imp 6276 89
all 6277
= 257 249
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
imp 247 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
all 6288
spec 815 5 1737
spec 6289 1 6290
spec 813 117 6291
= 174 1759
imp 6293 89
all 6294
imp 6295 89
imp 6296 2001
all 6297
all 6298
s 1135
* 6300 5
s 6301
= 367 6302
imp 6303 89
all 6304
imp 6305 89
* 1 6302
+ 6307 117
= 17 6308
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
imp 6306 6313
imp 6314 89
imp 6315 89
imp 6299 6316
imp 6317 89
imp 6318 89
imp 237 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
= 132 2800
imp 6328 89
imp 6327 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
spec 6332 1 1737
= 132 230
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
imp 228 6340
imp 6341 89
= 342 249
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
imp 247 6347
imp 6348 89
= 342 1683
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
imp 1682 6354
imp 6355 89
imp 6349 6356
imp 2733 6357
all 6358
all 6359
= 174 2738
imp 6361 89
all 6362
imp 6363 89
+ 2743 17
= 132 6365
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
imp 6364 6370
imp 6371 89
imp 6372 89
imp 6360 6373
imp 6374 89
imp 6375 89
imp 6342 6376
imp 6377 89
imp 6378 89
all 6379
imp 6380 89
spec 6252 17 1737
s 2972
= 222 6383
imp 6384 89
all 6385
imp 6386 89
* 1 6383
+ 6388 51
= 117 6389
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
imp 6387 6394
imp 6395 89
* 261 132
s 6397
= 1538 6398
imp 6399 89
all 6400
imp 6401 89
* 1 6398
+ 6403 1536
= 257 6404
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
imp 6402 6409
imp 6410 89
imp 1188 6411
imp 1535 6412
all 6413
all 6414
imp 6415 6277
imp 6416 89
imp 6417 89
imp 6396 6418
imp 6419 89
spec 6379 5 1737
mp 6396 1737 1737
= 367 6300
imp 6423 89
all 6424
imp 6425 89
= 7 858
imp 6427 89
all 6428
imp 6429 89
* 1 858
+ 6431 5
= 342 6432
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
imp 6430 6437
imp 6438 89
s 366
* 6440 257
s 6441
= 1678 6442
imp 6443 89
all 6444
imp 6445 89
* 1 6442
+ 6447 1676
= 342 6448
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
imp 6446 6453
imp 6454 89
imp 6439 6455
imp 6426 6456
s 1168
= 174 6458
imp 6459 89
all 6460
imp 6461 89
* 261 342
s 6463
= 1762 6464
imp 6465 89
all 6466
imp 6467 89
* 1 6464
+ 6469 1760
= 988 6470
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
imp 6468 6475
imp 6476 89
imp 997 6477
imp 6462 6478
all 6479
spec 6480 5 1737
spec 6457 1 6481
+ 988 1
= 6483 2694
imp 6484 89
all 6485
imp 6486 89
= 367 1135
imp 6488 89
all 6489
imp 6490 89
+ 1135 1
= 6492 5
imp 6493 89
all 6494
imp 6495 89
imp 6496 3088
imp 6491 6497
spec 3101 342 3102
spec 6498 1229 6499
mp 1535 6500 1737
spec 107 342 1737
mp 6487 6501 6502
mp 2698 6482 6503
mp 1188 6504 1737
intro 6505
intro 6506
gen 6507
gen 6508
mp 6415 1737 6509
mp 6276 6510 1737
intro 6511
mp 6417 6422 6512
intro 6513
mp 6420 6421 6514
intro 6515
mp 6381 6382 6516
intro 6517
mp 6254 1737 6518
* 2702 17
s 6520
= 1454 6521
imp 6522 89
all 6523
imp 6524 89
* 1 6521
+ 6526 1452
= 117 6527
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
imp 6525 6532
imp 6533 89
= 1027 6521
imp 6535 89
all 6536
imp 6537 89
+ 6526 132
= 117 6539
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
imp 6538 6544
imp 6545 89
s 1229
* 6547 117
s 6548
= 1844 6549
imp 6550 89
all 6551
imp 6552 89
* 1 6549
+ 6554 257
= 132 6555
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
imp 6553 6560
imp 6561 89
= 7 6549
imp 6563 89
all 6564
imp 6565 89
+ 6554 5
= 132 6567
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
imp 6566 6572
imp 6573 89
= 132 1
imp 6574 6575
imp 6562 6576
s 2694
* 6578 132
s 6579
= 174 6580
imp 6581 89
all 6582
imp 6583 89
* 1 6580
+ 6585 17
= 257 6586
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
imp 6584 6591
imp 6592 89
= 7 6580
imp 6594 89
all 6595
imp 6596 89
+ 6585 5
= 257 6598
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
imp 6597 6603
imp 6604 89
imp 6605 109
imp 6593 6606
all 6607
= 174 858
imp 6609 89
all 6610
imp 6611 89
+ 6431 17
= 342 6613
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
imp 6612 6618
imp 6619 89
imp 6439 109
imp 6620 6621
all 6622
all 6623
= 988 932
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
imp 930 6629
imp 6630 89
= 988 1081
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
imp 1080 6636
imp 6637 89
imp 6638 109
imp 6631 6639
all 6640
all 6641
all 6642
spec 1094 17 1737
spec 6643 5 6644
spec 6624 368 6645
spec 6608 117 6646
spec 6577 2516 6647
mp 6546 6648 1737
= 1844 1028
imp 6650 89
all 6651
imp 6652 89
= 2042 1229
imp 6654 89
all 6655
imp 6656 89
* 1229 117
s 6658
= 7 6659
imp 6660 89
all 6661
imp 6662 89
* 1 6659
+ 6664 5
= 132 6665
imp 6666 89
all 6667
imp 6668 89
imp 6669 89
imp 6663 6670
imp 6671 89
= 1201 6549
imp 6673 89
all 6674
imp 6675 89
+ 6554 1199
= 132 6677
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
imp 6676 6682
imp 6683 89
imp 6672 6684
imp 6657 6685
imp 2698 6412
all 6687
spec 6688 132 1737
spec 6686 1 6689
spec 97 368 1737
mp 6653 6690 6691
mp 6276 6692 1737
mp 6534 6649 6693
mp 6255 6519 6694
intro 6695
mp 6258 6335 6696
intro 6697
mp 6334 1737 6698
intro 6699
gen 6700
mp 6278 6292 6701
intro 6702
dne 6703
intro 6704
mp 1519 1737 1737
intro 6706
intro 6707
mp 1521 1737 6708
intro 6709
dne 6710
mp 1519 6705 6711
intro 6712
mp 1236 1737 1737
intro 6714
intro 6715
mp 1521 1737 6716
intro 6717
dne 6718
mp 1236 6713 6719
intro 6720
mp 1522 1737 1737
intro 6722
intro 6723
mp 1524 1737 6724
intro 6725
dne 6726
mp 1522 6721 6727
intro 6728
mp 237 1737 1737
intro 6730
intro 6731
mp 1524 1737 6732
intro 6733
dne 6734
mp 237 6729 6735
intro 6736
mp 1525 6737 1737
mp 6261 1737 6738
intro 6739
gen 6740
mp 1527 1737 6741
intro 6742
dne 6743
mp 6220 1737 6744
intro 6745
gen 6746
mp 1530 1737 6747
intro 6748
dne 6749
intro 6750
gen 6751
gen 6752
gen 6753
mp 1593 6199 6754
intro 6755
* 17 0
+ 5 6757
+ 5 70
= 6758 6759
imp 6760 89
all 6761
imp 6762 89
spec 1503 0 1737
+ 1 347
= 6765 6765
spec 6761 0 1737
refl 6765
law 6768
mp 6766 6767 6769
intro 6770
mp 6763 6764 6771
intro 6772
gen 6773
gen 6774
mp 1507 6756 6775
intro 6776
= 1027 6383
imp 6778 89
all 6779
imp 6780 89
+ 6388 132
= 117 6782
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
imp 6781 6787
imp 6788 89
= 7 6383
imp 6790 89
all 6791
imp 6792 89
+ 6388 5
= 117 6794
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
imp 6793 6799
imp 6800 89
imp 6801 1871
imp 6789 6802
* 51 117
s 6804
= 174 6805
imp 6806 89
all 6807
imp 6808 89
* 1 6805
+ 6810 17
= 132 6811
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
imp 6809 6816
imp 6817 89
= 7 6805
imp 6819 89
all 6820
imp 6821 89
+ 6810 5
= 132 6823
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
imp 6822 6828
imp 6829 89
imp 6830 109
imp 6818 6831
all 6832
= 342 932
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
imp 930 6838
imp 6839 89
= 342 1081
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
imp 1080 6845
imp 6846 89
imp 6847 109
imp 6840 6848
all 6849
all 6850
all 6851
spec 1094 5 1737
spec 6852 1 6853
spec 1092 0 6854
spec 6833 17 6855
spec 6803 51 6856
mp 1482 6857 1737
mp 237 6858 1737
intro 6859
mp 1482 1737 1737
intro 6861
intro 6862
mp 1484 1737 6863
intro 6864
dne 6865
mp 1482 6860 6866
intro 6867
mp 1470 1737 1737
intro 6869
intro 6870
mp 1484 1737 6871
intro 6872
dne 6873
mp 1470 6868 6874
intro 6875
mp 1485 1737 1737
intro 6877
intro 6878
mp 1487 1737 6879
intro 6880
dne 6881
mp 1485 6876 6882
intro 6883
mp 1487 1737 6732
intro 6885
dne 6886
mp 237 6884 6887
intro 6888
mp 1488 6889 1737
mp 2147 1737 6890
intro 6891
gen 6892
mp 1490 1737 6893
intro 6894
dne 6895
mp 3029 1737 6896
intro 6897
gen 6898
mp 1493 1737 6899
intro 6900
dne 6901
intro 6902
gen 6903
gen 6904
mp 1497 6777 6905
intro 6906
imp 5314 89
= 1304 1409
imp 6909 89
all 6910
imp 6911 89
all 5333
imp 6913 89
imp 6914 89
imp 6912 6915
imp 6916 89
imp 6917 89
imp 6912 6918
imp 6919 89
= 1302 51
imp 6921 89
imp 5308 89
imp 5303 6923
imp 6924 89
imp 6925 89
imp 6922 6926
imp 6927 89
imp 6928 89
imp 6920 6929
imp 6930 89
spec 1447 1302 1737
+ 1303 1303
= 6933 1409
spec 6910 1303 1737
= 6933 1
+ 2171 1303
= 6937 2222
refl 6937
law 6939
subst 6938 1303 2171 2388 6940
+ 1 1303
= 6933 6942
refl 6933
law 6944
subst 6943 1303 2171 2388 6945
subst 6936 6937 4586 6941 6946
subst 6936 4586 2175 4605 6947
subst 6936 2175 1409 2409 6948
mp 6934 6935 6949
intro 6950
mp 6912 1737 6951
mp 6914 6952 5489
intro 6953
mp 6917 6952 6954
intro 6955
mp 6920 1737 6956
= 51 1302
= 222 1302
imp 6959 89
all 6960
imp 6961 89
imp 5502 5642
spec 194 51 1737
spec 6963 1302 6964
+ 221 51
= 6966 1302
spec 6960 51 1737
= 6966 1
subst 5314 1302 2170 2383 2380
+ 1 51
= 6966 6971
refl 6966
law 6973
subst 6972 221 2169 2378 6974
subst 6969 2196 2170 2209 6975
subst 6969 2170 1302 6970 6976
mp 6967 6968 6977
intro 6978
mp 6962 6965 6979
subst 5314 1302 51 1737 2380
mp 6958 6980 6981
intro 6982
mp 6922 1737 6983
mp 5303 1737 5317
subst 5314 1302 1 1737 2380
mp 5314 1737 6986
intro 6987
mp 5308 6985 6988
intro 6989
mp 6925 6984 6990
intro 6991
mp 6928 6957 6992
intro 6993
mp 6931 6932 6994
intro 6995
mp 1449 1737 6996
intro 6997
= 3057 1409
imp 6999 89
all 7000
imp 7001 89
all 4726
imp 7003 89
imp 7004 89
imp 7002 7005
imp 7006 89
imp 7007 89
imp 7002 7008
imp 7009 89
= 1406 51
imp 7011 89
imp 4700 89
imp 4695 7013
imp 7014 89
imp 7015 89
imp 7012 7016
imp 7017 89
imp 7018 89
imp 7010 7019
imp 7020 89
spec 1447 1406 1737
+ 1407 221
= 7023 1409
spec 7000 221 1737
= 7023 1
+ 2173 2169
= 7027 1
+ 2172 2169
+ 51 7029
= 7030 294
= 7029 1
+ 2171 2169
+ 51 7033
= 7034 294
= 7033 1
+ 2170 2169
+ 51 7037
= 7038 294
= 7037 1
+ 2169 2169
+ 51 7041
= 7042 294
spec 2201 2169 2208
refl 7042
law 7045
subst 7043 7041 2171 7044 7046
spec 2215 2169 2216
subst 7040 7042 2172 7047 7048
refl 7038
law 7050
subst 7039 7037 2172 7049 7051
spec 2224 2169 2225
subst 7036 7038 2173 7052 7053
refl 7034
law 7055
subst 7035 7033 2173 7054 7056
spec 2233 2169 2234
subst 7032 7034 2174 7057 7058
refl 7030
law 7060
subst 7031 7029 2174 7059 7061
spec 2242 2169 2243
subst 7028 7030 2175 7062 7063
+ 2173 221
= 7065 2240
refl 7065
law 7067
subst 7066 221 2169 2378 7068
+ 1 221
= 7023 7070
refl 7023
law 7072
subst 7071 1407 2173 2398 7073
subst 7026 7065 7027 7069 7074
subst 7026 7027 2175 7064 7075
subst 7026 2175 1409 2409 7076
mp 7024 7025 7077
intro 7078
mp 7002 1737 7079
mp 7004 7080 5118
intro 7081
mp 7007 7080 7082
intro 7083
mp 7010 1737 7084
= 51 1406
= 222 1406
imp 7087 89
all 7088
imp 7089 89
spec 6963 1406 6964
+ 221 1302
= 7092 1406
spec 7088 1302 1737
= 7092 1
subst 4706 1406 2172 2393 2390
+ 2169 1302
= 7097 2199
refl 7097
law 7099
subst 7098 1302 2170 2383 7100
+ 1 1302
= 7092 7102
refl 7092
law 7104
subst 7103 221 2169 2378 7105
subst 7095 7097 4798 7101 7106
subst 7095 4798 2172 4801 7107
subst 7095 2172 1406 7096 7108
mp 7093 7094 7109
intro 7110
mp 7090 7091 7111
subst 4706 1406 51 1737 2390
mp 7086 7112 7113
intro 7114
mp 7012 1737 7115
mp 4695 1737 4709
= 1406 1302
= 1302 1406
= 1304 1406
imp 7120 89
all 7121
imp 7122 89
imp 5131 5308
spec 194 1302 1737
spec 7124 1406 7125
+ 1303 51
= 7127 1406
spec 7121 51 1737
= 7127 1
= 7127 6971
refl 7127
law 7132
subst 7131 1303 2171 2388 7133
subst 7130 2188 2172 2227 7134
subst 7130 2172 1406 7096 7135
mp 7128 7129 7136
intro 7137
mp 7123 7126 7138
subst 4706 1406 1302 1737 2390
mp 7119 7139 7140
intro 7141
subst 2308 1 1302 1737 1737
mp 7118 7142 7143
intro 7144
mp 4700 7117 7145
intro 7146
mp 7015 7116 7147
intro 7148
mp 7018 7085 7149
intro 7150
mp 7021 7022 7151
intro 7152
mp 1449 1737 7153
intro 7154
= 3071 1409
imp 7156 89
all 7157
imp 7158 89
all 3144
imp 7160 89
imp 7161 89
imp 7159 7162
imp 7163 89
imp 7164 89
imp 7159 7165
imp 7166 89
= 1408 51
imp 7168 89
imp 3117 89
imp 3112 7170
imp 7171 89
imp 7172 89
imp 7169 7173
imp 7174 89
imp 7175 89
imp 7167 7176
imp 7177 89
spec 1447 1408 1737
+ 1409 0
= 7180 1409
spec 7157 0 1737
= 7180 1
+ 2175 0
add0 2175
law 7185
= 7180 4675
refl 7180
law 7188
subst 7187 1409 2175 2408 7189
subst 7183 7184 2175 7186 7190
subst 7183 2175 1409 2409 7191
mp 7181 7182 7192
intro 7193
mp 7159 1737 7194
mp 7161 7195 4140
intro 7196
mp 7164 7195 7197
intro 7198
mp 7167 1737 7199
= 51 1408
= 222 1408
imp 7202 89
all 7203
imp 7204 89
spec 6963 1408 6964
+ 221 1406
= 7207 1408
spec 7203 1406 1737
= 7207 1
subst 3123 1408 2174 2403 2400
+ 2169 1406
= 7212 2199
refl 7212
law 7214
subst 7213 1406 2172 2393 7215
+ 1 1406
= 7207 7217
refl 7207
law 7219
subst 7218 221 2169 2378 7220
subst 7210 7212 5027 7216 7221
subst 7210 5027 2174 5030 7222
subst 7210 2174 1408 7211 7223
mp 7208 7209 7224
intro 7225
mp 7205 7206 7226
subst 3123 1408 51 1737 2400
mp 7201 7227 7228
intro 7229
mp 7169 1737 7230
= 1408 1406
= 1406 1408
= 3057 1408
imp 7234 89
all 7235
imp 7236 89
imp 4153 4700
spec 194 1406 1737
spec 7238 1408 7239
+ 1407 51
= 7241 1408
spec 7235 51 1737
= 7241 1
= 7241 6971
refl 7241
law 7246
subst 7245 1407 2173 2398 7247
subst 7244 2180 2174 2245 7248
subst 7244 2174 1408 7211 7249
mp 7242 7243 7250
intro 7251
mp 7237 7240 7252
subst 3123 1408 1406 1737 2400
mp 7233 7253 7254
intro 7255
subst 2272 5 1406 1737 1737
mp 7232 7256 7257
intro 7258
mp 3112 1737 7259
= 1408 1302
= 1302 1408
= 1304 1408
imp 7263 89
all 7264
imp 7265 89
spec 7124 1408 7125
+ 1303 1302
= 7268 1408
spec 7264 1302 1737
= 7268 1
+ 2171 2170
= 7272 1
+ 51 4796
= 7274 294
refl 7274
law 7276
subst 7275 4796 2173 4806 7277
spec 2224 2170 2225
subst 7273 7274 2174 7278 7279
+ 2171 1302
= 7281 2222
refl 7281
law 7283
subst 7282 1302 2170 2383 7284
= 7268 7102
refl 7268
law 7287
subst 7286 1303 2171 2388 7288
subst 7271 7281 7272 7285 7289
subst 7271 7272 2174 7280 7290
subst 7271 2174 1408 7211 7291
mp 7269 7270 7292
intro 7293
mp 7266 7267 7294
subst 3123 1408 1302 1737 2400
mp 7262 7295 7296
intro 7297
subst 2272 1 1302 1737 1737
mp 7261 7298 7299
intro 7300
mp 3117 7260 7301
intro 7302
mp 7172 7231 7303
intro 7304
mp 7175 7200 7305
intro 7306
mp 7178 7179 7307
intro 7308
mp 1449 1737 7309
intro 7310
mp 3056 7155 7311
intro 7312
dne 7313
mp 1449 1737 7314
intro 7315
mp 6908 6998 7316
intro 7317
dne 7318
mp 1449 1737 7319
intro 7320
imp 4706 89
subst 2308 5 1302 1737 1737
mp 7118 7142 7323
intro 7324
mp 4695 1737 7325
subst 4706 1406 1 1737 2390
mp 4706 1737 7327
intro 7328
mp 4700 7326 7329
intro 7330
mp 7015 7116 7331
intro 7332
mp 7018 7085 7333
intro 7334
mp 7021 7022 7335
intro 7336
mp 1449 1737 7337
intro 7338
subst 2272 5 1302 1737 1737
mp 7261 7298 7340
intro 7341
mp 3112 1737 7342
subst 2272 1 1406 1737 1737
mp 7232 7256 7344
intro 7345
mp 3117 7343 7346
intro 7347
mp 7172 7231 7348
intro 7349
mp 7175 7200 7350
intro 7351
mp 7178 7179 7352
intro 7353
mp 1449 1737 7354
intro 7355
mp 7322 7339 7356
intro 7357
dne 7358
mp 1449 1737 7359
intro 7360
mp 3043 7321 7361
intro 7362
dne 7363
gen 7364
gen 7365
mp 1451 6907 7366
intro 7367
+ 1303 0
= 7369 1303
spec 1306 0 1737
= 7369 1
subst 5138 1303 2171 2388 2385
= 7369 4675
refl 7369
law 7375
subst 7374 1303 2171 2388 7376
subst 7372 2311 2171 2315 7377
subst 7372 2171 1303 7373 7378
mp 7370 7371 7379
intro 7380
mp 1308 1737 7381
* 1303 0
+ 1309 7383
= 7384 1313
imp 7385 89
all 7386
imp 7387 89
spec 1318 0 1737
* 1303 221
+ 51 7390
= 7384 7391
spec 7386 221 1737
= 7384 1
= 1 7391
= 7391 294
= 7390 1
* 2171 2169
= 7398 1
* 2170 2169
+ 3521 7400
= 7401 1
+ 2169 7400
= 7403 2199
= 7400 1
* 2169 2169
+ 3521 7406
= 7407 1
+ 2169 7406
= 7409 2199
= 7406 1
+ 3521 3521
= 7412 1
+ 2169 3521
= 7414 2199
refl 7414
law 7416
subst 7415 3521 2169 3551 7417
= 7412 3555
refl 7412
law 7420
subst 7419 3521 2169 3551 7421
subst 7413 7414 7041 7418 7422
spec 3607 2169 3613
subst 7411 7412 7041 7423 7424
subst 7411 7041 2171 7044 7425
refl 7409
law 7427
subst 7410 7406 2171 7426 7428
+ 1 7406
= 7407 7430
refl 7407
law 7432
subst 7431 3521 2169 3551 7433
subst 7408 7409 4592 7429 7434
spec 3628 2169 3629
subst 7405 7407 4592 7435 7436
subst 7405 4592 2173 4595 7437
refl 7403
law 7439
subst 7404 7400 2173 7438 7440
+ 1 7400
= 7401 7442
refl 7401
law 7444
subst 7443 3521 2169 3551 7445
subst 7402 7403 2410 7441 7446
spec 3644 2169 3645
subst 7399 7401 2410 7447 7448
subst 7399 2410 2175 2411 7449
* 2171 221
= 7451 3642
refl 7451
law 7453
subst 7452 221 2169 2378 7454
* 1 221
= 7390 7456
refl 7390
law 7458
subst 7457 1303 2171 2388 7459
subst 7397 7451 7398 7455 7460
subst 7397 7398 2175 7450 7461
refl 7391
law 7463
subst 7396 7390 2175 7462 7464
subst 7395 7391 3151 7465 7464
+ 3151 7383
= 7467 5462
= 7383 1
* 2171 0
mul0 2171
law 7471
= 7383 3739
refl 7383
law 7474
subst 7473 1303 2171 2388 7475
subst 7469 7470 0 7472 7476
refl 7467
law 7478
subst 7468 7383 0 7477 7479
+ 1 7383
= 7384 7481
refl 7384
law 7483
subst 7482 1309 3151 5479 7484
subst 7394 7467 5458 7480 7485
subst 7394 5458 3151 5460 7486
subst 7394 3151 7391 7466 7487
mp 7392 7393 7488
intro 7489
mp 7388 7389 7490
intro 7491
mp 1320 7382 7492
intro 7493
mp 1323 7382 7494
intro 7495
mp 1326 1737 7496
= 367 1303
imp 7498 89
all 7499
imp 7500 89
imp 5131 3088
imp 7501 7502
spec 3101 1303 3102
spec 7503 5 7504
mp 1330 7505 1737
mp 3047 7506 1737
mp 3079 3080 7507
intro 7508
dne 7509
intro 7510
mp 3047 7511 5318
mp 1399 1737 7512
intro 7513
+ 132 1312
= 1379 7515
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
imp 1378 7523
imp 7524 89
imp 7525 89
imp 341 7526
imp 7527 89
imp 7528 89
all 7529
imp 7530 89
imp 7531 89
all 7532
imp 7533 89
imp 318 1364
all 7535
all 7536
imp 7537 1289
imp 7538 89
imp 7539 89
imp 237 7540
imp 7541 89
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
all 7546
imp 7547 89
+ 1302 1312
= 1379 7549
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
imp 7548 7557
imp 7558 89
imp 7559 89
imp 635 7560
imp 7561 89
imp 7562 89
all 7563
imp 7564 89
imp 1378 7557
imp 7566 89
imp 7567 89
imp 341 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
spec 7574 51 1737
= 1304 1275
imp 7576 89
all 7577
imp 7578 89
+ 1280 1302
= 17 7580
imp 7581 89
all 7582
imp 7583 89
imp 7584 89
imp 7579 7585
imp 7586 89
imp 7587 89
imp 7537 7588
imp 7589 89
imp 7590 89
imp 237 7591
imp 7592 89
imp 7593 89
all 7594
imp 7595 89
imp 7596 89
all 7597
imp 7598 89
+ 1302 1310
= 7600 7549
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
all 7605
imp 7606 89
imp 7607 89
imp 7599 7608
imp 7609 89
imp 7610 89
imp 635 7611
imp 7612 89
spec 7563 1302 1737
mp 635 1737 4683
spec 1300 1302 1737
mp 7599 1737 7616
+ 1302 7383
= 7618 7549
imp 7619 89
all 7620
imp 7621 89
spec 7605 0 1737
= 7618 7618
spec 7620 0 1737
refl 7618
law 7626
mp 7624 7625 7627
intro 7628
mp 7622 7623 7629
intro 7630
mp 7607 7617 7631
intro 7632
mp 7610 7615 7633
intro 7634
mp 7613 7614 7635
intro 7636
mp 7565 7575 7637
intro 7638
subst 7534 1302 5 5322 7639
mp 1399 1737 7640
intro 7641
mp 3043 7514 7642
intro 7643
dne 7644
intro 7645
mp 3041 7646 5513
mp 1399 1737 7647
intro 7648
+ 5517 1310
= 7650 1313
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
all 7655
imp 7656 89
= 639 1303
imp 7658 89
all 7659
imp 7660 89
+ 5534 1310
+ 17 1312
= 7662 7663
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
all 7668
imp 7669 89
imp 7670 5550
imp 7661 7671
+ 117 1310
= 7673 7663
imp 7674 89
all 7675
imp 7676 89
imp 7677 89
all 7678
imp 7679 89
imp 7680 4209
imp 7661 7681
all 7682
spec 4575 1303 4576
spec 7683 639 7684
spec 7672 51 7685
* 221 221
= 7687 1303
spec 7659 221 1737
= 7687 1
* 2169 221
= 7691 3605
refl 7691
law 7693
subst 7692 221 2169 2378 7694
= 7687 7456
refl 7687
law 7697
subst 7696 221 2169 2378 7698
subst 7690 7691 7406 7695 7699
subst 7690 7406 2171 7426 7700
subst 7690 2171 1303 7373 7701
mp 7688 7689 7702
intro 7703
mp 7661 7686 7704
+ 4637 1310
= 7706 1313
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
mp 1345 1737 1737
intro 7714
intro 7715
mp 1347 1737 7716
intro 7717
dne 7718
mp 1342 1737 1737
intro 7720
intro 7721
mp 1344 7719 7722
intro 7723
dne 7724
subst 7713 5 221 1737 7725
mp 7657 7705 7726
mp 5525 5602 7727
mp 4190 4216 7728
mp 4182 7729 4669
mp 635 7730 4683
mp 4168 4178 7731
intro 7732
dne 7733
mp 1399 1737 7734
intro 7735
mp 3036 7649 7736
intro 7737
dne 7738
intro 7739
mp 3034 7740 5651
mp 1399 1737 7741
intro 7742
imp 241 1364
all 7744
all 7745
imp 7746 1483
imp 7747 89
imp 7748 89
imp 237 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
= 1379 1313
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
all 7762
imp 7763 89
imp 7764 89
imp 7757 7765
imp 7766 89
imp 7767 89
imp 4182 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
imp 1378 7765
imp 7774 89
imp 7775 89
imp 341 7776
imp 7777 89
imp 7778 89
all 7779
imp 7780 89
imp 7781 89
spec 7782 0 1737
imp 7746 281
imp 7784 89
imp 7785 89
imp 237 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
imp 7791 89
all 7792
imp 7793 89
+ 51 1310
= 7795 1313
imp 7796 89
all 7797
imp 7798 89
imp 7799 89
all 7800
imp 7801 89
imp 7802 89
imp 7794 7803
imp 7804 89
imp 7805 89
imp 4182 7806
imp 7807 89
spec 7771 51 1737
mp 4182 1737 4669
spec 292 1302 1737
mp 7794 1737 7811
+ 51 7383
= 7813 1313
imp 7814 89
all 7815
imp 7816 89
spec 7800 0 1737
= 7813 7813
spec 7815 0 1737
refl 7813
law 7821
mp 7819 7820 7822
intro 7823
mp 7817 7818 7824
intro 7825
mp 7802 7812 7826
intro 7827
mp 7805 7810 7828
intro 7829
mp 7808 7809 7830
intro 7831
mp 7773 7783 7832
intro 7833
subst 7534 51 5 5655 7834
mp 1399 1737 7835
intro 7836
mp 3030 7743 7837
intro 7838
dne 7839
intro 7840
mp 737 7841 5715
mp 1399 1737 7842
intro 7843
+ 5719 1310
= 7845 1313
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
+ 5736 1310
= 7853 7663
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
all 7858
imp 7859 89
imp 7860 5752
imp 7661 7861
spec 7683 48 7684
spec 7862 51 7863
mp 7661 7864 7704
subst 7713 5 0 1737 7725
mp 7852 7865 7866
mp 5727 5811 7867
mp 4190 4216 7868
mp 4182 7869 4669
mp 635 7870 4683
mp 4168 4178 7871
intro 7872
dne 7873
mp 1399 1737 7874
intro 7875
mp 3028 7844 7876
intro 7877
dne 7878
intro 7879
mp 1330 1737 1737
intro 7881
intro 7882
mp 1347 1737 7883
intro 7884
dne 7885
mp 1330 7880 7886
intro 7887
gen 7888
gen 7889
mp 1402 7497 7890
intro 7891
mp 1405 7368 7892
intro 7893
imp 318 1467
all 7895
all 7896
imp 7897 1289
imp 7898 89
imp 7899 89
imp 237 7900
imp 7901 89
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
s 2515
+ 7909 1
= 7910 1275
imp 7911 89
all 7912
imp 7913 89
+ 1280 2515
= 17 7915
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
imp 7914 7920
imp 7921 89
imp 7922 89
imp 7897 7923
imp 7924 89
imp 7925 89
imp 237 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
all 7932
imp 7933 89
imp 1494 7934
spec 1270 1 1737
spec 1269 0 7936
spec 7935 51 7937
spec 292 1 1737
mp 292 7938 7939
subst 7908 55 1 4384 7940
gen 7941
mp 1301 7894 7942
intro 7943
imp 2698 1551
all 7945
all 7946
* 132 342
s 7948
+ 7949 1
= 7950 2704
imp 7951 89
all 7952
imp 7953 89
+ 2709 7948
= 17 7955
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
imp 7954 7960
imp 7961 89
imp 7962 89
imp 7947 7963
imp 7964 89
imp 7965 89
imp 237 7966
imp 7967 89
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
all 7972
imp 7973 89
= 174 6300
imp 7975 89
all 7976
imp 7977 89
imp 7978 1691
all 7979
all 7980
* 257 988
s 7982
+ 7983 1
* 6547 5
s 7985
= 7984 7986
imp 7987 89
all 7988
imp 7989 89
* 1 7986
+ 7991 7982
= 17 7992
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
imp 7990 7997
imp 7998 89
imp 7999 89
imp 7981 8000
imp 8001 89
imp 8002 89
imp 237 8003
imp 8004 89
imp 8005 89
all 8006
imp 8007 89
imp 8008 89
all 8009
imp 8010 89
= 7 855
imp 8012 89
all 8013
imp 8014 89
* 1 855
+ 8016 5
= 342 8017
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
imp 8015 8022
imp 8023 89
imp 8024 256
imp 7978 8025
all 8026
all 8027
imp 8028 89
imp 7999 8029
imp 8030 89
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
all 8035
* 6578 5
s 8037
= 367 8038
imp 8039 89
all 8040
imp 8041 89
* 1 8038
+ 8043 117
= 17 8044
imp 8045 89
all 8046
imp 8047 89
imp 8048 89
imp 8042 8049
imp 8050 89
imp 997 256
imp 6462 8052
all 8053
all 8054
imp 8055 89
imp 8051 8056
imp 8057 89
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
all 8062
imp 8063 89
= 1168 1137
imp 8065 89
all 8066
imp 8067 89
imp 8068 89
imp 1134 8069
imp 8070 89
imp 8071 256
imp 346 8072
all 8073
all 8074
imp 8075 89
imp 383 8076
imp 8077 89
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
all 8084
all 8085
spec 1160 5 1737
spec 8086 1 8087
spec 1158 366 8088
spec 8064 6054 8089
imp 6462 1775
all 8091
all 8092
* 342 1135
s 8094
+ 8095 1
= 8096 8038
imp 8097 89
all 8098
imp 8099 89
+ 8043 8094
= 17 8101
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
imp 8100 8106
imp 8107 89
imp 8108 89
imp 8093 8109
imp 8110 89
imp 8111 89
imp 237 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
all 8118
imp 8119 89
s 1759
= 174 8121
imp 8122 89
all 8123
imp 8124 89
imp 8125 2001
all 8126
all 8127
* 988 1168
s 8129
+ 8130 1
s 6300
* 8132 5
s 8133
= 8131 8134
imp 8135 89
all 8136
imp 8137 89
* 1 8134
+ 8139 8129
= 17 8140
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
imp 8138 8145
imp 8146 89
imp 8147 89
imp 8128 8148
imp 8149 89
imp 8150 89
imp 237 8151
imp 8152 89
imp 8153 89
all 8154
imp 8155 89
imp 8156 89
all 8157
imp 8158 89
= 117 230
imp 8160 89
all 8161
imp 8162 89
imp 8163 89
imp 228 8164
imp 8165 89
= 257 1767
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
imp 1766 8171
imp 8172 89
imp 6285 8173
imp 6462 8174
all 8175
all 8176
= 117 8101
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
imp 8100 8182
imp 8183 89
imp 8184 89
imp 8177 8185
imp 8186 89
imp 8187 89
imp 8166 8188
imp 8189 89
imp 8190 89
all 8191
imp 8192 89
spec 8157 5 1737
spec 8191 1 1737
= 222 6805
imp 8196 89
all 8197
imp 8198 89
+ 6810 51
= 132 8200
imp 8201 89
all 8202
imp 8203 89
imp 8204 89
imp 8199 8205
imp 8206 89
= 294 1229
imp 8208 89
all 8209
imp 8210 89
= 294 2694
imp 8212 89
all 8213
imp 8214 89
s 2961
= 7 8216
imp 8217 89
all 8218
imp 8219 89
* 1 8216
+ 8221 5
= 257 8222
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
imp 8220 8227
imp 8228 89
imp 8229 6801
imp 8215 8230
spec 8027 0 1737
spec 8231 51 8232
spec 732 257 1737
mp 8211 8233 8234
mp 8207 8235 1737
mp 237 1737 8236
= 5 988
imp 8238 89
* 261 257
s 8240
= 1678 8241
imp 8242 89
all 8243
imp 8244 89
* 1 8241
+ 8246 1676
= 342 8247
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
imp 8245 8252
imp 8253 89
+ 261 1
= 8255 6300
imp 8256 89
all 8257
imp 8258 89
+ 6440 1
= 8260 6458
imp 8261 89
all 8262
imp 8263 89
* 6440 342
s 8265
= 7 8266
imp 8267 89
all 8268
imp 8269 89
* 1 8266
+ 8271 5
= 988 8272
imp 8273 89
all 8274
imp 8275 89
imp 8276 89
imp 8270 8277
imp 8278 89
* 6440 132
s 8280
= 7 8281
imp 8282 89
all 8283
imp 8284 89
* 1 8281
+ 8286 5
= 257 8287
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
imp 8285 8292
imp 8293 89
imp 8279 8294
imp 8264 8295
* 1 1135
imp 1144 8024
imp 8125 8298
all 8299
spec 8300 6 1737
spec 8296 8297 8301
= 8260 6
imp 8303 89
all 8304
imp 8305 89
imp 3088 8306
spec 180 6 1737
spec 8307 988 8308
mp 2733 8309 1737
mp 8259 8302 8310
= 367 1168
imp 8312 89
all 8313
imp 8314 89
* 366 342
s 8316
= 7 8317
imp 8318 89
all 8319
imp 8320 89
* 1 8317
+ 8322 5
= 988 8323
imp 8324 89
all 8325
imp 8326 89
imp 8327 89
imp 8321 8328
imp 8329 89
= 1762 8266
imp 8331 89
all 8332
imp 8333 89
+ 8271 1760
= 988 8335
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
imp 8334 8340
imp 8341 89
imp 8330 8342
imp 8315 8343
* 261 988
s 8345
= 1988 8346
imp 8347 89
all 8348
imp 8349 89
* 1 8346
+ 8351 1986
= 1135 8352
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
imp 8350 8357
imp 8358 89
imp 1144 8359
imp 6296 8360
all 8361
spec 8362 5 1737
spec 8344 1 8363
mp 2733 8364 1737
all 8300
s 1985
= 174 8367
imp 8368 89
all 8369
imp 8370 89
imp 8371 1178
all 8372
all 8373
= 367 6458
imp 8375 89
all 8376
imp 8377 89
imp 1088 8330
imp 8378 8379
imp 8374 8380
s 2062
= 174 8382
imp 8383 89
all 8384
imp 8385 89
* 173 1168
s 8387
= 7 8388
imp 8389 89
all 8390
imp 8391 89
* 1 8388
+ 8393 5
= 1759 8394
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
imp 8392 8399
imp 8400 89
imp 8401 1144
imp 8386 8402
all 8403
all 8404
imp 8024 1144
imp 8125 8406
imp 8405 8407
all 8408
* 173 1759
s 8410
= 7 8411
imp 8412 89
all 8413
imp 8414 89
* 1 8411
+ 8416 5
= 1985 8417
imp 8418 89
all 8419
imp 8420 89
imp 8421 89
imp 8415 8422
imp 8423 89
imp 8424 1177
imp 981 8425
all 8426
all 8427
imp 997 1177
imp 589 8429
imp 8428 8430
all 8431
all 8432
* 173 1985
s 8434
= 7 8435
imp 8436 89
all 8437
imp 8438 89
* 1 8435
+ 8440 5
= 2062 8441
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
imp 8439 8446
imp 8447 89
= 1759 990
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
imp 987 8453
imp 8454 89
imp 8448 8455
imp 981 8456
all 8457
all 8458
= 1135 1107
imp 8460 89
all 8461
imp 8462 89
imp 8463 89
imp 1105 8464
imp 8465 89
imp 8466 8401
imp 589 8467
imp 8459 8468
all 8469
all 8470
all 8471
* 173 2062
s 8473
= 7 8474
imp 8475 89
all 8476
imp 8477 89
v n13
* 1 8474
+ 8480 5
= 8479 8481
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
imp 8478 8486
imp 8487 89
imp 8488 997
imp 981 8489
all 8490
all 8491
imp 1188 8424
imp 589 8493
imp 8492 8494
all 8495
all 8496
all 8497
all 8498
v n14
= 8500 1170
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
imp 1167 8505
imp 8506 89
imp 8507 997
imp 981 8508
all 8509
all 8510
= 2062 990
imp 8512 89
all 8513
imp 8514 89
imp 8515 89
imp 987 8516
imp 8517 89
imp 1188 8518
imp 589 8519
imp 8511 8520
all 8521
all 8522
all 8523
all 8524
all 8525
spec 1197 257 1737
spec 8526 132 8527
spec 8499 117 8528
spec 8472 17 8529
spec 8433 2694 8530
spec 8409 5 8531
spec 8381 1 8532
mp 8366 8533 1737
mp 7978 8534 1737
mp 256 8535 1737
mp 8024 8365 8536
mp 8254 8311 8537
intro 8538
= 25 1135
imp 8540 89
all 8541
imp 8542 89
= 17 1
imp 8544 89
imp 8545 3088
imp 126 8546
spec 215 5 1737
spec 8547 988 8548
= 367 6
imp 8550 89
all 8551
imp 8552 89
imp 8553 126
spec 755 5 1737
spec 8554 988 8555
mp 7978 8556 1737
mp 8543 8549 8557
mp 8239 8558 1737
mp 2733 8539 8559
mp 1690 1737 8560
intro 8561
* 17 1759
s 8563
+ 8564 1
s 6
* 8566 132
s 8567
= 8565 8568
imp 8569 89
all 8570
imp 8571 89
* 1 8568
+ 8573 8563
= 257 8574
imp 8575 89
all 8576
imp 8577 89
imp 8578 89
imp 8572 8579
imp 8580 89
subst 1434 5 988 1737 2833
s 6458
* 8583 132
s 8584
= 1762 8585
imp 8586 89
all 8587
imp 8588 89
* 1 8585
+ 8590 1760
= 257 8591
imp 8592 89
all 8593
imp 8594 89
imp 8595 89
imp 8589 8596
imp 8597 89
* 6300 117
s 8599
= 7 8600
imp 8601 89
all 8602
imp 8603 89
* 1 8600
+ 8605 5
= 132 8606
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
imp 8604 8611
imp 8612 89
+ 2694 1
= 8614 8600
imp 8615 89
all 8616
imp 8617 89
+ 8605 988
= 132 8619
imp 8620 89
all 8621
imp 8622 89
imp 8623 89
imp 8618 8624
imp 8625 89
+ 6300 1
* 6458 132
s 8628
= 8627 8629
imp 8630 89
all 8631
imp 8632 89
* 1 8629
+ 8634 1135
= 257 8635
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
imp 8633 8640
imp 8641 89
= 7 8629
imp 8643 89
all 8644
imp 8645 89
+ 8634 5
= 257 8647
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
imp 8646 8652
imp 8653 89
= 988 1
imp 8654 8655
imp 8642 8656
* 8121 257
s 8658
= 174 8659
imp 8660 89
all 8661
imp 8662 89
* 1 8659
+ 8664 17
= 342 8665
imp 8666 89
all 8667
imp 8668 89
imp 8669 89
imp 8663 8670
imp 8671 89
= 7 8659
imp 8673 89
all 8674
imp 8675 89
+ 8664 5
= 342 8677
imp 8678 89
all 8679
imp 8680 89
imp 8681 89
imp 8676 8682
imp 8683 89
imp 8684 109
imp 8672 8685
all 8686
= 174 8317
imp 8688 89
all 8689
imp 8690 89
+ 8322 17
= 988 8692
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
imp 8691 8697
imp 8698 89
imp 8330 109
imp 8699 8700
all 8701
all 8702
= 1135 932
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
imp 930 8708
imp 8709 89
= 1135 1081
imp 8711 89
all 8712
imp 8713 89
imp 8714 89
imp 1080 8715
imp 8716 89
imp 8717 109
imp 8710 8718
all 8719
all 8720
all 8721
spec 1094 117 1737
spec 8722 17 8723
spec 8703 988 8724
spec 8687 342 8725
spec 8657 1 8726
* 6300 257
s 8728
= 8614 8729
imp 8730 89
all 8731
imp 8732 89
* 1 8729
+ 8734 988
= 342 8735
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
imp 8733 8740
imp 8741 89
= 8627 6300
imp 8743 89
all 8744
imp 8745 89
+ 6458 1
= 8747 6458
imp 8748 89
all 8749
imp 8750 89
* 6458 342
s 8752
= 7 8753
imp 8754 89
all 8755
imp 8756 89
* 1 8753
+ 8758 5
= 988 8759
imp 8760 89
all 8761
imp 8762 89
imp 8763 89
imp 8757 8764
imp 8765 89
imp 8766 8654
imp 8751 8767
spec 8300 988 1737
spec 8768 342 8769
spec 97 2694 1737
mp 8746 8770 8771
mp 8742 8772 1737
mp 8626 8727 8773
= 174 895
imp 8775 89
all 8776
imp 8777 89
* 1 895
+ 8779 17
= 257 8780
imp 8781 89
all 8782
imp 8783 89
imp 8784 89
imp 8778 8785
imp 8786 89
subst 8787 5 988 1737 1737
mp 8613 8774 8788
subst 8598 342 1 8789 1737
subst 8581 988 5 8582 8790
mp 1690 1737 8791
intro 8792
mp 8239 8562 8793
intro 8794
dne 8795
intro 8796
intro 8797
gen 8798
gen 8799
mp 7981 1737 8800
mp 7999 8801 1737
intro 8802
mp 8002 8237 8803
intro 8804
mp 8005 8195 8805
intro 8806
mp 8193 8194 8807
intro 8808
intro 8809
mp 8028 1737 1737
intro 8811
intro 8812
mp 8030 1737 8813
intro 8814
dne 8815
mp 8028 8810 8816
intro 8817
mp 7999 1737 1737
intro 8819
intro 8820
mp 8030 1737 8821
intro 8822
dne 8823
mp 7999 8818 8824
intro 8825
mp 8031 8826 1737
mp 8159 1737 8827
intro 8828
gen 8829
mp 8033 1737 8830
intro 8831
dne 8832
mp 8120 1737 8833
intro 8834
gen 8835
mp 8036 8090 8836
intro 8837
dne 8838
intro 8839
mp 383 1737 1737
intro 8841
intro 8842
mp 1218 1737 8843
intro 8844
dne 8845
mp 383 8840 8846
intro 8847
mp 1217 1737 1737
intro 8849
intro 8850
mp 1218 1737 8851
intro 8852
dne 8853
mp 1217 8848 8854
intro 8855
mp 1219 1737 1737
intro 8857
intro 8858
mp 1221 1737 8859
intro 8860
dne 8861
mp 1219 8856 8862
intro 8863
mp 1221 1737 6732
intro 8865
dne 8866
mp 237 8864 8867
intro 8868
mp 1222 8869 1737
mp 8011 1737 8870
intro 8871
gen 8872
mp 1224 1737 8873
intro 8874
dne 8875
mp 7974 1737 8876
intro 8877
gen 8878
mp 1227 1737 8879
intro 8880
dne 8881
intro 8882
gen 8883
gen 8884
gen 8885
mp 1271 7944 8886
intro 8887
* 366 988
s 8889
= 7 8890
imp 8891 89
all 8892
imp 8893 89
* 1 8890
+ 8895 5
= 1135 8896
imp 8897 89
all 8898
imp 8899 89
imp 8900 89
imp 8894 8901
imp 8902 89
imp 8903 89
all 8904
imp 1177 89
all 8906
imp 8907 89
= 1759 249
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
imp 247 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
all 8918
spec 815 342 1737
spec 8919 257 8920
spec 8908 5 8921
= 174 8890
imp 8923 89
all 8924
imp 8925 89
+ 8895 17
= 1135 8927
imp 8928 89
all 8929
imp 8930 89
imp 8931 89
imp 8926 8932
imp 8933 89
* 368 1135
s 8935
= 7 8936
imp 8937 89
all 8938
imp 8939 89
* 1 8936
+ 8941 5
= 1168 8942
imp 8943 89
all 8944
imp 8945 89
imp 8946 89
imp 8940 8947
imp 8948 89
* 368 342
s 8950
= 174 8951
imp 8952 89
all 8953
imp 8954 89
* 1 8951
+ 8956 17
= 988 8957
imp 8958 89
all 8959
imp 8960 89
imp 8961 89
imp 8955 8962
imp 8963 89
= 7 8951
imp 8965 89
all 8966
imp 8967 89
+ 8956 5
= 988 8969
imp 8970 89
all 8971
imp 8972 89
imp 8973 89
imp 8968 8974
imp 8975 89
imp 8976 109
imp 8964 8977
* 1028 988
s 8979
= 174 8980
imp 8981 89
all 8982
imp 8983 89
* 1 8980
+ 8985 17
= 1135 8986
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
imp 8984 8991
imp 8992 89
= 7 8980
imp 8994 89
all 8995
imp 8996 89
+ 8985 5
= 1135 8998
imp 8999 89
all 9000
imp 9001 89
imp 9002 89
imp 8997 9003
imp 9004 89
imp 9005 109
imp 8993 9006
all 9007
* 366 1135
s 9009
= 174 9010
imp 9011 89
all 9012
imp 9013 89
* 1 9010
+ 9015 17
= 1168 9016
imp 9017 89
all 9018
imp 9019 89
imp 9020 89
imp 9014 9021
imp 9022 89
= 7 9010
imp 9024 89
all 9025
imp 9026 89
+ 9015 5
= 1168 9028
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
imp 9027 9033
imp 9034 89
imp 9035 109
imp 9023 9036
all 9037
all 9038
= 1759 932
imp 9040 89
all 9041
imp 9042 89
imp 9043 89
imp 930 9044
imp 9045 89
= 1759 1081
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
imp 1080 9051
imp 9052 89
imp 9053 109
imp 9046 9054
all 9055
all 9056
all 9057
spec 1094 257 1737
spec 9058 132 9059
spec 9039 17 9060
spec 9008 1 9061
spec 8978 5 9062
= 367 132
imp 9064 89
all 9065
imp 9066 89
= 1027 257
imp 9068 89
all 9069
imp 9070 89
imp 8949 8976
imp 9071 9072
imp 346 8402
all 9074
spec 9075 17 1737
spec 9073 1 9076
mp 9067 9077 1737
mp 8903 9078 1737
mp 6439 9063 9079
mp 6620 9080 1737
subst 8949 1 5 9081 1737
mp 8934 1737 9082
intro 9083
gen 9084
mp 8905 8922 9085
intro 9086
dne 9087
intro 9088
intro 9089
intro 9090
gen 9091
gen 9092
gen 9093
gen 9094
gen 9095
gen 9096
gen 9097
mp 1198 8888 9098
intro 9099
imp 842 764
imp 426 9101
all 9102
+ 257 17
+ 9104 1
= 9105 5
imp 9106 89
all 9107
imp 9108 89
imp 9109 89
imp 9103 9110
imp 9111 89
imp 9112 89
imp 426 9113
imp 9114 89
imp 9115 89
all 9116
+ 342 117
+ 9118 1
= 9119 5
imp 9120 89
all 9121
imp 9122 89
imp 9123 89
imp 767 9124
imp 9125 89
imp 9126 89
imp 426 9127
imp 9128 89
imp 9129 89
all 9130
imp 9131 89
spec 777 118 1737
spec 9132 5 9133
= 1027 1556
imp 9135 89
all 9136
imp 9137 89
+ 1561 132
= 17 9139
imp 9140 89
all 9141
imp 9142 89
imp 9143 89
imp 9138 9144
imp 9145 89
imp 1177 256
imp 1535 9147
all 9148
all 9149
imp 9150 89
imp 9146 9151
imp 9152 89
imp 9153 89
all 9154
imp 9155 89
imp 9156 89
all 9157
imp 9158 89
imp 1144 1114
imp 346 9160
all 9161
all 9162
imp 9163 89
all 9164
= 6115 5
imp 9166 89
all 9167
imp 9168 89
= 8 257
imp 9170 89
all 9171
imp 9172 89
imp 9173 764
imp 426 9174
all 9175
+ 342 1
= 9177 5
imp 9178 89
all 9179
imp 9180 89
imp 1177 1114
imp 1535 9182
all 9183
all 9184
imp 9185 89
all 9186
imp 9187 89
imp 9181 9188
imp 9176 9189
imp 426 9190
= 6483 5
imp 9192 89
all 9193
imp 9194 89
imp 8401 1114
imp 981 9196
all 9197
all 9198
imp 9199 89
all 9200
imp 9201 89
imp 9195 9202
imp 767 9203
imp 426 9204
all 9205
= 1985 990
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
imp 987 9211
imp 9212 89
imp 9213 1114
imp 981 9214
all 9215
all 9216
imp 9217 89
all 9218
imp 9219 89
imp 6496 9220
imp 767 9221
imp 426 9222
all 9223
all 9224
spec 1127 132 1737
spec 9225 117 9226
spec 9206 17 9227
spec 9191 1 9228
mp 426 9229 1737
mp 9103 9230 1737
= 6115 9104
imp 9232 89
all 9233
imp 9234 89
= 9177 9118
imp 9236 89
all 9237
imp 9238 89
imp 9123 9181
imp 9239 9240
= 6483 17
imp 9242 89
all 9243
imp 9244 89
imp 113 9195
imp 9245 9246
all 9247
+ 132 5
spec 130 132 1737
spec 9248 9249 9250
spec 9241 1 9251
= 9249 9249
spec 9233 5 1737
refl 9249
law 9255
mp 9253 9254 9256
intro 9257
mp 9235 9252 9258
mp 9109 9259 1737
mp 9169 9231 9260
= 1844 2738
imp 9262 89
all 9263
imp 9264 89
+ 2743 257
= 17 9266
imp 9267 89
all 9268
imp 9269 89
imp 9270 89
imp 9265 9271
imp 9272 89
imp 8401 256
imp 2733 9274
all 9275
all 9276
imp 9277 89
imp 9273 9278
imp 9279 89
imp 9280 89
all 9281
imp 9282 89
imp 9283 89
all 9284
imp 9285 89
* 1028 117
s 9287
= 1027 9288
imp 9289 89
all 9290
imp 9291 89
* 1 9288
+ 9293 132
= 5 9294
imp 9295 89
all 9296
imp 9297 89
imp 9298 89
imp 9292 9299
imp 9300 89
= 132 8017
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
imp 8015 9306
imp 9307 89
= 117 8017
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
imp 8015 9313
imp 9314 89
imp 9308 9315
imp 1535 9316
all 9317
all 9318
imp 9319 89
imp 9301 9320
imp 9321 89
imp 9322 89
all 9323
imp 9173 890
imp 426 9325
all 9326
= 8 342
imp 9328 89
all 9329
imp 9330 89
imp 9331 967
imp 426 9332
all 9333
* 1229 132
s 9335
= 174 9336
imp 9337 89
all 9338
imp 9339 89
* 1 9336
+ 9341 17
= 5 9342
imp 9343 89
all 9344
imp 9345 89
imp 9346 89
imp 9340 9347
imp 9348 89
= 257 990
imp 9350 89
all 9351
imp 9352 89
imp 9353 89
imp 987 9354
imp 9355 89
imp 9356 1004
imp 2733 9357
all 9358
all 9359
imp 9360 89
imp 9349 9361
imp 9362 89
imp 9363 89
all 9364
imp 9365 89
imp 760 9366
imp 9334 9367
imp 963 9368
imp 760 846
imp 426 9370
all 9371
= 5 6613
imp 9373 89
all 9374
imp 9375 89
imp 9376 89
imp 6612 9377
imp 9378 89
= 342 1137
imp 9380 89
all 9381
imp 9382 89
imp 9383 89
imp 1134 9384
imp 9385 89
= 117 1137
imp 9387 89
all 9388
imp 9389 89
imp 9390 89
imp 1134 9391
imp 9392 89
imp 9386 9393
imp 981 9394
all 9395
all 9396
imp 9397 89
imp 9379 9398
imp 9399 89
imp 9400 89
all 9401
imp 9402 89
imp 842 9403
imp 9372 9404
imp 838 9405
all 9406
spec 1020 1 1737
spec 1019 5 9408
spec 9407 117 9409
spec 9369 17 9410
mp 737 9411 1737
mp 9327 9412 1737
= 9119 17
imp 9414 89
all 9415
imp 9416 89
= 118 9118
imp 9418 89
all 9419
imp 9420 89
+ 988 132
= 133 9422
imp 9423 89
all 9424
imp 9425 89
+ 9422 1
= 9427 5
imp 9428 89
all 9429
imp 9430 89
imp 9431 1099
imp 9426 9432
= 6115 17
imp 9434 89
all 9435
imp 9436 89
imp 113 9169
imp 9437 9438
all 9439
spec 130 17 1737
spec 9440 9104 9441
spec 9433 5 9442
+ 17 257
= 9444 9104
spec 9419 257 1737
+ 1 117
= 118 9447
spec 15 17 1737
spec 9448 257 9449
mp 9445 9446 9450
intro 9451
mp 9421 9443 9452
mp 9417 9453 1737
mp 122 9413 9454
= 2042 6229
imp 9456 89
all 9457
imp 9458 89
+ 6234 342
= 17 9460
imp 9461 89
all 9462
imp 9463 89
imp 9464 89
imp 9459 9465
imp 9466 89
imp 8424 256
imp 6224 9468
all 9469
all 9470
imp 9471 89
imp 9467 9472
imp 9473 89
imp 9474 89
all 9475
imp 9476 89
imp 9477 89
all 9478
imp 9479 89
spec 9478 1 1737
imp 1177 9315
imp 1535 9482
all 9483
all 9484
imp 9485 89
imp 9301 9486
imp 9487 89
spec 9281 17 1737
mp 9301 1737 1737
= 257 8323
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
imp 8321 9495
imp 9496 89
= 132 8323
imp 9498 89
all 9499
imp 9500 89
imp 9501 89
imp 8321 9502
imp 9503 89
imp 9497 9504
imp 6491 9505
= 257 1137
imp 9507 89
all 9508
imp 9509 89
imp 9510 89
imp 1134 9511
imp 9512 89
imp 9386 9513
imp 6224 9514
all 9515
spec 9516 5 1737
spec 9506 1 9517
mp 1535 9518 1737
* 366 1168
s 9520
= 7 9521
imp 9522 89
all 9523
imp 9524 89
* 1 9521
+ 9526 5
= 1759 9527
imp 9528 89
all 9529
imp 9530 89
imp 9531 89
imp 9525 9532
imp 9533 89
imp 9534 9497
imp 6491 9535
imp 8424 9386
imp 6224 9537
all 9538
spec 9539 5 1737
spec 9536 1 9540
mp 1535 9541 1737
mp 1177 9542 1737
mp 9308 9519 9543
intro 9544
intro 9545
gen 9546
gen 9547
mp 9485 9490 9548
intro 9549
mp 9488 9489 9550
intro 9551
mp 9283 9481 9552
intro 9553
intro 9554
mp 9319 1737 1737
intro 9556
intro 9557
mp 9321 1737 9558
intro 9559
dne 9560
mp 9319 9555 9561
intro 9562
intro 9490
intro 9564
mp 9321 1737 9565
intro 9566
dne 9567
mp 9301 9563 9568
intro 9569
mp 9322 9570 1737
mp 9480 1737 9571
intro 9572
gen 9573
mp 9324 9455 9574
intro 9575
dne 9576
mp 9286 1737 9577
intro 9578
gen 9579
mp 9165 9261 9580
intro 9581
dne 9582
intro 9583
mp 9109 1737 1737
intro 9585
intro 9586
mp 9111 1737 9587
intro 9588
dne 9589
mp 9109 9584 9590
intro 9591
mp 9103 1737 1737
intro 9593
intro 9594
mp 9111 1737 9595
intro 9596
dne 9597
mp 9103 9592 9598
intro 9599
mp 9112 1737 1737
intro 9601
intro 9602
mp 9114 1737 9603
intro 9604
dne 9605
mp 9112 9600 9606
intro 9607
mp 426 1737 1737
intro 9609
intro 9610
mp 9114 1737 9611
intro 9612
dne 9613
mp 426 9608 9614
intro 9615
mp 9115 9616 1737
mp 9159 1737 9617
intro 9618
gen 9619
mp 9117 9134 9620
intro 9621
dne 9622
gen 9623
gen 9624
gen 9625
gen 9626
mp 1161 9100 9627
intro 9628
= 174 132
imp 9630 89
all 9631
imp 9632 89
imp 1144 9315
imp 9633 9634
all 9635
all 9636
imp 9637 89
all 9638
imp 9639 89
imp 760 9640
all 9641
= 25 17
imp 9643 89
all 9644
imp 9645 89
spec 9641 5 1737
spec 97 5 1737
mp 9646 9647 9648
intro 9649
= 174 368
imp 9651 89
all 9652
imp 9653 89
imp 9654 9634
all 9655
all 9656
imp 9657 89
all 9658
imp 9659 89
imp 593 9660
imp 9641 9661
all 9662
imp 241 1115
all 9664
all 9665
imp 9666 89
all 9667
imp 9668 89
imp 5703 9669
ind 9641
= 0 249
imp 9672 89
all 9673
imp 9674 89
imp 9675 89
imp 247 9676
imp 9677 89
imp 8024 9678
imp 241 9679
all 9680
all 9681
spec 9667 0 1737
= 367 0
imp 9684 89
all 9685
imp 9686 89
imp 102 3088
imp 9687 9688
spec 3101 0 3102
spec 9689 5 9690
mp 241 9691 1737
mp 5703 9692 5708
mp 3079 3080 9693
intro 9694
dne 9695
intro 9696
intro 9697
gen 9698
gen 9699
mp 9682 9683 9700
intro 9701
intro 9702
mp 9670 9671 9703
mp 760 1737 1737
= 174 1028
imp 9706 89
all 9707
imp 9708 89
imp 1177 1004
imp 9709 9710
all 9711
all 9712
imp 9713 89
all 9714
imp 9715 89
imp 8330 89
all 9717
imp 1144 89
all 9719
imp 9720 89
= 1168 249
imp 9722 89
all 9723
imp 9724 89
imp 9725 89
imp 247 9726
imp 9727 89
imp 9728 89
all 9729
imp 9730 89
all 9731
spec 815 257 1737
spec 9732 132 9733
spec 9721 5 9734
imp 8401 9393
imp 1233 9736
all 9737
all 9738
imp 9739 89
all 9740
imp 9741 89
* 368 257
s 9743
= 174 9744
imp 9745 89
all 9746
imp 9747 89
* 1 9744
+ 9749 17
= 5 9750
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
imp 9748 9755
imp 9756 89
imp 9513 9393
imp 346 9758
all 9759
all 9760
imp 9761 89
imp 9757 9762
imp 9763 89
imp 9764 89
all 9765
= 294 257
imp 9767 89
all 9768
imp 9769 89
= 59 342
imp 9771 89
all 9772
imp 9773 89
imp 9173 9774
imp 426 9775
all 9776
* 1028 342
s 9778
= 174 9779
imp 9780 89
all 9781
imp 9782 89
* 1 9779
+ 9784 17
= 5 9785
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
imp 9783 9790
imp 9791 89
= 342 1170
imp 9793 89
all 9794
imp 9795 89
imp 9796 89
imp 1167 9797
imp 9798 89
= 117 1170
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
imp 1167 9804
imp 9805 89
imp 9799 9806
imp 1535 9807
all 9808
all 9809
imp 9810 89
imp 9792 9811
imp 9812 89
imp 9813 89
all 9814
imp 9815 89
imp 9173 9816
imp 9777 9817
imp 9770 9818
= 294 342
imp 9820 89
all 9821
imp 9822 89
= 59 988
imp 9824 89
all 9825
imp 9826 89
imp 760 9827
imp 426 9828
all 9829
= 5 8927
imp 9831 89
all 9832
imp 9833 89
imp 9834 89
imp 8926 9835
imp 9836 89
= 988 8394
imp 9838 89
all 9839
imp 9840 89
imp 9841 89
imp 8392 9842
imp 9843 89
= 117 8394
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
imp 8392 9849
imp 9850 89
imp 9844 9851
imp 981 9852
all 9853
all 9854
imp 9855 89
imp 9837 9856
imp 9857 89
imp 9858 89
all 9859
imp 9860 89
imp 9331 9861
imp 9830 9862
imp 9823 9863
all 9864
= 1135 990
imp 9866 89
all 9867
imp 9868 89
imp 9869 89
imp 987 9870
imp 9871 89
imp 9872 1004
imp 981 9873
all 9874
all 9875
imp 9876 89
imp 977 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
imp 760 9882
imp 970 9883
imp 963 9884
all 9885
all 9886
spec 1020 5 1737
spec 9887 117 9888
spec 9865 17 9889
spec 9819 1 9890
mp 838 9891 1737
= 8 988
imp 9893 89
all 9894
imp 9895 89
imp 9896 9774
imp 426 9897
spec 9898 1 1737
mp 426 9899 1737
= 133 342
imp 9901 89
all 9902
imp 9903 89
= 25 257
imp 9905 89
all 9906
imp 9907 89
imp 9169 113
imp 9908 9909
spec 130 1 1737
spec 129 117 9911
spec 9910 257 9912
mp 842 9913 1737
mp 9904 9914 1737
mp 9331 9900 9915
intro 9916
intro 9917
gen 9918
mp 849 9892 9919
= 6483 132
imp 9921 89
all 9922
imp 9923 89
imp 6496 113
imp 8543 9925
spec 129 342 9911
spec 9926 117 9927
* 368 988
s 9929
= 7 9930
imp 9931 89
all 9932
imp 9933 89
* 1 9930
+ 9935 5
= 1135 9936
imp 9937 89
all 9938
imp 9939 89
imp 9940 89
imp 9934 9941
imp 9942 89
= 8 1135
imp 9944 89
all 9945
imp 9946 89
imp 9943 9947
= 8 1168
imp 9949 89
all 9950
imp 9951 89
imp 1177 9952
all 9953
= 8 1759
imp 9955 89
all 9956
imp 9957 89
imp 8915 9958
all 9959
all 9960
spec 1025 342 1737
spec 9961 257 9962
spec 9954 17 9963
spec 9948 1 9964
mp 8330 9965 1737
mp 9896 9928 9966
mp 9924 9967 1737
mp 842 9920 9968
imp 8424 9806
imp 2698 9970
all 9971
all 9972
imp 9973 89
all 9974
imp 9975 89
spec 9974 1 1737
= 5 257
imp 9978 89
= 367 988
imp 9980 89
all 9981
imp 9982 89
= 342 9028
imp 9984 89
all 9985
imp 9986 89
imp 9987 89
imp 9027 9988
imp 9989 89
= 132 9028
imp 9991 89
all 9992
imp 9993 89
imp 9994 89
imp 9027 9995
imp 9996 89
imp 9990 9997
imp 9983 9998
= 257 8394
imp 10000 89
all 10001
imp 10002 89
imp 10003 89
imp 8392 10004
imp 10005 89
imp 9844 10006
imp 2733 10007
all 10008
spec 10009 5 1737
spec 9999 1 10010
mp 346 10011 1737
* 366 1759
s 10013
= 7 10014
imp 10015 89
all 10016
imp 10017 89
* 1 10014
+ 10019 5
= 1985 10020
imp 10021 89
all 10022
imp 10023 89
imp 10024 89
imp 10018 10025
imp 10026 89
imp 10027 9990
imp 9983 10028
imp 8448 9844
imp 2733 10030
all 10031
spec 10032 5 1737
spec 10029 1 10033
mp 346 10034 1737
mp 8401 10035 1737
mp 9513 10012 10036
intro 10037
= 25 342
imp 10039 89
all 10040
imp 10041 89
spec 8547 257 8548
spec 8554 257 8555
mp 1233 10044 1737
mp 10042 10043 10045
mp 9979 10046 1737
mp 346 10038 10047
mp 9393 1737 10048
intro 10049
* 6 1135
s 10051
= 174 10052
imp 10053 89
all 10054
imp 10055 89
* 1 10052
+ 10057 17
= 132 10058
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
imp 10056 10063
imp 10064 89
subst 1434 5 257 1737 2833
* 1229 1168
s 10067
= 7 10068
imp 10069 89
all 10070
imp 10071 89
* 1 10068
+ 10073 5
= 1759 10074
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
imp 10072 10079
imp 10080 89
* 2694 1135
s 10082
= 7 10083
imp 10084 89
all 10085
imp 10086 89
* 1 10083
+ 10088 5
= 132 10089
imp 10090 89
all 10091
imp 10092 89
imp 10093 89
imp 10087 10094
imp 10095 89
= 1027 10068
imp 10097 89
all 10098
imp 10099 89
+ 10073 132
= 1759 10101
imp 10102 89
all 10103
imp 10104 89
imp 10105 89
imp 10100 10106
imp 10107 89
* 2694 1759
s 10109
= 1844 10110
imp 10111 89
all 10112
imp 10113 89
* 1 10110
+ 10115 257
= 1985 10116
imp 10117 89
all 10118
imp 10119 89
imp 10120 89
imp 10114 10121
imp 10122 89
= 7 10110
imp 10124 89
all 10125
imp 10126 89
+ 10115 5
= 1985 10128
imp 10129 89
all 10130
imp 10131 89
imp 10132 89
imp 10127 10133
imp 10134 89
imp 10135 6575
imp 10123 10136
* 6300 1985
s 10138
= 174 10139
imp 10140 89
all 10141
imp 10142 89
* 1 10139
+ 10144 17
= 2062 10145
imp 10146 89
all 10147
imp 10148 89
imp 10149 89
imp 10143 10150
imp 10151 89
= 7 10139
imp 10153 89
all 10154
imp 10155 89
+ 10144 5
= 2062 10157
imp 10158 89
all 10159
imp 10160 89
imp 10161 89
imp 10156 10162
imp 10163 89
imp 10164 109
imp 10152 10165
all 10166
* 366 2062
s 10168
= 174 10169
imp 10170 89
all 10171
imp 10172 89
* 1 10169
+ 10174 17
= 8479 10175
imp 10176 89
all 10177
imp 10178 89
imp 10179 89
imp 10173 10180
imp 10181 89
= 7 10169
imp 10183 89
all 10184
imp 10185 89
+ 10174 5
= 8479 10187
imp 10188 89
all 10189
imp 10190 89
imp 10191 89
imp 10186 10192
imp 10193 89
imp 10194 109
imp 10182 10195
all 10196
all 10197
= 8500 932
imp 10199 89
all 10200
imp 10201 89
imp 10202 89
imp 930 10203
imp 10204 89
= 8500 1081
imp 10206 89
all 10207
imp 10208 89
imp 10209 89
imp 1080 10210
imp 10211 89
imp 10212 109
imp 10205 10213
all 10214
all 10215
all 10216
spec 1094 1168 1737
spec 10217 1135 10218
spec 10198 257 10219
spec 10167 117 10220
spec 10137 1 10221
mp 10108 10222 1737
mp 10081 10223 1737
subst 10096 117 1 10224 1737
intro 10225
* 6 1759
s 10227
= 174 10228
imp 10229 89
all 10230
imp 10231 89
* 1 10228
+ 10233 17
= 1985 10234
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
imp 10232 10239
imp 10240 89
= 1 342
refl 257
law 10243
subst 10242 257 5 10066 10244
subst 10241 5 257 10245 1737
mp 10081 10226 10246
subst 10065 257 5 10066 10247
mp 9393 1737 10248
intro 10249
mp 9979 10050 10250
intro 10251
dne 10252
intro 10253
intro 10254
gen 10255
gen 10256
mp 9739 9977 10257
intro 10258
intro 10259
mp 9761 1737 1737
intro 10261
intro 10262
mp 9763 1737 10263
intro 10264
dne 10265
mp 9761 10260 10266
intro 10267
mp 9757 1737 1737
intro 10269
intro 10270
mp 9763 1737 10271
intro 10272
dne 10273
mp 9757 10268 10274
intro 10275
mp 9764 10276 1737
mp 9976 1737 10277
intro 10278
gen 10279
mp 9766 9969 10280
intro 10281
dne 10282
mp 9742 1737 10283
intro 10284
gen 10285
mp 9718 9735 10286
intro 10287
dne 10288
mp 9716 1737 10289
intro 10290
gen 10291
mp 9639 9705 10292
intro 10293
dne 10294
intro 10295
= 25 173
imp 10297 89
all 10298
imp 10299 89
imp 191 113
imp 10300 10301
spec 129 198 9911
spec 10302 17 10303
spec 107 1 1737
mp 107 10304 10305
mp 593 10306 1737
mp 760 10296 10307
intro 10308
intro 10309
gen 10310
mp 9663 9704 10311
mp 9642 9650 10312
intro 10313
intro 10314
intro 10315
gen 10316
gen 10317
gen 10318
gen 10319
mp 1128 9629 10320
intro 10321
+ 940 5
= 10323 257
imp 10324 89
all 10325
imp 10326 89
imp 10327 89
imp 1080 10328
imp 10329 89
+ 940 17
= 10331 257
imp 10332 89
all 10333
imp 10334 89
imp 10335 89
imp 930 10336
imp 10337 89
= 367 9744
imp 10339 89
all 10340
imp 10341 89
* 9744 1
+ 10343 117
= 10344 342
imp 10345 89
all 10346
imp 10347 89
imp 10348 89
imp 10342 10349
imp 10350 89
= 7 9744
imp 10352 89
all 10353
imp 10354 89
+ 10343 5
= 10356 342
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
imp 10355 10361
imp 10362 89
imp 10363 8544
imp 10351 10364
* 9779 1
+ 10366 17
= 10367 988
imp 10368 89
all 10369
imp 10370 89
imp 10371 89
imp 9783 10372
imp 10373 89
= 7 9779
imp 10375 89
all 10376
imp 10377 89
+ 10366 5
= 10379 988
imp 10380 89
all 10381
imp 10382 89
imp 10383 89
imp 10378 10384
imp 10385 89
imp 10386 109
imp 10374 10387
all 10388
= 1051 1135
imp 10390 89
all 10391
imp 10392 89
imp 10393 89
imp 1050 10394
imp 10395 89
= 784 1135
imp 10397 89
all 10398
imp 10399 89
imp 10400 89
imp 782 10401
imp 10402 89
imp 10403 109
imp 10396 10404
all 10405
all 10406
spec 1070 132 1737
spec 10407 242 10408
spec 10389 5 10409
spec 10365 1 10410
+ 9749 5
= 342 10412
imp 10413 89
all 10414
imp 10415 89
imp 10416 89
imp 10355 10417
imp 10418 89
imp 10419 10363
* 983 1
+ 10421 5
= 10422 988
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
imp 987 10427
imp 10428 89
imp 997 10429
all 10430
= 1135 249
imp 10432 89
all 10433
imp 10434 89
imp 10435 89
imp 247 10436
imp 10437 89
= 798 1135
imp 10439 89
all 10440
imp 10441 89
imp 10442 89
imp 247 10443
imp 10444 89
imp 10438 10445
all 10446
all 10447
spec 1075 132 1737
spec 10448 117 10449
spec 10431 17 10450
spec 10420 5 10451
mp 939 10452 1737
mp 10338 10411 10453
spec 10420 1 10451
mp 1088 10455 1737
mp 10330 10454 10456
intro 10457
intro 10458
gen 10459
gen 10460
gen 10461
gen 10462
gen 10463
mp 1095 10322 10464
intro 10465
mp 247 1737 1737
intro 10467
intro 10468
mp 255 1737 10469
intro 10470
dne 10471
mp 247 1737 10472
mp 253 1737 1737
intro 10474
intro 10475
mp 255 1737 10476
intro 10477
dne 10478
spec 10333 1 1737
* 898 5
+ 10481 17
= 10482 1
= 1 257
refl 132
law 10485
subst 10484 132 249 1737 10486
= 10482 42
= 940 931
spec 66 243 1737
spec 10489 1 10490
refl 798
law 10492
subst 10488 797 248 10491 10493
subst 10483 249 132 10487 10494
mp 799 10480 10495
intro 10496
mp 10335 1737 10497
intro 10498
gen 10499
mp 252 10479 10500
intro 10501
dne 10502
mp 802 10473 10503
intro 10504
intro 10505
gen 10506
gen 10507
gen 10508
gen 10509
mp 1076 10466 10510
intro 10511
imp 1037 89
all 10513
= 117 17
+ 369 17
= 1033 10516
= 6034 9447
= 132 117
imp 10518 10519
= 6116 13
= 257 5
imp 10521 10522
all 10523
spec 46 117 1737
spec 10524 17 10525
spec 10520 369 10526
+ 6262 132
= 10528 1
= 342 1
* 1028 1
+ 10531 117
+ 6262 117
= 10532 10533
imp 760 8544
imp 126 10535
spec 219 5 1737
spec 10536 1 10537
= 367 1028
imp 10539 89
all 10540
imp 10541 89
= 1027 1229
imp 10543 89
all 10544
imp 10545 89
+ 1555 117
= 10547 342
+ 10531 132
= 10549 342
imp 10550 209
imp 10548 10551
imp 10546 10552
= 1844 2694
imp 10554 89
all 10555
imp 10556 89
+ 2737 132
= 10558 988
* 1229 1
+ 10560 257
= 10561 988
imp 10562 209
imp 10559 10563
imp 10557 10564
all 10565
= 2042 6300
imp 10567 89
all 10568
imp 10569 89
+ 6228 257
= 10571 1135
* 2694 1
+ 10573 17
= 10574 1135
imp 10575 209
imp 10572 10576
imp 10570 10577
all 10578
all 10579
= 1027 6458
imp 10581 89
all 10582
imp 10583 89
+ 6301 117
= 10585 1168
* 6300 1
+ 10587 17
= 10588 1168
imp 10589 209
imp 10586 10590
imp 10584 10591
all 10592
all 10593
all 10594
= 1033 1759
= 1036 1759
imp 10597 209
imp 10596 10598
imp 1032 10599
all 10600
all 10601
all 10602
all 10603
spec 1045 257 1737
spec 10604 132 10605
spec 10595 17 10606
spec 10580 117 10607
spec 10566 1 10608
spec 10553 5 10609
mp 10542 10610 1737
mp 1037 10611 1737
mp 1034 10612 1737
mp 113 10538 10613
= 1844 1229
imp 10615 89
all 10616
imp 10617 89
= 10528 342
= 10532 342
imp 10620 760
imp 10619 10621
imp 10618 10622
= 2042 2694
imp 10624 89
all 10625
imp 10626 89
+ 2737 257
= 10628 988
+ 10560 132
= 10630 988
imp 10631 209
imp 10629 10632
imp 10627 10633
all 10634
= 8614 6300
imp 10636 89
all 10637
imp 10638 89
+ 6228 342
= 10640 1135
imp 10641 10576
imp 10639 10642
all 10643
all 10644
spec 10595 117 10606
spec 10645 17 10646
spec 10635 5 10647
spec 10623 1 10648
mp 1032 10649 1737
mp 1034 10650 1737
mp 1037 10651 1737
mp 209 10614 10652
subst 1434 5 1 10653 2833
refl 1
law 10655
subst 1436 1 5 10654 10656
refl 10516
law 10658
subst 10534 5 1 10657 10659
= 1 10547
refl 1036
law 10662
subst 10661 1036 257 1737 10663
subst 10530 1036 10516 10660 10664
subst 10529 257 10516 10665 1737
mp 10517 10527 10666
mp 10515 1737 10667
intro 10668
gen 10669
mp 10514 1737 10670
intro 10671
dne 10672
mp 37 1737 10673
intro 10674
gen 10675
mp 1054 1737 10676
intro 10677
dne 10678
intro 10679
mp 1062 1737 1737
intro 10681
intro 10682
mp 1064 1737 10683
intro 10684
dne 10685
mp 1062 10680 10686
intro 10687
mp 782 1737 1737
intro 10689
intro 10690
mp 1064 1737 10691
intro 10692
dne 10693
mp 782 10688 10694
intro 10695
mp 1065 10696 1737
intro 10697
mp 1055 1737 1737
intro 10699
intro 10700
mp 1057 1737 10701
intro 10702
dne 10703
mp 1055 10698 10704
intro 10705
mp 1050 1737 1737
intro 10707
intro 10708
mp 1057 1737 10709
intro 10710
dne 10711
mp 1050 10706 10712
intro 10713
mp 1058 10714 1737
intro 10715
intro 10716
gen 10717
gen 10718
gen 10719
gen 10720
mp 1071 10512 10721
intro 10722
s 10528
+ 10724 1
= 10725 10528
imp 10726 89
all 10727
imp 10728 89
spec 186 1033 1737
+ 10547 1
= 10731 10528
imp 10732 89
all 10733
imp 10734 89
= 10725 10547
imp 10736 89
all 10737
imp 10738 89
+ 6658 257
s 10740
+ 10741 1
* 1229 17
+ 10743 132
= 10742 10744
imp 10745 89
all 10746
imp 10747 89
+ 10744 1
= 10749 5
imp 10750 89
all 10751
imp 10752 89
= 10742 5
imp 10754 89
all 10755
imp 10756 89
imp 10753 10757
imp 10748 10758
* 2694 132
+ 10760 342
s 10761
+ 10762 1
= 10763 17
imp 10764 89
all 10765
imp 10766 89
= 10763 5
imp 10768 89
all 10769
imp 10770 89
imp 113 10771
imp 10767 10772
all 10773
s 1033
spec 130 10775 1737
spec 10774 1036 10776
spec 10759 1033 10777
+ 6262 1028
+ 10779 1
= 10780 10547
imp 10781 89
all 10782
imp 10783 89
= 10725 10779
imp 10785 89
all 10786
imp 10787 89
+ 6658 1229
= 10742 10789
imp 10790 89
all 10791
imp 10792 89
+ 10789 1
= 10794 5
imp 10795 89
all 10796
imp 10797 89
imp 10798 10757
imp 10793 10799
+ 369 368
spec 10774 10801 10776
spec 10800 1036 10802
+ 6262 368
+ 10804 1
= 10805 10779
imp 10806 89
all 10807
imp 10808 89
= 10725 10804
imp 10810 89
all 10811
imp 10812 89
+ 6658 1028
= 10742 10814
imp 10815 89
all 10816
imp 10817 89
+ 10814 1
= 10819 5
imp 10820 89
all 10821
imp 10822 89
imp 10823 10757
imp 10818 10824
+ 369 366
spec 10774 10826 10776
spec 10825 10801 10827
= 10775 10826
= 10724 1
imp 10830 10757
spec 115 10775 1737
spec 10831 10826 10832
= 1 10804
addS 369 117
law 10835
refl 10826
law 10837
subst 10834 10826 10775 10836 10838
mp 10829 10833 10839
mp 10813 10828 10840
+ 6262 1
= 10842 6262
imp 10843 89
all 10844
imp 10845 89
+ 6658 1
= 10847 6658
imp 10848 89
all 10849
imp 10850 89
= 1844 5
imp 10852 89
all 10853
imp 10854 89
+ 6658 5
= 10819 10856
imp 10857 89
all 10858
imp 10859 89
imp 10855 10860
imp 10851 10861
+ 10760 1
= 10863 10760
imp 10864 89
all 10865
imp 10866 89
+ 10760 17
+ 10868 1
+ 10760 5
= 10869 10870
imp 10871 89
all 10872
imp 10873 89
imp 113 10874
imp 10867 10875
all 10876
+ 8728 1
= 10878 117
imp 10879 89
all 10880
imp 10881 89
+ 8728 17
+ 10883 1
= 10884 140
imp 10885 89
all 10886
imp 10887 89
imp 113 10888
imp 10882 10889
all 10890
all 10891
spec 149 369 1737
spec 10892 369 10893
spec 10877 366 10894
spec 10862 368 10895
spec 97 369 1737
mp 10846 10896 10897
mp 1032 10898 1737
mp 10809 10841 10899
mp 10788 10803 10900
+ 1555 1
= 10902 10547
imp 10903 89
all 10904
imp 10905 89
= 10780 1555
imp 10907 89
all 10908
imp 10909 89
= 10794 10743
imp 10911 89
all 10912
imp 10913 89
+ 10743 1
= 10915 5
imp 10916 89
all 10917
imp 10918 89
imp 10919 10798
imp 10914 10920
+ 10760 2694
+ 10922 1
= 10923 17
imp 10924 89
all 10925
imp 10926 89
= 10923 5
imp 10928 89
all 10929
imp 10930 89
imp 113 10931
imp 10927 10932
all 10933
spec 130 10801 1737
spec 10934 1035 10935
spec 10921 1036 10936
* 1028 173
+ 10938 1
= 10939 1555
imp 10940 89
all 10941
imp 10942 89
= 10780 10938
imp 10944 89
all 10945
imp 10946 89
* 1229 366
= 10794 10948
imp 10949 89
all 10950
imp 10951 89
+ 10948 1
= 10953 5
imp 10954 89
all 10955
imp 10956 89
imp 10957 10798
imp 10952 10958
* 368 6
spec 10934 10960 10935
spec 10959 1035 10961
= 10801 10960
= 10779 1
imp 10964 10798
spec 115 10801 1737
spec 10965 10960 10966
= 1 10938
mulS 368 5
law 10969
refl 10960
law 10971
subst 10968 10960 10801 10970 10972
mp 10963 10967 10973
mp 10947 10962 10974
= 10953 2737
imp 10976 89
all 10977
imp 10978 89
imp 3088 10979
imp 6657 10980
= 8614 2694
imp 10982 89
all 10983
imp 10984 89
* 2694 17
+ 10986 1
= 10987 6228
imp 10988 89
all 10989
imp 10990 89
imp 113 10991
imp 10985 10992
all 10993
= 8627 117
imp 10995 89
all 10996
imp 10997 89
* 6300 17
+ 10999 1
= 11000 153
imp 11001 89
all 11002
imp 11003 89
imp 113 11004
imp 10998 11005
all 11006
all 11007
spec 162 368 1737
spec 11008 368 11009
spec 10994 6 11010
spec 10981 1 11011
mp 6653 11012 6691
mp 191 11013 1737
mp 10943 10975 11014
mp 10910 10937 11015
= 1036 1036
spec 10904 17 1737
mp 11017 11018 10663
intro 11019
mp 10906 11016 11020
mp 10784 10901 11021
mp 10739 10778 11022
= 1036 1033
= 10547 1
imp 11025 10753
spec 115 1036 1737
spec 11026 1033 11027
= 1 10528
refl 1033
law 11030
subst 11029 1033 257 1737 11031
subst 11025 257 1033 11032 1737
mp 11024 11028 11033
mp 10735 11023 11034
mp 10729 10730 11035
intro 11036
imp 209 89
spec 574 1 1737
spec 573 5 11039
mp 11038 11040 1737
mp 191 11037 11041
intro 11042
dne 11043
intro 11044
intro 11045
intro 11046
gen 11047
gen 11048
gen 11049
gen 11050
gen 11051
gen 11052
mp 1046 10723 11053
intro 11054
+ 5 248
= 11056 132
spec 9906 248 1737
* 5 898
+ 17 11059
= 11060 1
= 25 42
spec 15 5 1737
spec 11062 248 11063
subst 11061 249 132 10487 11064
mp 11057 11058 11065
intro 11066
mp 9908 1737 11067
intro 11068
gen 11069
mp 252 10479 11070
intro 11071
dne 11072
intro 11073
gen 11074
gen 11075
gen 11076
gen 11077
mp 1026 11055 11078
intro 11079
= 7 132
imp 11081 89
all 11082
imp 11083 89
* 6 257
s 11085
* 11086 1
* 9744 17
s 11088
= 11087 11089
imp 11090 89
all 11091
imp 11092 89
imp 11084 11093
all 11094
imp 11095 89
all 11096
imp 209 846
imp 426 11098
all 11099
* 6 342
s 11101
* 11102 1
* 8317 17
s 11104
= 11103 11105
imp 11106 89
all 11107
imp 11108 89
imp 593 11109
all 11110
imp 11111 89
all 11112
imp 11113 89
imp 11100 11114
imp 838 11115
spec 912 17 1737
spec 11116 5 11117
mp 963 11118 1737
mp 970 11119 1737
+ 9749 117
= 5 11121
imp 11122 89
all 11123
imp 11124 89
imp 11125 89
imp 10342 11126
imp 11127 89
imp 1144 9393
imp 346 11129
all 11130
all 11131
imp 11132 89
imp 11128 11133
imp 11134 89
imp 11135 89
all 11136
imp 11137 89
s 10481
* 897 257
+ 11140 17
* 11139 11141
+ 257 11142
= 11143 932
imp 11144 89
all 11145
imp 11146 89
imp 11147 89
imp 930 11148
imp 11149 89
* 9779 117
s 11151
* 9778 988
+ 11153 132
* 11152 11154
+ 988 11155
= 11156 990
imp 11157 89
all 11158
imp 11159 89
imp 11160 89
imp 987 11161
imp 11162 89
imp 997 11163
imp 981 11164
all 11165
all 11166
imp 11167 89
imp 11150 11168
imp 11169 89
s 797
* 242 132
+ 11172 5
* 11171 11173
+ 132 11174
spec 11136 11175 1737
= 25 897
imp 11177 89
all 11178
imp 11179 89
imp 126 8553
spec 180 5 1737
spec 11181 242 11182
= 133 897
imp 11184 89
all 11185
imp 11186 89
= 25 132
imp 11188 89
all 11189
imp 11190 89
= 118 257
imp 11192 89
all 11193
imp 11194 89
imp 9169 126
imp 11195 11196
= 133 17
imp 11198 89
all 11199
imp 11200 89
imp 113 1099
imp 11201 11202
all 11203
spec 130 5 1737
spec 11204 117 11205
spec 11197 242 11206
mp 11191 11207 1737
+ 2961 1
= 11209 897
imp 11210 89
all 11211
imp 11212 89
= 133 2961
imp 11214 89
all 11215
imp 11216 89
* 51 257
= 6115 11218
imp 11219 89
all 11220
imp 11221 89
+ 11218 1
= 11223 5
imp 11224 89
all 11225
imp 11226 89
imp 11227 9169
imp 11222 11228
= 9177 17
imp 11230 89
all 11231
imp 11232 89
imp 113 9181
imp 11233 11234
all 11235
spec 130 117 1737
spec 11236 6804 11237
spec 11229 242 11238
= 117 6804
imp 6575 9169
spec 115 117 1737
spec 11241 6804 11242
= 1 2961
spec 56 117 1737
refl 6804
law 11246
subst 11244 6804 117 11245 11247
mp 11240 11243 11248
mp 11217 11239 11249
= 133 132
imp 11251 89
all 11252
imp 11253 89
= 294 366
imp 11255 89
all 11256
imp 11257 89
= 294 368
imp 11259 89
all 11260
imp 11261 89
= 11223 369
imp 11263 89
all 11264
imp 11265 89
imp 9169 11266
imp 11262 11267
= 294 1028
imp 11269 89
all 11270
imp 11271 89
+ 2972 1
= 11273 1555
imp 11274 89
all 11275
imp 11276 89
imp 113 11277
imp 11272 11278
all 11279
= 11273 153
imp 11281 89
all 11282
imp 11283 89
imp 113 11284
imp 963 11285
all 11286
all 11287
spec 162 51 1737
spec 11288 173 11289
spec 11280 117 11290
spec 11268 117 11291
spec 732 17 1737
mp 11258 11292 11293
spec 97 117 1737
mp 11254 11294 11295
mp 11213 11250 11296
mp 11187 11208 11297
mp 11180 11183 11298
mp 930 1737 11299
* 1 11173
+ 11301 132
* 11302 243
+ 11303 5
= 11175 11304
spec 11145 11302 1737
s 940
* 11307 11141
+ 257 11308
* 1 11141
+ 11310 257
* 11311 898
+ 11312 17
= 11309 11313
s 10343
* 9743 342
+ 11316 5
* 11315 11317
+ 342 11318
* 1 11317
+ 11320 342
* 11321 9744
+ 11322 5
= 11319 11323
all 11324
s 10366
* 9778 17
+ 11327 5
* 11326 11328
+ 17 11329
* 1 11328
+ 11331 17
* 11332 9779
+ 11333 5
= 11330 11334
all 11335
all 11336
spec 925 242 1737
spec 11337 132 11338
spec 11325 5 11339
spec 11314 1 11340
mp 11305 11306 11341
intro 11342
mp 11147 11300 11343
intro 11344
mp 11150 1737 11345
= 10421 11155
imp 11347 89
all 11348
imp 11349 89
* 8890 1
= 11351 5
imp 11352 89
all 11353
imp 11354 89
+ 1135 5
= 11356 8927
imp 11357 89
all 11358
imp 11359 89
imp 11360 89
imp 8926 11361
imp 11362 89
imp 11355 11363
imp 8934 11364
+ 11316 117
* 11089 11366
= 174 8936
imp 11368 89
all 11369
imp 11370 89
+ 8941 17
= 1168 11372
imp 11373 89
all 11374
imp 11375 89
imp 11376 89
imp 11371 11377
imp 11378 89
* 8936 1
= 11380 5
imp 11381 89
all 11382
imp 11383 89
+ 1168 5
= 11385 11372
imp 11386 89
all 11387
imp 11388 89
imp 11389 89
imp 11371 11390
imp 11391 89
imp 11384 11392
imp 11379 11393
all 11394
= 174 9521
imp 11396 89
all 11397
imp 11398 89
+ 9526 17
= 1759 11400
imp 11401 89
all 11402
imp 11403 89
imp 11404 89
imp 11399 11405
imp 11406 89
* 9521 1
= 11408 5
imp 11409 89
all 11410
imp 11411 89
+ 1759 5
= 11413 11400
imp 11414 89
all 11415
imp 11416 89
imp 11417 89
imp 11399 11418
imp 11419 89
imp 11412 11420
imp 11407 11421
all 11422
all 11423
= 1985 932
imp 11425 89
all 11426
imp 11427 89
imp 11428 89
imp 930 11429
imp 11430 89
+ 1985 5
= 11432 932
imp 11433 89
all 11434
imp 11435 89
imp 11436 89
imp 930 11437
imp 11438 89
imp 944 11439
imp 11431 11440
all 11441
all 11442
all 11443
spec 958 342 1737
spec 11444 257 11445
spec 11424 5 11446
spec 11395 1 11447
spec 11365 11367 11448
mp 997 11449 1737
= 10421 11152
imp 11451 89
all 11452
imp 11453 89
* 1229 988
s 11455
* 11456 132
s 11457
= 11351 11458
imp 11459 89
all 11460
imp 11461 89
* 11458 5
= 11351 11463
imp 11464 89
all 11465
imp 11466 89
imp 11462 11467
= 11380 17
imp 11469 89
all 11470
imp 11471 89
= 11380 69
imp 11473 89
all 11474
imp 11475 89
imp 11472 11476
all 11477
spec 752 11086 1737
spec 11478 11089 11479
spec 11468 11366 11480
= 7 342
imp 11482 89
all 11483
imp 11484 89
* 6 988
s 11486
* 11487 1
= 11488 11458
imp 11489 89
all 11490
imp 11491 89
imp 11485 11492
spec 11493 5 1737
mp 981 11494 1737
mp 11454 11481 11495
mp 11350 11450 11496
intro 11497
intro 11498
gen 11499
gen 11500
mp 11167 11346 11501
intro 11502
mp 11170 11176 11503
intro 11504
mp 11138 1737 11505
intro 11506
gen 11507
mp 11097 11120 11508
intro 11509
dne 11510
intro 11511
intro 11512
intro 11513
gen 11514
gen 11515
gen 11516
gen 11517
mp 1021 11080 11518
intro 11519
mp 930 1737 1737
intro 11521
intro 11522
mp 938 1737 11523
intro 11524
dne 11525
mp 930 1737 11526
mp 936 1737 1737
intro 11528
intro 11529
mp 938 1737 11530
intro 11531
dne 11532
+ 342 17
= 11534 11121
imp 11535 89
all 11536
imp 11537 89
= 10343 17
imp 11539 89
all 11540
+ 988 117
+ 9784 132
= 11542 11543
imp 11544 89
all 11545
imp 11546 89
* 8 9744
+ 11548 117
= 11534 11549
spec 11545 8 1737
* 18 9779
+ 11552 132
= 9447 11553
* 5 9744
+ 11555 117
= 1 988
refl 342
law 11558
subst 11557 342 11556 1737 11559
* 17 9779
+ 11561 132
+ 11562 1
= 11563 11553
* 9779 5
= 1 11565
refl 10343
law 11567
subst 11566 10343 17 1737 11568
refl 17
law 11570
subst 1815 17 10343 11569 11571
+ 11562 11565
= 11573 1
* 132 257
* 1 11575
* 5 11575
+ 258 117
+ 11577 11578
+ 5 11579
+ 2516 11580
+ 11576 11581
+ 1 11582
= 1 11553
= 11553 1
+ 11577 258
+ 5 11586
+ 2516 11587
+ 11576 11588
+ 1 11589
+ 11590 117
* 5 2466
* 17 2466
+ 11593 2844
+ 17 11594
+ 1452 11595
+ 11592 11596
+ 5 11597
+ 11598 132
= 11599 1
+ 11589 117
+ 1 11601
+ 11597 132
+ 5 11603
= 11604 8
= 11603 1
+ 11588 117
+ 11576 11607
+ 11596 132
+ 11592 11609
+ 11592 1
= 11610 11611
= 11609 1
+ 11587 117
+ 2516 11614
+ 11595 132
+ 1452 11616
+ 1452 1
= 11617 11618
= 11616 1
+ 11586 117
+ 5 11621
+ 11594 132
+ 17 11623
= 11624 25
+ 11594 1
+ 2844 1
+ 11593 11627
= 11626 11628
* 342 988
* 117 11630
+ 11631 5
+ 11632 1
+ 11631 8
= 11633 11634
all 11635
spec 23 11577 1737
spec 11636 258 11637
spec 11629 117 11638
refl 11622
law 11640
subst 11625 11621 11579 11639 11641
+ 11595 1
+ 17 11626
= 11643 11644
+ 117 8
= 164 11646
all 11647
spec 23 5 1737
spec 11648 11586 11649
spec 11645 117 11650
subst 11620 11622 11580 11642 11651
refl 11615
law 11653
subst 11619 11614 11580 11652 11654
+ 11596 1
+ 1452 11643
= 11656 11657
+ 6021 1
+ 6020 8
= 11659 11660
all 11661
spec 23 2516 1737
spec 11662 11587 11663
spec 11658 117 11664
subst 11613 11615 11581 11655 11665
refl 11608
law 11667
subst 11612 11607 11581 11666 11668
+ 11597 1
+ 11592 11656
= 11670 11671
* 17 11630
+ 11673 5
+ 11674 1
+ 11673 8
= 11675 11676
all 11677
spec 23 11576 1737
spec 11678 11588 11679
spec 11672 117 11680
subst 11606 11608 11582 11669 11681
refl 11602
law 11683
subst 11605 11601 11582 11682 11684
+ 11598 1
+ 5 11670
= 11686 11687
spec 22 11589 4462
spec 11688 117 11689
subst 11600 11602 11583 11685 11690
= 11553 6034
= 11552 1
+ 11575 257
+ 51 11694
* 13 11695
+ 5 17
+ 2466 342
+ 51 11698
* 11697 11699
= 11700 1
+ 11576 2516
+ 1 11702
+ 11703 11587
+ 11592 1452
+ 5 11705
+ 11706 11595
= 11707 1
+ 11702 11587
+ 1 11709
+ 11705 11595
+ 5 11711
= 11712 8
+ 11705 1
+ 11592 11618
= 11714 11715
spec 11678 2516 11679
spec 11716 11587 11717
refl 11710
law 11719
subst 11713 11709 11589 11718 11720
+ 11706 1
+ 5 11714
= 11722 11723
spec 22 11702 4462
spec 11724 11587 11725
subst 11708 11710 11590 11721 11726
* 1 11695
* 5 11695
+ 11728 11729
* 5 11699
* 17 11699
+ 11731 11732
= 11733 1
+ 11703 11729
+ 11706 11732
= 11736 11722
= 11732 1
* 5 11694
+ 672 11739
* 17 51
* 17 11698
+ 11741 11742
= 11743 1
+ 5 11739
+ 17 11742
= 11746 25
+ 2466 1
* 17 11748
+ 11593 70
= 11749 11750
* 117 8
+ 153 448
= 11752 11753
all 11754
spec 74 5 1737
spec 11755 11575 11756
spec 11751 257 11757
refl 11745
law 11759
subst 11747 11739 11586 11758 11760
+ 1 11742
= 11743 11762
spec 53 5 1737
refl 11740
law 11765
subst 11763 672 5 11764 11766
subst 11744 11745 11587 11761 11767
* 17 294
+ 11741 70
= 11769 11770
spec 11755 51 11756
spec 11771 11694 11772
subst 11738 11740 11587 11768 11773
refl 11735
law 11775
subst 11737 11729 11587 11774 11776
+ 1 11732
= 11733 11778
= 11731 1
* 1 11694
+ 52 11781
* 5 11698
+ 672 11783
= 11784 1
+ 1 11781
+ 5 11783
= 11787 8
* 5 11748
+ 11592 59
= 11789 11790
spec 74 1 1737
spec 73 11575 11792
spec 11791 257 11793
refl 11786
law 11795
subst 11788 11781 11702 11794 11796
+ 1 11783
= 11784 11798
spec 53 1 1737
refl 11782
law 11801
subst 11799 52 1 11800 11802
subst 11785 11786 11703 11797 11803
* 5 294
+ 672 59
= 11805 11806
spec 73 51 11792
spec 11807 11694 11808
subst 11780 11782 11703 11804 11809
refl 11730
law 11811
subst 11779 11728 11703 11810 11812
subst 11734 11735 11704 11777 11813
* 11697 1
+ 59 70
= 11815 11816
spec 80 1 1737
spec 79 5 11818
spec 11817 11695 11819
subst 11701 11730 11704 11814 11820
subst 11701 11704 11590 11727 11821
* 13 9744
* 11697 9779
= 11824 11815
= 9779 1
+ 11694 51
+ 11698 51
= 11828 1
+ 51 257
+ 11575 11830
+ 2466 294
+ 51 11748
= 11832 11833
+ 11630 8
+ 11630 1
+ 5 11836
= 11835 11837
all 11838
spec 34 11575 1737
spec 11839 51 11840
spec 11834 257 11841
+ 257 51
+ 11575 11843
+ 342 51
+ 2466 11845
= 11846 11748
+ 1 342
= 9177 11848
spec 15 257 1737
spec 11849 51 11850
refl 11844
law 11852
subst 11847 11843 11830 11851 11853
+ 11698 1
+ 2466 9177
= 11855 11856
+ 11630 5
+ 11858 1
= 11859 11835
all 11860
spec 23 11575 1737
spec 11861 257 11862
spec 11857 51 11863
subst 11829 11844 11831 11854 11864
subst 11829 11831 11695 11842 11865
s 11694
= 1 11828
+ 11694 0
s 11869
+ 11698 0
s 11871
= 11872 198
add0 11694
law 11874
refl 11870
law 11876
subst 11873 11869 11694 11875 11877
addS 11694 0
law 11879
subst 11829 11870 11867 11878 11880
refl 11827
law 11882
subst 11868 11827 11867 11881 11883
= 9779 198
= 9778 1
+ 51 132
* 11887 257
* 11830 342
= 11889 1
+ 257 11575
spec 11849 11575 11850
+ 11218 11575
* 51 342
+ 11894 2466
+ 1 2466
= 11895 11896
spec 56 257 1737
refl 11893
law 11899
subst 11897 11218 257 11898 11900
* 11830 1
+ 55 487
= 11902 11903
spec 3611 132 3612
spec 11904 257 11905
subst 11890 11893 11891 11901 11906
subst 11890 11891 11694 11892 11907
= 9778 2800
= 1028 1
+ 132 51
spec 6117 51 6118
= 1 11843
= 11843 1
+ 132 0
s 11915
+ 257 0
s 11917
= 11918 198
add0 132
law 11920
refl 11916
law 11922
subst 11919 11915 132 11921 11923
addS 132 0
law 11925
subst 11914 11916 368 11924 11926
refl 11911
law 11928
subst 11913 11911 368 11927 11929
subst 11910 11911 11887 11912 11930
refl 9743
law 11932
subst 11909 368 11887 11931 11933
subst 11886 11888 11694 11908 11934
refl 9744
law 11936
subst 11885 9743 11694 11935 11937
subst 11826 11867 11827 11884 11938
subst 11826 11827 11695 11866 11939
refl 11823
law 11941
subst 11825 9744 11695 11940 11942
= 11552 9784
spec 11062 1 11063
refl 11548
law 11946
subst 11944 8 13 11945 11947
subst 11693 11823 11696 11943 11948
subst 11693 11696 11590 11822 11949
refl 11549
law 11951
subst 11692 11548 11590 11950 11952
subst 11585 11591 11583 11691 11953
subst 11584 11549 11583 11954 11952
+ 11580 11703
+ 2844 132
+ 11593 11957
+ 17 11958
+ 11959 11706
= 11960 1
+ 2516 11579
+ 11576 11962
+ 1 11963
+ 5 11964
+ 1452 11958
+ 11592 11966
+ 5 11967
+ 17 11968
= 11969 1
+ 5 11963
+ 1 11971
+ 17 11967
+ 5 11973
= 11974 8
= 11973 1
+ 5 11962
+ 11576 11977
+ 17 11966
+ 11592 11979
= 11980 11611
+ 17 11618
+ 1452 25
= 11982 11983
+ 5 118
= 11646 11985
all 11986
spec 34 5 1737
spec 11987 2516 11988
spec 11984 11579 11989
refl 11978
law 11991
subst 11981 11977 11581 11990 11992
+ 17 11611
+ 11592 25
= 11994 11995
spec 11987 11576 11988
spec 11996 11962 11997
subst 11976 11978 11582 11993 11998
refl 11972
law 12000
subst 11975 11971 11582 11999 12001
spec 11987 1 11988
spec 32 11963 12003
subst 11970 11972 11583 12002 12004
+ 11579 11703
+ 5 12006
+ 11958 11706
+ 17 12008
= 12009 25
= 12008 1
+ 2516 11578
+ 11576 12012
+ 1 12013
+ 11577 12014
+ 1452 11957
+ 11592 12016
+ 5 12017
+ 11593 12018
= 12019 1
+ 11577 12013
+ 1 12021
+ 11593 12017
+ 5 12023
= 12024 8
= 12023 1
+ 11577 12012
+ 11576 12027
+ 11593 12016
+ 11592 12029
= 12030 11611
+ 11593 11618
+ 11593 1
+ 1452 12033
= 12032 12034
+ 11631 1
+ 5 12036
= 11634 12037
all 12038
spec 34 11577 1737
spec 12039 2516 12040
spec 12035 11578 12041
refl 12028
law 12043
subst 12031 12027 11962 12042 12044
+ 11593 11611
+ 11592 12033
= 12046 12047
spec 12039 11576 12040
spec 12048 12012 12049
subst 12026 12028 11963 12045 12050
refl 12022
law 12052
subst 12025 12021 11963 12051 12053
+ 11593 8
+ 5 12033
= 12055 12056
spec 12039 1 12040
spec 12057 12013 12058
subst 12020 12022 11964 12054 12059
+ 11578 11703
+ 11577 12061
+ 11957 11706
+ 11593 12063
= 12064 12033
= 12063 1
+ 11576 5991
+ 1 12067
+ 258 12068
+ 11592 5993
+ 5 12070
+ 2844 12071
= 12072 1
+ 258 12067
+ 1 12074
+ 2844 12070
+ 5 12076
= 12077 8
= 12076 1
+ 258 5991
+ 11576 12080
+ 2844 5993
+ 11592 12082
= 12083 11611
+ 2844 11618
+ 1452 11627
= 12085 12086
+ 2854 8
+ 2854 1
+ 5 12089
= 12088 12090
all 12091
spec 34 258 1737
spec 12092 2516 12093
spec 12087 117 12094
refl 12081
law 12096
subst 12084 12080 12012 12095 12097
+ 2844 11611
+ 11592 11627
= 12099 12100
spec 12092 11576 12093
spec 12101 5991 12102
subst 12079 12081 12013 12098 12103
refl 12075
law 12105
subst 12078 12074 12013 12104 12106
+ 2844 8
+ 5 11627
= 12108 12109
spec 12092 1 12093
spec 12110 12067 12111
subst 12073 12075 12014 12107 12112
+ 117 11703
+ 258 12114
+ 132 11706
+ 2844 12116
= 12117 11627
= 12116 1
+ 117 11702
+ 1 12120
+ 132 11705
+ 5 12122
= 12123 8
= 12122 1
+ 11576 6033
+ 132 1452
+ 11592 12127
= 12128 11611
refl 12126
law 12130
subst 12129 6033 5991 6037 12131
+ 132 11611
+ 11592 133
= 12133 12134
+ 257 8
+ 5 6115
= 12136 12137
all 12138
spec 34 117 1737
spec 12139 11576 12140
spec 12135 2516 12141
subst 12125 12126 12067 12132 12142
refl 12121
law 12144
subst 12124 12120 12067 12143 12145
+ 132 8
+ 5 133
= 12147 12148
spec 12139 1 12140
spec 12149 11702 12150
subst 12119 12121 12068 12146 12151
refl 12115
law 12153
subst 12118 12114 12068 12152 12154
+ 11957 1
+ 2844 133
= 12156 12157
+ 6103 1
= 12159 12088
all 12160
spec 23 258 1737
spec 12161 117 12162
spec 12158 11703 12163
subst 12066 12115 12069 12155 12164
subst 12066 12069 12014 12113 12165
refl 12062
law 12167
subst 12065 12061 12014 12166 12168
+ 11958 1
+ 11593 12156
= 12170 12171
spec 11636 11578 11637
spec 12172 11703 12173
subst 12011 12062 12015 12169 12174
subst 12011 12015 11964 12060 12175
refl 12007
law 12177
subst 12010 12006 11964 12176 12178
+ 11959 1
+ 17 12170
= 12180 12181
spec 11648 11579 11649
spec 12182 11703 12183
subst 11961 12007 11965 12179 12184
subst 11961 11965 11583 12005 12185
+ 11580 10343
+ 11959 11565
= 12188 12180
= 11565 1
* 11695 1
* 11699 5
= 12192 1
* 11694 1
+ 55 12194
* 11698 5
+ 223 12196
= 12197 1
+ 1 12194
+ 5 12196
= 12200 8
= 12196 1
* 11575 1
+ 12203 487
* 2466 5
+ 12205 5861
= 12206 1
+ 11576 487
+ 11592 5861
= 12209 11611
refl 12208
law 12211
subst 12210 487 2516 5950 12212
+ 1 5861
= 12206 12214
= 12205 1
* 132 2516
* 257 1452
= 12218 1
* 2687 257
* 258 1
* 5 487
= 12221 12222
spec 85 132 5944
spec 12223 257 12224
* 512 257
* 484 342
= 12227 2800
spec 2517 1 2518
refl 12226
law 12230
subst 12228 512 2687 12229 12231
= 1 12227
* 484 1
* 257 59
= 12234 12235
all 5957
spec 86 132 1737
spec 12237 1 12238
spec 12236 257 12239
subst 12233 12226 12217 12240 12231
subst 12219 12226 12220 12232 12241
subst 12219 12220 11576 12225 12242
* 132 487
* 257 5861
= 12245 487
refl 12244
law 12247
subst 12246 487 2516 5950 12248
* 2466 1
* 257 5863
= 12250 12251
spec 12237 257 12238
spec 12252 1 12253
subst 12216 12244 12217 12249 12254
subst 12216 12217 11576 12243 12255
refl 12204
law 12257
subst 12215 12203 11576 12256 12258
subst 12207 12208 11702 12213 12259
* 11698 1
+ 12250 5863
= 12261 12262
* 11858 1
* 11630 1
+ 12265 59
= 12264 12266
all 12267
spec 80 11575 1737
spec 12268 257 12269
spec 12263 1 12270
subst 12202 12204 11702 12260 12271
refl 12199
law 12273
subst 12201 12194 11702 12272 12274
+ 1 12196
= 12197 12276
refl 12195
law 12278
subst 12277 55 1 4384 12279
subst 12198 12199 11703 12275 12280
* 11699 1
+ 55 12261
= 12282 12283
spec 3611 11694 3612
spec 12284 1 12285
subst 12193 12195 11703 12281 12286
= 11565 64
subst 12288 9744 11695 11940 11568
subst 12190 12191 11703 12287 12289
refl 12187
law 12291
subst 12189 10343 11703 12290 12292
+ 1 11565
= 11573 12294
= 11562 1
= 11562 6034
= 11561 1
= 11561 70
refl 11555
law 12300
subst 12299 9744 11695 11940 12301
subst 12298 11729 11587 11774 12302
refl 11556
law 12304
subst 12297 11555 11587 12303 12305
subst 12296 11614 11580 11652 12306
+ 11556 10343
refl 12308
law 12309
subst 12295 11556 11580 12307 12310
subst 11574 12187 11956 12293 12311
subst 11574 11956 11583 12186 12312
subst 11574 11583 11549 11955 12313
subst 11564 10343 17 11572 12314
subst 11554 11556 342 11560 12315
mp 11550 11551 12316
intro 12317
mp 11547 1737 12318
intro 12319
gen 12320
mp 11541 1737 12321
intro 12322
dne 12323
mp 11538 1737 12324
intro 12325
gen 12326
mp 935 11533 12327
intro 12328
dne 12329
mp 949 11527 12330
intro 12331
intro 12332
intro 12333
gen 12334
gen 12335
gen 12336
gen 12337
gen 12338
mp 959 11520 12339
intro 12340
+ 2514 17
* 370 12342
+ 117 12343
= 12344 1
* 1 5926
* 1 4637
* 17 1626
* 1 12348
+ 17 4637
+ 5 12350
+ 12349 12351
+ 12347 12352
+ 12346 12353
+ 64 12354
* 5 12342
+ 12356 117
* 12357 368
+ 12358 17
= 1 12359
= 12359 1
+ 12349 12350
+ 12347 12362
+ 12346 12363
+ 64 12364
+ 12365 5
* 5 6054
* 5 2515
* 117 2115
* 5 12369
+ 117 2515
+ 12370 12371
+ 12368 12372
+ 12367 12373
+ 6139 12374
+ 12375 17
= 12376 1
+ 12364 5
+ 64 12378
+ 12374 17
+ 6139 12380
+ 6139 1
= 12381 12382
= 12380 1
+ 12363 5
+ 12346 12385
+ 12373 17
+ 12367 12387
+ 12367 1
= 12388 12389
= 12387 1
+ 12362 5
+ 12347 12392
+ 12372 17
+ 12368 12394
+ 12368 1
= 12395 12396
= 12394 1
+ 12350 5
+ 12349 12399
+ 12371 17
+ 12370 12401
+ 12370 1
= 12402 12403
= 12401 1
+ 5 4637
+ 17 12406
+ 117 25
+ 17 118
= 12408 12409
all 12149
spec 34 17 1737
spec 12411 5 12412
spec 12410 4637 12413
+ 4637 5
+ 17 12415
+ 2515 17
+ 117 12417
= 12418 118
spec 5917 5 5918
refl 12416
law 12421
subst 12419 12415 12406 12420 12422
+ 12371 1
+ 117 5915
= 12424 12425
+ 9249 1
= 12427 12147
all 12428
spec 23 17 1737
spec 12429 4637 12430
spec 12426 5 12431
subst 12405 12416 12407 12423 12432
subst 12405 12407 12351 12414 12433
refl 12400
law 12435
subst 12404 12399 12351 12434 12436
+ 12372 1
+ 12370 12424
= 12438 12439
* 257 257
* 132 12441
* 17 12442
+ 12443 5
+ 12444 1
+ 12443 8
= 12445 12446
all 12447
spec 23 12349 1737
spec 12448 12350 12449
spec 12440 5 12450
subst 12398 12400 12352 12437 12451
refl 12393
law 12453
subst 12397 12392 12352 12452 12454
+ 12373 1
+ 12368 12438
= 12456 12457
* 17 11575
+ 12459 5
+ 12460 1
+ 12459 8
= 12461 12462
all 12463
spec 23 12347 1737
spec 12464 12362 12465
spec 12458 5 12466
subst 12391 12393 12353 12455 12467
refl 12386
law 12469
subst 12390 12385 12353 12468 12470
+ 12374 1
+ 12367 12456
= 12472 12473
* 17 1237
+ 12475 5
+ 12476 1
+ 12475 8
= 12477 12478
all 12479
spec 23 12346 1737
spec 12480 12363 12481
spec 12474 5 12482
subst 12384 12386 12354 12471 12483
refl 12379
law 12485
subst 12383 12378 12354 12484 12486
+ 12375 1
+ 6139 12472
= 12488 12489
+ 12415 1
+ 4637 8
= 12491 12492
all 12493
spec 23 64 1737
spec 12494 12364 12495
spec 12490 5 12496
subst 12377 12379 12355 12487 12497
= 12359 42
= 12358 1
+ 12347 17
+ 64 12501
+ 51 117
* 12502 12503
+ 12368 117
+ 6139 12505
* 12506 11887
= 12507 1
+ 64 12346
+ 12509 12363
+ 6139 12367
+ 12511 1
+ 6139 12389
= 12512 12513
spec 12494 12346 12495
spec 12514 12363 12515
* 64 12503
* 12501 12503
+ 12517 12518
* 6139 11887
* 12505 11887
+ 12520 12521
= 12522 1
+ 12509 12518
+ 12511 12521
= 12525 12512
= 12521 1
+ 12347 12349
+ 12528 12350
+ 12368 12370
+ 12530 1
+ 12368 12403
= 12531 12532
spec 12464 12349 12465
spec 12533 12350 12534
* 12347 12503
* 17 12503
+ 12536 12537
* 12368 11887
* 117 11887
+ 12539 12540
= 12541 1
+ 12528 12537
+ 12530 12540
= 12544 12531
= 12540 1
+ 11741 4637
* 117 51
+ 12548 2515
= 12549 5916
spec 53 17 1737
refl 12547
law 12552
subst 12550 11741 17 12551 12553
* 117 294
+ 12548 448
= 12555 12556
* 132 8
+ 510 512
= 12558 12559
all 12560
spec 74 17 1737
spec 12561 51 12562
spec 12557 117 12563
subst 12546 12547 12350 12554 12564
refl 12543
law 12566
subst 12545 12537 12350 12565 12567
+ 1 12540
= 12541 12569
= 12539 1
* 12347 51
* 12347 117
+ 12572 12573
* 12368 51
* 12368 132
+ 12575 12576
= 12577 1
+ 12347 12573
+ 12368 12576
= 12580 12396
= 12576 1
* 4637 117
* 1 12583
* 2515 132
* 5 12585
= 12586 59
* 2515 1
* 117 512
= 12588 12589
* 510 1
* 132 59
= 12591 12592
all 12593
spec 86 17 1737
spec 12594 117 12595
spec 12590 117 12596
refl 12584
law 12598
subst 12587 12583 12348 12597 12599
* 12368 1
* 5 12588
= 12601 12602
spec 85 4637 5944
spec 12603 117 12604
subst 12582 12584 12349 12600 12605
refl 12579
law 12607
subst 12581 12573 12349 12606 12608
+ 1 12576
= 12577 12610
spec 53 12347 1737
refl 12574
law 12613
subst 12611 12572 12347 12612 12614
subst 12578 12579 12528 12609 12615
* 12368 294
+ 12575 12601
= 12617 12618
* 12459 8
* 12459 5
* 12459 1
+ 12621 12622
= 12620 12623
all 12624
spec 74 12347 1737
spec 12625 51 12626
spec 12619 117 12627
subst 12571 12574 12528 12616 12628
refl 12538
law 12630
subst 12570 12536 12528 12629 12631
subst 12542 12543 12529 12568 12632
* 12505 1
+ 12601 448
= 12634 12635
* 12460 1
+ 12622 59
= 12637 12638
all 12639
spec 80 12347 1737
spec 12640 17 12641
spec 12636 12503 12642
subst 12527 12538 12529 12633 12643
subst 12527 12529 12363 12535 12644
refl 12524
law 12646
subst 12526 12518 12363 12645 12647
+ 1 12521
= 12522 12649
= 12520 1
* 64 51
* 64 117
+ 12652 12653
* 6139 51
* 6139 132
+ 12655 12656
= 12657 1
+ 64 12653
+ 6139 12656
= 12660 12382
* 6139 1
* 5 70
= 12662 12663
spec 85 5 5944
spec 12664 117 12665
refl 12659
law 12667
subst 12661 12653 12346 12666 12668
+ 1 12656
= 12657 12670
spec 53 64 1737
refl 12654
law 12673
subst 12671 12652 64 12672 12674
subst 12658 12659 12509 12669 12675
* 6139 294
+ 12655 12662
= 12677 12678
* 4637 8
* 4637 5
* 4637 1
+ 12681 12682
= 12680 12683
all 12684
spec 74 64 1737
spec 12685 51 12686
spec 12679 117 12687
subst 12651 12654 12509 12676 12688
refl 12519
law 12690
subst 12650 12517 12509 12689 12691
subst 12523 12524 12510 12648 12692
* 12506 1
+ 12662 12634
= 12694 12695
* 12415 1
+ 12682 59
= 12697 12698
all 12699
spec 80 64 1737
spec 12700 12501 12701
spec 12696 12503 12702
subst 12508 12519 12510 12693 12703
subst 12508 12510 12365 12516 12704
* 12502 366
* 12506 368
= 12707 12694
= 368 1
+ 117 51
spec 6035 51 6036
= 1 11911
= 11911 1
+ 117 0
s 12714
= 11916 198
add0 117
law 12717
refl 12715
law 12719
subst 12716 12714 117 12718 12720
addS 117 0
law 12722
subst 12713 12715 366 12721 12723
refl 12710
law 12725
subst 12712 12710 366 12724 12726
subst 12709 12710 12503 12711 12727
refl 12706
law 12729
subst 12708 366 12503 12728 12730
* 1 368
= 12358 12732
= 12357 1
+ 64 12347
+ 12735 17
+ 6139 12368
+ 12737 1
+ 6139 12396
= 12738 12739
spec 12494 12347 12495
spec 12740 17 12741
= 12357 9447
= 12356 1
* 1 12406
* 5 25
+ 6139 59
= 12746 12747
spec 73 5 11792
spec 12748 4637 12749
= 12356 59
= 12342 1
= 12342 42
refl 915
law 12754
subst 12753 323 4637 5984 12755
subst 12752 12415 12406 12420 12756
refl 918
law 12758
subst 12751 915 12406 12757 12759
subst 12744 12745 12735 12750 12760
refl 919
law 12762
subst 12743 918 12735 12761 12763
subst 12734 12736 12502 12742 12764
refl 920
law 12766
subst 12733 919 12502 12765 12767
subst 12500 12706 12504 12731 12768
subst 12500 12504 12365 12705 12769
refl 921
law 12771
subst 12499 920 12365 12770 12772
subst 12361 12366 12355 12498 12773
subst 12360 921 12355 12774 12772
+ 12349 12406
+ 12347 12776
+ 12346 12777
+ 64 12778
+ 17 12779
+ 17 2515
+ 12370 12781
+ 12368 12782
+ 12367 12783
+ 6139 12784
+ 117 12785
= 12786 1
+ 17 12778
+ 64 12788
+ 117 12784
+ 6139 12790
= 12791 12382
= 12790 1
+ 17 12777
+ 12346 12794
+ 117 12783
+ 12367 12796
= 12797 12389
= 12796 1
+ 17 12776
+ 12347 12800
+ 117 12782
+ 12368 12802
= 12803 12396
= 12802 1
+ 12349 12407
+ 117 12781
+ 12370 12807
= 12808 12403
refl 12806
law 12810
subst 12809 12407 12351 12414 12811
+ 117 12403
+ 12370 118
= 12813 12814
spec 12411 12349 12412
spec 12815 12406 12816
subst 12805 12806 12352 12812 12817
refl 12801
law 12819
subst 12804 12800 12352 12818 12820
+ 117 12396
+ 12368 118
= 12822 12823
spec 12411 12347 12412
spec 12824 12776 12825
subst 12799 12801 12353 12821 12826
refl 12795
law 12828
subst 12798 12794 12353 12827 12829
+ 117 12389
+ 12367 118
= 12831 12832
spec 12411 12346 12412
spec 12833 12777 12834
subst 12793 12795 12354 12830 12835
refl 12789
law 12837
subst 12792 12788 12354 12836 12838
+ 117 12382
+ 6139 118
= 12840 12841
spec 12411 64 12412
spec 12842 12778 12843
subst 12787 12789 12355 12839 12844
= 12344 118
= 12343 1
+ 1 1582
+ 51 12848
* 12849 12406
* 5 132
+ 5 12851
+ 51 12852
* 12853 12781
= 12854 1
+ 12346 12528
+ 64 12856
+ 12406 12857
+ 12367 12530
+ 6139 12859
+ 12781 12860
= 12861 1
+ 12349 4637
+ 12347 12863
+ 12346 12864
+ 64 12865
+ 5 12866
+ 12370 2515
+ 12368 12868
+ 12367 12869
+ 6139 12870
+ 17 12871
= 12872 1
+ 5 12865
+ 64 12874
+ 17 12870
+ 6139 12876
= 12877 12382
= 12876 1
+ 5 12864
+ 12346 12880
+ 17 12869
+ 12367 12882
= 12883 12389
= 12882 1
+ 5 12863
+ 12347 12886
+ 17 12868
+ 12368 12888
= 12889 12396
+ 17 12403
+ 12370 25
= 12891 12892
spec 11987 12349 11988
spec 12893 4637 12894
refl 12887
law 12896
subst 12890 12886 12776 12895 12897
+ 17 12396
+ 12368 25
= 12899 12900
spec 11987 12347 11988
spec 12901 12863 12902
subst 12885 12887 12777 12898 12903
refl 12881
law 12905
subst 12884 12880 12777 12904 12906
+ 17 12389
+ 12367 25
= 12908 12909
spec 11987 12346 11988
spec 12910 12864 12911
subst 12879 12881 12778 12907 12912
refl 12875
law 12914
subst 12878 12874 12778 12913 12915
+ 17 12382
+ 6139 25
= 12917 12918
spec 11987 64 11988
spec 12919 12865 12920
subst 12873 12875 12779 12916 12921
+ 4637 12857
+ 5 12923
+ 2515 12860
+ 17 12925
= 12926 25
= 12925 1
+ 4637 12856
+ 64 12929
+ 2515 12859
+ 6139 12931
= 12932 12382
= 12931 1
+ 4637 12528
+ 12346 12935
+ 2515 12530
+ 12367 12937
= 12938 12389
= 12937 1
+ 4637 12349
+ 12347 12941
+ 2515 12370
+ 12368 12943
= 12944 12396
spec 5917 12349 5918
refl 12942
law 12947
subst 12945 12941 12863 12946 12948
+ 2515 12396
+ 12368 5915
= 12950 12951
+ 11575 8
+ 11575 1
+ 5 12954
= 12953 12955
all 12956
spec 34 4637 1737
spec 12957 12347 12958
spec 12952 12349 12959
subst 12940 12942 12864 12949 12960
refl 12936
law 12962
subst 12939 12935 12864 12961 12963
+ 2515 12389
+ 12367 5915
= 12965 12966
spec 12957 12346 12958
spec 12967 12528 12968
subst 12934 12936 12865 12964 12969
refl 12930
law 12971
subst 12933 12929 12865 12970 12972
+ 2515 12382
+ 6139 5915
= 12974 12975
spec 12957 64 12958
spec 12976 12856 12977
subst 12928 12930 12866 12973 12978
refl 12924
law 12980
subst 12927 12923 12866 12979 12981
+ 12781 1
+ 17 5915
= 12983 12984
spec 11648 4637 11649
spec 12985 12857 12986
subst 12862 12924 12867 12982 12987
subst 12862 12867 12779 12922 12988
* 51 12406
* 12848 12406
+ 12990 12991
* 51 12781
* 12852 12781
+ 12993 12994
= 12995 1
+ 12406 12991
+ 12781 12994
= 12998 12983
= 12994 1
+ 12346 12349
+ 12735 13001
+ 12367 12370
+ 12737 13003
= 13004 1
+ 12347 13001
+ 64 13006
+ 12368 13003
+ 6139 13008
= 13009 12382
+ 12368 12389
+ 12367 12396
= 13011 13012
+ 12459 1
+ 5 13014
= 12462 13015
all 13016
spec 34 12347 1737
spec 13017 12346 13018
spec 13013 12349 13019
refl 13007
law 13021
subst 13010 13006 12856 13020 13022
spec 12740 13001 12741
subst 13005 13007 12857 13023 13024
* 1582 12406
+ 12745 13026
* 5 12781
* 12851 12781
+ 13028 13029
= 13030 1
+ 12735 13026
+ 12737 13029
= 13033 12738
= 13029 1
* 1582 5
* 1582 4637
+ 13036 13037
* 12851 17
* 12851 2515
+ 13039 13040
= 13041 1
+ 12346 13037
+ 12367 13040
= 13044 12389
= 13040 1
* 117 4637
* 1 13047
* 132 2515
* 5 13049
= 13050 59
= 13049 1
* 323 117
* 2514 132
= 13054 2687
refl 13053
law 13056
subst 13055 323 4637 5984 13057
= 1 13054
* 2514 1
* 132 448
= 13060 13061
all 12236
spec 86 117 1737
spec 13063 17 13064
spec 13062 117 13065
subst 13059 13053 13047 13066 13057
subst 13052 13053 12583 13058 13067
subst 13052 12583 12348 12597 13068
refl 13048
law 13070
subst 13051 13047 12348 13069 13071
* 12851 1
* 5 512
= 13073 13074
spec 85 117 5944
spec 13075 4637 13076
subst 13046 13048 12349 13072 13077
refl 13043
law 13079
subst 13045 13037 12349 13078 13080
+ 1 13040
= 13041 13082
= 13039 1
* 1 153
* 5 151
= 13086 59
spec 5982 5 5983
refl 13085
law 13089
subst 13087 153 5926 13088 13090
spec 13075 5 13076
subst 13084 13085 12346 13091 13092
refl 13038
law 13094
subst 13083 13036 12346 13093 13095
subst 13042 13043 13001 13081 13096
* 12851 25
+ 13039 13073
= 13098 13099
* 5907 8
* 5907 5
* 5907 1
+ 13102 13103
= 13101 13104
all 13105
spec 74 1582 1737
spec 13106 5 13107
spec 13100 4637 13108
subst 13035 13038 13001 13097 13109
refl 13032
law 13111
subst 13034 13026 13001 13110 13112
+ 1 13029
= 13030 13114
refl 13027
law 13116
subst 13115 12745 12735 12750 13117
subst 13031 13032 13002 13113 13118
* 12852 1
+ 59 13073
= 13120 13121
spec 79 1582 11818
spec 13122 12406 13123
subst 13000 13027 13002 13119 13124
subst 13000 13002 12857 13025 13125
refl 12997
law 13127
subst 12999 12991 12857 13126 13128
+ 1 12994
= 12995 13130
= 12993 1
* 51 4637
+ 223 13133
* 51 2515
+ 2972 13135
= 13136 1
+ 5 13133
+ 17 13135
= 13139 25
spec 56 4637 1737
refl 13138
law 13142
subst 13140 13133 4637 13141 13143
+ 1 13135
= 13136 13145
spec 56 5 1737
refl 13134
law 13148
subst 13146 223 5 13147 13149
subst 13137 13138 12406 13144 13150
* 51 25
+ 2972 55
= 13152 13153
spec 3547 5 3548
spec 13154 4637 13155
subst 13132 13134 12406 13151 13156
refl 12992
law 13158
subst 13131 12990 12406 13157 13159
subst 12996 12997 12858 13129 13160
* 12853 1
+ 55 13120
= 13162 13163
spec 3611 12848 3612
spec 13164 12406 13165
subst 12855 12992 12858 13161 13166
subst 12855 12858 12779 12989 13167
* 12849 915
* 12853 12342
= 13170 13162
refl 13169
law 13172
subst 13171 915 12406 12757 13173
* 1 12342
= 12343 13175
= 370 1
+ 12848 51
+ 12852 51
= 13179 1
+ 51 1582
+ 1 13181
+ 5 294
= 13183 2204
spec 34 1 1737
spec 33 51 13185
spec 13184 1582 13186
+ 1582 51
+ 1 13188
+ 12851 51
+ 5 13190
= 13191 8
+ 12851 1
+ 1 12851
= 13193 13194
spec 15 1582 1737
spec 13195 51 13196
refl 13189
law 13198
subst 13192 13188 13181 13197 13199
+ 12852 1
+ 5 13193
= 13201 13202
spec 22 1582 4462
spec 13203 51 13204
subst 13180 13189 13182 13200 13205
subst 13180 13182 12849 13187 13206
s 12848
= 1 13179
+ 12848 0
s 13210
+ 12852 0
s 13212
= 13213 198
add0 12848
law 13215
refl 13211
law 13217
subst 13214 13210 12848 13216 13218
addS 12848 0
law 13220
subst 13180 13211 13208 13219 13221
refl 13178
law 13223
subst 13209 13178 13208 13222 13224
= 370 198
= 369 1
* 12503 1
* 11887 5
= 13229 1
+ 55 448
+ 223 510
= 13232 1
+ 1 448
+ 5 510
= 13235 8
spec 5982 1 5983
refl 13234
law 13238
subst 13236 448 1582 13237 13239
+ 1 510
= 13232 13241
refl 13231
law 13243
subst 13242 55 1 4384 13244
subst 13233 13234 12848 13240 13245
* 11887 1
+ 55 512
= 13247 13248
spec 3611 117 3612
spec 13249 1 13250
subst 13230 13231 12848 13246 13251
= 369 64
refl 783
law 13254
subst 13253 366 12503 12728 13255
subst 13227 13228 12848 13252 13256
refl 914
law 13258
subst 13226 783 12848 13257 13259
subst 13177 13208 13178 13225 13260
subst 13177 13178 12849 13207 13261
refl 916
law 13263
subst 13176 914 12849 13262 13264
subst 12847 13169 12850 13174 13265
subst 12847 12850 12779 13168 13266
refl 917
law 13268
subst 12846 916 12779 13267 13269
subst 12345 12780 12355 12845 13270
subst 12345 12355 921 12775 13271
gen 13272
gen 13273
gen 13274
gen 13275
mp 926 12341 13276
intro 13277
imp 593 11093
all 13279
imp 13280 89
all 13281
imp 13282 89
imp 209 13283
all 13284
spec 13284 1 1737
spec 97 1 1737
mp 97 13286 13287
intro 13288
imp 782 11093
all 13290
imp 13291 89
all 13292
imp 13293 89
imp 572 13294
imp 13284 13295
all 13296
= 7 0
imp 13298 89
all 13299
imp 13300 89
imp 13301 904
all 13302
imp 13303 89
all 13304
imp 13305 89
imp 102 13306
ind 13284
* 6 117
s 13309
* 13310 1
* 243 0
s 13312
= 13311 13313
imp 13314 89
all 13315
imp 13316 89
imp 13301 13317
all 13318
spec 13304 0 1737
spec 186 1 1737
imp 102 191
imp 241 13322
= 367 17
imp 13324 89
all 13325
imp 13326 89
imp 113 3088
imp 13327 13328
all 13329
spec 130 198 1737
spec 13330 0 13331
spec 13323 1 13332
mp 13301 13333 1737
spec 102 1 1737
mp 102 13334 13335
mp 185 13321 13336
intro 13337
dne 13338
intro 13339
gen 13340
mp 13319 13320 13341
intro 13342
intro 13343
mp 13307 13308 13344
spec 10302 5 10303
mp 107 13346 10305
mp 572 13347 1737
mp 209 1737 13348
= 7 368
imp 13350 89
all 13351
imp 13352 89
* 9779 17
s 13354
= 11103 13355
imp 13356 89
all 13357
imp 13358 89
imp 13353 13359
all 13360
imp 13361 89
all 13362
imp 13363 89
* 858 5
= 13365 11315
imp 13366 89
all 13367
imp 13368 89
imp 13369 89
all 13370
= 118 117
imp 13372 89
all 13373
imp 13374 89
* 983 5
= 13376 11326
imp 13377 89
all 13378
imp 13379 89
imp 13380 89
all 13381
imp 13382 89
imp 11084 13383
imp 11254 13384
imp 9777 13385
imp 9770 13386
imp 9331 9827
imp 426 13388
all 13389
* 1130 5
s 11351
= 13391 13392
imp 13393 89
all 13394
imp 13395 89
imp 13396 89
all 13397
imp 13398 89
imp 572 13399
imp 9908 13400
imp 13390 13401
imp 9823 13402
all 13403
= 294 988
imp 13405 89
all 13406
imp 13407 89
= 59 1135
imp 13409 89
all 13410
imp 13411 89
imp 842 13412
imp 426 13413
all 13414
* 1163 5
* 9010 1
s 13417
= 13416 13418
imp 13419 89
all 13420
imp 13421 89
imp 13422 89
all 13423
imp 13424 89
imp 572 13425
imp 853 13426
imp 13415 13427
imp 13408 13428
all 13429
all 13430
spec 874 117 1737
spec 13431 17 13432
spec 13404 17 13433
spec 13387 5 13434
mp 838 13435 1737
mp 849 13436 1737
spec 97 17 1737
mp 13375 13437 13438
mp 589 13439 1737
= 7 1028
imp 13441 89
all 13442
imp 13443 89
* 11456 17
s 13445
= 11488 13446
imp 13447 89
all 13448
imp 13449 89
imp 13444 13450
all 13451
imp 13452 89
all 13453
imp 13454 89
= 7 1229
imp 13456 89
all 13457
imp 13458 89
* 10052 1
* 10083 17
s 13461
= 13460 13462
imp 13463 89
all 13464
imp 13465 89
imp 13459 13466
all 13467
imp 13468 89
all 13469
imp 13470 89
* 132 13446
+ 13472 17
* 11456 13473
s 13474
= 11488 13475
imp 13476 89
all 13477
imp 13478 89
imp 13444 13479
all 13480
* 17 11315
+ 13482 1
spec 13469 13483 1737
* 1163 1
= 13485 5
imp 13486 89
all 13487
imp 13488 89
s 11565
* 11152 13490
* 117 13490
+ 13492 5
* 9779 13493
s 13494
= 1 13475
* 11456 1
s 13497
* 132 13498
+ 13499 1
* 11456 13500
s 13501
* 11458 13498
= 13502 13503
* 10083 1
s 13505
* 5 13506
+ 13507 1
* 10083 13508
s 13509
* 10083 5
s 13511
* 13512 13506
= 13510 13513
all 13514
spec 885 9779 1737
spec 13515 117 13516
spec 13504 5 13517
refl 13495
law 13519
subst 13496 13495 13491 13518 13520
= 1 132
imp 13522 89
* 11458 13446
= 11488 13524
imp 13525 89
all 13526
imp 13527 89
* 10083 257
s 13529
= 13485 13530
imp 13531 89
all 13532
imp 13533 89
* 13530 5
= 13485 13535
imp 13536 89
all 13537
imp 13538 89
imp 13534 13539
= 11408 17
imp 13541 89
all 13542
imp 13543 89
= 11408 69
imp 13545 89
all 13546
imp 13547 89
imp 13544 13548
all 13549
* 198 342
s 13551
spec 752 13552 1737
spec 13550 11152 13553
spec 13540 13490 13554
= 7 257
imp 13556 89
all 13557
imp 13558 89
= 13460 13530
imp 13560 89
all 13561
imp 13562 89
imp 11485 13563
spec 13564 1 1737
spec 215 1 1737
spec 214 132 13566
spec 755 1 1737
spec 754 132 13568
mp 13444 13569 1737
mp 9173 13567 13570
mp 13523 13571 1737
mp 13559 13565 13572
mp 11492 13555 13573
mp 13528 1737 13574
intro 13575
* 10083 117
s 13577
* 13530 13578
= 13460 13579
imp 13580 89
all 13581
imp 13582 89
subst 1436 1 132 1737 10656
* 1229 1135
s 13585
* 13586 1
= 13587 5
imp 13588 89
all 13589
imp 13590 89
* 13490 11152
= 1 13524
* 11458 1
* 1 11458
= 13594 13595
spec 66 11152 1737
spec 13596 13490 13597
refl 13491
law 13599
subst 13593 13491 13592 13598 13600
* 8980 1
= 13602 13446
imp 13603 89
all 13604
imp 13605 89
= 13587 13578
imp 13607 89
all 13608
imp 13609 89
* 13578 5
= 13587 13611
imp 13612 89
all 13613
imp 13614 89
imp 13610 13615
* 2694 1168
s 13617
* 13618 1
= 13619 17
imp 13620 89
all 13621
imp 13622 89
= 13619 69
imp 13624 89
all 13625
imp 13626 89
imp 13623 13627
all 13628
spec 752 8951 1737
spec 13629 13490 13630
spec 13616 11152 13631
* 8951 17
= 13633 13490
spec 13604 17 1737
mp 13634 13635 1737
intro 13636
mp 13606 13632 13637
subst 13591 13592 13491 13601 13638
subst 13583 132 1 13584 13639
mp 13528 1737 13640
intro 13641
mp 13523 13576 13642
intro 13643
dne 13644
subst 13489 13491 13495 13521 13645
intro 13646
gen 13647
mp 13481 13484 13648
intro 13649
mp 13471 1737 13650
intro 13651
gen 13652
mp 13368 1737 13653
intro 13654
dne 13655
mp 13455 1737 13656
intro 13657
gen 13658
mp 13371 13440 13659
intro 13660
dne 13661
mp 13364 1737 13662
intro 13663
gen 13664
mp 13282 13349 13665
intro 13666
dne 13667
intro 13668
intro 13669
gen 13670
mp 13297 13345 13671
mp 13285 13289 13672
intro 13673
intro 13674
gen 13675
gen 13676
mp 913 13278 13677
intro 13678
s 153
* 17 13680
+ 13681 5
* 117 13682
s 13683
= 13684 1
* 5 1414
* 1 13686
+ 5924 6139
+ 13687 13688
+ 51 13689
s 323
* 13691 13680
= 1 13692
= 13692 1
+ 51 6139
+ 51 5924
* 13695 13696
+ 51 4637
+ 51 5926
* 13698 13699
= 13700 1
+ 13687 6139
+ 13696 13702
* 5 12348
+ 13704 4637
+ 13699 13705
= 13706 1
+ 5924 13702
+ 51 13708
+ 5926 13705
+ 51 13710
= 13711 294
+ 13704 1
+ 5926 13713
+ 5926 1
+ 13704 13715
= 13714 13716
+ 6054 8
+ 6054 1
+ 5 13719
= 13718 13720
all 13721
spec 34 5924 1737
spec 13722 13687 13723
spec 13717 6139 13724
refl 13709
law 13726
subst 13712 13708 13689 13725 13727
+ 13699 1
+ 51 13715
= 13729 13730
spec 2206 5924 2207
spec 13731 13702 13732
subst 13707 13709 13690 13728 13733
* 51 13696
* 6139 13696
+ 13735 13736
* 51 13699
* 4637 13699
+ 13738 13739
= 13740 1
+ 13696 13736
+ 13699 13739
= 13743 13729
= 13739 1
+ 6139 13687
+ 4637 1
+ 1 4637
= 13747 13748
spec 15 6139 1737
spec 13749 13687 13750
* 6139 5924
+ 12655 13752
* 4637 51
* 4637 5926
+ 13754 13755
= 13756 1
+ 6139 13752
+ 4637 13755
= 13759 13747
= 13755 1
* 1 1414
* 5 13762
* 5 1626
* 17 13764
= 13765 1
* 64 1414
spec 12664 1414 12665
* 59 1414
* 69 1626
* 1 1626
= 13770 13771
= 70 5924
spec 66 5 1737
spec 13773 1 13774
refl 13769
law 13776
subst 13772 59 64 13775 13777
= 1 13770
spec 6091 1 6092
spec 84 1414 13780
subst 13779 13769 13763 13781 13777
subst 13766 13769 13767 13778 13782
subst 13766 13767 13687 13768 13783
* 17 5924
* 5 13785
* 117 5926
* 17 13787
= 13788 70
= 13787 1
* 5924 17
* 5926 1
* 5 448
= 13792 13793
spec 85 17 5944
spec 13794 17 13795
* 70 17
* 153 117
= 13798 1582
refl 13797
law 13800
subst 13799 70 5924 5972 13801
= 1 13798
spec 12594 1 12595
spec 6090 17 13804
subst 13803 13797 13785 13805 13801
subst 13790 13797 13791 13802 13806
subst 13790 13791 13762 13796 13807
refl 13786
law 13809
subst 13789 13785 13762 13808 13810
* 17 448
= 12682 13812
spec 6091 17 6092
spec 13813 5924 13814
subst 13761 13786 13763 13811 13815
subst 13761 13763 13687 13784 13816
refl 13758
law 13818
subst 13760 13752 13687 13817 13819
+ 1 13755
= 13756 13821
spec 53 6139 1737
refl 13753
law 13824
subst 13822 12655 6139 13823 13825
subst 13757 13758 13746 13820 13826
* 4637 294
+ 13754 12682
= 13828 13829
* 2515 8
* 2515 5
+ 13832 12588
= 13831 13833
all 13834
spec 74 6139 1737
spec 13835 51 13836
spec 13830 5924 13837
subst 13745 13753 13746 13827 13838
subst 13745 13746 13702 13751 13839
refl 13742
law 13841
subst 13744 13736 13702 13840 13842
+ 1 13739
= 13740 13844
= 13738 1
* 51 5924
+ 636 13847
* 51 5926
+ 636 13849
= 13850 1
+ 51 13847
+ 51 13849
= 13853 294
spec 56 5924 1737
refl 13852
law 13856
subst 13854 13847 5924 13855 13857
+ 1 13849
= 13850 13859
refl 13848
law 13861
subst 13860 636 51 3531 13862
subst 13851 13852 13696 13858 13863
spec 3543 5924 3549
subst 13846 13848 13696 13864 13865
refl 13737
law 13867
subst 13845 13735 13696 13866 13868
subst 13741 13742 13703 13843 13869
* 13698 1
+ 55 12682
= 13871 13872
spec 3611 6139 3612
spec 13873 13696 13874
subst 13701 13737 13703 13870 13875
subst 13701 13703 13690 13734 13876
* 13695 876
* 13698 13680
= 13879 13871
= 13680 1
+ 5924 51
+ 1 5926
= 13715 13883
spec 15 5924 1737
spec 13884 51 13885
s 5924
+ 5926 51
= 1 13888
= 13888 1
+ 5924 0
s 13891
+ 5926 0
s 13893
= 13894 198
add0 5924
law 13896
refl 13892
law 13898
subst 13895 13891 5924 13897 13899
addS 5924 0
law 13901
subst 13890 13892 13887 13900 13902
refl 13882
law 13904
subst 13889 13882 13887 13903 13905
= 13680 198
refl 876
law 13908
subst 13907 70 5924 5972 13909
subst 13881 13887 13882 13906 13910
subst 13881 13882 13696 13886 13911
refl 13878
law 13913
subst 13880 876 13696 13912 13914
* 1 13680
= 13692 13916
= 13691 1
+ 6139 51
spec 13749 51 13750
s 6139
+ 4637 51
= 1 13922
= 13922 1
+ 6139 0
s 13925
+ 4637 0
s 13927
= 13928 198
add0 6139
law 13930
refl 13926
law 13932
subst 13929 13925 6139 13931 13933
addS 6139 0
law 13935
subst 13924 13926 13921 13934 13936
refl 13919
law 13938
subst 13923 13919 13921 13937 13939
= 13691 198
refl 881
law 13942
subst 13941 69 6139 6160 13943
subst 13918 13921 13919 13940 13944
subst 13918 13919 13695 13920 13945
refl 882
law 13947
subst 13917 881 13695 13946 13948
subst 13694 13878 13697 13915 13949
subst 13694 13697 13690 13877 13950
subst 13693 882 13690 13951 13948
+ 13689 51
+ 5926 4637
+ 13704 13954
+ 13955 51
= 13956 1
+ 51 13688
+ 13687 13958
+ 13704 294
+ 51 13713
= 13960 13961
* 17 12369
+ 13963 8
+ 13963 1
+ 5 13965
= 13964 13966
all 13967
spec 34 13687 1737
spec 13968 51 13969
spec 13962 13688 13970
+ 13688 51
+ 13687 13972
+ 13954 51
+ 13704 13974
= 13975 13713
= 13974 1
+ 5924 13695
+ 5926 294
= 13979 13730
spec 13722 51 13723
spec 13980 6139 13981
+ 5924 13919
+ 5926 13922
= 13984 13715
refl 13983
law 13986
subst 13985 13919 13695 13920 13987
+ 13954 1
+ 5926 13747
= 13989 13990
+ 6054 5
+ 13992 1
= 13993 13718
all 13994
spec 23 5924 1737
spec 13995 6139 13996
spec 13991 51 13997
subst 13977 13983 13978 13988 13998
subst 13977 13978 13958 13982 13999
refl 13973
law 14001
subst 13976 13972 13958 14000 14002
+ 13955 1
+ 13704 13989
= 14004 14005
+ 13963 5
+ 14007 1
= 14008 13964
all 14009
spec 23 13687 1737
spec 14010 13688 14011
spec 14006 51 14012
subst 13957 13973 13959 14003 14013
subst 13957 13959 13690 13971 14014
s 13689
= 1 13956
+ 13689 0
s 14018
+ 13955 0
s 14020
= 14021 198
add0 13689
law 14023
refl 14019
law 14025
subst 14022 14018 13689 14024 14026
addS 13689 0
law 14028
subst 13957 14019 14016 14027 14029
refl 13953
law 14031
subst 14017 13953 14016 14030 14032
= 13684 198
= 13683 1
* 1 6139
+ 14036 5
+ 1 14037
* 17 14038
* 5 4637
+ 14040 17
+ 5 14041
* 117 14042
= 14043 1
* 17 14037
+ 70 14045
* 117 14041
+ 153 14047
= 14048 1
+ 5924 14045
+ 5926 14047
= 14051 13715
= 14047 1
* 17 14036
+ 14054 69
* 117 14040
+ 14056 323
= 14057 1
+ 13687 69
+ 13704 323
= 14060 13713
refl 14059
law 14062
subst 14061 69 6139 6160 14063
+ 1 323
= 14057 14065
= 14056 1
* 17 6139
* 1 14068
* 5 13047
= 14070 59
= 13047 1
* 6139 17
spec 13813 17 13814
* 69 17
= 13053 1582
refl 14075
law 14077
subst 14076 69 6139 6160 14078
= 1 13053
* 323 1
* 117 70
= 14081 14082
spec 12594 5 12595
spec 14083 17 14084
subst 14080 14075 14068 14085 14078
subst 14072 14075 14073 14079 14086
subst 14072 14073 13686 14074 14087
refl 14069
law 14089
subst 14071 14068 13686 14088 14090
* 5924 6139
spec 13794 6139 13795
* 70 6139
* 153 4637
= 14095 12347
refl 14094
law 14097
subst 14096 70 5924 5972 14098
= 1 14095
spec 6090 6139 13804
subst 14100 14094 14054 14101 14098
subst 14067 14094 14092 14099 14102
subst 14067 14092 14069 14093 14103
subst 14067 14069 13687 14091 14104
refl 14055
law 14106
subst 14066 14054 13687 14105 14107
subst 14058 14059 13702 14064 14108
+ 14040 1
* 117 14110
+ 14056 448
= 14111 14112
spec 12561 14036 12562
spec 14113 5 14114
subst 14053 14055 13702 14109 14115
refl 14050
law 14117
subst 14052 14045 13702 14116 14118
+ 1 14047
= 14048 14120
refl 14046
law 14122
subst 14121 70 5924 5972 14123
subst 14049 14050 13708 14119 14124
spec 12561 1 12562
spec 11754 14037 14126
subst 14044 14046 13708 14125 14127
subst 14044 13708 13689 13725 14128
= 13683 448
= 13682 1
+ 14037 1
+ 14041 5
= 14133 1
+ 14036 13
+ 14040 8
+ 5 14110
= 14136 14137
* 17 2515
+ 14139 8
+ 14139 1
+ 5 14141
= 14140 14142
all 14143
spec 34 14036 1737
spec 14144 1 14145
spec 14138 5 14146
+ 14036 8
+ 14040 18
= 14149 14110
refl 14148
law 14151
subst 14150 8 13 11945 14152
+ 14041 1
+ 14040 25
= 14154 14155
+ 14139 5
+ 14157 1
= 14158 14140
all 14159
spec 23 14036 1737
spec 14160 5 14161
spec 14156 1 14162
subst 14134 14148 14135 14153 14163
subst 14134 14135 14038 14147 14164
= 13682 13
= 13681 1
* 5 13696
* 17 13699
= 14169 1
+ 5 14036
spec 11062 14036 11063
* 5 5924
+ 672 14173
* 17 5926
+ 11741 14175
= 14176 1
+ 5 14173
+ 17 14175
= 14179 25
= 14175 1
* 64 17
spec 12664 17 12665
* 59 17
* 69 117
= 14185 1582
refl 14184
law 14187
subst 14186 59 64 13775 14188
= 1 14185
spec 84 17 13780
subst 14190 14184 14173 14191 14188
subst 14181 14184 14182 14189 14192
subst 14181 14182 14036 14183 14193
refl 14178
law 14195
subst 14180 14173 14036 14194 14196
+ 1 14175
= 14176 14198
refl 14174
law 14200
subst 14199 672 5 11764 14201
subst 14177 14178 14171 14197 14202
spec 11771 5924 11772
subst 14170 14174 14171 14203 14204
subst 14170 14171 14037 14172 14205
= 13681 70
refl 877
law 14208
subst 14207 876 13696 13912 14209
subst 14167 14168 14037 14206 14210
refl 878
law 14212
subst 14166 877 14037 14211 14213
subst 14131 14132 14038 14165 14214
refl 879
law 14216
subst 14130 878 14038 14215 14217
subst 14035 14039 13689 14129 14218
refl 880
law 14220
subst 14034 879 13689 14219 14221
subst 13685 14016 13953 14033 14222
subst 13685 13953 13690 14015 14223
subst 13685 13690 882 13952 14224
gen 14225
gen 14226
gen 14227
mp 886 13679 14228
intro 14229
* 8317 5
* 8951 1
s 14232
= 14231 14233
imp 14234 89
all 14235
imp 14236 89
imp 14237 89
all 14238
imp 14239 89
= 58 257
imp 14241 89
all 14242
spec 9776 198 1737
spec 732 1 1737
mp 732 14244 14245
= 118 132
imp 14247 89
all 14248
imp 14249 89
imp 1099 191
imp 9633 14251
spec 13330 17 13331
spec 14252 117 14253
+ 198 5
= 14255 17
spec 591 5 1737
+ 6 17
= 14258 1
+ 51 13
+ 173 5
= 1 14261
= 14261 1
+ 51 17
+ 14264 5
= 14265 1
+ 51 18
= 14267 294
refl 2204
law 14269
subst 14268 8 13 11945 14270
+ 14264 1
+ 51 25
= 14272 14273
spec 2206 5 2207
spec 14274 1 14275
subst 14266 2204 14260 14271 14276
= 14261 13
= 173 1
+ 5 51
spec 11062 51 11063
+ 17 51
= 1 14282
= 14282 1
+ 5 0
s 14285
+ 17 0
s 14287
= 14288 198
add0 5
law 14290
refl 14286
law 14292
subst 14289 14285 5 14291 14293
addS 5 0
law 14295
subst 14284 14286 6 14294 14296
refl 14280
law 14298
subst 14283 14280 6 14297 14299
subst 14279 14280 2202 14281 14300
refl 7
law 14302
subst 14278 6 2202 14301 14303
subst 14263 2203 14260 14277 14304
subst 14262 7 14260 14305 14303
+ 294 5
spec 2206 1 2207
spec 2205 5 14308
= 14258 42
= 6 1
spec 15 1 1737
spec 14 51 14312
= 1 14280
= 14280 1
s 4675
= 14286 198
add0 1
law 14318
refl 14316
law 14320
subst 14317 4675 1 14319 14321
addS 1 0
law 14323
subst 14315 14316 198 14322 14324
refl 6971
law 14326
subst 14314 6971 198 14325 14327
subst 14311 6971 294 14313 14328
refl 14255
law 14330
subst 14310 198 294 14329 14331
subst 14259 14307 14260 14309 14332
subst 14259 14260 7 14306 14333
subst 14259 7 17 1737 14334
mp 14256 14257 14335
intro 14336
mp 593 14254 14337
mp 14250 14338 1737
mp 11084 14246 14339
* 9930 5
s 13602
= 14341 14342
imp 14343 89
all 14344
imp 14345 89
imp 14346 89
all 14347
imp 14348 89
* 8317 1
* 8316 8316
* 8316 14351
s 14352
= 14350 14353
imp 14354 89
all 14355
= 294 8316
imp 14357 89
all 14358
imp 14359 89
spec 826 854 1737
= 294 369
imp 14362 89
all 14363
imp 14364 89
imp 426 14365
imp 11262 14366
spec 744 173 1737
spec 14367 257 14368
mp 11258 14369 11293
mp 9823 14370 1737
mp 14360 14361 14371
* 1028 1135
s 14373
* 14374 5
s 13587
= 14375 14376
imp 14377 89
all 14378
imp 14379 89
imp 14380 89
all 14381
imp 14382 89
* 368 17
* 368 9929
* 14384 14385
+ 14386 5
* 9930 14387
= 14388 14342
imp 14389 89
all 14390
imp 14391 89
* 366 5
* 366 8316
* 14393 14394
+ 14395 1
spec 14381 14396 1737
* 8317 14396
* 8951 14395
s 14399
= 14398 14400
spec 14390 14395 1737
= 14388 1
* 8317 14395
+ 14404 14350
* 9930 14386
+ 14406 14341
= 14407 1
+ 14404 14353
* 9929 9929
* 9929 14410
s 14411
+ 14406 14412
= 14413 1
* 982 14395
s 14415
+ 14404 14416
* 8889 14386
s 14418
+ 14406 14419
= 14420 1
+ 8317 982
* 14422 14395
s 14423
+ 9930 8889
* 14425 14386
s 14426
* 1 14386
s 14428
= 14427 14429
= 1 8980
= 8980 1
+ 366 173
* 14433 342
s 14434
+ 368 366
* 14436 988
s 14437
= 14438 1
+ 8316 982
s 14440
= 1 14425
+ 9930 1
+ 9929 1
s 14444
= 14443 14445
spec 11 8316 1737
spec 14446 982 14447
refl 14422
law 14449
subst 14442 14422 14441 14448 14450
= 14438 198
* 14436 1
+ 1035 783
= 14453 14454
+ 1028 5
* 14456 1
+ 10531 59
= 14457 14458
all 14459
spec 80 366 1737
spec 14460 173 14461
spec 14455 342 14462
refl 14435
law 14464
subst 14452 14434 14440 14463 14465
subst 14439 14441 14422 14451 14466
* 1 988
s 14468
= 8980 14469
+ 366 17
s 14471
= 1 14436
addS 366 17
law 14474
refl 14433
law 14476
subst 14473 14433 14472 14475 14477
= 1028 198
+ 368 117
= 1 14480
refl 14471
law 14482
subst 14481 14471 132 1737 14483
refl 368
law 14485
subst 14479 132 14471 14484 14486
subst 11910 14472 14433 14478 14487
refl 8951
law 14489
subst 14470 368 14433 14488 14490
subst 14432 14435 14422 14467 14491
subst 14431 8951 14422 14492 14490
refl 14424
law 14494
subst 14430 14422 8951 14493 14495
+ 14404 14415
s 14497
+ 14406 14418
s 14499
= 14500 198
= 1 14426
* 14425 1
* 9930 1
* 8889 1
+ 14504 14505
= 14503 14506
+ 14374 5
* 14508 1
* 14374 1
+ 14510 59
= 14509 14511
all 14512
spec 80 8317 1737
spec 14513 982 14514
spec 14507 14395 14515
refl 14423
law 14517
subst 14502 14423 14497 14516 14518
refl 14498
law 14520
subst 14501 14497 14423 14519 14521
addS 14404 14415
law 14523
subst 14421 14498 14424 14522 14524
subst 14421 14424 14400 14496 14525
+ 14406 198
= 14413 14527
= 1 14418
= 14418 1
* 173 14393
* 342 14394
* 14531 14532
* 988 14385
* 1 14534
= 14535 14411
* 366 14384
= 1 14537
= 14537 1
* 173 5
* 366 14540
* 366 17
* 368 14542
= 14543 1035
refl 14541
law 14545
subst 14544 14540 342 1737 14546
+ 14040 5926
+ 6139 14548
+ 5 14549
= 1 14543
= 14543 1
+ 5 6139
* 12503 14553
* 11887 12350
= 14555 1
+ 14553 14548
+ 12350 1
+ 17 13747
= 14558 14559
spec 11648 6139 11649
spec 14560 14548 14561
* 51 14553
* 117 14553
+ 14563 14564
* 51 12350
* 132 12350
+ 14566 14567
= 14568 1
+ 14553 14564
+ 12350 14567
= 14571 14558
= 14567 1
+ 5926 14040
+ 1 6054
= 13719 14575
spec 15 5926 1737
spec 14576 14040 14577
* 117 6139
+ 153 14579
* 132 4637
+ 151 14581
= 14582 1
+ 5926 14579
+ 6054 14581
= 14585 13719
= 14581 1
* 5 323
* 17 2514
= 14589 70
refl 14588
law 14591
subst 14590 323 4637 5984 14592
* 5926 17
* 6054 1
* 17 512
= 14595 14596
spec 6091 117 6092
spec 14597 17 14598
* 153 17
* 151 117
= 14601 1582
refl 14600
law 14603
subst 14602 153 5926 13088 14604
= 1 14601
* 151 1
* 132 70
= 14607 14608
spec 13063 5 13064
spec 14609 17 14610
subst 14606 14600 14579 14611 14604
subst 14587 14600 14594 14605 14612
subst 14587 14594 14588 14599 14613
subst 14587 14588 14040 14593 14614
refl 14584
law 14616
subst 14586 14579 14040 14615 14617
+ 1 14581
= 14582 14619
refl 14580
law 14621
subst 14620 153 5926 13088 14622
subst 14583 14584 14574 14618 14623
* 132 25
+ 151 512
= 14625 14626
* 257 8
+ 484 487
= 14628 14629
all 14630
spec 74 117 1737
spec 14631 5 14632
spec 14627 6139 14633
subst 14573 14580 14574 14624 14634
subst 14573 14574 14548 14578 14635
refl 14570
law 14637
subst 14572 14564 14548 14636 14638
+ 1 14567
= 14568 14640
= 14566 1
* 51 6139
+ 223 14643
+ 2972 13133
= 14645 1
+ 5 14643
+ 17 13133
= 14648 25
spec 56 6139 1737
refl 14647
law 14651
subst 14649 14643 6139 14650 14652
+ 1 13133
= 14645 14654
refl 14644
law 14656
subst 14655 223 5 13147 14657
subst 14646 14647 14553 14653 14658
spec 13154 6139 13155
subst 14642 14644 14553 14659 14660
refl 14565
law 14662
subst 14641 14563 14553 14661 14663
subst 14569 14570 14557 14639 14664
spec 13249 14553 13250
subst 14556 14565 14557 14665 14666
subst 14556 14557 14550 14562 14667
* 12503 14540
* 11887 14542
= 14670 13247
= 14542 1
* 14264 5
* 12503 17
= 14674 1
+ 223 69
+ 2972 323
= 14677 1
+ 5 69
+ 17 323
= 14680 25
refl 14679
law 14682
subst 14681 69 6139 6160 14683
= 14677 14065
refl 14676
law 14686
subst 14685 223 5 13147 14687
subst 14678 14679 14553 14684 14688
= 13228 13231
spec 3611 17 3612
spec 14690 5 14691
subst 14675 14676 14553 14689 14692
= 14542 5924
= 366 1
spec 9448 51 9449
= 1 12710
= 12710 1
= 12715 198
add0 17
law 14700
refl 14288
law 14702
subst 14699 14287 17 14701 14703
addS 17 0
law 14705
subst 14698 14288 173 14704 14706
refl 14282
law 14708
subst 14697 14282 173 14707 14709
subst 14695 14282 14264 14696 14710
refl 14540
law 14712
subst 14694 173 14264 14711 14713
subst 14672 14673 14553 14693 14714
refl 14669
law 14716
subst 14671 14540 14553 14715 14717
* 1 14542
= 14543 14719
subst 14720 366 12503 12728 14546
subst 14552 14669 14554 14718 14721
subst 14552 14554 14550 14668 14722
subst 14551 14541 14550 14723 14546
+ 5 5926
* 14264 14725
+ 17 6054
* 12503 14727
= 14728 1
+ 6139 14040
+ 14725 14730
+ 4637 14139
+ 14727 14732
= 14733 1
+ 5926 14730
+ 5 14735
+ 6054 14732
+ 17 14737
= 14738 25
= 14737 1
+ 6139 14574
+ 6054 14139
+ 4637 14742
= 14743 13747
refl 14741
law 14745
subst 14744 14574 14548 14578 14746
+ 6054 13747
+ 4637 13719
= 14748 14749
+ 1237 8
+ 5 6130
= 14751 14752
all 14753
spec 34 5926 1737
spec 14754 6139 14755
spec 14750 14040 14756
subst 14740 14741 14549 14747 14757
refl 14736
law 14759
subst 14739 14735 14549 14758 14760
+ 14727 1
+ 17 13719
= 14762 14763
spec 11648 5926 11649
spec 14764 14730 14765
subst 14734 14736 14550 14761 14766
* 51 14725
* 17 14725
+ 14768 14769
* 51 14727
* 117 14727
+ 14771 14772
= 14773 1
+ 14725 14769
+ 14727 14772
= 14776 14762
= 14772 1
+ 69 14175
* 117 6054
+ 323 14780
= 14781 1
+ 6139 14175
+ 4637 14780
= 14784 13747
= 14780 1
* 6139 117
spec 13813 117 13814
* 323 132
= 14789 2687
refl 14185
law 14791
subst 14790 69 6139 6160 14792
= 1 14789
spec 14083 117 14084
subst 14794 14185 14175 14795 14792
subst 14786 14185 14787 14793 14796
subst 14786 14787 14040 14788 14797
refl 14783
law 14799
subst 14785 14175 14040 14798 14800
+ 1 14780
= 14781 14802
refl 14779
law 14804
subst 14803 69 6139 6160 14805
subst 14782 14783 14730 14801 14806
* 117 25
+ 323 448
= 14808 14809
spec 12561 5 12562
spec 14810 5926 14811
subst 14778 14779 14730 14807 14812
refl 14775
law 14814
subst 14777 14769 14730 14813 14815
+ 1 14772
= 14773 14817
= 14771 1
+ 223 13849
* 51 6054
+ 2972 14821
= 14822 1
+ 5 13849
+ 17 14821
= 14825 25
spec 56 5926 1737
refl 14824
law 14828
subst 14826 13849 5926 14827 14829
+ 1 14821
= 14822 14831
refl 14820
law 14833
subst 14832 223 5 13147 14834
subst 14823 14824 14725 14830 14835
spec 13154 5926 13155
subst 14819 14820 14725 14836 14837
refl 14770
law 14839
subst 14818 14768 14725 14838 14840
subst 14774 14775 14731 14816 14841
spec 14690 14725 14691
subst 14729 14770 14731 14842 14843
subst 14729 14731 14550 14767 14844
* 14264 14393
* 12503 14384
= 14847 13228
= 14384 1
* 12503 5
* 11887 17
= 14851 1
+ 223 153
+ 2972 151
= 14854 1
+ 5 153
+ 17 151
= 14857 25
refl 14856
law 14859
subst 14858 153 5926 13088 14860
+ 1 151
= 14854 14862
refl 14853
law 14864
subst 14863 223 5 13147 14865
subst 14855 14856 14725 14861 14866
spec 13249 5 13250
subst 14852 14853 14725 14867 14868
= 14384 5924
refl 14393
law 14871
subst 14870 366 12503 12728 14872
subst 14849 14850 14725 14869 14873
refl 14846
law 14875
subst 14848 14393 14725 14874 14876
* 1 14384
= 14537 14878
refl 14531
law 14880
subst 14879 173 14264 14711 14881
subst 14539 14846 14726 14877 14882
subst 14539 14726 14550 14845 14883
subst 14539 14550 14541 14724 14884
subst 14539 14541 8316 14547 14885
subst 14538 14531 8316 14886 14881
* 9929 1
= 14888 14411
= 1 14534
= 14534 1
* 342 366
* 14892 8316
* 988 368
* 14894 9929
* 1 9929
= 14895 14896
= 5876 14468
spec 66 342 1737
spec 14898 366 14899
refl 14893
law 14901
subst 14897 14892 8316 14900 14902
= 1 14895
* 14894 1
* 988 1035
= 14905 14906
* 1135 5
* 14908 1
* 1135 59
= 14909 14910
all 14911
spec 86 342 1737
spec 14912 366 14913
spec 14907 8316 14914
subst 14904 14893 14532 14915 14902
subst 14891 14893 14351 14903 14916
refl 14532
law 14918
subst 14890 14532 14351 14917 14919
refl 14352
law 14921
subst 14889 14351 14532 14920 14922
subst 14536 8316 14531 14887 14923
* 14384 1
* 8889 14925
* 14537 5876
= 14926 14927
* 8935 59
* 1135 1
* 369 14930
= 14929 14931
all 14932
* 6262 59
* 1555 70
= 14934 14935
all 14936
all 14937
spec 833 173 1737
spec 14938 342 14939
spec 14933 14393 14940
spec 14928 14394 14941
subst 14530 14533 14352 14924 14942
refl 14415
law 14944
subst 14529 14415 14352 14943 14945
refl 14409
law 14947
subst 14528 14352 14415 14946 14948
subst 14414 14417 14400 14526 14949
+ 14406 1
= 14407 14951
refl 14405
law 14953
subst 14952 14350 14353 1737 14954
subst 14408 14409 14400 14950 14955
+ 14386 1
* 9930 14957
+ 14406 14504
= 14958 14959
* 14374 8
+ 14375 14510
= 14961 14962
all 14963
spec 74 8317 1737
spec 14964 14395 14965
spec 14960 1 14966
subst 14403 14405 14400 14956 14967
mp 14401 14402 14968
intro 14969
mp 14392 14397 14970
intro 14971
mp 14383 1737 14972
intro 14973
gen 14974
mp 14356 14372 14975
intro 14976
dne 14977
mp 14349 1737 14978
intro 14979
gen 14980
mp 14243 14340 14981
intro 14982
dne 14983
mp 14240 1737 14984
intro 14985
gen 14986
mp 571 1737 14987
intro 14988
dne 14989
intro 14990
intro 14991
intro 14992
intro 14993
gen 14994
gen 14995
gen 14996
gen 14997
mp 875 14230 14998
intro 14999
* 2514 69
= 15001 1
* 117 83
* 117 69
* 132 15004
= 15005 1
* 117 12663
* 151 153
= 1 15008
spec 14609 70 14610
refl 829
law 15011
subst 15009 829 15007 15010 15012
= 15005 512
= 15004 1
* 17 153
= 1 15016
= 15016 1
= 15016 70
refl 12663
law 15020
subst 15019 70 5924 5972 15021
subst 15018 14173 14036 14194 15022
subst 15017 12663 14036 15023 15021
* 17 64
= 14579 1
* 1 69
= 14588 59
refl 15027
law 15029
subst 15028 69 6139 6160 15030
* 5924 5
spec 13794 5 13795
* 70 5
= 14600 5924
refl 15034
law 15036
subst 15035 70 5924 5972 15037
= 1 14600
spec 6090 5 13804
subst 15039 15034 15025 15040 15037
subst 15026 15034 15032 15038 15041
subst 15026 15032 15027 15033 15042
subst 15026 15027 14036 15031 15043
= 15004 448
refl 83
law 15046
subst 15045 59 64 13775 15047
subst 15015 15025 14036 15044 15048
subst 15015 14036 12663 15024 15049
refl 15003
law 15051
subst 15014 83 12663 15050 15052
subst 15006 15007 829 15013 15053
spec 13062 59 13065
subst 15002 15003 829 15054 15055
gen 15056
gen 15057
gen 15058
gen 15059
mp 834 15000 15060
intro 15061
spec 817 1 1737
mp 426 15063 1737
* 173 1
* 17 1414
s 15066
= 15065 15067
imp 15068 89
all 15069
imp 15070 89
s 59
* 6 15072
= 15073 821
spec 15069 15072 1737
s 64
* 198 15076
* 1 1
* 1 15078
s 15079
= 15077 15080
subst 1434 5 198 1737 2833
* 6 5
s 15083
* 8566 15084
= 15085 1
+ 15078 15079
+ 15078 15087
+ 15078 15088
+ 1 15089
+ 1 15090
+ 1 15091
+ 51 15092
+ 51 15093
* 198 198
* 198 15095
s 15096
* 6 6
* 6 15098
s 15099
= 1 15100
= 15100 1
+ 15093 51
+ 819 820
+ 819 15104
+ 819 15105
+ 5 15106
+ 5 15107
+ 5 15108
+ 51 15109
+ 15110 51
= 15111 1
+ 15092 51
+ 51 15113
+ 15109 51
+ 51 15115
= 15116 294
= 15115 1
+ 51 15091
+ 1 15119
spec 13184 15091 13186
+ 15091 51
+ 1 15122
+ 15108 51
+ 5 15124
= 15125 8
= 15124 1
+ 51 15090
+ 1 15128
spec 13184 15090 13186
+ 15090 51
+ 1 15131
+ 15107 51
+ 5 15133
= 15134 8
= 15133 1
+ 51 15089
+ 1 15137
spec 13184 15089 13186
+ 15089 51
+ 1 15140
+ 15106 51
+ 5 15142
= 15143 8
= 15142 1
+ 51 15088
+ 15078 15146
+ 819 294
+ 819 1
+ 51 15149
= 15148 15150
+ 1414 8
+ 1414 1
+ 5 15153
= 15152 15154
all 15155
spec 34 15078 1737
spec 15156 51 15157
spec 15151 15088 15158
+ 15088 51
+ 15078 15160
+ 15105 51
+ 819 15162
= 15163 15149
= 15162 1
+ 51 15087
+ 15078 15166
spec 15151 15087 15158
+ 15087 51
+ 15078 15169
+ 15104 51
+ 819 15171
= 15172 15149
= 15171 1
+ 51 15079
+ 15078 15175
spec 15151 15079 15158
+ 15079 51
+ 15078 15178
+ 820 51
+ 819 15180
= 15181 15149
+ 820 1
+ 1 820
= 15183 15184
spec 15 15079 1737
spec 15185 51 15186
refl 15179
law 15188
subst 15182 15178 15175 15187 15189
+ 15104 1
+ 819 15183
= 15191 15192
+ 1414 5
+ 15194 1
= 15195 15152
all 15196
spec 23 15078 1737
spec 15197 15079 15198
spec 15193 51 15199
subst 15174 15179 15176 15190 15200
subst 15174 15176 15166 15177 15201
refl 15170
law 15203
subst 15173 15169 15166 15202 15204
+ 15105 1
+ 819 15191
= 15206 15207
spec 15197 15087 15198
spec 15208 51 15209
subst 15165 15170 15167 15205 15210
subst 15165 15167 15146 15168 15211
refl 15161
law 15213
subst 15164 15160 15146 15212 15214
+ 15106 1
+ 819 15206
= 15216 15217
spec 15197 15088 15198
spec 15218 51 15219
subst 15145 15161 15147 15215 15220
subst 15145 15147 15137 15159 15221
refl 15141
law 15223
subst 15144 15140 15137 15222 15224
+ 15107 1
+ 5 15216
= 15226 15227
spec 22 15089 4462
spec 15228 51 15229
subst 15136 15141 15138 15225 15230
subst 15136 15138 15128 15139 15231
refl 15132
law 15233
subst 15135 15131 15128 15232 15234
+ 15108 1
+ 5 15226
= 15236 15237
spec 22 15090 4462
spec 15238 51 15239
subst 15127 15132 15129 15235 15240
subst 15127 15129 15119 15130 15241
refl 15123
law 15243
subst 15126 15122 15119 15242 15244
+ 15109 1
+ 5 15236
= 15246 15247
spec 22 15091 4462
spec 15248 51 15249
subst 15118 15123 15120 15245 15250
subst 15118 15120 15093 15121 15251
refl 15114
law 15253
subst 15117 15113 15093 15252 15254
+ 15110 1
+ 51 15246
= 15256 15257
spec 2206 15092 2207
spec 15258 51 15259
subst 15112 15114 15094 15255 15260
s 15093
= 1 15111
+ 15093 0
s 15264
+ 15110 0
s 15266
= 15267 198
add0 15093
law 15269
refl 15265
law 15271
subst 15268 15264 15093 15270 15272
addS 15093 0
law 15274
subst 15112 15265 15262 15273 15275
refl 15103
law 15277
subst 15263 15103 15262 15276 15278
= 15100 198
= 15099 1
+ 1 15078
+ 1 15282
+ 51 15283
* 294 15284
+ 5 819
+ 5 15286
+ 51 15287
* 2202 15288
= 15289 1
+ 1 15088
+ 15284 15291
+ 5 15105
+ 15288 15293
= 15294 1
+ 15283 15291
+ 51 15296
+ 15287 15293
+ 51 15298
= 15299 294
= 15298 1
+ 15282 15291
+ 1 15302
+ 15286 15293
+ 5 15304
= 15305 8
= 15304 1
+ 15078 15291
+ 1 15308
+ 819 15293
+ 5 15310
= 15311 8
+ 819 8
+ 5 15149
= 15313 15314
spec 15156 1 15157
spec 15315 15088 15316
refl 15309
law 15318
subst 15312 15308 15090 15317 15319
+ 15286 1
= 15321 15314
spec 22 15078 4462
spec 15322 15291 15323
subst 15307 15309 15091 15320 15324
refl 15303
law 15326
subst 15306 15302 15091 15325 15327
+ 15287 1
+ 5 15321
= 15329 15330
spec 22 15282 4462
spec 15331 15291 15332
subst 15301 15303 15092 15328 15333
refl 15297
law 15335
subst 15300 15296 15092 15334 15336
+ 15288 1
+ 51 15329
= 15338 15339
spec 2206 15283 2207
spec 15340 15291 15341
subst 15295 15297 15093 15337 15342
* 51 15284
* 1 15284
+ 15344 15345
* 51 15288
* 5 15288
+ 15347 15348
= 15349 1
+ 15284 15345
+ 15288 15348
= 15352 15338
= 15348 1
* 1 15283
+ 52 15355
* 5 15287
+ 672 15357
= 15358 1
+ 1 15355
+ 5 15357
= 15361 8
= 15357 1
* 1 15282
+ 15078 15364
* 5 15286
+ 819 15366
= 15367 15149
* 5 8
+ 819 59
= 15369 15370
spec 73 1 11792
spec 15371 15078 15372
refl 15365
law 15374
subst 15368 15364 15087 15373 15375
spec 15371 15282 15372
subst 15363 15365 15088 15376 15377
refl 15360
law 15379
subst 15362 15355 15088 15378 15380
+ 1 15357
= 15358 15382
refl 15356
law 15384
subst 15383 52 1 11800 15385
subst 15359 15360 15291 15381 15386
spec 11807 15283 11808
subst 15354 15356 15291 15387 15388
refl 15351
law 15390
subst 15353 15345 15291 15389 15391
+ 1 15348
= 15349 15393
= 15347 1
* 51 15283
+ 636 15396
* 51 15287
+ 636 15398
= 15399 1
+ 51 15396
+ 51 15398
= 15402 294
= 15398 1
* 51 15282
+ 55 15405
* 51 15286
+ 223 15407
= 15408 1
+ 1 15405
+ 5 15407
= 15411 8
= 15407 1
* 51 15078
+ 55 15414
* 51 819
+ 223 15416
= 15417 1
+ 1 15414
+ 5 15416
= 15420 8
spec 56 15078 1737
refl 15419
law 15423
subst 15421 15414 15078 15422 15424
+ 1 15416
= 15417 15426
refl 15415
law 15428
subst 15427 55 1 4384 15429
subst 15418 15419 15282 15425 15430
spec 3546 15078 4492
subst 15413 15415 15282 15431 15432
refl 15410
law 15434
subst 15412 15405 15282 15433 15435
+ 1 15407
= 15408 15437
refl 15406
law 15439
subst 15438 55 1 4384 15440
subst 15409 15410 15283 15436 15441
spec 3546 15282 4492
subst 15404 15406 15283 15442 15443
refl 15401
law 15445
subst 15403 15396 15283 15444 15446
+ 1 15398
= 15399 15448
refl 15397
law 15450
subst 15449 636 51 3531 15451
subst 15400 15401 15284 15447 15452
spec 3543 15283 3549
subst 15395 15397 15284 15453 15454
refl 15346
law 15456
subst 15394 15344 15284 15455 15457
subst 15350 15351 15292 15392 15458
spec 3611 1 3612
spec 3610 15284 15460
subst 15290 15346 15292 15459 15461
subst 15290 15292 15093 15343 15462
* 294 15095
* 2202 15098
= 15465 3608
= 15098 1
* 294 294
* 2202 2202
= 15469 1
+ 294 15282
spec 2205 15282 14308
* 1 294
+ 3541 15473
* 51 2202
* 5 2202
+ 15475 15476
= 15477 1
+ 294 15473
+ 2202 15476
= 15480 2203
= 15476 1
+ 52 15078
+ 672 819
+ 1 819
= 15484 15485
refl 15483
law 15487
subst 15486 52 1 11800 15488
spec 11807 1 11808
subst 15482 15483 15282 15489 15490
refl 15479
law 15492
subst 15481 15473 15282 15491 15493
+ 1 15476
= 15477 15495
= 15475 1
+ 636 223
= 15498 1
+ 51 223
= 15500 294
refl 301
law 15502
subst 15501 55 1 4384 15503
= 15498 4388
refl 3542
law 15506
subst 15505 636 51 3531 15507
subst 15499 301 294 15504 15508
spec 3543 1 3549
subst 15497 3542 294 15509 15510
refl 15474
law 15512
subst 15496 3541 294 15511 15513
subst 15478 15479 15471 15494 15514
spec 3610 294 15460
subst 15470 15474 15471 15515 15516
subst 15470 15471 15284 15472 15517
* 294 198
* 2202 6
= 15520 3608
refl 15519
law 15522
subst 15521 198 294 14329 15523
* 1 6
= 15098 15525
refl 15095
law 15527
subst 15526 198 294 14329 15528
subst 15467 15519 15468 15524 15529
subst 15467 15468 15284 15518 15530
refl 15464
law 15532
subst 15466 15095 15284 15531 15533
* 1 15098
= 15099 15535
refl 15096
law 15537
subst 15536 198 294 14329 15538
subst 15281 15464 15285 15534 15539
subst 15281 15285 15093 15463 15540
refl 15097
law 15542
subst 15280 15096 15093 15541 15543
subst 15102 15262 15103 15279 15544
subst 15102 15103 15094 15261 15545
subst 15101 15097 15094 15546 15543
+ 51 15282
* 2200 15548
+ 51 2202
+ 51 15286
* 15550 15551
= 15552 1
+ 1 15291
+ 51 15554
+ 15548 15555
+ 5 15293
+ 51 15557
+ 15551 15558
= 15559 1
+ 15282 15555
+ 51 15561
+ 15286 15558
+ 51 15563
= 15564 294
= 15563 1
+ 15078 15555
+ 1 15567
+ 819 15558
+ 5 15569
= 15570 8
= 15569 1
+ 15078 15554
+ 51 15573
+ 819 15557
+ 51 15575
= 15576 294
= 15575 1
spec 15315 15291 15316
subst 15578 15309 15091 15320 15579
refl 15574
law 15581
subst 15577 15573 15091 15580 15582
spec 15151 15554 15158
subst 15572 15574 15119 15583 15584
refl 15568
law 15586
subst 15571 15567 15119 15585 15587
spec 15322 15555 15323
subst 15566 15568 15120 15588 15589
subst 15566 15120 15093 15121 15590
refl 15562
law 15592
subst 15565 15561 15093 15591 15593
+ 15551 1
+ 51 15321
= 15595 15596
spec 2206 15282 2207
spec 15597 15555 15598
subst 15560 15562 15094 15594 15599
* 51 15548
* 294 15548
+ 15601 15602
* 51 15551
* 2202 15551
+ 15604 15605
= 15606 1
+ 15548 15602
+ 15551 15605
= 15609 15595
= 15605 1
+ 1 15087
+ 15548 15612
+ 5 15104
+ 15551 15614
= 15615 1
+ 15282 15612
+ 51 15617
+ 15286 15614
+ 51 15619
= 15620 294
= 15619 1
+ 15078 15612
+ 1 15623
+ 819 15614
+ 5 15625
= 15626 8
spec 15315 15087 15316
refl 15624
law 15629
subst 15627 15623 15291 15628 15630
spec 15322 15612 15323
subst 15622 15624 15554 15631 15632
refl 15618
law 15634
subst 15621 15617 15554 15633 15635
spec 15597 15612 15598
subst 15616 15618 15555 15636 15637
* 1 15548
+ 15601 15639
* 5 15551
+ 15604 15641
= 15642 1
+ 15548 15639
+ 15551 15641
= 15645 15595
= 15641 1
+ 52 15364
+ 672 15366
= 15649 1
+ 1 15364
+ 5 15366
= 15652 8
refl 15651
law 15654
subst 15653 15364 15087 15373 15655
+ 1 15366
= 15649 15657
refl 15648
law 15659
subst 15658 52 1 11800 15660
subst 15650 15651 15612 15656 15661
spec 11807 15282 11808
subst 15647 15648 15612 15662 15663
refl 15644
law 15665
subst 15646 15639 15612 15664 15666
+ 1 15641
= 15642 15668
= 15604 1
+ 636 15405
+ 636 15407
= 15672 1
+ 51 15405
+ 51 15407
= 15675 294
refl 15674
law 15677
subst 15676 15405 15282 15433 15678
= 15672 15437
refl 15671
law 15681
subst 15680 636 51 3531 15682
subst 15673 15674 15548 15679 15683
spec 3543 15282 3549
subst 15670 15671 15548 15684 15685
refl 15640
law 15687
subst 15669 15601 15548 15686 15688
subst 15643 15644 15613 15667 15689
spec 3610 15548 15460
subst 15611 15640 15613 15690 15691
subst 15611 15613 15555 15638 15692
refl 15608
law 15694
subst 15610 15602 15555 15693 15695
+ 1 15605
= 15606 15697
refl 15603
law 15699
subst 15698 15601 15548 15686 15700
subst 15607 15608 15556 15696 15701
* 15550 1
+ 55 3608
= 15703 15704
spec 3611 294 3612
spec 15705 15548 15706
subst 15553 15603 15556 15702 15707
subst 15553 15556 15094 15600 15708
* 198 1
s 15710
* 2200 15711
* 15550 15084
= 15713 15703
= 15084 1
+ 15282 51
+ 15286 51
= 15717 1
+ 51 15078
+ 1 15719
spec 13184 15078 13186
+ 15078 51
+ 1 15722
+ 819 51
+ 5 15724
= 15725 8
= 15149 15485
spec 15 15078 1737
spec 15727 51 15728
refl 15723
law 15730
subst 15726 15722 15719 15729 15731
spec 15322 51 15323
subst 15718 15723 15720 15732 15733
subst 15718 15720 15548 15721 15734
s 15282
= 1 15717
+ 15282 0
s 15738
+ 15286 0
s 15740
= 15741 198
add0 15282
law 15743
refl 15739
law 15745
subst 15742 15738 15282 15744 15746
addS 15282 0
law 15748
subst 15718 15739 15736 15747 15749
refl 15716
law 15751
subst 15737 15716 15736 15750 15752
= 15084 198
= 15083 1
* 294 1
* 2202 5
= 15757 1
+ 55 15078
+ 223 819
= 15760 15485
refl 15759
law 15762
subst 15761 55 1 4384 15763
spec 3610 1 15460
subst 15758 15759 15282 15764 15765
= 15083 64
refl 15710
law 15768
subst 15767 198 294 14329 15769
subst 15755 15756 15282 15766 15770
refl 15711
law 15772
subst 15754 15710 15282 15771 15773
subst 15715 15736 15716 15753 15774
subst 15715 15716 15548 15735 15775
refl 15712
law 15777
subst 15714 15711 15548 15776 15778
* 1 15084
= 15085 15780
s 198
= 8566 1
+ 294 51
+ 2202 51
= 15785 1
+ 51 6971
+ 51 14280
= 15788 294
refl 15787
law 15790
subst 15789 6971 294 14313 15791
spec 2205 51 14308
subst 15786 15787 2200 15792 15793
s 294
= 1 15785
+ 294 0
s 15797
+ 2202 0
s 15799
= 15800 198
add0 294
law 15802
refl 15798
law 15804
subst 15801 15797 294 15803 15805
addS 294 0
law 15807
subst 15786 15798 15795 15806 15808
refl 15784
law 15810
subst 15796 15784 15795 15809 15811
= 8566 198
refl 15782
law 15814
subst 15813 198 294 14329 15815
subst 15783 15795 15784 15812 15816
subst 15783 15784 2200 15794 15817
* 15782 15711
refl 15819
law 15820
subst 15781 15782 2200 15818 15821
subst 15086 15712 15549 15779 15822
subst 15086 15549 15094 15709 15823
subst 15086 15094 15097 15547 15824
subst 15081 198 5 15082 15825
mp 15074 15075 15826
intro 15827
mp 15071 1737 15828
intro 15829
gen 15830
mp 201 15064 15831
intro 15832
dne 15833
intro 15834
gen 15835
mp 827 15062 15836
intro 15837
spec 203 1 1737
spec 4171 1 4172
mp 426 15840 1737
subst 1436 1 0 1737 10656
mp 4169 15841 15842
intro 15843
mp 197 15839 15844
intro 15845
gen 15846
mp 818 15838 15847
intro 15848
imp 805 89
all 15850
= 10323 17
imp 15852 89
all 15853
imp 15854 89
imp 15855 89
imp 1080 15856
imp 15857 89
imp 15858 89
all 15859
imp 15860 89
* 198 5
spec 795 15862 1737
spec 15861 17 15863
imp 1088 89
all 15865
imp 15866 89
spec 15865 1 1737
imp 10330 1088
* 855 1
+ 15870 5
= 15871 342
imp 15872 89
all 15873
imp 15874 89
imp 15875 89
imp 8015 15876
imp 15877 89
imp 15878 8024
all 15879
= 798 988
imp 15881 89
all 15882
imp 15883 89
imp 15884 89
imp 247 15885
imp 15886 89
= 988 249
imp 15888 89
all 15889
imp 15890 89
imp 15891 89
imp 247 15892
imp 15893 89
imp 15887 15894
all 15895
all 15896
spec 809 117 1737
spec 15897 17 15898
spec 15880 5 15899
spec 15869 1 15900
mp 805 15901 1737
mp 256 15868 15902
intro 15903
mp 15867 1737 15904
intro 15905
gen 15906
mp 15851 15864 15907
intro 15908
dne 15909
gen 15910
gen 15911
gen 15912
mp 816 15849 15913
intro 15914
mp 804 1737 10469
intro 15916
dne 15917
mp 247 1737 15918
mp 802 1737 1737
intro 15920
intro 15921
mp 804 1737 15922
intro 15923
dne 15924
spec 934 1 1737
= 257 1
= 1 10482
subst 15928 798 132 1737 10493
subst 15927 798 249 10494 15929
mp 250 15926 15930
intro 15931
mp 936 1737 15932
intro 15933
gen 15934
mp 801 15925 15935
intro 15936
dne 15937
mp 253 15919 15938
intro 15939
intro 15940
gen 15941
gen 15942
gen 15943
gen 15944
mp 810 15915 15945
intro 15946
= 784 173
imp 15948 89
all 15949
imp 15950 89
imp 15951 89
imp 782 15952
imp 15953 89
imp 15954 89
all 15955
imp 15956 89
imp 794 15957
all 15958
= 7 173
imp 15960 89
all 15961
imp 15962 89
+ 15065 5
= 15964 0
imp 15965 89
all 15966
imp 15967 89
imp 15968 89
imp 15963 15969
imp 15970 89
imp 15971 89
all 15972
imp 15973 89
ind 794
+ 58 0
= 15976 0
imp 15977 89
all 15978
imp 15979 89
imp 15980 89
imp 732 15981
imp 15982 89
spec 15972 0 1737
mp 732 1737 14245
* 198 0
+ 15986 0
= 15987 0
spec 15978 0 1737
* 6 0
+ 15990 0
= 15991 1
mul0 198
law 15993
add0 15986
law 15995
subst 15992 15986 0 15994 15996
mp 15988 15989 15997
intro 15998
mp 15980 15985 15999
intro 16000
mp 15983 15984 16001
intro 16002
mp 15974 15975 16003
+ 1035 5
= 16005 366
imp 16006 89
all 16007
imp 16008 89
imp 16009 89
imp 13353 16010
imp 16011 89
imp 16012 89
all 16013
imp 16014 89
mp 788 1737 1737
intro 16016
intro 16017
mp 790 1737 16018
intro 16019
dne 16020
+ 10531 5
= 16022 368
imp 16023 89
all 16024
imp 16025 89
imp 16026 89
imp 13444 16027
imp 16028 89
imp 16029 89
all 16030
imp 16031 89
= 6 366
imp 16033 89
= 8255 368
imp 16035 89
all 16036
imp 16037 89
+ 1035 173
= 16039 366
imp 16040 89
all 16041
imp 16042 89
imp 16043 89
imp 16038 16044
imp 16045 89
spec 16030 6 1737
imp 14279 89
= 8260 5
imp 16049 89
all 16050
imp 16051 89
imp 16048 16052
imp 3088 16053
spec 215 6 1737
spec 16054 366 16055
mp 9654 16056 1737
mp 16034 16057 1737
mp 16038 1737 16058
+ 783 6
= 16060 173
spec 16041 1 1737
+ 369 173
= 16063 1
s 784
s 10516
= 16066 198
refl 16065
law 16068
subst 16067 784 17 1737 16069
addS 783 5
law 16071
subst 16064 16065 173 16070 16072
mp 16061 16062 16073
intro 16074
mp 16043 16059 16075
intro 16076
mp 16046 16047 16077
intro 16078
mp 16032 1737 16079
intro 16080
+ 1035 0
= 16082 366
imp 16083 89
all 16084
imp 16085 89
imp 16086 89
imp 11262 16087
imp 16088 89
spec 16030 0 1737
spec 732 117 1737
mp 11262 1737 16091
* 366 198
+ 16093 0
= 16094 173
spec 16084 198 1737
+ 10960 0
= 16097 1
+ 783 366
= 10801 1
+ 64 1
+ 64 173
= 16101 16102
= 1 368
= 1 173
refl 6
law 16106
subst 16105 6 366 1737 16107
refl 366
law 16109
subst 16104 366 6 16108 16110
+ 58 6
refl 16112
law 16113
subst 16103 6 366 16111 16114
subst 16100 16060 173 16073 16115
mulS 366 1
law 16117
add0 16093
law 16119
subst 16098 16093 16099 16118 16120
subst 16098 16099 173 16116 16121
mp 16095 16096 16122
intro 16123
mp 16086 16092 16124
intro 16125
mp 16089 16090 16126
intro 16127
mp 16032 1737 16128
intro 16129
mp 16034 16081 16130
intro 16131
dne 16132
mp 16032 1737 16133
intro 16134
gen 16135
mp 787 16021 16136
intro 16137
dne 16138
intro 16139
mp 790 1737 10691
intro 16141
dne 16142
mp 782 16140 16143
mp 16015 1737 16144
intro 16145
gen 16146
mp 793 1737 16147
intro 16148
dne 16149
intro 16150
gen 16151
mp 15959 16004 16152
gen 16153
mp 796 15947 16154
intro 16155
= 8 366
imp 16157 89
all 16158
imp 16159 89
imp 16160 764
imp 426 16161
all 16162
imp 16163 768
imp 16164 89
imp 16165 89
imp 426 16166
imp 16167 89
imp 16168 89
all 16169
imp 16170 89
imp 776 16171
all 16172
imp 445 764
imp 426 16174
all 16175
imp 16176 205
imp 16177 89
imp 16178 89
imp 426 16179
imp 16180 89
imp 16181 89
all 16182
imp 16183 89
ind 776
= 59 173
imp 16186 89
all 16187
imp 16188 89
imp 445 16189
imp 426 16190
all 16191
imp 107 89
imp 16192 16193
imp 16194 89
imp 16195 89
imp 732 16196
imp 16197 89
spec 16182 198 1737
= 294 0
imp 16200 89
all 16201
imp 16202 89
spec 186 0 1737
imp 113 426
imp 737 16205
all 16206
spec 130 51 1737
spec 16207 1 16208
spec 16206 0 16209
mp 426 16210 1737
mp 445 16211 1737
mp 16203 16204 16212
intro 16213
dne 16214
intro 16215
intro 16216
gen 16217
mp 16192 1737 16218
mp 107 16219 10305
intro 16220
mp 16195 15985 16221
intro 16222
mp 16198 16199 16223
intro 16224
mp 16184 16185 16225
= 8 368
imp 16227 89
all 16228
imp 16229 89
imp 16230 764
imp 426 16231
all 16232
imp 1099 89
imp 16233 16234
imp 16235 89
imp 16236 89
imp 426 16237
imp 16238 89
imp 16239 89
all 16240
imp 16241 89
* 5 173
= 294 16243
imp 16244 89
all 16245
imp 16246 89
* 17 366
= 59 16248
imp 16249 89
all 16250
imp 16251 89
imp 16160 16252
imp 426 16253
all 16254
= 118 16243
imp 16256 89
all 16257
imp 16258 89
imp 16259 89
imp 16255 16260
imp 16261 89
imp 16262 89
imp 16247 16263
imp 16264 89
spec 16240 15525 1737
= 294 173
imp 16267 89
all 16268
imp 16269 89
spec 744 1 1737
spec 743 6 16271
mp 426 16272 1737
spec 732 5 1737
mp 16270 16273 16274
mp 16247 1737 16275
imp 16105 89
= 70 117
imp 16278 89
all 16279
imp 16280 89
= 70 153
imp 16282 89
all 16283
imp 16284 89
imp 16281 16285
spec 752 1 1737
spec 751 5 16287
spec 16286 173 16288
imp 842 890
imp 426 16290
spec 16291 1 1737
mp 426 16292 1737
spec 754 17 13568
spec 214 173 13566
mp 16160 16295 1737
mp 16277 16296 1737
mp 782 16294 16297
mp 760 16293 16298
mp 764 16289 16299
mp 16252 1737 16300
intro 16301
= 64 16243
spec 16250 5 1737
= 5924 16248
subst 1436 1 173 1737 10656
* 1 366
= 783 16307
spec 66 173 1737
spec 16308 5 16309
subst 16305 173 1 16306 16310
mp 16303 16304 16311
intro 16312
mp 16252 1737 16313
intro 16314
mp 16277 16302 16315
intro 16316
dne 16317
intro 16318
intro 16319
gen 16320
mp 16255 1737 16321
= 8 16243
imp 16323 89
all 16324
imp 16325 89
spec 9440 1 9441
spec 11203 15525 16327
mp 126 16328 1737
spec 432 1 1737
spec 431 6 16330
mp 16270 16331 16274
mp 16326 16329 16332
mp 16259 16322 16333
intro 16334
mp 16262 16276 16335
intro 16336
mp 16265 16266 16337
intro 16338
intro 16339
mp 126 1737 1737
intro 16341
intro 16342
mp 769 1737 16343
intro 16344
dne 16345
mp 126 16340 16346
intro 16347
mp 767 1737 1737
intro 16349
intro 16350
mp 769 1737 16351
intro 16352
dne 16353
mp 767 16348 16354
intro 16355
mp 770 1737 1737
intro 16357
intro 16358
mp 772 1737 16359
intro 16360
dne 16361
mp 770 16356 16362
intro 16363
mp 772 1737 9611
intro 16365
dne 16366
mp 426 16364 16367
intro 16368
mp 773 16369 1737
mp 16242 1737 16370
intro 16371
gen 16372
mp 775 1737 16373
intro 16374
dne 16375
intro 16376
gen 16377
mp 16173 16226 16378
gen 16379
mp 778 16156 16380
intro 16381
+ 14282 1
= 16383 14280
imp 16384 89
all 16385
imp 16386 89
= 12427 18
imp 16388 89
all 16389
imp 16390 89
imp 16391 11201
all 16392
spec 171 5 1737
spec 16393 1 16394
spec 169 51 16395
= 174 14280
imp 16397 89
all 16398
imp 16399 89
= 16383 173
imp 16401 89
all 16402
imp 16403 89
+ 12710 1
= 16405 366
imp 16406 89
all 16407
imp 16408 89
= 16405 5
imp 16410 89
all 16411
imp 16412 89
imp 3088 16413
imp 16409 16414
+ 11911 1
= 16416 17
imp 16417 89
all 16418
imp 16419 89
= 16416 5
imp 16421 89
all 16422
imp 16423 89
imp 113 16424
imp 16420 16425
all 16426
spec 130 14280 1737
spec 16427 6 16428
spec 16415 6971 16429
= 14280 6
imp 14284 16413
spec 115 14280 1737
spec 16432 6 16433
subst 16105 6 2202 14301 16107
subst 14284 2202 6 16435 14281
mp 16431 16434 16436
mp 16404 16430 16437
= 7 14280
imp 16439 89
all 16440
imp 16441 89
= 367 173
imp 16443 89
all 16444
imp 16445 89
imp 191 3088
imp 16446 16447
spec 3101 198 3102
spec 16448 6971 16449
mp 178 16450 1737
= 198 6971
imp 14311 191
spec 115 198 1737
spec 16453 6971 16454
subst 14314 6971 294 14313 14327
subst 14311 294 6971 16456 14329
mp 16452 16455 16457
mp 16442 16451 16458
mp 16400 16438 16459
mp 16387 16396 16460
intro 16461
gen 16462
gen 16463
mp 756 16382 16464
intro 16465
= 512 323
imp 16467 89
all 16468
imp 16469 89
* 117 64
= 16471 69
spec 16468 64 1737
* 132 6139
= 16474 1
* 448 5
* 510 17
= 16477 5924
refl 16476
law 16479
subst 16478 448 17 1737 16480
= 1 16477
spec 13063 1 13064
spec 12593 5 16483
subst 16482 16476 16471 16484 16480
subst 16475 16476 69 16481 16485
mp 16472 16473 16486
intro 16487
mp 16470 1737 16488
intro 16489
gen 16490
mp 451 1737 16491
intro 16492
dne 16493
intro 16494
gen 16495
gen 16496
gen 16497
mp 753 16466 16498
intro 16499
+ 636 1
= 16501 69
imp 16502 89
all 16503
imp 16504 89
= 294 636
imp 16506 89
all 16507
imp 16508 89
= 16501 5
imp 16510 89
all 16511
imp 16512 89
imp 16513 426
imp 16509 16514
spec 16207 636 16208
spec 16515 59 16516
= 51 636
imp 5641 426
spec 115 51 1737
spec 16519 636 16520
= 1 636
refl 636
law 16523
subst 16522 636 51 3531 16524
mp 16518 16521 16525
mp 16509 16517 16526
= 16501 153
imp 16528 89
all 16529
imp 16530 89
imp 426 16531
imp 963 16532
= 11273 510
imp 16534 89
all 16535
imp 16536 89
imp 113 16537
imp 838 16538
all 16539
spec 11288 5 11289
spec 16540 51 16541
spec 16533 1 16542
mp 737 16543 1737
mp 426 16544 1737
mp 16505 16527 16545
intro 16546
intro 16547
gen 16548
gen 16549
mp 745 16500 16550
intro 16551
imp 102 732
spec 180 0 1737
spec 16553 1 16554
mp 102 16555 13335
gen 16556
mp 733 16552 16557
intro 16558
* 221 0
+ 636 16560
= 16561 640
imp 16562 89
all 16563
imp 16564 89
spec 645 0 1737
+ 51 16560
= 16561 16567
spec 16563 0 1737
= 16561 1
= 1 16567
= 16567 1
= 16567 294
= 16560 1
= 16560 3739
refl 16560
law 16576
subst 16575 221 2169 2378 16577
subst 16574 5790 0 5792 16578
refl 16567
law 16580
subst 16573 16560 0 16579 16581
subst 16572 2365 51 2369 16582
subst 16571 16567 51 16583 16581
+ 1 16560
= 16561 16585
refl 16561
law 16587
subst 16586 636 51 3531 16588
subst 16570 16567 2365 16582 16589
subst 16570 2365 51 2369 16590
subst 16570 51 16567 16584 16591
mp 16568 16569 16592
intro 16593
mp 16565 16566 16594
intro 16595
mp 647 7615 16596
intro 16597
mp 650 7615 16598
intro 16599
mp 653 1737 16600
= 367 221
imp 16602 89
all 16603
imp 16604 89
imp 5502 3088
imp 16605 16606
spec 3101 221 3102
spec 16607 5 16608
mp 341 16609 1737
mp 3034 16610 1737
mp 3079 3080 16611
intro 16612
dne 16613
intro 16614
mp 3034 16615 5651
mp 722 1737 16616
intro 16617
+ 132 639
= 702 16619
imp 16620 89
all 16621
imp 16622 89
imp 16623 89
all 16624
imp 16625 89
imp 16626 89
imp 701 16627
imp 16628 89
imp 16629 89
imp 341 16630
imp 16631 89
imp 16632 89
all 16633
imp 16634 89
imp 16635 89
all 16636
imp 16637 89
imp 241 687
all 16639
all 16640
imp 16641 1483
imp 16642 89
imp 16643 89
imp 237 16644
imp 16645 89
imp 16646 89
all 16647
imp 16648 89
imp 16649 89
all 16650
imp 16651 89
= 702 640
imp 16653 89
all 16654
imp 16655 89
imp 16656 89
all 16657
imp 16658 89
imp 16659 89
imp 16652 16660
imp 16661 89
imp 16662 89
imp 4182 16663
imp 16664 89
imp 16665 89
all 16666
imp 16667 89
imp 701 16660
imp 16669 89
imp 16670 89
imp 341 16671
imp 16672 89
imp 16673 89
all 16674
imp 16675 89
imp 16676 89
spec 16677 0 1737
imp 16641 281
imp 16679 89
imp 16680 89
imp 237 16681
imp 16682 89
imp 16683 89
all 16684
imp 16685 89
imp 16686 89
all 16687
imp 16688 89
+ 51 637
= 16690 640
imp 16691 89
all 16692
imp 16693 89
imp 16694 89
all 16695
imp 16696 89
imp 16697 89
imp 16689 16698
imp 16699 89
imp 16700 89
imp 4182 16701
imp 16702 89
spec 16666 51 1737
spec 292 51 1737
mp 16689 1737 16705
= 16567 640
imp 16707 89
all 16708
imp 16709 89
spec 16695 0 1737
= 16567 16567
spec 16708 0 1737
mp 16712 16713 16581
intro 16714
mp 16710 16711 16715
intro 16716
mp 16697 16706 16717
intro 16718
mp 16700 7810 16719
intro 16720
mp 16703 16704 16721
intro 16722
mp 16668 16678 16723
intro 16724
subst 16638 51 5 5655 16725
mp 722 1737 16726
intro 16727
mp 3030 16618 16728
intro 16729
dne 16730
intro 16731
mp 737 16732 5715
mp 722 1737 16733
intro 16734
= 639 221
imp 16736 89
all 16737
imp 16738 89
imp 5752 5752
imp 16739 16740
imp 4209 4209
imp 16739 16742
all 16743
spec 4575 221 4576
spec 16744 48 16745
spec 16741 51 16746
* 221 51
= 16748 221
spec 16737 51 1737
= 16748 1
= 16748 52
refl 16748
law 16753
subst 16752 221 2169 2378 16754
subst 16751 5375 2169 5382 16755
subst 16751 2169 221 4667 16756
mp 16749 16750 16757
intro 16758
mp 16739 16747 16759
+ 4637 637
= 16761 640
imp 16762 89
all 16763
imp 16764 89
imp 16765 89
all 16766
imp 16767 89
mp 668 1737 1737
intro 16769
intro 16770
mp 670 1737 16771
intro 16772
dne 16773
mp 665 1737 1737
intro 16775
intro 16776
mp 667 16774 16777
intro 16778
dne 16779
subst 16768 5 0 1737 16780
mp 5727 16760 16781
mp 5727 5811 16782
mp 4190 4216 16783
mp 4182 16784 4669
mp 635 16785 4683
mp 4168 4178 16786
intro 16787
dne 16788
mp 722 1737 16789
intro 16790
mp 3028 16735 16791
intro 16792
dne 16793
intro 16794
mp 341 1737 1737
intro 16796
intro 16797
mp 670 1737 16798
intro 16799
dne 16800
mp 341 16795 16801
intro 16802
gen 16803
gen 16804
mp 725 16601 16805
intro 16806
mp 728 16559 16807
intro 16808
+ 117 5863
= 5904 16810
imp 16811 89
all 16812
imp 16813 89
imp 16814 89
all 16815
imp 16816 89
+ 257 5873
+ 132 5876
= 16818 16819
imp 16820 89
all 16821
imp 16822 89
imp 16823 89
all 16824
imp 16825 89
+ 342 14908
+ 257 14930
= 16827 16828
imp 16829 89
all 16830
imp 16831 89
imp 16832 89
all 16833
imp 16834 89
* 988 323
+ 257 16836
= 16837 16819
imp 16838 89
all 16839
imp 16840 89
spec 16833 69 1737
* 342 69
+ 132 16843
+ 117 6151
= 16844 16845
spec 16839 70 1737
= 16837 1
* 2481 5
+ 132 16849
* 988 117
* 16851 17
+ 257 16852
= 16853 1
+ 117 6150
* 16851 5
+ 132 16856
= 16857 1
* 1 2844
+ 16859 117
* 988 153
+ 132 16861
= 1 16862
= 16862 1
+ 117 16859
spec 6035 16859 6036
= 16862 133
= 16861 1
* 342 5924
* 988 5926
= 16870 1
* 1 2481
* 5 16851
= 16873 59
spec 14898 17 14899
refl 16872
law 16876
subst 16874 2481 2844 16875 16877
* 2800 17
* 1199 1
* 5 5876
= 16880 16881
spec 85 342 5944
spec 16882 17 16883
* 5863 17
* 5873 117
= 16886 1582
spec 14898 1 14899
refl 16885
law 16889
subst 16887 5863 2800 16888 16890
= 1 16886
spec 14912 1 14913
spec 5960 17 16893
subst 16892 16885 16869 16894 16890
subst 16871 16885 16879 16891 16895
subst 16871 16879 16872 16884 16896
subst 16871 16872 16859 16878 16897
= 16861 5876
refl 6151
law 16900
subst 16899 70 5924 5972 16901
subst 16868 16869 16859 16898 16902
refl 16845
law 16904
subst 16867 6151 16859 16903 16905
subst 16864 16865 16860 16866 16906
subst 16863 16845 16860 16907 16905
= 16857 133
= 16856 1
* 2854 5
= 16911 1
* 17 2800
* 117 1199
= 16914 1
* 5924 342
spec 13794 342 13795
* 70 342
* 153 988
= 16919 14468
refl 16918
law 16921
subst 16920 70 5924 5972 16922
= 1 16919
spec 6090 342 13804
subst 16924 16918 16913 16925 16922
subst 16915 16918 16916 16923 16926
subst 16915 16916 16859 16917 16927
* 117 5873
= 16929 448
refl 6086
law 16931
subst 16930 5863 2800 16888 16932
* 117 5876
= 6105 16934
spec 12594 342 12595
spec 16935 1 16936
subst 16912 6086 16913 16933 16937
subst 16912 16913 16859 16928 16938
= 16856 64
refl 6150
law 16941
subst 16940 2481 2844 16875 16942
subst 16910 6085 16859 16939 16943
refl 16855
law 16945
subst 16909 6150 16859 16944 16946
subst 16858 16865 16860 16866 16947
subst 16858 16860 16845 16908 16948
+ 132 64
= 5904 16950
= 1 16851
refl 2481
law 16953
subst 16952 2481 257 1737 16954
subst 16951 257 2481 16955 6040
subst 6032 16855 16845 16949 16956
subst 6113 497 16845 16957 1737
+ 257 5924
= 16853 16959
refl 16850
law 16961
subst 16960 2481 257 1737 16962
subst 16854 496 16845 16958 16963
* 5 2844
+ 16965 132
= 1 16853
+ 132 16965
spec 6117 16965 6118
= 16853 6115
= 16852 1
* 2844 5
* 2854 17
= 16973 1
* 17 1452
* 117 6020
= 16976 1
* 6139 342
spec 13813 342 13814
* 69 342
* 323 988
= 16981 14468
refl 16980
law 16983
subst 16982 69 6139 6160 16984
= 1 16981
spec 14083 342 14084
subst 16986 16980 16975 16987 16984
subst 16977 16980 16978 16985 16988
subst 16977 16978 16965 16979 16989
* 17 5861
* 117 2047
= 16992 448
spec 14898 5 14899
refl 16991
law 16995
subst 16993 5861 1452 16994 16996
spec 16935 5 16936
subst 16974 16991 16975 16997 16998
subst 16974 16975 16965 16990 16999
= 16852 5924
refl 16849
law 17002
subst 17001 2481 2844 16875 17003
subst 16971 16972 16965 17000 17004
subst 16970 16849 16965 17005 16962
subst 16854 16968 16966 16969 17006
subst 16967 16850 16966 17007 16962
= 16837 6115
= 16836 1
* 342 6139
* 988 4637
= 17012 1
* 5 2481
* 17 16851
= 17015 70
refl 17014
law 17017
subst 17016 2481 2844 16875 17018
* 1452 17
* 17 5876
= 6023 17021
spec 6091 342 6092
spec 17022 17 17023
* 5861 17
* 2047 117
= 17026 1582
refl 17025
law 17028
subst 17027 5861 1452 16994 17029
= 1 17026
* 2047 1
* 988 70
= 17032 17033
spec 14912 5 14913
spec 17034 17 17035
subst 17031 17025 17011 17036 17029
subst 17013 17025 17020 17030 17037
subst 17013 17020 17014 17024 17038
subst 17013 17014 16965 17019 17039
= 16836 5876
refl 16843
law 17042
subst 17041 69 6139 6160 17043
subst 17010 17011 16965 17040 17044
refl 16844
law 17046
subst 17009 16843 16965 17045 17047
subst 16848 16968 16966 16969 17048
subst 16848 16966 16850 17008 17049
subst 16848 16850 16845 16964 17050
mp 16846 16847 17051
intro 17052
mp 16841 16842 17053
intro 17054
mp 16835 1737 17055
intro 17056
gen 17057
mp 500 1737 17058
intro 17059
dne 17060
mp 16826 1737 17061
intro 17062
gen 17063
mp 503 1737 17064
intro 17065
dne 17066
mp 16817 1737 17067
intro 17068
gen 17069
mp 624 1737 17070
intro 17071
dne 17072
intro 17073
intro 17074
gen 17075
gen 17076
gen 17077
gen 17078
mp 631 16809 17079
intro 17080
+ 257 5861
= 17082 16810
imp 17083 89
all 17084
imp 17085 89
imp 17086 89
all 17087
imp 17088 89
+ 342 5873
= 17090 16819
imp 17091 89
all 17092
imp 17093 89
imp 17094 89
all 17095
imp 17096 89
+ 988 14908
= 17098 16828
imp 17099 89
all 17100
imp 17101 89
imp 17102 89
all 17103
imp 17104 89
* 1168 5
+ 1135 17106
* 1168 1
+ 342 17108
= 17107 17109
imp 17110 89
all 17111
imp 17112 89
imp 17113 89
all 17114
imp 17115 89
* 1135 138
+ 988 17117
= 17118 16828
imp 17119 89
all 17120
imp 17121 89
spec 17114 140 1737
* 988 140
+ 342 17124
* 988 25
+ 132 17126
= 17125 17127
spec 17120 25 1737
= 17118 1
+ 342 16851
+ 17131 5873
* 1135 132
+ 988 17133
* 1135 17
+ 17134 17135
= 17136 1
+ 257 2047
+ 17138 5873
* 1135 117
+ 342 17140
+ 17141 17135
= 17142 1
+ 16818 2047
+ 342 17135
+ 17145 17140
= 17146 1
+ 16819 2047
+ 257 14908
+ 17149 17140
= 17150 1
+ 6020 132
+ 14468 17152
* 1135 140
+ 257 17154
= 1 17155
= 17155 1
+ 14468 6020
+ 132 17158
* 117 1135
+ 1536 17160
+ 257 17161
= 17162 1
+ 132 6020
+ 14468 17164
+ 257 17160
+ 1536 17166
+ 1536 1
= 17167 17168
spec 6117 6020 6118
refl 17165
law 17171
subst 17169 17164 17152 17170 17172
+ 257 17168
+ 1536 6115
= 17174 17175
+ 342 8
+ 5 9177
= 17177 17178
all 17179
spec 34 132 1737
spec 17180 14468 17181
spec 17176 6020 17182
subst 17163 17165 17153 17173 17183
= 17155 6115
= 17154 1
* 988 42
* 1135 576
= 17188 1
+ 5876 2047
+ 14908 17140
= 17191 1
+ 14468 2047
+ 1536 17140
= 17194 17168
= 14930 8297
spec 66 988 1737
spec 17196 17 17197
refl 17193
law 17199
subst 17195 2047 6020 17198 17200
+ 1 17140
= 17191 17202
spec 17196 1 17197
refl 17190
law 17205
subst 17203 5876 14468 17204 17206
subst 17192 17193 17158 17201 17207
* 1135 8
+ 14908 14930
= 17209 17210
* 1168 8
+ 17106 17108
= 17212 17213
all 17214
spec 74 988 1737
spec 17215 1 17216
spec 17211 17 17217
subst 17189 17190 17158 17208 17218
= 17154 14930
spec 9448 1 9449
refl 17126
law 17222
subst 17220 25 42 17221 17223
subst 17186 17187 17158 17219 17224
refl 17127
law 17226
subst 17185 17126 17158 17225 17227
subst 17157 17159 17153 17184 17228
subst 17156 17127 17153 17229 17227
+ 14468 132
+ 17231 6020
+ 1536 257
+ 17233 17160
= 17234 1
+ 17233 1
= 17236 17175
* 17 1168
+ 17238 5
+ 17239 1
+ 17238 8
= 17240 17241
all 17242
spec 23 14468 1737
spec 17243 132 17244
spec 17237 6020 17245
subst 17235 17165 17153 17173 17246
+ 17231 2047
+ 17233 17140
= 17249 17236
refl 17248
law 17251
subst 17250 2047 6020 17198 17252
= 17150 17202
= 17149 1
+ 132 14468
spec 6117 14468 6118
= 17149 6115
refl 16819
law 17259
subst 17258 5876 14468 17204 17260
subst 17255 17256 17231 17257 17261
refl 17148
law 17263
subst 17254 16819 17231 17262 17264
subst 17151 17248 17232 17253 17265
subst 17151 17232 17153 17247 17266
subst 17151 17153 17127 17230 17267
= 17146 17202
refl 17144
law 17270
subst 17269 16818 16819 1737 17271
subst 17147 17148 17127 17268 17272
+ 6020 257
+ 1199 17274
= 1 17146
+ 1199 257
+ 17277 6020
* 17 1135
+ 17279 342
+ 17280 17160
= 17281 1
+ 257 6020
+ 1199 17283
+ 342 17160
+ 17279 17285
+ 17279 1
= 17286 17287
spec 11849 6020 11850
refl 17284
law 17290
subst 17288 17283 17274 17289 17291
+ 17280 1
+ 17279 9177
= 17293 17294
* 117 1168
+ 17296 5
+ 17297 1
+ 17296 8
= 17298 17299
all 17300
spec 23 1199 1737
spec 17301 257 17302
spec 17295 6020 17303
subst 17282 17284 17275 17292 17304
+ 17277 2047
+ 17280 17140
= 17307 17293
refl 17306
law 17309
subst 17308 2047 6020 17198 17310
= 17145 1
+ 257 1199
spec 11849 1199 11850
= 17145 9177
spec 17196 5 17197
refl 16818
law 17317
subst 17315 5873 1199 17316 17318
subst 17312 17313 17277 17314 17319
subst 17269 16818 17277 17320 17271
subst 17147 17306 17278 17311 17321
subst 17147 17278 17275 17305 17322
subst 17276 17144 17275 17323 17271
+ 17274 1199
+ 17160 342
+ 17326 17279
= 17327 1
+ 6020 17277
+ 17160 17287
+ 17160 1
+ 17279 17331
= 17330 17332
* 132 1168
+ 17334 8
+ 17334 1
+ 5 17336
= 17335 17337
all 17338
spec 34 6020 1737
spec 17339 1199 17340
spec 17333 257 17341
+ 6020 17313
+ 342 17279
+ 17160 17344
= 17345 17331
refl 17343
law 17347
subst 17346 17313 17277 17314 17348
+ 17326 1
+ 17160 9177
= 17350 17351
+ 17334 5
+ 17353 1
= 17354 17335
all 17355
spec 23 6020 1737
spec 17356 257 17357
spec 17352 1199 17358
subst 17328 17343 17329 17349 17359
subst 17328 17329 17275 17342 17360
+ 17274 5873
+ 17326 17135
= 17363 17350
refl 17362
law 17365
subst 17364 5873 1199 17316 17366
+ 1 17135
= 17142 17368
= 17141 1
= 17141 9177
refl 17138
law 17372
subst 17371 2047 6020 17198 17373
subst 17370 17283 17274 17289 17374
refl 17139
law 17376
subst 17369 17138 17274 17375 17377
subst 17143 17362 17325 17367 17378
subst 17143 17325 17275 17361 17379
subst 17143 17275 17144 17324 17380
subst 17143 17144 17127 17273 17381
= 17136 17368
refl 17132
law 17384
subst 17383 17131 17138 1737 17385
subst 17137 17139 17127 17382 17386
+ 2854 342
+ 1199 17388
= 1 17136
+ 17388 1199
+ 2882 988
+ 17392 17279
= 17393 1
+ 1199 342
+ 2854 17395
+ 2882 17287
+ 2882 1
+ 17279 17398
= 17397 17399
* 257 1168
+ 17401 8
+ 17401 1
+ 5 17403
= 17402 17404
all 17405
spec 34 2854 1737
spec 17406 1199 17407
spec 17400 342 17408
+ 342 1199
+ 2854 17410
+ 988 17279
+ 2882 17412
= 17413 17398
+ 1 988
= 6483 17415
spec 15 342 1737
spec 17416 1199 17417
refl 17411
law 17419
subst 17414 17410 17395 17418 17420
+ 17392 1
+ 2882 6483
= 17422 17423
+ 17401 5
+ 17425 1
= 17426 17402
all 17427
spec 23 2854 1737
spec 17428 342 17429
spec 17424 1199 17430
subst 17394 17411 17396 17421 17431
subst 17394 17396 17389 17409 17432
+ 17388 5873
+ 17392 17135
= 17435 17422
refl 17434
law 17437
subst 17436 5873 1199 17316 17438
= 17134 1
+ 342 2854
spec 17416 2854 17417
= 17134 6483
spec 17196 117 17197
refl 17131
law 17445
subst 17443 16851 2854 17444 17446
subst 17440 17441 17388 17442 17447
subst 17383 17131 17388 17448 17385
subst 17137 17434 17391 17439 17449
subst 17137 17391 17389 17433 17450
subst 17390 17132 17389 17451 17385
+ 1199 2854
+ 342 17453
+ 17279 2882
+ 988 17455
= 17456 1
+ 1199 17441
+ 988 2882
+ 17279 17459
= 17460 17287
refl 17458
law 17462
subst 17461 17441 17388 17442 17463
+ 988 17287
+ 17279 6483
= 17465 17466
+ 1135 8
+ 5 6492
= 17468 17469
all 17470
spec 34 342 1737
spec 17471 1199 17472
spec 17467 2854 17473
subst 17457 17458 17389 17464 17474
= 17118 6483
= 17117 1
* 988 576
* 1135 483
= 17479 1
+ 5873 16851
+ 17135 17133
= 17482 1
+ 1199 16851
+ 17279 17133
= 17485 17287
refl 17484
law 17487
subst 17486 16851 2854 17444 17488
+ 1 17133
= 17482 17490
refl 17481
law 17492
subst 17491 5873 1199 17316 17493
subst 17483 17484 17453 17489 17494
* 1135 25
+ 17135 14930
= 17496 17497
spec 17215 5 17216
spec 17498 117 17499
subst 17480 17481 17453 17495 17500
= 17117 14930
spec 6035 5 6036
refl 17124
law 17504
subst 17502 140 576 17503 17505
subst 17477 17478 17453 17501 17506
refl 17125
law 17508
subst 17476 17124 17453 17507 17509
subst 17130 17454 17389 17475 17510
subst 17130 17389 17132 17452 17511
subst 17130 17132 17127 17387 17512
mp 17128 17129 17513
intro 17514
mp 17122 17123 17515
intro 17516
mp 17116 1737 17517
intro 17518
gen 17519
mp 16822 1737 17520
intro 17521
dne 17522
mp 17105 1737 17523
intro 17524
gen 17525
mp 16825 1737 17526
intro 17527
dne 17528
mp 17097 1737 17529
intro 17530
gen 17531
mp 500 1737 17532
intro 17533
dne 17534
mp 17089 1737 17535
intro 17536
gen 17537
mp 503 1737 17538
intro 17539
dne 17540
intro 17541
intro 17542
gen 17543
gen 17544
gen 17545
gen 17546
mp 621 17081 17547
intro 17548
+ 5 132
= 367 17550
imp 17551 89
all 17552
imp 17553 89
imp 17554 126
imp 615 17555
+ 117 5861
+ 17 5863
= 17557 17558
imp 17559 89
all 17560
imp 17561 89
imp 17562 89
all 17563
imp 17564 89
+ 5 257
= 174 17566
imp 17567 89
all 17568
imp 17569 89
imp 17570 113
imp 17565 17571
all 17572
spec 584 17 1737
spec 17573 5 17574
spec 17556 1 17575
mp 520 17576 1737
= 118 576
imp 17578 89
all 17579
imp 17580 89
imp 1099 3088
imp 9067 17582
spec 3101 17 3102
spec 17583 42 17584
mp 589 17585 1737
spec 17579 1 1737
mp 11062 17587 17221
intro 17588
mp 17581 17586 17589
mp 580 17577 17590
mp 113 10538 17591
= 7 486
imp 17593 89
all 17594
imp 17595 89
= 174 17550
imp 17597 89
all 17598
imp 17599 89
imp 17600 113
imp 608 17601
spec 17573 1 17574
spec 17602 5 17603
+ 17 484
+ 132 487
= 17605 17606
imp 17607 89
all 17608
imp 17609 89
imp 17610 89
all 17611
imp 17612 89
imp 615 17613
+ 17 5861
= 17615 16810
imp 17616 89
all 17617
imp 17618 89
imp 17619 89
all 17620
imp 17621 89
imp 17565 17622
all 17623
spec 532 17 1737
spec 17624 5 17625
spec 17614 1 17626
mp 520 17627 1737
mp 529 17604 17628
= 118 486
imp 17630 89
all 17631
imp 17632 89
spec 14252 11697 14253
mp 593 17634 1737
= 18 11697
spec 17631 5 1737
spec 9448 5 9449
mp 17636 17637 17638
intro 17639
mp 17633 17635 17640
mp 17596 17629 17641
mp 209 17592 17642
intro 17643
intro 17644
intro 17645
gen 17646
gen 17647
gen 17648
mp 599 17549 17649
intro 17650
+ 576 1
= 17652 17
imp 17653 89
all 17654
imp 17655 89
= 367 483
imp 17657 89
all 17658
imp 17659 89
+ 483 1
= 17661 5
imp 17662 89
all 17663
imp 17664 89
imp 17665 3088
imp 17660 17666
spec 3101 42 3102
spec 17667 5 17668
mp 580 17669 1737
imp 191 17665
imp 608 17671
+ 9444 1
= 17673 5
imp 17674 89
all 17675
imp 17676 89
imp 191 17677
imp 17565 17678
all 17679
spec 567 17 1737
spec 17680 1 17681
spec 17672 5 17682
mp 529 17683 17628
imp 768 593
spec 574 5 1737
spec 17685 1 17686
mp 205 17687 1737
mp 572 17684 17688
mp 17656 17670 17689
mp 3079 3080 17690
intro 17691
dne 17692
intro 17693
intro 17694
gen 17695
gen 17696
gen 17697
mp 585 17651 17698
intro 17699
spec 214 5 13566
imp 768 760
spec 211 5 1737
spec 17702 1 17703
mp 205 17704 1737
mp 209 17701 17705
imp 8544 126
spec 115 5 1737
spec 17707 1 17708
subst 1436 1 5 1737 10656
mp 109 17709 17710
mp 113 1737 17711
intro 17712
mp 1437 17706 17713
intro 17714
gen 17715
gen 17716
mp 575 17700 17717
intro 17718
= 118 366
imp 17720 89
all 17721
imp 17722 89
imp 3088 126
imp 17723 17724
spec 11204 6 11205
spec 17725 1 17726
spec 107 5 1737
mp 10300 17727 17728
mp 191 17729 1737
+ 117 132
+ 17731 1
= 17732 17
imp 17733 89
all 17734
imp 17735 89
= 164 17
imp 17737 89
all 17738
imp 17739 89
= 17732 140
imp 17741 89
all 17742
imp 17743 89
+ 132 257
+ 17745 1
= 17746 138
imp 17747 89
all 17748
imp 17749 89
= 139 5
imp 17751 89
all 17752
imp 17753 89
= 17746 5
imp 17755 89
all 17756
imp 17757 89
imp 17754 17758
imp 17750 17759
+ 257 342
+ 17761 1
= 17762 17
imp 17763 89
all 17764
imp 17765 89
= 17762 5
imp 17767 89
all 17768
imp 17769 89
imp 113 17770
imp 17766 17771
all 17772
spec 130 486 1737
spec 17773 25 17774
spec 17760 5 17775
= 17746 9249
imp 17777 89
all 17778
imp 17779 89
imp 9169 17780
imp 11254 17781
= 6115 257
imp 17783 89
all 17784
imp 17785 89
= 9105 945
imp 17787 89
all 17788
imp 17789 89
imp 113 17790
imp 17786 17791
all 17792
= 9177 117
imp 17794 89
all 17795
imp 17796 89
+ 11534 1
= 17798 140
imp 17799 89
all 17800
imp 17801 89
imp 113 17802
imp 17797 17803
all 17804
all 17805
spec 149 17 1737
spec 17806 17 17807
spec 17793 117 17808
spec 17782 1 17809
mp 13375 17810 13438
= 512 5
imp 17812 89
all 17813
imp 17814 89
= 487 5
imp 17816 89
all 17817
imp 17818 89
imp 197 9169
imp 17819 17820
spec 440 117 1737
spec 17821 1 17822
+ 138 487
= 496 17824
imp 17825 89
all 17826
imp 17827 89
imp 17828 89
all 17829
imp 17830 89
imp 17831 17815
imp 17815 17831
imp 17833 89
imp 17832 17834
+ 9104 5863
= 17082 17836
imp 17837 89
all 17838
imp 17839 89
imp 17840 89
all 17841
imp 17842 89
imp 17843 17819
imp 17819 17843
imp 17845 89
imp 17844 17846
imp 17847 89
+ 117 5873
+ 542 5876
= 17849 17850
imp 17851 89
all 17852
imp 17853 89
imp 17854 89
all 17855
imp 17856 89
= 5863 5
imp 17858 89
all 17859
imp 17860 89
imp 17857 17861
imp 17861 17857
imp 17863 89
imp 17862 17864
imp 17865 89
all 17866
spec 557 117 1737
spec 17867 17 17868
spec 17848 1 17869
mp 17832 1737 1737
intro 17871
intro 17872
mp 17835 17870 17873
intro 17874
dne 17875
= 17082 17558
imp 17877 89
all 17878
imp 17879 89
imp 17880 89
all 17881
imp 17882 89
= 1 140
refl 25
law 17885
subst 17884 25 5 1737 17886
subst 17883 5 25 17887 1737
mp 17831 17876 17888
mp 17815 17823 17889
mp 197 17890 1737
mp 1099 17811 17891
mp 17744 17776 17892
= 140 1
imp 17894 17754
spec 115 25 1737
spec 17895 5 17896
mp 110 17897 1737
mp 17740 17893 17898
intro 17899
imp 1871 89
imp 3098 17901
spec 194 17 1737
spec 17902 5 17903
mp 13327 17904 1737
= 12714 1
= 12714 118
refl 14287
law 17908
subst 17907 0 1 15842 17909
subst 17906 25 5 1737 17910
= 1 12714
subst 17912 14287 17 14701 17909
subst 1871 14287 5 17911 17913
mp 37 17905 17914
intro 17915
mp 197 17900 17916
mp 17736 1737 17917
intro 17918
gen 17919
mp 112 17730 17920
intro 17921
dne 17922
intro 17923
intro 17924
gen 17925
gen 17926
gen 17927
mp 568 17719 17928
intro 17929
+ 0 512
= 521 17931
imp 17932 89
all 17933
imp 17934 89
imp 17935 89
all 17936
imp 17937 89
+ 0 487
= 17605 17939
imp 17940 89
all 17941
imp 17942 89
imp 17943 89
all 17944
imp 17945 89
imp 17946 17815
spec 481 17 1737
spec 17947 1 17948
+ 542 510
+ 12714 512
= 17950 17951
imp 17952 89
all 17953
imp 17954 89
imp 17955 89
all 17956
imp 17957 89
+ 486 484
+ 14287 487
= 17959 17960
imp 17961 89
all 17962
imp 17963 89
imp 17964 89
all 17965
imp 17966 89
= 600 17939
imp 17968 89
all 17969
imp 17970 89
imp 17971 89
all 17972
imp 17973 89
imp 17967 17974
+ 483 5861
+ 486 5863
= 17976 17977
imp 17978 89
all 17979
imp 17980 89
imp 17981 89
all 17982
imp 17983 89
imp 17984 16817
all 17985
+ 483 5873
+ 486 5876
= 17987 17988
imp 17989 89
all 17990
imp 17991 89
imp 17992 89
all 17993
imp 17994 89
+ 132 5873
+ 117 5876
= 17996 17997
imp 17998 89
all 17999
imp 18000 89
imp 18001 89
all 18002
imp 18003 89
imp 17995 18004
all 18005
all 18006
spec 508 17 1737
spec 18007 1 18008
spec 17986 0 18009
spec 17975 5 18010
+ 132 117
+ 18012 484
= 18013 601
imp 18014 89
all 18015
imp 18016 89
imp 18017 89
all 18018
imp 18019 89
= 1 14287
refl 14285
law 18022
subst 18021 14285 5 14291 18023
refl 8
law 18025
spec 17614 8 17626
mp 550 18027 1737
subst 17613 8 8 18026 18028
subst 18020 5 14285 18024 18029
mp 17958 18011 18030
mp 17938 17949 18031
intro 18032
mp 551 1737 18033
= 17950 522
imp 18035 89
all 18036
imp 18037 89
imp 18038 89
all 18039
imp 18040 89
+ 18012 487
= 17605 18042
imp 18043 89
all 18044
imp 18045 89
imp 18046 89
all 18047
imp 18048 89
imp 18020 18049
spec 17624 8 17625
spec 18050 5 18051
+ 11915 487
= 17605 18053
imp 18054 89
all 18055
imp 18056 89
imp 18057 89
all 18058
imp 18059 89
imp 17974 17967
imp 16817 17984
all 18062
imp 18004 17995
all 18064
all 18065
spec 537 17 1737
spec 18066 1 18067
spec 18063 0 18068
spec 18061 5 18069
imp 17815 17946
spec 540 17 1737
spec 18071 1 18072
mp 460 18073 1737
mp 17938 18070 18074
subst 18060 8 8 18026 18075
subst 18020 14285 5 14291 18076
mp 18041 18052 18077
intro 18078
mp 552 18034 18079
intro 18080
gen 18081
gen 18082
gen 18083
mp 558 17930 18084
intro 18085
= 511 17931
imp 18087 89
all 18088
imp 18089 89
imp 18090 89
all 18091
imp 18092 89
* 117 0
+ 17 18094
= 18095 472
imp 18096 89
all 18097
imp 18098 89
spec 18091 0 1737
+ 0 70
= 6758 18101
spec 18097 1 1737
= 18095 1
= 153 1
+ 0 153
= 1 18106
= 18106 1
+ 0 5924
spec 3 5924 1737
= 18106 2
refl 18101
law 18112
subst 18111 70 5924 5972 18113
subst 18108 18109 5924 18110 18114
subst 18107 18101 5924 18115 18113
subst 18105 5924 18101 18116 5972
= 1 153
refl 70
law 18119
subst 18118 70 5 1737 18120
subst 8544 70 18101 18117 18121
= 18095 25
mul0 17
law 18124
refl 6758
law 18126
subst 18123 6757 0 18125 18127
subst 18104 14285 5 14291 18128
subst 18104 5 18101 18122 18129
mp 18102 18103 18130
intro 18131
mp 18099 18100 18132
intro 18133
mp 18093 1737 18134
intro 18135
gen 18136
mp 436 1737 18137
intro 18138
dne 18139
intro 18140
gen 18141
gen 18142
mp 541 18086 18143
intro 18144
+ 117 257
+ 18146 5861
+ 17731 5863
= 18147 18148
imp 18149 89
all 18150
imp 18151 89
imp 18152 89
all 18153
imp 18154 89
+ 132 342
+ 18156 5873
+ 17745 5876
= 18157 18158
imp 18159 89
all 18160
imp 18161 89
imp 18162 89
all 18163
imp 18164 89
+ 18146 2481
= 18166 18148
imp 18167 89
all 18168
imp 18169 89
spec 18163 5 1737
spec 18168 1 1737
= 18166 1
+ 17 496
+ 117 5900
= 18175 1
+ 17 497
+ 117 5904
= 18178 1
+ 2516 486
+ 17731 5861
= 1 18181
= 18181 1
+ 486 2516
+ 17731 1452
= 18185 1
+ 17 5991
+ 117 11618
+ 1452 118
= 18188 18189
spec 12411 2516 12412
spec 18190 117 18191
+ 17 6033
+ 117 12127
= 18194 118
refl 18193
law 18196
subst 18195 6033 5991 6037 18197
+ 117 133
= 17732 18199
spec 12429 117 12430
spec 18200 2516 18201
subst 18186 18193 18187 18198 18202
subst 18186 18187 18180 18192 18203
= 18181 17732
refl 488
law 18206
subst 18205 487 2516 5950 18207
subst 18183 18184 18180 18204 18208
subst 18182 488 18180 18209 18207
= 18178 118
refl 18177
law 18212
subst 18211 497 5991 6042 18213
subst 18179 18187 18180 18192 18214
subst 18179 18180 488 18210 18215
= 18175 118
refl 18174
law 18218
subst 18217 496 497 1737 18219
subst 18176 18177 488 18216 18220
+ 258 483
= 1 18175
+ 17 6057
+ 117 11627
+ 2844 118
= 18225 18226
spec 12411 258 12412
spec 18227 132 18228
subst 18217 496 6057 6125 18219
subst 18176 18224 18222 18229 18230
subst 18223 18174 18222 18231 18219
+ 483 258
+ 18146 2844
= 18234 1
+ 17 6114
+ 257 2844
+ 117 18237
= 18238 118
refl 18236
law 18240
subst 18239 6114 6057 6119 18241
+ 18146 1
+ 117 6115
= 18243 18244
spec 12429 132 12430
spec 18245 258 18246
subst 18235 18236 18224 18242 18247
subst 18235 18224 18222 18229 18248
= 18166 18243
refl 485
law 18251
subst 18250 484 258 6121 18252
subst 18173 18233 18222 18249 18253
subst 18173 18222 18174 18232 18254
subst 18173 18174 488 18221 18255
mp 489 18172 18256
intro 18257
mp 18170 18171 18258
intro 18259
mp 18165 1737 18260
intro 18261
gen 18262
mp 500 1737 18263
intro 18264
dne 18265
mp 18155 1737 18266
intro 18267
gen 18268
mp 503 1737 18269
intro 18270
dne 18271
intro 18272
gen 18273
gen 18274
gen 18275
gen 18276
mp 538 18145 18277
intro 18278
= 600 17606
imp 18280 89
all 18281
imp 18282 89
imp 18283 89
all 18284
imp 18285 89
+ 257 5863
= 5904 18287
imp 18288 89
all 18289
imp 18290 89
imp 18291 89
all 18292
imp 18293 89
spec 18292 1 1737
= 513 511
spec 18281 5 1737
+ 132 5929
= 1 18298
refl 511
law 18300
subst 18299 511 513 1737 18301
mp 18296 18297 18302
intro 18303
mp 18283 18295 18304
intro 18305
mp 18294 1737 18306
intro 18307
gen 18308
mp 516 1737 18309
intro 18310
dne 18311
mp 18286 1737 18312
intro 18313
gen 18314
mp 519 1737 18315
intro 18316
dne 18317
intro 18318
gen 18319
gen 18320
gen 18321
mp 533 18279 18322
intro 18323
+ 132 5863
= 17082 18325
imp 18326 89
all 18327
imp 18328 89
imp 18329 89
all 18330
imp 18331 89
+ 257 5876
= 17090 18333
imp 18334 89
all 18335
imp 18336 89
imp 18337 89
all 18338
imp 18339 89
= 5900 18325
imp 18341 89
all 18342
imp 18343 89
spec 18338 5 1737
spec 18342 1 1737
= 18174 18177
+ 1 5900
+ 1 5904
= 18348 18349
= 5900 5904
imp 18350 18351
+ 1 17131
= 18353 13
= 17131 5
imp 18354 18355
all 18356
spec 46 496 1737
spec 18357 497 18358
spec 18352 17 18359
= 1 18178
subst 18361 18177 18180 18215 18213
subst 18183 18180 18177 18362 18209
subst 18173 488 18177 18363 1737
= 1 18166
subst 18365 485 18222 18254 18252
subst 18176 18222 485 18366 18231
subst 18176 485 18177 18364 18367
mp 18347 18360 18368
mp 498 18346 18369
intro 18370
mp 18344 18345 18371
intro 18372
mp 18340 1737 18373
intro 18374
gen 18375
mp 491 1737 18376
intro 18377
dne 18378
mp 18332 1737 18379
intro 18380
gen 18381
mp 494 1737 18382
intro 18383
dne 18384
intro 18385
gen 18386
gen 18387
gen 18388
gen 18389
mp 509 18324 18390
intro 18391
+ 117 151
= 512 18393
imp 18394 89
all 18395
imp 18396 89
= 512 151
imp 18398 89
all 18399
imp 18400 89
= 487 9249
imp 18402 89
all 18403
imp 18404 89
= 487 132
imp 18406 89
all 18407
imp 18408 89
imp 18405 18409
imp 17819 18410
= 5863 18
imp 18412 89
all 18413
imp 18414 89
= 5863 17
imp 18416 89
all 18417
imp 18418 89
imp 18415 18419
imp 17861 18420
all 18421
spec 469 117 1737
spec 18422 17 18423
spec 18411 153 18424
= 153 153
spec 18399 5 1737
refl 153
law 18428
mp 18426 18427 18429
intro 18430
mp 18401 18425 18431
= 448 471
spec 18395 1 1737
= 510 1
= 1 18393
refl 471
law 18437
subst 18436 471 472 1737 18438
+ 0 510
= 1 18440
= 18440 1
+ 0 1582
spec 3 1582 1737
= 18440 2
refl 472
law 18446
subst 18445 448 1582 13237 18447
subst 18442 18443 1582 18444 18448
subst 18441 472 1582 18449 18447
subst 18435 1582 472 18450 13237
subst 18435 472 471 18439 18451
mp 18433 18434 18452
intro 18453
mp 18397 18432 18454
mp 625 1737 18455
intro 18456
gen 18457
mp 475 1737 18458
intro 18459
dne 18460
mp 452 1737 18461
intro 18462
gen 18463
mp 478 1737 18464
intro 18465
dne 18466
intro 18467
gen 18468
gen 18469
mp 482 18392 18470
intro 18471
= 448 11697
imp 18473 89
all 18474
imp 18475 89
= 512 17
imp 18477 89
all 18478
imp 18479 89
= 512 18
imp 18481 89
all 18482
imp 18483 89
imp 18484 17815
imp 18480 18485
= 487 17
imp 18487 89
all 18488
imp 18489 89
= 487 18
imp 18491 89
all 18492
imp 18493 89
imp 18494 17819
imp 18490 18495
all 18496
spec 464 17 1737
spec 18497 1 18498
spec 18486 5 18499
mp 460 18500 1737
subst 17815 8 13 11945 1737
mp 18476 18501 18502
intro 18503
intro 18504
gen 18505
gen 18506
gen 18507
mp 470 18472 18508
intro 18509
= 512 542
imp 18511 89
all 18512
= 487 117
imp 18514 89
all 18515
imp 18516 89
+ 18012 1
= 18518 132
imp 18519 89
all 18520
imp 18521 89
= 17 0
subst 1815 17 0 1737 11571
spec 92 132 1737
subst 17861 0 17 18524 18525
intro 18526
= 118 0
imp 18528 89
all 18529
imp 18530 89
spec 446 17 1737
+ 0 132
= 17732 18533
imp 18534 89
all 18535
imp 18536 89
+ 0 5
= 12427 18538
imp 18539 89
all 18540
imp 18541 89
= 133 0
imp 18543 89
all 18544
imp 18545 89
imp 18542 18546
+ 945 1
= 18548 18
imp 18549 89
all 18550
imp 18551 89
imp 18552 9437
all 18553
spec 171 17 1737
spec 18554 0 18555
spec 18547 117 18556
= 18518 18533
imp 18558 89
all 18559
imp 18560 89
= 17732 18012
imp 18562 89
all 18563
imp 18564 89
+ 257 132
= 17746 18566
imp 18567 89
all 18568
imp 18569 89
+ 18566 1
= 18571 5
imp 18572 89
all 18573
imp 18574 89
imp 18575 17758
imp 18570 18576
+ 0 117
spec 17773 542 17774
spec 18577 18578 18579
= 486 542
= 17731 1
imp 18582 17758
spec 115 486 1737
spec 18583 542 18584
= 1 18012
spec 6035 17 6036
refl 542
law 18588
subst 18586 542 486 18587 18589
mp 18581 18585 18590
mp 18565 18580 18591
= 133 18533
imp 18593 89
all 18594
imp 18595 89
= 18571 257
imp 18597 89
all 18598
imp 18599 89
imp 9169 18575
imp 18600 18601
+ 342 257
+ 18603 1
= 18604 17
imp 18605 89
all 18606
imp 18607 89
= 18604 5
imp 18609 89
all 18610
imp 18611 89
imp 113 18612
imp 18608 18613
all 18614
spec 130 542 1737
spec 18615 117 18616
spec 18602 18578 18617
mp 18522 18618 1737
= 117 18578
spec 11241 18578 11242
= 1 18533
spec 3 117 1737
refl 18578
law 18624
subst 18622 18578 117 18623 18625
mp 18620 18621 18626
mp 18596 18619 18627
mp 18561 18592 18628
mp 18537 18557 18629
mp 18531 18532 18630
mp 18523 18527 18631
intro 18632
+ 484 1
= 18634 132
imp 18635 89
all 18636
imp 18637 89
= 18518 484
imp 18639 89
all 18640
imp 18641 89
= 18571 2481
imp 18643 89
all 18644
imp 18645 89
+ 2481 1
= 18647 5
imp 18648 89
all 18649
imp 18650 89
imp 18651 18575
imp 18646 18652
spec 18615 512 18616
spec 18653 117 18654
= 542 512
= 18012 1
imp 18657 18575
spec 115 542 1737
spec 18658 512 18659
= 1 484
refl 512
law 18662
subst 18661 512 542 1737 18663
mp 18656 18660 18664
mp 18642 18655 18665
+ 5929 1
= 18667 132
imp 18668 89
all 18669
imp 18670 89
= 18634 5929
imp 18672 89
all 18673
imp 18674 89
= 18647 5931
imp 18676 89
all 18677
imp 18678 89
+ 5931 1
= 18680 5
imp 18681 89
all 18682
imp 18683 89
imp 18684 18651
imp 18679 18685
+ 16851 1
= 18687 17
imp 18688 89
all 18689
imp 18690 89
= 18687 5
imp 18692 89
all 18693
imp 18694 89
imp 113 18695
imp 18691 18696
all 18697
spec 130 512 1737
spec 18698 510 18699
spec 18686 117 18700
= 9177 342
imp 18702 89
all 18703
imp 18704 89
= 18647 5861
imp 18706 89
all 18707
imp 18708 89
imp 113 18709
imp 18705 18710
= 6483 988
imp 18712 89
all 18713
imp 18714 89
+ 2047 1
= 18716 5873
imp 18717 89
all 18718
imp 18719 89
imp 113 18720
imp 18715 18721
all 18722
= 6492 117
imp 18724 89
all 18725
imp 18726 89
+ 17135 1
= 18728 153
imp 18729 89
all 18730
imp 18731 89
imp 113 18732
imp 18727 18733
all 18734
all 18735
spec 162 132 1737
spec 18736 132 18737
spec 18723 1 18738
spec 18711 5 18739
spec 97 132 1737
mp 17786 18740 18741
mp 209 18742 17705
mp 18675 18701 18743
= 510 117
= 5929 1
imp 18746 18684
spec 115 510 1737
spec 18747 117 18748
mp 18745 18749 1737
mp 18671 18744 18750
mp 18638 18666 18751
mp 18522 18633 18752
mp 18517 1737 18753
intro 18754
= 5863 132
imp 18756 89
all 18757
imp 18758 89
spec 18757 1 1737
= 17606 18012
= 12214 6034
= 5861 132
imp 18762 18763
+ 1 2047
= 18765 13
= 2047 5
imp 18766 18767
all 18768
spec 46 487 1737
spec 18769 117 18770
spec 18764 132 18771
= 17082 1
+ 5929 487
+ 5931 5861
= 18775 1
* 257 25
* 342 140
= 18778 1
= 18778 5863
refl 18777
law 18781
subst 18780 25 5 1737 18782
subst 18779 484 18012 1737 18783
= 1 18778
* 342 118
+ 5931 5863
= 18786 18787
* 988 8
+ 5873 5876
= 18789 18790
all 18791
spec 74 257 1737
spec 18792 17 18793
spec 18788 1 18794
subst 18785 18777 18774 18795 18782
subst 18776 18777 18012 18784 18796
= 17082 12214
= 1 5931
refl 5929
law 18800
subst 18799 5929 132 1737 18801
refl 17606
law 18803
subst 18798 132 5929 18802 18804
subst 18773 18774 18012 18797 18805
mp 18761 18772 18806
mp 18514 18760 18807
intro 18808
mp 18759 1737 18809
intro 18810
gen 18811
mp 112 1737 18812
intro 18813
dne 18814
mp 18517 1737 18815
intro 18816
mp 205 18755 18817
intro 18818
dne 18819
mp 18517 1737 18820
intro 18821
gen 18822
mp 18513 1737 18823
intro 18824
dne 18825
mp 18480 1737 18826
intro 18827
gen 18828
mp 451 1737 18829
intro 18830
dne 18831
intro 18832
intro 18833
gen 18834
gen 18835
gen 18836
mp 465 18510 18837
intro 18838
spec 219 1 1737
spec 218 0 18840
mp 445 18841 1737
mp 102 18842 13335
intro 18843
gen 18844
mp 447 18839 18845
intro 18846
+ 153 1
= 18848 17
imp 18849 89
all 18850
imp 18851 89
= 118 153
imp 18853 89
all 18854
imp 18855 89
= 133 151
imp 18857 89
all 18858
imp 18859 89
= 152 5
imp 18861 89
all 18862
imp 18863 89
imp 18864 1099
imp 18860 18865
spec 9440 70 9441
spec 18866 5 18867
= 133 510
imp 18869 89
all 18870
imp 18871 89
imp 426 18872
spec 432 17 1737
spec 18873 1 18874
spec 5705 1 5706
mp 102 18876 13335
subst 196 0 1 1737 5711
mp 196 1737 18878
intro 18879
mp 4170 18877 18880
mp 426 18875 18881
mp 18856 18868 18882
imp 18105 18864
spec 115 70 1737
spec 18884 5 18885
mp 434 18886 1737
mp 18852 18883 18887
intro 18888
= 153 448
subst 18890 1 0 1737 18120
subst 18105 6757 0 18125 18891
subst 8544 70 0 18892 18121
mp 3027 1737 18893
intro 18894
mp 197 18889 18895
mp 122 1737 18896
intro 18897
gen 18898
mp 436 1737 18899
intro 18900
dne 18901
intro 18902
intro 18903
gen 18904
gen 18905
mp 441 18847 18906
intro 18907
+ 11741 1
= 18909 69
imp 18910 89
all 18911
imp 18912 89
= 25 11741
imp 18914 89
all 18915
imp 18916 89
= 118 12548
imp 18918 89
all 18919
imp 18920 89
+ 12548 1
= 18922 5
imp 18923 89
all 18924
imp 18925 89
imp 18926 126
imp 18921 18927
spec 11204 672 11205
spec 18928 59 18929
= 5 672
spec 17707 672 17708
= 1 11741
refl 672
law 18934
subst 18933 672 5 11764 18935
mp 18931 18932 18936
mp 18917 18930 18937
= 18922 153
imp 18939 89
all 18940
imp 18941 89
imp 426 18942
imp 13375 18943
= 152 510
imp 18945 89
all 18946
imp 18947 89
imp 113 18948
imp 11254 18949
all 18950
= 6115 117
imp 18952 89
all 18953
imp 18954 89
= 18667 153
imp 18956 89
all 18957
imp 18958 89
imp 113 18959
imp 18955 18960
all 18961
all 18962
spec 162 5 1737
spec 18963 5 18964
spec 18951 51 18965
spec 18944 1 18966
mp 9646 18967 9648
mp 426 18968 1737
mp 18913 18938 18969
intro 18970
gen 18971
gen 18972
mp 433 18908 18973
intro 18974
mp 298 1737 4177
+ 299 636
= 18977 301
imp 18978 89
all 18979
imp 18980 89
spec 306 51 1737
* 51 0
+ 51 18983
= 18977 18984
spec 18979 0 1737
= 18977 1
= 1 18984
= 18984 1
= 18984 294
mul0 51
law 18991
refl 18984
law 18993
subst 18990 18983 0 18992 18994
subst 18989 2365 51 2369 18995
subst 18988 18984 51 18996 18994
+ 0 51
spec 3 51 1737
+ 0 636
= 19000 2
refl 19000
law 19002
subst 19001 636 51 3531 19003
= 18977 3535
mul0 0
law 19006
refl 18977
law 19008
subst 19005 299 0 19007 19009
subst 18987 19000 18998 19004 19010
subst 18987 18998 51 18999 19011
subst 18987 51 18984 18997 19012
mp 18985 18986 19013
intro 19014
mp 18981 18982 19015
intro 19016
mp 308 18976 19017
intro 19018
mp 311 18976 19019
intro 19020
mp 314 1737 19021
= 367 51
imp 19023 89
all 19024
imp 19025 89
imp 426 3088
imp 19026 19027
spec 3101 51 3102
spec 19028 5 19029
mp 318 19030 1737
mp 737 19031 1737
mp 3079 3080 19032
intro 19033
dne 19034
intro 19035
mp 737 19036 5715
mp 416 1737 19037
intro 19038
+ 132 55
= 396 19040
imp 19041 89
all 19042
imp 19043 89
imp 19044 89
all 19045
imp 19046 89
imp 19047 89
imp 395 19048
imp 19049 89
imp 19050 89
imp 341 19051
imp 19052 89
imp 19053 89
all 19054
imp 19055 89
imp 19056 89
all 19057
imp 19058 89
subst 1434 5 0 1737 2833
imp 241 362
all 19061
all 19062
imp 19063 1483
imp 19064 89
imp 19065 89
imp 237 19066
imp 19067 89
imp 19068 89
all 19069
imp 19070 89
imp 19071 89
all 19072
imp 19073 89
+ 0 55
= 396 19075
imp 19076 89
all 19077
imp 19078 89
imp 19079 89
all 19080
imp 19081 89
imp 19082 89
imp 19074 19083
imp 19084 89
imp 19085 89
imp 4182 19086
imp 19087 89
imp 19088 89
all 19089
imp 19090 89
imp 395 19083
imp 19092 89
imp 19093 89
imp 341 19094
imp 19095 89
imp 19096 89
all 19097
imp 19098 89
imp 19099 89
spec 19100 0 1737
imp 19063 281
imp 19102 89
imp 19103 89
imp 237 19104
imp 19105 89
imp 19106 89
all 19107
imp 19108 89
imp 19109 89
all 19110
imp 19111 89
= 15500 19075
imp 19113 89
all 19114
imp 19115 89
imp 19116 89
all 19117
imp 19118 89
imp 19119 89
imp 19112 19120
imp 19121 89
imp 19122 89
imp 4182 19123
imp 19124 89
spec 19089 51 1737
spec 292 0 1737
mp 19112 1737 19127
= 18984 19075
imp 19129 89
all 19130
imp 19131 89
spec 19117 0 1737
= 18984 19000
spec 19130 51 1737
= 1 19000
= 19000 1
subst 19137 18998 51 18999 19004
subst 19136 19000 51 19138 19003
subst 18989 51 19000 19139 18996
mp 19134 19135 19140
intro 19141
mp 19132 19133 19142
intro 19143
mp 19119 19128 19144
intro 19145
mp 19122 7810 19146
intro 19147
mp 19125 19126 19148
intro 19149
mp 19091 19101 19150
intro 19151
subst 19059 0 5 19060 19152
mp 416 1737 19153
intro 19154
mp 3028 19039 19155
intro 19156
dne 19157
intro 19158
mp 318 1737 1737
intro 19160
intro 19161
mp 336 1737 19162
intro 19163
dne 19164
mp 318 19159 19165
intro 19166
gen 19167
gen 19168
mp 419 19022 19169
intro 19170
mp 422 18975 19171
intro 19172
= 51 230
imp 19174 89
all 19175
imp 19176 89
imp 19177 89
imp 228 19178
imp 19179 89
= 51 249
imp 19181 89
all 19182
imp 19183 89
imp 19184 89
imp 247 19185
imp 19186 89
s 12851
+ 19188 1
= 19189 263
imp 19190 89
all 19191
imp 19192 89
+ 268 12851
= 51 19194
imp 19195 89
all 19196
imp 19197 89
imp 19198 89
imp 19193 19199
imp 19200 89
imp 19187 19201
imp 241 19202
all 19203
all 19204
imp 19180 89
imp 19205 19206
imp 19207 89
imp 19208 89
imp 19180 19209
imp 19210 89
imp 19211 89
all 19212
imp 19213 89
spec 290 51 1737
s 636
= 222 19216
imp 19217 89
all 19218
imp 19219 89
* 1 19216
+ 19221 51
= 51 19222
imp 19223 89
all 19224
imp 19225 89
imp 19226 89
imp 19220 19227
imp 19228 89
* 173 51
s 19230
= 7 19231
imp 19232 89
all 19233
imp 19234 89
* 1 19231
+ 19236 5
= 51 19237
imp 19238 89
all 19239
imp 19240 89
imp 19241 89
imp 19235 19242
imp 19243 89
s 5926
+ 19245 1
* 261 51
s 19247
= 19246 19248
imp 19249 89
all 19250
imp 19251 89
* 1 19248
+ 19253 5926
= 51 19254
imp 19255 89
all 19256
imp 19257 89
imp 19258 89
imp 19252 19259
imp 19260 89
imp 19244 19261
imp 241 19262
all 19263
all 19264
imp 19229 89
imp 19265 19266
imp 19267 89
imp 19268 89
imp 19229 19269
imp 19270 89
spec 19212 51 1737
= 4671 19216
spec 19218 0 1737
= 1 19216
= 19216 1
= 19216 198
refl 19216
law 19278
subst 19277 636 51 3531 19279
subst 19276 221 2169 2378 19280
subst 19275 19216 2169 19281 19279
subst 4674 2169 19216 19282 4680
mp 19273 19274 19283
intro 19284
mp 19220 1737 19285
* 0 19216
+ 19287 51
= 51 19288
spec 19224 0 1737
= 1 19288
= 19288 1
= 19288 6971
= 19287 1
* 0 2169
spec 49 2169 1737
= 19287 48
refl 19287
law 19298
subst 19297 19216 2169 19281 19299
subst 19294 19295 0 19296 19300
refl 19288
law 19302
subst 19293 19287 0 19301 19303
subst 19292 18998 51 18999 19304
subst 19291 19288 51 19305 19303
mp 19289 19290 19306
intro 19307
mp 19226 19286 19308
intro 19309
mp 19229 1737 19310
mp 19265 1737 9700
mp 19229 19312 19310
intro 19313
mp 19268 19311 19314
intro 19315
mp 19271 19272 19316
intro 19317
mp 19214 19215 19318
intro 19319
gen 19320
mp 293 19173 19321
intro 19322
spec 3101 1 3102
spec 13329 5 19324
spec 8547 1 8548
mp 113 19326 1737
mp 192 19327 1737
mp 191 19325 19328
mp 209 19329 1737
mp 3079 3080 19330
intro 19331
dne 19332
intro 19333
intro 19334
gen 19335
gen 19336
mp 220 19323 19337
intro 19338
mp 197 15839 1737
= 1027 117
imp 19341 89
all 19342
imp 19343 89
spec 19342 1 1737
+ 368 5
= 19346 1
= 1 138
refl 140
law 19349
subst 19348 140 17 1737 19350
subst 1815 17 140 19351 11571
= 19346 133
+ 51 9447
+ 117 198
+ 132 6
= 1 19356
= 19356 1
+ 117 294
+ 132 2202
= 19360 1
+ 51 118
+ 51 9249
= 19363 294
spec 6035 1 6036
refl 19362
law 19366
subst 19364 118 9447 19365 19367
+ 132 294
+ 51 133
= 19369 19370
spec 12139 51 12140
spec 19371 1 19372
subst 19361 19362 19354 19368 19373
= 19356 133
refl 19355
law 19376
subst 19375 198 294 14329 19377
subst 19358 19359 19354 19374 19378
subst 19357 19355 19354 19379 19377
+ 12503 1
+ 11887 5
= 19382 1
+ 11887 1
= 19384 19370
spec 2206 117 2207
spec 19385 1 19386
subst 19383 19362 19354 19368 19387
= 19346 13
refl 367
law 19390
subst 19389 366 12503 12728 19391
subst 19347 19381 19354 19388 19392
subst 19347 19354 19355 19380 19393
subst 19353 198 5 15082 19394
subst 19347 140 17 19352 19395
mp 13324 19345 19396
intro 19397
mp 19344 1737 19398
intro 19399
gen 19400
mp 201 19340 19401
intro 19402
dne 19403
mp 13327 1737 19404
intro 19405
= 117 118
subst 19407 0 1 15842 17913
subst 1871 25 5 1737 19408
mp 37 1737 19409
intro 19410
dne 19411
mp 13327 1737 19412
intro 19413
mp 197 19406 19414
intro 19415
dne 19416
mp 13327 1737 19417
intro 19418
gen 19419
mp 112 1737 19420
intro 19421
dne 19422
intro 19423
intro 19424
gen 19425
gen 19426
mp 216 19339 19427
intro 19428
imp 191 89
= 8 173
imp 19431 89
all 19432
imp 19433 89
imp 19430 19434
all 19435
imp 211 19436
all 19437
imp 102 89
imp 19439 445
all 19440
ind 211
mp 102 1737 13335
intro 19443
dne 19444
intro 19445
gen 19446
mp 19441 19442 19447
= 25 366
imp 19449 89
all 19450
imp 19451 89
spec 180 1 1737
spec 179 17 19453
imp 16234 842
spec 19455 1 1737
= 1027 6
imp 19457 89
all 19458
imp 19459 89
imp 1099 19460
spec 180 17 1737
spec 19461 1 19462
mp 126 19463 1737
subst 3098 198 5 15082 19464
mp 13327 1737 19465
intro 19466
mp 768 19456 19467
mp 760 19454 19468
subst 16230 198 5 15082 19469
mp 19452 1737 19470
intro 19471
gen 19472
mp 201 19340 19473
intro 19474
dne 19475
mp 19434 1737 19476
intro 19477
spec 102 6 1737
subst 16160 0 1 15842 19479
mp 19434 1737 19480
intro 19481
mp 197 19478 19482
intro 19483
dne 19484
intro 19485
gen 19486
intro 19487
gen 19488
mp 19438 19448 19489
mp 212 19429 19490
intro 19491
= 198 0
imp 19493 89
= 6 198
imp 19495 89
all 19496
imp 19497 89
imp 19494 19498
imp 203 19499
all 19500
= 0 0
imp 19502 89
= 0 198
imp 19504 89
all 19505
imp 19506 89
imp 19503 19507
ind 203
mp 19502 1737 5711
intro 19510
dne 19511
intro 19512
mp 19508 19509 19513
= 198 198
spec 19496 1 1737
refl 198
law 19517
mp 19515 19516 19518
intro 19519
intro 19520
intro 19521
gen 19522
mp 19501 19514 19523
mp 204 19492 19524
intro 19525
mp 191 19325 1737
spec 115 1 1737
spec 114 5 19528
subst 1434 5 1 1737 2833
mp 1436 19529 19530
mp 209 19527 19531
mp 3079 3080 19532
intro 19533
intro 19534
gen 19535
gen 19536
mp 195 19526 19537
intro 19538
nz 1
law 19540
+ 5 198
= 19542 14285
+ 1 6
= 19544 4675
= 6 0
imp 19545 19546
+ 1 173
= 19548 13
= 173 5
imp 19549 19550
all 19551
spec 46 198 1737
spec 19552 0 19553
spec 19547 5 19554
+ 17 6
= 19556 1
subst 14263 5 14285 18024 1737
+ 17 2202
= 19559 1
+ 17 294
= 19561 14273
spec 11987 51 11988
spec 19562 1 19563
subst 19560 2204 14260 14271 19564
= 19556 25
refl 19542
law 19567
subst 19566 198 294 14329 19568
subst 19557 13183 14260 19565 19569
subst 19557 14260 7 14306 19570
subst 19557 7 14285 19558 19571
mp 19543 19555 19572
mp 19493 19541 19573
mp 89 1737 19574
intro 19575
gen 19576
mp 184 1737 19577
intro 19578
dne 19579
intro 19580
gen 19581
mp 187 19539 19582
intro 19583
spec 16444 1 1737
+ 366 5
= 19586 198
subst 1434 5 25 17887 2833
= 19586 1
+ 51 42
s 25
s 140
= 1 19592
= 19592 1
+ 42 51
+ 576 51
= 19596 1
+ 1 14264
spec 13184 17 13186
+ 1 14282
+ 5 12710
= 19601 8
refl 19600
law 19603
subst 19602 14282 14264 14696 19604
= 17652 11985
spec 22 17 4462
spec 19606 51 19607
subst 19597 19600 19598 19605 19608
subst 19597 19598 19590 19599 19609
s 42
= 1 19596
+ 42 0
s 19613
+ 576 0
s 19615
= 19616 198
add0 42
law 19618
refl 19614
law 19620
subst 19617 19613 42 19619 19621
addS 42 0
law 19623
subst 19597 19614 19611 19622 19624
refl 19595
law 19626
subst 19612 19595 19611 19625 19627
= 19592 198
refl 19591
law 19630
subst 19629 25 42 17221 19631
subst 19594 19611 19595 19628 19632
subst 19594 19595 19590 19610 19633
subst 19593 19591 19590 19634 19631
+ 12503 5
= 19636 1
+ 51 140
= 19638 294
refl 14273
law 19640
subst 19639 25 42 17221 19641
= 19381 19362
spec 2206 17 2207
spec 19643 1 19644
subst 19637 14273 19590 19642 19645
= 19586 13
refl 174
law 19648
subst 19647 173 14264 14711 19649
subst 19589 14272 19590 19646 19650
subst 19589 19590 19591 19635 19651
subst 19587 25 5 19588 19652
mp 175 19585 19653
intro 19654
mp 16446 1737 19655
intro 19656
gen 19657
mp 112 1737 19658
intro 19659
dne 19660
intro 19661
gen 19662
gen 19663
mp 181 19584 19664
intro 19665
spec 135 1 1737
+ 118 5
= 19668 18
= 12427 118
= 9249 117
imp 19670 19671
= 9105 8
= 9104 5
imp 19673 19674
all 19675
spec 40 118 1737
spec 19676 17 19677
spec 19672 5 19678
+ 9249 17
= 19680 1
+ 1 576
+ 138 5
= 1 19683
= 19683 1
+ 483 5
= 19686 1
+ 5 9447
spec 32 117 12003
+ 17 9249
= 19690 25
refl 11985
law 19692
subst 19691 118 9447 19365 19693
+ 17 133
= 17661 19695
spec 11648 117 11649
spec 19696 1 19697
subst 19687 11985 19688 19694 19698
subst 19687 19688 19682 19689 19699
= 19683 13
refl 164
law 19702
subst 19701 140 576 17503 19703
subst 19685 17652 19682 19700 19704
subst 19684 164 19682 19705 19703
+ 9447 5
+ 17550 17
= 19708 1
+ 1 140
+ 5 138
= 19711 8
refl 19710
law 19713
subst 19712 140 576 17503 19714
+ 17550 1
= 19716 12148
spec 22 117 4462
spec 19717 5 19718
subst 19709 19710 19682 19715 19719
= 19680 42
refl 19668
law 19722
subst 19721 118 9447 19365 19723
subst 19681 19707 19682 19720 19724
subst 19681 19682 164 19706 19725
subst 19681 164 18 1737 19726
mp 19669 19679 19727
mp 119 19667 19728
intro 19729
mp 137 1737 19730
intro 19731
gen 19732
mp 167 1737 19733
intro 19734
dne 19735
intro 19736
gen 19737
gen 19738
gen 19739
mp 172 19666 19740
intro 19741
+ 5860 1
= 19743 151
imp 19744 89
all 19745
imp 19746 89
+ 5872 1
= 19748 5860
imp 19749 89
all 19750
imp 19751 89
+ 5926 512
+ 5860 19753
= 19754 151
spec 19750 19753 1737
+ 6054 64
+ 5872 19757
= 19758 1582
= 1 11534
refl 945
law 19761
subst 19760 945 132 1737 19762
subst 10484 132 945 19763 10486
* 11534 5
+ 6054 19765
+ 5872 19766
* 11534 1
= 19767 19768
= 1 9249
refl 118
law 19771
subst 19770 118 17 1737 19772
subst 1815 17 118 19773 11571
= 19767 1
+ 5926 1237
+ 2516 19776
+ 64 19777
* 945 118
* 11534 9249
= 1 19780
= 19780 1
* 17566 9447
+ 17 342
* 19784 17550
= 19785 1
+ 64 5926
+ 2516 1237
+ 19787 19788
+ 6139 6054
+ 1452 7948
+ 19790 19791
= 19792 1
+ 5926 19788
+ 64 19794
+ 6054 19791
+ 6139 19796
= 19797 12382
+ 6054 11618
+ 1452 13719
= 19799 19800
spec 14754 2516 14755
spec 19801 1237 19802
refl 19795
law 19804
subst 19798 19794 19777 19803 19805
+ 19790 1
+ 6139 13719
= 19807 19808
spec 12494 5926 12495
spec 19809 19788 19810
subst 19793 19795 19778 19806 19811
* 5 9447
* 257 9447
+ 19813 19814
* 17 17550
* 342 17550
+ 19816 19817
= 19818 1
+ 19787 19814
+ 19790 19817
= 19821 19807
= 19817 1
+ 487 5860
+ 5861 5872
= 19825 1
+ 2516 5860
+ 1452 5872
= 19828 11618
spec 5934 117 5935
refl 19827
law 19831
subst 19829 5860 1237 19830 19832
+ 1 5872
= 19825 19834
refl 19824
law 19836
subst 19835 487 2516 5950 19837
subst 19826 19827 19788 19833 19838
* 342 8
+ 5861 5863
= 19840 19841
spec 18792 1 18793
spec 19842 117 19843
subst 19823 19824 19788 19839 19844
refl 19820
law 19846
subst 19822 19814 19788 19845 19847
+ 1 19817
= 19818 19849
= 19816 1
+ 59 5926
+ 69 6054
= 19853 14575
refl 19852
law 19855
subst 19854 59 64 13775 19856
spec 11755 1 11756
spec 72 117 19858
subst 19851 19852 19787 19857 19859
refl 19815
law 19861
subst 19850 19813 19787 19860 19862
subst 19819 19820 19789 19848 19863
* 19784 1
+ 70 5863
= 19865 19866
* 140 1
+ 448 59
= 19868 19869
all 19870
spec 80 5 1737
spec 19871 257 19872
spec 19867 9447 19873
subst 19786 19815 19789 19864 19874
subst 19786 19789 19778 19812 19875
* 17566 118
* 19784 9249
= 19878 19865
refl 19877
law 19880
subst 19879 118 9447 19365 19881
* 1 9249
= 19780 19883
spec 11849 5 11850
refl 19779
law 19886
subst 19884 945 17566 19885 19887
subst 19782 19877 19783 19882 19888
subst 19782 19783 19778 19876 19889
subst 19781 19779 19778 19890 19887
+ 2516 5926
+ 64 19892
+ 1237 19893
+ 1452 6054
+ 6139 19895
+ 7948 19896
= 19897 1
+ 1237 19892
+ 64 19899
+ 7948 19895
+ 6139 19901
= 19902 12382
= 19901 1
+ 1237 5926
+ 2516 19905
+ 7948 6054
+ 1452 19907
= 19908 11618
+ 7948 1
+ 1 7948
= 19910 19911
spec 15 1237 1737
spec 19912 5926 19913
refl 19906
law 19915
subst 19909 19905 19776 19914 19916
+ 7948 11618
+ 1452 19910
= 19918 19919
+ 7982 8
+ 7982 1
+ 5 19922
= 19921 19923
all 19924
spec 34 1237 1737
spec 19925 2516 19926
spec 19920 5926 19927
subst 19904 19906 19777 19917 19928
refl 19900
law 19930
subst 19903 19899 19777 19929 19931
+ 7948 12382
+ 6139 19910
= 19933 19934
spec 19925 64 19926
spec 19935 19892 19936
subst 19898 19900 19778 19932 19937
* 945 1
+ 5926 19939
+ 1237 19940
+ 7948 19766
= 19942 19910
= 19766 1
+ 64 2516
+ 5926 19945
+ 6139 1452
+ 6054 19947
= 19948 1
+ 5926 2516
+ 64 19950
+ 6054 1452
+ 6139 19952
= 19953 12382
spec 14576 2516 14577
refl 19951
law 19956
subst 19954 19950 19892 19955 19957
+ 6054 12382
= 19959 19808
spec 14754 64 14755
spec 19960 2516 19961
subst 19949 19951 19893 19958 19962
= 19766 13719
= 19765 1
* 17566 1
* 19784 5
= 19967 1
+ 59 487
+ 69 5861
= 19970 1
+ 64 487
+ 6139 5861
= 19973 12382
refl 19972
law 19975
subst 19974 487 2516 5950 19976
= 19970 12214
refl 19969
law 19979
subst 19978 59 64 13775 19980
subst 19971 19972 19945 19977 19981
spec 19867 1 19873
subst 19968 19969 19945 19982 19983
= 19765 64
refl 19939
law 19986
subst 19985 945 17566 19885 19987
subst 19965 19966 19945 19984 19988
refl 19940
law 19990
subst 19964 19939 19945 19989 19991
subst 19944 19946 19893 19963 19992
refl 19941
law 19994
subst 19943 19940 19893 19993 19995
+ 1 19766
= 19767 19997
+ 5860 19940
refl 19999
law 20000
subst 19998 5860 1237 19830 20001
subst 19775 19941 19894 19996 20002
subst 19775 19894 19778 19938 20003
subst 19775 19778 19779 19891 20004
subst 19769 118 17 19774 20005
subst 19759 945 132 19764 20006
mp 19755 19756 20007
intro 20008
mp 19752 1737 20009
intro 20010
gen 20011
mp 121 1737 20012
intro 20013
dne 20014
mp 19747 1737 20015
intro 20016
gen 20017
mp 136 1737 20018
intro 20019
dne 20020
intro 20021
intro 20022
gen 20023
gen 20024
gen 20025
gen 20026
mp 163 19742 20027
intro 20028
+ 257 117
+ 20030 1
= 20031 138
imp 20032 89
all 20033
imp 20034 89
+ 342 132
+ 20036 1
= 20037 20030
imp 20038 89
all 20039
imp 20040 89
+ 20030 8
= 20042 138
spec 20039 8 1737
+ 20036 18
= 20045 9447
= 20045 17798
= 20045 1
+ 5 18146
+ 1 20049
+ 945 118
+ 11534 9249
= 1 20052
= 20052 1
+ 17566 9447
+ 19784 17550
= 20056 1
+ 1 18146
+ 5 20058
spec 32 18146 12003
+ 257 9447
+ 5 20061
+ 342 17550
+ 17 20063
= 20064 25
= 20063 1
+ 1 20030
+ 5 20036
= 20068 8
spec 11849 117 11850
refl 20067
law 20071
subst 20069 20030 18146 20070 20072
+ 988 8
+ 5 6483
= 20074 20075
all 20076
spec 34 257 1737
spec 20077 1 20078
spec 17179 117 20079
subst 20066 20067 20058 20073 20080
refl 20062
law 20082
subst 20065 20061 20058 20081 20083
+ 19784 1
+ 17 9177
= 20085 20086
spec 11648 257 11649
spec 20087 9447 20088
subst 20057 20062 20059 20084 20089
subst 20057 20059 20050 20060 20090
+ 17566 118
+ 19784 9249
= 20093 20085
refl 20092
law 20095
subst 20094 118 9447 19365 20096
+ 1 9249
= 20052 20098
refl 20051
law 20100
subst 20099 945 17566 19885 20101
subst 20054 20092 20055 20097 20102
subst 20054 20055 20050 20091 20103
subst 20053 20051 20050 20104 20101
+ 18146 13
+ 18156 11697
= 20107 1
+ 1 17566
+ 117 20109
+ 5 19784
+ 132 20111
= 20112 1
+ 117 17566
+ 1 20114
+ 132 19784
+ 5 20116
= 20117 8
+ 132 25
= 20119 19695
spec 12139 5 12140
spec 20120 257 20121
refl 20115
law 20123
subst 20118 20114 20049 20122 20124
spec 12149 17566 12150
subst 20113 20115 20050 20125 20126
+ 257 13
+ 117 20128
+ 342 11697
+ 132 20130
= 20131 133
= 20130 1
+ 1 945
+ 5 11534
= 20135 8
refl 20134
law 20137
subst 20136 945 17566 19885 20138
spec 17179 5 20079
subst 20133 20134 20109 20139 20140
refl 20129
law 20142
subst 20132 20128 20109 20141 20143
+ 18156 1
+ 132 9177
= 20145 20146
= 18548 12136
all 20148
spec 23 117 1737
spec 20149 257 20150
spec 20147 13 20151
subst 20108 20129 20110 20144 20152
subst 20108 20110 20050 20127 20153
+ 18146 8
+ 18156 18
= 20156 20145
refl 20155
law 20158
subst 20157 8 13 11945 20159
+ 1 18
= 20045 20161
refl 20042
law 20163
subst 20162 20030 18146 20070 20164
subst 20048 20155 20106 20160 20165
subst 20048 20106 20050 20154 20166
subst 20048 20050 20051 20105 20167
subst 20047 118 17 19774 20168
subst 20046 945 132 19764 20169
mp 20043 20044 20170
intro 20171
mp 20041 1737 20172
intro 20173
gen 20174
mp 121 1737 20175
intro 20176
dne 20177
mp 20035 1737 20178
intro 20179
gen 20180
mp 136 1737 20181
intro 20182
dne 20183
intro 20184
intro 20185
gen 20186
gen 20187
gen 20188
gen 20189
mp 150 20029 20190
intro 20191
= 12147 17
spec 18953 8 1737
+ 257 18
= 20195 1
= 20195 13
= 1 9104
subst 20198 9249 117 1737 9256
refl 117
law 20200
subst 13522 117 9249 20199 20201
+ 1 17550
+ 9104 5
= 1 20204
= 20204 1
+ 9444 5
= 20207 1
+ 5 6034
spec 32 132 12003
+ 17 945
= 20211 25
spec 6117 1 6118
refl 12148
law 20214
subst 20212 133 6034 20213 20215
+ 17 6115
= 17673 20217
spec 11648 132 11649
spec 20218 1 20219
subst 20208 12148 20209 20216 20220
subst 20208 20209 20203 20210 20221
= 20204 13
spec 6117 5 6118
refl 12427
law 20225
subst 20223 9249 17550 20224 20226
subst 20206 19716 20203 20222 20227
subst 20205 12427 20203 20228 20226
+ 132 13
+ 257 11697
= 20231 1
+ 5 9104
= 20233 8
refl 20098
law 20235
subst 20234 9249 17550 20224 20236
spec 17180 1 17181
spec 12138 5 20238
subst 20232 20098 20203 20237 20239
= 20195 6115
refl 12147
law 20242
subst 20241 8 13 11945 20243
subst 20196 20230 20203 20240 20244
subst 20196 20203 12427 20229 20245
subst 20197 9249 117 20202 20246
subst 20196 118 17 19774 20247
mp 20193 20194 20248
intro 20249
mp 18955 1737 20250
intro 20251
gen 20252
mp 121 1737 20253
intro 20254
dne 20255
mp 11201 1737 20256
intro 20257
gen 20258
mp 121 1737 20259
intro 20260
dne 20261
intro 20262
intro 20263
gen 20264
gen 20265
gen 20266
mp 131 20192 20267
intro 20268
= 14285 1
spec 111 0 1737
= 14287 1
subst 20272 5 1 1737 14291
mp 20270 20271 20273
intro 20274
intro 20275
gen 20276
gen 20277
mp 116 20269 20278
intro 20279
= 6971 198
spec 105 51 1737
= 1 6
subst 20283 198 294 14329 19518
subst 14315 294 198 20284 14313
mp 20281 20282 20285
intro 20286
gen 20287
mp 108 20280 20288
intro 20289
spec 100 1 1737
spec 3 1 1737
mp 3 20291 20292
intro 20293
gen 20294
mp 103 20290 20295
intro 20296
= 4675 1
spec 95 0 1737
mp 20298 20299 14319
intro 20300
gen 20301
mp 98 20297 20302
intro 20303
= 3739 0
spec 90 0 1737
mul0 1
law 20307
mp 20305 20306 20308
intro 20309
gen 20310
mp 93 20304 20311
intro 20312
* 69 198
* 5 198
* 17 20315
= 20314 20316
imp 84 20317
all 20318
* 59 0
* 5 3739
= 20320 20321
ind 84
* 69 0
= 20324 1
= 6757 70
= 1 347
refl 3739
law 20328
subst 20327 3739 0 20308 20329
refl 347
law 20331
subst 20326 0 3739 20330 20332
= 1 6757
mul0 5
law 20335
subst 20334 347 0 20336 20332
subst 4169 347 20321 20333 20337
mul0 59
law 20339
subst 20325 0 20321 20338 20340
mp 20322 20323 20341
* 323 6
= 20343 1
+ 82 69
* 323 5
+ 20346 323
= 20347 1
+ 83 69
+ 15004 323
= 20350 1
+ 59 5
* 17 20352
+ 69 17
* 117 20354
= 20355 448
* 17 6
= 1 20357
mulS 5 1
law 20359
refl 20315
law 20361
subst 20358 20315 20352 20360 20362
refl 20353
law 20364
subst 20356 20352 20315 20363 20365
= 1 20355
+ 69 1
* 117 20368
+ 15004 448
= 20369 20370
spec 12561 59 12562
spec 20371 5 20372
subst 20367 20353 20349 20373 20365
subst 20351 20353 20316 20366 20374
= 20347 14065
refl 20345
law 20377
subst 20376 82 83 1737 20378
subst 20348 20349 20316 20375 20379
mulS 69 1
law 20381
subst 20344 20345 20316 20380 20382
intro 20383
gen 20384
mp 20319 20342 20385
gen 20386
gen 20387
mp 87 20313 20388
intro 20389
* 542 5
= 20391 1
* 1 18
* 5 542
= 20394 1
+ 5924 64
+ 5926 6139
= 20397 1
+ 70 64
+ 153 6139
= 20400 18848
spec 66 1 1737
spec 65 5 20402
refl 20399
law 20404
subst 20401 64 59 20403 20405
+ 1 6139
= 20397 20407
spec 65 17 20402
refl 20396
law 20410
subst 20408 5924 70 20409 20411
subst 20398 20399 77 20406 20412
* 5 118
+ 5926 59
= 20414 20415
spec 73 17 11792
spec 20416 5 20417
subst 20395 20396 77 20413 20418
* 542 1
* 1 542
= 20420 20421
spec 66 18 1737
spec 20422 1 20423
subst 20392 20393 77 20419 20424
gen 20425
gen 20426
gen 20427
mp 81 20390 20428
intro 20429
* 17 19542
* 17 198
+ 69 20432
= 20431 20433
imp 72 20434
all 20435
* 5 4675
+ 59 347
= 20437 20438
ind 72
* 17 14285
= 20441 1
= 69 1
+ 59 0
+ 69 0
= 20445 20368
refl 20444
law 20447
subst 20446 0 347 20337 20448
= 1 20445
add0 59
law 20451
subst 20450 20444 59 20452 20448
subst 20443 20444 20438 20449 20453
= 20441 70
refl 20437
law 20456
subst 20455 4675 1 14319 20457
subst 20442 59 20438 20454 20458
mp 20439 20440 20459
* 117 19556
= 20461 1
* 17 9
s 18
* 117 20464
= 20465 1
+ 68 17
* 117 18
+ 20468 117
= 20469 1
+ 71 17
+ 323 153
+ 20472 117
= 20473 1
+ 70 17
+ 69 20475
+ 153 117
+ 323 20477
+ 323 1
= 20478 20479
* 117 6
= 1 20481
mulS 17 1
law 20483
refl 20432
law 20485
subst 20482 20432 20475 20484 20486
refl 20476
law 20488
subst 20480 20475 20432 20487 20489
+ 20472 1
+ 323 18848
= 20491 20492
+ 2514 5
+ 20494 1
+ 2514 8
= 20495 20496
all 20497
spec 23 69 1737
spec 20498 70 20499
spec 20493 17 20500
subst 20474 20476 20433 20490 20501
= 20469 9447
refl 20467
law 20504
subst 20503 68 71 1737 20505
subst 20470 20471 20433 20502 20506
mulS 17 8
law 20508
subst 20466 20467 20433 20507 20509
= 20461 448
addS 5 1
law 20512
refl 20431
law 20514
subst 20511 19542 9 20513 20515
subst 20462 20463 20433 20510 20516
intro 20517
gen 20518
mp 20436 20460 20519
gen 20520
gen 20521
mp 75 20430 20522
intro 20523
= 20315 15862
imp 65 20525
all 20526
= 3739 48
ind 65
= 347 1
subst 20530 0 48 5789 20308
mp 20528 20529 20531
= 20357 1
= 20354 1
+ 64 5
* 6 17
= 1 20536
spec 62 1 1737
spec 61 5 20538
refl 15862
law 20540
subst 20537 15862 20535 20539 20541
= 20354 42
refl 20352
law 20544
subst 20543 59 64 1737 20545
subst 20534 20535 15862 20542 20546
subst 20533 20352 15862 20547 20360
intro 20548
gen 20549
mp 20527 20532 20550
gen 20551
mp 67 20524 20552
intro 20553
* 6 198
+ 20315 198
= 20555 20556
imp 61 20557
all 20558
+ 3739 0
= 15986 20560
ind 61
= 15990 1
+ 347 0
= 1 20564
add0 3739
law 20566
refl 20560
law 20568
subst 20565 20560 3739 20567 20569
subst 4169 3739 20560 20570 20330
subst 20563 0 20560 20571 15994
mp 20561 20562 20572
* 173 6
= 20574 1
+ 14540 173
= 20576 1
+ 60 6
+ 69 5
+ 20579 173
= 20580 1
+ 60 5
s 20582
+ 20579 17
s 20584
= 20585 1
+ 20352 1
s 20587
+ 20354 5
s 20589
= 20590 1
+ 20352 198
+ 20354 6
= 20593 19544
refl 20592
law 20595
subst 20594 20352 20315 20363 20596
= 1 20593
addS 20352 1
law 20599
subst 20598 20592 20588 20600 20596
subst 20591 20592 20556 20597 20601
= 20585 198
+ 20579 1
+ 20368 5
= 20604 20605
+ 915 1
+ 20479 5
= 20607 20608
all 20609
spec 29 59 1737
spec 20610 1 20611
spec 20606 5 20612
refl 20583
law 20614
subst 20603 20582 20587 20613 20615
subst 20586 20588 20556 20602 20616
addS 60 5
law 20618
subst 20581 20583 20556 20617 20619
= 20576 19548
subst 20621 58 60 1737 16114
subst 20577 20578 20556 20620 20622
mulS 6 1
law 20624
subst 20575 16112 20556 20623 20625
intro 20626
gen 20627
mp 20559 20573 20628
gen 20629
mp 63 20554 20630
intro 20631
* 51 198
= 20633 198
imp 56 20634
all 20635
= 18983 0
ind 56
mp 20637 20638 18992
* 51 6
= 20640 1
+ 55 51
+ 223 51
= 20643 1
+ 55 0
s 20645
+ 223 0
s 20647
= 20648 1
s 55
= 224 198
refl 20650
law 20652
subst 20651 55 1 1737 20653
= 20648 198
add0 55
law 20656
refl 20646
law 20658
subst 20655 20645 55 20657 20659
subst 20649 20650 198 20654 20660
addS 55 0
law 20662
subst 20644 20646 198 20661 20663
mulS 51 1
law 20665
subst 20641 20642 198 20664 20666
intro 20667
gen 20668
mp 20636 20639 20669
mp 57 20632 20670
intro 20671
= 672 1
+ 3739 1
+ 347 5
= 20675 1
= 20675 13
refl 20674
law 20678
subst 20677 3739 0 20308 20679
subst 20676 2 1 20292 20680
mulS 1 0
law 20682
subst 20673 20674 1 20681 20683
gen 20684
mp 54 20672 20685
intro 20686
* 0 198
= 20688 0
imp 49 20689
all 20690
= 299 0
ind 49
mp 20692 20693 19007
* 0 6
= 20695 1
+ 48 0
+ 5774 0
= 20698 1
add0 48
law 20700
subst 20699 48 0 1737 20701
mulS 0 1
law 20703
subst 20696 20697 0 20702 20704
intro 20705
gen 20706
mp 20691 20694 20707
mp 50 20687 20708
intro 20709
= 118 25
imp 20711 10515
= 133 8
= 132 5
imp 20713 20714
all 20715
spec 40 17 1737
spec 20716 5 20717
spec 20712 1 20718
= 576 1
spec 14 5 14312
subst 20720 13 8 20721 1737
subst 17894 42 8 20722 17221
mp 36 20719 20723
intro 20724
gen 20725
gen 20726
gen 20727
mp 47 20710 20728
intro 20729
+ 17 198
= 20731 19542
imp 20732 37
imp 38 20733
all 20734
= 14285 4675
imp 20736 109
ind 38
subst 20272 4675 1 14319 1737
subst 8544 14285 1 20739 18024
intro 20740
mp 20737 20738 20741
= 19591 9
inj 25 8
law 20744
+ 117 6
= 20746 1
subst 20747 19542 9 20513 1737
= 1 20746
addS 17 1
law 20750
refl 20731
law 20752
subst 20749 20731 19591 20751 20753
subst 19594 20731 9 20748 20754
mp 20743 20745 20755
mp 36 1737 20756
intro 20757
intro 20758
gen 20759
mp 20735 20742 20760
gen 20761
gen 20762
mp 41 20730 20763
intro 20764
+ 117 18
= 20766 1
+ 542 5
= 20768 1
+ 11697 1
= 559 12409
spec 11648 17 11649
spec 20771 1 20772
= 20768 13
refl 19
law 20775
subst 20774 18 11697 17638 20776
subst 20769 20770 31 20773 20777
= 1 20768
+ 542 1
= 20780 12408
spec 12429 5 12430
spec 20781 1 20782
subst 20779 19 20 20783 20776
subst 20767 19 31 20778 20784
gen 20785
gen 20786
gen 20787
mp 35 20765 20788
intro 20789
+ 17 13
+ 140 17
= 1 20792
spec 12429 1 12430
spec 11647 5 20794
refl 26
law 20796
subst 20793 26 20791 20795 20797
= 20766 118
refl 20
law 20800
subst 20799 8 13 11945 20801
subst 20767 20791 26 20798 20802
subst 20769 20 26 20803 20783
gen 20804
gen 20805
gen 20806
mp 30 20790 20807
intro 20808
+ 18 198
+ 17 19542
= 20810 20811
imp 21 20812
all 20813
+ 8 0
+ 5 4675
= 20815 20816
ind 21
+ 18 0
= 20819 1
= 18 25
= 1 14285
refl 4675
law 20823
subst 20822 4675 1 14319 20824
subst 20821 1 4675 20825 18026
add0 8
law 20827
subst 20820 8 20816 20826 20828
mp 20817 20818 20829
+ 542 6
= 20831 1
s 19
s 20768
= 20834 1
s 20
s 20766
= 20837 1
+ 17 9
+ 117 20464
= 20840 118
= 1 19556
subst 20842 19542 9 20513 19568
refl 20839
law 20844
subst 20841 9 19542 20843 20845
= 1 20840
addS 17 8
law 20848
subst 20847 20839 20836 20849 20845
subst 20838 20839 20811 20846 20850
= 20834 198
refl 20833
law 20853
subst 20852 19 20 1737 20854
subst 20835 20836 20811 20851 20855
addS 18 1
law 20857
subst 20832 20833 20811 20856 20858
intro 20859
gen 20860
mp 20814 20830 20861
gen 20862
gen 20863
mp 24 20809 20864
intro 20865
= 19542 14255
imp 14 20867
all 20868
= 4675 2
ind 14
= 1 18538
refl 2
law 20873
subst 20872 2 1 20292 20874
subst 20270 1 2 20875 14319
mp 20870 20871 20876
= 20464 1
s 13
= 1 14258
spec 11 1 1737
spec 10 5 20881
subst 20880 14255 20879 20882 14331
= 20464 198
refl 9
law 20885
subst 20884 8 13 1737 20886
subst 20878 20879 14255 20883 20887
subst 19557 9 14255 20888 20513
intro 20889
gen 20890
mp 20869 20877 20891
gen 20892
mp 16 20866 20893
intro 20894
+ 6 198
s 19542
= 20896 20897
imp 10 20898
all 20899
+ 198 0
= 20901 14316
ind 10
+ 6 0
= 20904 1
subst 19495 1 4675 20825 19518
add0 198
law 20907
subst 20905 198 14316 20906 20908
mp 20902 20903 20909
+ 173 6
= 20911 1
s 7
s 14261
= 20914 1
s 9
s 20464
= 20917 198
refl 20916
law 20919
subst 20918 9 19542 20843 20920
= 20914 198
refl 20913
law 20923
subst 20922 7 9 1737 20924
subst 20915 20916 20897 20921 20925
addS 6 1
law 20927
subst 20912 20913 20897 20926 20928
intro 20929
gen 20930
mp 20900 20910 20931
gen 20932
mp 12 20895 20933
intro 20934
+ 0 198
= 20936 198
imp 3 20937
all 20938
+ 0 0
= 20940 0
ind 3
add0 0
law 20943
mp 20941 20942 20944
+ 0 6
= 20946 1
s 2
s 18538
= 20949 198
refl 20948
law 20951
subst 20950 2 1 1737 20952
addS 0 1
law 20954
subst 20947 20948 198 20953 20955
intro 20956
gen 20957
mp 20939 20945 20958
mp 4 20935 20959"
run_cmd PeanisMeta.Checked.install ``target ``certificate `CyclicPA.Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((((((∀ n0 : Nat, ((((Nat.succ 0) + n0) = (Nat.succ 0)) → False)) → False) → (((((∀ n0 : Nat, ((((Nat.succ 0) + n0) = (Nat.succ 0)) → False)) → False) → (((∀ n0 : Nat, (((∀ n1 : Nat, ((((0 * 0) + ((Nat.succ 0) * n0)) = ((Nat.succ 0) + ((Nat.succ 0) * n1))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ 0)) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ 0)) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, ((((n0 * n1) + ((Nat.succ 0) * n2)) = ((Nat.succ 0) + ((Nat.succ 0) * n3))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * 0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + ((Nat.succ 0) * n4)) = (n0 + ((Nat.succ 0) * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → False)) → False) → (((((((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n0 : Nat, (((∀ n1 : Nat, (((((Nat.succ 0) * (Nat.succ 0)) + ((Nat.succ (Nat.succ 0)) * n0)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, ((((n0 * n1) + ((Nat.succ (Nat.succ 0)) * n2)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ 0))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ 0)))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + ((Nat.succ (Nat.succ 0)) * n4)) = (n0 + ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → False)) → False) → (((((((((∀ n0 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n0) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((((∀ n0 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n0) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((∀ n0 : Nat, (((∀ n1 : Nat, (((((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ (Nat.succ (Nat.succ 0)))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, ((((n0 * n1) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) = (n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, ((((n0 * n1) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n3))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n2 * n2) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n3)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n5)) = (n2 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n6))) → False)) → False) → False)) → False) → False)) → ((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n5)) = (n2 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n6))) → False)) → False) → False)) → False) → False)) → False)) → False))) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((((∃ n0 : Nat, (((Nat.succ 0) + n0) = (Nat.succ 0))) ∧ ((∃ n0 : Nat, (((Nat.succ 0) + n0) = (Nat.succ 0))) ∧ (∃ n0 : Nat, (∃ n1 : Nat, (((0 * 0) + ((Nat.succ 0) * n0)) = ((Nat.succ 0) + ((Nat.succ 0) * n1))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ 0))) ∧ ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ 0))) ∧ (∃ n2 : Nat, (∃ n3 : Nat, (((n0 * n1) + ((Nat.succ 0) * n2)) = ((Nat.succ 0) + ((Nat.succ 0) * n3))))))) → (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * 0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * 0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + ((Nat.succ 0) * n4)) = (n0 + ((Nat.succ 0) * n5))))))))))))) ∧ ((((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n0 : Nat, (∃ n1 : Nat, ((((Nat.succ 0) * (Nat.succ 0)) + ((Nat.succ (Nat.succ 0)) * n0)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ 0)) * n1))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, (∃ n3 : Nat, (((n0 * n1) + ((Nat.succ (Nat.succ 0)) * n2)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ 0)) * n3))))))) → (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ 0))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ 0)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + ((Nat.succ (Nat.succ 0)) * n4)) = (n0 + ((Nat.succ (Nat.succ 0)) * n5))))))))))))) ∧ ((((∃ n0 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n0) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ ((∃ n0 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n0) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ (∃ n0 : Nat, (∃ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * (Nat.succ (Nat.succ (Nat.succ 0)))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ (∃ n2 : Nat, (∃ n3 : Nat, (((n0 * n1) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n2)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))))))) → (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ (Nat.succ 0))))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ (Nat.succ 0)))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) = (n0 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n5))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n2 : Nat, (∃ n3 : Nat, (((n0 * n1) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n2)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n3))))))) → (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n2 * n2) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n3)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n4))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((n4 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n5)) = (n2 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n6))))) → False)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n5)) = (n2 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) * n6))))))) → False))))))))))) :=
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

end CyclicPA
