-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact Replay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

namespace CyclicOddDoublePA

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
  peanis_table% "v n1
z
s 1
s 2
v n0
* 3 4
+ 5 2
= 0 6
bot
imp 7 8
all 9
imp 10 8
v n4
s 12
+ 13 4
v n5
* 3 15
= 14 16
imp 17 8
all 18
imp 19 8
v n3
s 21
+ 22 4
= 23 16
imp 24 8
all 25
imp 26 8
* 15 12
v n6
* 3 29
* 30 0
+ 28 31
* 30 4
+ 2 33
= 32 34
imp 35 8
all 36
imp 37 8
imp 38 8
all 39
imp 40 8
imp 41 8
imp 27 42
imp 43 8
imp 44 8
imp 20 45
imp 46 8
v n2
s 48
+ 49 4
= 50 16
imp 51 8
all 52
imp 53 8
s 0
+ 55 4
= 56 16
imp 57 8
all 58
imp 59 8
* 21 48
+ 61 31
= 62 34
imp 63 8
all 64
imp 65 8
imp 66 8
all 67
imp 68 8
imp 69 8
imp 60 70
imp 71 8
imp 72 8
imp 54 73
imp 74 8
* 29 0
+ 15 76
* 29 4
+ 21 78
= 77 79
imp 80 8
all 81
imp 82 8
imp 83 8
all 84
imp 85 8
= 21 0
imp 86 87
imp 75 88
imp 47 89
all 90
all 91
all 92
all 93
= 50 21
imp 95 8
all 96
imp 97 8
= 56 21
imp 99 8
all 100
imp 101 8
* 12 0
+ 61 103
* 12 4
+ 2 105
= 104 106
imp 107 8
all 108
imp 109 8
imp 110 8
all 111
imp 112 8
imp 113 8
imp 102 114
imp 115 8
imp 116 8
imp 98 117
imp 118 8
+ 21 76
+ 15 78
= 120 121
imp 122 8
all 123
imp 124 8
imp 125 8
all 126
imp 127 8
+ 48 76
+ 12 78
= 129 130
imp 131 8
all 132
imp 133 8
imp 134 8
all 135
imp 136 8
imp 137 8
imp 128 138
imp 139 8
imp 140 8
imp 75 141
imp 142 8
imp 143 8
all 144
imp 145 8
imp 146 8
all 147
imp 148 8
imp 119 149
all 150
all 151
* 3 21
= 50 153
imp 154 8
all 155
imp 156 8
= 56 153
imp 158 8
all 159
imp 160 8
* 3 12
* 162 0
+ 61 163
* 162 4
+ 2 165
= 164 166
imp 167 8
all 168
imp 169 8
imp 170 8
all 171
imp 172 8
imp 173 8
imp 161 174
imp 175 8
imp 176 8
imp 157 177
imp 178 8
+ 3 4
* 2 0
s 181
= 180 182
imp 183 8
all 184
imp 185 8
* 4 182
+ 187 2
= 48 188
imp 189 8
all 190
imp 191 8
imp 192 8
imp 186 193
imp 194 8
= 50 29
imp 196 8
all 197
imp 198 8
* 49 21
s 200
= 56 201
imp 202 8
all 203
imp 204 8
* 4 201
+ 206 0
= 12 207
imp 208 8
all 209
imp 210 8
imp 211 8
imp 205 212
imp 213 8
v n10
* 0 215
s 216
+ 217 4
s 49
* 219 21
s 220
= 218 221
imp 222 8
all 223
imp 224 8
* 4 221
+ 226 216
= 12 227
imp 228 8
all 229
imp 230 8
imp 231 8
imp 225 232
imp 233 8
imp 214 234
imp 199 235
all 236
all 237
* 13 0
s 239
= 23 240
imp 241 8
all 242
imp 243 8
* 4 240
+ 245 21
= 48 246
imp 247 8
all 248
imp 249 8
imp 250 8
imp 244 251
imp 252 8
imp 253 8
imp 238 254
imp 255 8
imp 256 8
imp 195 257
imp 258 8
imp 259 8
all 260
imp 261 8
imp 262 8
all 263
imp 264 8
v n8
* 3 266
* 267 0
+ 48 268
* 267 4
+ 15 270
= 269 271
imp 272 8
all 273
imp 274 8
imp 275 8
all 276
imp 277 8
imp 278 8
imp 265 279
imp 280 8
imp 281 8
v n9
* 0 283
s 284
+ 285 4
= 286 221
imp 287 8
all 288
imp 289 8
+ 226 284
= 12 291
imp 292 8
all 293
imp 294 8
imp 295 8
imp 290 296
imp 297 8
imp 214 298
imp 199 299
all 300
all 301
imp 302 254
imp 303 8
imp 304 8
imp 195 305
imp 306 8
imp 307 8
all 308
imp 309 8
imp 310 8
all 311
imp 312 8
imp 313 279
imp 314 8
imp 282 315
imp 316 8
all 317
imp 318 8
imp 319 8
all 320
imp 321 8
imp 75 322
all 323
all 324
imp 325 8
imp 179 326
imp 327 8
imp 328 8
all 329
imp 330 8
imp 331 8
all 332
imp 333 8
= 50 15
imp 335 8
all 336
imp 337 8
= 56 15
imp 339 8
all 340
imp 341 8
+ 61 76
+ 2 78
= 343 344
imp 345 8
all 346
imp 347 8
imp 348 8
all 349
imp 350 8
imp 351 8
imp 342 352
imp 353 8
imp 354 8
imp 338 355
imp 356 8
* 266 0
+ 48 358
* 266 4
+ 15 360
= 359 361
imp 362 8
all 363
imp 364 8
imp 365 8
all 366
imp 367 8
imp 368 8
imp 265 369
imp 370 8
imp 371 8
imp 313 369
imp 373 8
imp 372 374
imp 375 8
all 376
imp 377 8
imp 378 8
all 379
imp 380 8
imp 357 381
all 382
all 383
imp 384 8
imp 119 385
imp 386 8
imp 387 8
all 388
imp 389 8
imp 390 8
all 391
imp 392 8
imp 334 393
imp 393 334
imp 395 8
imp 394 396
imp 397 8
imp 398 8
imp 152 399
imp 400 8
imp 401 8
imp 94 402
imp 403 8
imp 11 404
all 405"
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
= 25 69
imp 251 89
all 252
imp 253 89
imp 250 254
all 255
all 256
= 70 5
imp 258 89
all 259
imp 260 89
imp 207 123
imp 261 262
all 263
all 264
imp 231 89
all 266
imp 267 89
imp 268 206
all 269
* 127 1
= 271 17
imp 272 89
all 273
imp 274 89
= 271 18
imp 276 89
all 277
imp 278 89
= 271 5
imp 280 89
all 281
imp 282 89
imp 279 283
imp 275 284
all 285
all 286
all 287
imp 279 275
imp 283 289
all 290
all 291
all 292
+ 17 163
+ 0 271
= 294 295
imp 296 89
all 297
imp 298 89
imp 299 89
all 300
imp 301 89
imp 302 261
all 303
all 304
+ 17 142
v n5
* 307 5
+ 306 308
+ 17 127
* 307 1
+ 310 311
= 309 312
imp 313 89
all 314
imp 315 89
imp 316 89
all 317
imp 318 89
+ 142 308
+ 127 311
= 320 321
imp 322 89
all 323
imp 324 89
imp 325 89
all 326
imp 327 89
imp 319 328
all 329
all 330
all 331
all 332
* 142 5
+ 127 334
* 142 1
+ 17 336
= 335 337
imp 338 89
all 339
imp 340 89
imp 341 89
all 342
imp 343 89
+ 17 334
+ 127 336
= 345 346
imp 347 89
all 348
imp 349 89
imp 350 89
all 351
imp 352 89
imp 344 353
all 354
all 355
all 356
imp 328 319
all 358
all 359
all 360
all 361
imp 261 302
all 363
all 364
+ 127 17
+ 366 336
= 335 367
imp 368 89
all 369
imp 370 89
imp 371 89
all 372
imp 373 89
imp 374 283
imp 283 374
imp 376 89
imp 375 377
imp 378 89
all 379
all 380
all 381
+ 310 1
= 383 5
imp 384 89
all 385
imp 386 89
imp 201 387
imp 344 388
all 389
all 390
all 391
= 7 17
imp 393 89
all 394
imp 395 89
imp 215 396
all 397
all 398
+ 5 127
= 184 400
imp 401 89
all 402
imp 403 89
imp 404 123
imp 344 405
all 406
all 407
all 408
= 184 127
imp 410 89
all 411
imp 412 89
= 7 127
imp 414 89
all 415
imp 416 89
imp 417 119
imp 413 418
imp 344 419
all 420
all 421
all 422
= 336 5
imp 424 89
all 425
imp 426 89
imp 328 427
imp 427 328
imp 429 89
imp 428 430
imp 431 89
imp 120 432
all 433
all 434
all 435
all 436
v n6
* 438 5
+ 142 439
* 438 1
+ 127 441
= 440 442
imp 443 89
all 444
imp 445 89
imp 446 89
all 447
imp 448 89
= 311 5
imp 450 89
all 451
imp 452 89
= 441 5
imp 454 89
all 455
imp 456 89
imp 453 261
imp 457 458
all 459
imp 460 89
imp 427 461
imp 462 89
imp 463 89
imp 453 464
imp 465 89
+ 142 69
+ 127 70
= 467 468
imp 469 89
all 470
imp 471 89
imp 472 89
all 473
imp 474 89
imp 466 475
imp 328 476
imp 449 477
all 478
all 479
all 480
all 481
all 482
+ 127 308
+ 17 311
= 484 485
imp 486 89
all 487
imp 488 89
imp 489 89
all 490
imp 491 89
= 320 485
imp 493 89
all 494
imp 495 89
imp 496 89
all 497
imp 498 89
imp 492 499
imp 328 500
all 501
all 502
all 503
all 504
s 51
* 506 1
+ 507 51
= 5 508
imp 509 89
all 510
imp 511 89
* 506 5
+ 17 513
+ 51 507
= 514 515
imp 516 89
all 517
imp 518 89
imp 519 89
all 520
imp 521 89
imp 512 522
all 523
imp 250 212
all 525
= 246 6
imp 527 89
all 528
imp 529 89
all 530
s 127
= 7 532
imp 533 89
all 534
imp 535 89
* 532 1
+ 537 5
= 538 17
imp 539 89
all 540
imp 541 89
imp 542 89
imp 536 543
imp 544 89
imp 545 89
all 546
imp 547 89
all 548
all 549
+ 69 1
= 551 127
imp 552 89
imp 417 553
imp 554 89
imp 555 89
all 556
imp 557 89
imp 558 89
all 559
imp 560 89
imp 250 561
all 562
all 563
= 17 0
= 5 0
imp 565 566
= 246 127
imp 568 89
all 569
imp 570 89
= 7 142
imp 572 89
all 573
imp 574 89
* 127 17
+ 576 1
= 577 142
imp 578 89
imp 575 579
imp 580 89
imp 581 89
all 582
imp 583 89
imp 571 584
imp 585 89
imp 567 586
imp 587 89
imp 555 588
all 589
all 590
all 591
all 592
imp 566 206
= 246 17
imp 595 89
all 596
imp 597 89
imp 598 558
imp 599 89
imp 594 600
imp 601 89
imp 602 89
all 603
imp 604 89
all 605
all 606
= 1 127
imp 565 608
+ 271 5
= 610 142
imp 611 89
all 612
imp 613 89
imp 614 89
imp 417 615
imp 616 89
imp 571 617
imp 618 89
imp 609 619
imp 620 89
imp 555 621
all 622
all 623
all 624
all 625
= 1 17
imp 566 627
+ 70 5
= 629 127
imp 630 89
all 631
imp 632 89
imp 633 89
imp 396 634
imp 635 89
imp 598 636
imp 637 89
imp 628 638
imp 639 89
imp 640 89
all 641
imp 642 89
all 643
all 644
imp 188 123
all 646
all 647
= 506 0
= 1 5
imp 649 650
= 246 506
imp 652 89
all 653
imp 654 89
= 7 506
imp 656 89
all 657
imp 658 89
+ 507 5
= 660 17
imp 661 89
all 662
imp 663 89
imp 664 89
imp 659 665
imp 666 89
imp 655 667
imp 668 89
imp 651 669
imp 670 89
= 1 51
imp 207 672
imp 671 673
all 674
all 675
+ 1 1
= 5 677
imp 678 89
all 679
imp 680 89
= 507 5
imp 682 89
all 683
imp 684 89
imp 681 685
imp 685 681
imp 687 89
imp 686 688
imp 689 89
all 690
s 142
+ 692 1
s 307
= 693 694
imp 695 89
all 696
imp 697 89
* 692 5
+ 699 127
= 700 307
* 692 1
+ 702 17
= 703 307
imp 704 219
imp 701 705
imp 698 706
all 707
all 708
all 709
all 710
all 711
all 712
+ 532 1
= 714 307
imp 715 89
all 716
imp 717 89
* 142 127
+ 719 17
= 720 307
imp 721 89
imp 718 722
imp 723 89
= 7 307
imp 725 89
all 726
imp 727 89
+ 334 1
= 729 307
imp 730 89
imp 728 731
imp 732 89
= 127 5
= 17 1
imp 735 89
imp 734 736
imp 737 89
imp 733 738
imp 724 739
all 740
all 741
all 742
all 743
all 744
all 745
imp 621 555
imp 588 747
imp 571 748
all 749
all 750
all 751
all 752
imp 621 552
imp 588 754
all 755
all 756
all 757
all 758
+ 142 271
= 294 760
imp 761 89
all 762
imp 763 89
imp 764 89
all 765
imp 766 89
imp 640 767
all 768
all 769
all 770
+ 17 271
= 294 772
imp 773 89
all 774
imp 775 89
imp 776 89
all 777
imp 778 89
all 779
all 780
* 0 5
+ 127 782
+ 17 48
= 783 784
imp 785 89
all 786
imp 787 89
imp 788 89
all 789
imp 790 89
imp 791 119
imp 119 791
imp 793 89
imp 792 794
imp 795 89
all 796
all 797
= 142 0
= 5 127
imp 799 800
= 246 307
imp 802 89
all 803
imp 804 89
= 184 307
imp 806 89
all 807
imp 808 89
+ 311 17
= 810 142
imp 811 89
all 812
imp 813 89
imp 814 89
imp 809 815
imp 816 89
imp 805 817
imp 818 89
imp 801 819
imp 820 89
imp 799 627
+ 311 5
= 823 127
imp 824 89
all 825
imp 826 89
imp 827 89
imp 728 828
imp 829 89
imp 805 830
imp 831 89
imp 822 832
imp 833 89
+ 307 439
+ 142 441
= 835 836
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
imp 843 119
imp 119 843
imp 845 89
imp 844 846
imp 847 89
imp 834 848
imp 821 849
all 850
all 851
all 852
all 853
all 854
imp 565 800
+ 271 17
= 857 142
imp 858 89
all 859
imp 860 89
imp 861 89
imp 413 862
imp 863 89
imp 571 864
imp 865 89
imp 856 866
imp 867 89
imp 621 119
imp 868 869
all 870
all 871
all 872
all 873
= 629 0
imp 875 89
all 876
imp 877 89
imp 878 89
imp 396 879
imp 880 89
imp 598 881
imp 882 89
imp 594 883
imp 884 89
imp 885 206
all 886
all 887
= 70 127
imp 889 89
all 890
imp 891 89
imp 206 892
imp 892 206
imp 894 89
imp 893 895
imp 896 89
imp 640 897
all 898
all 899
all 900
imp 566 608
= 629 142
imp 903 89
all 904
imp 905 89
imp 906 89
imp 396 907
imp 908 89
imp 598 909
imp 910 89
imp 902 911
imp 912 89
imp 913 627
all 914
imp 201 915
imp 475 916
all 917
all 918
all 919
imp 671 206
all 921
imp 681 922
imp 922 681
imp 924 89
imp 923 925
imp 926 89
all 927
imp 681 89
imp 671 672
all 930
imp 929 931
imp 931 929
imp 933 89
imp 932 934
imp 935 89
all 936
+ 513 51
= 507 938
imp 939 89
all 940
all 941
imp 941 89
imp 943 89
all 944
= 938 677
imp 946 89
all 947
imp 948 89
imp 949 89
all 950
imp 929 512
imp 512 929
imp 953 89
imp 952 954
imp 955 89
all 956
= 59 127
imp 958 89
all 959
imp 960 89
= 59 17
imp 962 89
all 963
imp 964 89
imp 965 672
imp 961 966
all 967
imp 961 672
imp 965 969
all 970
imp 968 971
all 972
all 973
= 48 5
imp 975 89
all 976
imp 977 89
imp 978 206
all 979
imp 965 119
imp 261 981
all 982
all 983
= 59 51
imp 985 89
all 986
imp 987 89
imp 988 672
all 989
= 271 69
imp 991 89
all 992
imp 993 89
imp 275 994
all 995
all 996
all 997
+ 576 51
= 59 999
imp 1000 89
all 1001
imp 1002 89
imp 1003 966
all 1004
all 1005
all 1006
= 59 506
imp 1008 89
all 1009
imp 1010 89
imp 1011 966
all 1012
imp 1013 512
imp 512 1013
imp 1015 89
imp 1014 1016
imp 1017 89
all 1018
imp 1011 672
imp 965 1020
all 1021
imp 1022 512
imp 512 1022
imp 1024 89
imp 1023 1025
imp 1026 89
all 1027
= 336 127
imp 1029 89
all 1030
imp 1031 89
imp 344 492
imp 1032 1033
all 1034
all 1035
all 1036
all 1037
* 127 142
+ 1039 69
+ 51 70
= 1040 1041
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
imp 1048 968
all 1049
all 1050
all 1051
imp 565 206
+ 163 1
= 1054 142
imp 1055 89
imp 575 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
imp 571 1061
imp 1062 89
imp 1053 1063
imp 1064 89
imp 1065 119
imp 588 1066
all 1067
all 1068
all 1069
all 1070
= 1054 17
imp 1072 89
imp 575 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
imp 571 1078
imp 1079 89
imp 1053 1080
imp 1081 89
imp 1082 258
imp 275 1083
all 1084
all 1085
all 1086
imp 965 965
imp 102 1088
all 1089
imp 1090 89
imp 92 1091
imp 1092 89
imp 1093 89
imp 102 1094
imp 1095 89
all 1096
= 59 142
imp 1098 89
all 1099
imp 1100 89
imp 961 965
imp 1101 1102
all 1103
imp 1104 89
imp 965 1105
imp 1106 89
imp 1107 89
imp 961 1108
imp 1109 89
imp 1101 965
imp 961 1111
all 1112
imp 1113 89
imp 961 1114
imp 1115 89
imp 1116 89
imp 965 1117
imp 1118 89
imp 1110 1119
all 1120
all 1121
all 1122
= 59 307
imp 1124 89
all 1125
imp 1126 89
imp 1127 965
imp 1101 1128
all 1129
imp 1130 89
imp 1101 1131
imp 1132 89
imp 1133 89
imp 961 1134
imp 1135 89
imp 961 1128
all 1137
imp 1138 89
imp 1101 1139
imp 1140 89
imp 1141 89
imp 965 1142
imp 1143 89
imp 1136 1144
imp 328 1145
all 1146
all 1147
all 1148
all 1149
= 127 0
= 5 17
imp 1151 1152
= 246 142
imp 1154 89
all 1155
imp 1156 89
= 184 142
imp 1158 89
all 1159
imp 1160 89
+ 336 17
= 1162 127
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
imp 1161 1167
imp 1168 89
imp 1157 1169
imp 1170 89
imp 1153 1171
imp 1172 89
imp 1127 1111
all 1174
imp 1175 89
imp 961 1176
imp 1177 89
imp 1178 89
imp 1101 1179
imp 1180 89
imp 1144 1181
imp 1173 1182
all 1183
all 1184
all 1185
all 1186
= 25 127
imp 1188 89
all 1189
imp 1190 89
imp 1110 89
all 1192
imp 1193 89
imp 1191 1194
all 1195
all 1196
all 1197
all 1194
all 1199
imp 261 283
imp 275 1201
all 1202
all 1203
all 1204
* 576 1
= 1206 163
imp 1207 89
all 1208
imp 1209 89
imp 261 1210
all 1211
all 1212
all 1213
imp 565 89
imp 1210 261
imp 1215 1216
all 1217
all 1218
all 1219
= 271 307
imp 1221 89
all 1222
imp 1223 89
= 271 142
imp 1225 89
all 1226
imp 1227 89
= 59 438
imp 1229 89
all 1230
imp 1231 89
imp 1127 1101
imp 1232 1233
all 1234
imp 1235 89
imp 1228 1236
imp 1237 89
imp 1238 89
imp 1224 1239
imp 1240 89
* 17 307
= 59 1242
imp 1243 89
all 1244
imp 1245 89
* 17 142
= 59 1247
imp 1248 89
all 1249
imp 1250 89
* 17 127
= 59 1252
imp 1253 89
all 1254
imp 1255 89
imp 1251 1256
imp 1246 1257
imp 1241 1258
all 1259
all 1260
all 1261
all 1262
all 1263
= 0 0
imp 1265 206
= 246 0
imp 1267 89
all 1268
imp 1269 89
= 7 0
imp 1271 89
all 1272
imp 1273 89
+ 782 1
= 1275 17
imp 1276 89
imp 1274 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
imp 1270 1282
imp 1283 89
imp 1266 1284
imp 1285 89
imp 1286 206
all 1287
all 1288
= 70 142
imp 1290 89
all 1291
imp 1292 89
imp 1101 961
imp 1127 1294
all 1295
imp 1296 89
imp 892 1297
imp 1298 89
imp 1299 89
imp 1293 1300
imp 1301 89
= 551 719
imp 1303 89
imp 417 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 598 1309
imp 1310 89
imp 594 1311
imp 1312 89
imp 427 261
imp 453 1314
all 1315
imp 1316 89
imp 283 1317
imp 1318 89
imp 1319 89
imp 427 1320
imp 1321 89
imp 1313 1322
imp 1302 1323
all 1324
all 1325
all 1326
all 1327
imp 119 261
all 1329
all 1330
= 55 17
imp 1332 89
all 1333
imp 1334 89
imp 965 988
imp 961 1336
all 1337
imp 1338 89
imp 97 1339
imp 1340 89
imp 1341 89
imp 1335 1342
imp 1343 89
imp 968 1344
all 1345
all 1346
= 70 69
imp 1348 89
all 1349
imp 1350 89
= 59 69
imp 1352 89
all 1353
imp 1354 89
= 1206 5
imp 1356 89
all 1357
imp 1358 89
imp 261 1359
imp 283 1360
all 1361
imp 1362 89
imp 1355 1363
imp 1364 89
imp 1365 89
imp 1351 1366
imp 1367 89
imp 968 1368
all 1369
all 1370
= 307 508
imp 1372 89
all 1373
imp 1374 89
* 506 307
= 693 1376
imp 1377 89
all 1378
imp 1379 89
= 714 1376
imp 1381 89
all 1382
imp 1383 89
* 307 142
* 506 438
* 1386 5
+ 1385 1387
* 1386 1
+ 51 1389
= 1388 1390
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
imp 1384 1398
imp 1399 89
imp 1400 89
imp 1380 1401
imp 1402 89
= 184 1376
imp 1404 89
all 1405
imp 1406 89
= 7 1376
imp 1408 89
all 1409
imp 1410 89
+ 576 1387
= 1412 1390
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
imp 1411 1420
imp 1421 89
imp 1422 89
imp 1407 1423
imp 1424 89
= 835 442
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
imp 1432 734
imp 1425 1433
imp 1403 1434
imp 1375 1435
all 1436
all 1437
all 1438
all 1439
all 1440
= 693 127
imp 1442 89
all 1443
imp 1444 89
s 148
+ 1446 1
= 1447 150
imp 1448 89
all 1449
imp 1450 89
imp 123 1451
imp 1445 1452
all 1453
all 1454
all 1455
all 1456
imp 512 89
imp 1458 681
imp 681 1458
imp 1460 89
imp 1459 1461
imp 1462 89
all 1463
= 17 508
imp 1465 89
all 1466
imp 1467 89
* 506 127
= 7 1469
imp 1470 89
all 1471
imp 1472 89
imp 522 89
imp 353 1474
imp 1475 89
imp 1476 89
imp 1473 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 396 1482
imp 1468 1483
all 1484
all 1485
+ 161 308
+ 576 311
= 1487 1488
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
imp 328 1495
all 1496
all 1497
all 1498
all 1499
+ 1247 308
+ 1252 311
= 1501 1502
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 328 1509
all 1510
all 1511
all 1512
all 1513
+ 127 439
+ 17 441
= 1515 1516
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
* 307 127
+ 1524 439
+ 161 441
= 1525 1526
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
imp 1523 1533
imp 843 1534
all 1535
all 1536
all 1537
all 1538
all 1539
= 127 508
imp 1541 89
all 1542
imp 1543 89
+ 576 334
+ 51 336
= 1545 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
imp 417 1554
imp 1555 89
imp 1556 89
imp 413 1557
imp 1558 89
+ 307 441
= 1515 1560
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
+ 17 439
= 1568 836
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
imp 1567 1576
imp 1577 89
imp 1578 89
imp 1425 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
imp 1559 1587
imp 1544 1588
all 1589
all 1590
all 1591
= 184 1469
imp 1593 89
all 1594
imp 1595 89
* 506 142
* 1597 5
+ 576 1598
* 1597 1
+ 51 1600
= 1599 1601
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
imp 1473 1609
imp 1610 89
imp 1611 89
imp 1596 1612
imp 1613 89
+ 576 439
+ 51 441
= 1615 1616
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
imp 728 1624
imp 1625 89
imp 1626 89
imp 809 1627
imp 1628 89
= 440 1516
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
imp 1432 1637
imp 1638 89
imp 1639 89
imp 1629 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1614 1648
imp 571 1649
all 1650
all 1651
all 1652
imp 512 250
all 1654
+ 506 1
* 51 5
s 1657
= 1656 1658
imp 1659 89
all 1660
imp 1661 89
* 1 1658
+ 1663 51
= 17 1664
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
imp 1662 1669
imp 1670 89
= 184 0
imp 1672 89
all 1673
imp 1674 89
* 183 127
s 1676
= 7 1677
imp 1678 89
all 1679
imp 1680 89
* 1 1677
+ 1682 5
= 142 1683
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
imp 1681 1688
imp 1689 89
* 5 307
s 1691
+ 1692 1
s 183
* 1694 127
s 1695
= 1693 1696
imp 1697 89
all 1698
imp 1699 89
* 1 1696
+ 1701 1691
= 142 1702
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
imp 1700 1707
imp 1708 89
imp 1690 1709
imp 1675 1710
all 1711
all 1712
imp 1671 89
imp 1713 1714
imp 1715 89
imp 1716 89
imp 1671 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
all 1725
= 246 69
imp 1727 89
all 1728
imp 1729 89
imp 250 1730
imp 598 1731
all 1732
all 1733
= 8 127
imp 1735 89
all 1736
imp 1737 89
imp 1738 965
imp 250 1739
all 1740
imp 136 89
imp 1741 1742
imp 1743 89
imp 1744 89
imp 250 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
all 1750
all 1751
* 1677 1
+ 1753 5
= 1754 142
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
imp 1681 1759
imp 1760 89
imp 1761 1690
all 1762
all 1763
all 1764
all 1765
imp 1690 89
all 1767
imp 1768 89
all 1769
all 1770
all 1771
* 5 5
* 5 1773
s 1774
= 58 1775
imp 1776 89
all 1777
imp 1778 89
imp 250 1779
all 1780
* 576 59
* 163 70
= 1782 1783
all 1784
all 1785
all 1786
all 1787
= 8 142
imp 1789 89
all 1790
imp 1791 89
imp 1792 1127
imp 250 1793
all 1794
* 183 307
s 1796
* 1797 5
* 532 307
s 1799
* 1800 1
s 1801
= 1798 1802
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 396 1809
imp 1191 1810
imp 1795 1811
imp 1157 1812
all 1813
all 1814
all 1815
all 1816
s 70
* 5 1818
+ 1819 1
* 17 1820
s 1821
s 69
* 1823 1818
= 1822 1824
all 1825
all 1826
all 1827
imp 219 961
imp 250 1829
all 1830
* 6 142
s 1832
* 1833 1
* 532 142
s 1835
* 1836 17
s 1837
= 1834 1838
imp 1839 89
all 1840
imp 1841 89
imp 417 1842
all 1843
imp 1844 89
all 1845
imp 1846 89
imp 1831 1847
imp 598 1848
all 1849
all 1850
s 537
+ 576 5
* 1852 1853
+ 17 1854
* 1 1853
+ 1856 17
* 1857 532
+ 1858 5
= 1855 1859
all 1860
all 1861
all 1862
all 1863
= 184 1836
imp 1865 89
all 1866
imp 1867 89
* 1 1836
+ 1869 17
= 307 1870
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
imp 1868 1875
imp 1876 89
* 1836 1
= 1878 5
imp 1879 89
all 1880
imp 1881 89
+ 307 5
= 1883 1870
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
imp 1868 1888
imp 1889 89
imp 1882 1890
imp 1877 1891
all 1892
all 1893
all 1894
all 1895
all 1896
imp 1738 1101
imp 250 1898
all 1899
= 5 1870
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
imp 1868 1905
imp 1906 89
* 183 438
s 1908
= 7 1909
imp 1910 89
all 1911
imp 1912 89
v n7
* 1 1909
+ 1915 5
= 1914 1916
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
imp 1913 1921
imp 1922 89
= 127 1916
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
imp 1913 1928
imp 1929 89
imp 1923 1930
imp 809 1931
all 1932
all 1933
imp 1934 89
imp 1907 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1738 1940
imp 1900 1941
imp 571 1942
all 1943
all 1944
all 1945
all 1946
imp 1690 1792
all 1948
all 1949
all 1950
all 1951
= 184 532
imp 1953 89
all 1954
imp 1955 89
+ 537 17
= 1957 142
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
imp 1956 1962
imp 1963 89
= 538 142
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
imp 536 1969
imp 1970 89
imp 1971 119
imp 1964 1972
all 1973
all 1974
all 1975
all 1976
imp 1690 1761
all 1978
all 1979
all 1980
all 1981
= 7 1836
imp 1983 89
all 1984
imp 1985 89
+ 1869 5
= 307 1987
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
imp 1986 1992
imp 1993 89
imp 1994 119
imp 1877 1995
all 1996
all 1997
all 1998
all 1999
all 2000
= 143 5
imp 2002 89
all 2003
imp 2004 89
* 183 142
s 2006
= 7 2007
imp 2008 89
all 2009
imp 2010 89
* 1 2007
+ 2012 5
= 127 2013
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
imp 2011 2018
imp 2019 89
imp 1923 2020
imp 809 2021
all 2022
all 2023
imp 2024 89
all 2025
imp 2026 89
imp 2005 2027
imp 1741 2028
imp 250 2029
all 2030
all 2031
all 2032
all 2033
s 699
= 714 2035
imp 2036 89
all 2037
imp 2038 89
* 1 2035
+ 2040 127
= 17 2041
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
imp 2039 2046
imp 2047 89
= 184 438
imp 2049 89
all 2050
imp 2051 89
* 183 1914
s 2053
= 7 2054
imp 2055 89
all 2056
imp 2057 89
v n8
* 1 2054
+ 2060 5
= 2059 2061
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
imp 2058 2066
imp 2067 89
imp 2068 1690
imp 2052 2069
all 2070
all 2071
imp 2072 89
imp 2048 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
all 2081
all 2082
all 2083
all 2084
* 183 2059
s 2086
= 7 2087
imp 2088 89
all 2089
imp 2090 89
v n9
* 1 2087
+ 2093 5
= 2092 2094
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
imp 2091 2099
imp 2100 89
imp 2101 1923
imp 809 2102
all 2103
all 2104
= 307 2013
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
imp 2011 2110
imp 2111 89
imp 2112 1923
imp 413 2113
imp 2105 2114
all 2115
all 2116
all 2117
all 2118
all 2119
all 2120
all 2121
* 5 1914
s 2123
+ 2124 1
= 2125 1696
imp 2126 89
all 2127
imp 2128 89
+ 1701 2123
= 142 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 2129 2135
imp 2136 89
imp 1690 2137
imp 2052 2138
all 2139
all 2140
imp 2048 89
imp 2141 2142
imp 2143 89
imp 2144 89
imp 1671 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
s 438
= 184 2154
imp 2155 89
all 2156
imp 2157 89
imp 2158 2138
all 2159
all 2160
* 127 307
s 2162
+ 2163 1
s 692
* 2165 5
s 2166
= 2164 2167
imp 2168 89
all 2169
imp 2170 89
* 1 2167
+ 2172 2162
= 17 2173
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
imp 2171 2178
imp 2179 89
imp 2180 89
imp 2161 2181
imp 2182 89
imp 2183 89
imp 1671 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2153 2192
all 2193
all 2194
all 2195
imp 2153 89
all 2197
imp 2198 89
all 2199
all 2200
* 5 438
s 2202
+ 2203 1
= 2204 1696
imp 2205 89
all 2206
imp 2207 89
+ 1701 2202
= 142 2209
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
imp 2208 2214
imp 2215 89
imp 1690 2216
imp 1675 2217
all 2218
all 2219
= 714 1658
imp 2221 89
all 2222
imp 2223 89
+ 1663 127
= 17 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2224 2230
imp 2231 89
imp 2232 89
imp 2220 2233
imp 2234 89
imp 2235 89
imp 1671 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 672
all 2245
all 2246
= 714 2167
imp 2248 89
all 2249
imp 2250 89
+ 2172 127
= 17 2252
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
imp 2251 2257
imp 2258 89
imp 2259 89
imp 2161 2260
imp 2261 89
imp 2262 89
imp 1671 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
= 184 1914
imp 2272 89
all 2273
imp 2274 89
* 5 2059
s 2276
+ 2277 1
= 2278 1696
imp 2279 89
all 2280
imp 2281 89
+ 1701 2276
= 142 2283
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
imp 2282 2288
imp 2289 89
imp 1690 2290
imp 2275 2291
all 2292
all 2293
* 694 5
s 2295
= 714 2296
imp 2297 89
all 2298
imp 2299 89
* 1 2296
+ 2301 127
= 17 2302
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
imp 2300 2307
imp 2308 89
imp 2309 89
imp 2294 2310
imp 2311 89
imp 2312 89
imp 1671 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
* 1 127
= 5 2322
imp 2323 89
imp 2321 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2271 2329
all 2330
all 2331
all 2332
* 5 2092
s 2334
+ 2335 1
= 2336 1696
imp 2337 89
all 2338
imp 2339 89
+ 1701 2334
= 142 2341
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
imp 2340 2346
imp 2347 89
imp 1690 2348
imp 2275 2349
all 2350
all 2351
= 693 2296
imp 2353 89
all 2354
imp 2355 89
+ 2301 142
= 17 2357
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
imp 2356 2362
imp 2363 89
imp 2364 89
imp 2352 2365
imp 2366 89
imp 2367 89
imp 1671 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
* 1914 5
+ 127 2377
* 1914 1
+ 17 2379
= 2378 2380
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2321 2387
imp 2376 2388
all 2389
all 2390
all 2391
imp 344 2392
all 2393
all 2394
all 2395
* 5 51
s 2397
+ 2398 1
= 2399 1696
imp 2400 89
all 2401
imp 2402 89
+ 1701 2397
= 142 2404
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
imp 2403 2409
imp 2410 89
imp 1690 2411
imp 809 2412
all 2413
all 2414
* 532 5
s 2416
= 1656 2417
imp 2418 89
all 2419
imp 2420 89
* 1 2417
+ 2422 51
= 17 2423
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 2421 2428
imp 2429 89
imp 2430 89
imp 2415 2431
imp 2432 89
imp 2433 89
imp 1671 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
all 2442
v n10
* 5 2444
s 2445
+ 2446 1
= 2447 1696
imp 2448 89
all 2449
imp 2450 89
+ 1701 2445
= 142 2452
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
imp 2451 2457
imp 2458 89
imp 1690 2459
imp 2052 2460
all 2461
all 2462
imp 2463 2142
imp 2464 89
imp 2465 89
imp 1671 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
* 506 2059
* 2475 5
+ 17 2476
* 2475 1
+ 307 2478
= 2477 2479
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
imp 2474 2487
imp 2488 89
imp 2489 89
imp 2052 2349
all 2491
all 2492
imp 2493 2142
imp 2494 89
imp 2495 89
imp 1671 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2504 2487
imp 2505 89
imp 2490 2506
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 1425 2513
all 2514
all 2515
imp 2516 89
imp 1614 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
* 2059 5
+ 17 2526
* 2059 1
+ 307 2528
= 2527 2529
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
imp 2474 2537
imp 2538 89
imp 2539 89
imp 2504 2537
imp 2541 89
imp 2540 2542
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 1629 2549
all 2550
all 2551
imp 2552 89
imp 1559 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2525 2561
imp 2561 2525
imp 2563 89
imp 2562 2564
imp 2565 89
imp 512 2566
all 2567
all 1588
all 2569
imp 2566 89
imp 2570 2571
imp 2572 89
all 1435
all 2574
all 2575
all 2576
hyp
= 438 508
imp 2579 89
all 2580
imp 2581 89
+ 694 1
= 2583 1386
imp 2584 89
all 2585
imp 2586 89
= 693 1386
imp 2588 89
all 2589
imp 2590 89
* 438 307
* 506 1914
* 2593 5
+ 2592 2594
* 2593 1
+ 51 2596
= 2595 2597
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
imp 2591 2605
imp 2606 89
imp 2607 89
imp 2587 2608
imp 2609 89
= 714 1386
imp 2611 89
all 2612
imp 2613 89
= 7 1386
imp 2615 89
all 2616
imp 2617 89
+ 161 2594
= 2619 2597
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
imp 2618 2627
imp 2628 89
imp 2629 89
imp 2614 2630
imp 2631 89
+ 438 2377
+ 142 2379
= 2633 2634
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
= 142 17
imp 2641 2642
imp 2632 2643
imp 2610 2644
imp 2582 2645
= 1914 508
imp 2647 89
all 2648
imp 2649 89
+ 2154 1
= 2651 2593
imp 2652 89
all 2653
imp 2654 89
= 2583 2593
imp 2656 89
all 2657
imp 2658 89
* 1914 438
+ 2660 2476
+ 51 2478
= 2661 2662
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
imp 2659 2670
imp 2671 89
imp 2672 89
imp 2655 2673
imp 2674 89
= 184 2593
imp 2676 89
all 2677
imp 2678 89
= 7 2593
imp 2680 89
all 2681
imp 2682 89
+ 576 2476
= 2684 2662
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
imp 2683 2692
imp 2693 89
imp 2694 89
imp 2679 2695
imp 2696 89
+ 1914 2526
+ 127 2528
= 2698 2699
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
= 307 5
imp 2706 2707
imp 2697 2708
imp 2675 2709
imp 2650 2710
all 2711
= 2059 508
imp 2713 89
all 2714
imp 2715 89
s 1914
+ 2717 1
= 2718 2475
imp 2719 89
all 2720
imp 2721 89
= 714 2475
imp 2723 89
all 2724
imp 2725 89
* 2059 142
* 506 2092
* 2728 5
+ 2727 2729
* 2728 1
+ 51 2731
= 2730 2732
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 2726 2740
imp 2741 89
imp 2742 89
imp 2722 2743
imp 2744 89
= 184 2475
imp 2746 89
all 2747
imp 2748 89
= 7 2475
imp 2750 89
all 2751
imp 2752 89
+ 576 2729
= 2754 2732
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
imp 2753 2762
imp 2763 89
imp 2764 89
imp 2749 2765
imp 2766 89
* 2092 5
+ 2059 2768
* 2092 1
+ 127 2770
= 2769 2771
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
= 438 5
imp 2778 2779
imp 2767 2780
imp 2745 2781
imp 2716 2782
all 2783
all 2784
= 2092 508
imp 2786 89
all 2787
imp 2788 89
= 693 2728
imp 2790 89
all 2791
imp 2792 89
= 714 2728
imp 2794 89
all 2795
imp 2796 89
* 506 2444
* 2798 5
+ 1385 2799
* 2798 1
+ 51 2801
= 2800 2802
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 2797 2810
imp 2811 89
imp 2812 89
imp 2793 2813
imp 2814 89
= 184 2728
imp 2816 89
all 2817
imp 2818 89
= 7 2728
imp 2820 89
all 2821
imp 2822 89
+ 576 2799
= 2824 2802
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
imp 2823 2832
imp 2833 89
imp 2834 89
imp 2819 2835
imp 2836 89
* 2444 5
+ 307 2838
* 2444 1
+ 127 2840
= 2839 2841
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
imp 2848 734
imp 2837 2849
imp 2815 2850
imp 2789 2851
all 2852
all 2853
all 2854
spec 1440 142 2578
spec 2855 127 2856
spec 2785 17 2857
spec 2712 5 2858
spec 2646 1 2859
mp 1375 2860 2578
mp 1403 2861 2578
mp 1425 2862 2578
mp 1432 2863 2578
intro 2864
intro 2865
intro 2866
gen 2867
gen 2868
gen 2869
gen 2870
mp 2577 2578 2871
= 142 508
imp 2873 89
all 2874
imp 2875 89
= 714 142
imp 2877 89
all 2878
imp 2879 89
+ 51 311
= 1487 2881
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
imp 575 2889
imp 2890 89
imp 2891 89
imp 2880 2892
imp 2893 89
= 184 1386
imp 2895 89
all 2896
imp 2897 89
+ 576 2594
= 2899 2597
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
imp 2618 2907
imp 2908 89
imp 2909 89
imp 2898 2910
imp 2911 89
+ 438 2379
= 2378 2913
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
+ 17 2377
= 2921 2634
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
imp 2920 2929
imp 2930 89
imp 2931 89
imp 2912 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2894 2940
imp 2876 2941
+ 127 2526
= 2943 2529
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
+ 142 2528
= 2527 2951
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
imp 2950 2959
imp 2960 89
imp 2961 89
imp 2697 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 1629 2970
imp 1375 2971
all 2972
spec 1591 17 2578
spec 2973 5 2974
spec 2942 1 2975
mp 1544 2976 2578
mp 1559 2977 2578
intro 2978
gen 2979
gen 2980
mp 2570 2578 2981
spec 2567 1 2578
mp 512 2983 2578
mp 2566 2982 2984
intro 2985
mp 2573 2872 2986
intro 2987
intro 2988
gen 2989
intro 2990
+ 576 308
= 2992 2881
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
imp 575 3000
imp 3001 89
imp 3002 89
imp 1161 3003
imp 3004 89
= 7 438
imp 3006 89
all 3007
imp 3008 89
+ 576 2377
+ 51 2379
= 3010 3011
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
imp 3009 3019
imp 3020 89
imp 3021 89
imp 2052 3022
imp 3023 89
+ 17 2768
+ 307 2770
= 3025 3026
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
imp 2474 3034
imp 3035 89
imp 3036 89
imp 2504 3034
imp 3038 89
imp 3037 3039
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3024 3046
all 3047
all 3048
imp 3049 89
imp 3005 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
= 7 1914
imp 3059 89
all 3060
imp 3061 89
+ 576 2526
+ 51 2528
= 3063 3064
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
imp 3062 3072
imp 3073 89
imp 3074 89
imp 2275 3075
imp 3076 89
+ 17 2838
+ 307 2840
= 3078 3079
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
imp 2474 3087
imp 3088 89
imp 3089 89
imp 2504 3087
imp 3091 89
imp 3090 3092
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 3077 3099
all 3100
all 3101
imp 3102 89
imp 1629 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
= 714 1597
imp 3112 89
all 3113
imp 3114 89
= 7 1597
imp 3116 89
all 3117
imp 3118 89
* 1376 5
+ 161 3120
* 1376 1
+ 51 3122
= 3121 3123
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
imp 3119 3131
imp 3132 89
imp 3133 89
imp 3115 3134
imp 3135 89
+ 127 2379
= 2633 3137
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
+ 142 2377
= 3145 2380
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
imp 3144 3153
imp 3154 89
imp 3155 89
imp 3024 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 3136 3164
imp 1157 3165
+ 307 2526
= 3167 2699
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
+ 142 2526
+ 17 2528
= 3175 3176
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
imp 3174 3184
imp 3185 89
imp 3186 89
imp 3077 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 1425 3195
imp 805 3196
all 3197
spec 1652 17 2578
spec 3198 5 3199
spec 3166 1 3200
spec 1654 17 2578
mp 1544 3202 2578
mp 571 3201 3203
mp 1614 3204 2578
= 184 2059
imp 3206 89
all 3207
imp 3208 89
= 7 2059
imp 3210 89
all 3211
imp 3212 89
+ 576 2768
+ 51 2770
= 3214 3215
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
imp 3213 3223
imp 3224 89
imp 3225 89
imp 3209 3226
imp 3227 89
v n11
* 3229 5
+ 17 3230
* 3229 1
+ 307 3232
= 3231 3233
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
imp 2474 3241
imp 3242 89
imp 3243 89
imp 2504 3241
imp 3245 89
imp 3244 3246
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 3228 3253
all 3254
all 3255
imp 3256 89
imp 3024 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
= 184 2092
imp 3266 89
all 3267
imp 3268 89
= 7 2092
imp 3270 89
all 3271
imp 3272 89
+ 576 2838
+ 51 2840
= 3274 3275
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
imp 3273 3283
imp 3284 89
imp 3285 89
imp 3269 3286
imp 3287 89
v n12
* 3289 5
+ 17 3290
* 3289 1
+ 307 3292
= 3291 3293
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
imp 2474 3301
imp 3302 89
imp 3303 89
imp 2504 3301
imp 3305 89
imp 3304 3306
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3288 3313
all 3314
all 3315
imp 3316 89
imp 3077 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
= 714 438
imp 3326 89
all 3327
imp 3328 89
+ 161 2377
= 3330 3011
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
imp 3009 3338
imp 3339 89
imp 3340 89
imp 3329 3341
imp 3342 89
* 5 3229
s 3344
+ 3345 1
= 3346 1696
imp 3347 89
all 3348
imp 3349 89
+ 1701 3344
= 142 3351
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
imp 3350 3356
imp 3357 89
imp 1690 3358
imp 2052 3359
all 3360
all 3361
imp 3362 2142
imp 3363 89
imp 3364 89
imp 1671 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
imp 3373 3241
imp 3374 89
imp 3375 89
imp 3376 3246
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
imp 3228 3383
all 3384
all 3385
imp 3386 89
imp 3343 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
spec 3323 5 2578
spec 3390 1 2578
mp 1629 2578 2578
+ 127 2838
= 3396 3079
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
+ 142 2840
= 3078 3404
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 3403 3412
imp 3413 89
imp 3414 89
imp 2837 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
all 3421
= 714 2059
imp 3423 89
all 3424
imp 3425 89
+ 161 2768
= 3427 3215
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
imp 3213 3435
imp 3436 89
imp 3437 89
imp 3426 3438
imp 3439 89
= 184 2798
imp 3441 89
all 3442
imp 3443 89
= 7 2798
imp 3445 89
all 3446
imp 3447 89
* 506 3229
* 3449 5
+ 576 3450
* 3449 1
+ 51 3452
= 3451 3453
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
imp 3448 3461
imp 3462 89
imp 3463 89
imp 3444 3464
imp 3465 89
+ 127 3230
+ 438 3232
= 3467 3468
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
+ 142 3232
= 3231 3476
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
imp 3475 3484
imp 3485 89
imp 3486 89
imp 3466 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 3440 3495
imp 2716 3496
= 184 3449
imp 3498 89
all 3499
imp 3500 89
= 7 3449
imp 3502 89
all 3503
imp 3504 89
* 506 3289
* 3506 5
+ 576 3507
* 3506 1
+ 51 3509
= 3508 3510
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
imp 3505 3518
imp 3519 89
imp 3520 89
imp 3501 3521
imp 3522 89
+ 127 3290
= 3524 3293
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
+ 142 3292
= 3291 3532
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
imp 3531 3540
imp 3541 89
imp 3542 89
imp 3523 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3288 3551
imp 2789 3552
all 3553
spec 1591 438 2578
spec 3554 5 3555
spec 3497 1 3556
mp 2650 3557 2578
mp 3077 3558 2578
= 3231 3468
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
imp 3373 3567
imp 3568 89
imp 3569 89
imp 2474 3567
imp 3571 89
imp 3570 3572
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
* 5 3289
s 3580
+ 3581 1
= 3582 1696
imp 3583 89
all 3584
imp 3585 89
+ 1701 3580
= 142 3587
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
imp 3586 3592
imp 3593 89
imp 1690 3594
imp 2052 3595
all 3596
all 3597
imp 3598 2142
imp 3599 89
imp 3600 89
imp 1671 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
+ 1914 3292
= 3291 3610
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
imp 3609 3618
imp 3619 89
imp 3620 89
imp 3373 3618
imp 3622 89
imp 3621 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
v n14
* 5 3631
s 3632
+ 3633 1
= 3634 1696
imp 3635 89
all 3636
imp 3637 89
+ 1701 3632
= 142 3639
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
imp 3638 3644
imp 3645 89
imp 1690 3646
imp 2052 3647
all 3648
all 3649
imp 3650 2142
imp 3651 89
imp 3652 89
imp 1671 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
+ 17 3507
+ 307 3509
= 3662 3663
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 3661 3671
imp 3672 89
imp 3673 89
v n13
* 5 3675
s 3676
+ 3677 1
= 3678 1696
imp 3679 89
all 3680
imp 3681 89
+ 1701 3676
= 142 3683
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
imp 3682 3688
imp 3689 89
imp 1690 3690
imp 2052 3691
all 3692
all 3693
imp 3694 2142
imp 3695 89
imp 3696 89
imp 1671 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 3671
imp 3706 89
imp 3674 3707
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
all 3712
= 714 2798
imp 3714 89
all 3715
imp 3716 89
+ 161 3450
= 3718 3453
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
imp 3448 3726
imp 3727 89
imp 3728 89
imp 3717 3729
imp 3730 89
v n15
* 5 3732
s 3733
+ 3734 1
= 3735 1696
imp 3736 89
all 3737
imp 3738 89
+ 1701 3733
= 142 3740
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
imp 3739 3745
imp 3746 89
imp 1690 3747
imp 2052 3748
all 3749
all 3750
imp 3751 2142
imp 3752 89
imp 3753 89
imp 1671 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
* 506 3675
* 3763 5
+ 17 3764
* 3763 1
+ 438 3766
= 3765 3767
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
imp 3762 3775
imp 3776 89
imp 3777 89
imp 3661 3775
imp 3779 89
imp 3778 3780
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3731 3787
v n16
* 5 3789
s 3790
+ 3791 1
= 3792 1696
imp 3793 89
all 3794
imp 3795 89
+ 1701 3790
= 142 3797
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
imp 3796 3802
imp 3803 89
imp 1690 3804
imp 2052 3805
all 3806
all 3807
imp 3808 2142
imp 3809 89
imp 3810 89
imp 1671 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
* 506 3631
* 3820 5
+ 17 3821
* 3820 1
+ 307 3823
= 3822 3824
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
imp 3819 3832
imp 3833 89
imp 3834 89
imp 3762 3832
imp 3836 89
imp 3835 3837
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3523 3844
all 3845
spec 3846 5 2578
spec 3788 1 3847
mp 2837 3848 2578
* 3675 5
+ 17 3850
* 3675 1
+ 2059 3852
= 3851 3853
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
imp 3705 3861
imp 3862 89
imp 3863 89
imp 3609 3861
imp 3865 89
imp 3864 3866
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
* 3631 5
+ 17 3874
* 3631 1
+ 2092 3876
= 3875 3877
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
imp 3661 3885
imp 3886 89
imp 3887 89
imp 3705 3885
imp 3889 89
imp 3888 3890
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 2275 3595
all 3898
all 3899
imp 3900 2310
imp 3901 89
imp 3902 89
imp 1671 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
all 3912
imp 3705 89
all 3914
imp 3915 89
spec 2200 438 2578
spec 3916 5 3917
* 3732 5
+ 17 3919
* 3732 1
+ 2444 3921
= 3920 3922
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
imp 3762 3930
imp 3931 89
imp 3932 89
imp 3661 3930
imp 3934 89
imp 3933 3935
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3209 3647
all 3943
all 3944
* 2154 5
s 3946
= 714 3947
imp 3948 89
all 3949
imp 3950 89
* 1 3947
+ 3952 127
= 17 3953
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
imp 3951 3958
imp 3959 89
imp 3960 89
imp 3945 3961
imp 3962 89
imp 3963 89
imp 1671 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
imp 3972 3885
imp 3973 89
imp 3974 89
imp 3209 3691
all 3976
all 3977
imp 3978 3961
imp 3979 89
imp 3980 89
imp 1671 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 3885
imp 3990 89
imp 3975 3991
imp 3992 89
all 3993
imp 3994 89
spec 3940 17 2578
imp 2275 3691
all 3997
all 3998
imp 3999 2310
imp 4000 89
imp 4001 89
imp 1671 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 4010 3861
imp 4011 89
imp 4012 89
imp 3911 3861
imp 4014 89
imp 4013 4015
spec 3993 1 2578
mp 3911 2578 2578
+ 127 3850
= 4019 3853
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
+ 127 3852
= 3851 4027
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
+ 127 3874
+ 142 3876
= 4035 4036
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
+ 142 3874
+ 17 3876
= 4044 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
= 4035 4045
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4052 4059
imp 4043 4060
+ 142 3919
+ 127 3921
= 4062 4063
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
+ 127 3919
+ 17 3921
= 4071 4072
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
= 4062 4072
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4079 4086
imp 4070 4087
all 4088
* 3789 5
+ 142 4090
* 3789 1
+ 127 4092
= 4091 4093
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
+ 127 4090
+ 17 4092
= 4101 4102
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
= 4091 4102
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4109 4116
imp 4100 4117
all 4118
all 4119
spec 504 3229 2578
spec 4120 1 4121
spec 4089 5 4122
spec 4061 438 4123
+ 17 3852
= 4019 4125
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
= 3875 4036
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4052 4139
= 3920 4063
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 4079 4147
all 4148
spec 356 3229 2578
spec 4149 5 4150
spec 4140 1 4151
imp 2275 3647
all 4153
all 4154
imp 4155 2365
imp 4156 89
imp 4157 89
imp 1671 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 3209 3748
all 4167
all 4168
= 2583 3947
imp 4170 89
all 4171
imp 4172 89
+ 3952 307
= 17 4174
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
imp 4173 4179
imp 4180 89
imp 4181 89
imp 4169 4182
imp 4183 89
imp 4184 89
imp 1671 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 3989 4052
imp 4193 4194
imp 3269 3805
all 4196
all 4197
* 2717 5
s 4199
= 693 4200
imp 4201 89
all 4202
imp 4203 89
* 1 4200
+ 4205 142
= 17 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
imp 4204 4211
imp 4212 89
imp 4213 89
imp 4198 4214
imp 4215 89
imp 4216 89
imp 1671 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 3269 3647
all 4226
all 4227
= 714 4200
imp 4229 89
all 4230
imp 4231 89
+ 4205 127
= 17 4233
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
imp 4232 4238
imp 4239 89
imp 4240 89
imp 4228 4241
imp 4242 89
imp 4243 89
imp 1671 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 4079
imp 4225 4253
all 4254
v n17
* 5 4256
s 4257
+ 4258 1
= 4259 1696
imp 4260 89
all 4261
imp 4262 89
+ 1701 4257
= 142 4264
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
imp 4263 4269
imp 4270 89
imp 1690 4271
imp 2275 4272
all 4273
all 4274
imp 4275 2365
imp 4276 89
imp 4277 89
imp 1671 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 2275 3748
all 4287
all 4288
imp 4289 2310
imp 4290 89
imp 4291 89
imp 1671 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4300 4109
imp 4286 4301
all 4302
all 4303
+ 3229 3850
+ 2092 3852
= 4305 4306
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
+ 3289 3874
= 4314 4045
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
v n18
* 5 4322
s 4323
+ 4324 1
= 4325 1696
imp 4326 89
all 4327
imp 4328 89
+ 1701 4323
= 142 4330
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
imp 4329 4335
imp 4336 89
imp 1690 4337
imp 2275 4338
all 4339
all 4340
imp 4341 2365
imp 4342 89
imp 4343 89
imp 1671 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
* 4256 5
+ 127 4353
* 4256 1
+ 17 4355
= 4354 4356
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 2321 4363
imp 4352 4364
all 4365
all 4366
all 4367
imp 4321 4368
* 4322 5
+ 127 4370
* 4322 1
+ 17 4372
= 4371 4373
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 2321 4380
imp 2376 4381
all 4382
all 4383
all 4384
imp 4079 4385
all 4386
spec 2395 3229 2578
spec 4387 2092 4388
spec 4369 1914 4389
mp 4313 4390 2578
spec 4304 17 4391
spec 4255 5 4392
spec 4195 1 4393
mp 4166 4394 2578
mp 3911 4395 2578
mp 4132 4152 4396
mp 4034 4124 4397
+ 438 3850
= 4399 3853
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
+ 438 3852
= 4019 4407
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
+ 1914 3876
= 4044 4415
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
+ 1914 3874
= 4423 4045
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
imp 4430 4052
imp 4422 4431
+ 307 3919
= 4433 4063
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
= 4433 4072
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 4079 4447
imp 4440 4448
all 4449
spec 4120 5 4121
spec 4450 142 4451
spec 4432 438 4452
+ 127 3764
= 4454 3767
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
= 3292 3506
imp 4462 89
all 4463
imp 4464 89
= 3852 3763
imp 4466 89
all 4467
imp 4468 89
+ 142 3821
+ 17 3823
= 4470 4471
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4478 4052
imp 4469 4479
= 3876 3820
imp 4481 89
all 4482
imp 4483 89
* 506 3732
* 4485 5
+ 127 4486
* 4485 1
+ 17 4488
= 4487 4489
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
imp 4496 4079
imp 4484 4497
all 4498
= 3921 127
imp 4500 89
all 4501
imp 4502 89
imp 344 4109
imp 4503 4504
all 4505
all 4506
spec 1037 3229 2578
spec 4507 3449 4508
spec 4499 5 4509
spec 4480 142 4510
* 3229 506
= 4512 3449
spec 4463 506 2578
* 3289 506
= 4515 1
+ 3229 3229
= 1 3506
= 3506 1
+ 51 51
* 4520 3229
* 4520 3289
= 4522 1
* 51 3229
+ 4524 4524
* 51 3289
+ 4526 4526
= 4527 1
+ 3229 4524
+ 3289 4526
+ 3289 1
= 4530 4531
spec 56 3229 2578
refl 4529
law 4534
subst 4532 4524 3229 4533 4535
+ 1 4526
= 4527 4537
refl 4525
law 4539
subst 4538 4524 3229 4533 4540
subst 4528 4529 4517 4536 4541
* 4520 1
+ 55 55
= 4543 4544
+ 51 5
* 4546 1
+ 55 59
= 4547 4548
all 4549
spec 80 51 2578
spec 4550 51 4551
spec 4545 3229 4552
subst 4523 4525 4517 4542 4553
* 1 3289
= 3506 4555
= 1 4520
= 4520 1
+ 51 0
s 4559
= 4560 208
add0 51
law 4562
refl 4560
law 4564
subst 4561 4559 51 4563 4565
addS 51 0
law 4567
subst 4558 4560 506 4566 4568
refl 4520
law 4570
subst 4557 4520 506 4569 4571
refl 3449
law 4573
subst 4556 506 4520 4572 4574
subst 4519 4521 4517 4554 4575
subst 4518 3449 4517 4576 4574
* 3229 4520
* 3289 4520
= 4579 1
* 3229 51
+ 4581 4581
* 3289 51
+ 4583 4583
= 4584 1
+ 3229 4581
+ 3289 4583
= 4587 4531
spec 53 3229 2578
refl 4586
law 4590
subst 4588 4581 3229 4589 4591
+ 1 4583
= 4584 4593
refl 4582
law 4595
subst 4594 4581 3229 4589 4596
subst 4585 4586 4517 4592 4597
* 3289 246
+ 4583 3292
= 4599 4600
* 3675 8
+ 3850 3852
= 4602 4603
all 4604
spec 74 3229 2578
spec 4605 51 4606
spec 4601 51 4607
subst 4580 4582 4517 4598 4608
= 4515 3292
refl 4512
law 4611
subst 4610 506 4520 4572 4612
subst 4516 4578 4517 4609 4613
subst 4516 4517 3449 4577 4614
mp 4513 4514 4615
intro 4616
mp 4465 4511 4617
mp 4461 4618 2578
mp 4414 4453 4619
mp 4406 4620 2578
mp 4026 4398 4621
mp 3860 4018 4622
intro 4623
intro 4624
mp 4016 4017 4625
intro 4626
mp 3995 3996 4627
intro 4628
mp 3942 2578 4629
intro 4630
gen 4631
mp 3913 3918 4632
intro 4633
dne 4634
intro 4635
mp 3670 2578 2578
intro 4637
intro 4638
mp 3706 2578 4639
intro 4640
dne 4641
mp 3670 4636 4642
intro 4643
mp 3705 2578 2578
intro 4645
intro 4646
mp 3706 2578 4647
intro 4648
dne 4649
mp 3705 4644 4650
intro 4651
mp 3674 2578 2578
mp 3707 4652 4653
mp 3897 2578 4654
intro 4655
imp 4010 89
all 4657
imp 3661 89
all 4659
imp 4660 89
spec 2200 1914 2578
spec 4661 5 4662
mp 4010 2578 2578
imp 4289 2365
imp 4665 89
imp 4666 89
imp 1671 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 3209 3805
all 4676
all 4677
imp 4678 4182
imp 4679 89
imp 4680 89
imp 1671 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
imp 3972 4052
imp 4689 4690
imp 3269 4272
all 4692
all 4693
imp 4694 4214
imp 4695 89
imp 4696 89
imp 1671 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 3269 3748
all 4706
all 4707
imp 4708 4241
imp 4709 89
imp 4710 89
imp 1671 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
imp 4719 4079
imp 4705 4720
all 4721
imp 2275 3805
all 4723
all 4724
imp 4725 2310
imp 4726 89
imp 4727 89
imp 1671 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4736 4109
imp 4352 4737
all 4738
all 4739
+ 3289 3850
+ 2444 3852
= 4741 4742
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
+ 3675 3874
= 4750 4045
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
v n19
* 5 4758
s 4759
+ 4760 1
= 4761 1696
imp 4762 89
all 4763
imp 4764 89
+ 1701 4759
= 142 4766
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
imp 4765 4771
imp 4772 89
imp 1690 4773
imp 2275 4774
all 4775
all 4776
imp 4777 2365
imp 4778 89
imp 4779 89
imp 1671 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 4788 4364
all 4789
all 4790
all 4791
imp 4757 4792
spec 4387 2444 4388
spec 4793 2059 4794
mp 4749 4795 2578
spec 4740 17 4796
spec 4722 5 4797
spec 4691 1 4798
mp 4675 4799 2578
mp 4010 4800 2578
mp 4132 4152 4801
mp 4034 4124 4802
mp 4026 4803 4621
mp 3860 4664 4804
intro 4805
mp 4012 2578 4806
intro 4807
dne 4808
intro 4809
mp 4016 4017 4810
intro 4811
mp 3995 3996 4812
intro 4813
mp 3942 2578 4814
intro 4815
gen 4816
mp 4658 4663 4817
intro 4818
dne 4819
intro 4820
mp 3672 2578 4639
intro 4822
dne 4823
mp 3670 4821 4824
intro 4825
mp 3661 2578 2578
intro 4827
intro 4828
mp 3672 2578 4829
intro 4830
dne 4831
mp 3661 4826 4832
intro 4833
mp 3673 4834 2578
mp 3897 2578 4835
intro 4836
mp 3674 4656 4837
intro 4838
dne 4839
mp 3897 2578 4840
intro 4841
gen 4842
mp 3710 2578 4843
intro 4844
dne 4845
mp 3873 2578 4846
intro 4847
gen 4848
mp 3713 3849 4849
intro 4850
dne 4851
intro 4852
mp 3411 2578 2578
intro 4854
intro 4855
mp 3413 2578 4856
intro 4857
dne 4858
mp 3411 4853 4859
intro 4860
mp 3403 2578 2578
intro 4862
intro 4863
mp 3413 2578 4864
intro 4865
dne 4866
mp 3403 4861 4867
intro 4868
mp 3414 2578 2578
intro 4870
intro 4871
mp 3416 2578 4872
intro 4873
dne 4874
mp 3414 4869 4875
intro 4876
mp 2837 2578 2578
intro 4878
intro 4879
mp 3416 2578 4880
intro 4881
dne 4882
mp 2837 4877 4883
intro 4884
mp 3417 4885 2578
mp 3630 2578 4886
intro 4887
gen 4888
mp 3419 2578 4889
intro 4890
dne 4891
mp 3579 2578 4892
intro 4893
gen 4894
mp 3422 3559 4895
intro 4896
dne 4897
intro 4898
gen 4899
gen 4900
mp 3102 3395 4901
intro 4902
mp 3105 3394 4903
intro 4904
mp 3392 3393 4905
intro 4906
intro 4907
mp 1636 2578 2578
intro 4909
intro 4910
mp 1638 2578 4911
intro 4912
dne 4913
mp 1636 4908 4914
intro 4915
mp 1432 2578 2578
intro 4917
intro 4918
mp 1638 2578 4919
intro 4920
dne 4921
mp 1432 4916 4922
intro 4923
mp 1639 2578 2578
intro 4925
intro 4926
mp 1641 2578 4927
intro 4928
dne 4929
mp 1639 4924 4930
intro 4931
intro 3395
intro 4933
mp 1641 2578 4934
intro 4935
dne 4936
mp 1629 4932 4937
intro 4938
mp 1642 4939 2578
mp 3325 2578 4940
intro 4941
gen 4942
mp 1644 2578 4943
intro 4944
dne 4945
mp 3265 2578 4946
intro 4947
gen 4948
mp 1647 3205 4949
intro 4950
dne 4951
intro 4952
mp 2516 2578 2578
intro 4954
intro 4955
mp 2518 2578 4956
intro 4957
dne 4958
mp 2516 4953 4959
intro 4960
mp 1614 2578 2578
intro 4962
intro 4963
mp 2518 2578 4964
intro 4965
dne 4966
mp 1614 4961 4967
intro 4968
mp 2519 4969 2578
mp 3111 2578 4970
intro 4971
gen 4972
mp 2521 2578 4973
intro 4974
dne 4975
mp 3058 2578 4976
intro 4977
gen 4978
mp 2524 2578 4979
intro 4980
dne 4981
intro 4982
mp 2562 2578 4983
= 184 1597
imp 4985 89
all 4986
imp 4987 89
+ 576 3120
= 4989 3123
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
imp 3119 4997
imp 4998 89
imp 4999 89
imp 4988 5000
imp 5001 89
+ 17 2729
+ 307 2731
= 5003 5004
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
imp 2474 5012
imp 5013 89
imp 5014 89
imp 2504 5012
imp 5016 89
imp 5015 5017
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 2912 5024
all 5025
all 5026
imp 5027 89
imp 5002 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
+ 17 2799
+ 307 2801
= 5037 5038
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
imp 2474 5046
imp 5047 89
imp 5048 89
imp 2504 5046
imp 5050 89
imp 5049 5051
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 2697 5058
all 5059
all 5060
imp 5061 89
imp 1425 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
+ 17 3450
+ 307 3452
= 5071 5072
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
imp 2474 5080
imp 5081 89
imp 5082 89
imp 2504 5080
imp 5084 89
imp 5083 5085
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
imp 2767 5092
all 5093
all 5094
imp 5095 89
imp 2912 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
imp 2474 3671
imp 5105 89
imp 5106 89
imp 2504 3671
imp 5108 89
imp 5107 5109
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 2837 5116
all 5117
all 5118
imp 5119 89
imp 2697 5120
imp 5121 89
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
+ 1252 1387
= 5129 1390
imp 5130 89
all 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 1407 5137
imp 5138 89
imp 5139 89
imp 1411 5140
imp 5141 89
imp 3373 5080
imp 5143 89
imp 5144 89
imp 5145 5085
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 2767 5152
all 5153
all 5154
imp 5155 89
imp 2632 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
spec 5126 5 2578
spec 5159 1 2578
mp 1425 2578 2578
+ 142 2838
+ 17 2840
= 5165 5166
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
imp 2848 5174
imp 5175 89
imp 5176 89
imp 3288 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
all 5183
= 246 1914
imp 5185 89
all 5186
imp 5187 89
= 246 2059
imp 5189 89
all 5190
imp 5191 89
+ 161 2729
= 5193 2732
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
imp 2753 5201
imp 5202 89
imp 5203 89
imp 2726 5204
imp 5205 89
= 184 2444
imp 5207 89
all 5208
imp 5209 89
= 7 2444
imp 5211 89
all 5212
imp 5213 89
+ 576 3230
+ 51 3232
= 5215 5216
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
imp 5214 5224
imp 5225 89
imp 5226 89
imp 5210 5227
imp 5228 89
+ 438 3230
+ 127 3232
= 5230 5231
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
+ 142 3230
+ 17 3232
= 5239 5240
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
imp 5238 5248
imp 5249 89
imp 5250 89
imp 5229 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
imp 5206 5259
imp 5192 5260
= 246 2092
imp 5262 89
all 5263
imp 5264 89
= 184 3229
imp 5266 89
all 5267
imp 5268 89
= 7 3229
imp 5270 89
all 5271
imp 5272 89
+ 576 3290
+ 51 3292
= 5274 5275
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
imp 5273 5283
imp 5284 89
imp 5285 89
imp 5269 5286
imp 5287 89
+ 307 3290
+ 127 3292
= 5289 5290
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
+ 142 3290
+ 17 3292
= 5298 5299
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
imp 5297 5307
imp 5308 89
imp 5309 89
imp 5288 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
all 5316
imp 5317 89
imp 2837 5318
imp 5265 5319
all 5320
spec 1652 438 2578
spec 5321 5 5322
spec 5261 1 5323
spec 1654 438 2578
mp 2650 5325 2578
mp 5188 5324 5326
mp 2697 5327 2578
+ 438 3452
= 5071 5329
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
imp 3373 5337
imp 5338 89
imp 5339 89
imp 2474 5337
imp 5341 89
imp 5340 5342
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
+ 1914 3509
= 3662 5350
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 3609 5358
imp 5359 89
imp 5360 89
imp 3373 5358
imp 5362 89
imp 5361 5363
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 3661 3301
imp 5371 89
imp 5372 89
imp 3705 3301
imp 5374 89
imp 5373 5375
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
all 5380
= 714 2444
imp 5382 89
all 5383
imp 5384 89
+ 161 3230
= 5386 5216
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
imp 5214 5394
imp 5395 89
imp 5396 89
imp 5385 5397
imp 5398 89
= 3851 4407
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
all 5404
imp 5405 89
imp 5406 89
imp 3762 5407
imp 5408 89
imp 5409 89
imp 3661 5407
imp 5411 89
imp 5410 5412
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5399 5419
+ 307 3876
= 3875 5421
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
imp 3819 5429
imp 5430 89
imp 5431 89
imp 3762 5429
imp 5433 89
imp 5432 5434
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5288 5441
all 5442
spec 5443 5 2578
spec 5420 1 5444
mp 3288 5445 2578
+ 2059 3766
= 3765 5447
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
imp 3705 5455
imp 5456 89
imp 5457 89
imp 3609 5455
imp 5459 89
imp 5458 5460
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
+ 2092 3823
= 3822 5468
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
imp 3661 5476
imp 5477 89
imp 5478 89
imp 3705 5476
imp 5480 89
imp 5479 5481
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
+ 17 4486
+ 2444 4488
= 5489 5490
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
imp 5497 89
imp 3762 5498
imp 5499 89
imp 5500 89
imp 3661 5498
imp 5502 89
imp 5501 5503
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 3972 5476
imp 5511 89
imp 5512 89
imp 3989 5476
imp 5514 89
imp 5513 5515
imp 5516 89
all 5517
imp 5518 89
spec 5508 17 2578
imp 4010 5455
imp 5521 89
imp 5522 89
imp 3911 5455
imp 5524 89
imp 5523 5525
spec 5517 1 2578
= 507 3506
imp 5528 89
all 5529
imp 5530 89
= 3852 5
imp 5532 89
all 5533
imp 5534 89
= 3766 5
imp 5536 89
all 5537
imp 5538 89
imp 5535 5539
imp 685 5540
all 5541
imp 5542 89
imp 4465 5543
imp 5544 89
imp 5545 89
imp 5531 5546
imp 5547 89
+ 2059 507
= 514 5549
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
+ 127 513
+ 2092 507
= 5557 5558
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
= 4035 3877
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
= 3876 5
imp 5573 89
all 5574
imp 5575 89
imp 5576 261
imp 685 5577
all 5578
imp 5579 89
imp 5535 5580
imp 5581 89
imp 5582 89
imp 685 5583
imp 5584 89
+ 127 69
+ 2092 70
= 5586 5587
imp 5588 89
all 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
imp 5585 5594
imp 5572 5595
imp 5565 5596
+ 142 513
+ 127 507
= 5598 5599
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
all 5604
imp 5605 89
= 3921 5
imp 5607 89
all 5608
imp 5609 89
imp 5610 261
imp 685 5611
all 5612
imp 5613 89
imp 5576 5614
imp 5615 89
imp 5616 89
imp 685 5617
imp 5618 89
imp 5619 475
imp 4070 5620
imp 5606 5621
all 5622
= 4092 5
imp 5624 89
all 5625
imp 5626 89
imp 5627 261
imp 685 5628
all 5629
imp 5630 89
imp 5610 5631
imp 5632 89
imp 5633 89
imp 685 5634
imp 5635 89
imp 5636 475
imp 4100 5637
imp 5606 5638
all 5639
all 5640
imp 685 458
all 5642
imp 5643 89
imp 427 5644
imp 5645 89
imp 5646 89
imp 685 5647
imp 5648 89
imp 5649 475
imp 328 5650
imp 5606 5651
all 5652
all 5653
all 5654
spec 482 506 2578
spec 5655 3229 5656
spec 5641 1 5657
spec 5623 438 5658
spec 5597 3449 5659
+ 51 513
= 5661 5549
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
= 5557 515
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
+ 17 507
= 5661 5676
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
= 5557 5676
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 5683 5690
imp 5675 5691
= 5598 5676
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
imp 5690 5699
imp 5606 5700
all 5701
all 5702
spec 504 506 2578
spec 5703 1 5704
spec 5702 51 5705
spec 5692 438 5706
imp 2275 2412
all 5708
all 5709
= 1656 2296
imp 5711 89
all 5712
imp 5713 89
+ 2301 51
= 17 5715
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
imp 5714 5720
imp 5721 89
imp 5722 89
imp 5710 5723
imp 5724 89
imp 5725 89
imp 1671 5726
imp 5727 89
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
all 5732
imp 5733 89
= 693 3947
imp 5735 89
all 5736
imp 5737 89
+ 3952 142
= 17 5739
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
imp 5738 5744
imp 5745 89
imp 5746 89
imp 3978 5747
imp 5748 89
imp 5749 89
imp 1671 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
imp 3209 2412
all 5759
all 5760
imp 5761 3961
imp 5762 89
imp 5763 89
imp 1671 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 5772 5690
imp 5758 5773
imp 4228 4214
imp 5775 89
imp 5776 89
imp 1671 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 3269 2412
all 5786
all 5787
imp 5788 4241
imp 5789 89
imp 5790 89
imp 1671 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5799 5690
imp 5785 5800
all 5801
imp 5710 2310
imp 5803 89
imp 5804 89
imp 1671 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 5813 5690
imp 4675 5814
all 5815
all 5816
+ 2092 513
= 5818 515
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
+ 2444 513
= 5826 5676
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 4725 2365
imp 5834 89
imp 5835 89
imp 1671 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 2321 5690
imp 5844 5845
all 5846
all 5847
all 5848
imp 5833 5849
imp 2376 5845
all 5851
all 5852
all 5853
imp 5690 5854
all 5855
spec 2395 506 2578
spec 5856 1914 5857
spec 5850 51 5858
spec 523 1914 2578
= 59 2092
imp 5861 89
all 5862
imp 5863 89
imp 5864 1020
all 5865
imp 5866 2716
imp 2716 5866
imp 5868 89
imp 5867 5869
spec 1027 1914 2578
mp 5867 2578 2578
intro 5872
intro 5873
mp 5870 5871 5874
intro 5875
dne 5876
* 2092 2444
+ 5878 513
= 5879 515
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
* 2444 3229
+ 5887 69
= 5888 1041
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
= 59 2444
imp 5896 89
all 5897
imp 5898 89
imp 5899 966
all 5900
imp 5895 5901
* 127 3289
+ 5903 69
= 5904 1041
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 5911 968
all 5912
spec 1051 2059 2578
spec 5913 1914 5914
spec 5902 506 5915
+ 5878 3764
+ 51 3766
= 5917 5918
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
= 507 3763
imp 5926 89
all 5927
imp 5928 89
+ 5887 3821
= 5930 4471
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
+ 5887 513
= 5938 5676
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 5937 5945
imp 5929 5946
= 507 3820
imp 5948 89
all 5949
imp 5950 89
imp 4496 5690
imp 5951 5952
all 5953
* 1914 2059
= 507 127
imp 5956 89
all 5957
imp 5958 89
imp 344 5690
imp 5959 5960
all 5961
all 5962
spec 1037 506 2578
spec 5963 3449 5964
spec 5954 5955 5965
spec 5947 51 5966
= 3449 3449
spec 5529 3229 2578
mp 5968 5969 4574
intro 5970
mp 5531 5967 5971
s 2092
+ 5973 1
= 5974 3506
imp 5975 89
all 5976
imp 5977 89
imp 5925 89
imp 5978 5979
s 2059
+ 5981 1
= 5982 3506
imp 5983 89
all 5984
imp 5985 89
imp 5980 89
imp 5987 89
imp 5986 5988
mp 5987 2578 2578
intro 5990
intro 5991
mp 5989 2578 5992
intro 5993
dne 5994
mp 5925 2578 2578
intro 5996
intro 5997
mp 5980 5995 5998
intro 5999
dne 6000
mp 5925 5972 6001
mp 5886 5916 6002
mp 5866 5877 6003
mp 2716 5860 6004
mp 5825 5859 6005
spec 5817 17 6006
spec 5802 1 6007
spec 5774 51 6008
mp 3911 6009 2578
spec 2442 17 2578
mp 5734 6010 6011
mp 522 5707 6012
+ 2059 513
= 6014 515
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
= 5818 5676
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
= 514 5558
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 6028 6035
= 514 5599
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
imp 5690 6043
all 6044
spec 356 506 2578
spec 6045 438 6046
spec 6036 51 6047
spec 523 438 2578
= 59 2059
imp 6050 89
all 6051
imp 6052 89
imp 6053 1020
all 6054
imp 6055 2650
imp 2650 6055
imp 6057 89
imp 6056 6058
spec 1027 438 2578
mp 6056 2578 2578
intro 6061
intro 6062
mp 6059 6060 6063
intro 6064
dne 6065
* 2059 1914
+ 6067 513
= 6068 515
imp 6069 89
all 6070
imp 6071 89
imp 6072 89
all 6073
imp 6074 89
* 2092 2059
+ 6076 69
= 6077 1041
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
all 6082
imp 6083 89
imp 5864 966
all 6085
imp 6084 6086
* 127 2092
+ 6088 69
= 6089 1041
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6096 968
all 6097
spec 1051 307 2578
spec 6098 438 6099
spec 6087 506 6100
+ 6067 3764
= 6102 5918
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
+ 6076 3821
= 6110 4471
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
+ 6076 513
= 6118 5676
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 6117 6125
imp 5929 6126
spec 5954 2592 5965
spec 6127 51 6128
mp 5531 6129 5971
= 2651 3506
imp 6131 89
all 6132
imp 6133 89
imp 6109 89
imp 6134 6135
= 2718 3506
imp 6137 89
all 6138
imp 6139 89
imp 6136 89
imp 6141 89
imp 6140 6142
mp 6141 2578 2578
intro 6144
intro 6145
mp 6143 2578 6146
intro 6147
dne 6148
mp 6109 2578 2578
intro 6150
intro 6151
mp 6136 6149 6152
intro 6153
dne 6154
mp 6109 6130 6155
mp 6075 6101 6156
mp 6055 6066 6157
mp 2650 6049 6158
mp 6021 6048 6159
mp 5668 6013 6160
mp 5556 5660 6161
imp 4169 3961
imp 6163 89
imp 6164 89
imp 1671 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
imp 6173 4059
imp 5758 6174
imp 4198 4241
imp 6176 89
imp 6177 89
imp 1671 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
imp 6186 4079
imp 5785 6187
all 6188
imp 4275 2310
imp 6190 89
imp 6191 89
imp 1671 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 6200 4109
imp 4675 6201
all 6202
all 6203
+ 2092 3850
+ 3229 3852
= 6205 6206
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
all 6211
imp 6212 89
+ 2444 3874
= 6214 4045
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
imp 5844 4364
all 6222
all 6223
all 6224
imp 6221 6225
spec 4387 1914 4388
spec 6226 2092 6227
mp 6213 6228 2578
spec 6204 17 6229
spec 6189 1 6230
spec 6175 5 6231
mp 3911 6232 2578
mp 4166 6233 2578
mp 4034 4124 6234
mp 4414 4453 2578
+ 2059 3850
= 6237 4407
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
all 6242
imp 6243 89
+ 2092 3874
= 6245 4045
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
imp 6252 3884
spec 4149 438 4150
spec 6253 142 6254
mp 6244 6255 2578
mp 4406 6236 6256
mp 4026 6235 6257
mp 3860 6162 6258
= 59 3675
imp 6260 89
all 6261
imp 6262 89
imp 6263 672
imp 1011 6264
all 6265
= 507 513
imp 6267 89
all 6268
imp 6269 89
= 59 513
imp 6271 89
all 6272
imp 6273 89
* 506 17
* 6275 1
= 6276 5
imp 6277 89
all 6278
imp 6279 89
imp 261 6280
imp 685 6281
all 6282
imp 6283 89
imp 6274 6284
imp 6285 89
imp 6286 89
imp 6270 6287
imp 6288 89
imp 1013 6289
spec 1370 506 2578
spec 6290 3229 6291
= 3289 508
imp 6293 89
all 6294
imp 6295 89
imp 6266 6296
imp 6296 6266
imp 6298 89
imp 6297 6299
spec 1018 3229 2578
mp 6298 2578 2578
intro 6302
intro 6303
mp 6300 6301 6304
intro 6305
dne 6306
mp 6296 6307 2578
mp 6266 6292 6308
mp 5548 6259 6309
mp 5454 4018 6310
intro 6311
intro 6312
mp 5526 5527 6313
intro 6314
mp 5519 5520 6315
intro 6316
mp 5510 2578 6317
intro 6318
gen 6319
mp 3913 3918 6320
intro 6321
dne 6322
intro 6323
mp 3300 2578 2578
intro 6325
intro 6326
mp 5374 2578 6327
intro 6328
dne 6329
mp 3300 6324 6330
intro 6331
mp 5374 2578 4647
intro 6333
dne 6334
mp 3705 6332 6335
intro 6336
mp 5373 2578 2578
mp 5375 6337 6338
mp 5488 2578 6339
intro 6340
imp 3945 5747
imp 6342 89
imp 6343 89
imp 1671 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 6352 5773
imp 4708 4214
imp 6354 89
imp 6355 89
imp 1671 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 6364 5800
all 6365
imp 5844 5814
all 6367
all 6368
= 5826 515
imp 6370 89
all 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
+ 3229 513
= 6377 5676
imp 6378 89
all 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
imp 4286 5845
all 6385
all 6386
all 6387
imp 6384 6388
spec 5856 2059 5857
spec 6389 51 6390
spec 523 2059 2578
imp 5899 1020
all 6393
imp 6394 2789
imp 2789 6394
imp 6396 89
imp 6395 6397
spec 1027 2059 2578
mp 6395 2578 2578
intro 6400
intro 6401
mp 6398 6399 6402
intro 6403
dne 6404
* 2444 2092
+ 6406 513
= 6407 515
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
* 3229 2444
+ 6415 69
= 6416 1041
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
= 59 3229
imp 6424 89
all 6425
imp 6426 89
imp 6427 966
all 6428
imp 6423 6429
* 127 3229
+ 6431 69
= 6432 1041
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
imp 6439 968
all 6440
spec 1051 1914 2578
spec 6441 2059 6442
spec 6430 506 6443
+ 6406 3764
= 6445 5918
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
+ 6415 3821
= 6453 4471
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
all 6458
imp 6459 89
+ 6415 513
= 6461 5676
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 6460 6468
imp 5929 6469
spec 5954 6067 5965
spec 6470 51 6471
mp 5531 6472 5971
imp 6452 89
imp 5986 6474
imp 6475 89
imp 6476 89
imp 5978 6477
mp 6476 2578 2578
intro 6479
intro 6480
mp 6478 2578 6481
intro 6482
dne 6483
mp 6452 2578 2578
intro 6485
intro 6486
mp 6475 6484 6487
intro 6488
dne 6489
mp 6452 6473 6490
mp 6414 6444 6491
mp 6394 6405 6492
mp 2789 6392 6493
mp 6376 6391 6494
spec 6369 17 6495
spec 6366 1 6496
spec 6353 51 6497
mp 4010 6498 2578
mp 5734 6499 6011
mp 522 5707 6500
mp 5668 6501 6160
mp 5556 5660 6502
imp 4678 3961
imp 6504 89
imp 6505 89
imp 1671 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
all 6512
imp 6513 89
imp 6514 4059
imp 6352 6515
imp 4694 4241
imp 6517 89
imp 6518 89
imp 1671 6519
imp 6520 89
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
all 6525
imp 6526 89
imp 6527 4079
imp 6364 6528
all 6529
imp 4341 2310
imp 6531 89
imp 6532 89
imp 1671 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
all 6539
imp 6540 89
imp 6541 4109
imp 5844 6542
all 6543
all 6544
+ 2444 3850
+ 3289 3852
= 6546 6547
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
+ 3229 3874
= 6555 4045
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
all 6560
imp 6561 89
imp 4286 4364
all 6563
all 6564
all 6565
imp 6562 6566
spec 4387 2059 4388
spec 6567 2444 6568
mp 6554 6569 2578
spec 6545 17 6570
spec 6530 1 6571
spec 6516 5 6572
mp 4010 6573 2578
mp 4675 6574 2578
mp 4034 4124 6575
mp 4026 6576 6257
mp 3860 6503 6577
mp 5548 6578 6309
mp 5454 4664 6579
intro 6580
mp 5522 2578 6581
intro 6582
dne 6583
intro 6584
mp 5526 5527 6585
intro 6586
mp 5519 5520 6587
intro 6588
mp 5510 2578 6589
intro 6590
gen 6591
mp 4658 4663 6592
intro 6593
dne 6594
intro 6595
mp 5371 2578 6327
intro 6597
dne 6598
mp 3300 6596 6599
intro 6600
mp 5371 2578 4829
intro 6602
dne 6603
mp 3661 6601 6604
intro 6605
mp 5372 6606 2578
mp 5488 2578 6607
intro 6608
mp 5373 6341 6609
intro 6610
dne 6611
mp 5488 2578 6612
intro 6613
gen 6614
mp 5378 2578 6615
intro 6616
dne 6617
mp 5467 2578 6618
intro 6619
gen 6620
mp 5381 5446 6621
intro 6622
dne 6623
intro 6624
mp 5173 2578 2578
intro 6626
intro 6627
mp 5175 2578 6628
intro 6629
dne 6630
mp 5173 6625 6631
intro 6632
mp 2848 2578 2578
intro 6634
intro 6635
mp 5175 2578 6636
intro 6637
dne 6638
mp 2848 6633 6639
intro 6640
mp 5176 2578 2578
intro 6642
intro 6643
mp 5178 2578 6644
intro 6645
dne 6646
mp 5176 6641 6647
intro 6648
mp 3288 2578 2578
intro 6650
intro 6651
mp 5178 2578 6652
intro 6653
dne 6654
mp 3288 6649 6655
intro 6656
mp 5179 6657 2578
mp 5370 2578 6658
intro 6659
gen 6660
mp 5181 2578 6661
intro 6662
dne 6663
mp 5349 2578 6664
intro 6665
gen 6666
mp 5184 5328 6667
intro 6668
dne 6669
intro 6670
gen 6671
gen 6672
mp 5061 5164 6673
intro 6674
mp 5064 5163 6675
intro 6676
mp 5161 5162 6677
intro 6678
intro 6679
mp 1422 2578 2578
intro 6681
intro 6682
mp 1424 2578 6683
intro 6684
dne 6685
mp 1411 2578 2578
intro 6687
intro 6688
mp 1421 6686 6689
intro 6690
dne 6691
mp 1411 2578 6692
mp 1407 2578 2578
intro 6694
intro 6695
mp 1424 2578 6696
intro 6697
dne 6698
mp 1407 2578 6699
+ 17 2594
= 6701 2597
imp 6702 89
all 6703
imp 6704 89
imp 6705 89
all 6706
imp 6707 89
* 1 17
= 70 6709
spec 66 5 2578
spec 6710 1 6711
mp 1419 2578 2578
intro 6713
intro 6714
mp 1421 6686 6715
intro 6716
dne 6717
subst 6708 59 64 6712 6718
mp 5136 6700 6719
intro 6720
mp 5139 6693 6721
intro 6722
mp 5142 6680 6723
intro 6724
mp 1575 2578 2578
intro 6726
intro 6727
mp 1577 2578 6728
intro 6729
dne 6730
mp 1575 6725 6731
intro 6732
mp 1567 2578 2578
intro 6734
intro 6735
mp 1577 2578 6736
intro 6737
dne 6738
mp 1567 6733 6739
intro 6740
mp 1578 2578 2578
intro 6742
intro 6743
mp 1580 2578 6744
intro 6745
dne 6746
mp 1578 6741 6747
intro 6748
intro 5164
intro 6750
mp 1580 2578 6751
intro 6752
dne 6753
mp 1425 6749 6754
intro 6755
mp 1581 6756 2578
mp 5128 2578 6757
intro 6758
gen 6759
mp 1583 2578 6760
intro 6761
dne 6762
mp 5104 2578 6763
intro 6764
gen 6765
mp 1586 2978 6766
intro 6767
dne 6768
intro 6769
mp 2552 2578 2578
intro 6771
intro 6772
mp 2554 2578 6773
intro 6774
dne 6775
mp 2552 6770 6776
intro 6777
mp 1559 2578 2578
intro 6779
intro 6780
mp 2554 2578 6781
intro 6782
dne 6783
mp 1559 6778 6784
intro 6785
mp 2555 6786 2578
mp 5070 2578 6787
intro 6788
gen 6789
mp 2557 2578 6790
intro 6791
dne 6792
mp 5036 2578 6793
intro 6794
gen 6795
mp 2560 2578 6796
intro 6797
dne 6798
intro 6799
mp 2563 4984 6800
intro 6801
intro 6802
gen 6803
mp 2568 2991 6804
intro 6805
= 184 694
imp 6807 89
all 6808
imp 6809 89
imp 6810 2412
all 6811
all 6812
s 532
* 6814 5
s 6815
= 1656 6816
imp 6817 89
all 6818
imp 6819 89
* 1 6816
+ 6821 51
= 17 6822
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
imp 6820 6827
imp 6828 89
imp 6829 89
imp 6813 6830
imp 6831 89
imp 6832 89
imp 1671 6833
imp 6834 89
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
imp 2442 6841
all 6842
imp 1675 2412
all 6844
all 6845
imp 6846 1714
imp 6847 89
imp 6848 89
imp 1671 6849
imp 6850 89
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
ind 2442
spec 1725 51 2578
mp 6857 6858 6859
imp 2158 2412
all 6861
all 6862
imp 6863 2260
imp 6864 89
imp 6865 89
imp 1671 6866
imp 6867 89
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
all 6872
imp 6873 89
* 51 51
spec 56 51 2578
imp 2052 2412
all 6877
all 6878
imp 6879 2142
imp 6880 89
imp 6881 89
imp 1671 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
* 127 51
s 6891
+ 6892 1
= 6893 2167
imp 6894 89
all 6895
imp 6896 89
+ 2172 6891
= 17 6898
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
imp 6897 6903
imp 6904 89
imp 6905 89
imp 6863 6906
imp 6907 89
imp 6908 89
imp 1671 6909
imp 6910 89
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 6890 6917
all 6918
spec 2195 51 2578
spec 6919 1 6920
spec 6918 51 6921
mp 2442 6922 2578
subst 6874 6875 51 6876 6923
intro 6924
gen 6925
mp 6843 6860 6926
mp 2443 6806 6927
intro 6928
= 184 2717
imp 6930 89
all 6931
imp 6932 89
imp 6933 2349
all 6934
all 6935
s 694
* 6937 5
s 6938
= 693 6939
imp 6940 89
all 6941
imp 6942 89
* 1 6939
+ 6944 142
= 17 6945
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
imp 6943 6950
imp 6951 89
imp 6952 89
imp 6936 6953
imp 6954 89
imp 6955 89
imp 1671 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
imp 6933 2291
all 6965
all 6966
= 714 6939
imp 6968 89
all 6969
imp 6970 89
+ 6944 127
= 17 6972
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
imp 6971 6977
imp 6978 89
imp 6979 89
imp 6967 6980
imp 6981 89
imp 6982 89
imp 1671 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
all 6989
imp 6990 89
imp 6991 2387
imp 6964 6992
all 6993
all 6994
imp 2391 6995
all 6996
imp 1675 2291
all 6998
all 6999
= 693 1658
imp 7001 89
all 7002
imp 7003 89
+ 1663 142
= 17 7005
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
imp 7004 7010
imp 7011 89
imp 7012 89
imp 7000 7013
imp 7014 89
imp 7015 89
imp 1671 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 1675 2138
all 7025
all 7026
imp 7027 2233
imp 7028 89
imp 7029 89
imp 1671 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
imp 7038 1523
imp 7024 7039
all 7040
all 7041
ind 2391
imp 7000 2233
imp 7044 89
imp 7045 89
imp 1671 7046
imp 7047 89
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
all 7052
imp 7053 89
imp 7054 672
spec 2246 17 2578
spec 7055 1 7056
mp 7038 7057 2578
refl 1
law 7059
subst 650 1 51 7058 7060
= 2921 3011
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
all 7066
imp 7067 89
imp 1675 2349
all 7069
all 7070
imp 7071 2233
imp 7072 89
imp 7073 89
imp 1671 7074
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
imp 7079 89
all 7080
imp 7081 89
imp 7082 672
spec 2246 127 2578
spec 7083 5 7084
mp 7024 7085 2578
refl 5
law 7087
subst 627 5 51 7086 7088
= 2921 2380
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
spec 780 142 2578
spec 7096 51 7097
subst 7068 51 5 7089 7098
subst 3152 51 1 7061 7099
intro 7100
intro 7101
gen 7102
gen 7103
mp 7042 7043 7104
imp 3209 2460
all 7106
all 7107
imp 7108 3961
imp 7109 89
imp 7110 89
imp 1671 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
* 1 307
= 17 7120
imp 7121 89
imp 7119 7122
imp 7123 89
imp 7124 89
all 7125
= 184 5981
imp 7127 89
all 7128
imp 7129 89
imp 7130 2460
all 7131
all 7132
s 2154
* 7134 5
s 7135
= 714 7136
imp 7137 89
all 7138
imp 7139 89
* 1 7136
+ 7141 127
= 17 7142
imp 7143 89
all 7144
imp 7145 89
imp 7146 89
imp 7140 7147
imp 7148 89
imp 7149 89
imp 7133 7150
imp 7151 89
imp 7152 89
imp 1671 7153
imp 7154 89
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
imp 3269 3359
all 7162
all 7163
imp 7164 4241
imp 7165 89
imp 7166 89
imp 1671 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
* 1 438
= 5 7176
imp 7177 89
imp 7175 7178
imp 7179 89
imp 7180 89
all 7181
imp 7182 89
imp 7161 7183
imp 2158 3359
all 7185
all 7186
imp 7187 2260
imp 7188 89
imp 7189 89
imp 1671 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
* 1 1914
= 5 7199
imp 7200 89
imp 3911 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
imp 7198 7206
all 7207
spec 2332 142 2578
spec 7208 17 7209
spec 7184 5 7210
mp 6964 7211 2578
= 3175 2699
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
imp 3269 2460
all 7220
all 7221
imp 7222 4241
imp 7223 89
imp 7224 89
imp 1671 7225
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
imp 7230 89
all 7231
imp 7232 89
imp 7233 7122
imp 7234 89
imp 7235 89
all 7236
imp 7130 2349
all 7238
all 7239
= 693 7136
imp 7241 89
all 7242
imp 7243 89
+ 7141 142
= 17 7245
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
imp 7244 7250
imp 7251 89
imp 7252 89
imp 7240 7253
imp 7254 89
imp 7255 89
imp 1671 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
= 184 5973
imp 7265 89
all 7266
imp 7267 89
imp 7268 2460
all 7269
all 7270
s 2717
* 7272 5
s 7273
= 714 7274
imp 7275 89
all 7276
imp 7277 89
* 1 7274
+ 7279 127
= 17 7280
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
imp 7278 7285
imp 7286 89
imp 7287 89
imp 7271 7288
imp 7289 89
imp 7290 89
imp 1671 7291
imp 7292 89
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
all 7297
imp 7298 89
imp 5210 3359
all 7300
all 7301
* 5981 5
s 7303
= 714 7304
imp 7305 89
all 7306
imp 7307 89
* 1 7304
+ 7309 127
= 17 7310
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
imp 7308 7315
imp 7316 89
imp 7317 89
imp 7302 7318
imp 7319 89
imp 7320 89
imp 1671 7321
imp 7322 89
imp 7323 89
all 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
imp 7329 7178
imp 7330 89
imp 7331 89
all 7332
imp 7333 89
imp 7299 7334
spec 7208 127 7209
spec 7335 5 7336
mp 7264 7337 2578
+ 307 2768
+ 142 2770
= 7339 7340
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
+ 438 2838
= 7348 5166
imp 7349 89
all 7350
imp 7351 89
imp 7352 89
all 7353
imp 7354 89
refl 17
law 7356
subst 608 17 7120 2578 7357
* 127 2059
+ 7359 2840
= 3078 7360
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
all 7365
imp 7366 89
= 1 142
refl 127
law 7369
subst 7368 127 2202 2578 7370
+ 1914 2770
= 2769 7372
imp 7373 89
all 7374
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
+ 127 2768
+ 17 2770
= 7380 7381
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
= 5165 2841
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
+ 2092 2838
= 7396 5166
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
all 7401
imp 7402 89
* 142 2092
+ 7404 2838
+ 576 2840
= 7405 7406
imp 7407 89
all 7408
imp 7409 89
imp 7410 89
all 7411
imp 7412 89
imp 7403 7413
imp 7395 7414
+ 307 3230
= 7416 3476
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
= 3467 5240
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
+ 1524 3230
+ 161 3232
= 7431 7432
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
all 7437
imp 7438 89
imp 7430 7439
imp 7423 7440
all 7441
+ 438 3290
= 7443 3532
imp 7444 89
all 7445
imp 7446 89
imp 7447 89
all 7448
imp 7449 89
= 3524 5299
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
* 438 127
+ 7458 3290
+ 161 3292
= 7459 7460
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
all 7465
imp 7466 89
imp 7457 7467
imp 7450 7468
all 7469
all 7470
+ 307 3850
+ 142 3852
= 7472 7473
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
+ 1524 3850
+ 161 3852
= 7481 7482
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
all 7487
imp 7488 89
imp 4132 7489
imp 7480 7490
all 7491
all 7492
all 7493
spec 1539 1914 2578
spec 7494 5 7495
spec 7471 1 7496
spec 7442 438 7497
spec 7415 307 7498
imp 7164 4214
imp 7500 89
imp 7501 89
imp 1671 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
all 7508
imp 7509 89
imp 5210 3595
all 7511
all 7512
= 2583 7304
imp 7514 89
all 7515
imp 7516 89
+ 7309 307
= 17 7518
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
imp 7517 7523
imp 7524 89
imp 7525 89
imp 7513 7526
imp 7527 89
imp 7528 89
imp 1671 7529
imp 7530 89
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
all 7535
imp 7536 89
imp 7329 5173
imp 7537 7538
imp 5269 3691
all 7540
all 7541
* 5973 5
s 7543
= 693 7544
imp 7545 89
all 7546
imp 7547 89
* 1 7544
+ 7549 142
= 17 7550
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
imp 7548 7555
imp 7556 89
imp 7557 89
imp 7542 7558
imp 7559 89
imp 7560 89
imp 1671 7561
imp 7562 89
imp 7563 89
all 7564
imp 7565 89
imp 7566 89
all 7567
imp 7568 89
imp 5269 3595
all 7570
all 7571
= 714 7544
imp 7573 89
all 7574
imp 7575 89
+ 7549 127
= 17 7577
imp 7578 89
all 7579
imp 7580 89
imp 7581 89
imp 7576 7582
imp 7583 89
imp 7584 89
imp 7572 7585
imp 7586 89
imp 7587 89
imp 1671 7588
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
imp 7593 89
all 7594
imp 7595 89
imp 7596 7430
imp 7569 7597
all 7598
spec 7599 5 2578
spec 7539 1 7600
mp 7510 7601 2578
mp 7233 7602 2578
mp 7388 7499 7603
mp 7379 7604 2578
subst 7367 2202 127 7371 7605
subst 7355 7120 17 7358 7606
intro 7607
mp 7121 2578 2578
intro 7609
intro 7610
mp 7234 2578 7611
intro 7612
dne 7613
mp 7121 7608 7614
intro 7615
mp 7233 2578 2578
intro 7617
intro 7618
mp 7234 2578 7619
intro 7620
dne 7621
mp 7233 7616 7622
intro 7623
mp 7235 7624 2578
mp 7347 2578 7625
intro 7626
gen 7627
mp 7237 7338 7628
intro 7629
dne 7630
intro 7631
mp 7123 2578 7611
intro 7633
dne 7634
mp 7121 7632 7635
intro 7636
mp 7119 2578 2578
intro 7638
intro 7639
mp 7123 2578 7640
intro 7641
dne 7642
mp 7119 7637 7643
intro 7644
mp 7124 7645 2578
mp 7219 2578 7646
intro 7647
gen 7648
mp 7126 7212 7649
intro 7650
dne 7651
intro 7652
intro 7653
gen 7654
gen 7655
intro 7656
gen 7657
mp 6997 7105 7658
intro 7659
gen 7660
gen 7661
gen 7662
mp 2396 6929 7663
intro 7664
imp 3209 2349
all 7666
all 7667
imp 7668 3961
imp 7669 89
imp 7670 89
imp 1671 7671
imp 7672 89
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
all 7677
imp 7678 89
* 1 142
= 17 7680
imp 7681 89
imp 7679 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
= 127 7120
imp 7688 89
imp 7233 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
* 694 17
s 7695
= 7 7696
imp 7697 89
all 7698
imp 7699 89
* 1 7696
+ 7701 5
= 127 7702
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
imp 7700 7707
imp 7708 89
imp 7709 89
all 7710
= 307 1683
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
imp 1681 7716
imp 7717 89
imp 7718 89
all 7719
imp 7720 89
all 7721
spec 1771 5 2578
spec 7722 1 7723
spec 1769 127 7724
= 142 7176
imp 7726 89
imp 7329 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
spec 7730 1 2578
= 142 1664
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
imp 1662 7738
imp 7739 89
= 438 1683
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
imp 1681 7745
imp 7746 89
= 438 2341
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
imp 2340 7752
imp 7753 89
imp 7747 7754
imp 3209 7755
all 7756
all 7757
= 184 3947
imp 7759 89
all 7760
imp 7761 89
+ 3952 17
= 142 7763
imp 7764 89
all 7765
imp 7766 89
imp 7767 89
imp 7762 7768
imp 7769 89
imp 7770 89
imp 7758 7771
imp 7772 89
imp 7773 89
imp 7740 7774
imp 7775 89
imp 7776 89
all 7777
imp 7778 89
spec 7231 17 2578
* 51 17
s 7781
= 1656 7782
imp 7783 89
all 7784
imp 7785 89
* 1 7782
+ 7787 51
= 127 7788
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
imp 7786 7793
imp 7794 89
* 1694 142
s 7796
= 2278 7797
imp 7798 89
all 7799
imp 7800 89
* 1 7797
+ 7802 2276
= 307 7803
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
imp 7801 7808
imp 7809 89
imp 2112 7810
imp 2275 7811
all 7812
all 7813
imp 7814 7710
imp 7815 89
imp 7816 89
imp 7795 7817
imp 7818 89
spec 7777 5 2578
mp 7795 2578 2578
= 714 5981
imp 7822 89
all 7823
imp 7824 89
= 7 1800
imp 7826 89
all 7827
imp 7828 89
* 1 1800
+ 7830 5
= 438 7831
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
imp 7829 7836
imp 7837 89
* 6814 307
s 7839
= 2336 7840
imp 7841 89
all 7842
imp 7843 89
* 1 7840
+ 7845 2334
= 438 7846
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
imp 7844 7851
imp 7852 89
imp 7838 7853
imp 7825 7854
* 1694 438
s 7856
= 2447 7857
imp 7858 89
all 7859
imp 7860 89
* 1 7857
+ 7862 2445
= 1914 7863
imp 7864 89
all 7865
imp 7866 89
imp 7867 89
imp 7861 7868
imp 7869 89
imp 1923 7870
imp 7268 7871
all 7872
spec 7873 5 2578
spec 7855 1 7874
+ 1914 1
= 7876 2717
imp 7877 89
all 7878
imp 7879 89
+ 2059 1
= 7881 5
imp 7882 89
all 7883
imp 7884 89
= 714 5
imp 7886 89
all 7887
imp 7888 89
imp 7885 7889
imp 3426 7890
= 693 17
imp 7892 89
all 7893
imp 7894 89
= 693 5
imp 7896 89
all 7897
imp 7898 89
imp 123 7899
imp 7895 7900
all 7901
spec 140 6 2578
spec 7902 438 7903
spec 7891 2154 7904
mp 2275 7905 2578
spec 117 438 2578
mp 7880 7906 7907
mp 6933 7875 7908
mp 2112 7909 2578
intro 7910
intro 7911
gen 7912
gen 7913
mp 7814 2578 7914
mp 7709 7915 2578
intro 7916
mp 7816 7821 7917
intro 7918
mp 7819 7820 7919
intro 7920
mp 7779 7780 7921
intro 7922
mp 7233 2578 7923
* 6937 17
s 7925
= 2204 7926
imp 7927 89
all 7928
imp 7929 89
* 1 7926
+ 7931 2202
= 127 7932
imp 7933 89
all 7934
imp 7935 89
imp 7936 89
imp 7930 7937
imp 7938 89
= 693 7926
imp 7940 89
all 7941
imp 7942 89
+ 7931 142
= 127 7944
imp 7945 89
all 7946
imp 7947 89
imp 7948 89
imp 7943 7949
imp 7950 89
* 7134 127
s 7952
= 2583 7953
imp 7954 89
all 7955
imp 7956 89
* 1 7953
+ 7958 307
= 142 7959
imp 7960 89
all 7961
imp 7962 89
imp 7963 89
imp 7957 7964
imp 7965 89
= 7 7953
imp 7967 89
all 7968
imp 7969 89
+ 7958 5
= 142 7971
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
imp 7970 7976
imp 7977 89
= 142 1
imp 7978 7979
imp 7966 7980
* 7272 142
s 7982
= 184 7983
imp 7984 89
all 7985
imp 7986 89
* 1 7983
+ 7988 17
= 307 7989
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
imp 7987 7994
imp 7995 89
= 7 7983
imp 7997 89
all 7998
imp 7999 89
+ 7988 5
= 307 8001
imp 8002 89
all 8003
imp 8004 89
imp 8005 89
imp 8000 8006
imp 8007 89
imp 8008 119
imp 7996 8009
all 8010
= 184 1800
imp 8012 89
all 8013
imp 8014 89
+ 7830 17
= 438 8016
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
imp 8015 8021
imp 8022 89
imp 7838 119
imp 8023 8024
all 8025
all 8026
= 1914 1870
imp 8028 89
all 8029
imp 8030 89
imp 8031 89
imp 1868 8032
imp 8033 89
= 1914 1987
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
imp 1986 8039
imp 8040 89
imp 8041 119
imp 8034 8042
all 8043
all 8044
all 8045
spec 2000 17 2578
spec 8046 5 8047
spec 8027 692 8048
spec 8011 127 8049
spec 7981 7120 8050
mp 7951 8051 2578
= 2583 694
imp 8053 89
all 8054
imp 8055 89
= 2651 2154
imp 8057 89
all 8058
imp 8059 89
* 2154 127
s 8061
= 7 8062
imp 8063 89
all 8064
imp 8065 89
* 1 8062
+ 8067 5
= 142 8068
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
imp 8066 8073
imp 8074 89
= 2125 7953
imp 8076 89
all 8077
imp 8078 89
+ 7958 2123
= 142 8080
imp 8081 89
all 8082
imp 8083 89
imp 8084 89
imp 8079 8085
imp 8086 89
imp 8075 8087
imp 8060 8088
imp 6933 7811
all 8090
spec 8091 142 2578
spec 8089 1 8092
spec 107 692 2578
mp 8056 8093 8094
mp 7709 8095 2578
mp 7939 8052 8096
mp 7688 7924 8097
intro 8098
mp 7691 7733 8099
intro 8100
mp 7732 2578 8101
intro 8102
gen 8103
mp 7711 7725 8104
intro 8105
dne 8106
intro 8107
mp 2259 2578 2578
intro 8109
intro 8110
mp 2261 2578 8111
intro 8112
dne 8113
mp 2259 8108 8114
intro 8115
mp 2161 2578 2578
intro 8117
intro 8118
mp 2261 2578 8119
intro 8120
dne 8121
mp 2161 8116 8122
intro 8123
mp 2262 2578 2578
intro 8125
intro 8126
mp 2264 2578 8127
intro 8128
dne 8129
mp 2262 8124 8130
intro 8131
mp 1671 2578 2578
intro 8133
intro 8134
mp 2264 2578 8135
intro 8136
dne 8137
mp 1671 8132 8138
intro 8139
mp 2265 8140 2578
mp 7694 2578 8141
intro 8142
gen 8143
mp 2267 2578 8144
intro 8145
dne 8146
mp 7687 2578 8147
intro 8148
gen 8149
mp 2270 2578 8150
intro 8151
dne 8152
intro 8153
gen 8154
gen 8155
gen 8156
mp 2333 7665 8157
intro 8158
= 5 51
= 17 51
= 693 7782
imp 8162 89
all 8163
imp 8164 89
+ 7787 142
= 127 8166
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
imp 8165 8171
imp 8172 89
= 7 7782
imp 8174 89
all 8175
imp 8176 89
+ 7787 5
= 127 8178
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
imp 8177 8183
imp 8184 89
= 127 1
imp 8185 8186
imp 8173 8187
* 51 127
s 8189
= 184 8190
imp 8191 89
all 8192
imp 8193 89
* 1 8190
+ 8195 17
= 142 8196
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
imp 8194 8201
imp 8202 89
= 7 8190
imp 8204 89
all 8205
imp 8206 89
+ 8195 5
= 142 8208
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
imp 8207 8213
imp 8214 89
imp 8215 119
imp 8203 8216
all 8217
= 438 1870
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
imp 1868 8223
imp 8224 89
= 438 1987
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
imp 1986 8230
imp 8231 89
imp 8232 119
imp 8225 8233
all 8234
all 8235
all 8236
spec 2000 5 2578
spec 8237 1 8238
spec 1998 0 8239
spec 8218 17 8240
spec 8188 51 8241
mp 2232 8242 2578
mp 1671 8243 2578
intro 8244
mp 2232 2578 2578
intro 8246
intro 8247
mp 2234 2578 8248
intro 8249
dne 8250
mp 2232 8245 8251
intro 8252
mp 2220 2578 2578
intro 8254
intro 8255
mp 2234 2578 8256
intro 8257
dne 8258
mp 2220 8253 8259
intro 8260
mp 2235 2578 2578
intro 8262
intro 8263
mp 2237 2578 8264
intro 8265
dne 8266
mp 2235 8261 8267
intro 8268
mp 2237 2578 8135
intro 8270
dne 8271
mp 1671 8269 8272
intro 8273
mp 2238 8274 2578
mp 8161 2578 8275
intro 8276
gen 8277
mp 2240 2578 8278
intro 8279
dne 8280
mp 8160 2578 8281
intro 8282
gen 8283
mp 2243 2578 8284
intro 8285
dne 8286
intro 8287
gen 8288
gen 8289
mp 2247 8159 8290
intro 8291
imp 2271 89
all 8293
imp 8294 89
imp 2199 8295
all 8296
imp 2244 89
all 8298
imp 8299 89
ind 2199
spec 8298 51 2578
spec 1725 1 2578
mp 1725 8302 8303
intro 8304
mp 8300 8301 8305
imp 6991 89
all 8307
imp 8308 89
spec 8307 6709 2578
* 127 438
s 8311
+ 8312 1
= 8313 6939
imp 8314 89
all 8315
imp 8316 89
+ 6944 8311
= 17 8318
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
imp 8317 8323
imp 8324 89
imp 8325 89
imp 6967 8326
imp 8327 89
imp 8328 89
imp 1671 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
imp 8334 89
all 8335
imp 8336 89
imp 2321 8337
imp 2158 2349
all 8339
all 8340
* 127 1914
s 8342
+ 8343 1
= 8344 2167
imp 8345 89
all 8346
imp 8347 89
+ 2172 8342
= 17 8349
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
imp 8348 8354
imp 8355 89
imp 8356 89
imp 8341 8357
imp 8358 89
imp 8359 89
imp 1671 8360
imp 8361 89
imp 8362 89
all 8363
imp 8364 89
imp 8365 89
all 8366
imp 8367 89
imp 2504 8368
all 8369
spec 2195 17 2578
spec 8370 5 8371
spec 8338 1 8372
mp 2153 8373 2578
mp 2192 8310 8374
intro 8375
mp 8309 2578 8376
intro 8377
gen 8378
mp 2198 2578 8379
intro 8380
dne 8381
intro 8382
gen 8383
mp 8297 8306 8384
gen 8385
mp 2201 8292 8386
intro 8387
* 142 438
s 8389
+ 8390 1
= 8391 6939
imp 8392 89
all 8393
imp 8394 89
+ 6944 8389
= 17 8396
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
imp 8395 8401
imp 8402 89
imp 8403 89
imp 6967 8404
imp 8405 89
imp 8406 89
imp 1671 8407
imp 8408 89
imp 8409 89
all 8410
imp 8411 89
imp 8412 89
all 8413
imp 8414 89
* 307 1914
s 8416
+ 8417 1
= 8418 7136
imp 8419 89
all 8420
imp 8421 89
+ 7141 8416
= 17 8423
imp 8424 89
all 8425
imp 8426 89
imp 8427 89
imp 8422 8428
imp 8429 89
imp 8430 89
imp 7240 8431
imp 8432 89
imp 8433 89
imp 1671 8434
imp 8435 89
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
all 8440
imp 8441 89
= 7 1797
imp 8443 89
all 8444
imp 8445 89
* 1 1797
+ 8447 5
= 438 8448
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
imp 8446 8453
imp 8454 89
imp 8455 1690
imp 7130 8456
all 8457
all 8458
imp 8459 89
imp 8430 8460
imp 8461 89
imp 8462 89
all 8463
imp 8464 89
imp 8465 89
all 8466
imp 1923 1690
imp 7268 8468
all 8469
all 8470
imp 8471 89
imp 7287 8472
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
imp 8477 89
all 8478
imp 8479 89
= 2092 2061
imp 8481 89
all 8482
imp 8483 89
imp 8484 89
imp 2058 8485
imp 8486 89
imp 8487 1690
imp 2052 8488
all 8489
all 8490
imp 8491 89
imp 2048 8492
imp 8493 89
imp 8494 89
all 8495
imp 8496 89
imp 8497 89
all 8498
imp 8499 89
all 8500
all 8501
spec 2084 5 2578
spec 8502 1 8503
spec 2082 532 8504
spec 8480 1247 8505
* 438 2059
s 8507
+ 8508 1
= 8509 7274
imp 8510 89
all 8511
imp 8512 89
+ 7279 8507
= 17 8514
imp 8515 89
all 8516
imp 8517 89
imp 8518 89
imp 8513 8519
imp 8520 89
imp 8521 89
imp 7271 8522
imp 8523 89
imp 8524 89
imp 1671 8525
imp 8526 89
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
all 8531
imp 8532 89
s 2444
= 184 8534
imp 8535 89
all 8536
imp 8537 89
imp 8538 3359
all 8539
all 8540
* 1914 2092
s 8542
+ 8543 1
s 5981
* 8545 5
s 8546
= 8544 8547
imp 8548 89
all 8549
imp 8550 89
* 1 8547
+ 8552 8542
= 17 8553
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
imp 8551 8558
imp 8559 89
imp 8560 89
imp 8541 8561
imp 8562 89
imp 8563 89
imp 1671 8564
imp 8565 89
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
= 127 1664
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
imp 1662 8577
imp 8578 89
= 307 2452
imp 8580 89
all 8581
imp 8582 89
imp 8583 89
imp 2451 8584
imp 8585 89
imp 7718 8586
imp 7268 8587
all 8588
all 8589
= 127 8514
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
imp 8513 8595
imp 8596 89
imp 8597 89
imp 8590 8598
imp 8599 89
imp 8600 89
imp 8579 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
spec 8570 5 2578
spec 8604 1 2578
= 1656 8190
imp 8609 89
all 8610
imp 8611 89
+ 8195 51
= 142 8613
imp 8614 89
all 8615
imp 8616 89
imp 8617 89
imp 8612 8618
imp 8619 89
= 246 2154
imp 8621 89
all 8622
imp 8623 89
= 246 2717
imp 8625 89
all 8626
imp 8627 89
* 51 142
s 8629
= 7 8630
imp 8631 89
all 8632
imp 8633 89
* 1 8630
+ 8635 5
= 307 8636
imp 8637 89
all 8638
imp 8639 89
imp 8640 89
imp 8634 8641
imp 8642 89
imp 8643 8185
imp 8628 8644
spec 8458 0 2578
spec 8645 51 8646
spec 530 307 2578
mp 8624 8647 8648
mp 8620 8649 2578
mp 1671 2578 8650
= 5 1914
imp 8652 89
* 1694 307
s 8654
= 2336 8655
imp 8656 89
all 8657
imp 8658 89
* 1 8655
+ 8660 2334
= 438 8661
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
imp 8659 8666
imp 8667 89
+ 1694 1
= 8669 5981
imp 8670 89
all 8671
imp 8672 89
+ 6814 1
= 8674 5973
imp 8675 89
all 8676
imp 8677 89
* 6814 438
s 8679
= 7 8680
imp 8681 89
all 8682
imp 8683 89
* 1 8680
+ 8685 5
= 1914 8686
imp 8687 89
all 8688
imp 8689 89
imp 8690 89
imp 8684 8691
imp 8692 89
* 6814 142
s 8694
= 7 8695
imp 8696 89
all 8697
imp 8698 89
* 1 8695
+ 8700 5
= 307 8701
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
imp 8699 8706
imp 8707 89
imp 8693 8708
imp 8678 8709
* 1 2059
imp 2068 8455
imp 8538 8712
all 8713
spec 8714 6 2578
spec 8710 8711 8715
= 8674 6
imp 8717 89
all 8718
imp 8719 89
imp 7889 8720
spec 190 6 2578
spec 8721 1914 8722
mp 3209 8723 2578
mp 8673 8716 8724
= 714 2092
imp 8726 89
all 8727
imp 8728 89
* 532 438
s 8730
= 7 8731
imp 8732 89
all 8733
imp 8734 89
* 1 8731
+ 8736 5
= 1914 8737
imp 8738 89
all 8739
imp 8740 89
imp 8741 89
imp 8735 8742
imp 8743 89
= 2447 8680
imp 8745 89
all 8746
imp 8747 89
+ 8685 2445
= 1914 8749
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
imp 8748 8754
imp 8755 89
imp 8744 8756
imp 8729 8757
* 1694 1914
s 8759
= 3346 8760
imp 8761 89
all 8762
imp 8763 89
* 1 8760
+ 8765 3344
= 2059 8766
imp 8767 89
all 8768
imp 8769 89
imp 8770 89
imp 8764 8771
imp 8772 89
imp 2068 8773
imp 5210 8774
all 8775
spec 8776 5 2578
spec 8758 1 8777
mp 3209 8778 2578
all 8714
s 3229
= 184 8781
imp 8782 89
all 8783
imp 8784 89
imp 8785 2102
all 8786
all 8787
= 714 5973
imp 8789 89
all 8790
imp 8791 89
imp 1994 8744
imp 8792 8793
imp 8788 8794
s 3289
= 184 8796
imp 8797 89
all 8798
imp 8799 89
* 183 2092
s 8801
= 7 8802
imp 8803 89
all 8804
imp 8805 89
* 1 8802
+ 8807 5
= 2444 8808
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
imp 8806 8813
imp 8814 89
imp 8815 2068
imp 8800 8816
all 8817
all 8818
imp 8455 2068
imp 8538 8820
imp 8819 8821
all 8822
* 183 2444
s 8824
= 7 8825
imp 8826 89
all 8827
imp 8828 89
* 1 8825
+ 8830 5
= 3229 8831
imp 8832 89
all 8833
imp 8834 89
imp 8835 89
imp 8829 8836
imp 8837 89
imp 8838 2101
imp 809 8839
all 8840
all 8841
imp 1923 2101
imp 413 8843
imp 8842 8844
all 8845
all 8846
* 183 3229
s 8848
= 7 8849
imp 8850 89
all 8851
imp 8852 89
* 1 8849
+ 8854 5
= 3289 8855
imp 8856 89
all 8857
imp 8858 89
imp 8859 89
imp 8853 8860
imp 8861 89
= 2444 1916
imp 8863 89
all 8864
imp 8865 89
imp 8866 89
imp 1913 8867
imp 8868 89
imp 8862 8869
imp 809 8870
all 8871
all 8872
= 2059 2013
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
imp 2011 8878
imp 8879 89
imp 8880 8815
imp 413 8881
imp 8873 8882
all 8883
all 8884
all 8885
* 183 3289
s 8887
= 7 8888
imp 8889 89
all 8890
imp 8891 89
* 1 8888
+ 8893 5
= 3675 8894
imp 8895 89
all 8896
imp 8897 89
imp 8898 89
imp 8892 8899
imp 8900 89
imp 8901 1923
imp 809 8902
all 8903
all 8904
imp 2112 8838
imp 413 8906
imp 8905 8907
all 8908
all 8909
all 8910
all 8911
= 3631 2094
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
imp 2091 8917
imp 8918 89
imp 8919 1923
imp 809 8920
all 8921
all 8922
= 3289 1916
imp 8924 89
all 8925
imp 8926 89
imp 8927 89
imp 1913 8928
imp 8929 89
imp 2112 8930
imp 413 8931
imp 8923 8932
all 8933
all 8934
all 8935
all 8936
all 8937
spec 2121 307 2578
spec 8938 142 8939
spec 8912 127 8940
spec 8886 17 8941
spec 8847 2717 8942
spec 8823 5 8943
spec 8795 1 8944
mp 8780 8945 2578
mp 7130 8946 2578
mp 1690 8947 2578
mp 8455 8779 8948
mp 8668 8725 8949
intro 8950
= 25 2059
imp 8952 89
all 8953
imp 8954 89
imp 736 7889
imp 136 8956
spec 225 5 2578
spec 8957 1914 8958
= 714 6
imp 8960 89
all 8961
imp 8962 89
imp 8963 136
spec 647 5 2578
spec 8964 1914 8965
mp 7130 8966 2578
mp 8955 8959 8967
mp 8653 8968 2578
mp 3209 8951 8969
mp 2348 2578 8970
intro 8971
* 17 2444
s 8973
+ 8974 1
s 6
* 8976 142
s 8977
= 8975 8978
imp 8979 89
all 8980
imp 8981 89
* 1 8978
+ 8983 8973
= 307 8984
imp 8985 89
all 8986
imp 8987 89
imp 8988 89
imp 8982 8989
imp 8990 89
subst 627 5 1914 2578 7088
s 5973
* 8993 142
s 8994
= 2447 8995
imp 8996 89
all 8997
imp 8998 89
* 1 8995
+ 9000 2445
= 307 9001
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
imp 8999 9006
imp 9007 89
* 5981 127
s 9009
= 7 9010
imp 9011 89
all 9012
imp 9013 89
* 1 9010
+ 9015 5
= 142 9016
imp 9017 89
all 9018
imp 9019 89
imp 9020 89
imp 9014 9021
imp 9022 89
= 2718 9010
imp 9024 89
all 9025
imp 9026 89
+ 9015 1914
= 142 9028
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
imp 9027 9033
imp 9034 89
* 5973 142
s 9036
= 5982 9037
imp 9038 89
all 9039
imp 9040 89
* 1 9037
+ 9042 2059
= 307 9043
imp 9044 89
all 9045
imp 9046 89
imp 9047 89
imp 9041 9048
imp 9049 89
= 7 9037
imp 9051 89
all 9052
imp 9053 89
+ 9042 5
= 307 9055
imp 9056 89
all 9057
imp 9058 89
imp 9059 89
imp 9054 9060
imp 9061 89
= 1914 1
imp 9062 9063
imp 9050 9064
* 8534 307
s 9066
= 184 9067
imp 9068 89
all 9069
imp 9070 89
* 1 9067
+ 9072 17
= 438 9073
imp 9074 89
all 9075
imp 9076 89
imp 9077 89
imp 9071 9078
imp 9079 89
= 7 9067
imp 9081 89
all 9082
imp 9083 89
+ 9072 5
= 438 9085
imp 9086 89
all 9087
imp 9088 89
imp 9089 89
imp 9084 9090
imp 9091 89
imp 9092 119
imp 9080 9093
all 9094
= 184 8731
imp 9096 89
all 9097
imp 9098 89
+ 8736 17
= 1914 9100
imp 9101 89
all 9102
imp 9103 89
imp 9104 89
imp 9099 9105
imp 9106 89
imp 8744 119
imp 9107 9108
all 9109
all 9110
= 2059 1870
imp 9112 89
all 9113
imp 9114 89
imp 9115 89
imp 1868 9116
imp 9117 89
= 2059 1987
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
imp 1986 9123
imp 9124 89
imp 9125 119
imp 9118 9126
all 9127
all 9128
all 9129
spec 2000 127 2578
spec 9130 17 9131
spec 9111 1914 9132
spec 9095 438 9133
spec 9065 1 9134
* 5981 307
s 9136
= 2718 9137
imp 9138 89
all 9139
imp 9140 89
* 1 9137
+ 9142 1914
= 438 9143
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
imp 9141 9148
imp 9149 89
= 5982 5981
imp 9151 89
all 9152
imp 9153 89
= 5974 5973
imp 9155 89
all 9156
imp 9157 89
* 5973 438
s 9159
= 7 9160
imp 9161 89
all 9162
imp 9163 89
* 1 9160
+ 9165 5
= 1914 9166
imp 9167 89
all 9168
imp 9169 89
imp 9170 89
imp 9164 9171
imp 9172 89
imp 9173 9062
imp 9158 9174
spec 8714 1914 2578
spec 9175 438 9176
spec 107 2717 2578
mp 9154 9177 9178
mp 9150 9179 2578
mp 9035 9135 9180
= 184 1833
imp 9182 89
all 9183
imp 9184 89
* 1 1833
+ 9186 17
= 307 9187
imp 9188 89
all 9189
imp 9190 89
imp 9191 89
imp 9185 9192
imp 9193 89
subst 9194 5 1914 2578 2578
mp 9023 9181 9195
subst 9008 438 1 9196 2578
subst 8991 1914 5 8992 9197
mp 2348 2578 9198
intro 9199
mp 8653 8972 9200
intro 9201
dne 9202
intro 9203
intro 9204
gen 9205
gen 9206
mp 7240 2578 9207
mp 8430 9208 2578
intro 9209
mp 8433 8651 9210
intro 9211
mp 8436 8608 9212
intro 9213
mp 8606 8607 9214
intro 9215
intro 9216
mp 8459 2578 2578
intro 9218
intro 9219
mp 8461 2578 9220
intro 9221
dne 9222
mp 8459 9217 9223
intro 9224
mp 8430 2578 2578
intro 9226
intro 9227
mp 8461 2578 9228
intro 9229
dne 9230
mp 8430 9225 9231
intro 9232
mp 8462 9233 2578
mp 8572 2578 9234
intro 9235
gen 9236
mp 8464 2578 9237
intro 9238
dne 9239
mp 8533 2578 9240
intro 9241
gen 9242
mp 8467 8506 9243
intro 9244
dne 9245
intro 9246
mp 2048 2578 2578
intro 9248
intro 9249
mp 2143 2578 9250
intro 9251
dne 9252
mp 2048 9247 9253
intro 9254
mp 2141 2578 2578
intro 9256
intro 9257
mp 2143 2578 9258
intro 9259
dne 9260
mp 2141 9255 9261
intro 9262
mp 2144 2578 2578
intro 9264
intro 9265
mp 2146 2578 9266
intro 9267
dne 9268
mp 2144 9263 9269
intro 9270
mp 2146 2578 8135
intro 9272
dne 9273
mp 1671 9271 9274
intro 9275
mp 2147 9276 2578
mp 8442 2578 9277
intro 9278
gen 9279
mp 2149 2578 9280
intro 9281
dne 9282
mp 8415 2578 9283
intro 9284
gen 9285
mp 2152 2578 9286
intro 9287
dne 9288
intro 9289
gen 9290
gen 9291
gen 9292
mp 2196 8388 9293
intro 9294
* 532 1914
s 9296
= 7 9297
imp 9298 89
all 9299
imp 9300 89
* 1 9297
+ 9302 5
= 2059 9303
imp 9304 89
all 9305
imp 9306 89
imp 9307 89
imp 9301 9308
imp 9309 89
imp 9310 89
all 9311
imp 2101 89
all 9313
imp 9314 89
= 2444 1683
imp 9316 89
all 9317
imp 9318 89
imp 9319 89
imp 1681 9320
imp 9321 89
imp 9322 89
all 9323
imp 9324 89
all 9325
spec 1771 438 2578
spec 9326 307 9327
spec 9315 5 9328
= 184 9297
imp 9330 89
all 9331
imp 9332 89
+ 9302 17
= 2059 9334
imp 9335 89
all 9336
imp 9337 89
imp 9338 89
imp 9333 9339
imp 9340 89
* 692 2059
s 9342
= 7 9343
imp 9344 89
all 9345
imp 9346 89
* 1 9343
+ 9348 5
= 2092 9349
imp 9350 89
all 9351
imp 9352 89
imp 9353 89
imp 9347 9354
imp 9355 89
* 692 438
s 9357
= 184 9358
imp 9359 89
all 9360
imp 9361 89
* 1 9358
+ 9363 17
= 1914 9364
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
imp 9362 9369
imp 9370 89
= 7 9358
imp 9372 89
all 9373
imp 9374 89
+ 9363 5
= 1914 9376
imp 9377 89
all 9378
imp 9379 89
imp 9380 89
imp 9375 9381
imp 9382 89
imp 9383 119
imp 9371 9384
* 694 1914
s 9386
= 184 9387
imp 9388 89
all 9389
imp 9390 89
* 1 9387
+ 9392 17
= 2059 9393
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
imp 9391 9398
imp 9399 89
= 7 9387
imp 9401 89
all 9402
imp 9403 89
+ 9392 5
= 2059 9405
imp 9406 89
all 9407
imp 9408 89
imp 9409 89
imp 9404 9410
imp 9411 89
imp 9412 119
imp 9400 9413
all 9414
* 532 2059
s 9416
= 184 9417
imp 9418 89
all 9419
imp 9420 89
* 1 9417
+ 9422 17
= 2092 9423
imp 9424 89
all 9425
imp 9426 89
imp 9427 89
imp 9421 9428
imp 9429 89
= 7 9417
imp 9431 89
all 9432
imp 9433 89
+ 9422 5
= 2092 9435
imp 9436 89
all 9437
imp 9438 89
imp 9439 89
imp 9434 9440
imp 9441 89
imp 9442 119
imp 9430 9443
all 9444
all 9445
= 2444 1870
imp 9447 89
all 9448
imp 9449 89
imp 9450 89
imp 1868 9451
imp 9452 89
= 2444 1987
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
imp 1986 9458
imp 9459 89
imp 9460 119
imp 9453 9461
all 9462
all 9463
all 9464
spec 2000 307 2578
spec 9465 142 9466
spec 9446 17 9467
spec 9415 1 9468
spec 9385 5 9469
= 693 307
imp 9471 89
all 9472
imp 9473 89
imp 9356 9383
imp 9474 9475
imp 2052 8816
all 9477
spec 9478 17 2578
spec 9476 1 9479
mp 2880 9480 2578
mp 9310 9481 2578
mp 7838 9470 9482
mp 8023 9483 2578
subst 9356 1 5 9484 2578
mp 9341 2578 9485
intro 9486
gen 9487
mp 9312 9329 9488
intro 9489
dne 9490
intro 9491
intro 9492
intro 9493
gen 9494
gen 9495
gen 9496
gen 9497
gen 9498
gen 9499
gen 9500
mp 2122 9295 9501
intro 9502
imp 1792 965
imp 250 9504
all 9505
+ 307 17
+ 9507 1
= 9508 5
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
imp 9506 9513
imp 9514 89
imp 9515 89
imp 250 9516
imp 9517 89
imp 9518 89
all 9519
+ 438 127
+ 9521 1
= 9522 5
imp 9523 89
all 9524
imp 9525 89
imp 9526 89
imp 1741 9527
imp 9528 89
imp 9529 89
imp 250 9530
imp 9531 89
imp 9532 89
all 9533
imp 9534 89
spec 1751 128 2578
spec 9535 5 9536
imp 2101 1690
imp 2275 9538
all 9539
all 9540
imp 9541 89
imp 2364 9542
imp 9543 89
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
imp 2068 2020
imp 2052 9551
all 9552
all 9553
imp 9554 89
all 9555
+ 307 1
= 9557 5
imp 9558 89
all 9559
imp 9560 89
= 8 307
imp 9562 89
all 9563
imp 9564 89
imp 9565 965
imp 250 9566
all 9567
+ 438 1
= 9569 5
imp 9570 89
all 9571
imp 9572 89
imp 2101 2020
imp 2275 9574
all 9575
all 9576
imp 9577 89
all 9578
imp 9579 89
imp 9573 9580
imp 9568 9581
imp 250 9582
= 7876 5
imp 9584 89
all 9585
imp 9586 89
imp 8815 2020
imp 809 9588
all 9589
all 9590
imp 9591 89
all 9592
imp 9593 89
imp 9587 9594
imp 1741 9595
imp 250 9596
all 9597
= 3229 1916
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
imp 1913 9603
imp 9604 89
imp 9605 2020
imp 809 9606
all 9607
all 9608
imp 9609 89
all 9610
imp 9611 89
imp 7885 9612
imp 1741 9613
imp 250 9614
all 9615
all 9616
spec 2033 142 2578
spec 9617 127 9618
spec 9598 17 9619
spec 9583 1 9620
mp 250 9621 2578
mp 9506 9622 2578
= 9557 9507
imp 9624 89
all 9625
imp 9626 89
= 9569 9521
imp 9628 89
all 9629
imp 9630 89
imp 9526 9573
imp 9631 9632
= 7876 17
imp 9634 89
all 9635
imp 9636 89
imp 123 9587
imp 9637 9638
all 9639
+ 142 5
spec 140 142 2578
spec 9640 9641 9642
spec 9633 1 9643
= 9641 9641
spec 9625 5 2578
refl 9641
law 9647
mp 9645 9646 9648
intro 9649
mp 9627 9644 9650
mp 9512 9651 2578
mp 9561 9623 9652
imp 8815 1690
imp 3209 9654
all 9655
all 9656
imp 9657 89
imp 4181 9658
imp 9659 89
imp 9660 89
all 9661
imp 9662 89
imp 9663 89
all 9664
imp 9665 89
* 694 127
s 9667
= 693 9668
imp 9669 89
all 9670
imp 9671 89
* 1 9668
+ 9673 142
= 5 9674
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
imp 9672 9679
imp 9680 89
= 142 8448
imp 9682 89
all 9683
imp 9684 89
imp 9685 89
imp 8446 9686
imp 9687 89
= 127 8448
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
imp 8446 9693
imp 9694 89
imp 9688 9695
imp 2275 9696
all 9697
all 9698
imp 9699 89
imp 9681 9700
imp 9701 89
imp 9702 89
all 9703
imp 9565 961
imp 250 9705
all 9706
= 8 438
imp 9708 89
all 9709
imp 9710 89
imp 9711 1101
imp 250 9712
all 9713
* 2154 142
s 9715
= 184 9716
imp 9717 89
all 9718
imp 9719 89
* 1 9716
+ 9721 17
= 5 9722
imp 9723 89
all 9724
imp 9725 89
imp 9726 89
imp 9720 9727
imp 9728 89
= 307 1916
imp 9730 89
all 9731
imp 9732 89
imp 9733 89
imp 1913 9734
imp 9735 89
imp 9736 1930
imp 3209 9737
all 9738
all 9739
imp 9740 89
imp 9729 9741
imp 9742 89
imp 9743 89
all 9744
imp 9745 89
imp 1738 9746
imp 9714 9747
imp 571 9748
imp 1738 1127
imp 250 9750
all 9751
= 5 8016
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
imp 8015 9757
imp 9758 89
= 438 2061
imp 9760 89
all 9761
imp 9762 89
imp 9763 89
imp 2058 9764
imp 9765 89
= 127 2061
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
imp 2058 9771
imp 9772 89
imp 9766 9773
imp 809 9774
all 9775
all 9776
imp 9777 89
imp 9759 9778
imp 9779 89
imp 9780 89
all 9781
imp 9782 89
imp 1792 9783
imp 9752 9784
imp 1157 9785
all 9786
spec 1946 1 2578
spec 1945 5 9788
spec 9787 127 9789
spec 9749 17 9790
mp 598 9791 2578
mp 9707 9792 2578
= 9522 17
imp 9794 89
all 9795
imp 9796 89
= 128 9521
imp 9798 89
all 9799
imp 9800 89
+ 1914 142
= 143 9802
imp 9803 89
all 9804
imp 9805 89
+ 9802 1
= 9807 5
imp 9808 89
all 9809
imp 9810 89
imp 9811 2005
imp 9806 9812
= 9557 17
imp 9814 89
all 9815
imp 9816 89
imp 123 9561
imp 9817 9818
all 9819
spec 140 17 2578
spec 9820 9507 9821
spec 9813 5 9822
+ 17 307
= 9824 9507
spec 9799 307 2578
+ 1 127
= 128 9827
spec 15 17 2578
spec 9828 307 9829
mp 9825 9826 9830
intro 9831
mp 9801 9823 9832
mp 9797 9833 2578
mp 132 9793 9834
= 2651 4200
imp 9836 89
all 9837
imp 9838 89
+ 4205 438
= 17 9840
imp 9841 89
all 9842
imp 9843 89
imp 9844 89
imp 9839 9845
imp 9846 89
imp 8838 1690
imp 3269 9848
all 9849
all 9850
imp 9851 89
imp 9847 9852
imp 9853 89
imp 9854 89
all 9855
imp 9856 89
imp 9857 89
all 9858
imp 9859 89
spec 9858 1 2578
imp 2101 9695
imp 2275 9862
all 9863
all 9864
imp 9865 89
imp 9681 9866
imp 9867 89
spec 9661 17 2578
mp 9681 2578 2578
= 307 8737
imp 9871 89
all 9872
imp 9873 89
imp 9874 89
imp 8735 9875
imp 9876 89
= 142 8737
imp 9878 89
all 9879
imp 9880 89
imp 9881 89
imp 8735 9882
imp 9883 89
imp 9877 9884
imp 3426 9885
= 307 2061
imp 9887 89
all 9888
imp 9889 89
imp 9890 89
imp 2058 9891
imp 9892 89
imp 9766 9893
imp 3269 9894
all 9895
spec 9896 5 2578
spec 9886 1 9897
mp 2275 9898 2578
* 532 2092
s 9900
= 7 9901
imp 9902 89
all 9903
imp 9904 89
* 1 9901
+ 9906 5
= 2444 9907
imp 9908 89
all 9909
imp 9910 89
imp 9911 89
imp 9905 9912
imp 9913 89
imp 9914 9877
imp 3426 9915
imp 8838 9766
imp 3269 9917
all 9918
spec 9919 5 2578
spec 9916 1 9920
mp 2275 9921 2578
mp 2101 9922 2578
mp 9688 9899 9923
intro 9924
intro 9925
gen 9926
gen 9927
mp 9865 9870 9928
intro 9929
mp 9868 9869 9930
intro 9931
mp 9663 9861 9932
intro 9933
intro 9934
mp 9699 2578 2578
intro 9936
intro 9937
mp 9701 2578 9938
intro 9939
dne 9940
mp 9699 9935 9941
intro 9942
intro 9870
intro 9944
mp 9701 2578 9945
intro 9946
dne 9947
mp 9681 9943 9948
intro 9949
mp 9702 9950 2578
mp 9860 2578 9951
intro 9952
gen 9953
mp 9704 9835 9954
intro 9955
dne 9956
mp 9666 2578 9957
intro 9958
gen 9959
mp 9556 9653 9960
intro 9961
dne 9962
intro 9963
mp 9512 2578 2578
intro 9965
intro 9966
mp 9514 2578 9967
intro 9968
dne 9969
mp 9512 9964 9970
intro 9971
mp 9506 2578 2578
intro 9973
intro 9974
mp 9514 2578 9975
intro 9976
dne 9977
mp 9506 9972 9978
intro 9979
mp 9515 2578 2578
intro 9981
intro 9982
mp 9517 2578 9983
intro 9984
dne 9985
mp 9515 9980 9986
intro 9987
mp 250 2578 2578
intro 9989
intro 9990
mp 9517 2578 9991
intro 9992
dne 9993
mp 250 9988 9994
intro 9995
mp 9518 9996 2578
mp 9550 2578 9997
intro 9998
gen 9999
mp 9520 9537 10000
intro 10001
dne 10002
gen 10003
gen 10004
gen 10005
gen 10006
mp 2085 9503 10007
intro 10008
imp 2068 9695
imp 1161 10010
all 10011
all 10012
imp 10013 89
all 10014
imp 10015 89
imp 1738 10016
all 10017
= 25 17
imp 10019 89
all 10020
imp 10021 89
spec 10017 5 2578
spec 107 5 2578
mp 10022 10023 10024
intro 10025
= 184 692
imp 10027 89
all 10028
imp 10029 89
imp 10030 10010
all 10031
all 10032
imp 10033 89
all 10034
imp 10035 89
imp 417 10036
imp 10017 10037
all 10038
= 2 17
imp 10040 89
all 10041
imp 10042 89
imp 1675 2021
all 10044
all 10045
imp 10046 89
all 10047
imp 10048 89
imp 10043 10049
ind 10017
= 0 1683
imp 10052 89
all 10053
imp 10054 89
imp 10055 89
imp 1681 10056
imp 10057 89
imp 8455 10058
imp 1675 10059
all 10060
all 10061
spec 10047 0 2578
= 184 17
imp 10064 89
all 10065
imp 10066 89
spec 196 5 2578
= 714 0
imp 10069 89
all 10070
imp 10071 89
imp 112 7889
imp 10072 10073
spec 7902 0 7903
spec 10074 5 10075
mp 1675 10076 2578
spec 112 5 2578
mp 10043 10077 10078
mp 10067 10068 10079
intro 10080
dne 10081
intro 10082
intro 10083
gen 10084
gen 10085
mp 10062 10063 10086
intro 10087
intro 10088
mp 10050 10051 10089
mp 1738 2578 2578
imp 2101 1930
imp 6810 10092
all 10093
all 10094
imp 10095 89
all 10096
imp 10097 89
imp 8744 89
all 10099
imp 2068 89
all 10101
imp 10102 89
= 2092 1683
imp 10104 89
all 10105
imp 10106 89
imp 10107 89
imp 1681 10108
imp 10109 89
imp 10110 89
all 10111
imp 10112 89
all 10113
spec 1771 307 2578
spec 10114 142 10115
spec 10103 5 10116
imp 8815 9773
imp 2158 10118
all 10119
all 10120
imp 10121 89
all 10122
imp 10123 89
* 692 307
s 10125
= 184 10126
imp 10127 89
all 10128
imp 10129 89
* 1 10126
+ 10131 17
= 5 10132
imp 10133 89
all 10134
imp 10135 89
imp 10136 89
imp 10130 10137
imp 10138 89
imp 9893 9773
imp 2052 10140
all 10141
all 10142
imp 10143 89
imp 10139 10144
imp 10145 89
imp 10146 89
all 10147
imp 9565 1232
imp 250 10149
all 10150
* 694 438
s 10152
= 184 10153
imp 10154 89
all 10155
imp 10156 89
* 1 10153
+ 10158 17
= 5 10159
imp 10160 89
all 10161
imp 10162 89
imp 10163 89
imp 10157 10164
imp 10165 89
= 438 2094
imp 10167 89
all 10168
imp 10169 89
imp 10170 89
imp 2091 10171
imp 10172 89
= 127 2094
imp 10174 89
all 10175
imp 10176 89
imp 10177 89
imp 2091 10178
imp 10179 89
imp 10173 10180
imp 2275 10181
all 10182
all 10183
imp 10184 89
imp 10166 10185
imp 10186 89
imp 10187 89
all 10188
imp 10189 89
imp 9565 10190
imp 10151 10191
imp 805 10192
= 246 438
imp 10194 89
all 10195
imp 10196 89
= 59 1914
imp 10198 89
all 10199
imp 10200 89
imp 1738 10201
imp 250 10202
all 10203
= 5 9334
imp 10205 89
all 10206
imp 10207 89
imp 10208 89
imp 9333 10209
imp 10210 89
= 1914 8808
imp 10212 89
all 10213
imp 10214 89
imp 10215 89
imp 8806 10216
imp 10217 89
= 127 8808
imp 10219 89
all 10220
imp 10221 89
imp 10222 89
imp 8806 10223
imp 10224 89
imp 10218 10225
imp 809 10226
all 10227
all 10228
imp 10229 89
imp 10211 10230
imp 10231 89
imp 10232 89
all 10233
imp 10234 89
imp 9711 10235
imp 10204 10236
imp 10197 10237
all 10238
= 2059 1916
imp 10240 89
all 10241
imp 10242 89
imp 10243 89
imp 1913 10244
imp 10245 89
imp 10246 1930
imp 809 10247
all 10248
all 10249
imp 10250 89
imp 1907 10251
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
imp 1738 10256
imp 1900 10257
imp 571 10258
all 10259
all 10260
spec 1946 5 2578
spec 10261 127 10262
spec 10239 17 10263
spec 10193 1 10264
mp 1157 10265 2578
= 8 1914
imp 10267 89
all 10268
imp 10269 89
imp 10270 1232
imp 250 10271
spec 10272 1 2578
mp 250 10273 2578
= 143 438
imp 10275 89
all 10276
imp 10277 89
= 25 307
imp 10279 89
all 10280
imp 10281 89
imp 9561 123
imp 10282 10283
spec 140 1 2578
spec 139 127 10285
spec 10284 307 10286
mp 1792 10287 2578
mp 10278 10288 2578
mp 9711 10274 10289
intro 10290
intro 10291
gen 10292
mp 1795 10266 10293
= 7876 142
imp 10295 89
all 10296
imp 10297 89
imp 7885 123
imp 8955 10299
spec 139 438 10285
spec 10300 127 10301
* 692 1914
s 10303
= 7 10304
imp 10305 89
all 10306
imp 10307 89
* 1 10304
+ 10309 5
= 2059 10310
imp 10311 89
all 10312
imp 10313 89
imp 10314 89
imp 10308 10315
imp 10316 89
= 8 2059
imp 10318 89
all 10319
imp 10320 89
imp 10317 10321
= 8 2092
imp 10323 89
all 10324
imp 10325 89
imp 2101 10326
all 10327
= 8 2444
imp 10329 89
all 10330
imp 10331 89
imp 9322 10332
all 10333
all 10334
spec 1951 438 2578
spec 10335 307 10336
spec 10328 17 10337
spec 10322 1 10338
mp 8744 10339 2578
mp 10270 10302 10340
mp 10298 10341 2578
mp 1792 10294 10342
imp 8838 10180
imp 6933 10344
all 10345
all 10346
imp 10347 89
all 10348
imp 10349 89
spec 10348 1 2578
= 5 307
imp 10352 89
= 714 1914
imp 10354 89
all 10355
imp 10356 89
= 438 9435
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
imp 9434 10362
imp 10363 89
= 142 9435
imp 10365 89
all 10366
imp 10367 89
imp 10368 89
imp 9434 10369
imp 10370 89
imp 10364 10371
imp 10357 10372
= 307 8808
imp 10374 89
all 10375
imp 10376 89
imp 10377 89
imp 8806 10378
imp 10379 89
imp 10218 10380
imp 3209 10381
all 10382
spec 10383 5 2578
spec 10373 1 10384
mp 2052 10385 2578
* 532 2444
s 10387
= 7 10388
imp 10389 89
all 10390
imp 10391 89
* 1 10388
+ 10393 5
= 3229 10394
imp 10395 89
all 10396
imp 10397 89
imp 10398 89
imp 10392 10399
imp 10400 89
imp 10401 10364
imp 10357 10402
imp 8862 10218
imp 3209 10404
all 10405
spec 10406 5 2578
spec 10403 1 10407
mp 2052 10408 2578
mp 8815 10409 2578
mp 9893 10386 10410
intro 10411
= 25 438
imp 10413 89
all 10414
imp 10415 89
spec 8957 307 8958
spec 8964 307 8965
mp 2158 10418 2578
mp 10416 10417 10419
mp 10353 10420 2578
mp 2052 10412 10421
mp 9773 2578 10422
intro 10423
* 6 2059
s 10425
= 184 10426
imp 10427 89
all 10428
imp 10429 89
* 1 10426
+ 10431 17
= 142 10432
imp 10433 89
all 10434
imp 10435 89
imp 10436 89
imp 10430 10437
imp 10438 89
subst 627 5 307 2578 7088
* 2154 2092
s 10441
= 7 10442
imp 10443 89
all 10444
imp 10445 89
* 1 10442
+ 10447 5
= 2444 10448
imp 10449 89
all 10450
imp 10451 89
imp 10452 89
imp 10446 10453
imp 10454 89
* 2717 2059
s 10456
= 7 10457
imp 10458 89
all 10459
imp 10460 89
* 1 10457
+ 10462 5
= 142 10463
imp 10464 89
all 10465
imp 10466 89
imp 10467 89
imp 10461 10468
imp 10469 89
= 693 10442
imp 10471 89
all 10472
imp 10473 89
+ 10447 142
= 2444 10475
imp 10476 89
all 10477
imp 10478 89
imp 10479 89
imp 10474 10480
imp 10481 89
* 2717 2444
s 10483
= 2583 10484
imp 10485 89
all 10486
imp 10487 89
* 1 10484
+ 10489 307
= 3229 10490
imp 10491 89
all 10492
imp 10493 89
imp 10494 89
imp 10488 10495
imp 10496 89
= 7 10484
imp 10498 89
all 10499
imp 10500 89
+ 10489 5
= 3229 10502
imp 10503 89
all 10504
imp 10505 89
imp 10506 89
imp 10501 10507
imp 10508 89
imp 10509 7979
imp 10497 10510
* 5981 3229
s 10512
= 184 10513
imp 10514 89
all 10515
imp 10516 89
* 1 10513
+ 10518 17
= 3289 10519
imp 10520 89
all 10521
imp 10522 89
imp 10523 89
imp 10517 10524
imp 10525 89
= 7 10513
imp 10527 89
all 10528
imp 10529 89
+ 10518 5
= 3289 10531
imp 10532 89
all 10533
imp 10534 89
imp 10535 89
imp 10530 10536
imp 10537 89
imp 10538 119
imp 10526 10539
all 10540
* 532 3289
s 10542
= 184 10543
imp 10544 89
all 10545
imp 10546 89
* 1 10543
+ 10548 17
= 3675 10549
imp 10550 89
all 10551
imp 10552 89
imp 10553 89
imp 10547 10554
imp 10555 89
= 7 10543
imp 10557 89
all 10558
imp 10559 89
+ 10548 5
= 3675 10561
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
imp 10560 10566
imp 10567 89
imp 10568 119
imp 10556 10569
all 10570
all 10571
= 3631 1870
imp 10573 89
all 10574
imp 10575 89
imp 10576 89
imp 1868 10577
imp 10578 89
= 3631 1987
imp 10580 89
all 10581
imp 10582 89
imp 10583 89
imp 1986 10584
imp 10585 89
imp 10586 119
imp 10579 10587
all 10588
all 10589
all 10590
spec 2000 2092 2578
spec 10591 2059 10592
spec 10572 307 10593
spec 10541 127 10594
spec 10511 1 10595
mp 10482 10596 2578
mp 10455 10597 2578
subst 10470 127 1 10598 2578
intro 10599
* 6 2444
s 10601
= 184 10602
imp 10603 89
all 10604
imp 10605 89
* 1 10602
+ 10607 17
= 3229 10608
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
imp 10606 10613
imp 10614 89
= 1 438
refl 307
law 10617
subst 10616 307 5 10440 10618
subst 10615 5 307 10619 2578
mp 10455 10600 10620
subst 10439 307 5 10440 10621
mp 9773 2578 10622
intro 10623
mp 10353 10424 10624
intro 10625
dne 10626
intro 10627
intro 10628
gen 10629
gen 10630
mp 10121 10351 10631
intro 10632
intro 10633
mp 10143 2578 2578
intro 10635
intro 10636
mp 10145 2578 10637
intro 10638
dne 10639
mp 10143 10634 10640
intro 10641
mp 10139 2578 2578
intro 10643
intro 10644
mp 10145 2578 10645
intro 10646
dne 10647
mp 10139 10642 10648
intro 10649
mp 10146 10650 2578
mp 10350 2578 10651
intro 10652
gen 10653
mp 10148 10343 10654
intro 10655
dne 10656
mp 10124 2578 10657
intro 10658
gen 10659
mp 10100 10117 10660
intro 10661
dne 10662
mp 10098 2578 10663
intro 10664
gen 10665
mp 10015 10091 10666
intro 10667
dne 10668
intro 10669
= 25 183
imp 10671 89
all 10672
imp 10673 89
imp 201 123
imp 10674 10675
spec 139 208 10285
spec 10676 17 10677
spec 117 1 2578
mp 117 10678 10679
mp 417 10680 2578
mp 1738 10670 10681
intro 10682
intro 10683
gen 10684
mp 10039 10090 10685
mp 10018 10026 10686
intro 10687
intro 10688
intro 10689
gen 10690
gen 10691
gen 10692
gen 10693
mp 2034 10009 10694
intro 10695
+ 1878 5
= 10697 307
imp 10698 89
all 10699
imp 10700 89
imp 10701 89
imp 1986 10702
imp 10703 89
+ 1878 17
= 10705 307
imp 10706 89
all 10707
imp 10708 89
imp 10709 89
imp 1868 10710
imp 10711 89
= 714 10126
imp 10713 89
all 10714
imp 10715 89
* 10126 1
+ 10717 127
= 10718 438
imp 10719 89
all 10720
imp 10721 89
imp 10722 89
imp 10716 10723
imp 10724 89
= 7 10126
imp 10726 89
all 10727
imp 10728 89
+ 10717 5
= 10730 438
imp 10731 89
all 10732
imp 10733 89
imp 10734 89
imp 10729 10735
imp 10736 89
imp 10737 735
imp 10725 10738
* 10153 1
+ 10740 17
= 10741 1914
imp 10742 89
all 10743
imp 10744 89
imp 10745 89
imp 10157 10746
imp 10747 89
= 7 10153
imp 10749 89
all 10750
imp 10751 89
+ 10740 5
= 10753 1914
imp 10754 89
all 10755
imp 10756 89
imp 10757 89
imp 10752 10758
imp 10759 89
imp 10760 119
imp 10748 10761
all 10762
= 1957 2059
imp 10764 89
all 10765
imp 10766 89
imp 10767 89
imp 1956 10768
imp 10769 89
= 538 2059
imp 10771 89
all 10772
imp 10773 89
imp 10774 89
imp 536 10775
imp 10776 89
imp 10777 119
imp 10770 10778
all 10779
all 10780
spec 1976 142 2578
spec 10781 1676 10782
spec 10763 5 10783
spec 10739 1 10784
+ 10131 5
= 438 10786
imp 10787 89
all 10788
imp 10789 89
imp 10790 89
imp 10729 10791
imp 10792 89
imp 10793 10737
* 1909 1
+ 10795 5
= 10796 1914
imp 10797 89
all 10798
imp 10799 89
imp 10800 89
imp 1913 10801
imp 10802 89
imp 1923 10803
all 10804
= 2059 1683
imp 10806 89
all 10807
imp 10808 89
imp 10809 89
imp 1681 10810
imp 10811 89
= 1754 2059
imp 10813 89
all 10814
imp 10815 89
imp 10816 89
imp 1681 10817
imp 10818 89
imp 10812 10819
all 10820
all 10821
spec 1981 142 2578
spec 10822 127 10823
spec 10805 17 10824
spec 10794 5 10825
mp 1877 10826 2578
mp 10712 10785 10827
spec 10794 1 10825
mp 1994 10829 2578
mp 10704 10828 10830
intro 10831
intro 10832
gen 10833
gen 10834
gen 10835
gen 10836
gen 10837
mp 2001 10696 10838
intro 10839
mp 1681 2578 2578
intro 10841
intro 10842
mp 1689 2578 10843
intro 10844
dne 10845
mp 1681 2578 10846
mp 1687 2578 2578
intro 10848
intro 10849
mp 1689 2578 10850
intro 10851
dne 10852
spec 10707 1 2578
* 1836 5
+ 10855 17
= 10856 1
= 1 307
refl 142
law 10859
subst 10858 142 1683 2578 10860
= 10856 42
= 1878 1869
spec 66 1677 2578
spec 10863 1 10864
refl 1754
law 10866
subst 10862 1753 1682 10865 10867
subst 10857 1683 142 10861 10868
mp 1755 10854 10869
intro 10870
mp 10709 2578 10871
intro 10872
gen 10873
mp 1686 10853 10874
intro 10875
dne 10876
mp 1758 10847 10877
intro 10878
intro 10879
gen 10880
gen 10881
gen 10882
gen 10883
mp 1982 10840 10884
intro 10885
imp 704 89
all 10887
= 127 17
+ 699 17
= 700 10890
+ 1 142
= 10892 9827
= 142 127
imp 10893 10894
+ 1 307
= 10896 13
imp 10897 2707
all 10898
spec 46 127 2578
spec 10899 17 10900
spec 10895 699 10901
+ 7695 142
= 10903 1
= 438 1
* 694 1
+ 10906 127
+ 7695 127
= 10907 10908
imp 1738 735
imp 136 10910
spec 229 5 2578
spec 10911 1 10912
= 714 694
imp 10914 89
all 10915
imp 10916 89
= 693 2154
imp 10918 89
all 10919
imp 10920 89
+ 2295 127
= 10922 438
+ 10906 142
= 10924 438
imp 10925 219
imp 10923 10926
imp 10921 10927
= 2583 2717
imp 10929 89
all 10930
imp 10931 89
+ 3946 142
= 10933 1914
* 2154 1
+ 10935 307
= 10936 1914
imp 10937 219
imp 10934 10938
imp 10932 10939
all 10940
= 2651 5981
imp 10942 89
all 10943
imp 10944 89
+ 4199 307
= 10946 2059
* 2717 1
+ 10948 17
= 10949 2059
imp 10950 219
imp 10947 10951
imp 10945 10952
all 10953
all 10954
= 693 5973
imp 10956 89
all 10957
imp 10958 89
+ 7303 127
= 10960 2092
* 5981 1
+ 10962 17
= 10963 2092
imp 10964 219
imp 10961 10965
imp 10959 10966
all 10967
all 10968
all 10969
= 700 2444
= 703 2444
imp 10972 219
imp 10971 10973
imp 698 10974
all 10975
all 10976
all 10977
all 10978
spec 712 307 2578
spec 10979 142 10980
spec 10970 17 10981
spec 10955 127 10982
spec 10941 1 10983
spec 10928 5 10984
mp 10917 10985 2578
mp 704 10986 2578
mp 701 10987 2578
mp 123 10913 10988
= 2583 2154
imp 10990 89
all 10991
imp 10992 89
= 10903 438
= 10907 438
imp 10995 1738
imp 10994 10996
imp 10993 10997
= 2651 2717
imp 10999 89
all 11000
imp 11001 89
+ 3946 307
= 11003 1914
+ 10935 142
= 11005 1914
imp 11006 219
imp 11004 11007
imp 11002 11008
all 11009
= 2718 5981
imp 11011 89
all 11012
imp 11013 89
+ 4199 438
= 11015 2059
imp 11016 10951
imp 11014 11017
all 11018
all 11019
spec 10970 127 10981
spec 11020 17 11021
spec 11010 5 11022
spec 10998 1 11023
mp 698 11024 2578
mp 701 11025 2578
mp 704 11026 2578
mp 219 10989 11027
subst 627 5 1 11028 7088
subst 650 1 5 11029 7060
refl 10890
law 11031
subst 10909 5 1 11030 11032
= 1 10922
refl 703
law 11035
subst 11034 703 307 2578 11036
subst 10905 703 10890 11033 11037
subst 10904 307 10890 11038 2578
mp 10891 10902 11039
mp 10889 2578 11040
intro 11041
gen 11042
mp 10888 2578 11043
intro 11044
dne 11045
mp 37 2578 11046
intro 11047
gen 11048
mp 1960 2578 11049
intro 11050
dne 11051
intro 11052
mp 1968 2578 2578
intro 11054
intro 11055
mp 1970 2578 11056
intro 11057
dne 11058
mp 1968 11053 11059
intro 11060
mp 536 2578 2578
intro 11062
intro 11063
mp 1970 2578 11064
intro 11065
dne 11066
mp 536 11061 11067
intro 11068
mp 1971 11069 2578
intro 11070
mp 1961 2578 2578
intro 11072
intro 11073
mp 1963 2578 11074
intro 11075
dne 11076
mp 1961 11071 11077
intro 11078
mp 1956 2578 2578
intro 11080
intro 11081
mp 1963 2578 11082
intro 11083
dne 11084
mp 1956 11079 11085
intro 11086
mp 1964 11087 2578
intro 11088
intro 11089
gen 11090
gen 11091
gen 11092
gen 11093
mp 1977 10886 11094
intro 11095
+ 5 1682
= 11097 142
spec 10280 1682 2578
* 5 1836
+ 17 11100
= 11101 1
= 25 42
spec 15 5 2578
spec 11103 1682 11104
subst 11102 1683 142 10861 11105
mp 11098 11099 11106
intro 11107
mp 10282 2578 11108
intro 11109
gen 11110
mp 1686 10853 11111
intro 11112
dne 11113
intro 11114
gen 11115
gen 11116
gen 11117
gen 11118
mp 1952 11096 11119
intro 11120
* 6 307
s 11122
* 11123 1
* 10126 17
s 11125
= 11124 11126
imp 11127 89
all 11128
imp 11129 89
imp 575 11130
all 11131
imp 11132 89
all 11133
imp 219 1127
imp 250 11135
all 11136
* 6 438
s 11138
* 11139 1
* 8731 17
s 11141
= 11140 11142
imp 11143 89
all 11144
imp 11145 89
imp 417 11146
all 11147
imp 11148 89
all 11149
imp 11150 89
imp 11137 11151
imp 1157 11152
spec 1850 17 2578
spec 11153 5 11154
mp 571 11155 2578
mp 1900 11156 2578
+ 10131 127
= 5 11158
imp 11159 89
all 11160
imp 11161 89
imp 11162 89
imp 10716 11163
imp 11164 89
imp 2068 9773
imp 2052 11166
all 11167
all 11168
imp 11169 89
imp 11165 11170
imp 11171 89
imp 11172 89
all 11173
imp 11174 89
s 10855
* 1835 307
+ 11177 17
* 11176 11178
+ 307 11179
= 11180 1870
imp 11181 89
all 11182
imp 11183 89
imp 11184 89
imp 1868 11185
imp 11186 89
* 10153 127
s 11188
* 10152 1914
+ 11190 142
* 11189 11191
+ 1914 11192
= 11193 1916
imp 11194 89
all 11195
imp 11196 89
imp 11197 89
imp 1913 11198
imp 11199 89
imp 1923 11200
imp 809 11201
all 11202
all 11203
imp 11204 89
imp 11187 11205
imp 11206 89
s 1753
* 1676 142
+ 11209 5
* 11208 11210
+ 142 11211
spec 11173 11212 2578
= 25 1835
imp 11214 89
all 11215
imp 11216 89
imp 136 8963
spec 190 5 2578
spec 11218 1676 11219
= 143 1835
imp 11221 89
all 11222
imp 11223 89
= 25 142
imp 11225 89
all 11226
imp 11227 89
= 128 307
imp 11229 89
all 11230
imp 11231 89
imp 9561 136
imp 11232 11233
= 143 17
imp 11235 89
all 11236
imp 11237 89
imp 123 2005
imp 11238 11239
all 11240
spec 140 5 2578
spec 11241 127 11242
spec 11234 1676 11243
mp 11228 11244 2578
+ 8629 1
= 11246 1835
imp 11247 89
all 11248
imp 11249 89
= 143 8629
imp 11251 89
all 11252
imp 11253 89
* 51 307
= 9557 11255
imp 11256 89
all 11257
imp 11258 89
+ 11255 1
= 11260 5
imp 11261 89
all 11262
imp 11263 89
imp 11264 9561
imp 11259 11265
= 9569 17
imp 11267 89
all 11268
imp 11269 89
imp 123 9573
imp 11270 11271
all 11272
spec 140 127 2578
spec 11273 8189 11274
spec 11266 1676 11275
= 127 8189
imp 7979 9561
spec 125 127 2578
spec 11278 8189 11279
= 1 8629
spec 56 127 2578
refl 8189
law 11283
subst 11281 8189 127 11282 11284
mp 11277 11280 11285
mp 11254 11276 11286
= 143 142
imp 11288 89
all 11289
imp 11290 89
= 246 532
imp 11292 89
all 11293
imp 11294 89
= 246 692
imp 11296 89
all 11297
imp 11298 89
= 11260 699
imp 11300 89
all 11301
imp 11302 89
imp 9561 11303
imp 11299 11304
= 246 694
imp 11306 89
all 11307
imp 11308 89
+ 7781 1
= 11310 2295
imp 11311 89
all 11312
imp 11313 89
imp 123 11314
imp 11309 11315
all 11316
= 11310 163
imp 11318 89
all 11319
imp 11320 89
imp 123 11321
imp 571 11322
all 11323
all 11324
spec 172 51 2578
spec 11325 183 11326
spec 11317 127 11327
spec 11305 127 11328
spec 530 17 2578
mp 11295 11329 11330
spec 107 127 2578
mp 11291 11331 11332
mp 11250 11287 11333
mp 11224 11245 11334
mp 11217 11220 11335
mp 1868 2578 11336
* 1 11210
+ 11338 142
* 11339 1677
+ 11340 5
= 11212 11341
spec 11182 11339 2578
s 1878
* 11344 11178
+ 307 11345
* 1 11178
+ 11347 307
* 11348 1836
+ 11349 17
= 11346 11350
s 10717
* 10125 438
+ 11353 5
* 11352 11354
+ 438 11355
* 1 11354
+ 11357 438
* 11358 10126
+ 11359 5
= 11356 11360
all 11361
s 10740
* 10152 17
+ 11364 5
* 11363 11365
+ 17 11366
* 1 11365
+ 11368 17
* 11369 10153
+ 11370 5
= 11367 11371
all 11372
all 11373
spec 1863 1676 2578
spec 11374 142 11375
spec 11362 5 11376
spec 11351 1 11377
mp 11342 11343 11378
intro 11379
mp 11184 11337 11380
intro 11381
mp 11187 2578 11382
= 10795 11192
imp 11384 89
all 11385
imp 11386 89
* 9297 1
= 11388 5
imp 11389 89
all 11390
imp 11391 89
+ 2059 5
= 11393 9334
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
imp 9333 11398
imp 11399 89
imp 11392 11400
imp 9341 11401
+ 11353 127
* 11126 11403
= 184 9343
imp 11405 89
all 11406
imp 11407 89
+ 9348 17
= 2092 11409
imp 11410 89
all 11411
imp 11412 89
imp 11413 89
imp 11408 11414
imp 11415 89
* 9343 1
= 11417 5
imp 11418 89
all 11419
imp 11420 89
+ 2092 5
= 11422 11409
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
imp 11408 11427
imp 11428 89
imp 11421 11429
imp 11416 11430
all 11431
= 184 9901
imp 11433 89
all 11434
imp 11435 89
+ 9906 17
= 2444 11437
imp 11438 89
all 11439
imp 11440 89
imp 11441 89
imp 11436 11442
imp 11443 89
* 9901 1
= 11445 5
imp 11446 89
all 11447
imp 11448 89
+ 2444 5
= 11450 11437
imp 11451 89
all 11452
imp 11453 89
imp 11454 89
imp 11436 11455
imp 11456 89
imp 11449 11457
imp 11444 11458
all 11459
all 11460
= 3229 1870
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
imp 1868 11466
imp 11467 89
+ 3229 5
= 11469 1870
imp 11470 89
all 11471
imp 11472 89
imp 11473 89
imp 1868 11474
imp 11475 89
imp 1882 11476
imp 11468 11477
all 11478
all 11479
all 11480
spec 1896 438 2578
spec 11481 307 11482
spec 11461 5 11483
spec 11432 1 11484
spec 11402 11404 11485
mp 1923 11486 2578
= 10795 11189
imp 11488 89
all 11489
imp 11490 89
* 2154 1914
s 11492
* 11493 142
s 11494
= 11388 11495
imp 11496 89
all 11497
imp 11498 89
* 11495 5
= 11388 11500
imp 11501 89
all 11502
imp 11503 89
imp 11499 11504
= 11417 17
imp 11506 89
all 11507
imp 11508 89
= 11417 69
imp 11510 89
all 11511
imp 11512 89
imp 11509 11513
all 11514
spec 997 11123 2578
spec 11515 11126 11516
spec 11505 11403 11517
* 6 1914
s 11519
* 11520 1
= 11521 11495
imp 11522 89
all 11523
imp 11524 89
imp 3009 11525
spec 11526 5 2578
mp 809 11527 2578
mp 11491 11518 11528
mp 11387 11487 11529
intro 11530
intro 11531
gen 11532
gen 11533
mp 11204 11383 11534
intro 11535
mp 11207 11213 11536
intro 11537
mp 11175 2578 11538
intro 11539
gen 11540
mp 11134 11157 11541
intro 11542
dne 11543
intro 11544
intro 11545
intro 11546
gen 11547
gen 11548
gen 11549
gen 11550
mp 1947 11121 11551
intro 11552
mp 1868 2578 2578
intro 11554
intro 11555
mp 1876 2578 11556
intro 11557
dne 11558
mp 1868 2578 11559
mp 1874 2578 2578
intro 11561
intro 11562
mp 1876 2578 11563
intro 11564
dne 11565
+ 438 17
= 11567 11158
imp 11568 89
all 11569
imp 11570 89
= 10717 17
imp 11572 89
all 11573
+ 1914 127
+ 10158 142
= 11575 11576
imp 11577 89
all 11578
imp 11579 89
* 8 10126
+ 11581 127
= 11567 11582
spec 11578 8 2578
* 18 10153
+ 11585 142
= 9827 11586
* 5 10126
+ 11588 127
= 1 1914
refl 438
law 11591
subst 11590 438 11589 2578 11592
* 17 10153
+ 11594 142
+ 11595 1
= 11596 11586
* 10153 5
= 1 11598
refl 10717
law 11600
subst 11599 10717 17 2578 11601
subst 608 17 10717 11602 7357
+ 11595 11598
= 11604 1
* 142 307
* 1 11606
* 5 11606
+ 1691 127
+ 11608 11609
+ 5 11610
+ 7120 11611
+ 11607 11612
+ 1 11613
= 1 11586
= 11586 1
+ 11608 1691
+ 5 11617
+ 7120 11618
+ 11607 11619
+ 1 11620
+ 11621 127
* 307 438
* 5 11623
* 17 11623
* 17 438
+ 11625 11626
+ 17 11627
+ 2202 11628
+ 11624 11629
+ 5 11630
+ 11631 142
= 11632 1
+ 11620 127
+ 1 11634
+ 11630 142
+ 5 11636
= 11637 8
= 11636 1
+ 11619 127
+ 11607 11640
+ 11629 142
+ 11624 11642
+ 11624 1
= 11643 11644
= 11642 1
+ 11618 127
+ 7120 11647
+ 11628 142
+ 2202 11649
+ 2202 1
= 11650 11651
= 11649 1
+ 11617 127
+ 5 11654
+ 11627 142
+ 17 11656
= 11657 25
+ 11627 1
+ 11626 1
+ 11625 11660
= 11659 11661
* 438 1914
* 127 11663
+ 11664 5
+ 11665 1
+ 11664 8
= 11666 11667
all 11668
spec 23 11608 2578
spec 11669 1691 11670
spec 11662 127 11671
refl 11655
law 11673
subst 11658 11654 11610 11672 11674
+ 11628 1
+ 17 11659
= 11676 11677
+ 127 8
= 174 11679
all 11680
spec 23 5 2578
spec 11681 11617 11682
spec 11678 127 11683
subst 11653 11655 11611 11675 11684
refl 11648
law 11686
subst 11652 11647 11611 11685 11687
+ 11629 1
+ 2202 11676
= 11689 11690
* 17 1914
+ 11692 5
+ 11693 1
+ 11692 8
= 11694 11695
all 11696
spec 23 7120 2578
spec 11697 11618 11698
spec 11691 127 11699
subst 11646 11648 11612 11688 11700
refl 11641
law 11702
subst 11645 11640 11612 11701 11703
+ 11630 1
+ 11624 11689
= 11705 11706
* 17 11663
+ 11708 5
+ 11709 1
+ 11708 8
= 11710 11711
all 11712
spec 23 11607 2578
spec 11713 11619 11714
spec 11707 127 11715
subst 11639 11641 11613 11704 11716
refl 11635
law 11718
subst 11638 11634 11613 11717 11719
+ 11631 1
+ 5 11705
= 11721 11722
spec 23 1 2578
spec 22 11620 11724
spec 11723 127 11725
subst 11633 11635 11614 11720 11726
= 11586 10892
= 11585 1
+ 11606 307
+ 51 11730
* 13 11731
+ 5 17
+ 11623 438
+ 51 11734
* 11733 11735
= 11736 1
+ 11607 7120
+ 1 11738
+ 11739 11618
+ 11624 2202
+ 5 11741
+ 11742 11628
= 11743 1
+ 11738 11618
+ 1 11745
+ 11741 11628
+ 5 11747
= 11748 8
+ 11741 1
+ 11624 11651
= 11750 11751
spec 11713 7120 11714
spec 11752 11618 11753
refl 11746
law 11755
subst 11749 11745 11620 11754 11756
+ 11742 1
+ 5 11750
= 11758 11759
spec 22 11738 11724
spec 11760 11618 11761
subst 11744 11746 11621 11757 11762
* 1 11731
* 5 11731
+ 11764 11765
* 5 11735
* 17 11735
+ 11767 11768
= 11769 1
+ 11739 11765
+ 11742 11768
= 11772 11758
= 11768 1
* 5 11730
+ 2397 11775
* 17 51
* 17 11734
+ 11777 11778
= 11779 1
+ 5 11775
+ 17 11778
= 11782 25
+ 11623 1
* 17 11784
+ 11625 70
= 11785 11786
* 127 8
+ 163 271
= 11788 11789
all 11790
spec 74 5 2578
spec 11791 11606 11792
spec 11787 307 11793
refl 11781
law 11795
subst 11783 11775 11617 11794 11796
+ 1 11778
= 11779 11798
spec 53 5 2578
refl 11776
law 11801
subst 11799 2397 5 11800 11802
subst 11780 11781 11618 11797 11803
* 17 246
+ 11777 70
= 11805 11806
spec 11791 51 11792
spec 11807 11730 11808
subst 11774 11776 11618 11804 11809
refl 11771
law 11811
subst 11773 11765 11618 11810 11812
+ 1 11768
= 11769 11814
= 11767 1
* 1 11730
+ 52 11817
* 5 11734
+ 2397 11819
= 11820 1
+ 1 11817
+ 5 11819
= 11823 8
* 5 11784
+ 11624 59
= 11825 11826
spec 74 1 2578
spec 73 11606 11828
spec 11827 307 11829
refl 11822
law 11831
subst 11824 11817 11738 11830 11832
+ 1 11819
= 11820 11834
spec 53 1 2578
refl 11818
law 11837
subst 11835 52 1 11836 11838
subst 11821 11822 11739 11833 11839
* 5 246
+ 2397 59
= 11841 11842
spec 73 51 11828
spec 11843 11730 11844
subst 11816 11818 11739 11840 11845
refl 11766
law 11847
subst 11815 11764 11739 11846 11848
subst 11770 11771 11740 11813 11849
* 11733 1
+ 59 70
= 11851 11852
spec 80 1 2578
spec 79 5 11854
spec 11853 11731 11855
subst 11737 11766 11740 11850 11856
subst 11737 11740 11621 11763 11857
* 13 10126
* 11733 10153
= 11860 11851
= 10153 1
+ 11730 51
+ 11734 51
= 11864 1
+ 51 307
+ 11606 11866
+ 11623 246
+ 51 11784
= 11868 11869
+ 11663 8
+ 11663 1
+ 5 11872
= 11871 11873
all 11874
spec 34 11606 2578
spec 11875 51 11876
spec 11870 307 11877
+ 307 51
+ 11606 11879
+ 438 51
+ 11623 11881
= 11882 11784
+ 1 438
= 9569 11884
spec 15 307 2578
spec 11885 51 11886
refl 11880
law 11888
subst 11883 11879 11866 11887 11889
+ 11734 1
+ 11623 9569
= 11891 11892
+ 11663 5
+ 11894 1
= 11895 11871
all 11896
spec 23 11606 2578
spec 11897 307 11898
spec 11893 51 11899
subst 11865 11880 11867 11890 11900
subst 11865 11867 11731 11878 11901
s 11730
= 1 11864
+ 11730 0
s 11905
+ 11734 0
s 11907
= 11908 208
add0 11730
law 11910
refl 11906
law 11912
subst 11909 11905 11730 11911 11913
addS 11730 0
law 11915
subst 11865 11906 11903 11914 11916
refl 11863
law 11918
subst 11904 11863 11903 11917 11919
= 10153 208
= 10152 1
+ 51 142
* 11923 307
* 11866 438
= 11925 1
+ 307 11606
spec 11885 11606 11886
+ 11255 11606
* 51 438
+ 11930 11623
+ 1 11623
= 11931 11932
spec 56 307 2578
refl 11929
law 11935
subst 11933 11255 307 11934 11936
* 11866 1
+ 55 311
= 11938 11939
spec 4550 142 4551
spec 11940 307 11941
subst 11926 11929 11927 11937 11942
subst 11926 11927 11730 11928 11943
= 10152 7176
= 694 1
+ 142 51
= 9557 10896
spec 15 142 2578
spec 11948 51 11949
= 1 11879
= 11879 1
+ 142 0
s 11953
+ 307 0
s 11955
= 11956 208
add0 142
law 11958
refl 11954
law 11960
subst 11957 11953 142 11959 11961
addS 142 0
law 11963
subst 11952 11954 692 11962 11964
refl 11947
law 11966
subst 11951 11947 692 11965 11967
subst 11946 11947 11923 11950 11968
refl 10125
law 11970
subst 11945 692 11923 11969 11971
subst 11922 11924 11730 11944 11972
refl 10126
law 11974
subst 11921 10125 11730 11973 11975
subst 11862 11903 11863 11920 11976
subst 11862 11863 11731 11902 11977
refl 11859
law 11979
subst 11861 10126 11731 11978 11980
= 11585 10158
spec 11103 1 11104
refl 11581
law 11984
subst 11982 8 13 11983 11985
subst 11729 11859 11732 11981 11986
subst 11729 11732 11621 11858 11987
refl 11582
law 11989
subst 11728 11581 11621 11988 11990
subst 11616 11622 11614 11727 11991
subst 11615 11582 11614 11992 11990
+ 11611 11739
+ 11626 142
+ 11625 11995
+ 17 11996
+ 11997 11742
= 11998 1
+ 7120 11610
+ 11607 12000
+ 1 12001
+ 5 12002
+ 2202 11996
+ 11624 12004
+ 5 12005
+ 17 12006
= 12007 1
+ 5 12001
+ 1 12009
+ 17 12005
+ 5 12011
= 12012 8
= 12011 1
+ 5 12000
+ 11607 12015
+ 17 12004
+ 11624 12017
= 12018 11644
+ 17 11651
+ 2202 25
= 12020 12021
+ 5 128
= 11679 12023
all 12024
spec 34 5 2578
spec 12025 7120 12026
spec 12022 11610 12027
refl 12016
law 12029
subst 12019 12015 11612 12028 12030
+ 17 11644
+ 11624 25
= 12032 12033
spec 12025 11607 12026
spec 12034 12000 12035
subst 12014 12016 11613 12031 12036
refl 12010
law 12038
subst 12013 12009 11613 12037 12039
spec 12025 1 12026
spec 32 12001 12041
subst 12008 12010 11614 12040 12042
+ 11610 11739
+ 5 12044
+ 11996 11742
+ 17 12046
= 12047 25
= 12046 1
+ 7120 11609
+ 11607 12050
+ 1 12051
+ 11608 12052
+ 2202 11995
+ 11624 12054
+ 5 12055
+ 11625 12056
= 12057 1
+ 11608 12051
+ 1 12059
+ 11625 12055
+ 5 12061
= 12062 8
= 12061 1
+ 11608 12050
+ 11607 12065
+ 11625 12054
+ 11624 12067
= 12068 11644
+ 11625 11651
+ 11625 1
+ 2202 12071
= 12070 12072
+ 11664 1
+ 5 12074
= 11667 12075
all 12076
spec 34 11608 2578
spec 12077 7120 12078
spec 12073 11609 12079
refl 12066
law 12081
subst 12069 12065 12000 12080 12082
+ 11625 11644
+ 11624 12071
= 12084 12085
spec 12077 11607 12078
spec 12086 12050 12087
subst 12064 12066 12001 12083 12088
refl 12060
law 12090
subst 12063 12059 12001 12089 12091
+ 11625 8
+ 5 12071
= 12093 12094
spec 12077 1 12078
spec 12095 12051 12096
subst 12058 12060 12002 12092 12097
+ 11609 11739
+ 11608 12099
+ 11995 11742
+ 11625 12101
= 12102 12071
= 12101 1
+ 7120 127
+ 11607 12105
+ 1 12106
+ 1691 12107
+ 2202 142
+ 11624 12109
+ 5 12110
+ 11626 12111
= 12112 1
+ 1691 12106
+ 1 12114
+ 11626 12110
+ 5 12116
= 12117 8
= 12116 1
+ 1691 12105
+ 11607 12120
+ 11626 12109
+ 11624 12122
= 12123 11644
+ 11626 11651
+ 2202 11660
= 12125 12126
+ 8342 8
+ 8342 1
+ 5 12129
= 12128 12130
all 12131
spec 34 1691 2578
spec 12132 7120 12133
spec 12127 127 12134
refl 12121
law 12136
subst 12124 12120 12050 12135 12137
+ 11626 11644
+ 11624 11660
= 12139 12140
spec 12132 11607 12133
spec 12141 12105 12142
subst 12119 12121 12051 12138 12143
refl 12115
law 12145
subst 12118 12114 12051 12144 12146
+ 11626 8
+ 5 11660
= 12148 12149
spec 12132 1 12133
spec 12150 12106 12151
subst 12113 12115 12052 12147 12152
+ 127 11739
+ 1691 12154
+ 142 11742
+ 11626 12156
= 12157 11660
= 12156 1
+ 127 11738
+ 1 12160
+ 142 11741
+ 5 12162
= 12163 8
= 12162 1
+ 127 7120
+ 11607 12166
+ 142 2202
+ 11624 12168
= 12169 11644
= 143 10892
spec 15 127 2578
spec 12171 7120 12172
refl 12167
law 12174
subst 12170 12166 12105 12173 12175
+ 142 11644
+ 11624 143
= 12177 12178
+ 307 8
+ 5 9557
= 12180 12181
all 12182
spec 34 127 2578
spec 12183 11607 12184
spec 12179 7120 12185
subst 12165 12167 12106 12176 12186
refl 12161
law 12188
subst 12164 12160 12106 12187 12189
+ 142 8
+ 5 143
= 12191 12192
spec 12183 1 12184
spec 12193 11738 12194
subst 12159 12161 12107 12190 12195
refl 12155
law 12197
subst 12158 12154 12107 12196 12198
+ 11995 1
+ 11626 143
= 12200 12201
+ 8342 5
+ 12203 1
= 12204 12128
all 12205
spec 23 1691 2578
spec 12206 127 12207
spec 12202 11739 12208
subst 12104 12155 12108 12199 12209
subst 12104 12108 12052 12153 12210
refl 12100
law 12212
subst 12103 12099 12052 12211 12213
+ 11996 1
+ 11625 12200
= 12215 12216
spec 11669 11609 11670
spec 12217 11739 12218
subst 12049 12100 12053 12214 12219
subst 12049 12053 12002 12098 12220
refl 12045
law 12222
subst 12048 12044 12002 12221 12223
+ 11997 1
+ 17 12215
= 12225 12226
spec 11681 11610 11682
spec 12227 11739 12228
subst 11999 12045 12003 12224 12229
subst 11999 12003 11614 12043 12230
+ 11611 10717
+ 11997 11598
= 12233 12225
= 11598 1
* 11731 1
* 11735 5
= 12237 1
* 11730 1
+ 55 12239
* 11734 5
+ 1657 12241
= 12242 1
+ 1 12239
+ 5 12241
= 12245 8
= 12241 1
* 11606 1
+ 12248 311
* 11623 5
+ 12250 439
= 12251 1
+ 11607 311
+ 11624 439
= 12254 11644
= 441 7176
spec 66 307 2578
spec 12256 1 12257
refl 12253
law 12259
subst 12255 311 7120 12258 12260
+ 1 439
= 12251 12262
= 12250 1
* 142 7120
* 307 2202
= 12266 1
* 7680 307
* 1691 1
* 5 311
= 12269 12270
spec 86 1 2578
spec 85 142 12272
spec 12271 307 12273
* 336 307
* 308 438
= 12276 7176
= 311 7120
spec 66 142 2578
spec 12278 1 12279
refl 12275
law 12281
subst 12277 336 7680 12280 12282
= 1 12276
* 308 1
* 307 59
= 12285 12286
* 439 1
* 438 59
= 12288 12289
all 12290
spec 86 142 2578
spec 12291 1 12292
spec 12287 307 12293
subst 12284 12275 12265 12294 12282
subst 12267 12275 12268 12283 12295
subst 12267 12268 11607 12274 12296
* 142 311
* 307 439
= 12299 311
refl 12298
law 12301
subst 12300 311 7120 12258 12302
* 11623 1
* 307 441
= 12304 12305
spec 12291 307 12292
spec 12306 1 12307
subst 12264 12298 12265 12303 12308
subst 12264 12265 11607 12297 12309
refl 12249
law 12311
subst 12263 12248 11607 12310 12312
subst 12252 12253 11738 12261 12313
* 11734 1
+ 12304 441
= 12315 12316
* 11894 1
* 11663 1
+ 12319 59
= 12318 12320
all 12321
spec 80 11606 2578
spec 12322 307 12323
spec 12317 1 12324
subst 12247 12249 11738 12314 12325
refl 12244
law 12327
subst 12246 12239 11738 12326 12328
+ 1 12241
= 12242 12330
spec 56 1 2578
refl 12240
law 12333
subst 12331 55 1 12332 12334
subst 12243 12244 11739 12329 12335
* 11735 1
+ 55 12315
= 12337 12338
spec 4550 11730 4551
spec 12339 1 12340
subst 12238 12240 11739 12336 12341
= 11598 64
subst 12343 10126 11731 11978 11601
subst 12235 12236 11739 12342 12344
refl 12232
law 12346
subst 12234 10717 11739 12345 12347
+ 1 11598
= 11604 12349
= 11595 1
= 11595 10892
= 11594 1
= 11594 70
refl 11588
law 12355
subst 12354 10126 11731 11978 12356
subst 12353 11765 11618 11810 12357
refl 11589
law 12359
subst 12352 11588 11618 12358 12360
subst 12351 11647 11611 11685 12361
+ 11589 10717
refl 12363
law 12364
subst 12350 11589 11611 12362 12365
subst 11605 12232 11994 12348 12366
subst 11605 11994 11614 12231 12367
subst 11605 11614 11582 11993 12368
subst 11597 10717 17 11603 12369
subst 11587 11589 438 11593 12370
mp 11583 11584 12371
intro 12372
mp 11580 2578 12373
intro 12374
gen 12375
mp 11574 2578 12376
intro 12377
dne 12378
mp 11571 2578 12379
intro 12380
gen 12381
mp 1873 11566 12382
intro 12383
dne 12384
mp 1887 11560 12385
intro 12386
intro 12387
intro 12388
gen 12389
gen 12390
gen 12391
gen 12392
gen 12393
mp 1897 11553 12394
intro 12395
* 2035 720
+ 127 12397
= 12398 1
* 5 127
* 1 12400
* 1 1252
* 127 127
* 17 12403
* 1 12404
+ 17 1252
+ 5 12406
+ 12405 12407
+ 12402 12408
+ 12401 12409
+ 64 12410
* 5 720
+ 12412 127
* 12413 692
+ 12414 17
= 1 12415
= 12415 1
+ 12405 12406
+ 12402 12418
+ 12401 12419
+ 64 12420
+ 12421 5
* 5 17
* 5 1247
* 5 1039
* 142 142
* 127 12426
* 5 12427
+ 127 1039
+ 12428 12429
+ 12425 12430
+ 12424 12431
+ 12423 12432
+ 12433 17
= 12434 1
+ 12420 5
+ 64 12436
+ 12432 17
+ 12423 12438
+ 12423 1
= 12439 12440
= 12438 1
+ 12419 5
+ 12401 12443
+ 12431 17
+ 12424 12445
+ 12424 1
= 12446 12447
= 12445 1
+ 12418 5
+ 12402 12450
+ 12430 17
+ 12425 12452
+ 12425 1
= 12453 12454
= 12452 1
+ 12406 5
+ 12405 12457
+ 12429 17
+ 12428 12459
+ 12428 1
= 12460 12461
= 12459 1
+ 5 1252
+ 17 12464
+ 127 25
+ 17 128
= 12466 12467
all 12193
spec 34 17 2578
spec 12469 5 12470
spec 12468 1252 12471
+ 1252 5
+ 17 12473
+ 1039 17
+ 127 12475
= 12476 128
+ 1039 1
+ 1 1039
= 12478 12479
spec 15 1252 2578
spec 12480 5 12481
refl 12474
law 12483
subst 12477 12473 12464 12482 12484
+ 12429 1
+ 127 12478
= 12486 12487
+ 9641 1
= 12489 12191
all 12490
spec 23 17 2578
spec 12491 1252 12492
spec 12488 5 12493
subst 12463 12474 12465 12485 12494
subst 12463 12465 12407 12472 12495
refl 12458
law 12497
subst 12462 12457 12407 12496 12498
+ 12430 1
+ 12428 12486
= 12500 12501
* 307 307
* 142 12503
* 17 12504
+ 12505 5
+ 12506 1
+ 12505 8
= 12507 12508
all 12509
spec 23 12405 2578
spec 12510 12406 12511
spec 12502 5 12512
subst 12456 12458 12408 12499 12513
refl 12451
law 12515
subst 12455 12450 12408 12514 12516
+ 12431 1
+ 12425 12500
= 12518 12519
* 17 11606
+ 12521 5
+ 12522 1
+ 12521 8
= 12523 12524
all 12525
spec 23 12402 2578
spec 12526 12418 12527
spec 12520 5 12528
subst 12449 12451 12409 12517 12529
refl 12444
law 12531
subst 12448 12443 12409 12530 12532
+ 12432 1
+ 12424 12518
= 12534 12535
* 17 2162
+ 12537 5
+ 12538 1
+ 12537 8
= 12539 12540
all 12541
spec 23 12401 2578
spec 12542 12419 12543
spec 12536 5 12544
subst 12442 12444 12410 12533 12545
refl 12437
law 12547
subst 12441 12436 12410 12546 12548
+ 12433 1
+ 12423 12534
= 12550 12551
+ 12473 1
+ 1252 8
= 12553 12554
all 12555
spec 23 64 2578
spec 12556 12420 12557
spec 12552 5 12558
subst 12435 12437 12411 12549 12559
= 12415 42
= 12414 1
+ 12402 17
+ 64 12563
+ 51 127
* 12564 12565
+ 12425 127
+ 12423 12567
* 12568 11923
= 12569 1
+ 64 12401
+ 12571 12419
+ 12423 12424
+ 12573 1
+ 12423 12447
= 12574 12575
spec 12556 12401 12557
spec 12576 12419 12577
* 64 12565
* 12563 12565
+ 12579 12580
* 12423 11923
* 12567 11923
+ 12582 12583
= 12584 1
+ 12571 12580
+ 12573 12583
= 12587 12574
= 12583 1
+ 12402 12405
+ 12590 12406
+ 12425 12428
+ 12592 1
+ 12425 12461
= 12593 12594
spec 12526 12405 12527
spec 12595 12406 12596
* 12402 12565
* 17 12565
+ 12598 12599
* 12425 11923
* 127 11923
+ 12601 12602
= 12603 1
+ 12590 12599
+ 12592 12602
= 12606 12593
= 12602 1
+ 11777 1252
+ 6891 1039
= 12610 12479
spec 53 17 2578
refl 12609
law 12613
subst 12611 11777 17 12612 12614
* 127 246
+ 6891 271
= 12616 12617
* 142 8
+ 334 336
= 12619 12620
all 12621
spec 74 17 2578
spec 12622 51 12623
spec 12618 127 12624
subst 12608 12609 12406 12615 12625
refl 12605
law 12627
subst 12607 12599 12406 12626 12628
+ 1 12602
= 12603 12630
= 12601 1
* 12402 51
* 12402 127
+ 12633 12634
* 12425 51
* 12425 142
+ 12636 12637
= 12638 1
+ 12402 12634
+ 12425 12637
= 12641 12454
= 12637 1
* 1252 127
* 1 12644
* 1039 142
* 5 12646
= 12647 59
* 1039 1
* 127 336
= 12649 12650
* 334 1
* 142 59
= 12652 12653
all 12654
spec 86 17 2578
spec 12655 127 12656
spec 12651 127 12657
refl 12645
law 12659
subst 12648 12644 12404 12658 12660
* 12425 1
* 5 12649
= 12662 12663
spec 85 1252 12272
spec 12664 127 12665
subst 12643 12645 12405 12661 12666
refl 12640
law 12668
subst 12642 12634 12405 12667 12669
+ 1 12637
= 12638 12671
spec 53 12402 2578
refl 12635
law 12674
subst 12672 12633 12402 12673 12675
subst 12639 12640 12590 12670 12676
* 12425 246
+ 12636 12662
= 12678 12679
* 12521 8
* 12521 5
* 12521 1
+ 12682 12683
= 12681 12684
all 12685
spec 74 12402 2578
spec 12686 51 12687
spec 12680 127 12688
subst 12632 12635 12590 12677 12689
refl 12600
law 12691
subst 12631 12598 12590 12690 12692
subst 12604 12605 12591 12629 12693
* 12567 1
+ 12662 271
= 12695 12696
* 12522 1
+ 12683 59
= 12698 12699
all 12700
spec 80 12402 2578
spec 12701 17 12702
spec 12697 12565 12703
subst 12589 12600 12591 12694 12704
subst 12589 12591 12419 12597 12705
refl 12586
law 12707
subst 12588 12580 12419 12706 12708
+ 1 12583
= 12584 12710
= 12582 1
* 64 51
* 64 127
+ 12713 12714
* 12423 51
* 12423 142
+ 12716 12717
= 12718 1
+ 64 12714
+ 12423 12717
= 12721 12440
* 12423 1
* 5 70
= 12723 12724
spec 85 5 12272
spec 12725 127 12726
refl 12720
law 12728
subst 12722 12714 12401 12727 12729
+ 1 12717
= 12718 12731
spec 53 64 2578
refl 12715
law 12734
subst 12732 12713 64 12733 12735
subst 12719 12720 12571 12730 12736
* 12423 246
+ 12716 12723
= 12738 12739
* 1252 8
* 1252 5
* 1252 1
+ 12742 12743
= 12741 12744
all 12745
spec 74 64 2578
spec 12746 51 12747
spec 12740 127 12748
subst 12712 12715 12571 12737 12749
refl 12581
law 12751
subst 12711 12579 12571 12750 12752
subst 12585 12586 12572 12709 12753
* 12568 1
+ 12723 12695
= 12755 12756
* 12473 1
+ 12743 59
= 12758 12759
all 12760
spec 80 64 2578
spec 12761 12563 12762
spec 12757 12565 12763
subst 12570 12581 12572 12754 12764
subst 12570 12572 12421 12578 12765
* 12564 532
* 12568 692
= 12768 12755
= 692 1
+ 127 51
spec 12171 51 12172
= 1 11947
= 11947 1
+ 127 0
s 12775
= 11954 208
add0 127
law 12778
refl 12776
law 12780
subst 12777 12775 127 12779 12781
addS 127 0
law 12783
subst 12774 12776 532 12782 12784
refl 12771
law 12786
subst 12773 12771 532 12785 12787
subst 12770 12771 12565 12772 12788
refl 12767
law 12790
subst 12769 532 12565 12789 12791
* 1 692
= 12414 12793
= 12413 1
+ 64 12402
+ 12796 17
+ 12423 12425
+ 12798 1
+ 12423 12454
= 12799 12800
spec 12556 12402 12557
spec 12801 17 12802
= 12413 9827
= 12412 1
* 1 12464
* 5 25
+ 12423 59
= 12807 12808
spec 73 5 11828
spec 12809 1252 12810
= 12412 59
= 720 1
= 720 42
= 336 7680
spec 66 127 2578
spec 12815 17 12816
refl 1853
law 12818
subst 12814 576 1252 12817 12819
subst 12813 12473 12464 12482 12820
refl 1856
law 12822
subst 12812 1853 12464 12821 12823
subst 12805 12806 12796 12811 12824
refl 1857
law 12826
subst 12804 1856 12796 12825 12827
subst 12795 12797 12564 12803 12828
refl 1858
law 12830
subst 12794 1857 12564 12829 12831
subst 12562 12767 12566 12792 12832
subst 12562 12566 12421 12766 12833
refl 1859
law 12835
subst 12561 1858 12421 12834 12836
subst 12417 12422 12411 12560 12837
subst 12416 1859 12411 12838 12836
+ 12405 12464
+ 12402 12840
+ 12401 12841
+ 64 12842
+ 17 12843
+ 17 1039
+ 12428 12845
+ 12425 12846
+ 12424 12847
+ 12423 12848
+ 127 12849
= 12850 1
+ 17 12842
+ 64 12852
+ 127 12848
+ 12423 12854
= 12855 12440
= 12854 1
+ 17 12841
+ 12401 12858
+ 127 12847
+ 12424 12860
= 12861 12447
= 12860 1
+ 17 12840
+ 12402 12864
+ 127 12846
+ 12425 12866
= 12867 12454
= 12866 1
+ 12405 12465
+ 127 12845
+ 12428 12871
= 12872 12461
refl 12870
law 12874
subst 12873 12465 12407 12472 12875
+ 127 12461
+ 12428 128
= 12877 12878
spec 12469 12405 12470
spec 12879 12464 12880
subst 12869 12870 12408 12876 12881
refl 12865
law 12883
subst 12868 12864 12408 12882 12884
+ 127 12454
+ 12425 128
= 12886 12887
spec 12469 12402 12470
spec 12888 12840 12889
subst 12863 12865 12409 12885 12890
refl 12859
law 12892
subst 12862 12858 12409 12891 12893
+ 127 12447
+ 12424 128
= 12895 12896
spec 12469 12401 12470
spec 12897 12841 12898
subst 12857 12859 12410 12894 12899
refl 12853
law 12901
subst 12856 12852 12410 12900 12902
+ 127 12440
+ 12423 128
= 12904 12905
spec 12469 64 12470
spec 12906 12842 12907
subst 12851 12853 12411 12903 12908
= 12398 128
= 12397 1
+ 1 2322
+ 51 12912
* 12913 12464
* 5 142
+ 5 12915
+ 51 12916
* 12917 12845
= 12918 1
+ 12401 12590
+ 64 12920
+ 12464 12921
+ 12424 12592
+ 12423 12923
+ 12845 12924
= 12925 1
+ 12405 1252
+ 12402 12927
+ 12401 12928
+ 64 12929
+ 5 12930
+ 12428 1039
+ 12425 12932
+ 12424 12933
+ 12423 12934
+ 17 12935
= 12936 1
+ 5 12929
+ 64 12938
+ 17 12934
+ 12423 12940
= 12941 12440
= 12940 1
+ 5 12928
+ 12401 12944
+ 17 12933
+ 12424 12946
= 12947 12447
= 12946 1
+ 5 12927
+ 12402 12950
+ 17 12932
+ 12425 12952
= 12953 12454
+ 17 12461
+ 12428 25
= 12955 12956
spec 12025 12405 12026
spec 12957 1252 12958
refl 12951
law 12960
subst 12954 12950 12840 12959 12961
+ 17 12454
+ 12425 25
= 12963 12964
spec 12025 12402 12026
spec 12965 12927 12966
subst 12949 12951 12841 12962 12967
refl 12945
law 12969
subst 12948 12944 12841 12968 12970
+ 17 12447
+ 12424 25
= 12972 12973
spec 12025 12401 12026
spec 12974 12928 12975
subst 12943 12945 12842 12971 12976
refl 12939
law 12978
subst 12942 12938 12842 12977 12979
+ 17 12440
+ 12423 25
= 12981 12982
spec 12025 64 12026
spec 12983 12929 12984
subst 12937 12939 12843 12980 12985
+ 1252 12921
+ 5 12987
+ 1039 12924
+ 17 12989
= 12990 25
= 12989 1
+ 1252 12920
+ 64 12993
+ 1039 12923
+ 12423 12995
= 12996 12440
= 12995 1
+ 1252 12590
+ 12401 12999
+ 1039 12592
+ 12424 13001
= 13002 12447
= 13001 1
+ 1252 12405
+ 12402 13005
+ 1039 12428
+ 12425 13007
= 13008 12454
spec 12480 12405 12481
refl 13006
law 13011
subst 13009 13005 12927 13010 13012
+ 1039 12454
+ 12425 12478
= 13014 13015
+ 11606 8
+ 11606 1
+ 5 13018
= 13017 13019
all 13020
spec 34 1252 2578
spec 13021 12402 13022
spec 13016 12405 13023
subst 13004 13006 12928 13013 13024
refl 13000
law 13026
subst 13003 12999 12928 13025 13027
+ 1039 12447
+ 12424 12478
= 13029 13030
spec 13021 12401 13022
spec 13031 12590 13032
subst 12998 13000 12929 13028 13033
refl 12994
law 13035
subst 12997 12993 12929 13034 13036
+ 1039 12440
+ 12423 12478
= 13038 13039
spec 13021 64 13022
spec 13040 12920 13041
subst 12992 12994 12930 13037 13042
refl 12988
law 13044
subst 12991 12987 12930 13043 13045
+ 12845 1
+ 17 12478
= 13047 13048
spec 11681 1252 11682
spec 13049 12921 13050
subst 12926 12988 12931 13046 13051
subst 12926 12931 12843 12986 13052
* 51 12464
* 12912 12464
+ 13054 13055
* 51 12845
* 12916 12845
+ 13057 13058
= 13059 1
+ 12464 13055
+ 12845 13058
= 13062 13047
= 13058 1
+ 12401 12405
+ 12796 13065
+ 12424 12428
+ 12798 13067
= 13068 1
+ 12402 13065
+ 64 13070
+ 12425 13067
+ 12423 13072
= 13073 12440
+ 12425 12447
+ 12424 12454
= 13075 13076
+ 12521 1
+ 5 13078
= 12524 13079
all 13080
spec 34 12402 2578
spec 13081 12401 13082
spec 13077 12405 13083
refl 13071
law 13085
subst 13074 13070 12920 13084 13086
spec 12801 13065 12802
subst 13069 13071 12921 13087 13088
* 2322 12464
+ 12806 13090
* 5 12845
* 12915 12845
+ 13092 13093
= 13094 1
+ 12796 13090
+ 12798 13093
= 13097 12799
= 13093 1
* 2322 5
* 2322 1252
+ 13100 13101
* 12915 17
* 12915 1039
+ 13103 13104
= 13105 1
+ 12401 13101
+ 12424 13104
= 13108 12447
= 13104 1
* 127 1252
* 1 13111
* 142 1039
* 5 13113
= 13114 59
= 13113 1
* 576 127
* 719 142
= 13118 7680
refl 13117
law 13120
subst 13119 576 1252 12817 13121
= 1 13118
* 719 1
* 142 271
= 13124 13125
all 12287
spec 86 127 2578
spec 13127 17 13128
spec 13126 127 13129
subst 13123 13117 13111 13130 13121
subst 13116 13117 12644 13122 13131
subst 13116 12644 12404 12658 13132
refl 13112
law 13134
subst 13115 13111 12404 13133 13135
* 12915 1
* 5 336
= 13137 13138
spec 85 127 12272
spec 13139 1252 13140
subst 13110 13112 12405 13136 13141
refl 13107
law 13143
subst 13109 13101 12405 13142 13144
+ 1 13104
= 13105 13146
= 13103 1
* 1 163
* 5 161
= 13150 59
spec 12815 5 12816
refl 13149
law 13153
subst 13151 163 12400 13152 13154
spec 13139 5 13140
subst 13148 13149 12401 13155 13156
refl 13102
law 13158
subst 13147 13100 12401 13157 13159
subst 13106 13107 13065 13145 13160
* 12915 25
+ 13103 13137
= 13162 13163
* 1242 8
* 1242 5
* 1242 1
+ 13166 13167
= 13165 13168
all 13169
spec 74 2322 2578
spec 13170 5 13171
spec 13164 1252 13172
subst 13099 13102 13065 13161 13173
refl 13096
law 13175
subst 13098 13090 13065 13174 13176
+ 1 13093
= 13094 13178
refl 13091
law 13180
subst 13179 12806 12796 12811 13181
subst 13095 13096 13066 13177 13182
* 12916 1
+ 59 13137
= 13184 13185
spec 79 2322 11854
spec 13186 12464 13187
subst 13064 13091 13066 13183 13188
subst 13064 13066 12921 13089 13189
refl 13061
law 13191
subst 13063 13055 12921 13190 13192
+ 1 13058
= 13059 13194
= 13057 1
* 51 1252
+ 1657 13197
* 51 1039
+ 7781 13199
= 13200 1
+ 5 13197
+ 17 13199
= 13203 25
spec 56 1252 2578
refl 13202
law 13206
subst 13204 13197 1252 13205 13207
+ 1 13199
= 13200 13209
spec 56 5 2578
refl 13198
law 13212
subst 13210 1657 5 13211 13213
subst 13201 13202 12464 13208 13214
* 51 25
+ 7781 55
= 13216 13217
* 51 8
+ 1657 55
= 13219 13220
all 13221
spec 74 51 2578
spec 13222 5 13223
spec 13218 1252 13224
subst 13196 13198 12464 13215 13225
refl 13056
law 13227
subst 13195 13054 12464 13226 13228
subst 13060 13061 12922 13193 13229
* 12917 1
+ 55 13184
= 13231 13232
spec 4550 12912 4551
spec 13233 12464 13234
subst 12919 13056 12922 13230 13235
subst 12919 12922 12843 13053 13236
* 12913 1853
* 12917 720
= 13239 13231
refl 13238
law 13241
subst 13240 1853 12464 12821 13242
* 1 720
= 12397 13244
= 2035 1
+ 12912 51
+ 12916 51
= 13248 1
+ 51 2322
+ 1 13250
+ 5 246
+ 51 8
= 13252 13253
spec 34 1 2578
spec 33 51 13255
spec 13254 2322 13256
+ 2322 51
+ 1 13258
+ 12915 51
+ 5 13260
= 13261 8
+ 12915 1
+ 1 12915
= 13263 13264
spec 15 2322 2578
spec 13265 51 13266
refl 13259
law 13268
subst 13262 13258 13250 13267 13269
+ 12916 1
+ 5 13263
= 13271 13272
spec 22 2322 11724
spec 13273 51 13274
subst 13249 13259 13251 13270 13275
subst 13249 13251 12913 13257 13276
s 12912
= 1 13248
+ 12912 0
s 13280
+ 12916 0
s 13282
= 13283 208
add0 12912
law 13285
refl 13281
law 13287
subst 13284 13280 12912 13286 13288
addS 12912 0
law 13290
subst 13249 13281 13278 13289 13291
refl 13247
law 13293
subst 13279 13247 13278 13292 13294
= 2035 208
= 699 1
* 12565 1
* 11923 5
= 13299 1
+ 55 271
+ 1657 334
= 13302 1
+ 1 271
+ 5 334
= 13305 8
spec 12815 1 12816
refl 13304
law 13308
subst 13306 271 2322 13307 13309
+ 1 334
= 13302 13311
refl 13301
law 13313
subst 13312 55 1 12332 13314
subst 13303 13304 12912 13310 13315
* 11923 1
+ 55 336
= 13317 13318
spec 4550 127 4551
spec 13319 1 13320
subst 13300 13301 12912 13316 13321
= 699 64
refl 537
law 13324
subst 13323 532 12565 12789 13325
subst 13297 13298 12912 13322 13326
refl 1852
law 13328
subst 13296 537 12912 13327 13329
subst 13246 13278 13247 13295 13330
subst 13246 13247 12913 13277 13331
refl 1854
law 13333
subst 13245 1852 12913 13332 13334
subst 12911 13238 12914 13243 13335
subst 12911 12914 12843 13237 13336
refl 1855
law 13338
subst 12910 1854 12843 13337 13339
subst 12399 12844 12411 12909 13340
subst 12399 12411 1859 12839 13341
gen 13342
gen 13343
gen 13344
gen 13345
mp 1864 12396 13346
intro 13347
imp 417 11130
all 13349
imp 13350 89
all 13351
imp 13352 89
imp 219 13353
all 13354
spec 13354 1 2578
spec 107 1 2578
mp 107 13356 13357
intro 13358
imp 536 11130
all 13360
imp 13361 89
all 13362
imp 13363 89
imp 396 13364
imp 13354 13365
all 13366
imp 1274 1842
all 13368
imp 13369 89
all 13370
imp 13371 89
imp 112 13372
ind 13354
* 6 127
s 13375
* 13376 1
* 1677 0
s 13378
= 13377 13379
imp 13380 89
all 13381
imp 13382 89
imp 1274 13383
all 13384
spec 13370 0 2578
spec 196 1 2578
imp 112 201
imp 1675 13388
= 714 17
imp 13390 89
all 13391
imp 13392 89
imp 123 7889
imp 13393 13394
all 13395
spec 140 208 2578
spec 13396 0 13397
spec 13389 1 13398
mp 1274 13399 2578
spec 112 1 2578
mp 112 13400 13401
mp 195 13387 13402
intro 13403
dne 13404
intro 13405
gen 13406
mp 13385 13386 13407
intro 13408
intro 13409
mp 13373 13374 13410
spec 10676 5 10677
mp 117 13412 10679
mp 396 13413 2578
mp 219 2578 13414
= 7 692
imp 13416 89
all 13417
imp 13418 89
* 10153 17
s 13420
= 11140 13421
imp 13422 89
all 13423
imp 13424 89
imp 13419 13425
all 13426
imp 13427 89
all 13428
imp 13429 89
* 1800 5
= 13431 11352
imp 13432 89
all 13433
imp 13434 89
imp 13435 89
all 13436
= 128 127
imp 13438 89
all 13439
imp 13440 89
* 1909 5
= 13442 11363
imp 13443 89
all 13444
imp 13445 89
imp 13446 89
all 13447
imp 13448 89
imp 575 13449
imp 11291 13450
imp 10151 13451
imp 805 13452
imp 9711 10201
imp 250 13454
all 13455
* 2054 5
s 11388
= 13457 13458
imp 13459 89
all 13460
imp 13461 89
imp 13462 89
all 13463
imp 13464 89
imp 396 13465
imp 10282 13466
imp 13456 13467
imp 10197 13468
all 13469
imp 1792 6053
imp 250 13471
all 13472
* 2087 5
* 9417 1
s 13475
= 13474 13476
imp 13477 89
all 13478
imp 13479 89
imp 13480 89
all 13481
imp 13482 89
imp 396 13483
imp 1191 13484
imp 13473 13485
imp 5188 13486
all 13487
all 13488
spec 1816 127 2578
spec 13489 17 13490
spec 13470 17 13491
spec 13453 5 13492
mp 1157 13493 2578
mp 1795 13494 2578
spec 107 17 2578
mp 13441 13495 13496
mp 413 13497 2578
= 7 694
imp 13499 89
all 13500
imp 13501 89
* 11493 17
s 13503
= 11521 13504
imp 13505 89
all 13506
imp 13507 89
imp 13502 13508
all 13509
imp 13510 89
all 13511
imp 13512 89
= 7 2154
imp 13514 89
all 13515
imp 13516 89
* 10426 1
* 10457 17
s 13519
= 13518 13520
imp 13521 89
all 13522
imp 13523 89
imp 13517 13524
all 13525
imp 13526 89
all 13527
imp 13528 89
* 142 13504
+ 13530 17
* 11493 13531
s 13532
= 11521 13533
imp 13534 89
all 13535
imp 13536 89
imp 13502 13537
all 13538
* 17 11352
+ 13540 1
spec 13527 13541 2578
* 2087 1
= 13543 5
imp 13544 89
all 13545
imp 13546 89
s 11598
* 11189 13548
* 127 13548
+ 13550 5
* 10153 13551
s 13552
= 1 13533
* 11493 1
s 13555
* 142 13556
+ 13557 1
* 11493 13558
s 13559
* 11495 13556
= 13560 13561
* 10457 1
s 13563
* 5 13564
+ 13565 1
* 10457 13566
s 13567
* 10457 5
s 13569
* 13570 13564
= 13568 13571
all 13572
spec 1827 10153 2578
spec 13573 127 13574
spec 13562 5 13575
refl 13553
law 13577
subst 13554 13553 13549 13576 13578
imp 7368 89
* 11495 13504
= 11521 13581
imp 13582 89
all 13583
imp 13584 89
* 10457 307
s 13586
= 13543 13587
imp 13588 89
all 13589
imp 13590 89
* 13587 5
= 13543 13592
imp 13593 89
all 13594
imp 13595 89
imp 13591 13596
= 11445 17
imp 13598 89
all 13599
imp 13600 89
= 11445 69
imp 13602 89
all 13603
imp 13604 89
imp 13601 13605
all 13606
* 208 438
s 13608
spec 997 13609 2578
spec 13607 11189 13610
spec 13597 13548 13611
= 13518 13587
imp 13613 89
all 13614
imp 13615 89
imp 3009 13616
spec 13617 1 2578
spec 225 1 2578
spec 224 142 13619
spec 647 1 2578
spec 646 142 13621
mp 13502 13622 2578
mp 9565 13620 13623
mp 13580 13624 2578
mp 728 13618 13625
mp 11525 13612 13626
mp 13585 2578 13627
intro 13628
* 10457 127
s 13630
* 13587 13631
= 13518 13632
imp 13633 89
all 13634
imp 13635 89
subst 650 1 142 2578 7060
* 2154 2059
s 13638
* 13639 1
= 13640 5
imp 13641 89
all 13642
imp 13643 89
* 13548 11189
= 1 13581
* 11495 1
* 1 11495
= 13647 13648
spec 66 11189 2578
spec 13649 13548 13650
refl 13549
law 13652
subst 13646 13549 13645 13651 13653
* 9387 1
= 13655 13504
imp 13656 89
all 13657
imp 13658 89
= 13640 13631
imp 13660 89
all 13661
imp 13662 89
* 13631 5
= 13640 13664
imp 13665 89
all 13666
imp 13667 89
imp 13663 13668
* 2717 2092
s 13670
* 13671 1
= 13672 17
imp 13673 89
all 13674
imp 13675 89
= 13672 69
imp 13677 89
all 13678
imp 13679 89
imp 13676 13680
all 13681
spec 997 9358 2578
spec 13682 13548 13683
spec 13669 11189 13684
* 9358 17
= 13686 13548
spec 13657 17 2578
mp 13687 13688 2578
intro 13689
mp 13659 13685 13690
subst 13644 13645 13549 13654 13691
subst 13636 142 1 13637 13692
mp 13585 2578 13693
intro 13694
mp 13580 13629 13695
intro 13696
dne 13697
subst 13547 13549 13553 13579 13698
intro 13699
gen 13700
mp 13539 13542 13701
intro 13702
mp 13529 2578 13703
intro 13704
gen 13705
mp 13434 2578 13706
intro 13707
dne 13708
mp 13513 2578 13709
intro 13710
gen 13711
mp 13437 13498 13712
intro 13713
dne 13714
mp 13430 2578 13715
intro 13716
gen 13717
mp 13352 13415 13718
intro 13719
dne 13720
intro 13721
intro 13722
gen 13723
mp 13367 13411 13724
mp 13355 13359 13725
intro 13726
intro 13727
gen 13728
gen 13729
mp 1851 13348 13730
intro 13731
s 163
* 17 13733
+ 13734 5
* 127 13735
s 13736
= 13737 1
* 17 17
* 5 13739
* 1 13740
+ 6709 12423
+ 13741 13742
+ 51 13743
s 576
* 13745 13733
= 1 13746
= 13746 1
+ 51 12423
+ 51 6709
* 13749 13750
+ 51 1252
+ 51 12400
* 13752 13753
= 13754 1
+ 13741 12423
+ 13750 13756
* 5 12404
+ 13758 1252
+ 13753 13759
= 13760 1
+ 6709 13756
+ 51 13762
+ 12400 13759
+ 51 13764
= 13765 246
+ 13758 1
+ 12400 13767
+ 12400 1
+ 13758 13769
= 13768 13770
+ 1247 8
+ 1247 1
+ 5 13773
= 13772 13774
all 13775
spec 34 6709 2578
spec 13776 13741 13777
spec 13771 12423 13778
refl 13763
law 13780
subst 13766 13762 13743 13779 13781
+ 13753 1
+ 51 13769
= 13783 13784
+ 4546 1
= 13786 13253
all 13787
spec 23 51 2578
spec 13788 6709 13789
spec 13785 13756 13790
subst 13761 13763 13744 13782 13791
* 51 13750
* 12423 13750
+ 13793 13794
* 51 13753
* 1252 13753
+ 13796 13797
= 13798 1
+ 13750 13794
+ 13753 13797
= 13801 13783
= 13797 1
+ 12423 13741
+ 1252 1
+ 1 1252
= 13805 13806
spec 15 12423 2578
spec 13807 13741 13808
* 12423 6709
+ 12716 13810
* 1252 51
* 1252 12400
+ 13812 13813
= 13814 1
+ 12423 13810
+ 1252 13813
= 13817 13805
= 13813 1
* 1 13739
* 5 13820
* 5 12403
* 17 13822
= 13823 1
* 64 13739
spec 12725 13739 12726
* 59 13739
* 69 12403
* 1 12403
= 13828 13829
refl 13827
law 13831
subst 13830 59 64 6712 13832
= 1 13828
* 163 1
* 127 59
= 13835 13836
all 13837
spec 86 5 2578
spec 13838 1 13839
spec 84 13739 13840
subst 13834 13827 13821 13841 13832
subst 13824 13827 13825 13833 13842
subst 13824 13825 13741 13826 13843
* 17 6709
* 5 13845
* 127 12400
* 17 13847
= 13848 70
= 13847 1
* 6709 17
* 12400 1
* 5 271
= 13852 13853
spec 85 17 12272
spec 13854 17 13855
* 70 17
* 163 127
= 13858 2322
= 271 2322
spec 66 17 2578
spec 13860 1 13861
refl 13857
law 13863
subst 13859 70 6709 13862 13864
= 1 13858
spec 12655 1 12656
spec 13837 17 13867
subst 13866 13857 13845 13868 13864
subst 13850 13857 13851 13865 13869
subst 13850 13851 13820 13856 13870
refl 13846
law 13872
subst 13849 13845 13820 13871 13873
* 17 271
= 12743 13875
spec 13838 17 13839
spec 13876 6709 13877
subst 13819 13846 13821 13874 13878
subst 13819 13821 13741 13844 13879
refl 13816
law 13881
subst 13818 13810 13741 13880 13882
+ 1 13813
= 13814 13884
spec 53 12423 2578
refl 13811
law 13887
subst 13885 12716 12423 13886 13888
subst 13815 13816 13804 13883 13889
* 1252 246
+ 13812 12743
= 13891 13892
* 1039 8
* 1039 5
+ 13895 12649
= 13894 13896
all 13897
spec 74 12423 2578
spec 13898 51 13899
spec 13893 6709 13900
subst 13803 13811 13804 13890 13901
subst 13803 13804 13756 13809 13902
refl 13800
law 13904
subst 13802 13794 13756 13903 13905
+ 1 13797
= 13798 13907
= 13796 1
* 51 6709
+ 6875 13910
* 51 12400
+ 6875 13912
= 13913 1
+ 51 13910
+ 51 13912
= 13916 246
spec 56 6709 2578
refl 13915
law 13919
subst 13917 13910 6709 13918 13920
+ 1 13912
= 13913 13922
refl 13911
law 13924
subst 13923 6875 51 6876 13925
subst 13914 13915 13750 13921 13926
* 51 246
+ 6875 55
= 13928 13929
spec 13222 51 13223
spec 13930 6709 13931
subst 13909 13911 13750 13927 13932
refl 13795
law 13934
subst 13908 13793 13750 13933 13935
subst 13799 13800 13757 13906 13936
* 13752 1
+ 55 12743
= 13938 13939
spec 4550 12423 4551
spec 13940 13750 13941
subst 13755 13795 13757 13937 13942
subst 13755 13757 13744 13792 13943
* 13749 1818
* 13752 13733
= 13946 13938
= 13733 1
+ 6709 51
+ 1 12400
= 13769 13950
spec 15 6709 2578
spec 13951 51 13952
s 6709
+ 12400 51
= 1 13955
= 13955 1
+ 6709 0
s 13958
+ 12400 0
s 13960
= 13961 208
add0 6709
law 13963
refl 13959
law 13965
subst 13962 13958 6709 13964 13966
addS 6709 0
law 13968
subst 13957 13959 13954 13967 13969
refl 13949
law 13971
subst 13956 13949 13954 13970 13972
= 13733 208
refl 1818
law 13975
subst 13974 70 6709 13862 13976
subst 13948 13954 13949 13973 13977
subst 13948 13949 13750 13953 13978
refl 13945
law 13980
subst 13947 1818 13750 13979 13981
* 1 13733
= 13746 13983
= 13745 1
+ 12423 51
spec 13807 51 13808
s 12423
+ 1252 51
= 1 13989
= 13989 1
+ 12423 0
s 13992
+ 1252 0
s 13994
= 13995 208
add0 12423
law 13997
refl 13993
law 13999
subst 13996 13992 12423 13998 14000
addS 12423 0
law 14002
subst 13991 13993 13988 14001 14003
refl 13986
law 14005
subst 13990 13986 13988 14004 14006
= 13745 208
spec 13860 5 13861
refl 1823
law 14010
subst 14008 69 12423 14009 14011
subst 13985 13988 13986 14007 14012
subst 13985 13986 13749 13987 14013
refl 1824
law 14015
subst 13984 1823 13749 14014 14016
subst 13748 13945 13751 13982 14017
subst 13748 13751 13744 13944 14018
subst 13747 1824 13744 14019 14016
+ 13743 51
+ 12400 1252
+ 13758 14022
+ 14023 51
= 14024 1
+ 51 13742
+ 13741 14026
+ 13758 246
+ 51 13767
= 14028 14029
* 17 12427
+ 14031 8
+ 14031 1
+ 5 14033
= 14032 14034
all 14035
spec 34 13741 2578
spec 14036 51 14037
spec 14030 13742 14038
+ 13742 51
+ 13741 14040
+ 14022 51
+ 13758 14042
= 14043 13767
= 14042 1
+ 6709 13749
+ 12400 246
= 14047 13784
spec 13776 51 13777
spec 14048 12423 14049
+ 6709 13986
+ 12400 13989
= 14052 13769
refl 14051
law 14054
subst 14053 13986 13749 13987 14055
+ 14022 1
+ 12400 13805
= 14057 14058
+ 1247 5
+ 14060 1
= 14061 13772
all 14062
spec 23 6709 2578
spec 14063 12423 14064
spec 14059 51 14065
subst 14045 14051 14046 14056 14066
subst 14045 14046 14026 14050 14067
refl 14041
law 14069
subst 14044 14040 14026 14068 14070
+ 14023 1
+ 13758 14057
= 14072 14073
+ 14031 5
+ 14075 1
= 14076 14032
all 14077
spec 23 13741 2578
spec 14078 13742 14079
spec 14074 51 14080
subst 14025 14041 14027 14071 14081
subst 14025 14027 13744 14039 14082
s 13743
= 1 14024
+ 13743 0
s 14086
+ 14023 0
s 14088
= 14089 208
add0 13743
law 14091
refl 14087
law 14093
subst 14090 14086 13743 14092 14094
addS 13743 0
law 14096
subst 14025 14087 14084 14095 14097
refl 14021
law 14099
subst 14085 14021 14084 14098 14100
= 13737 208
= 13736 1
* 1 12423
+ 14104 5
+ 1 14105
* 17 14106
* 5 1252
+ 14108 17
+ 5 14109
* 127 14110
= 14111 1
* 17 14105
+ 70 14113
* 127 14109
+ 163 14115
= 14116 1
+ 6709 14113
+ 12400 14115
= 14119 13769
= 14115 1
* 17 14104
+ 14122 69
* 127 14108
+ 14124 576
= 14125 1
+ 13741 69
+ 13758 576
= 14128 13767
refl 14127
law 14130
subst 14129 69 12423 14009 14131
+ 1 576
= 14125 14133
= 14124 1
* 17 12423
* 1 14136
* 5 13111
= 14138 59
= 13111 1
* 12423 17
spec 13876 17 13877
* 69 17
= 13117 2322
refl 14143
law 14145
subst 14144 69 12423 14009 14146
= 1 13117
* 127 70
= 1206 14149
spec 12655 5 12656
spec 14150 17 14151
subst 14148 14143 14136 14152 14146
subst 14140 14143 14141 14147 14153
subst 14140 14141 13740 14142 14154
refl 14137
law 14156
subst 14139 14136 13740 14155 14157
* 6709 12423
spec 13854 12423 13855
* 70 12423
* 163 1252
= 14162 12402
refl 14161
law 14164
subst 14163 70 6709 13862 14165
= 1 14162
spec 13837 12423 13867
subst 14167 14161 14122 14168 14165
subst 14135 14161 14159 14166 14169
subst 14135 14159 14137 14160 14170
subst 14135 14137 13741 14158 14171
refl 14123
law 14173
subst 14134 14122 13741 14172 14174
subst 14126 14127 13756 14132 14175
+ 14108 1
* 127 14177
+ 14124 271
= 14178 14179
spec 12622 14104 12623
spec 14180 5 14181
subst 14121 14123 13756 14176 14182
refl 14118
law 14184
subst 14120 14113 13756 14183 14185
+ 1 14115
= 14116 14187
refl 14114
law 14189
subst 14188 70 6709 13862 14190
subst 14117 14118 13762 14186 14191
spec 12622 1 12623
spec 11790 14105 14193
subst 14112 14114 13762 14192 14194
subst 14112 13762 13743 13779 14195
= 13736 271
= 13735 1
+ 14105 1
+ 14109 5
= 14200 1
+ 14104 13
+ 14108 8
+ 5 14177
= 14203 14204
* 17 1039
+ 14206 8
+ 14206 1
+ 5 14208
= 14207 14209
all 14210
spec 34 14104 2578
spec 14211 1 14212
spec 14205 5 14213
+ 14104 8
+ 14108 18
= 14216 14177
refl 14215
law 14218
subst 14217 8 13 11983 14219
+ 14109 1
+ 14108 25
= 14221 14222
+ 14206 5
+ 14224 1
= 14225 14207
all 14226
spec 23 14104 2578
spec 14227 5 14228
spec 14223 1 14229
subst 14201 14215 14202 14220 14230
subst 14201 14202 14106 14214 14231
= 13735 13
= 13734 1
* 5 13750
* 17 13753
= 14236 1
+ 5 14104
spec 11103 14104 11104
* 5 6709
+ 2397 14240
* 17 12400
+ 11777 14242
= 14243 1
+ 5 14240
+ 17 14242
= 14246 25
= 14242 1
* 64 17
spec 12725 17 12726
* 59 17
* 69 127
= 14252 2322
refl 14251
law 14254
subst 14253 59 64 6712 14255
= 1 14252
spec 84 17 13840
subst 14257 14251 14240 14258 14255
subst 14248 14251 14249 14256 14259
subst 14248 14249 14104 14250 14260
refl 14245
law 14262
subst 14247 14240 14104 14261 14263
+ 1 14242
= 14243 14265
refl 14241
law 14267
subst 14266 2397 5 11800 14268
subst 14244 14245 14238 14264 14269
spec 11807 6709 11808
subst 14237 14241 14238 14270 14271
subst 14237 14238 14105 14239 14272
= 13734 70
refl 1819
law 14275
subst 14274 1818 13750 13979 14276
subst 14234 14235 14105 14273 14277
refl 1820
law 14279
subst 14233 1819 14105 14278 14280
subst 14198 14199 14106 14232 14281
refl 1821
law 14283
subst 14197 1820 14106 14282 14284
subst 14103 14107 13743 14196 14285
refl 1822
law 14287
subst 14102 1821 13743 14286 14288
subst 13738 14084 14021 14101 14289
subst 13738 14021 13744 14083 14290
subst 13738 13744 1824 14020 14291
gen 14292
gen 14293
gen 14294
mp 1828 13732 14295
intro 14296
* 8731 5
* 9358 1
s 14299
= 14298 14300
imp 14301 89
all 14302
imp 14303 89
imp 14304 89
all 14305
imp 14306 89
= 58 307
imp 14308 89
all 14309
spec 10150 208 2578
spec 530 1 2578
mp 530 14311 14312
= 128 142
imp 14314 89
all 14315
imp 14316 89
imp 2005 201
imp 1161 14318
spec 13396 17 13397
spec 14319 127 14320
+ 208 5
= 14322 17
spec 415 5 2578
+ 6 17
= 14325 1
+ 51 13
+ 183 5
= 1 14328
= 14328 1
+ 51 17
+ 14331 5
= 14332 1
+ 51 18
= 14334 246
refl 13253
law 14336
subst 14335 8 13 11983 14337
+ 14331 1
+ 51 25
= 14339 14340
spec 13788 5 13789
spec 14341 1 14342
subst 14333 13253 14327 14338 14343
= 14328 13
= 183 1
+ 5 51
spec 11103 51 11104
+ 17 51
= 1 14349
= 14349 1
+ 5 0
s 14352
+ 17 0
s 14354
= 14355 208
add0 5
law 14357
refl 14353
law 14359
subst 14356 14352 5 14358 14360
addS 5 0
law 14362
subst 14351 14353 6 14361 14363
refl 14347
law 14365
subst 14350 14347 6 14364 14366
subst 14346 14347 4546 14348 14367
refl 7
law 14369
subst 14345 6 4546 14368 14370
subst 14330 13786 14327 14344 14371
subst 14329 7 14327 14372 14370
+ 246 5
spec 13788 1 13789
spec 13787 5 14375
= 14325 42
= 6 1
+ 1 51
spec 15 1 2578
spec 14 51 14380
= 1 14347
= 14347 1
+ 1 0
s 14384
= 14353 208
add0 1
law 14387
refl 14385
law 14389
subst 14386 14384 1 14388 14390
addS 1 0
law 14392
subst 14383 14385 208 14391 14393
refl 14379
law 14395
subst 14382 14379 208 14394 14396
subst 14378 14379 246 14381 14397
refl 14322
law 14399
subst 14377 208 246 14398 14400
subst 14326 14374 14327 14376 14401
subst 14326 14327 7 14373 14402
subst 14326 7 17 2578 14403
mp 14323 14324 14404
intro 14405
mp 417 14321 14406
mp 14317 14407 2578
mp 575 14313 14408
* 10304 5
s 13655
= 14410 14411
imp 14412 89
all 14413
imp 14414 89
imp 14415 89
all 14416
imp 14417 89
* 8731 1
* 8730 8730
* 8730 14420
s 14421
= 14419 14422
imp 14423 89
all 14424
= 246 8730
imp 14426 89
all 14427
imp 14428 89
spec 1780 1796 2578
= 246 699
imp 14431 89
all 14432
imp 14433 89
imp 250 14434
imp 11299 14435
spec 1733 183 2578
spec 14436 307 14437
mp 11295 14438 11330
mp 10197 14439 2578
mp 14429 14430 14440
* 694 2059
s 14442
* 14443 5
s 13640
= 14444 14445
imp 14446 89
all 14447
imp 14448 89
imp 14449 89
all 14450
imp 14451 89
* 692 17
* 692 10303
* 14453 14454
+ 14455 5
* 10304 14456
= 14457 14411
imp 14458 89
all 14459
imp 14460 89
* 532 8730
* 2416 14462
+ 14463 1
spec 14450 14464 2578
* 8731 14464
* 9358 14463
s 14467
= 14466 14468
spec 14459 14463 2578
= 14457 1
* 8731 14463
+ 14472 14419
* 10304 14455
+ 14474 14410
= 14475 1
+ 14472 14422
* 10303 10303
* 10303 14478
s 14479
+ 14474 14480
= 14481 1
* 1908 14463
s 14483
+ 14472 14484
* 9296 14455
s 14486
+ 14474 14487
= 14488 1
+ 8731 1908
* 14490 14463
s 14491
+ 10304 9296
* 14493 14455
s 14494
* 1 14455
s 14496
= 14495 14497
= 1 9387
= 9387 1
+ 532 183
* 14501 438
s 14502
+ 692 532
* 14504 1914
s 14505
= 14506 1
+ 8730 1908
s 14508
= 1 14493
+ 10304 1
+ 10303 1
s 14512
= 14511 14513
spec 11 8730 2578
spec 14514 1908 14515
refl 14490
law 14517
subst 14510 14490 14509 14516 14518
= 14506 208
* 14504 1
+ 702 537
= 14521 14522
+ 694 5
* 14524 1
+ 10906 59
= 14525 14526
all 14527
spec 80 532 2578
spec 14528 183 14529
spec 14523 438 14530
refl 14503
law 14532
subst 14520 14502 14508 14531 14533
subst 14507 14509 14490 14519 14534
s 7199
= 9387 14536
+ 532 17
s 14538
= 1 14504
addS 532 17
law 14541
refl 14501
law 14543
subst 14540 14501 14539 14542 14544
= 694 208
+ 692 127
= 1 14547
refl 14538
law 14549
subst 14548 14538 142 2578 14550
refl 692
law 14552
subst 14546 142 14538 14551 14553
subst 11946 14539 14501 14545 14554
refl 9358
law 14556
subst 14537 692 14501 14555 14557
subst 14500 14503 14490 14535 14558
subst 14499 9358 14490 14559 14557
refl 14492
law 14561
subst 14498 14490 9358 14560 14562
+ 14472 14483
s 14564
+ 14474 14486
s 14566
= 14567 208
= 1 14494
* 14493 1
* 10304 1
* 9296 1
+ 14571 14572
= 14570 14573
+ 14443 5
* 14575 1
* 14443 1
+ 14577 59
= 14576 14578
all 14579
spec 80 8731 2578
spec 14580 1908 14581
spec 14574 14463 14582
refl 14491
law 14584
subst 14569 14491 14564 14583 14585
refl 14565
law 14587
subst 14568 14564 14491 14586 14588
addS 14472 14483
law 14590
subst 14489 14565 14492 14589 14591
subst 14489 14492 14468 14563 14592
+ 14474 208
= 14481 14594
= 1 14486
= 14486 1
* 183 2416
* 438 14462
* 14598 14599
* 1914 14454
* 1 14601
= 14602 14479
* 532 14453
= 1 14604
= 14604 1
* 183 5
* 532 14607
* 532 17
* 692 14609
= 14610 702
refl 14608
law 14612
subst 14611 14607 438 2578 14613
+ 14108 12400
+ 12423 14615
+ 5 14616
= 1 14610
= 14610 1
+ 5 12423
* 12565 14620
* 11923 12406
= 14622 1
+ 14620 14615
+ 12406 1
+ 17 13805
= 14625 14626
spec 11681 12423 11682
spec 14627 14615 14628
* 51 14620
* 127 14620
+ 14630 14631
* 51 12406
* 142 12406
+ 14633 14634
= 14635 1
+ 14620 14631
+ 12406 14634
= 14638 14625
= 14634 1
+ 12400 14108
+ 1 1247
= 13773 14642
spec 15 12400 2578
spec 14643 14108 14644
* 127 12423
+ 163 14646
* 142 1252
+ 161 14648
= 14649 1
+ 12400 14646
+ 1247 14648
= 14652 13773
= 14648 1
* 5 576
* 17 719
= 14656 70
refl 14655
law 14658
subst 14657 576 1252 12817 14659
* 12400 17
* 1247 1
* 17 336
= 14662 14663
spec 13838 127 13839
spec 14664 17 14665
* 163 17
* 161 127
= 14668 2322
refl 14667
law 14670
subst 14669 163 12400 13152 14671
= 1 14668
* 161 1
* 142 70
= 14674 14675
spec 13127 5 13128
spec 14676 17 14677
subst 14673 14667 14646 14678 14671
subst 14654 14667 14661 14672 14679
subst 14654 14661 14655 14666 14680
subst 14654 14655 14108 14660 14681
refl 14651
law 14683
subst 14653 14646 14108 14682 14684
+ 1 14648
= 14649 14686
refl 14647
law 14688
subst 14687 163 12400 13152 14689
subst 14650 14651 14641 14685 14690
* 142 25
+ 161 336
= 14692 14693
* 307 8
+ 308 311
= 14695 14696
all 14697
spec 74 127 2578
spec 14698 5 14699
spec 14694 12423 14700
subst 14640 14647 14641 14691 14701
subst 14640 14641 14615 14645 14702
refl 14637
law 14704
subst 14639 14631 14615 14703 14705
+ 1 14634
= 14635 14707
= 14633 1
* 51 12423
+ 1657 14710
+ 7781 13197
= 14712 1
+ 5 14710
+ 17 13197
= 14715 25
spec 56 12423 2578
refl 14714
law 14718
subst 14716 14710 12423 14717 14719
+ 1 13197
= 14712 14721
refl 14711
law 14723
subst 14722 1657 5 13211 14724
subst 14713 14714 14620 14720 14725
spec 13218 12423 13224
subst 14709 14711 14620 14726 14727
refl 14632
law 14729
subst 14708 14630 14620 14728 14730
subst 14636 14637 14624 14706 14731
spec 13319 14620 13320
subst 14623 14632 14624 14732 14733
subst 14623 14624 14617 14629 14734
* 12565 14607
* 11923 14609
= 14737 13317
= 14609 1
* 14331 5
* 12565 17
= 14741 1
+ 1657 69
+ 7781 576
= 14744 1
+ 5 69
+ 17 576
= 14747 25
refl 14746
law 14749
subst 14748 69 12423 14009 14750
= 14744 14133
refl 14743
law 14753
subst 14752 1657 5 13211 14754
subst 14745 14746 14620 14751 14755
= 13298 13301
spec 4550 17 4551
spec 14757 5 14758
subst 14742 14743 14620 14756 14759
= 14609 6709
= 532 1
spec 9828 51 9829
= 1 12771
= 12771 1
= 12776 208
add0 17
law 14767
refl 14355
law 14769
subst 14766 14354 17 14768 14770
addS 17 0
law 14772
subst 14765 14355 183 14771 14773
refl 14349
law 14775
subst 14764 14349 183 14774 14776
subst 14762 14349 14331 14763 14777
refl 14607
law 14779
subst 14761 183 14331 14778 14780
subst 14739 14740 14620 14760 14781
refl 14736
law 14783
subst 14738 14607 14620 14782 14784
* 1 14609
= 14610 14786
subst 14787 532 12565 12789 14613
subst 14619 14736 14621 14785 14788
subst 14619 14621 14617 14735 14789
subst 14618 14608 14617 14790 14613
+ 5 12400
* 14331 14792
+ 17 1247
* 12565 14794
= 14795 1
+ 12423 14108
+ 14792 14797
+ 1252 14206
+ 14794 14799
= 14800 1
+ 12400 14797
+ 5 14802
+ 1247 14799
+ 17 14804
= 14805 25
= 14804 1
+ 12423 14641
+ 1247 14206
+ 1252 14809
= 14810 13805
refl 14808
law 14812
subst 14811 14641 14615 14645 14813
+ 1247 13805
+ 1252 13773
= 14815 14816
+ 2162 8
+ 2162 1
+ 5 14819
= 14818 14820
all 14821
spec 34 12400 2578
spec 14822 12423 14823
spec 14817 14108 14824
subst 14807 14808 14616 14814 14825
refl 14803
law 14827
subst 14806 14802 14616 14826 14828
+ 14794 1
+ 17 13773
= 14830 14831
spec 11681 12400 11682
spec 14832 14797 14833
subst 14801 14803 14617 14829 14834
* 51 14792
* 17 14792
+ 14836 14837
* 51 14794
* 127 14794
+ 14839 14840
= 14841 1
+ 14792 14837
+ 14794 14840
= 14844 14830
= 14840 1
+ 69 14242
* 127 1247
+ 576 14848
= 14849 1
+ 12423 14242
+ 1252 14848
= 14852 13805
= 14848 1
* 12423 127
spec 13876 127 13877
* 576 142
= 14857 7680
refl 14252
law 14859
subst 14858 69 12423 14009 14860
= 1 14857
spec 14150 127 14151
subst 14862 14252 14242 14863 14860
subst 14854 14252 14855 14861 14864
subst 14854 14855 14108 14856 14865
refl 14851
law 14867
subst 14853 14242 14108 14866 14868
+ 1 14848
= 14849 14870
refl 14847
law 14872
subst 14871 69 12423 14009 14873
subst 14850 14851 14797 14869 14874
* 127 25
+ 576 271
= 14876 14877
spec 12622 5 12623
spec 14878 12400 14879
subst 14846 14847 14797 14875 14880
refl 14843
law 14882
subst 14845 14837 14797 14881 14883
+ 1 14840
= 14841 14885
= 14839 1
+ 1657 13912
* 51 1247
+ 7781 14889
= 14890 1
+ 5 13912
+ 17 14889
= 14893 25
spec 56 12400 2578
refl 14892
law 14896
subst 14894 13912 12400 14895 14897
+ 1 14889
= 14890 14899
refl 14888
law 14901
subst 14900 1657 5 13211 14902
subst 14891 14892 14792 14898 14903
spec 13218 12400 13224
subst 14887 14888 14792 14904 14905
refl 14838
law 14907
subst 14886 14836 14792 14906 14908
subst 14842 14843 14798 14884 14909
spec 14757 14792 14758
subst 14796 14838 14798 14910 14911
subst 14796 14798 14617 14835 14912
* 14331 2416
* 12565 14453
= 14915 13298
= 14453 1
* 12565 5
* 11923 17
= 14919 1
+ 1657 163
+ 7781 161
= 14922 1
+ 5 163
+ 17 161
= 14925 25
refl 14924
law 14927
subst 14926 163 12400 13152 14928
+ 1 161
= 14922 14930
refl 14921
law 14932
subst 14931 1657 5 13211 14933
subst 14923 14924 14792 14929 14934
spec 13319 5 13320
subst 14920 14921 14792 14935 14936
= 14453 6709
refl 2416
law 14939
subst 14938 532 12565 12789 14940
subst 14917 14918 14792 14937 14941
refl 14914
law 14943
subst 14916 2416 14792 14942 14944
* 1 14453
= 14604 14946
refl 14598
law 14948
subst 14947 183 14331 14778 14949
subst 14606 14914 14793 14945 14950
subst 14606 14793 14617 14913 14951
subst 14606 14617 14608 14791 14952
subst 14606 14608 8730 14614 14953
subst 14605 14598 8730 14954 14949
* 10303 1
= 14956 14479
= 1 14601
= 14601 1
* 438 532
* 14960 8730
* 1914 692
* 14962 10303
* 1 10303
= 14963 14964
= 2379 7199
spec 66 438 2578
spec 14966 532 14967
refl 14961
law 14969
subst 14965 14960 8730 14968 14970
= 1 14963
* 14962 1
* 1914 702
= 14973 14974
* 2526 1
* 2059 59
= 14976 14977
all 14978
spec 86 438 2578
spec 14979 532 14980
spec 14975 8730 14981
subst 14972 14961 14599 14982 14970
subst 14959 14961 14420 14971 14983
refl 14599
law 14985
subst 14958 14599 14420 14984 14986
refl 14421
law 14988
subst 14957 14420 14599 14987 14989
subst 14603 8730 14598 14955 14990
* 14453 1
* 9296 14992
* 14604 2379
= 14993 14994
* 9342 59
* 699 2528
= 14996 14997
all 14998
* 7695 59
* 2295 70
= 15000 15001
all 15002
all 15003
spec 1787 183 2578
spec 15004 438 15005
spec 14999 2416 15006
spec 14995 14462 15007
subst 14597 14600 14421 14991 15008
refl 14483
law 15010
subst 14596 14483 14421 15009 15011
refl 14477
law 15013
subst 14595 14421 14483 15012 15014
subst 14482 14485 14468 14593 15015
+ 14474 1
= 14475 15017
refl 14473
law 15019
subst 15018 14419 14422 2578 15020
subst 14476 14477 14468 15016 15021
+ 14455 1
* 10304 15023
+ 14474 14571
= 15024 15025
* 14443 8
+ 14444 14577
= 15027 15028
all 15029
spec 74 8731 2578
spec 15030 14463 15031
spec 15026 1 15032
subst 14471 14473 14468 15022 15033
mp 14469 14470 15034
intro 15035
mp 14461 14465 15036
intro 15037
mp 14452 2578 15038
intro 15039
gen 15040
mp 14425 14441 15041
intro 15042
dne 15043
mp 14418 2578 15044
intro 15045
gen 15046
mp 14310 14409 15047
intro 15048
dne 15049
mp 14307 2578 15050
intro 15051
gen 15052
mp 395 2578 15053
intro 15054
dne 15055
intro 15056
intro 15057
intro 15058
intro 15059
gen 15060
gen 15061
gen 15062
gen 15063
mp 1817 14297 15064
intro 15065
* 719 69
= 15067 1
* 127 83
* 127 69
* 142 15070
= 15071 1
* 127 12724
* 161 163
= 1 15074
spec 14676 70 14677
refl 1783
law 15077
subst 15075 1783 15073 15076 15078
= 15071 336
= 15070 1
* 17 163
= 1 15082
= 15082 1
= 15082 70
refl 12724
law 15086
subst 15085 70 6709 13862 15087
subst 15084 14240 14104 14261 15088
subst 15083 12724 14104 15089 15087
* 17 64
= 14646 1
* 1 69
= 14655 59
refl 15093
law 15095
subst 15094 69 12423 14009 15096
* 6709 5
spec 13854 5 13855
* 70 5
= 14667 6709
refl 15100
law 15102
subst 15101 70 6709 13862 15103
= 1 14667
spec 13837 5 13867
subst 15105 15100 15091 15106 15103
subst 15092 15100 15098 15104 15107
subst 15092 15098 15093 15099 15108
subst 15092 15093 14104 15097 15109
= 15070 271
refl 83
law 15112
subst 15111 59 64 6712 15113
subst 15081 15091 14104 15110 15114
subst 15081 14104 12724 15090 15115
refl 15069
law 15117
subst 15080 83 12724 15116 15118
subst 15072 15073 1783 15079 15119
spec 13126 59 13129
subst 15068 15069 1783 15120 15121
gen 15122
gen 15123
gen 15124
gen 15125
mp 1788 15066 15126
intro 15127
spec 525 1 2578
mp 250 15129 2578
* 183 1
* 17 13739
s 15132
= 15131 15133
imp 15134 89
all 15135
imp 15136 89
s 59
* 6 15138
= 15139 1775
spec 15135 15138 2578
s 64
* 208 15142
* 1 1
* 1 15144
s 15145
= 15143 15146
subst 627 5 208 2578 7088
* 6 5
s 15149
* 8976 15150
= 15151 1
+ 15144 15145
+ 15144 15153
+ 15144 15154
+ 1 15155
+ 1 15156
+ 1 15157
+ 51 15158
+ 51 15159
* 208 208
* 208 15161
s 15162
* 6 6
* 6 15164
s 15165
= 1 15166
= 15166 1
+ 15159 51
+ 1773 1774
+ 1773 15170
+ 1773 15171
+ 5 15172
+ 5 15173
+ 5 15174
+ 51 15175
+ 15176 51
= 15177 1
+ 15158 51
+ 51 15179
+ 15175 51
+ 51 15181
= 15182 246
= 15181 1
+ 51 15157
+ 1 15185
spec 13254 15157 13256
+ 15157 51
+ 1 15188
+ 15174 51
+ 5 15190
= 15191 8
= 15190 1
+ 51 15156
+ 1 15194
spec 13254 15156 13256
+ 15156 51
+ 1 15197
+ 15173 51
+ 5 15199
= 15200 8
= 15199 1
+ 51 15155
+ 1 15203
spec 13254 15155 13256
+ 15155 51
+ 1 15206
+ 15172 51
+ 5 15208
= 15209 8
= 15208 1
+ 51 15154
+ 15144 15212
+ 1773 246
+ 1773 1
+ 51 15215
= 15214 15216
+ 13739 8
+ 13739 1
+ 5 15219
= 15218 15220
all 15221
spec 34 15144 2578
spec 15222 51 15223
spec 15217 15154 15224
+ 15154 51
+ 15144 15226
+ 15171 51
+ 1773 15228
= 15229 15215
= 15228 1
+ 51 15153
+ 15144 15232
spec 15217 15153 15224
+ 15153 51
+ 15144 15235
+ 15170 51
+ 1773 15237
= 15238 15215
= 15237 1
+ 51 15145
+ 15144 15241
spec 15217 15145 15224
+ 15145 51
+ 15144 15244
+ 1774 51
+ 1773 15246
= 15247 15215
+ 1774 1
+ 1 1774
= 15249 15250
spec 15 15145 2578
spec 15251 51 15252
refl 15245
law 15254
subst 15248 15244 15241 15253 15255
+ 15170 1
+ 1773 15249
= 15257 15258
+ 13739 5
+ 15260 1
= 15261 15218
all 15262
spec 23 15144 2578
spec 15263 15145 15264
spec 15259 51 15265
subst 15240 15245 15242 15256 15266
subst 15240 15242 15232 15243 15267
refl 15236
law 15269
subst 15239 15235 15232 15268 15270
+ 15171 1
+ 1773 15257
= 15272 15273
spec 15263 15153 15264
spec 15274 51 15275
subst 15231 15236 15233 15271 15276
subst 15231 15233 15212 15234 15277
refl 15227
law 15279
subst 15230 15226 15212 15278 15280
+ 15172 1
+ 1773 15272
= 15282 15283
spec 15263 15154 15264
spec 15284 51 15285
subst 15211 15227 15213 15281 15286
subst 15211 15213 15203 15225 15287
refl 15207
law 15289
subst 15210 15206 15203 15288 15290
+ 15173 1
+ 5 15282
= 15292 15293
spec 22 15155 11724
spec 15294 51 15295
subst 15202 15207 15204 15291 15296
subst 15202 15204 15194 15205 15297
refl 15198
law 15299
subst 15201 15197 15194 15298 15300
+ 15174 1
+ 5 15292
= 15302 15303
spec 22 15156 11724
spec 15304 51 15305
subst 15193 15198 15195 15301 15306
subst 15193 15195 15185 15196 15307
refl 15189
law 15309
subst 15192 15188 15185 15308 15310
+ 15175 1
+ 5 15302
= 15312 15313
spec 22 15157 11724
spec 15314 51 15315
subst 15184 15189 15186 15311 15316
subst 15184 15186 15159 15187 15317
refl 15180
law 15319
subst 15183 15179 15159 15318 15320
+ 15176 1
+ 51 15312
= 15322 15323
spec 13788 15158 13789
spec 15324 51 15325
subst 15178 15180 15160 15321 15326
s 15159
= 1 15177
+ 15159 0
s 15330
+ 15176 0
s 15332
= 15333 208
add0 15159
law 15335
refl 15331
law 15337
subst 15334 15330 15159 15336 15338
addS 15159 0
law 15340
subst 15178 15331 15328 15339 15341
refl 15169
law 15343
subst 15329 15169 15328 15342 15344
= 15166 208
= 15165 1
+ 1 15144
+ 1 15348
+ 51 15349
* 246 15350
+ 5 1773
+ 5 15352
+ 51 15353
* 4546 15354
= 15355 1
+ 1 15154
+ 15350 15357
+ 5 15171
+ 15354 15359
= 15360 1
+ 15349 15357
+ 51 15362
+ 15353 15359
+ 51 15364
= 15365 246
= 15364 1
+ 15348 15357
+ 1 15368
+ 15352 15359
+ 5 15370
= 15371 8
= 15370 1
+ 15144 15357
+ 1 15374
+ 1773 15359
+ 5 15376
= 15377 8
+ 1773 8
+ 5 15215
= 15379 15380
spec 15222 1 15223
spec 15381 15154 15382
refl 15375
law 15384
subst 15378 15374 15156 15383 15385
+ 15352 1
= 15387 15380
spec 22 15144 11724
spec 15388 15357 15389
subst 15373 15375 15157 15386 15390
refl 15369
law 15392
subst 15372 15368 15157 15391 15393
+ 15353 1
+ 5 15387
= 15395 15396
spec 22 15348 11724
spec 15397 15357 15398
subst 15367 15369 15158 15394 15399
refl 15363
law 15401
subst 15366 15362 15158 15400 15402
+ 15354 1
+ 51 15395
= 15404 15405
spec 13788 15349 13789
spec 15406 15357 15407
subst 15361 15363 15159 15403 15408
* 51 15350
* 1 15350
+ 15410 15411
* 51 15354
* 5 15354
+ 15413 15414
= 15415 1
+ 15350 15411
+ 15354 15414
= 15418 15404
= 15414 1
* 1 15349
+ 52 15421
* 5 15353
+ 2397 15423
= 15424 1
+ 1 15421
+ 5 15423
= 15427 8
= 15423 1
* 1 15348
+ 15144 15430
* 5 15352
+ 1773 15432
= 15433 15215
* 5 8
+ 1773 59
= 15435 15436
spec 73 1 11828
spec 15437 15144 15438
refl 15431
law 15440
subst 15434 15430 15153 15439 15441
spec 15437 15348 15438
subst 15429 15431 15154 15442 15443
refl 15426
law 15445
subst 15428 15421 15154 15444 15446
+ 1 15423
= 15424 15448
refl 15422
law 15450
subst 15449 52 1 11836 15451
subst 15425 15426 15357 15447 15452
spec 11843 15349 11844
subst 15420 15422 15357 15453 15454
refl 15417
law 15456
subst 15419 15411 15357 15455 15457
+ 1 15414
= 15415 15459
= 15413 1
* 51 15349
+ 6875 15462
* 51 15353
+ 6875 15464
= 15465 1
+ 51 15462
+ 51 15464
= 15468 246
= 15464 1
* 51 15348
+ 55 15471
* 51 15352
+ 1657 15473
= 15474 1
+ 1 15471
+ 5 15473
= 15477 8
= 15473 1
* 51 15144
+ 55 15480
* 51 1773
+ 1657 15482
= 15483 1
+ 1 15480
+ 5 15482
= 15486 8
spec 56 15144 2578
refl 15485
law 15489
subst 15487 15480 15144 15488 15490
+ 1 15482
= 15483 15492
refl 15481
law 15494
subst 15493 55 1 12332 15495
subst 15484 15485 15348 15491 15496
spec 13222 1 13223
spec 13221 15144 15498
subst 15479 15481 15348 15497 15499
refl 15476
law 15501
subst 15478 15471 15348 15500 15502
+ 1 15473
= 15474 15504
refl 15472
law 15506
subst 15505 55 1 12332 15507
subst 15475 15476 15349 15503 15508
spec 13221 15348 15498
subst 15470 15472 15349 15509 15510
refl 15467
law 15512
subst 15469 15462 15349 15511 15513
+ 1 15464
= 15465 15515
refl 15463
law 15517
subst 15516 6875 51 6876 15518
subst 15466 15467 15350 15514 15519
spec 13930 15349 13931
subst 15461 15463 15350 15520 15521
refl 15412
law 15523
subst 15460 15410 15350 15522 15524
subst 15416 15417 15358 15458 15525
spec 4550 1 4551
spec 4549 15350 15527
subst 15356 15412 15358 15526 15528
subst 15356 15358 15159 15409 15529
* 246 15161
* 4546 15164
= 15532 4547
= 15164 1
* 246 246
* 4546 4546
= 15536 1
+ 246 15348
spec 13787 15348 14375
* 1 246
+ 13928 15540
* 51 4546
* 5 4546
+ 15542 15543
= 15544 1
+ 246 15540
+ 4546 15543
= 15547 13786
= 15543 1
+ 52 15144
+ 2397 1773
+ 1 1773
= 15551 15552
refl 15550
law 15554
subst 15553 52 1 11836 15555
spec 11843 1 11844
subst 15549 15550 15348 15556 15557
refl 15546
law 15559
subst 15548 15540 15348 15558 15560
+ 1 15543
= 15544 15562
= 15542 1
+ 6875 1657
= 15565 1
+ 51 55
+ 51 1657
= 15568 246
refl 15567
law 15570
subst 15569 55 1 12332 15571
+ 1 1657
= 15565 15573
refl 13929
law 15575
subst 15574 6875 51 6876 15576
subst 15566 15567 246 15572 15577
spec 13930 1 13931
subst 15564 13929 246 15578 15579
refl 15541
law 15581
subst 15563 13928 246 15580 15582
subst 15545 15546 15538 15561 15583
spec 4549 246 15527
subst 15537 15541 15538 15584 15585
subst 15537 15538 15350 15539 15586
* 246 208
* 4546 6
= 15589 4547
refl 15588
law 15591
subst 15590 208 246 14398 15592
* 1 6
= 15164 15594
refl 15161
law 15596
subst 15595 208 246 14398 15597
subst 15534 15588 15535 15593 15598
subst 15534 15535 15350 15587 15599
refl 15531
law 15601
subst 15533 15161 15350 15600 15602
* 1 15164
= 15165 15604
refl 15162
law 15606
subst 15605 208 246 14398 15607
subst 15347 15531 15351 15603 15608
subst 15347 15351 15159 15530 15609
refl 15163
law 15611
subst 15346 15162 15159 15610 15612
subst 15168 15328 15169 15345 15613
subst 15168 15169 15160 15327 15614
subst 15167 15163 15160 15615 15612
+ 51 246
+ 51 15348
* 15617 15618
+ 51 4546
+ 51 15352
* 15620 15621
= 15622 1
+ 1 15357
+ 51 15624
+ 15618 15625
+ 5 15359
+ 51 15627
+ 15621 15628
= 15629 1
+ 15348 15625
+ 51 15631
+ 15352 15628
+ 51 15633
= 15634 246
= 15633 1
+ 15144 15625
+ 1 15637
+ 1773 15628
+ 5 15639
= 15640 8
= 15639 1
+ 15144 15624
+ 51 15643
+ 1773 15627
+ 51 15645
= 15646 246
= 15645 1
spec 15381 15357 15382
subst 15648 15375 15157 15386 15649
refl 15644
law 15651
subst 15647 15643 15157 15650 15652
spec 15217 15624 15224
subst 15642 15644 15185 15653 15654
refl 15638
law 15656
subst 15641 15637 15185 15655 15657
spec 15388 15625 15389
subst 15636 15638 15186 15658 15659
subst 15636 15186 15159 15187 15660
refl 15632
law 15662
subst 15635 15631 15159 15661 15663
+ 15621 1
+ 51 15387
= 15665 15666
spec 13788 15348 13789
spec 15667 15625 15668
subst 15630 15632 15160 15664 15669
* 51 15618
* 246 15618
+ 15671 15672
* 51 15621
* 4546 15621
+ 15674 15675
= 15676 1
+ 15618 15672
+ 15621 15675
= 15679 15665
= 15675 1
+ 1 15153
+ 15618 15682
+ 5 15170
+ 15621 15684
= 15685 1
+ 15348 15682
+ 51 15687
+ 15352 15684
+ 51 15689
= 15690 246
= 15689 1
+ 15144 15682
+ 1 15693
+ 1773 15684
+ 5 15695
= 15696 8
spec 15381 15153 15382
refl 15694
law 15699
subst 15697 15693 15357 15698 15700
spec 15388 15682 15389
subst 15692 15694 15624 15701 15702
refl 15688
law 15704
subst 15691 15687 15624 15703 15705
spec 15667 15682 15668
subst 15686 15688 15625 15706 15707
* 1 15618
+ 15671 15709
* 5 15621
+ 15674 15711
= 15712 1
+ 15618 15709
+ 15621 15711
= 15715 15665
= 15711 1
+ 52 15430
+ 2397 15432
= 15719 1
+ 1 15430
+ 5 15432
= 15722 8
refl 15721
law 15724
subst 15723 15430 15153 15439 15725
+ 1 15432
= 15719 15727
refl 15718
law 15729
subst 15728 52 1 11836 15730
subst 15720 15721 15682 15726 15731
spec 11843 15348 11844
subst 15717 15718 15682 15732 15733
refl 15714
law 15735
subst 15716 15709 15682 15734 15736
+ 1 15711
= 15712 15738
= 15674 1
+ 6875 15471
+ 6875 15473
= 15742 1
+ 51 15471
+ 51 15473
= 15745 246
refl 15744
law 15747
subst 15746 15471 15348 15500 15748
= 15742 15504
refl 15741
law 15751
subst 15750 6875 51 6876 15752
subst 15743 15744 15618 15749 15753
spec 13930 15348 13931
subst 15740 15741 15618 15754 15755
refl 15710
law 15757
subst 15739 15671 15618 15756 15758
subst 15713 15714 15683 15737 15759
spec 4549 15618 15527
subst 15681 15710 15683 15760 15761
subst 15681 15683 15625 15708 15762
refl 15678
law 15764
subst 15680 15672 15625 15763 15765
+ 1 15675
= 15676 15767
refl 15673
law 15769
subst 15768 15671 15618 15756 15770
subst 15677 15678 15626 15766 15771
* 15620 1
+ 55 4547
= 15773 15774
spec 4550 246 4551
spec 15775 15618 15776
subst 15623 15673 15626 15772 15777
subst 15623 15626 15160 15670 15778
* 208 1
s 15780
* 15617 15781
* 15620 15150
= 15783 15773
= 15150 1
+ 15348 51
+ 15352 51
= 15787 1
+ 51 15144
+ 1 15789
spec 13254 15144 13256
+ 15144 51
+ 1 15792
+ 1773 51
+ 5 15794
= 15795 8
= 15215 15552
spec 15 15144 2578
spec 15797 51 15798
refl 15793
law 15800
subst 15796 15792 15789 15799 15801
spec 15388 51 15389
subst 15788 15793 15790 15802 15803
subst 15788 15790 15618 15791 15804
s 15348
= 1 15787
+ 15348 0
s 15808
+ 15352 0
s 15810
= 15811 208
add0 15348
law 15813
refl 15809
law 15815
subst 15812 15808 15348 15814 15816
addS 15348 0
law 15818
subst 15788 15809 15806 15817 15819
refl 15786
law 15821
subst 15807 15786 15806 15820 15822
= 15150 208
= 15149 1
* 246 1
* 4546 5
= 15827 1
+ 55 15144
+ 1657 1773
= 15830 15552
refl 15829
law 15832
subst 15831 55 1 12332 15833
spec 4549 1 15527
subst 15828 15829 15348 15834 15835
= 15149 64
refl 15780
law 15838
subst 15837 208 246 14398 15839
subst 15825 15826 15348 15836 15840
refl 15781
law 15842
subst 15824 15780 15348 15841 15843
subst 15785 15806 15786 15823 15844
subst 15785 15786 15618 15805 15845
refl 15782
law 15847
subst 15784 15781 15618 15846 15848
* 1 15150
= 15151 15850
s 208
= 8976 1
+ 246 51
+ 4546 51
= 15855 1
+ 51 14379
+ 51 14347
= 15858 246
refl 15857
law 15860
subst 15859 14379 246 14381 15861
spec 13787 51 14375
subst 15856 15857 15617 15862 15863
s 246
= 1 15855
+ 246 0
s 15867
+ 4546 0
s 15869
= 15870 208
add0 246
law 15872
refl 15868
law 15874
subst 15871 15867 246 15873 15875
addS 246 0
law 15877
subst 15856 15868 15865 15876 15878
refl 15854
law 15880
subst 15866 15854 15865 15879 15881
= 8976 208
refl 15852
law 15884
subst 15883 208 246 14398 15885
subst 15853 15865 15854 15882 15886
subst 15853 15854 15617 15864 15887
* 15852 15781
refl 15889
law 15890
subst 15851 15852 15617 15888 15891
subst 15152 15782 15619 15849 15892
subst 15152 15619 15160 15779 15893
subst 15152 15160 15163 15616 15894
subst 15147 208 5 15148 15895
mp 15140 15141 15896
intro 15897
mp 15137 2578 15898
intro 15899
gen 15900
mp 211 15130 15901
intro 15902
dne 15903
intro 15904
gen 15905
mp 1781 15128 15906
intro 15907
imp 1761 89
all 15909
= 10697 17
imp 15911 89
all 15912
imp 15913 89
imp 15914 89
imp 1986 15915
imp 15916 89
imp 15917 89
all 15918
imp 15919 89
* 208 5
spec 549 15921 2578
spec 15920 17 15922
imp 1994 89
all 15924
imp 15925 89
spec 15924 1 2578
imp 10704 1994
* 1797 1
+ 15929 5
= 15930 438
imp 15931 89
all 15932
imp 15933 89
imp 15934 89
imp 8446 15935
imp 15936 89
imp 15937 8455
all 15938
= 1754 1914
imp 15940 89
all 15941
imp 15942 89
imp 15943 89
imp 1681 15944
imp 15945 89
= 1914 1683
imp 15947 89
all 15948
imp 15949 89
imp 15950 89
imp 1681 15951
imp 15952 89
imp 15946 15953
all 15954
all 15955
spec 1765 127 2578
spec 15956 17 15957
spec 15939 5 15958
spec 15928 1 15959
mp 1761 15960 2578
mp 1690 15927 15961
intro 15962
mp 15926 2578 15963
intro 15964
gen 15965
mp 15910 15923 15966
intro 15967
dne 15968
gen 15969
gen 15970
gen 15971
mp 1772 15908 15972
intro 15973
mp 1760 2578 10843
intro 15975
dne 15976
mp 1681 2578 15977
mp 1758 2578 2578
intro 15979
intro 15980
mp 1760 2578 15981
intro 15982
dne 15983
spec 1872 1 2578
= 307 1
= 1 10856
subst 15987 1754 142 2578 10867
subst 15986 1754 1683 10868 15988
mp 1684 15985 15989
intro 15990
mp 1874 2578 15991
intro 15992
gen 15993
mp 1757 15984 15994
intro 15995
dne 15996
mp 1687 15978 15997
intro 15998
intro 15999
gen 16000
gen 16001
gen 16002
gen 16003
mp 1766 15974 16004
intro 16005
= 8 532
imp 16007 89
all 16008
imp 16009 89
imp 16010 965
imp 250 16011
all 16012
imp 16013 1742
imp 16014 89
imp 16015 89
imp 250 16016
imp 16017 89
imp 16018 89
all 16019
imp 16020 89
imp 1750 16021
all 16022
imp 268 965
imp 250 16024
all 16025
imp 16026 215
imp 16027 89
imp 16028 89
imp 250 16029
imp 16030 89
imp 16031 89
all 16032
imp 16033 89
ind 1750
= 59 183
imp 16036 89
all 16037
imp 16038 89
imp 268 16039
imp 250 16040
all 16041
imp 117 89
imp 16042 16043
imp 16044 89
imp 16045 89
imp 530 16046
imp 16047 89
spec 16032 208 2578
mp 530 2578 14312
spec 196 0 2578
imp 123 250
imp 598 16052
all 16053
spec 140 51 2578
spec 16054 1 16055
spec 16053 0 16056
mp 250 16057 2578
mp 268 16058 2578
mp 1270 16051 16059
intro 16060
dne 16061
intro 16062
intro 16063
gen 16064
mp 16042 2578 16065
mp 117 16066 10679
intro 16067
mp 16045 16050 16068
intro 16069
mp 16048 16049 16070
intro 16071
mp 16034 16035 16072
= 8 692
imp 16074 89
all 16075
imp 16076 89
imp 16077 965
imp 250 16078
all 16079
imp 2005 89
imp 16080 16081
imp 16082 89
imp 16083 89
imp 250 16084
imp 16085 89
imp 16086 89
all 16087
imp 16088 89
* 5 183
= 246 16090
imp 16091 89
all 16092
imp 16093 89
* 17 532
= 59 16095
imp 16096 89
all 16097
imp 16098 89
imp 16010 16099
imp 250 16100
all 16101
= 128 16090
imp 16103 89
all 16104
imp 16105 89
imp 16106 89
imp 16102 16107
imp 16108 89
imp 16109 89
imp 16094 16110
imp 16111 89
spec 16087 15594 2578
= 246 183
imp 16114 89
all 16115
imp 16116 89
spec 1733 1 2578
spec 1732 6 16118
mp 250 16119 2578
spec 530 5 2578
mp 16117 16120 16121
mp 16094 2578 16122
= 1 183
imp 16124 89
= 70 163
imp 16126 89
all 16127
imp 16128 89
imp 892 16129
spec 997 1 2578
spec 996 5 16131
spec 16130 183 16132
imp 1792 961
imp 250 16134
spec 16135 1 2578
mp 250 16136 2578
spec 646 17 13621
spec 224 183 13619
mp 16010 16139 2578
mp 16125 16140 2578
mp 536 16138 16141
mp 1738 16137 16142
mp 965 16133 16143
mp 16099 2578 16144
intro 16145
= 64 16090
spec 16097 5 2578
= 6709 16095
subst 650 1 183 2578 7060
* 1 532
= 537 16151
spec 66 183 2578
spec 16152 5 16153
subst 16149 183 1 16150 16154
mp 16147 16148 16155
intro 16156
mp 16099 2578 16157
intro 16158
mp 16125 16146 16159
intro 16160
dne 16161
intro 16162
intro 16163
gen 16164
mp 16102 2578 16165
= 8 16090
imp 16167 89
all 16168
imp 16169 89
spec 9820 1 9821
spec 11240 15594 16171
mp 136 16172 2578
spec 256 1 2578
spec 255 6 16174
mp 16117 16175 16121
mp 16170 16173 16176
mp 16106 16166 16177
intro 16178
mp 16109 16123 16179
intro 16180
mp 16112 16113 16181
intro 16182
intro 16183
mp 136 2578 2578
intro 16185
intro 16186
mp 1743 2578 16187
intro 16188
dne 16189
mp 136 16184 16190
intro 16191
mp 1741 2578 2578
intro 16193
intro 16194
mp 1743 2578 16195
intro 16196
dne 16197
mp 1741 16192 16198
intro 16199
mp 1744 2578 2578
intro 16201
intro 16202
mp 1746 2578 16203
intro 16204
dne 16205
mp 1744 16200 16206
intro 16207
mp 1746 2578 9991
intro 16209
dne 16210
mp 250 16208 16211
intro 16212
mp 1747 16213 2578
mp 16089 2578 16214
intro 16215
gen 16216
mp 1749 2578 16217
intro 16218
dne 16219
intro 16220
gen 16221
mp 16023 16073 16222
gen 16223
mp 1752 16006 16224
intro 16225
+ 6875 1
= 16227 69
imp 16228 89
all 16229
imp 16230 89
= 246 6875
imp 16232 89
all 16233
imp 16234 89
= 16227 5
imp 16236 89
all 16237
imp 16238 89
imp 16239 250
imp 16235 16240
spec 16054 6875 16055
spec 16241 59 16242
= 51 6875
= 51 1
imp 16245 250
spec 125 51 2578
spec 16246 6875 16247
= 1 6875
refl 6875
law 16250
subst 16249 6875 51 6876 16251
mp 16244 16248 16252
mp 16235 16243 16253
= 16227 163
imp 16255 89
all 16256
imp 16257 89
imp 250 16258
imp 571 16259
= 11310 334
imp 16261 89
all 16262
imp 16263 89
imp 123 16264
imp 1157 16265
all 16266
spec 11325 5 11326
spec 16267 51 16268
spec 16260 1 16269
mp 598 16270 2578
mp 250 16271 2578
mp 16231 16254 16272
intro 16273
intro 16274
gen 16275
gen 16276
mp 1734 16226 16277
intro 16278
= 51 1664
imp 16280 89
all 16281
imp 16282 89
imp 16283 89
imp 1662 16284
imp 16285 89
= 51 1683
imp 16287 89
all 16288
imp 16289 89
imp 16290 89
imp 1681 16291
imp 16292 89
s 12915
+ 16294 1
= 16295 1696
imp 16296 89
all 16297
imp 16298 89
+ 1701 12915
= 51 16300
imp 16301 89
all 16302
imp 16303 89
imp 16304 89
imp 16299 16305
imp 16306 89
imp 16293 16307
imp 1675 16308
all 16309
all 16310
imp 16286 89
imp 16311 16312
imp 16313 89
imp 16314 89
imp 16286 16315
imp 16316 89
imp 16317 89
all 16318
imp 16319 89
spec 1723 51 2578
s 6875
= 1656 16322
imp 16323 89
all 16324
imp 16325 89
* 1 16322
+ 16327 51
= 51 16328
imp 16329 89
all 16330
imp 16331 89
imp 16332 89
imp 16326 16333
imp 16334 89
* 183 51
s 16336
= 7 16337
imp 16338 89
all 16339
imp 16340 89
* 1 16337
+ 16342 5
= 51 16343
imp 16344 89
all 16345
imp 16346 89
imp 16347 89
imp 16341 16348
imp 16349 89
s 12400
+ 16351 1
* 1694 51
s 16353
= 16352 16354
imp 16355 89
all 16356
imp 16357 89
* 1 16354
+ 16359 12400
= 51 16360
imp 16361 89
all 16362
imp 16363 89
imp 16364 89
imp 16358 16365
imp 16366 89
imp 16350 16367
imp 1675 16368
all 16369
all 16370
imp 16335 89
imp 16371 16372
imp 16373 89
imp 16374 89
imp 16335 16375
imp 16376 89
spec 16318 51 2578
+ 506 0
= 16379 16322
spec 16324 0 2578
= 16379 1
= 1 16322
= 16322 1
= 16322 208
refl 16322
law 16386
subst 16385 6875 51 6876 16387
subst 16384 506 4520 4572 16388
subst 16383 16322 4520 16389 16387
+ 4520 0
add0 4520
law 16392
= 16379 14384
refl 16379
law 16395
subst 16394 506 4520 4572 16396
subst 16382 16391 4520 16393 16397
subst 16382 4520 16322 16390 16398
mp 16380 16381 16399
intro 16400
mp 16326 2578 16401
* 0 16322
+ 16403 51
= 51 16404
spec 16330 0 2578
= 1 16404
= 16404 1
+ 0 51
spec 3 51 2578
= 16404 14379
= 16403 1
* 0 4520
spec 49 4520 2578
= 16403 48
refl 16403
law 16416
subst 16415 16322 4520 16389 16417
subst 16412 16413 0 16414 16418
refl 16404
law 16420
subst 16411 16403 0 16419 16421
subst 16408 16409 51 16410 16422
subst 16407 16404 51 16423 16421
mp 16405 16406 16424
intro 16425
mp 16332 16402 16426
intro 16427
mp 16335 2578 16428
mp 16371 2578 10086
mp 16335 16430 16428
intro 16431
mp 16374 16429 16432
intro 16433
mp 16377 16378 16434
intro 16435
mp 16320 16321 16436
intro 16437
gen 16438
mp 1726 16279 16439
intro 16440
= 515 5
spec 596 507 2578
= 5661 1
subst 627 5 508 2578 7088
+ 51 677
= 1 938
= 938 1
+ 677 51
+ 5 5
+ 16450 51
= 16451 1
+ 1 246
spec 13254 1 13256
+ 1 14379
+ 5 14347
= 16456 8
refl 16455
law 16458
subst 16457 14379 246 14381 16459
+ 16450 1
+ 5 8
= 16461 16462
spec 22 1 11724
spec 16463 51 16464
subst 16452 16455 16453 16460 16465
subst 16452 16453 16446 16454 16466
= 938 14379
= 513 1
* 4520 5
= 16470 1
+ 1657 1657
= 16472 1
+ 1 55
+ 5 1657
= 16475 8
refl 16474
law 16477
subst 16476 55 1 12332 16478
= 16472 15573
refl 4544
law 16481
subst 16480 55 1 12332 16482
subst 16473 16474 677 16479 16483
spec 4545 1 4552
subst 16471 4544 677 16484 16485
= 513 64
refl 507
law 16488
subst 16487 506 4520 4572 16489
subst 16469 4543 677 16486 16490
refl 508
law 16492
subst 16468 507 677 16491 16493
subst 16448 16449 16446 16467 16494
subst 16447 508 16446 16495 16493
= 5661 246
refl 515
law 16498
subst 16497 507 677 16491 16499
subst 16444 16446 508 16496 16500
subst 16444 508 5 16445 16501
mp 16442 16443 16502
intro 16503
mp 598 2578 16504
intro 16505
gen 16506
mp 511 2578 16507
intro 16508
dne 16509
intro 16510
gen 16511
mp 1655 16441 16512
intro 16513
imp 1151 627
+ 336 5
= 16516 127
imp 16517 89
all 16518
imp 16519 89
imp 16520 89
imp 575 16521
imp 16522 89
imp 1157 16523
imp 16524 89
imp 16515 16525
imp 16526 89
imp 16527 89
all 16528
imp 913 89
all 16530
imp 16531 89
spec 644 5 2578
spec 16532 17 16533
+ 307 2377
= 16535 2380
imp 16536 89
all 16537
imp 16538 89
imp 16539 89
all 16540
imp 16541 89
imp 16542 89
imp 3144 16543
imp 16544 89
imp 16545 89
imp 3024 16546
imp 16547 89
imp 16548 89
all 16549
imp 16550 89
imp 16551 89
all 16552
imp 16553 89
imp 834 89
all 16555
spec 16532 127 16533
+ 438 2526
= 16558 3176
imp 16559 89
all 16560
imp 16561 89
imp 16562 89
all 16563
imp 16564 89
imp 16565 89
imp 2706 16566
imp 16567 89
imp 16568 89
imp 3077 16569
imp 16570 89
imp 16571 89
all 16572
imp 16573 89
imp 16574 89
all 16575
imp 16576 89
imp 2641 16543
imp 16578 89
imp 16579 89
imp 3343 16580
imp 16581 89
imp 16582 89
all 16583
imp 16584 89
spec 16575 5 2578
spec 16583 1 2578
mp 818 2578 2578
intro 16588
intro 16589
mp 820 2578 16590
intro 16591
dne 16592
mp 805 16593 2578
mp 809 2578 2578
intro 16595
intro 16596
mp 816 16594 16597
intro 16598
dne 16599
mp 809 2578 16600
mp 831 2578 2578
intro 16602
intro 16603
mp 833 2578 16604
intro 16605
dne 16606
mp 805 16607 2578
mp 728 2578 2578
intro 16609
intro 16610
mp 829 16608 16611
intro 16612
dne 16613
mp 728 2578 16614
+ 1385 439
= 16616 1616
imp 16617 89
all 16618
imp 16619 89
imp 16620 89
all 16621
imp 16622 89
+ 1385 441
= 1615 16624
imp 16625 89
all 16626
imp 16627 89
imp 16628 89
all 16629
imp 16630 89
+ 719 2377
+ 2592 2379
= 16632 16633
imp 16634 89
all 16635
imp 16636 89
imp 16637 89
all 16638
imp 16639 89
+ 2592 2377
= 16641 2380
imp 16642 89
all 16643
imp 16644 89
imp 16645 89
all 16646
imp 16647 89
= 16632 2380
imp 16649 89
all 16650
imp 16651 89
imp 16652 89
all 16653
imp 16654 89
imp 16648 16655
imp 16640 16656
+ 1385 2526
= 16658 2699
imp 16659 89
all 16660
imp 16661 89
imp 16662 89
all 16663
imp 16664 89
= 2943 3176
imp 16666 89
all 16667
imp 16668 89
imp 16669 89
all 16670
imp 16671 89
= 16658 3176
imp 16673 89
all 16674
imp 16675 89
imp 16676 89
all 16677
imp 16678 89
imp 16672 16679
imp 16665 16680
all 16681
+ 142 2768
= 16683 2771
imp 16684 89
all 16685
imp 16686 89
imp 16687 89
all 16688
imp 16689 89
= 16683 7381
imp 16691 89
all 16692
imp 16693 89
imp 16694 89
all 16695
imp 16696 89
imp 7388 16697
imp 16690 16698
all 16699
all 16700
spec 504 142 2578
spec 16701 59 16702
spec 16682 576 16703
spec 16657 51 16704
= 3145 2913
imp 16706 89
all 16707
imp 16708 89
imp 16709 89
all 16710
imp 16711 89
* 438 17
+ 16713 2379
= 16632 16714
imp 16715 89
all 16716
imp 16717 89
imp 16718 89
all 16719
imp 16720 89
imp 2387 16721
imp 16712 16722
+ 1914 2528
= 3167 16724
imp 16725 89
all 16726
imp 16727 89
imp 16728 89
all 16729
imp 16730 89
+ 1524 2526
* 1914 17
+ 16733 2528
= 16732 16734
imp 16735 89
all 16736
imp 16737 89
imp 16738 89
all 16739
imp 16740 89
imp 16672 16741
imp 16731 16742
all 16743
+ 438 2768
= 16745 7340
imp 16746 89
all 16747
imp 16748 89
imp 16749 89
all 16750
imp 16751 89
+ 7458 2768
+ 161 2770
= 16753 16754
imp 16755 89
all 16756
imp 16757 89
imp 16758 89
all 16759
imp 16760 89
imp 7388 16761
imp 16752 16762
all 16763
all 16764
= 2839 3404
imp 16766 89
all 16767
imp 16768 89
imp 16769 89
all 16770
imp 16771 89
= 3396 5166
imp 16773 89
all 16774
imp 16775 89
imp 16776 89
all 16777
imp 16778 89
+ 1524 2838
+ 161 2840
= 16780 16781
imp 16782 89
all 16783
imp 16784 89
imp 16785 89
all 16786
imp 16787 89
imp 16779 16788
imp 16772 16789
all 16790
all 16791
all 16792
spec 1539 142 2578
spec 16793 5 16794
spec 16765 127 16795
spec 16744 1 16796
spec 16723 17 16797
= 307 0
imp 16799 7368
+ 441 5
= 16801 307
imp 16802 89
all 16803
imp 16804 89
imp 16805 89
imp 3009 16806
imp 16807 89
imp 10197 16808
imp 16809 89
imp 16800 16810
imp 16811 89
= 2921 2913
imp 16813 89
all 16814
imp 16815 89
imp 16816 89
all 16817
imp 16818 89
imp 16812 16819
imp 566 10858
= 629 438
imp 16822 89
all 16823
imp 16824 89
imp 16825 89
imp 396 16826
imp 16827 89
imp 598 16828
imp 16829 89
imp 16821 16830
imp 16831 89
+ 1914 271
= 294 16833
imp 16834 89
all 16835
imp 16836 89
imp 16837 89
all 16838
imp 16839 89
imp 16832 16840
all 16841
spec 770 127 2578
spec 16842 142 16843
spec 16820 5 16844
mp 821 16845 2578
mp 1567 16798 16846
imp 16799 608
= 16801 142
imp 16849 89
all 16850
imp 16851 89
imp 16852 89
imp 3009 16853
imp 16854 89
imp 10197 16855
imp 16856 89
imp 16848 16857
imp 16858 89
+ 307 2379
= 2921 16860
imp 16861 89
all 16862
imp 16863 89
imp 16864 89
all 16865
imp 16866 89
imp 16859 16867
imp 566 7368
= 629 307
imp 16870 89
all 16871
imp 16872 89
imp 16873 89
imp 396 16874
imp 16875 89
imp 598 16876
imp 16877 89
imp 16869 16878
imp 16879 89
+ 438 271
= 294 16881
imp 16882 89
all 16883
imp 16884 89
imp 16885 89
all 16886
imp 16887 89
imp 16880 16888
all 16889
spec 770 17 2578
spec 16890 142 16891
spec 16868 1 16892
mp 834 16893 2578
mp 1575 16847 16894
mp 16631 16705 16895
= 311 1376
imp 16897 89
all 16898
imp 16899 89
= 441 1386
imp 16901 89
all 16902
imp 16903 89
+ 17 2596
= 2595 16905
imp 16906 89
all 16907
imp 16908 89
imp 16909 89
all 16910
imp 16911 89
imp 16912 16648
imp 16904 16913
= 2379 2593
imp 16915 89
all 16916
imp 16917 89
+ 127 2476
+ 17 2478
= 16919 16920
imp 16921 89
all 16922
imp 16923 89
imp 16924 89
all 16925
imp 16926 89
imp 16927 16672
imp 16918 16928
all 16929
= 2528 127
imp 16931 89
all 16932
imp 16933 89
imp 344 7388
imp 16934 16935
all 16936
all 16937
spec 1037 142 2578
spec 16938 1597 16939
spec 16930 576 16940
spec 16914 51 16941
* 142 506
= 16943 1597
spec 16898 506 2578
* 307 506
= 16946 1
+ 142 142
= 1 1376
= 1376 1
* 4520 142
* 4520 307
= 16952 1
+ 8629 8629
+ 11255 11255
= 16955 1
+ 142 8629
+ 307 11255
= 16958 9557
spec 56 142 2578
refl 16957
law 16961
subst 16959 8629 142 16960 16962
+ 1 11255
= 16955 16964
refl 16954
law 16966
subst 16965 8629 142 16960 16967
subst 16956 16957 16948 16963 16968
spec 4545 142 4552
subst 16953 16954 16948 16969 16970
= 1376 7120
refl 1597
law 16973
subst 16972 506 4520 4572 16974
subst 16950 16951 16948 16971 16975
subst 16949 1597 16948 16976 16974
* 142 4520
* 307 4520
= 16979 1
* 142 51
+ 16981 16981
* 307 51
+ 16983 16983
= 16984 1
+ 142 16981
+ 307 16983
= 16987 9557
spec 53 142 2578
refl 16986
law 16990
subst 16988 16981 142 16989 16991
+ 1 16983
= 16984 16993
refl 16982
law 16995
subst 16994 16981 142 16989 16996
subst 16985 16986 16948 16992 16997
* 307 246
+ 16983 311
= 16999 17000
* 438 8
+ 439 441
= 17002 17003
all 17004
spec 74 142 2578
spec 17005 51 17006
spec 17001 51 17007
subst 16980 16982 16948 16998 17008
= 16946 311
refl 16943
law 17011
subst 17010 506 4520 4572 17012
subst 16947 16978 16948 17009 17013
subst 16947 16948 1597 16977 17014
mp 16944 16945 17015
intro 17016
mp 16900 16942 17017
mp 1400 2578 2578
intro 17019
intro 17020
mp 1402 2578 17021
intro 17022
dne 17023
mp 1397 2578 2578
intro 17025
intro 17026
mp 1399 17024 17027
intro 17028
dne 17029
mp 1397 17018 17030
mp 16623 16896 17031
mp 1623 16615 17032
intro 17033
mp 1626 16601 17034
intro 17035
mp 1629 2578 17036
imp 3152 2928
= 2527 2699
imp 17039 89
all 17040
imp 17041 89
imp 17042 89
all 17043
imp 17044 89
imp 16672 17045
all 17046
spec 356 142 2578
spec 17047 5 17048
spec 17038 127 17049
mp 1567 17050 16846
mp 1432 2578 17051
= 2921 3137
imp 17053 89
all 17054
imp 17055 89
imp 17056 89
all 17057
imp 17058 89
imp 2387 17059
spec 17047 1 17048
spec 17060 17 17061
mp 1575 17062 16894
mp 1636 17052 17063
intro 17064
mp 1639 17037 17065
intro 17066
mp 1642 16587 17067
intro 17068
mp 16585 16586 17069
intro 17070
mp 16577 2578 17071
intro 17072
gen 17073
mp 16556 16557 17074
intro 17075
dne 17076
mp 16554 2578 17077
intro 17078
gen 17079
mp 16529 16534 17080
intro 17081
dne 17082
intro 17083
intro 17084
gen 17085
gen 17086
gen 17087
mp 1653 16514 17088
intro 17089
+ 17 308
+ 142 311
= 17091 17092
imp 17093 89
all 17094
imp 17095 89
imp 17096 89
all 17097
imp 17098 89
imp 17099 1474
imp 17100 89
imp 17101 89
imp 3119 17102
imp 17103 89
imp 17104 89
all 17105
= 1568 442
imp 17107 89
all 17108
imp 17109 89
imp 17110 89
all 17111
imp 17112 89
imp 17113 1474
imp 17114 89
imp 17115 89
imp 1411 17116
imp 17117 89
imp 17118 89
all 17119
imp 17120 89
imp 575 17121
imp 2876 17122
spec 1485 17 2578
spec 17123 5 17124
mp 1544 17125 2578
mp 413 2578 2578
intro 17127
intro 17128
mp 1558 2578 17129
intro 17130
dne 17131
mp 413 17126 17132
imp 16867 89
imp 2920 17134
imp 17135 89
imp 17136 89
imp 2912 17137
imp 17138 89
imp 17139 89
all 17140
imp 17141 89
imp 17142 89
all 17143
imp 17144 89
imp 1575 1474
imp 17146 89
imp 17147 89
imp 1411 17148
imp 17149 89
imp 17150 89
all 17151
imp 17059 1474
imp 17153 89
imp 17154 89
imp 2618 17155
imp 17156 89
imp 17157 89
all 17158
imp 17159 89
imp 728 17160
imp 1375 17161
spec 1485 127 2578
spec 17162 5 17163
mp 2876 17164 2578
+ 719 308
= 17166 2881
imp 17167 89
all 17168
imp 17169 89
imp 17170 89
all 17171
imp 17172 89
imp 17173 89
imp 1161 17174
imp 17175 89
imp 17176 89
imp 2880 17177
mp 17176 2578 2578
intro 17179
intro 17180
mp 17178 2578 17181
intro 17182
dne 17183
mp 1161 2578 2578
intro 17185
intro 17186
mp 17175 17184 17187
intro 17188
dne 17189
mp 1161 17165 17190
= 2943 16724
imp 17192 89
all 17193
imp 17194 89
imp 17195 89
all 17196
imp 17197 89
+ 438 2528
= 2527 17199
imp 17200 89
all 17201
imp 17202 89
imp 17203 89
all 17204
imp 17205 89
imp 17206 89
imp 17198 17207
imp 17208 89
imp 17209 89
imp 2697 17210
imp 17211 89
imp 17212 89
all 17213
imp 17214 89
imp 17215 89
all 17216
imp 17217 89
imp 16712 17134
imp 17219 89
imp 17220 89
imp 2632 17221
imp 17222 89
imp 17223 89
all 17224
imp 17225 89
spec 17216 5 2578
spec 17224 1 2578
= 507 1376
imp 17229 89
all 17230
imp 17231 89
= 1389 5
imp 17233 89
all 17234
imp 17235 89
imp 457 17236
imp 685 17237
all 17238
imp 17239 89
imp 16900 17240
imp 17241 89
imp 17242 89
imp 17232 17243
imp 17244 89
+ 576 513
= 17246 515
imp 17247 89
all 17248
imp 17249 89
imp 17250 89
all 17251
imp 17252 89
+ 719 513
= 17254 515
imp 17255 89
all 17256
imp 17257 89
imp 17258 89
all 17259
imp 17260 89
= 16632 3011
imp 17262 89
all 17263
imp 17264 89
imp 17265 89
all 17266
imp 17267 89
= 2379 5
imp 17269 89
all 17270
imp 17271 89
imp 17272 261
imp 685 17273
all 17274
imp 17275 89
imp 457 17276
imp 17277 89
imp 17278 89
imp 685 17279
imp 17280 89
+ 719 69
= 17282 1041
imp 17283 89
all 17284
imp 17285 89
imp 17286 89
all 17287
imp 17288 89
imp 17281 17289
imp 17268 17290
imp 17261 17291
+ 1385 513
= 17293 5599
imp 17294 89
all 17295
imp 17296 89
imp 17297 89
all 17298
imp 17299 89
= 2528 5
imp 17301 89
all 17302
imp 17303 89
imp 17304 261
imp 685 17305
all 17306
imp 17307 89
imp 17272 17308
imp 17309 89
imp 17310 89
imp 685 17311
imp 17312 89
+ 1385 69
= 17314 468
imp 17315 89
all 17316
imp 17317 89
imp 17318 89
all 17319
imp 17320 89
imp 17313 17321
imp 16665 17322
imp 17300 17323
all 17324
= 2770 5
imp 17326 89
all 17327
imp 17328 89
imp 17329 261
imp 685 17330
all 17331
imp 17332 89
imp 17304 17333
imp 17334 89
imp 17335 89
imp 685 17336
imp 17337 89
imp 17338 475
imp 16690 17339
imp 5606 17340
all 17341
all 17342
spec 5655 142 5656
spec 17343 59 17344
spec 17325 51 17345
spec 17292 1597 17346
= 17254 5676
imp 17348 89
all 17349
imp 17350 89
imp 17351 89
all 17352
imp 17353 89
+ 6875 507
= 514 17355
imp 17356 89
all 17357
imp 17358 89
imp 17359 89
all 17360
imp 17361 89
refl 59
law 17363
= 5598 515
imp 17365 89
all 17366
imp 17367 89
imp 17368 89
all 17369
imp 17370 89
+ 7781 507
= 17254 17372
imp 17373 89
all 17374
imp 17375 89
imp 17376 89
all 17377
imp 17378 89
imp 5690 17379
imp 17371 17380
+ 307 513
= 17382 515
imp 17383 89
all 17384
imp 17385 89
imp 17386 89
all 17387
imp 17388 89
+ 1524 513
= 17390 17372
imp 17391 89
all 17392
imp 17393 89
imp 17394 89
all 17395
imp 17396 89
imp 5690 17397
imp 17389 17398
all 17399
+ 438 513
+ 142 507
= 17401 17402
imp 17403 89
all 17404
imp 17405 89
imp 17406 89
all 17407
imp 17408 89
+ 7458 513
+ 161 507
= 17410 17411
imp 17412 89
all 17413
imp 17414 89
imp 17415 89
all 17416
imp 17417 89
imp 5690 17418
imp 17409 17419
all 17420
all 17421
= 17382 17402
imp 17423 89
all 17424
imp 17425 89
imp 17426 89
all 17427
imp 17428 89
= 17390 17411
imp 17430 89
all 17431
imp 17432 89
imp 17433 89
all 17434
imp 17435 89
imp 5690 17436
imp 17429 17437
all 17438
all 17439
all 17440
spec 1539 506 2578
spec 17441 5 17442
spec 17422 51 17443
spec 17400 1 17444
spec 17381 51 17445
mp 5675 17446 2578
mp 522 17447 2578
subst 17362 59 59 17364 17448
subst 17354 6875 51 6876 17449
mp 17253 17347 17450
mp 1567 16798 2578
mp 1575 17452 2578
mp 16631 16705 17453
imp 16623 89
imp 718 17455
imp 17456 89
imp 17457 89
imp 9474 17458
mp 17457 2578 2578
intro 17460
intro 17461
mp 17459 2578 17462
intro 17463
dne 17464
mp 16623 2578 2578
intro 17466
intro 17467
mp 17456 17465 17468
intro 17469
dne 17470
mp 16623 17454 17471
mp 1623 17451 17472
imp 1232 672
imp 1011 17474
all 17475
spec 6290 142 6291
imp 17476 1375
imp 1375 17476
imp 17479 89
imp 17478 17480
spec 1018 142 2578
mp 17479 2578 2578
intro 17483
intro 17484
mp 17481 17482 17485
intro 17486
dne 17487
mp 1375 17488 2578
mp 17476 17477 17489
mp 17245 17473 17490
mp 1419 6687 17491
intro 17492
mp 1422 6694 17493
intro 17494
mp 1425 2578 17495
mp 1575 6734 2578
intro 17497
mp 1578 17496 17498
intro 17499
mp 1581 17228 17500
intro 17501
mp 17226 17227 17502
intro 17503
intro 17504
mp 522 2578 2578
intro 17506
intro 17507
mp 17146 2578 17508
intro 17509
dne 17510
mp 522 17505 17511
intro 17512
mp 17146 2578 6728
intro 17514
dne 17515
mp 1575 17513 17516
intro 17517
mp 17147 2578 2578
intro 17519
intro 17520
mp 17149 2578 17521
intro 17522
dne 17523
mp 17147 17518 17524
intro 17525
mp 17149 2578 6689
intro 17527
dne 17528
mp 1411 17526 17529
intro 17530
mp 17150 17531 2578
mp 17218 2578 17532
intro 17533
gen 17534
mp 17152 17191 17535
intro 17536
dne 17537
intro 17538
mp 17100 2578 17508
intro 17540
dne 17541
mp 522 17539 17542
intro 17543
mp 17099 2578 2578
intro 17545
intro 17546
mp 17100 2578 17547
intro 17548
dne 17549
mp 17099 17544 17550
intro 17551
mp 17101 2578 2578
intro 17553
intro 17554
mp 17103 2578 17555
intro 17556
dne 17557
mp 17101 17552 17558
intro 17559
mp 3119 2578 2578
intro 17561
intro 17562
mp 17103 2578 17563
intro 17564
dne 17565
mp 3119 17560 17566
intro 17567
mp 17104 17568 2578
mp 17145 2578 17569
intro 17570
gen 17571
mp 17106 17133 17572
intro 17573
dne 17574
intro 17575
intro 17576
gen 17577
gen 17578
gen 17579
mp 1592 17090 17580
intro 17581
+ 719 439
= 17583 1526
imp 17584 89
all 17585
imp 17586 89
imp 17587 89
all 17588
imp 17589 89
+ 719 441
= 1525 17591
imp 17592 89
all 17593
imp 17594 89
imp 17595 89
all 17596
imp 17597 89
* 438 142
+ 17599 2377
+ 1385 2379
= 17600 17601
imp 17602 89
all 17603
imp 17604 89
imp 17605 89
all 17606
imp 17607 89
+ 1385 2377
= 17609 2380
imp 17610 89
all 17611
imp 17612 89
imp 17613 89
all 17614
imp 17615 89
= 17600 2380
imp 17617 89
all 17618
imp 17619 89
imp 17620 89
all 17621
imp 17622 89
imp 17616 17623
imp 17608 17624
* 1914 307
+ 17626 2526
= 17627 2699
imp 17628 89
all 17629
imp 17630 89
imp 17631 89
all 17632
imp 17633 89
= 17627 3176
imp 17635 89
all 17636
imp 17637 89
imp 17638 89
all 17639
imp 17640 89
imp 16672 17641
imp 17634 17642
all 17643
spec 16701 163 16702
spec 17644 69 17645
spec 17625 70 17646
= 2633 16860
imp 17648 89
all 17649
imp 17650 89
imp 17651 89
all 17652
imp 17653 89
+ 16713 2377
* 307 17
+ 17656 2379
= 17655 17657
imp 17658 89
all 17659
imp 17660 89
imp 17661 89
all 17662
imp 17663 89
imp 17654 17664
+ 16733 2526
+ 576 2528
= 17666 17667
imp 17668 89
all 17669
imp 17670 89
imp 17671 89
all 17672
imp 17673 89
imp 2706 17674
all 17675
+ 576 2770
= 3427 17677
imp 17678 89
all 17679
imp 17680 89
imp 17681 89
all 17682
imp 17683 89
imp 16690 17684
all 17685
all 17686
spec 1499 142 2578
spec 17687 127 17688
spec 17676 17 17689
spec 17665 5 17690
mp 843 17691 2578
mp 17598 17647 17692
= 3145 3137
imp 17694 89
all 17695
imp 17696 89
imp 17697 89
all 17698
imp 17699 89
+ 1247 2377
+ 1252 2379
= 17701 17702
imp 17703 89
all 17704
imp 17705 89
imp 17706 89
all 17707
imp 17708 89
imp 17700 17709
+ 1242 2526
+ 1252 2528
= 17711 17712
imp 17713 89
all 17714
imp 17715 89
imp 17716 89
all 17717
imp 17718 89
imp 3174 17719
all 17720
+ 1247 2768
+ 1252 2770
= 17722 17723
imp 17724 89
all 17725
imp 17726 89
imp 17727 89
all 17728
imp 17729 89
imp 16690 17730
all 17731
all 17732
spec 1513 142 2578
spec 17733 5 17734
spec 17721 1 17735
spec 17710 17 17736
mp 1523 17737 2578
mp 17590 17693 17738
intro 17739
intro 17740
gen 17741
gen 17742
gen 17743
gen 17744
gen 17745
mp 1540 17582 17746
intro 17747
+ 2162 439
+ 1039 441
= 17749 17750
imp 17751 89
all 17752
imp 17753 89
imp 17754 89
all 17755
imp 17756 89
+ 8389 2377
+ 11606 2379
= 17758 17759
imp 17760 89
all 17761
imp 17762 89
imp 17763 89
all 17764
imp 17765 89
* 438 576
+ 2162 17767
= 17768 17750
imp 17769 89
all 17770
imp 17771 89
spec 17764 69 2578
* 307 69
+ 1247 17774
* 307 70
+ 1252 17776
= 17775 17777
spec 17770 70 2578
= 17768 1
* 17 320
+ 307 16713
* 127 17782
= 17783 1
* 17 321
* 127 440
= 17786 1
* 1 1242
+ 17788 1252
* 438 163
+ 1039 17790
= 1 17791
= 17791 1
+ 1252 17788
spec 12480 17788 12481
= 17791 12478
= 17790 1
* 307 6709
* 438 12400
= 17799 1
* 1 17656
* 5 7458
= 17802 59
spec 12256 17 12257
refl 17801
law 17805
subst 17803 17656 1242 17804 17806
* 7120 17
* 2202 1
* 5 441
= 17809 17810
spec 85 307 12272
spec 17811 17 17812
* 311 17
* 439 127
= 17815 2322
refl 17814
law 17817
subst 17816 311 7120 12258 17818
= 1 17815
* 2377 1
* 1914 59
= 17821 17822
all 17823
spec 86 307 2578
spec 17824 1 17825
spec 12290 17 17826
subst 17820 17814 17798 17827 17818
subst 17800 17814 17808 17819 17828
subst 17800 17808 17801 17813 17829
subst 17800 17801 17788 17807 17830
= 17790 441
refl 17776
law 17833
subst 17832 70 6709 13862 17834
subst 17797 17798 17788 17831 17835
refl 17777
law 17837
subst 17796 17776 17788 17836 17838
subst 17793 17794 17789 17795 17839
subst 17792 17777 17789 17840 17838
* 17 12105
* 127 12109
= 17843 1
* 17 7120
+ 17845 1252
* 127 2202
+ 17847 1039
= 17848 12479
= 17847 1
* 6709 307
spec 13854 307 13855
* 70 307
* 163 438
= 17854 7176
refl 17853
law 17856
subst 17855 70 6709 13862 17857
= 1 17854
spec 13837 307 13867
subst 17859 17853 17845 17860 17857
subst 17850 17853 17851 17858 17861
subst 17850 17851 17788 17852 17862
refl 17846
law 17864
subst 17849 17845 17788 17863 17865
* 127 11651
+ 17847 271
= 17867 17868
spec 12622 7120 12623
spec 17869 127 17870
subst 17844 17846 17789 17866 17871
= 17786 271
= 440 1
= 440 143
refl 321
law 17876
subst 17875 311 7120 12258 17877
subst 17874 12166 12105 12173 17878
refl 17785
law 17880
subst 17873 321 12105 17879 17881
subst 17787 17842 17789 17872 17882
subst 17787 17789 17777 17841 17883
= 17783 271
refl 17781
law 17886
subst 17885 320 321 2578 17887
subst 17784 17785 17777 17884 17888
* 5 1242
+ 17890 1247
= 1 17783
+ 1691 142
* 17 17893
+ 11626 307
* 127 17895
= 17896 1
* 17 1691
+ 17898 1247
* 127 11626
+ 17900 2162
+ 1 2162
= 17901 17902
= 17900 1
* 12423 307
spec 13876 307 13877
* 69 307
* 576 438
= 17908 7176
refl 17907
law 17910
subst 17909 69 12423 14009 17911
= 1 17908
spec 14150 307 14151
subst 17913 17907 17898 17914 17911
subst 17904 17907 17905 17912 17915
subst 17904 17905 17890 17906 17916
refl 17899
law 17918
subst 17903 17898 17890 17917 17919
* 127 11660
+ 17900 271
= 17921 17922
spec 12622 1691 12623
spec 17923 142 17924
subst 17897 17899 17891 17920 17925
= 17782 1
+ 142 1691
spec 11948 1691 11949
= 17782 9557
spec 12256 5 12257
refl 320
law 17932
subst 17930 308 1691 17931 17933
subst 17927 17928 17893 17929 17934
subst 17885 320 17893 17935 17887
subst 17784 17894 17891 17926 17936
subst 17892 17781 17891 17937 17887
+ 1247 17890
= 14819 17902
spec 15 1247 2578
spec 17940 17890 17941
= 17768 14819
= 17767 1
* 307 12423
* 438 1252
= 17946 1
* 5 17656
* 17 7458
= 17949 70
refl 17948
law 17951
subst 17950 17656 1242 17804 17952
* 1691 17
* 11626 1
* 17 441
= 17955 17956
spec 13838 307 13839
spec 17957 17 17958
* 308 17
* 16713 127
= 17961 2322
refl 17960
law 17963
subst 17962 308 1691 17931 17964
= 1 17961
* 16713 1
* 438 70
= 17967 17968
spec 17824 5 17825
spec 17969 17 17970
subst 17966 17960 17945 17971 17964
subst 17947 17960 17954 17965 17972
subst 17947 17954 17948 17959 17973
subst 17947 17948 17890 17953 17974
= 17767 441
refl 17774
law 17977
subst 17976 69 12423 14009 17978
subst 17944 17945 17890 17975 17979
refl 17775
law 17981
subst 17943 17774 17890 17980 17982
subst 17780 17939 17891 17942 17983
subst 17780 17891 17781 17938 17984
subst 17780 17781 17777 17889 17985
mp 17778 17779 17986
intro 17987
mp 17772 17773 17988
intro 17989
mp 17766 2578 17990
intro 17991
gen 17992
mp 324 2578 17993
intro 17994
dne 17995
mp 17757 2578 17996
intro 17997
gen 17998
mp 327 2578 17999
intro 18000
dne 18001
intro 18002
gen 18003
gen 18004
gen 18005
gen 18006
mp 1514 17748 18007
intro 18008
+ 1524 17767
= 18010 17591
imp 18011 89
all 18012
imp 18013 89
spec 17606 69 2578
+ 161 17774
+ 576 17776
= 18016 18017
spec 18012 70 2578
= 18010 1
* 320 17
* 17782 127
= 18022 1
* 321 17
* 440 127
= 18025 1
+ 719 17790
= 1 18027
= 18027 1
+ 1 17790
= 18027 18030
refl 18017
law 18032
subst 18031 576 1252 12817 18033
subst 18029 17777 17794 17839 18034
subst 18029 17794 17789 17795 18035
subst 18028 18017 17789 18036 18033
* 12105 17
* 12109 127
= 18039 1
+ 17808 576
* 2202 127
+ 18042 719
= 18043 1
+ 17788 576
* 5 8311
+ 18046 719
+ 18046 1
= 18047 18048
refl 18045
law 18050
subst 18049 576 1252 12817 18051
+ 1 719
= 18043 18053
= 18042 1
subst 18055 17801 17788 17807 17813
refl 18041
law 18057
subst 18054 17808 17788 18056 18058
subst 18044 18045 17789 18052 18059
* 12109 1
+ 17809 336
= 18061 18062
* 11693 1
* 11692 1
+ 18065 59
= 18064 18066
all 18067
spec 80 7120 2578
spec 18068 127 18069
spec 18063 17 18070
subst 18040 18041 17789 18060 18071
= 18025 2322
refl 18024
law 18074
subst 18073 321 12105 17879 18075
subst 18026 18038 17789 18072 18076
subst 18026 17789 18017 18037 18077
= 18022 2322
refl 18021
law 18080
subst 18079 320 321 2578 18081
subst 18023 18024 18017 18078 18082
= 1 18022
* 17893 17
* 17895 127
= 18086 1
+ 17954 161
* 11626 127
+ 18089 1524
= 18090 1
+ 17890 161
* 17 8311
+ 18093 1524
+ 18093 1
= 18094 18095
spec 12278 17 12279
refl 18092
law 18098
subst 18096 161 1247 18097 18099
+ 1 1524
= 18090 18101
= 18089 1
subst 18103 17948 17890 17953 17959
refl 18088
law 18105
subst 18102 17954 17890 18104 18106
subst 18091 18092 17891 18100 18107
* 17895 1
+ 17955 311
= 18109 18110
* 12203 1
* 8342 1
+ 18113 59
= 18112 18114
all 18115
spec 80 1691 2578
spec 18116 142 18117
spec 18111 17 18118
subst 18087 18088 17891 18108 18119
subst 18079 320 17893 17935 18081
subst 18023 18085 17891 18120 18121
subst 18084 18021 17891 18122 18081
+ 1 17767
= 18010 18124
refl 18016
law 18126
subst 18125 161 1247 18097 18127
subst 18020 17775 17939 17983 18128
subst 18020 17939 17891 17942 18129
subst 18020 17891 18021 18123 18130
subst 18020 18021 18017 18083 18131
mp 18018 18019 18132
intro 18133
mp 18014 18015 18134
intro 18135
mp 17608 2578 18136
intro 18137
gen 18138
mp 324 2578 18139
intro 18140
dne 18141
mp 17598 2578 18142
intro 18143
gen 18144
mp 327 2578 18145
intro 18146
dne 18147
intro 18148
gen 18149
gen 18150
gen 18151
gen 18152
mp 1500 18009 18153
intro 18154
s 11733
+ 18156 1
= 18157 6275
imp 18158 89
all 18159
imp 18160 89
+ 310 163
= 18162 772
imp 18163 89
all 18164
imp 18165 89
imp 18166 89
all 18167
imp 18168 89
+ 310 513
= 18170 515
imp 18171 89
all 18172
imp 18173 89
imp 18174 89
all 18175
imp 18176 89
imp 18177 89
imp 18169 18178
imp 18179 89
imp 18180 89
imp 18161 18181
imp 18182 89
spec 1480 13 2578
s 310
+ 18185 1
= 18186 5
imp 18187 89
all 18188
imp 18189 89
= 1 6275
= 6275 1
* 4520 17
= 18193 1
+ 7781 7781
= 18195 1
+ 17 7781
= 18197 25
refl 16475
law 18199
subst 18198 1657 5 13211 18200
+ 1 7781
= 18195 18202
refl 16472
law 18204
subst 18203 1657 5 13211 18205
subst 18196 16475 16450 18201 18206
spec 4545 5 4552
subst 18194 16472 16450 18207 18208
= 6275 6709
refl 513
law 18211
subst 18210 506 4520 4572 18212
subst 18192 16470 16450 18209 18213
subst 18191 513 16450 18214 18212
= 18186 150
imp 18216 89
all 18217
imp 18218 89
imp 136 18219
imp 413 18220
s 366
+ 18222 1
= 18223 9641
imp 18224 89
all 18225
imp 18226 89
imp 123 18227
imp 2880 18228
all 18229
spec 1456 1 2578
spec 1455 5 18231
spec 18230 5 18232
spec 18221 5 18233
mp 396 18234 2578
mp 10022 18235 10024
subst 18190 16450 513 18215 18236
mp 18161 2578 18237
* 17 0
+ 11733 18239
+ 5 70
= 18240 18241
imp 18242 89
all 18243
imp 18244 89
spec 18167 0 2578
* 5 0
+ 13 18247
+ 1 2397
= 18248 18249
spec 18243 51 2578
= 18240 1
+ 5 11777
= 1 18253
= 18253 8
refl 18249
law 18256
subst 18255 2397 5 11800 18257
subst 18254 18249 13 18258 18257
+ 13 0
add0 13
law 18261
+ 11733 1
= 18240 18263
mul0 5
law 18265
refl 18248
law 18267
subst 18264 18247 0 18266 18268
subst 18252 18260 13 18262 18269
subst 18252 13 18249 18259 18270
mp 18250 18251 18271
intro 18272
mp 18245 18246 18273
intro 18274
mp 18169 2578 18275
spec 1463 1 2578
mp 1459 2578 2578
intro 18278
intro 18279
mp 1462 18277 18280
intro 18281
dne 18282
mp 1458 18283 2578
+ 127 142
+ 18285 513
= 18286 515
imp 18287 89
all 18288
imp 18289 89
imp 18290 89
all 18291
imp 18292 89
+ 142 307
+ 18294 513
= 18295 515
imp 18296 89
all 18297
imp 18298 89
imp 18299 89
all 18300
imp 18301 89
* 506 0
+ 18285 18303
= 18304 515
imp 18305 89
all 18306
imp 18307 89
spec 18300 0 2578
+ 310 18303
* 506 8
+ 51 18311
= 18310 18312
spec 18306 8 2578
= 18304 1
+ 16450 127
+ 17 17
+ 18317 142
= 18318 1
+ 16450 508
+ 18317 938
= 18321 1
+ 1 16450
+ 1 18323
+ 51 18324
* 506 18
+ 51 18326
= 1 18327
= 18327 246
= 18326 1
* 4520 13
* 4520 11733
= 18332 1
+ 13 13
+ 11733 11733
= 18335 1
+ 5 13
+ 1 18337
+ 17 11733
+ 5 18339
= 18340 8
spec 32 5 12041
refl 18338
law 18343
subst 18341 18337 18323 18342 18344
= 18263 31
spec 22 5 11724
spec 18346 13 18347
subst 18336 18338 18324 18345 18348
* 51 13
+ 18350 18350
* 51 11733
+ 18352 18352
= 18353 1
+ 13 18350
+ 11733 18352
= 18356 18263
= 18352 1
+ 55 1657
+ 1657 7781
= 18360 1
+ 5 7781
= 18362 8
refl 15573
law 18364
subst 18363 1657 5 13211 18365
= 18360 18202
refl 18359
law 18368
subst 18367 55 1 12332 18369
subst 18361 15573 13 18366 18370
spec 13221 5 15498
subst 18358 18359 13 18371 18372
refl 18355
law 18374
subst 18357 18350 13 18373 18375
+ 1 18352
= 18353 18377
refl 18351
law 18379
subst 18378 18350 13 18373 18380
subst 18354 18355 18334 18376 18381
spec 4545 13 4552
subst 18333 18351 18334 18382 18383
subst 18333 18334 18324 18349 18384
* 4520 8
* 4520 18
= 18387 4543
refl 18386
law 18389
subst 18388 8 13 11983 18390
* 1 18
= 18326 18392
refl 18311
law 18394
subst 18393 506 4520 4572 18395
subst 18330 18386 18331 18391 18396
subst 18330 18331 18324 18385 18397
refl 18312
law 18399
subst 18329 18311 18324 18398 18400
subst 18328 18312 18325 18401 18400
+ 16450 16446
+ 51 16450
+ 18317 18404
= 18405 1
+ 1 13
+ 51 18407
+ 5 18408
+ 5 11733
+ 51 18410
+ 17 18411
= 18412 1
+ 5 18407
+ 51 18414
+ 17 18410
+ 51 18416
= 18417 246
= 18416 1
spec 32 13 12041
subst 18419 18338 18324 18345 18420
refl 18415
law 18422
subst 18418 18414 18324 18421 18423
+ 17 246
= 18425 14340
spec 12025 51 12026
spec 18426 18407 18427
subst 18413 18415 18325 18424 18428
+ 5 16446
+ 5 18430
+ 17 18404
+ 17 18432
= 18433 25
= 18432 1
+ 5 677
+ 51 18436
+ 17 16450
+ 51 18438
= 18439 246
= 18438 1
+ 1 8
+ 5 18
= 18443 8
refl 18442
law 18445
subst 18444 8 13 11983 18446
spec 32 1 12041
subst 18441 18442 18407 18447 18448
refl 18437
law 18450
subst 18440 18436 18407 18449 18451
spec 18426 677 18427
subst 18435 18437 18408 18452 18453
refl 18431
law 18455
subst 18434 18430 18408 18454 18456
+ 18317 1
+ 17 25
= 18458 18459
spec 11681 5 11682
spec 18460 16446 18461
subst 18406 18431 18409 18457 18462
subst 18406 18409 18325 18429 18463
= 18321 18458
refl 18320
law 18466
subst 18465 508 16446 16495 18467
subst 18322 18403 18325 18464 18468
subst 18322 18325 18312 18402 18469
= 18458 18321
subst 7368 127 508 2578 7370
subst 18471 508 127 18472 18467
subst 18319 18320 18312 18470 18473
+ 10892 18303
= 18475 18318
subst 608 17 16450 2578 7357
+ 18318 18303
= 18478 1
+ 5 400
= 1 18318
spec 18460 127 18461
refl 18316
law 18483
subst 18481 18316 18480 18482 18484
+ 18480 0
add0 18480
law 18487
+ 18480 18303
+ 17 306
+ 18490 18303
+ 18490 1
= 18491 18492
= 18303 1
* 4520 0
mul0 4520
law 18496
* 1 0
= 18303 18498
refl 18303
law 18500
subst 18499 506 4520 4572 18501
subst 18494 18495 0 18497 18502
refl 18489
law 18504
subst 18493 18303 0 18503 18505
+ 1 18303
= 18478 18507
+ 18316 18303
refl 18509
law 18510
subst 18508 18316 18480 18482 18511
subst 18479 18489 18486 18506 18512
subst 18479 18486 18480 18488 18513
subst 18479 18480 18316 18485 18514
subst 18476 16450 17 18477 18515
subst 18315 18316 18312 18474 18516
mp 18313 18314 18517
intro 18518
mp 18308 18309 18519
intro 18520
mp 18302 2578 18521
intro 18522
gen 18523
mp 1543 2578 18524
intro 18525
dne 18526
mp 18293 2578 18527
intro 18528
gen 18529
mp 680 18284 18530
intro 18531
dne 18532
mp 18177 18276 18533
intro 18534
mp 18180 18238 18535
intro 18536
mp 18183 18184 18537
intro 18538
mp 1482 2578 18539
intro 18540
= 7 6275
imp 18542 89
all 18543
imp 18544 89
imp 779 1474
imp 18546 89
imp 18547 89
imp 18545 18548
imp 18549 89
spec 1480 1 2578
= 25 6275
imp 18552 89
all 18553
imp 18554 89
imp 136 201
imp 413 18556
spec 13396 5 13397
spec 18557 513 18558
mp 396 18559 2578
= 16450 513
spec 18553 5 2578
mp 18561 18562 18215
intro 18563
mp 18555 18560 18564
mp 18545 2578 18565
= 345 337
imp 18567 89
all 18568
imp 18569 89
imp 18570 89
all 18571
imp 18572 89
spec 780 5 2578
spec 18573 1 18574
mp 779 2578 18575
spec 523 1 2578
mp 512 18577 2578
mp 522 18576 18578
intro 18579
mp 18547 18566 18580
intro 18581
mp 18550 18551 18582
intro 18583
mp 1482 2578 18584
intro 18585
mp 1458 18541 18586
intro 18587
dne 18588
intro 18589
intro 18590
gen 18591
gen 18592
mp 1486 18155 18593
intro 18594
spec 956 1 2578
mp 952 2578 2578
intro 18597
intro 18598
mp 955 18596 18599
intro 18600
dne 18601
mp 929 18602 2578
mp 512 2578 18603
intro 18604
dne 18605
intro 18606
mp 1459 2578 18607
mp 953 2578 2578
intro 18609
intro 18610
mp 955 18596 18611
intro 18612
dne 18613
mp 512 18614 2578
mp 681 18615 2578
intro 18616
intro 18617
mp 1460 18608 18618
intro 18619
gen 18620
mp 1464 18595 18621
intro 18622
+ 692 17
+ 18624 1
= 18625 150
imp 18626 89
all 18627
imp 18628 89
= 1447 18624
imp 18630 89
all 18631
imp 18632 89
+ 307 127
s 18634
+ 18635 1
+ 694 127
= 18636 18637
imp 18638 89
all 18639
imp 18640 89
+ 18637 1
= 18642 5
imp 18643 89
all 18644
imp 18645 89
= 18636 5
imp 18647 89
all 18648
imp 18649 89
imp 18646 18650
imp 18641 18651
+ 438 142
s 18653
+ 18654 1
= 18655 17
imp 18656 89
all 18657
imp 18658 89
= 18655 5
imp 18660 89
all 18661
imp 18662 89
imp 123 18663
imp 18659 18664
all 18665
+ 532 5
s 150
spec 140 18668 2578
spec 18666 18667 18669
spec 18652 25 18670
= 18668 18667
= 1446 1
imp 18673 18650
spec 125 18668 2578
spec 18674 18667 18675
= 1 18624
s 143
= 693 18678
spec 11 127 2578
spec 18679 5 18680
refl 18667
law 18682
subst 18677 18667 18668 18681 18683
mp 18672 18676 18684
mp 18633 18671 18685
= 2583 142
imp 18687 89
all 18688
imp 18689 89
= 18642 9641
imp 18691 89
all 18692
imp 18693 89
imp 136 18694
imp 18690 18695
= 2651 307
imp 18697 89
all 18698
imp 18699 89
+ 2154 17
+ 18701 1
= 18702 1883
imp 18703 89
all 18704
imp 18705 89
imp 123 18706
imp 18700 18707
all 18708
= 2718 127
imp 18710 89
all 18711
imp 18712 89
+ 2717 17
+ 18714 1
= 18715 150
imp 18716 89
all 18717
imp 18718 89
imp 123 18719
imp 18713 18720
all 18721
all 18722
spec 159 532 2578
spec 18723 17 18724
spec 18709 5 18725
spec 18696 1 18726
mp 1445 18727 2578
mp 123 18728 2578
mp 18629 18686 18729
intro 18730
intro 18731
gen 18732
gen 18733
gen 18734
gen 18735
mp 1457 18623 18736
intro 18737
+ 307 1387
+ 127 1389
= 18739 18740
imp 18741 89
all 18742
imp 18743 89
imp 18744 89
all 18745
imp 18746 89
+ 438 2594
= 18748 16905
imp 18749 89
all 18750
imp 18751 89
imp 18752 89
all 18753
imp 18754 89
imp 2618 7979
imp 2587 18756
imp 18755 18757
imp 2683 119
imp 2679 18759
imp 16927 18760
all 18761
spec 422 1597 2578
spec 18762 127 18763
spec 18758 5 18764
= 17382 5599
imp 18766 89
all 18767
imp 18768 89
imp 18769 89
all 18770
imp 18771 89
+ 438 69
+ 142 70
= 18773 18774
imp 18775 89
all 18776
imp 18777 89
imp 18778 89
all 18779
imp 18780 89
imp 17281 18781
imp 2641 18782
imp 17409 18783
+ 1914 513
= 18785 5599
imp 18786 89
all 18787
imp 18788 89
imp 18789 89
all 18790
imp 18791 89
+ 1914 69
= 18793 468
imp 18794 89
all 18795
imp 18796 89
imp 18797 89
all 18798
imp 18799 89
imp 17313 18800
imp 2706 18801
imp 18792 18802
all 18803
spec 17343 127 17344
spec 18804 5 18805
spec 18784 1597 18806
= 5661 5599
imp 18808 89
all 18809
imp 18810 89
imp 18811 89
all 18812
imp 18813 89
= 17401 515
imp 18815 89
all 18816
imp 18817 89
imp 18818 89
all 18819
imp 18820 89
= 17401 5676
imp 18822 89
all 18823
imp 18824 89
imp 18825 89
all 18826
imp 18827 89
imp 5683 18828
imp 18821 18829
= 18785 5676
imp 18831 89
all 18832
imp 18833 89
imp 18834 89
all 18835
imp 18836 89
imp 5690 18837
imp 18792 18838
all 18839
spec 5703 127 5704
spec 18840 51 18841
spec 18830 5 18842
spec 523 127 2578
imp 1127 1020
all 18845
imp 18846 2876
imp 2876 18846
imp 18848 89
imp 18847 18849
spec 1027 127 2578
mp 18847 2578 2578
intro 18852
intro 18853
mp 18850 18851 18854
intro 18855
dne 18856
= 17293 515
imp 18858 89
all 18859
imp 18860 89
imp 18861 89
all 18862
imp 18863 89
+ 2592 69
= 18865 1041
imp 18866 89
all 18867
imp 18868 89
imp 18869 89
all 18870
imp 18871 89
imp 1232 966
all 18873
imp 18872 18874
+ 8311 69
= 18876 1041
imp 18877 89
all 18878
imp 18879 89
imp 18880 89
all 18881
imp 18882 89
imp 18883 968
all 18884
spec 1051 17 2578
spec 18885 127 18886
spec 18875 506 18887
= 507 1386
imp 18889 89
all 18890
imp 18891 89
+ 2592 513
= 18893 5676
imp 18894 89
all 18895
imp 18896 89
imp 18897 89
all 18898
imp 18899 89
imp 16912 18900
imp 18892 18901
= 507 2593
imp 18903 89
all 18904
imp 18905 89
imp 16927 5690
imp 18906 18907
all 18908
spec 5963 1597 5964
spec 18909 576 18910
spec 18902 51 18911
= 1597 1597
spec 17230 142 2578
mp 18913 18914 16974
intro 18915
mp 17232 18912 18916
mp 1397 18917 17030
mp 18864 18888 18918
mp 18846 18857 18919
mp 2876 18844 18920
mp 17389 18843 18921
= 514 17402
imp 18923 89
all 18924
imp 18925 89
imp 18926 89
all 18927
imp 18928 89
imp 5699 18929
spec 6045 5 6046
spec 18930 51 18931
spec 523 5 2578
imp 961 1020
all 18934
imp 18935 1468
imp 1468 18935
imp 18937 89
imp 18936 18938
spec 1027 5 2578
mp 18936 2578 2578
intro 18941
intro 18942
mp 18939 18940 18943
intro 18944
dne 18945
imp 1101 966
all 18947
imp 17289 18948
spec 1051 1 2578
spec 1050 5 18950
spec 18949 506 18951
+ 719 2594
= 18953 16905
imp 18954 89
all 18955
imp 18956 89
imp 18957 89
all 18958
imp 18959 89
imp 18960 17354
imp 18892 18961
spec 18909 59 18910
spec 18962 51 18963
mp 17232 18964 18916
mp 1419 18965 6718
mp 17253 18952 18966
mp 18935 18946 18967
mp 1468 18933 18968
mp 5675 18932 18969
mp 18814 18922 18970
mp 18772 18807 18971
mp 1432 18972 2578
mp 17245 18973 17490
mp 18747 18765 18974
mp 1380 2578 2578
intro 18976
intro 18977
mp 1402 2578 18978
intro 18979
dne 18980
mp 1380 18975 18981
mp 1407 18982 6699
intro 18983
intro 18984
intro 18985
intro 18986
gen 18987
gen 18988
gen 18989
gen 18990
gen 18991
mp 1441 18738 18992
intro 18993
= 51 0
imp 18995 99
= 246 51
imp 18997 89
all 18998
imp 18999 89
= 7 51
imp 19001 89
all 19002
imp 19003 89
* 51 69
+ 19005 1
= 19006 69
imp 19007 89
imp 19004 19008
imp 19009 89
imp 19010 89
all 19011
imp 19012 89
imp 19000 19013
imp 19014 89
imp 18996 19015
imp 19016 89
= 55 127
imp 19018 89
all 19019
imp 19020 89
imp 961 988
imp 1101 19022
all 19023
imp 19024 89
imp 1335 19025
imp 19026 89
imp 19027 89
imp 19021 19028
imp 19029 89
imp 18995 206
+ 1657 1
= 19032 576
imp 19033 89
imp 19004 19034
imp 19035 89
imp 19036 89
all 19037
imp 19038 89
imp 19000 19039
imp 19040 89
imp 19031 19041
imp 19042 89
imp 283 261
imp 427 19044
all 19045
imp 19046 89
imp 261 19047
imp 19048 89
imp 19049 89
imp 283 19050
imp 19051 89
imp 19043 19052
imp 19030 19053
= 70 307
imp 19055 89
all 19056
imp 19057 89
imp 1232 1294
all 19059
imp 19060 89
imp 892 19061
imp 19062 89
imp 19063 89
imp 19058 19064
imp 19065 89
= 551 1524
imp 19067 89
imp 417 19068
imp 19069 89
imp 19070 89
all 19071
imp 19072 89
imp 598 19073
imp 19074 89
imp 594 19075
imp 19076 89
imp 457 1314
all 19078
imp 19079 89
imp 283 19080
imp 19081 89
imp 19082 89
imp 453 19083
imp 19084 89
imp 19077 19085
imp 19066 19086
all 19087
all 19088
spec 1327 5 2578
spec 19089 1 19090
spec 1325 51 19091
spec 19054 59 19092
imp 1101 1336
all 19094
imp 19095 89
imp 97 19096
imp 19097 89
imp 19098 89
imp 19021 19099
imp 19100 89
imp 18948 19101
spec 1346 5 2578
spec 19102 1 19103
mp 968 19104 2578
mp 1344 19093 19105
* 51 59
+ 19107 0
= 19108 59
imp 19109 89
imp 19000 19110
imp 19111 89
= 69 0
imp 18995 19113
* 51 576
+ 19115 1
= 19116 576
imp 19117 89
imp 19004 19118
imp 19119 89
imp 19120 89
all 19121
imp 19122 89
imp 19000 19123
imp 19124 89
imp 19114 19125
imp 19126 89
imp 19010 19127
imp 18995 566
= 11310 719
imp 19130 89
imp 19004 19131
imp 19132 89
imp 19133 89
all 19134
imp 19135 89
imp 19000 19136
imp 19137 89
imp 19129 19138
imp 19139 89
imp 19036 19140
all 19141
= 577 1385
imp 19143 89
imp 575 19144
imp 19145 89
imp 19146 89
all 19147
imp 19148 89
imp 571 19149
imp 19150 89
imp 567 19151
imp 19152 89
imp 1306 19153
all 19154
all 19155
spec 592 59 2578
spec 19156 51 19157
spec 19142 59 19158
spec 19128 0 19159
spec 530 0 2578
mp 19000 2578 19161
+ 19005 0
= 19163 1
= 1 69
subst 19165 59 64 6712 17364
+ 64 0
add0 64
law 19168
= 19163 14384
= 19005 1
* 51 64
spec 56 64 2578
= 19005 55
refl 19107
law 19175
subst 19174 59 64 6712 19176
subst 19171 19172 64 19173 19177
refl 19108
law 19179
subst 19170 19107 64 19178 19180
subst 19164 19167 64 19169 19181
subst 19164 64 59 19166 19182
mp 19109 19162 19183
intro 19184
mp 19112 19160 19185
mp 19017 19106 19186
intro 19187
gen 19188
gen 19189
mp 1371 18994 19190
intro 19191
spec 97 5 2578
mp 1335 2578 19193
spec 97 1 2578
mp 97 2578 19195
spec 1330 1 2578
spec 1329 51 19197
imp 1101 969
spec 19199 1 2578
mp 961 19200 2578
mp 965 19201 2578
mp 672 19198 19202
intro 19203
intro 19204
gen 19205
mp 1338 19196 19206
intro 19207
mp 1341 19194 19208
intro 19209
intro 19210
gen 19211
gen 19212
mp 1347 19192 19213
intro 19214
spec 92 5 2578
subst 283 5 1 2578 19216
intro 19217
gen 19218
gen 19219
mp 1331 19215 19220
intro 19221
imp 566 89
mp 1299 2578 2578
intro 19224
intro 19225
mp 1301 2578 19226
intro 19227
dne 19228
mp 892 2578 2578
intro 19230
intro 19231
mp 1298 19229 19232
intro 19233
dne 19234
= 311 17
imp 19236 89
all 19237
imp 19238 89
spec 19237 1 2578
= 127 208
imp 19241 89
all 19242
spec 213 17 2578
mp 1215 19244 2578
= 308 17
* 308 208
= 19247 235
* 16713 208
* 127 208
= 19249 19250
= 16713 127
imp 19251 19252
* 1914 127
* 19254 208
= 19255 236
= 19254 5
imp 19256 19257
all 19258
spec 244 308 2578
spec 19259 17 19260
spec 19253 1 19261
= 17967 271
* 16713 142
= 19264 1
* 307 163
* 438 161
= 19267 1
= 2592 1
= 1 719
imp 1151 565
+ 719 1
= 19272 2592
imp 19273 89
imp 728 19274
imp 19275 89
imp 19276 89
all 19277
imp 19278 89
imp 1157 19279
imp 19280 89
imp 19271 19281
imp 19282 89
= 336 2592
imp 19284 89
all 19285
imp 19286 89
= 311 2660
imp 19288 89
all 19289
imp 19290 89
imp 799 206
+ 308 1
= 19293 2660
imp 19294 89
imp 3009 19295
imp 19296 89
imp 19297 89
all 19298
imp 19299 89
imp 805 19300
imp 19301 89
imp 19292 19302
imp 19303 89
imp 19304 19284
imp 19291 19305
= 441 17
imp 19307 89
all 19308
imp 19309 89
imp 16799 206
+ 439 1
= 19312 17
imp 19313 89
imp 3062 19314
imp 19315 89
imp 19316 89
all 19317
imp 19318 89
imp 10197 19319
imp 19320 89
imp 19311 19321
imp 19322 89
imp 19323 450
imp 19310 19324
all 19325
spec 1086 127 2578
spec 19326 1385 19327
spec 19306 17 19328
= 336 438
imp 19330 89
all 19331
imp 19332 89
= 311 1914
imp 19334 89
all 19335
imp 19336 89
= 311 2377
imp 19338 89
all 19339
imp 19340 89
imp 19337 19341
= 441 69
imp 19343 89
all 19344
imp 19345 89
imp 19310 19346
all 19347
spec 997 127 2578
spec 19348 307 19349
spec 19342 142 19350
= 336 307
imp 19352 89
all 19353
imp 19354 89
imp 1232 1127
imp 10201 19356
all 19357
imp 19358 89
imp 19355 19359
imp 19360 89
imp 19361 89
imp 19333 19362
mp 19333 2578 2578
intro 19364
intro 19365
mp 19363 2578 19366
intro 19367
dne 19368
mp 19333 19351 19369
mp 19287 19329 19370
mp 19283 19371 2578
refl 576
law 19373
subst 19270 576 1385 19372 19374
subst 19269 576 1252 12817 19375
= 19267 441
refl 19266
law 19378
subst 19377 163 142 2578 19379
subst 19268 1385 1252 19376 19380
* 5 2162
= 1 19267
* 307 12400
* 438 1247
= 19385 1
* 5 1524
* 17 17599
= 19388 70
spec 12256 127 12257
refl 19387
law 19391
subst 19389 1524 2162 19390 19392
* 1691 127
spec 17957 127 17958
* 308 127
= 19264 7680
refl 19396
law 19398
subst 19397 308 1691 17931 19399
= 1 19264
spec 17969 127 17970
subst 19401 19396 19384 19402 19399
subst 19386 19396 19394 19400 19403
subst 19386 19394 19387 19395 19404
subst 19386 19387 19382 19393 19405
subst 19377 163 12400 13152 19379
subst 19268 19384 19382 19406 19407
subst 19383 19266 19382 19408 19379
* 11626 142
= 19410 1
subst 19411 19387 19382 19393 19395
subst 19265 19394 19382 19412 19400
subst 19265 19382 19266 19409 19413
subst 19265 19266 1252 19381 19414
subst 19263 127 208 2578 19415
mp 19248 19262 19416
mp 19246 2578 19417
intro 19418
gen 19419
mp 19243 19245 19420
intro 19421
dne 19422
mp 424 19240 19423
intro 19424
mp 19239 2578 19425
intro 19426
gen 19427
mp 891 19235 19428
intro 19429
dne 19430
mp 427 2578 19431
mp 1293 2578 2578
intro 19433
intro 19434
mp 1301 2578 19435
intro 19436
dne 19437
= 336 17
imp 19439 89
all 19440
imp 19441 89
spec 19440 1 2578
= 334 17
* 334 208
= 19445 235
* 17656 208
= 19447 19250
= 17656 127
imp 19448 19449
* 7458 208
= 19451 236
= 7458 5
imp 19452 19453
all 19454
spec 244 334 2578
spec 19455 17 19456
spec 19450 1 19457
* 17656 1
= 19459 271
* 17656 142
= 19461 1
* 163 142
* 161 307
= 19464 1
= 19464 7120
refl 19463
law 19467
subst 19466 163 307 2578 19468
subst 19465 1385 1252 19376 19469
= 1 19464
* 12400 142
spec 14664 142 14665
subst 19466 163 12400 13152 19468
subst 19465 19472 12425 19473 19474
subst 19471 19463 12425 19475 19468
* 12915 127
* 1242 142
= 19478 1
* 5 719
* 17 1385
= 19481 70
spec 12278 127 12279
refl 19480
law 19484
subst 19482 719 1039 19483 19485
* 17 311
= 13167 19487
spec 13838 142 13839
spec 19488 127 19489
subst 19479 19480 12425 19486 19490
= 19461 7680
spec 12278 5 12279
* 334 127
refl 19494
law 19495
subst 19492 334 12915 19493 19496
subst 19462 19477 12425 19491 19497
subst 19462 12425 19463 19476 19498
subst 19462 19463 1252 19470 19499
subst 19460 127 208 2578 19500
mp 19446 19458 19501
mp 19444 2578 19502
intro 19503
gen 19504
mp 19243 19245 19505
intro 19506
dne 19507
mp 280 19443 19508
intro 19509
mp 19442 2578 19510
intro 19511
gen 19512
mp 1292 19438 19513
intro 19514
dne 19515
mp 283 2578 19516
= 311 12915
imp 19518 89
all 19519
= 311 1691
imp 19521 89
all 19522
imp 19523 89
= 311 2202
imp 19525 89
all 19526
imp 19527 89
imp 19363 89
= 311 438
imp 19530 89
all 19531
imp 19532 89
imp 10201 1232
imp 6053 19534
all 19535
imp 19536 89
imp 19533 19537
imp 19538 89
imp 19539 89
imp 19337 19540
imp 19541 89
= 59 11692
imp 19543 89
all 19544
imp 19545 89
= 59 11626
imp 19547 89
all 19548
imp 19549 89
imp 19550 1246
imp 19546 19551
imp 19542 19552
= 441 2059
imp 19554 89
all 19555
imp 19556 89
= 441 1914
imp 19558 89
all 19559
imp 19560 89
imp 6053 10201
imp 5864 19562
all 19563
imp 19564 89
imp 19561 19565
imp 19566 89
imp 19567 89
imp 19557 19568
imp 19569 89
* 17 2059
= 59 19571
imp 19572 89
all 19573
imp 19574 89
imp 19546 19550
imp 19575 19576
imp 19570 19577
all 19578
= 271 2092
imp 19580 89
all 19581
imp 19582 89
= 271 2059
imp 19584 89
all 19585
imp 19586 89
imp 5864 1101
imp 5899 19588
all 19589
imp 19590 89
imp 19587 19591
imp 19592 89
imp 19593 89
imp 19583 19594
imp 19595 89
* 17 2092
= 59 19597
imp 19598 89
all 19599
imp 19600 89
imp 19575 1256
imp 19601 19602
imp 19596 19603
all 19604
all 19605
= 271 2444
imp 19607 89
all 19608
imp 19609 89
imp 6427 1233
all 19611
imp 19612 89
imp 1228 19613
imp 19614 89
imp 19615 89
imp 19610 19616
imp 19617 89
= 59 8973
imp 19619 89
all 19620
imp 19621 89
imp 19622 1257
imp 19618 19623
all 19624
all 19625
all 19626
spec 1263 307 2578
spec 19627 142 19628
spec 19606 127 19629
spec 19579 1 19630
spec 19553 142 19631
mp 19529 19632 2578
= 1 439
refl 311
law 19635
subst 19634 311 5 2578 19636
subst 735 311 7120 12258 19637
subst 457 5 7120 19638 2578
mp 19528 19633 19639
spec 19522 1 2578
mp 12815 19641 12280
intro 19642
mp 19524 19640 19643
spec 1030 1 2578
= 307 208
imp 19646 89
all 19647
imp 799 89
spec 213 142 2578
mp 19649 19650 2578
= 334 127
= 19445 19250
* 142 208
= 19447 19654
= 17656 142
imp 19655 19656
spec 19455 127 19456
spec 19657 1 19658
= 19459 336
* 17656 438
= 19661 1
* 1385 5
* 2592 17
= 19664 1
* 2660 5
* 6067 17
= 19667 1
* 1914 439
* 2059 16733
= 19670 1
* 1914 1242
* 2059 8311
= 19673 1
* 16733 307
* 2059 127
* 19676 438
= 19677 7176
refl 19675
law 19679
subst 19678 16733 127 2578 19680
* 17 8416
= 1 19677
= 19677 1
* 11692 307
* 7359 438
= 19686 1
* 17 17626
* 2059 438
* 127 19689
= 19690 271
= 2528 8711
spec 66 1914 2578
spec 19692 307 19693
refl 19688
law 19695
subst 19691 17626 8416 19694 19696
* 7359 1
* 127 2528
= 19698 19699
spec 12655 1914 12656
spec 19700 307 19701
subst 19687 19688 19682 19697 19702
spec 19692 17 19693
subst 19678 16733 11692 19704 19680
subst 19684 19685 19682 19703 19705
subst 19683 19675 19682 19706 19680
* 19676 1
* 2059 271
= 19708 19709
* 2768 1
* 2092 59
= 19711 19712
all 19713
spec 86 1914 2578
spec 19714 17 19715
spec 19710 307 19716
subst 19683 19675 19672 19717 19680
subst 19674 19675 19685 19705 19718
subst 19674 19685 19688 19702 19719
subst 19674 19688 19682 19697 19720
subst 19674 19682 19675 19707 19721
subst 19674 19675 2162 19681 19722
= 19670 2528
refl 19669
law 19725
subst 19724 439 1242 2578 19726
subst 19671 19672 2162 19723 19727
* 5 11663
= 1 19670
* 1914 2202
* 2059 11692
= 19732 1
* 5 2660
* 17 6067
= 19735 70
spec 19692 438 19693
refl 19734
law 19738
subst 19736 2660 11663 19737 19739
* 2123 438
* 19571 1
* 17 2528
= 19742 19743
spec 13838 1914 13839
spec 19744 438 19745
* 2377 438
* 2059 17
* 19748 1914
= 19749 7199
spec 19692 5 19693
refl 19747
law 19752
subst 19750 2377 2123 19751 19753
= 1 19749
* 19748 1
* 2059 70
= 19756 19757
spec 19714 5 19715
spec 19758 438 19759
subst 19755 19747 19731 19760 19753
subst 19733 19747 19741 19754 19761
subst 19733 19741 19734 19746 19762
subst 19733 19734 19729 19740 19763
spec 14966 5 14967
subst 19724 439 2202 19765 19726
subst 19671 19731 19729 19764 19766
subst 19730 19669 19729 19767 19726
* 11663 5
* 5955 17
= 19770 1
* 438 2123
* 1914 19571
= 19773 1
* 2202 1914
* 17 2379
= 18065 19776
spec 13838 438 13839
spec 19777 1914 19778
* 439 1914
* 16733 2059
= 19781 8711
refl 19780
law 19783
subst 19782 439 2202 19765 19784
= 1 19781
* 16733 1
* 1914 70
= 19787 19788
spec 14979 5 14980
spec 19789 1914 19790
subst 19786 19780 19772 19791 19784
subst 19774 19780 19775 19785 19792
subst 19774 19775 19729 19779 19793
* 438 2377
* 1914 19748
= 19796 2379
refl 19795
law 19798
subst 19797 2377 2123 19751 19799
* 5955 1
* 1914 2528
= 19801 19802
spec 14979 1914 14980
spec 19803 5 19804
subst 19771 19795 19772 19800 19805
subst 19771 19772 19729 19794 19806
= 19667 6709
refl 19666
law 19809
subst 19808 2660 11663 19737 19810
subst 19668 19769 19729 19807 19811
subst 19668 19729 19669 19768 19812
subst 19668 19669 2162 19728 19813
= 19664 6709
imp 16799 799
+ 2592 1
= 19817 6067
imp 19818 89
imp 3062 19819
imp 19820 89
imp 19821 89
all 19822
imp 19823 89
imp 10197 19824
imp 19825 89
imp 19816 19826
imp 19827 89
= 441 6067
imp 19829 89
all 19830
imp 19831 89
= 2379 6076
imp 19833 89
all 19834
imp 19835 89
= 438 0
imp 19837 206
+ 2377 1
= 19839 6076
imp 19840 89
imp 3213 19841
imp 19842 89
imp 19843 89
all 19844
imp 19845 89
imp 5188 19846
imp 19847 89
imp 19838 19848
imp 19849 89
imp 19850 19829
imp 19836 19851
= 2528 17
imp 19853 89
all 19854
imp 19855 89
= 1914 0
imp 19857 206
+ 2526 1
= 19859 17
imp 19860 89
imp 3273 19861
imp 19862 89
imp 19863 89
all 19864
imp 19865 89
imp 5192 19866
imp 19867 89
imp 19858 19868
imp 19869 89
imp 19870 17269
imp 19856 19871
all 19872
spec 1086 307 2578
spec 19873 2660 19874
spec 19852 142 19875
= 2379 2092
imp 19877 89
all 19878
imp 19879 89
= 2379 2768
imp 19881 89
all 19882
imp 19883 89
imp 19880 19884
= 2528 69
imp 19886 89
all 19887
imp 19888 89
imp 19856 19889
all 19890
spec 997 307 2578
spec 19891 1914 19892
spec 19885 438 19893
mp 19557 2578 2578
intro 19895
intro 19896
mp 19569 2578 19897
intro 19898
dne 19899
mp 19557 19894 19900
mp 19832 19876 19901
mp 19828 19902 2578
refl 19663
law 19904
subst 19815 1385 2660 19903 19905
subst 19665 19666 2162 19814 19906
= 1 19664
* 11606 5
* 11623 17
= 19910 1
* 142 1691
* 307 11626
= 19913 1
* 12915 307
spec 19488 307 19489
* 334 307
= 19661 7176
refl 19917
law 19919
subst 19918 334 12915 19493 19920
= 1 19661
= 19459 17776
spec 12291 5 12292
spec 19923 307 19924
subst 19922 19917 19912 19925 19920
subst 19914 19917 19915 19921 19926
subst 19914 19915 11608 19916 19927
* 142 308
* 307 16713
= 19930 311
refl 19929
law 19932
subst 19931 308 1691 17931 19933
spec 12306 5 12307
subst 19911 19929 19912 19934 19935
subst 19911 19912 11608 19928 19936
spec 12256 142 12257
subst 19815 1385 11606 19938 19905
subst 19665 19909 11608 19937 19939
subst 19908 19663 11608 19940 19905
subst 19662 19915 11608 19916 19921
subst 19662 11608 19663 19941 19942
subst 19662 19663 2162 19907 19943
subst 19660 307 208 2578 19944
mp 19653 19659 19945
mp 19652 2578 19946
intro 19947
gen 19948
mp 19648 19651 19949
intro 19950
dne 19951
mp 272 19645 19952
intro 19953
mp 1032 2578 19954
intro 19955
gen 19956
mp 19520 19644 19957
intro 19958
dne 19959
mp 275 2578 19960
intro 19961
gen 19962
mp 452 2578 19963
intro 19964
dne 19965
intro 19966
intro 19967
gen 19968
mp 1316 19517 19969
intro 19970
mp 1319 19432 19971
intro 19972
mp 1322 2578 19973
intro 19974
= 1275 719
imp 19976 89
imp 1274 19977
imp 19978 89
imp 19979 89
all 19980
imp 19981 89
imp 1270 19982
imp 19983 89
imp 1266 19984
imp 19985 89
= 1275 1385
imp 19987 89
imp 1274 19988
imp 19989 89
imp 19990 89
all 19991
imp 19992 89
imp 1270 19993
imp 19994 89
imp 1266 19995
imp 19996 89
imp 19997 206
spec 1288 576 2578
spec 19998 1 19999
imp 206 566
= 12440 1385
imp 20002 89
imp 396 20003
imp 20004 89
imp 20005 89
all 20006
imp 20007 89
imp 250 20008
imp 20009 89
imp 20001 20010
imp 20011 89
subst 20012 5 0 2578 2578
mp 19986 20000 20013
subst 650 1 0 20014 7060
= 271 0
imp 20016 89
all 20017
imp 20018 89
imp 427 978
imp 453 20020
all 20021
imp 20022 89
imp 20019 20023
imp 20024 89
= 336 0
imp 20026 89
all 20027
imp 20028 89
spec 102 127 2578
mp 20029 2578 20030
spec 102 17 2578
mp 20019 2578 20032
imp 457 427
imp 19333 20034
imp 261 453
imp 19239 20036
all 20037
spec 1204 17 2578
spec 20038 142 20039
spec 20035 1 20040
mp 1224 2578 2578
intro 20042
intro 20043
mp 1240 2578 20044
intro 20045
dne 20046
mp 1224 20041 20047
mp 453 20048 2578
subst 965 17 0 2578 20049
intro 20050
intro 20051
gen 20052
mp 20022 20033 20053
intro 20054
mp 20025 20031 20055
intro 20056
subst 466 0 1 20015 20057
mp 1322 2578 20058
intro 20059
mp 19223 19975 20060
intro 20061
dne 20062
intro 20063
intro 20064
gen 20065
gen 20066
gen 20067
gen 20068
mp 1328 19222 20069
intro 20070
mp 1266 2578 2578
intro 20072
intro 20073
mp 1285 2578 20074
intro 20075
dne 20076
refl 0
law 20078
mp 1265 20077 20079
intro 20080
gen 20081
gen 20082
mp 1289 20071 20083
intro 20084
= 59 8311
imp 20086 89
all 20087
imp 20088 89
= 59 2162
imp 20090 89
all 20091
imp 20092 89
* 142 1914
= 59 20094
imp 20095 89
all 20096
imp 20097 89
= 59 8389
imp 20099 89
all 20100
imp 20101 89
imp 20102 965
imp 20098 20103
all 20104
imp 20105 89
imp 20093 20106
imp 20107 89
imp 20108 89
imp 20089 20109
imp 20110 89
imp 20111 89
all 20112
* 307 2059
= 59 20114
imp 20115 89
all 20116
imp 20117 89
imp 20118 1102
all 20119
imp 20120 89
imp 965 20121
imp 20122 89
imp 20123 89
imp 20098 20124
imp 20125 89
imp 20126 89
all 20127
imp 20128 89
spec 1199 12915 2578
spec 20129 12400 20130
= 70 1039
imp 20132 89
all 20133
imp 20134 89
= 271 2162
imp 20136 89
all 20137
imp 20138 89
= 271 8311
imp 20140 89
all 20141
imp 20142 89
mp 20108 2578 2578
intro 20144
intro 20145
mp 20110 2578 20146
intro 20147
dne 20148
mp 20105 2578 2578
intro 20150
intro 20151
mp 20107 20149 20152
intro 20153
dne 20154
spec 20104 17 20155
= 1242 1242
spec 20141 307 2578
refl 1242
law 20159
mp 20157 20158 20160
intro 20161
mp 20143 20156 20162
= 1247 1247
spec 20137 142 2578
refl 1247
law 20166
mp 20164 20165 20167
intro 20168
mp 20139 20163 20169
= 271 11606
imp 20171 89
all 20172
imp 20173 89
= 70 11606
imp 20175 89
all 20176
imp 20177 89
imp 283 427
imp 1032 20179
spec 20038 5 20039
spec 20180 1039 20181
= 271 8389
imp 20183 89
all 20184
imp 20185 89
= 271 20094
imp 20187 89
all 20188
imp 20189 89
= 59 8416
imp 20191 89
all 20192
imp 20193 89
imp 20194 961
imp 20118 20195
= 70 8389
imp 20197 89
all 20198
imp 20199 89
all 20196
imp 20201 89
imp 20200 20202
= 70 20094
imp 20204 89
all 20205
imp 20206 89
imp 20203 89
imp 20208 89
imp 20207 20209
mp 20208 2578 2578
intro 20211
intro 20212
mp 20210 2578 20213
intro 20214
dne 20215
mp 20201 2578 2578
intro 20217
intro 20218
mp 20203 20216 20219
intro 20220
dne 20221
spec 20196 17 20222
mp 20190 20223 2578
mp 20186 20224 2578
mp 275 20182 20225
= 59 11623
imp 20227 89
all 20228
imp 20229 89
= 19459 308
imp 20231 89
all 20232
imp 20233 89
imp 261 20234
= 17967 439
imp 20236 89
all 20237
imp 20238 89
imp 261 20239
all 20240
spec 1213 127 2578
spec 20241 1 20242
spec 20235 142 20243
mp 19539 2578 2578
intro 20245
intro 20246
mp 19541 2578 20247
intro 20248
dne 20249
mp 19536 2578 2578
intro 20251
intro 20252
mp 19538 20250 20253
intro 20254
dne 20255
spec 19535 1 20256
= 12652 20094
imp 20258 89
all 20259
imp 20260 89
imp 1151 89
imp 20234 261
imp 19649 20263
imp 16799 89
imp 20239 261
imp 20265 20266
all 20267
spec 1219 127 2578
spec 20268 1 20269
spec 20264 438 20270
mp 20262 20271 2578
= 1 334
refl 271
law 20274
subst 20273 271 5 2578 20275
mp 20207 2578 2578
intro 20277
intro 20278
mp 20210 2578 20279
intro 20280
dne 20281
subst 20118 5 271 20276 20282
mp 20261 20272 20283
mp 10201 20257 20284
= 12652 8389
imp 20286 89
all 20287
imp 20288 89
spec 20264 307 20270
mp 20262 20290 2578
mp 20200 2578 2578
intro 20292
intro 20293
mp 20203 20216 20294
intro 20295
dne 20296
subst 20194 5 271 20276 20297
mp 20289 20291 20298
mp 1232 20285 20299
mp 1127 20244 20300
subst 20230 271 5 2578 20301
mp 20178 20226 20302
mp 20174 2578 20303
intro 20304
gen 20305
mp 282 20170 20306
intro 20307
dne 20308
mp 20135 2578 20309
intro 20310
gen 20311
mp 20113 20131 20312
intro 20313
dne 20314
mp 1256 2578 20315
intro 20316
= 1 1252
= 2322 0
subst 627 5 0 2578 7088
spec 49 17 2578
subst 20319 0 5 20320 20321
refl 12423
law 20323
subst 20318 12423 0 20322 20324
spec 102 1 2578
subst 261 0 12423 20325 20326
mp 1256 2578 20327
intro 20328
mp 19223 20317 20329
intro 20330
dne 20331
intro 20332
intro 20333
intro 20334
gen 20335
gen 20336
gen 20337
gen 20338
gen 20339
mp 1264 20085 20340
intro 20341
spec 273 1 2578
= 142 208
imp 20344 89
all 20345
spec 213 127 2578
mp 20262 20347 2578
= 163 17
* 163 208
= 20350 235
* 161 208
= 20352 19250
= 161 127
imp 20353 20354
* 1524 208
= 20356 236
= 1524 5
imp 20357 20358
all 20359
spec 244 163 2578
spec 20360 17 20361
spec 20355 1 20362
= 14674 271
* 719 5
* 1385 17
= 20366 1
subst 20367 161 1247 18097 2578
= 1 20366
* 11606 17
= 20370 1
* 127 12915
* 142 1242
= 20373 1
spec 14676 142 14677
subst 19471 19463 20372 20375 19468
subst 20374 19463 19472 19474 20376
subst 20374 19472 12425 19473 20377
* 127 334
* 142 17656
= 20380 336
refl 20379
law 20382
subst 20381 334 12915 19493 20383
= 12248 12298
spec 13127 142 13128
spec 20385 5 20386
subst 20371 20379 20372 20384 20387
subst 20371 20372 12425 20378 20388
= 20366 6709
refl 20365
law 20391
subst 20390 719 1039 19483 20392
subst 20367 13895 12425 20389 20393
subst 20369 20365 12425 20394 20392
subst 19465 12425 20365 20395 19475
subst 19465 20365 1247 20368 20396
subst 20364 142 208 2578 20397
mp 20351 20363 20398
mp 20349 2578 20399
intro 20400
gen 20401
mp 20346 20348 20402
intro 20403
dne 20404
mp 258 20343 20405
intro 20406
mp 275 2578 20407
intro 20408
gen 20409
mp 1209 2578 20410
intro 20411
dne 20412
intro 20413
intro 20414
gen 20415
gen 20416
gen 20417
mp 1220 20342 20418
intro 20419
= 13124 161
imp 20421 89
all 20422
imp 20423 89
spec 20422 1 2578
= 20365 1
* 142 163
= 20427 336
refl 14149
law 20429
subst 20428 70 5 2578 20430
= 1 20427
= 20427 1
* 127 6709
* 142 12400
= 20435 1
* 1 576
= 19480 59
refl 20437
law 20439
subst 20438 576 1252 12817 20440
* 2322 17
spec 13139 17 13140
* 271 17
= 19494 2322
refl 20444
law 20446
subst 20445 271 2322 13307 20447
= 1 19494
spec 13127 1 13128
spec 12654 17 20450
subst 20449 20444 20434 20451 20447
subst 20436 20444 20442 20448 20452
subst 20436 20442 20437 20443 20453
subst 20436 20437 12402 20441 20454
subst 20428 70 6709 13862 20430
subst 20433 20434 12402 20455 20456
subst 20432 14149 12402 20457 20430
= 13895 1
* 17 2322
= 20372 1
* 6709 127
spec 13854 127 13855
* 70 127
= 19463 7680
refl 20464
law 20466
subst 20465 70 6709 13862 20467
= 1 19463
spec 13837 127 13867
subst 20469 20464 20460 20470 20467
subst 20461 20464 20462 20468 20471
subst 20461 20462 12402 20463 20472
= 20379 271
refl 13875
law 20475
subst 20474 271 2322 13307 20476
spec 12651 1 12657
subst 20459 13875 20460 20477 20478
subst 20459 20460 12402 20473 20479
= 20365 64
refl 1206
law 20482
subst 20481 576 1252 12817 20483
subst 20426 12743 12402 20480 20484
subst 20426 12402 14149 20458 20485
subst 20426 14149 163 20431 20486
mp 1207 20425 20487
intro 20488
mp 20424 2578 20489
intro 20490
gen 20491
mp 260 2578 20492
intro 20493
dne 20494
intro 20495
gen 20496
gen 20497
gen 20498
mp 1214 20420 20499
intro 20500
= 311 127
imp 20502 89
all 20503
imp 20504 89
= 12653 17
spec 20503 59 2578
= 17774 1
* 17656 5
= 20509 1
= 20509 64
refl 12652
law 20512
subst 20511 334 127 2578 20513
subst 20510 271 17 2578 20514
= 1 20509
spec 19923 1 19924
subst 20516 12652 12653 20517 20513
subst 20508 12652 17 20515 20518
mp 20506 20507 20519
intro 20520
mp 20505 2578 20521
intro 20522
gen 20523
mp 274 2578 20524
intro 20525
dne 20526
mp 19442 2578 20527
intro 20528
gen 20529
mp 274 2578 20530
intro 20531
dne 20532
intro 20533
intro 20534
gen 20535
gen 20536
gen 20537
mp 1205 20501 20538
intro 20539
imp 1127 1102
all 20541
imp 20542 89
imp 965 20543
imp 20544 89
imp 20545 89
imp 1101 20546
imp 20547 89
imp 20548 89
all 20549
imp 20550 89
imp 13441 20551
imp 11228 1194
all 20553
spec 1197 5 2578
spec 20554 5 20555
spec 20552 1 20556
mp 10022 20557 10024
gen 20558
gen 20559
mp 1200 20540 20560
intro 20561
= 25 532
imp 20563 89
all 20564
imp 20565 89
imp 20566 1194
all 20567
all 20568
imp 1197 20569
all 20570
= 25 0
imp 20572 89
all 20573
imp 20574 89
imp 20575 1194
all 20576
all 20577
ind 1197
imp 961 1088
all 20580
imp 20581 89
imp 92 20582
imp 20583 89
imp 20584 89
imp 965 20585
imp 20586 89
spec 1192 1 2578
= 70 17
imp 20589 89
all 20590
imp 20591 89
imp 961 961
imp 965 20593
all 20594
imp 20595 89
imp 20592 20596
imp 20597 89
imp 20598 89
imp 261 20599
imp 20600 89
spec 269 5 2578
mp 20575 20602 2578
subst 627 5 0 20603 7088
spec 1096 1 2578
subst 20601 0 5 20604 20605
mp 20587 20588 20606
intro 20607
intro 20608
gen 20609
gen 20610
mp 20578 20579 20611
imp 565 650
= 610 17
imp 20614 89
all 20615
imp 20616 89
imp 20617 89
imp 417 20618
imp 20619 89
imp 571 20620
imp 20621 89
imp 20613 20622
imp 20623 89
imp 20624 89
all 20625
spec 644 1 2578
spec 643 5 20627
imp 1181 89
all 20629
imp 20630 89
imp 1144 89
all 20632
imp 10282 1194
imp 10416 1194
all 20635
spec 20636 1 2578
spec 20634 17 20637
spec 646 127 13621
= 128 692
imp 20640 89
all 20641
imp 20642 89
spec 14319 532 14320
mp 20621 2578 2578
intro 20645
intro 20646
mp 20623 2578 20647
intro 20648
dne 20649
= 0 17
imp 20651 89
= 2 127
imp 20653 89
all 20654
imp 20655 89
= 0 1
imp 20657 89
imp 20658 250
imp 112 20659
spec 225 0 2578
spec 20660 17 20661
spec 112 17 2578
mp 20656 20662 20663
subst 206 0 17 2578 20079
mp 565 2578 20665
intro 20666
mp 20652 20664 20667
mp 571 20650 20668
mp 417 2578 2578
intro 20670
intro 20671
mp 20619 20669 20672
intro 20673
dne 20674
mp 417 20644 20675
mp 20643 20676 2578
mp 13419 20639 20677
mp 1792 20638 20678
imp 1232 1128
all 20680
imp 20681 89
imp 1101 20682
imp 20683 89
imp 20684 89
imp 1127 20685
imp 20686 89
imp 20687 89
all 20688
imp 20689 89
spec 20688 1 2578
= 17 127
imp 799 20692
+ 311 127
= 20694 142
imp 20695 89
all 20696
imp 20697 89
imp 20698 89
imp 718 20699
imp 20700 89
imp 805 20701
imp 20702 89
imp 20693 20703
imp 20704 89
imp 1232 965
imp 1101 20706
all 20707
imp 20708 89
imp 1127 20709
imp 20710 89
imp 20711 89
imp 961 20712
imp 20713 89
imp 20714 20687
imp 20705 20715
= 5 142
imp 16799 20717
+ 441 17
= 20719 307
imp 20720 89
all 20721
imp 20722 89
imp 20723 89
imp 2052 20724
imp 20725 89
imp 10197 20726
imp 20727 89
imp 20718 20728
imp 20729 89
imp 10201 965
imp 961 20731
all 20732
imp 20733 89
imp 1232 20734
imp 20735 89
imp 20736 89
imp 965 20737
imp 20738 89
imp 10201 20706
all 20740
imp 20741 89
imp 1127 20742
imp 20743 89
imp 20744 89
imp 1232 20745
imp 20746 89
imp 20739 20747
imp 20730 20748
all 20749
imp 19837 1152
+ 2379 17
= 20752 127
imp 20753 89
all 20754
imp 20755 89
imp 20756 89
imp 2275 20757
imp 20758 89
imp 5188 20759
imp 20760 89
imp 20751 20761
imp 20762 89
imp 6053 965
imp 961 20764
all 20765
imp 20766 89
imp 10201 20767
imp 20768 89
imp 20769 89
imp 965 20770
imp 20771 89
imp 6053 1111
all 20773
imp 20774 89
imp 961 20775
imp 20776 89
imp 20777 89
imp 10201 20778
imp 20779 89
imp 20772 20780
imp 20763 20781
all 20782
all 20783
spec 1186 127 2578
spec 20784 17 20785
spec 20750 5 20786
spec 20716 1 20787
mp 1173 20788 2578
mp 1144 20789 2578
mp 1181 20691 20790
intro 20791
mp 20690 2578 20792
intro 20793
gen 20794
mp 20633 20679 20795
intro 20796
dne 20797
mp 20631 2578 20798
intro 20799
gen 20800
mp 20626 20628 20801
intro 20802
dne 20803
mp 1194 2578 20804
intro 20805
subst 20601 0 5 20320 20605
mp 20587 20588 20807
intro 20808
mp 1194 2578 20809
intro 20810
mp 19223 20806 20811
intro 20812
dne 20813
intro 20814
gen 20815
gen 20816
intro 20817
gen 20818
mp 20571 20612 20819
mp 1198 20562 20820
intro 20821
imp 1127 20706
all 20823
imp 20824 89
imp 1127 20825
imp 20826 89
imp 20827 89
imp 1101 20828
imp 20829 89
imp 20830 20687
imp 1232 1102
all 20832
imp 20833 89
imp 965 20834
imp 20835 89
imp 20836 89
imp 1127 20837
imp 20838 89
imp 961 20706
all 20840
imp 20841 89
imp 1127 20842
imp 20843 89
imp 20844 89
imp 965 20845
imp 20846 89
imp 20839 20847
all 20848
spec 1122 17 2578
spec 20849 127 20850
spec 20831 1 20851
= 484 17092
imp 20853 89
all 20854
imp 20855 89
imp 20856 89
all 20857
imp 20858 89
= 440 1560
imp 20860 89
all 20861
imp 20862 89
imp 20863 89
all 20864
imp 20865 89
imp 20714 20830
imp 20866 20867
= 16535 3137
imp 20869 89
all 20870
imp 20871 89
imp 20872 89
all 20873
imp 20874 89
imp 1127 20731
all 20876
imp 20877 89
imp 1232 20878
imp 20879 89
imp 20880 89
imp 1101 20881
imp 20882 89
imp 20883 20739
imp 20875 20884
all 20885
imp 1101 20764
all 20887
imp 20888 89
imp 10201 20889
imp 20890 89
imp 20891 89
imp 961 20892
imp 20893 89
imp 20894 20772
imp 7219 20895
all 20896
all 20897
spec 1149 127 2578
spec 20898 5 20899
spec 20886 17 20900
spec 20868 1 20901
imp 799 608
= 823 142
imp 20904 89
all 20905
imp 20906 89
imp 20907 89
imp 728 20908
imp 20909 89
imp 805 20910
imp 20911 89
imp 20903 20912
imp 20913 89
= 1568 1560
imp 20915 89
all 20916
imp 20917 89
imp 20918 89
all 20919
imp 20920 89
imp 20914 20921
spec 16890 127 16891
spec 20922 5 20923
mp 1173 20924 2578
mp 20859 20902 20925
mp 1144 20926 2578
mp 1136 20852 20927
intro 20928
intro 20929
gen 20930
gen 20931
gen 20932
gen 20933
mp 1187 20822 20934
intro 20935
+ 0 70
= 5586 20937
imp 20938 89
all 20939
imp 20940 89
imp 20941 89
all 20942
imp 20943 89
spec 304 1 2578
spec 303 5 20945
= 467 20937
imp 20947 89
all 20948
imp 20949 89
imp 20950 89
all 20951
imp 20952 89
= 5586 18774
imp 20954 89
all 20955
imp 20956 89
imp 20957 89
all 20958
imp 20959 89
+ 142 163
+ 307 271
= 20961 20962
imp 20963 89
all 20964
imp 20965 89
imp 20966 89
all 20967
imp 20968 89
+ 307 163
= 20970 772
imp 20971 89
all 20972
imp 20973 89
imp 20974 89
all 20975
imp 20976 89
= 20961 772
imp 20978 89
all 20979
imp 20980 89
imp 20981 89
all 20982
imp 20983 89
imp 20977 20984
imp 20969 20985
+ 307 334
= 20987 346
imp 20988 89
all 20989
imp 20990 89
imp 20991 89
all 20992
imp 20993 89
= 20987 337
imp 20995 89
all 20996
imp 20997 89
imp 20998 89
all 20999
imp 21000 89
imp 344 21001
imp 20994 21002
all 21003
spec 504 1 2578
spec 503 5 21005
spec 21004 17 21006
spec 20986 0 21007
= 294 20962
imp 21009 89
all 21010
imp 21011 89
imp 21012 89
all 21013
imp 21014 89
imp 20977 21015
spec 356 1 2578
spec 355 17 21017
spec 21016 5 21018
= 835 1516
imp 21020 89
all 21021
imp 21022 89
imp 21023 89
all 21024
imp 21025 89
imp 21026 20977
imp 19058 21027
= 271 438
imp 21029 89
all 21030
imp 21031 89
imp 2387 344
imp 21032 21033
all 21034
spec 1037 1 2578
spec 1036 127 21036
spec 21035 17 21037
spec 21028 5 21038
mp 1133 2578 2578
intro 21040
intro 21041
mp 1135 2578 21042
intro 21043
dne 21044
mp 1101 2578 2578
intro 21046
intro 21047
mp 1132 21045 21048
intro 21049
dne 21050
mp 1101 21039 21051
mp 328 21052 2578
mp 475 21019 21053
mp 20960 21008 21054
spec 364 1 2578
spec 363 17 21056
mp 961 2578 2578
intro 21058
intro 21059
mp 1135 2578 21060
intro 21061
dne 21062
mp 961 21057 21063
mp 20953 21055 21064
mp 20944 20946 21065
mp 965 2578 21066
mp 1101 2578 21051
imp 1232 961
imp 1127 21069
all 21070
imp 21071 89
imp 19058 21072
imp 21073 89
imp 21074 89
imp 1293 21075
mp 21074 2578 2578
intro 21077
intro 21078
mp 21076 2578 21079
intro 21080
dne 21081
mp 21071 2578 2578
intro 21083
intro 21084
mp 21073 21082 21085
intro 21086
dne 21087
spec 21070 1 21088
+ 307 69
= 21090 20937
imp 21091 89
all 21092
imp 21093 89
imp 21094 89
all 21095
imp 21096 89
spec 303 127 20945
= 21090 18774
imp 21099 89
all 21100
imp 21101 89
imp 21102 89
all 21103
imp 21104 89
+ 438 163
= 21106 20962
imp 21107 89
all 21108
imp 21109 89
imp 21110 89
all 21111
imp 21112 89
= 21106 772
imp 21114 89
all 21115
imp 21116 89
imp 21117 89
all 21118
imp 21119 89
imp 20977 21120
imp 21113 21121
+ 1914 334
= 21123 346
imp 21124 89
all 21125
imp 21126 89
imp 21127 89
all 21128
imp 21129 89
= 21123 337
imp 21131 89
all 21132
imp 21133 89
imp 21134 89
all 21135
imp 21136 89
imp 344 21137
imp 21130 21138
all 21139
spec 503 127 21005
spec 21140 17 21141
spec 21122 0 21142
+ 307 70
= 467 21144
imp 21145 89
all 21146
imp 21147 89
imp 21148 89
all 21149
imp 21150 89
spec 21016 127 21018
= 70 438
imp 21153 89
all 21154
imp 21155 89
imp 16542 20977
imp 21156 21157
= 271 1914
imp 21159 89
all 21160
imp 21161 89
imp 16672 344
imp 21162 21163
all 21164
spec 1036 142 21036
spec 21165 17 21166
spec 21158 127 21167
mp 1127 21168 2578
= 2633 2380
imp 21170 89
all 21171
imp 21172 89
imp 21173 89
all 21174
imp 21175 89
imp 21176 16819
spec 17047 127 17048
spec 21177 17 21178
mp 843 21179 2578
mp 20866 21169 21180
mp 21151 21152 21181
mp 21105 21143 21182
mp 961 21057 2578
mp 20953 21183 21184
mp 21097 21098 21185
mp 1101 21089 21186
mp 1127 21187 2578
intro 21188
intro 21189
gen 21190
mp 1138 21068 21191
intro 21192
mp 1141 21067 21193
intro 21194
intro 21195
intro 21196
gen 21197
gen 21198
gen 21199
gen 21200
mp 1150 20936 21201
intro 21202
mp 1107 2578 2578
intro 21204
intro 21205
mp 1109 2578 21206
intro 21207
dne 21208
mp 965 2578 2578
intro 21210
intro 21211
mp 1106 21209 21212
intro 21213
dne 21214
mp 965 2578 21215
mp 1109 2578 21060
intro 21217
dne 21218
mp 961 2578 21219
mp 1296 2578 2578
intro 21221
intro 21222
mp 1298 19229 21223
intro 21224
dne 21225
spec 1295 1 21226
mp 1101 21227 2578
mp 961 21228 2578
intro 21229
intro 21230
gen 21231
mp 1113 21220 21232
intro 21233
mp 1116 21216 21234
intro 21235
intro 21236
gen 21237
gen 21238
gen 21239
mp 1123 21203 21240
intro 21241
mp 102 2578 20326
spec 92 1 2578
mp 92 2578 21244
intro 2578
intro 21246
gen 21247
mp 1090 21245 21248
intro 21249
mp 1093 21243 21250
intro 21251
gen 21252
mp 1097 21242 21253
intro 21254
= 161 1
= 161 336
imp 1151 206
= 729 127
imp 21259 89
imp 728 21260
imp 21261 89
imp 21262 89
all 21263
imp 21264 89
imp 1157 21265
imp 21266 89
imp 21258 21267
imp 21268 89
imp 1151 566
= 162 127
imp 21271 89
imp 728 21272
imp 21273 89
imp 21274 89
all 21275
imp 21276 89
imp 1157 21277
imp 21278 89
imp 21270 21279
imp 21280 89
imp 799 565
+ 1524 1
= 21283 142
imp 21284 89
imp 3009 21285
imp 21286 89
imp 21287 89
all 21288
imp 21289 89
imp 805 21290
imp 21291 89
imp 21282 21292
imp 21293 89
= 19293 142
imp 21295 89
imp 3009 21296
imp 21297 89
imp 21298 89
all 21299
imp 21300 89
imp 805 21301
imp 21302 89
imp 19292 21303
imp 21304 89
imp 21305 735
imp 21294 21306
imp 16799 566
+ 16713 1
= 21309 307
imp 21310 89
imp 3062 21311
imp 21312 89
imp 21313 89
all 21314
imp 21315 89
imp 10197 21316
imp 21317 89
imp 21308 21318
imp 21319 89
= 19312 307
imp 21321 89
imp 3062 21322
imp 21323 89
imp 21324 89
all 21325
imp 21326 89
imp 10197 21327
imp 21328 89
imp 19311 21329
imp 21330 89
imp 21331 119
imp 21320 21332
all 21333
= 577 438
imp 21335 89
imp 575 21336
imp 21337 89
imp 21338 89
all 21339
imp 21340 89
imp 571 21341
imp 21342 89
imp 567 21343
imp 21344 89
= 1054 438
imp 21346 89
imp 575 21347
imp 21348 89
imp 21349 89
all 21350
imp 21351 89
imp 571 21352
imp 21353 89
imp 1053 21354
imp 21355 89
imp 21356 119
imp 21345 21357
all 21358
all 21359
spec 1070 17 2578
spec 21360 127 21361
spec 21334 5 21362
spec 21307 1 21363
mp 21281 21364 2578
+ 271 0
= 21366 17
imp 21367 89
imp 1157 21368
imp 21369 89
imp 799 566
+ 17656 1
= 21372 142
imp 21373 89
imp 3009 21374
imp 21375 89
imp 21376 89
all 21377
imp 21378 89
imp 805 21379
imp 21380 89
imp 21371 21381
imp 21382 89
imp 21262 21383
imp 21298 21320
all 21385
= 551 307
imp 21387 89
imp 417 21388
imp 21389 89
imp 21390 21345
all 21391
all 21392
spec 592 17 2578
spec 21393 127 21394
spec 21386 1 21395
spec 21384 0 21396
= 0 127
imp 21398 89
= 2 142
imp 21400 89
all 21401
imp 21402 89
spec 20660 127 20661
spec 112 127 2578
mp 21403 21404 21405
subst 206 0 127 2578 20079
mp 1151 2578 21407
intro 21408
mp 21399 21406 21409
mp 1157 2578 21410
+ 334 0
= 21412 1
subst 20273 271 2322 13307 20275
+ 2322 0
add0 2322
law 21416
= 21412 14384
refl 21366
law 21419
subst 21418 271 2322 13307 21420
subst 21413 21415 2322 21417 21421
subst 21413 2322 271 21414 21422
subst 21413 271 17 2578 21423
mp 21367 21411 21424
intro 21425
mp 21370 21397 21426
mp 21269 21365 21427
refl 163
law 21429
subst 21257 5 1 21428 21430
subst 21256 271 17 2578 21431
mp 20349 2578 21432
intro 21433
* 0 17
= 21435 1
= 782 1
= 782 64
subst 7368 127 0 2578 7370
refl 48
law 21440
subst 21438 0 127 21439 21441
subst 21437 271 17 2578 21442
= 1 782
spec 49 1 2578
subst 21444 48 0 21445 21441
spec 49 5 2578
subst 21436 0 48 21446 21447
subst 21436 48 17 21443 21448
= 161 6709
subst 21450 127 0 2578 21430
subst 21256 782 17 21449 21451
mp 20349 2578 21452
intro 21453
mp 20262 21434 21454
intro 21455
dne 21456
mp 20349 2578 21457
intro 21458
gen 21459
mp 274 2578 21460
intro 21461
dne 21462
intro 21463
intro 21464
gen 21465
gen 21466
gen 21467
mp 1087 21255 21468
intro 21469
mp 585 2578 2578
intro 21471
intro 21472
mp 587 2578 21473
intro 21474
dne 21475
mp 571 21476 20668
= 162 307
imp 21478 89
imp 728 21479
imp 21480 89
imp 21481 89
all 21482
imp 21483 89
imp 1157 21484
imp 21485 89
imp 21270 21486
mp 21485 2578 2578
intro 21488
intro 21489
mp 21487 2578 21490
intro 21491
dne 21492
mp 1157 21493 21410
imp 10889 202
+ 719 5
= 21496 307
imp 21497 89
imp 809 21498
imp 21499 89
+ 1385 17
= 21501 438
imp 21502 89
imp 3329 21503
imp 21504 89
= 21283 438
imp 21506 89
imp 3009 21507
imp 21508 89
imp 10894 736
imp 21510 89
imp 21509 21511
imp 21505 21512
= 693 1914
imp 21514 89
all 21515
imp 21516 89
+ 2592 127
= 21518 1914
imp 21519 89
imp 21517 21520
imp 21521 89
= 19312 1914
imp 21523 89
imp 3062 21524
imp 21525 89
imp 8186 89
imp 2707 21527
imp 21528 89
imp 21526 21529
imp 21522 21530
all 21531
+ 2660 17
= 21533 2059
imp 21534 89
imp 3426 21535
imp 21536 89
= 19839 2059
imp 21538 89
imp 3213 21539
imp 21540 89
imp 2779 736
imp 21542 89
imp 21541 21543
imp 21537 21544
all 21545
all 21546
+ 19676 17
= 21548 2092
imp 21549 89
imp 8729 21550
imp 21551 89
= 19859 2092
imp 21553 89
imp 3273 21554
imp 21555 89
imp 21556 738
imp 21552 21557
all 21558
all 21559
all 21560
= 720 2444
imp 21562 89
imp 718 21563
imp 21564 89
= 729 2444
imp 21566 89
imp 728 21567
imp 21568 89
imp 21569 738
imp 21565 21570
all 21571
all 21572
all 21573
all 21574
spec 745 307 2578
spec 21575 142 21576
spec 21561 127 21577
spec 21547 5 21578
spec 21532 17 21579
spec 21513 1 21580
mp 21500 21581 2578
mp 21481 21582 2578
mp 10889 2578 2578
intro 21584
intro 21585
mp 21495 21583 21586
intro 21587
dne 21588
intro 21589
mp 21478 2578 2578
intro 21591
intro 21592
mp 21480 2578 21593
intro 21594
dne 21595
mp 21478 21590 21596
intro 21597
mp 21480 2578 16611
intro 21599
dne 21600
mp 728 21598 21601
intro 21602
mp 21481 21603 2578
mp 10889 2578 21604
intro 21605
gen 21606
mp 21483 21494 21607
intro 21608
dne 21609
intro 21610
mp 578 2578 2578
intro 21612
intro 21613
mp 580 2578 21614
intro 21615
dne 21616
mp 578 21611 21617
intro 21618
mp 575 2578 2578
intro 21620
intro 21621
mp 580 2578 21622
intro 21623
dne 21624
mp 575 21619 21625
intro 21626
mp 581 21627 2578
mp 37 2578 21628
intro 21629
gen 21630
mp 583 21477 21631
intro 21632
dne 21633
mp 119 2578 21634
intro 21635
mp 1053 2578 2578
intro 21637
intro 21638
mp 1064 2578 21639
intro 21640
dne 21641
mp 565 21642 2578
subst 650 1 0 21643 7060
mp 567 2578 2578
intro 21645
intro 21646
mp 587 2578 21647
intro 21648
dne 21649
mp 565 21650 2578
subst 735 0 1 21644 21651
mp 119 2578 21652
intro 21653
mp 1215 21636 21654
intro 21655
dne 21656
intro 21657
intro 21658
gen 21659
gen 21660
gen 21661
gen 21662
mp 1071 21470 21663
intro 21664
spec 989 1 2578
+ 51 69
= 21667 20937
imp 21668 89
all 21669
imp 21670 89
imp 21671 89
all 21672
imp 21673 89
spec 303 51 20945
+ 11606 69
= 21676 20937
imp 21677 89
all 21678
imp 21679 89
imp 21680 89
all 21681
imp 21682 89
+ 11606 70
= 21667 21684
imp 21685 89
all 21686
imp 21687 89
imp 21688 89
all 21689
imp 21690 89
+ 51 163
+ 11623 271
= 21692 21693
imp 21694 89
all 21695
imp 21696 89
imp 21697 89
all 21698
imp 21699 89
+ 11623 163
= 21701 772
imp 21702 89
all 21703
imp 21704 89
imp 21705 89
all 21706
imp 21707 89
= 21692 772
imp 21709 89
all 21710
imp 21711 89
imp 21712 89
all 21713
imp 21714 89
imp 21708 21715
imp 21700 21716
+ 51 334
= 21718 346
imp 21719 89
all 21720
imp 21721 89
imp 21722 89
all 21723
imp 21724 89
= 21718 337
imp 21726 89
all 21727
imp 21728 89
imp 21729 89
all 21730
imp 21731 89
imp 344 21732
imp 21725 21733
all 21734
spec 503 51 21005
spec 21735 1252 21736
spec 21717 0 21737
= 21676 1041
imp 21739 89
all 21740
imp 21741 89
imp 21742 89
all 21743
imp 21744 89
= 294 21693
imp 21746 89
all 21747
imp 21748 89
imp 21749 89
all 21750
imp 21751 89
imp 21708 21752
spec 355 1252 21017
spec 21753 51 21754
+ 11606 163
+ 51 271
= 21756 21757
imp 21758 89
all 21759
imp 21760 89
imp 21761 89
all 21762
imp 21763 89
+ 11623 334
= 21765 337
imp 21766 89
all 21767
imp 21768 89
imp 21769 89
all 21770
imp 21771 89
imp 21772 21708
imp 892 21773
imp 492 344
imp 1228 21775
all 21776
spec 1036 5 21036
spec 21777 1252 21778
spec 21774 51 21779
mp 965 21780 2578
mp 21764 21781 2578
mp 21745 21755 21782
mp 21691 21738 21783
= 59 1039
imp 21785 89
all 21786
imp 21787 89
spec 363 1252 21056
= 70 334
imp 21790 89
all 21791
imp 21792 89
imp 1293 21793
spec 996 17 16131
spec 21794 127 21795
mp 961 21796 2578
mp 21788 21789 21797
mp 21683 21784 21798
mp 21674 21675 21799
mp 988 21666 21800
intro 21801
intro 21802
gen 21803
intro 21804
gen 21805
gen 21806
gen 21807
mp 1052 21665 21808
intro 21809
= 16535 2634
imp 21811 89
all 21812
imp 21813 89
imp 21814 89
all 21815
imp 21816 89
= 16558 2529
imp 21818 89
all 21819
imp 21820 89
imp 21821 89
all 21822
imp 21823 89
* 1914 576
+ 307 21825
= 21826 2634
imp 21827 89
all 21828
imp 21829 89
spec 21822 69 2578
* 438 69
+ 142 21832
+ 127 17968
= 21833 21834
spec 21828 70 2578
= 21826 1
* 16713 5
+ 142 21838
* 19254 17
+ 307 21840
= 21841 1
+ 127 17967
* 19254 5
+ 142 21844
= 21845 1
* 1 11626
+ 21847 127
* 1914 163
+ 142 21849
= 1 21850
= 21850 1
+ 127 21847
spec 12171 21847 12172
= 21850 143
= 21849 1
* 438 6709
* 1914 12400
= 21858 1
* 1 16713
* 5 19254
= 21861 59
spec 14966 17 14967
refl 21860
law 21864
subst 21862 16713 11626 21863 21865
* 7176 17
* 2123 1
* 5 2379
= 21868 21869
spec 85 438 12272
spec 21870 17 21871
* 441 17
* 2377 127
= 21874 2322
spec 14966 1 14967
refl 21873
law 21877
subst 21875 441 7176 21876 21878
= 1 21874
spec 14979 1 14980
spec 17823 17 21881
subst 21880 21873 21857 21882 21878
subst 21859 21873 21867 21879 21883
subst 21859 21867 21860 21872 21884
subst 21859 21860 21847 21866 21885
= 21849 2379
refl 17968
law 21888
subst 21887 70 6709 13862 21889
subst 21856 21857 21847 21886 21890
refl 21834
law 21892
subst 21855 17968 21847 21891 21893
subst 21852 21853 21848 21854 21894
subst 21851 21834 21848 21895 21893
= 21845 143
= 21844 1
* 8342 5
= 21899 1
* 17 7176
* 127 2123
= 21902 1
* 6709 438
spec 13854 438 13855
* 70 438
* 163 1914
= 21907 7199
refl 21906
law 21909
subst 21908 70 6709 13862 21910
= 1 21907
spec 13837 438 13867
subst 21912 21906 21901 21913 21910
subst 21903 21906 21904 21911 21914
subst 21903 21904 21847 21905 21915
* 127 2377
= 21917 271
refl 17956
law 21919
subst 21918 441 7176 21876 21920
* 127 2379
= 18113 21922
spec 12655 438 12656
spec 21923 1 21924
subst 21900 17956 21901 21921 21925
subst 21900 21901 21847 21916 21926
= 21844 64
refl 17967
law 21929
subst 21928 16713 11626 21863 21930
subst 21898 17955 21847 21927 21931
refl 21843
law 21933
subst 21897 17967 21847 21932 21934
subst 21846 21853 21848 21854 21935
subst 21846 21848 21834 21896 21936
+ 142 64
= 440 21938
= 1 19254
refl 16713
law 21941
subst 21940 16713 307 2578 21942
subst 21939 307 16713 21943 17877
subst 17874 21843 21834 21937 21944
subst 17927 321 21834 21945 2578
+ 307 6709
= 21841 21947
refl 21839
law 21949
subst 21948 16713 307 2578 21950
subst 21842 320 21834 21946 21951
* 5 11626
+ 21953 142
= 1 21841
+ 142 21953
spec 11948 21953 11949
= 21841 9557
= 21840 1
* 11626 5
* 8342 17
= 21961 1
* 17 2202
* 127 11692
= 21964 1
* 12423 438
spec 13876 438 13877
* 69 438
* 576 1914
= 21969 7199
refl 21968
law 21971
subst 21970 69 12423 14009 21972
= 1 21969
spec 14150 438 14151
subst 21974 21968 21963 21975 21972
subst 21965 21968 21966 21973 21976
subst 21965 21966 21953 21967 21977
* 17 439
* 127 16733
= 21980 271
refl 21979
law 21982
subst 21981 439 2202 19765 21983
spec 21923 5 21924
subst 21962 21979 21963 21984 21985
subst 21962 21963 21953 21978 21986
= 21840 6709
refl 21838
law 21989
subst 21988 16713 11626 21863 21990
subst 21959 21960 21953 21987 21991
subst 21958 21838 21953 21992 21950
subst 21842 21956 21954 21957 21993
subst 21955 21839 21954 21994 21950
= 21826 9557
= 21825 1
* 438 12423
* 1914 1252
= 21999 1
* 5 16713
* 17 19254
= 22002 70
refl 22001
law 22004
subst 22003 16713 11626 21863 22005
* 2202 17
spec 19777 17 19778
* 439 17
* 16733 127
= 22010 2322
refl 22009
law 22012
subst 22011 439 2202 19765 22013
= 1 22010
spec 19789 17 19790
subst 22015 22009 21998 22016 22013
subst 22000 22009 22007 22014 22017
subst 22000 22007 22001 22008 22018
subst 22000 22001 21953 22006 22019
= 21825 2379
refl 21832
law 22022
subst 22021 69 12423 14009 22023
subst 21997 21998 21953 22020 22024
refl 21833
law 22026
subst 21996 21832 21953 22025 22027
subst 21837 21956 21954 21957 22028
subst 21837 21954 21839 21995 22029
subst 21837 21839 21834 21952 22030
mp 21835 21836 22031
intro 22032
mp 21830 21831 22033
intro 22034
mp 21824 2578 22035
intro 22036
gen 22037
mp 324 2578 22038
intro 22039
dne 22040
mp 21817 2578 22041
intro 22042
gen 22043
mp 327 2578 22044
intro 22045
dne 22046
mp 449 2578 22047
intro 22048
gen 22049
mp 1031 2578 22050
intro 22051
dne 22052
intro 22053
intro 22054
gen 22055
gen 22056
gen 22057
gen 22058
mp 1038 21810 22059
intro 22060
spec 1018 1 2578
mp 1014 2578 2578
intro 22063
intro 22064
mp 1017 22062 22065
intro 22066
dne 22067
spec 973 1 2578
spec 972 506 22069
mp 1022 22070 2578
mp 1013 22068 22071
intro 22072
mp 1023 2578 22073
imp 1013 1022
spec 973 506 2578
spec 22075 1 22076
mp 1015 2578 2578
intro 22078
intro 22079
mp 1017 22062 22080
intro 22081
dne 22082
mp 512 22083 2578
mp 1013 22077 22084
intro 22085
mp 1024 22074 22086
intro 22087
gen 22088
mp 1028 22061 22089
intro 22090
= 51 506
= 1656 506
imp 22093 89
all 22094
imp 22095 89
= 1656 5
imp 22097 89
all 22098
imp 22099 89
imp 16245 89
imp 22100 22101
spec 204 51 2578
spec 22102 506 22103
= 16379 506
spec 22094 0 2578
= 1 506
refl 506
law 22108
subst 22107 506 4520 4572 22109
subst 16382 4520 506 22110 16398
mp 22105 22106 22111
intro 22112
mp 22096 22104 22113
= 507 506
imp 22115 89
all 22116
imp 22117 89
spec 1012 506 2578
spec 92 506 2578
mp 22118 22119 22120
spec 690 1 2578
mp 686 2578 2578
intro 22123
intro 22124
mp 689 22122 22125
intro 22126
dne 22127
mp 681 22128 2578
mp 685 22121 22129
subst 22107 506 51 22130 22109
mp 22092 22114 22131
intro 22132
mp 929 18602 22133
intro 22134
mp 1014 2578 22135
imp 1011 969
all 22137
* 1 506
+ 22139 51
* 5 506
+ 22141 51
= 22142 1
= 22142 14379
= 22141 1
* 1 4520
* 5 4520
= 22147 1
+ 52 52
+ 2397 2397
= 22150 1
+ 1 52
+ 5 2397
= 22153 8
refl 22152
law 22155
subst 22154 52 1 11836 22156
= 22150 18249
refl 22149
law 22159
subst 22158 52 1 11836 22160
subst 22151 22152 677 22157 22161
spec 11843 51 11844
subst 22148 22149 677 22162 22163
= 22141 59
refl 22139
law 22166
subst 22165 506 4520 4572 22167
subst 22145 22146 677 22164 22168
refl 22140
law 22170
subst 22144 22139 677 22169 22171
subst 22143 16449 16446 16467 22172
subst 22143 16446 508 16496 22173
subst 22143 508 5 16445 22174
* 17 506
+ 22176 51
= 59 22177
imp 22178 89
all 22179
imp 22180 89
imp 22181 1020
all 22182
* 127 506
+ 22184 51
= 59 22185
imp 22186 89
all 22187
imp 22188 89
imp 22189 966
all 22190
imp 22189 672
imp 965 22192
all 22193
imp 22191 22194
spec 973 22140 2578
spec 22195 506 22196
spec 1006 1 2578
spec 1005 506 22198
mp 22183 22197 22199
subst 1013 22140 5 22175 22200
mp 22138 2578 22201
intro 22202
gen 22203
mp 511 2578 22204
intro 22205
dne 22206
intro 22207
mp 1015 22136 22208
intro 22209
gen 22210
mp 1019 22091 22211
intro 22212
= 59 576
imp 22214 89
all 22215
imp 22216 89
= 70 719
imp 22218 89
all 22219
imp 22220 89
= 70 21496
imp 22222 89
all 22223
imp 22224 89
imp 22225 261
imp 22221 22226
spec 287 1 2578
spec 286 69 22228
spec 22227 51 22229
= 1 576
refl 69
law 22232
subst 22231 69 12423 14009 22233
spec 16130 17 16132
mp 965 22235 2578
subst 261 12423 69 22234 22236
mp 22217 22230 22237
mp 1003 22238 2578
mp 988 21666 22239
intro 22240
intro 22241
gen 22242
gen 22243
gen 22244
mp 1007 22213 22245
intro 22246
= 336 576
imp 22248 89
all 22249
imp 22250 89
* 127 64
= 22252 69
spec 22249 64 2578
* 142 12423
= 22255 1
* 271 5
* 334 17
= 22258 6709
refl 22257
law 22260
subst 22259 271 17 2578 22261
= 1 22258
spec 12654 5 20450
subst 22263 22257 22252 22264 22261
subst 22256 22257 69 22262 22265
mp 22253 22254 22266
intro 22267
mp 22251 2578 22268
intro 22269
gen 22270
mp 274 2578 22271
intro 22272
dne 22273
intro 22274
gen 22275
gen 22276
gen 22277
mp 998 22247 22278
intro 22279
spec 983 1 2578
spec 982 51 22281
mp 988 22282 2578
mp 97 22283 19195
intro 22284
gen 22285
mp 990 22280 22286
intro 22287
imp 207 136
imp 283 22289
spec 264 5 2578
spec 22290 1 22291
mp 261 22292 2578
mp 207 22293 2578
mp 123 10913 22294
spec 264 1 2578
spec 263 5 22296
mp 965 22297 2578
mp 19223 22298 2578
mp 219 22295 22299
mp 119 2578 22300
intro 22301
subst 119 0 5 20320 2578
intro 22303
= 48 17
imp 22305 89
all 22306
imp 22307 89
spec 979 5 2578
subst 961 1 0 2578 2578
mp 22308 22309 22310
mp 566 22304 22311
subst 650 1 5 22312 7060
mp 119 2578 22313
intro 22314
mp 207 22302 22315
intro 22316
dne 22317
mp 119 2578 22318
intro 22319
subst 650 1 0 2578 7060
subst 735 0 1 22321 2578
intro 22322
spec 979 1 2578
subst 965 5 0 2578 2578
mp 978 22324 22325
mp 206 22323 22326
mp 119 2578 22327
intro 22328
mp 19223 22320 22329
intro 22330
dne 22331
intro 22332
intro 22333
gen 22334
gen 22335
mp 984 22288 22336
intro 22337
subst 21444 48 5 2578 21441
subst 735 48 0 21445 22339
mp 566 2578 22340
intro 22341
gen 22342
mp 977 2578 22343
intro 22344
dne 22345
intro 22346
gen 22347
mp 980 22338 22348
intro 22349
intro 19202
intro 22351
gen 22352
intro 22353
gen 22354
gen 22355
mp 974 22350 22356
intro 22357
imp 649 206
+ 513 1
= 22360 17
imp 22361 89
imp 659 22362
imp 22363 89
imp 22364 89
all 22365
imp 22366 89
imp 655 22367
imp 22368 89
imp 22359 22369
imp 22370 89
imp 22371 89
all 22372
spec 606 1 2578
spec 605 506 22374
imp 649 627
= 660 127
imp 22377 89
all 22378
imp 22379 89
imp 22380 89
imp 659 22381
imp 22382 89
imp 655 22383
imp 22384 89
imp 22376 22385
imp 22386 89
imp 22387 89
all 22388
spec 16532 506 16533
= 17 938
spec 1542 5 2578
+ 6275 51
= 1 22393
= 22393 1
imp 649 566
+ 6275 1
= 22397 127
imp 22398 89
imp 659 22399
imp 22400 89
imp 22401 89
all 22402
imp 22403 89
imp 655 22404
imp 22405 89
imp 22396 22406
imp 22407 89
imp 649 565
+ 1469 1
= 22410 142
imp 22411 89
imp 659 22412
imp 22413 89
imp 22414 89
all 22415
imp 22416 89
imp 655 22417
imp 22418 89
imp 22409 22419
imp 22420 89
imp 649 608
= 660 142
imp 22423 89
all 22424
imp 22425 89
imp 22426 89
imp 659 22427
imp 22428 89
imp 655 22429
imp 22430 89
imp 22422 22431
imp 22432 89
imp 22433 22398
imp 22421 22434
= 22397 307
imp 22436 89
imp 659 22437
imp 22438 89
imp 22439 89
all 22440
imp 22441 89
imp 655 22442
imp 22443 89
imp 22396 22444
imp 22445 89
imp 649 7368
= 660 307
imp 22448 89
all 22449
imp 22450 89
imp 22451 89
imp 659 22452
imp 22453 89
imp 655 22454
imp 22455 89
imp 22447 22456
imp 22457 89
= 22360 142
imp 22458 22459
imp 22446 22460
all 22461
imp 565 10858
= 610 438
imp 22464 89
all 22465
imp 22466 89
imp 22467 89
imp 417 22468
imp 22469 89
imp 571 22470
imp 22471 89
imp 22463 22472
imp 22473 89
imp 22474 21387
imp 21345 22475
all 22476
all 22477
spec 758 17 2578
spec 22478 506 22479
spec 22462 5 22480
spec 22435 1 22481
mp 22408 22482 2578
mp 22387 22483 2578
= 22393 22397
imp 22433 672
= 127 677
imp 22487 89
all 22488
imp 22489 89
imp 22490 89
all 22486
imp 22491 22492
imp 22492 22491
imp 22494 89
imp 22493 22495
spec 936 17 2578
mp 22493 2578 2578
intro 22498
intro 22499
mp 22496 22497 22500
intro 22501
dne 22502
mp 22491 22503 2578
spec 22486 1 22504
mp 22387 22505 2578
subst 650 1 51 22506 7060
refl 938
law 22508
subst 22485 51 1 22507 22509
subst 22395 22360 17 22484 22510
subst 22394 938 17 22511 22509
mp 22391 22392 22512
intro 22513
mp 1544 2578 22514
intro 22515
gen 22516
mp 22389 22390 22517
intro 22518
dne 22519
mp 1468 2578 22520
intro 22521
gen 22522
mp 22373 22375 22523
intro 22524
dne 22525
intro 22526
mp 952 2578 22527
= 17 677
imp 22529 89
all 22530
imp 22531 89
imp 22532 89
spec 950 1 2578
subst 929 508 5 16445 22534
mp 22533 2578 22535
intro 22536
gen 22537
mp 511 2578 22538
intro 22539
dne 22540
intro 22541
mp 953 22528 22542
intro 22543
gen 22544
mp 957 22358 22545
intro 22546
spec 944 1 2578
imp 949 943
imp 943 949
imp 22550 89
imp 22549 22551
spec 690 508 2578
mp 22549 2578 2578
intro 22554
intro 22555
mp 22552 22553 22556
intro 22557
dne 22558
mp 949 22559 2578
mp 943 22548 22560
intro 22561
gen 22562
mp 951 22547 22563
intro 22564
= 507 22393
imp 22566 89
spec 941 5 2578
spec 22567 1 22568
mp 939 22569 2578
mp 89 2578 22570
intro 22571
gen 22572
mp 941 2578 22573
intro 22574
dne 22575
intro 22576
gen 22577
mp 945 22565 22578
intro 22579
imp 219 89
s 22393
+ 22582 1
= 22583 22393
imp 22584 89
all 22585
imp 22586 89
spec 196 938 2578
+ 22393 1
= 22589 22393
imp 22590 89
all 22591
imp 22592 89
+ 1469 51
s 22594
+ 22595 1
= 22596 22594
imp 22597 89
all 22598
imp 22599 89
+ 22594 1
= 22601 5
imp 22602 89
all 22603
imp 22604 89
= 22596 5
imp 22606 89
all 22607
imp 22608 89
imp 22605 22609
imp 22600 22610
+ 1597 51
s 22612
+ 22613 1
= 22614 17
imp 22615 89
all 22616
imp 22617 89
= 22614 5
imp 22619 89
all 22620
imp 22621 89
imp 123 22622
imp 22618 22623
all 22624
s 938
spec 140 22626 2578
spec 22625 938 22627
spec 22611 938 22628
* 506 183
+ 22630 1
= 22631 22393
imp 22632 89
all 22633
imp 22634 89
= 22583 22630
imp 22636 89
all 22637
imp 22638 89
* 506 532
= 22596 22640
imp 22641 89
all 22642
imp 22643 89
+ 22640 1
= 22645 5
imp 22646 89
all 22647
imp 22648 89
imp 22649 22609
imp 22644 22650
* 506 6
spec 22625 22652 22627
spec 22651 938 22653
= 22626 22652
= 22582 1
imp 22656 22609
spec 125 22626 2578
spec 22657 22652 22658
+ 51 18404
= 1 22630
= 22630 1
* 4520 4546
* 4520 14331
= 22664 1
+ 4546 4546
+ 14331 14331
= 22667 1
+ 5 4546
+ 51 22669
+ 17 14331
+ 51 22671
= 22672 246
spec 18426 5 18427
refl 22670
law 22675
subst 22673 22669 18404 22674 22676
spec 14341 4546 14342
subst 22668 22670 22660 22677 22678
+ 15542 15542
* 51 14331
+ 22681 22681
= 22682 1
+ 4546 15542
+ 14331 22681
= 22685 14339
= 22681 1
+ 6875 7781
= 22688 1
+ 51 7781
= 22690 246
refl 15568
law 22692
subst 22691 1657 5 13211 22693
= 22688 18202
refl 15565
law 22696
subst 22695 6875 51 6876 22697
subst 22689 15568 4546 22694 22698
spec 13930 5 13931
subst 22687 15565 4546 22699 22700
refl 22684
law 22702
subst 22686 15542 4546 22701 22703
+ 1 22681
= 22682 22705
refl 22680
law 22707
subst 22706 15542 4546 22701 22708
subst 22683 22684 22666 22704 22709
spec 4545 4546 4552
subst 22665 22680 22666 22710 22711
subst 22665 22666 22660 22679 22712
* 4520 6
* 4520 183
= 22715 4543
refl 22714
law 22717
subst 22716 6 4546 14368 22718
* 1 183
= 22630 22720
refl 22652
law 22722
subst 22721 506 4520 4572 22723
subst 22662 22714 22663 22719 22724
subst 22662 22663 22660 22713 22725
subst 22661 22652 22660 22726 22723
+ 18404 51
+ 51 18317
+ 22729 51
= 22730 1
+ 51 16451
+ 18317 51
+ 51 22733
= 22734 246
= 22733 1
+ 17 14349
= 22737 25
refl 16456
law 22739
subst 22738 14347 4546 14348 22740
spec 18460 51 18461
subst 22736 16456 22669 22741 22742
subst 22736 22669 18404 22674 22743
refl 22732
law 22745
subst 22735 16451 18404 22744 22746
+ 22729 1
+ 51 18458
= 22748 22749
spec 13788 16450 13789
spec 22750 51 22751
subst 22731 22732 22660 22747 22752
s 18404
= 1 22730
+ 18404 0
s 22756
+ 22729 0
s 22758
= 22759 208
add0 18404
law 22761
refl 22757
law 22763
subst 22760 22756 18404 22762 22764
addS 18404 0
law 22766
subst 22731 22757 22754 22765 22767
refl 22728
law 22769
subst 22755 22728 22754 22768 22770
= 22582 208
= 22393 14379
subst 22773 513 16450 18214 22509
subst 22395 16451 18404 22744 22774
refl 22626
law 22776
subst 22772 938 18404 22775 22777
subst 22656 22754 22728 22771 22778
subst 22656 22728 22660 22753 22779
subst 22656 22660 22652 22727 22780
mp 22655 22659 22781
mp 22639 22654 22782
= 22360 22393
imp 22784 89
all 22785
imp 22786 89
= 22631 513
imp 22788 89
all 22789
imp 22790 89
= 22645 6275
imp 22792 89
all 22793
imp 22794 89
= 22397 5
imp 22796 89
all 22797
imp 22798 89
imp 22799 22649
imp 22795 22800
* 506 692
+ 22802 1
= 22803 17
imp 22804 89
all 22805
imp 22806 89
= 22803 5
imp 22808 89
all 22809
imp 22810 89
imp 123 22811
imp 22807 22812
all 22813
spec 140 22652 2578
spec 22814 507 22815
spec 22801 938 22816
= 22645 513
imp 22818 89
all 22819
imp 22820 89
imp 7889 22821
imp 22096 22822
= 22397 513
imp 22824 89
all 22825
imp 22826 89
imp 123 22827
imp 22096 22828
all 22829
= 1656 127
imp 22831 89
all 22832
imp 22833 89
= 22397 163
imp 22835 89
all 22836
imp 22837 89
imp 123 22838
imp 22834 22839
all 22840
all 22841
spec 172 506 2578
spec 22842 506 22843
spec 22830 6 22844
spec 22823 1 22845
spec 107 506 2578
mp 22096 22846 22847
spec 398 1 2578
spec 397 5 22849
mp 22581 22850 2578
mp 201 22848 22851
mp 22791 22817 22852
imp 16469 22799
spec 125 507 2578
spec 22854 938 22855
mp 939 22856 2578
mp 22787 22853 22857
mp 22635 22783 22858
mp 22587 22629 22859
spec 107 938 2578
mp 22593 22860 22861
mp 22587 22588 22862
mp 89 2578 22863
intro 22864
s 6275
+ 22866 1
= 22867 6275
imp 22868 89
all 22869
imp 22870 89
spec 196 513 2578
= 22397 6275
imp 22873 89
all 22874
imp 22875 89
s 1469
+ 22877 1
= 22878 1469
imp 22879 89
all 22880
imp 22881 89
= 22410 5
imp 22883 89
all 22884
imp 22885 89
= 22878 5
imp 22887 89
all 22888
imp 22889 89
imp 22886 22890
imp 22882 22891
s 1597
+ 22893 1
= 22894 17
imp 22895 89
all 22896
imp 22897 89
= 22894 5
imp 22899 89
all 22900
imp 22901 89
imp 123 22902
imp 22898 22903
all 22904
s 513
spec 140 22906 2578
spec 22905 513 22907
spec 22892 513 22908
= 22360 6275
imp 22910 89
all 22911
imp 22912 89
= 22867 513
imp 22914 89
all 22915
imp 22916 89
= 22878 6275
imp 22918 89
all 22919
imp 22920 89
imp 22799 22890
imp 22921 22922
spec 22905 507 22907
spec 22923 513 22924
= 22906 507
= 22866 1
imp 22927 22890
spec 125 22906 2578
spec 22928 507 22929
= 1 513
subst 22931 507 938 2578 16489
subst 22394 938 18404 22775 22509
s 16450
= 1 22733
+ 16450 0
s 22936
+ 18317 0
s 22938
= 22939 208
add0 16450
law 22941
refl 22937
law 22943
subst 22940 22936 16450 22942 22944
addS 16450 0
law 22946
subst 22736 22937 22934 22945 22947
refl 16451
law 22949
subst 22935 16451 22934 22948 22950
= 22866 208
refl 22906
law 22953
subst 22952 513 16450 18214 22954
subst 22927 22934 16451 22951 22955
subst 22927 16451 18404 22744 22956
subst 22927 18404 938 22933 22957
subst 22927 938 507 22932 22958
mp 22926 22930 22959
mp 22917 22925 22960
spec 22830 1 22844
spec 22829 5 22962
mp 22096 22963 22847
mp 219 22964 2578
mp 22913 22961 22965
mp 22871 22909 22966
spec 107 513 2578
mp 22876 22967 22968
mp 22871 22872 22969
mp 89 2578 22970
intro 22971
mp 22581 22865 22972
intro 22973
dne 22974
intro 22975
gen 22976
gen 22977
mp 942 22580 22978
intro 22979
imp 22387 673
spec 675 5 2578
spec 22981 1 22982
mp 671 22983 2578
= 507 17
imp 22985 89
all 22986
imp 22987 89
imp 22532 22988
imp 22988 22532
imp 22990 89
imp 22989 22991
spec 690 5 2578
mp 22990 2578 2578
intro 22994
intro 22995
mp 22992 22993 22996
intro 22997
dne 22998
imp 206 22988
imp 22988 206
imp 23001 89
imp 23000 23002
imp 206 5959
imp 5959 206
imp 23005 89
imp 23004 23006
imp 23007 89
imp 22387 23008
imp 206 1293
imp 1293 206
imp 23011 89
imp 23010 23012
imp 23013 89
imp 913 23014
all 23015
spec 900 5 2578
spec 23016 506 23017
spec 23009 1 23018
mp 671 23019 2578
mp 23000 2578 2578
intro 23021
intro 23022
mp 23003 23020 23023
intro 23024
dne 23025
mp 206 23026 2578
mp 22988 22999 23027
mp 22532 2578 23028
intro 23029
mp 207 22984 23030
intro 23031
gen 23032
intro 23033
mp 932 2578 23034
imp 671 89
all 23036
spec 643 506 20627
= 0 51
imp 250 20658
spec 204 0 2578
spec 23040 51 23041
mp 19000 23042 19161
imp 22387 672
spec 23044 1 2578
mp 671 23045 2578
imp 22387 206
all 23047
imp 22532 23048
imp 23048 22532
imp 23050 89
imp 23049 23051
spec 927 5 2578
mp 23049 2578 2578
intro 23054
intro 23055
mp 23052 23053 23056
intro 23057
dne 23058
mp 22532 23059 2578
spec 23047 1 23060
mp 671 23061 2578
subst 650 1 0 23062 7060
subst 20657 1 51 23046 23063
mp 23039 23043 23064
mp 89 2578 23065
intro 23066
gen 23067
mp 23037 23038 23068
intro 23069
dne 23070
intro 23071
intro 23072
mp 933 23035 23073
intro 23074
gen 23075
mp 937 22980 23076
intro 23077
+ 0 507
= 514 23079
imp 23080 89
all 23081
imp 23082 89
imp 23083 89
all 23084
imp 23085 89
imp 640 206
all 23087
imp 250 23088
imp 20944 23089
spec 919 1 2578
spec 918 0 23091
spec 23090 506 23092
imp 685 23086
spec 364 506 2578
spec 23094 1 23095
mp 685 23096 22129
mp 23086 23093 23097
= 4520 506
spec 653 51 2578
mp 23099 23100 22110
intro 23101
mp 655 23098 23102
intro 23103
mp 923 2578 23104
mp 687 2578 2578
intro 23106
intro 23107
mp 689 22122 23108
intro 23109
dne 23110
imp 23086 685
spec 304 506 2578
spec 23112 1 23113
= 5557 23079
imp 23115 89
all 23116
imp 23117 89
imp 23118 89
all 23119
imp 23120 89
spec 23047 1 2578
mp 671 23122 2578
spec 6045 1 6046
spec 6044 5 23124
imp 22387 18929
imp 913 21015
all 23127
spec 770 5 2578
spec 23128 506 23129
spec 23126 1 23130
mp 671 23131 2578
mp 6043 23125 23132
subst 5699 1 0 23123 23133
mp 23121 2578 23134
intro 23135
gen 23136
mp 23037 23038 23137
intro 23138
dne 23139
mp 23086 23114 23140
mp 685 23111 23141
intro 23142
mp 924 23105 23143
intro 23144
gen 23145
mp 928 23078 23146
intro 23147
imp 575 119
imp 1161 23149
imp 492 23150
all 23151
spec 422 5 2578
spec 23152 1 23153
spec 420 17 23154
= 20970 760
imp 23156 89
all 23157
imp 23158 89
imp 23159 89
all 23160
imp 23161 89
+ 438 336
= 335 23163
imp 23164 89
all 23165
imp 23166 89
imp 23167 89
all 23168
imp 23169 89
+ 438 334
= 23171 337
imp 23172 89
all 23173
imp 23174 89
imp 23175 89
all 23176
imp 23177 89
imp 23178 344
imp 23170 23179
imp 1523 1636
imp 449 23181
all 23182
all 23183
spec 504 5 2578
spec 23184 1 23185
spec 502 127 23186
spec 23180 17 23187
imp 565 7368
= 610 307
imp 23190 89
all 23191
imp 23192 89
imp 23193 89
imp 417 23194
imp 23195 89
imp 571 23196
imp 23197 89
imp 23189 23198
imp 23199 89
= 345 23163
imp 23201 89
all 23202
imp 23203 89
imp 23204 89
all 23205
imp 23206 89
imp 23200 23207
spec 16842 5 16843
spec 23208 1 23209
mp 913 23210 2578
mp 21015 23188 23211
mp 23162 23212 2578
mp 767 23155 23213
mp 910 2578 2578
intro 23215
intro 23216
mp 912 2578 23217
intro 23218
dne 23219
imp 7899 250
imp 11299 23221
spec 16054 183 16055
spec 23222 5 23223
imp 112 530
spec 190 0 2578
spec 23225 17 23226
mp 20656 23227 20663
mp 11295 23224 23228
mp 13393 23229 2578
mp 598 23220 23230
mp 396 2578 2578
intro 23232
intro 23233
mp 908 23231 23234
intro 23235
dne 23236
mp 396 23214 23237
mp 13393 23238 2578
intro 23239
gen 23240
intro 23241
intro 23242
gen 23243
gen 23244
gen 23245
mp 920 23148 23246
intro 23247
= 20961 295
imp 23249 89
all 23250
imp 23251 89
imp 23252 89
all 23253
imp 23254 89
+ 0 336
= 345 23256
imp 23257 89
all 23258
imp 23259 89
imp 23260 89
all 23261
imp 23262 89
imp 23263 283
spec 304 5 2578
spec 23264 17 23265
= 17091 321
imp 23267 89
all 23268
imp 23269 89
imp 23270 89
all 23271
imp 23272 89
imp 492 23273
all 23274
spec 356 5 2578
spec 23275 1 23276
spec 354 17 23277
+ 307 336
= 345 23279
imp 23280 89
all 23281
imp 23282 89
imp 23283 89
all 23284
imp 23285 89
imp 621 23286
spec 16890 5 16891
spec 23287 1 23288
mp 640 23289 2578
mp 767 23278 23290
subst 21001 1 0 2578 23291
mp 23255 23266 23292
intro 23293
mp 893 2578 23294
= 610 0
imp 23296 89
all 23297
imp 23298 89
imp 23299 89
imp 417 23300
imp 23301 89
imp 571 23302
imp 23303 89
imp 1053 23304
imp 23305 89
imp 23306 89
all 23307
imp 885 89
all 23309
imp 23310 89
spec 644 0 2578
spec 23311 5 23312
= 16516 0
imp 23314 89
all 23315
imp 23316 89
imp 23317 89
imp 575 23318
imp 23319 89
imp 1157 23320
imp 23321 89
imp 21258 23322
imp 23323 89
imp 23324 206
spec 887 17 2578
spec 23325 1 23326
mp 23306 23327 2578
= 20987 23256
imp 23329 89
all 23330
imp 23331 89
imp 23332 89
all 23333
imp 23334 89
imp 23335 119
imp 119 23335
imp 23337 89
imp 23336 23338
= 17 142
imp 1151 23340
+ 336 127
= 23342 307
imp 23343 89
all 23344
imp 23345 89
imp 23346 89
imp 2880 23347
imp 23348 89
imp 1157 23349
imp 23350 89
imp 23341 23351
imp 23352 89
+ 438 308
+ 0 311
= 23354 23355
imp 23356 89
all 23357
imp 23358 89
imp 23359 89
all 23360
imp 23361 89
imp 23362 735
imp 735 23362
imp 23364 89
imp 23363 23365
imp 23366 89
imp 23324 23367
imp 23353 23368
imp 799 10352
= 810 438
imp 23371 89
all 23372
imp 23373 89
imp 23374 89
imp 809 23375
imp 23376 89
imp 805 23377
imp 23378 89
imp 23370 23379
imp 23380 89
= 823 0
imp 23382 89
all 23383
imp 23384 89
imp 23385 89
imp 728 23386
imp 23387 89
imp 805 23388
imp 23389 89
imp 19292 23390
imp 23391 89
+ 1914 439
+ 0 441
= 23393 23394
imp 23395 89
all 23396
imp 23397 89
imp 23398 89
all 23399
imp 23400 89
imp 23401 119
imp 119 23401
imp 23403 89
imp 23402 23404
imp 23405 89
imp 23392 23406
imp 23381 23407
all 23408
= 5 438
imp 16799 23410
= 20719 1914
imp 23412 89
all 23413
imp 23414 89
imp 23415 89
imp 2052 23416
imp 23417 89
imp 10197 23418
imp 23419 89
imp 23411 23420
imp 23421 89
imp 16799 627
= 16801 127
imp 23424 89
all 23425
imp 23426 89
imp 23427 89
imp 3009 23428
imp 23429 89
imp 10197 23430
imp 23431 89
imp 23423 23432
imp 23433 89
+ 2059 2377
= 23435 2634
imp 23436 89
all 23437
imp 23438 89
imp 23439 89
all 23440
imp 23441 89
imp 23442 119
imp 119 23442
imp 23444 89
imp 23443 23445
imp 23446 89
imp 23434 23447
imp 23422 23448
all 23449
all 23450
imp 19837 800
= 20752 142
imp 23453 89
all 23454
imp 23455 89
imp 23456 89
imp 2275 23457
imp 23458 89
imp 5188 23459
imp 23460 89
imp 23452 23461
imp 23462 89
imp 19837 627
+ 2379 5
= 23465 127
imp 23466 89
all 23467
imp 23468 89
imp 23469 89
imp 3062 23470
imp 23471 89
imp 5188 23472
imp 23473 89
imp 23464 23474
imp 23475 89
= 3167 2951
imp 23477 89
all 23478
imp 23479 89
imp 23480 89
all 23481
imp 23482 89
imp 23483 119
imp 119 23483
imp 23485 89
imp 23484 23486
imp 23487 89
imp 23476 23488
imp 23463 23489
all 23490
all 23491
all 23492
spec 854 17 2578
spec 23493 127 23494
spec 23451 0 23495
spec 23409 5 23496
spec 23369 1 23497
mp 868 23498 2578
mp 23306 23499 2578
mp 23336 2578 2578
intro 23501
intro 23502
mp 23339 23500 23503
intro 23504
dne 23505
= 17091 23355
imp 23507 89
all 23508
imp 23509 89
imp 23510 89
all 23511
imp 23512 89
imp 427 23513
spec 364 17 2578
spec 23514 127 23515
mp 1228 23516 2578
mp 23335 23506 23517
subst 735 1 0 23328 23518
mp 566 2578 23519
intro 23520
gen 23521
mp 23308 23313 23522
intro 23523
dne 23524
intro 23525
mp 894 23295 23526
intro 23527
intro 23528
gen 23529
gen 23530
gen 23531
mp 901 23248 23532
intro 23533
imp 566 1265
+ 70 0
= 23536 0
imp 23537 89
all 23538
imp 23539 89
imp 23540 89
imp 598 23541
imp 23542 89
imp 598 23543
imp 23544 89
imp 23535 23545
imp 23546 89
= 857 0
imp 23548 89
all 23549
imp 23550 89
imp 23551 89
imp 413 23552
imp 23553 89
imp 571 23554
imp 23555 89
imp 567 23556
imp 23557 89
imp 23306 119
imp 23558 23559
= 1162 0
imp 23561 89
all 23562
imp 23563 89
imp 23564 89
imp 1161 23565
imp 23566 89
imp 1157 23567
imp 23568 89
imp 21270 23569
imp 23570 89
imp 23324 119
imp 23571 23572
all 23573
all 23560
all 23575
spec 873 0 2578
spec 23576 5 23577
spec 23574 1 23578
spec 23560 0 23579
mp 885 23580 2578
intro 20079
mp 23535 2578 23582
mp 598 2578 2578
+ 18247 0
= 23585 0
spec 23538 0 2578
+ 18239 0
= 23588 1
+ 0 0
add0 0
law 23591
= 23588 14384
refl 23585
law 23594
subst 23593 18247 0 18266 23595
subst 23589 23590 0 23592 23596
mp 23586 23587 23597
intro 23598
mp 23540 23584 23599
intro 23600
intro 23601
mp 23544 23583 23602
intro 23603
mp 23547 23581 23604
intro 23605
gen 23606
gen 23607
mp 888 23534 23608
intro 23609
imp 2880 859
imp 23611 89
= 1162 307
imp 23613 89
all 23614
imp 23615 89
imp 23616 89
imp 1161 23617
imp 23618 89
imp 718 23614
imp 23620 89
imp 10889 89
imp 119 23622
+ 334 127
= 23624 307
imp 23625 89
imp 9474 23626
imp 23627 89
= 2583 438
imp 23629 89
all 23630
imp 23631 89
+ 17656 142
= 23633 438
imp 23634 89
imp 23632 23635
imp 23636 89
= 19293 438
imp 23638 89
imp 3009 23639
imp 23640 89
imp 7979 89
imp 37 23642
imp 23643 89
imp 23641 23644
imp 23637 23645
= 2651 1914
imp 23647 89
all 23648
imp 23649 89
+ 7458 307
= 23651 1914
imp 23652 89
imp 23650 23653
imp 23654 89
imp 15986 89
imp 734 23656
imp 23657 89
imp 21526 23658
imp 23655 23659
all 23660
* 1914 142
+ 23662 17
= 23663 2059
imp 23664 89
imp 3426 23665
imp 23666 89
= 142 5
imp 23668 736
imp 23669 89
imp 21541 23670
imp 23667 23671
all 23672
all 23673
spec 21561 5 21577
spec 23674 127 23675
spec 23661 1 23676
spec 23646 17 23677
mp 23628 23678 2578
mp 23621 23679 2578
mp 23623 23680 21586
intro 23681
dne 23682
intro 23683
mp 718 2578 2578
mp 23613 23685 2578
intro 23686
mp 23621 23684 23687
mp 10889 2578 23688
intro 23689
gen 23690
mp 23615 2578 23691
intro 23692
dne 23693
intro 23694
mp 23616 2578 2578
intro 23696
intro 23697
mp 23618 2578 23698
intro 23699
dne 23700
mp 23616 23695 23701
intro 23702
mp 23618 2578 17187
intro 23704
dne 23705
mp 1161 23703 23706
intro 23707
imp 1151 20717
imp 1157 23619
imp 23710 89
imp 23709 23711
mp 23710 2578 2578
intro 23713
intro 23714
mp 23712 2578 23715
intro 23716
dne 23717
mp 1157 23718 21410
mp 23619 23708 23719
intro 23720
mp 2880 2578 2578
mp 858 23722 2578
intro 23723
mp 23612 23721 23724
mp 37 2578 23725
intro 23726
gen 23727
mp 860 2578 23728
intro 23729
dne 23730
intro 23731
mp 861 2578 2578
intro 23733
intro 23734
mp 863 2578 23735
intro 23736
dne 23737
mp 861 23732 23738
intro 23739
mp 863 2578 17129
intro 23741
dne 23742
mp 413 23740 23743
intro 23744
mp 865 2578 2578
intro 23746
intro 23747
mp 867 2578 23748
intro 23749
dne 23750
mp 571 23751 20668
mp 864 23745 23752
mp 119 2578 23753
intro 23754
mp 609 2578 2578
intro 23756
intro 23757
mp 620 2578 23758
intro 23759
dne 23760
mp 565 23761 2578
subst 650 1 127 23762 7060
mp 856 2578 2578
intro 23764
intro 23765
mp 867 2578 23766
intro 23767
dne 23768
mp 565 23769 2578
subst 735 127 1 23763 23770
mp 119 2578 23771
intro 23772
mp 1215 23755 23773
intro 23774
dne 23775
intro 23776
intro 23777
gen 23778
gen 23779
gen 23780
gen 23781
mp 874 23610 23782
intro 23783
imp 3009 735
imp 3329 23785
imp 3152 23786
imp 3062 119
imp 2275 23788
imp 16672 23789
all 23790
spec 422 142 2578
spec 23791 5 23792
spec 23787 1 23793
imp 21176 3152
imp 16712 23795
= 3167 3176
imp 23797 89
all 23798
imp 23799 89
imp 23800 89
all 23801
imp 23802 89
imp 16672 23803
imp 3174 23804
all 23805
spec 16701 5 16702
spec 23806 127 23807
spec 23796 1 23808
mp 1567 23809 16846
imp 16542 21176
imp 17654 23811
= 2698 3176
imp 23813 89
all 23814
imp 23815 89
imp 23816 89
all 23817
imp 23818 89
imp 16672 23819
imp 2706 23820
all 23821
spec 16701 127 16702
spec 23822 17 23823
spec 23812 1 23824
mp 843 23825 2578
mp 1636 23826 17063
mp 21026 23810 23827
mp 1523 23794 23828
= 0 142
imp 23830 89
= 2 307
imp 23832 89
all 23833
imp 23834 89
spec 20660 142 20661
spec 112 142 2578
mp 23835 23836 23837
subst 206 0 142 2578 20079
mp 799 2578 23839
intro 23840
mp 23831 23838 23841
mp 805 16593 23842
mp 816 23843 16597
intro 23844
dne 23845
mp 809 23829 23846
mp 805 16607 23842
mp 829 23848 16611
intro 23849
dne 23850
mp 728 23847 23851
mp 119 2578 23852
intro 23853
mp 822 2578 2578
intro 23855
intro 23856
mp 833 2578 23857
intro 23858
dne 23859
mp 799 23860 2578
subst 650 1 17 23861 7060
+ 307 782
+ 142 48
= 23863 23864
imp 23865 89
all 23866
imp 23867 89
imp 23868 89
all 23869
imp 23870 89
imp 23871 10889
imp 10889 23871
imp 23873 89
imp 23872 23874
+ 438 782
= 23876 784
imp 23877 89
all 23878
imp 23879 89
imp 23880 89
all 23881
imp 23882 89
imp 23883 7979
imp 7979 23883
imp 23885 89
imp 23884 23886
imp 23887 89
spec 797 127 2578
spec 23888 17 23889
mp 23872 2578 2578
intro 23891
intro 23892
mp 23875 23890 23893
intro 23894
dne 23895
= 18773 21144
imp 23897 89
all 23898
imp 23899 89
imp 23900 89
all 23901
imp 23902 89
subst 23903 142 0 2578 2578
mp 23871 23896 23904
subst 7979 17 1 23862 23905
mp 801 2578 2578
intro 23907
intro 23908
mp 820 2578 23909
intro 23910
dne 23911
mp 799 23912 2578
subst 735 127 1 23906 23913
mp 119 2578 23914
intro 23915
mp 19649 23854 23916
intro 23917
dne 23918
intro 23919
mp 844 2578 23920
= 1515 836
imp 23922 89
all 23923
imp 23924 89
imp 23925 89
all 23926
imp 23927 89
imp 3152 21176
imp 2641 23929
spec 23822 5 23823
spec 23930 17 23931
mp 1432 23932 17051
subst 627 5 1 2578 7088
subst 16867 1 5 23934 16894
mp 23928 23933 23935
intro 23936
mp 845 23921 23937
intro 23938
intro 23939
intro 23940
gen 23941
gen 23942
gen 23943
gen 23944
gen 23945
mp 855 23784 23946
intro 23947
+ 142 21435
= 23949 1
= 783 1
= 783 128
refl 784
law 23953
subst 23952 48 0 21445 23954
subst 23951 14354 17 14768 23955
subst 23950 784 17 23956 2578
= 1 23949
= 23949 143
refl 783
law 23960
subst 23959 782 0 21447 23961
subst 23950 12775 127 12779 23962
subst 23958 783 127 23963 23961
subst 7979 783 17 23957 23964
mp 10889 2578 23965
intro 23966
gen 23967
mp 787 2578 23968
intro 23969
dne 23970
mp 37 2578 23971
intro 23972
gen 23973
mp 790 2578 23974
intro 23975
dne 23976
intro 23977
mp 792 2578 23978
+ 142 782
= 23980 784
imp 23981 89
all 23982
imp 23983 89
imp 23984 89
all 23985
imp 23986 89
+ 17 782
= 23988 784
imp 23989 89
all 23990
imp 23991 89
imp 23992 89
all 23993
imp 23994 89
spec 780 0 2578
spec 23995 5 23996
subst 23987 5 1 2578 23997
intro 23998
mp 793 23979 23999
intro 24000
gen 24001
gen 24002
mp 798 23948 24003
intro 24004
+ 5 18239
= 24006 18241
imp 24007 89
all 24008
imp 24009 89
spec 777 0 2578
+ 1 18247
= 24012 24012
spec 24008 0 2578
refl 24012
law 24015
mp 24013 24014 24016
intro 24017
mp 24010 24011 24018
intro 24019
gen 24020
gen 24021
mp 781 24005 24022
intro 24023
imp 1065 89
all 24025
imp 21390 89
all 24027
imp 24028 89
imp 598 24029
imp 24030 89
imp 594 24031
imp 24032 89
imp 24033 89
all 24034
imp 24035 89
spec 606 17 2578
spec 24036 5 24037
= 335 23279
imp 24039 89
all 24040
imp 24041 89
imp 24042 89
all 24043
imp 24044 89
spec 24043 1 2578
+ 127 18239
= 18241 24047
spec 762 0 2578
= 294 1
+ 163 17
= 24051 1
* 127 0
+ 142 24053
= 1 24054
= 24054 1
= 24054 143
mul0 17
law 24058
refl 24047
law 24060
subst 24057 18239 0 24059 24061
subst 24056 12775 127 12779 24062
subst 24055 24047 127 24063 24061
imp 21487 89
imp 1151 7368
= 16516 307
imp 24067 89
all 24068
imp 24069 89
imp 24070 89
imp 575 24071
imp 24072 89
imp 1157 24073
imp 24074 89
imp 24066 24075
imp 24076 89
imp 24077 1055
imp 24065 24078
= 21372 438
imp 24080 89
imp 3009 24081
imp 24082 89
imp 24083 89
all 24084
imp 24085 89
imp 805 24086
imp 24087 89
imp 21371 24088
imp 24089 89
imp 799 10858
= 823 438
imp 24092 89
all 24093
imp 24094 89
imp 24095 89
imp 728 24096
imp 24097 89
imp 805 24098
imp 24099 89
imp 24091 24100
imp 24101 89
imp 24102 730
imp 24090 24103
all 24104
= 577 1914
imp 24106 89
imp 575 24107
imp 24108 89
imp 24109 89
all 24110
imp 24111 89
imp 571 24112
imp 24113 89
imp 567 24114
imp 24115 89
imp 565 10616
= 610 1914
imp 24118 89
all 24119
imp 24120 89
imp 24121 89
imp 417 24122
imp 24123 89
imp 571 24124
imp 24125 89
imp 24117 24126
imp 24127 89
= 551 438
imp 24128 24129
imp 24116 24130
all 24131
all 24132
spec 758 127 2578
spec 24133 17 24134
spec 24105 1 24135
spec 24079 5 24136
mp 1065 24137 2578
mp 868 24138 2578
subst 24052 127 24047 24064 24139
+ 6709 5
= 1 24051
= 24051 42
refl 629
law 24144
subst 24143 70 6709 13862 24145
subst 24142 629 24141 24146 24145
+ 5 6709
spec 11103 6709 11104
= 294 25
refl 18241
law 24151
subst 24150 70 6709 13862 24152
subst 24050 24148 24141 24149 24153
subst 24050 24141 629 24147 24154
subst 24050 629 24047 24140 24155
mp 24048 24049 24156
intro 24157
mp 764 24046 24158
intro 24159
mp 24045 2578 24160
intro 24161
gen 24162
mp 24026 24038 24163
intro 24164
dne 24165
intro 24166
gen 24167
gen 24168
gen 24169
mp 771 24024 24170
intro 24171
= 19272 307
imp 24173 89
imp 728 24174
imp 24175 89
imp 24176 89
all 24177
imp 24178 89
imp 1157 24179
imp 24180 89
imp 19271 24181
imp 24182 89
imp 24077 581
imp 24183 24184
imp 1157 24185
imp 24102 733
imp 24090 24187
imp 805 24188
all 24189
imp 24129 89
imp 417 24191
imp 24192 89
imp 24128 24193
imp 24116 24194
imp 571 24195
all 24196
all 24197
spec 752 127 2578
spec 24198 17 24199
spec 24190 5 24200
spec 24186 1 24201
mp 571 24202 20668
mp 588 24203 2578
mp 621 24204 2578
mp 552 2578 2578
intro 24206
intro 24207
mp 554 24205 24208
intro 24209
dne 24210
mp 552 2578 24211
intro 24212
= 1853 1
spec 3 1 2578
= 1853 13
= 576 1
= 576 6709
subst 24218 17 0 2578 22233
subst 24217 782 0 21447 24219
refl 551
law 24221
subst 24216 69 0 24220 24222
subst 24214 2 1 24215 24223
subst 24214 1 127 23762 24224
mp 552 2578 24225
intro 24226
mp 1215 24213 24227
intro 24228
dne 24229
intro 24230
intro 24231
gen 24232
gen 24233
gen 24234
gen 24235
mp 759 24172 24236
intro 24237
mp 571 21476 2578
= 1853 142
imp 24240 89
imp 1161 24241
imp 24242 89
+ 1385 1
= 24244 438
imp 24245 89
imp 3009 24246
imp 24247 89
imp 1152 89
imp 8186 24249
imp 23641 23670
imp 21505 24251
spec 21532 1 21579
spec 24252 17 24253
mp 21500 24254 2578
mp 23621 24255 2578
mp 1152 2578 2578
intro 24257
intro 24258
mp 24250 24256 24259
intro 24260
dne 24261
subst 24248 5 17 24262 2578
intro 24263
mp 23621 24264 23687
mp 724 2578 24265
intro 24266
gen 24267
mp 23615 2578 24268
intro 24269
dne 24270
intro 24271
mp 23616 24272 23701
intro 24273
mp 1161 24274 23706
intro 24275
mp 1157 23718 2578
mp 23619 24276 24277
intro 24278
mp 578 24279 21617
intro 24280
mp 575 24281 21625
intro 24282
mp 581 24283 2578
mp 24243 2578 24284
intro 24285
gen 24286
mp 583 24239 24287
intro 24288
dne 24289
intro 24290
intro 24291
intro 24292
gen 24293
gen 24294
gen 24295
gen 24296
mp 753 24238 24297
intro 24298
spec 525 142 2578
spec 23222 142 23223
mp 11295 24301 23228
intro 23685
intro 24303
mp 723 2578 24304
intro 24305
dne 24306
mp 718 24302 24307
mp 805 24300 24308
imp 734 89
imp 2642 24310
imp 24311 89
= 693 6
imp 24313 89
all 24314
imp 24315 89
* 208 142
+ 24317 127
= 24318 438
imp 24319 89
imp 24316 24320
imp 24321 89
* 208 17
+ 24323 5
= 24324 438
imp 24325 89
imp 188 24326
imp 24327 89
= 9557 127
imp 24329 89
all 24330
imp 24331 89
imp 9711 15986
imp 9573 24333
spec 229 142 2578
spec 24334 17 24335
= 714 183
imp 24337 89
all 24338
imp 24339 89
+ 13375 17
= 24341 1914
+ 58 142
= 24343 1914
imp 24344 1792
imp 24342 24345
imp 24340 24346
= 693 532
imp 24348 89
all 24349
imp 24350 89
+ 14607 127
= 24352 2059
+ 15131 307
= 24354 2059
imp 24355 219
imp 24353 24356
imp 24351 24357
all 24358
= 2583 692
imp 24360 89
all 24361
imp 24362 89
+ 2416 142
= 24364 2092
= 1957 2092
imp 24366 219
imp 24365 24367
imp 24363 24368
all 24369
all 24370
= 700 3229
= 703 3229
imp 24373 219
imp 24372 24374
imp 698 24375
all 24376
all 24377
all 24378
all 24379
spec 712 438 2578
spec 24380 1 24381
spec 10978 5 24382
spec 24371 127 24383
spec 24359 17 24384
spec 24347 142 24385
mp 188 24386 2578
mp 24325 24387 2578
mp 24319 24388 2578
mp 24332 24336 24389
= 2583 183
imp 24391 89
all 24392
imp 24393 89
+ 11122 142
= 24395 1914
+ 58 17
= 24397 1914
imp 24398 9711
imp 24396 24399
imp 24394 24400
= 2651 532
imp 24402 89
all 24403
imp 24404 89
+ 14607 307
= 24406 2059
+ 15131 127
= 24408 2059
imp 24409 219
imp 24407 24410
imp 24405 24411
all 24412
= 2718 692
imp 24414 89
all 24415
imp 24416 89
+ 2416 438
= 24418 2092
imp 24419 24367
imp 24417 24420
all 24421
all 24422
spec 10978 127 24382
spec 24423 5 24424
spec 24413 142 24425
spec 24401 17 24426
mp 24316 24427 2578
mp 24319 24428 2578
mp 24325 24429 2578
mp 11232 24390 24430
mp 2642 2578 24431
+ 24317 5
= 24318 24433
= 10892 42
imp 24435 2642
spec 10899 5 10900
spec 24436 24317 24437
= 24395 1
= 24341 24397
subst 10858 142 17 24431 10860
refl 24324
law 24442
subst 24440 17 142 24441 24443
= 1 24341
subst 24445 24324 438 2578 24443
subst 9063 24324 24433 24444 24446
subst 24439 438 24433 24447 2578
mp 24434 24438 24448
mp 734 24432 24449
intro 24450
intro 24451
mp 24325 2578 2578
intro 24453
intro 24454
mp 24327 2578 24455
intro 24456
dne 24457
mp 24325 24452 24458
intro 24459
mp 188 2578 2578
intro 24461
intro 24462
mp 24327 2578 24463
intro 24464
dne 24465
mp 188 24460 24466
intro 24467
+ 2322 17
= 24469 1914
imp 24470 89
imp 7889 24471
imp 24472 89
subst 24473 307 208 2578 2578
mp 24328 24468 24474
intro 24475
mp 24319 2578 2578
intro 24477
intro 24478
mp 24321 2578 24479
intro 24480
dne 24481
mp 24319 24476 24482
intro 24483
mp 24316 2578 2578
intro 24485
intro 24486
mp 24321 2578 24487
intro 24488
dne 24489
mp 24316 24484 24490
intro 24491
= 2583 5
imp 24493 89
all 24494
imp 24495 89
+ 7120 142
= 24497 1914
imp 24498 89
imp 24496 24499
imp 24500 89
subst 24501 307 208 2578 2578
mp 24322 24492 24502
mp 24312 2578 24503
intro 24504
gen 24505
mp 19648 24309 24506
intro 24507
dne 24508
intro 24509
intro 24510
gen 24511
gen 24512
gen 24513
gen 24514
gen 24515
gen 24516
mp 746 24299 24517
intro 24518
s 10903
+ 24520 1
= 24521 10903
imp 24522 89
all 24523
imp 24524 89
spec 196 700 2578
+ 10922 1
= 24527 10903
imp 24528 89
all 24529
imp 24530 89
= 24521 10922
imp 24532 89
all 24533
imp 24534 89
+ 8061 307
s 24536
+ 24537 1
* 2154 17
+ 24539 142
= 24538 24540
imp 24541 89
all 24542
imp 24543 89
+ 24540 1
= 24545 5
imp 24546 89
all 24547
imp 24548 89
= 24538 5
imp 24550 89
all 24551
imp 24552 89
imp 24549 24553
imp 24544 24554
* 2717 142
+ 24556 438
s 24557
+ 24558 1
= 24559 17
imp 24560 89
all 24561
imp 24562 89
= 24559 5
imp 24564 89
all 24565
imp 24566 89
imp 123 24567
imp 24563 24568
all 24569
s 700
spec 140 24571 2578
spec 24570 703 24572
spec 24555 700 24573
+ 7695 694
+ 24575 1
= 24576 10922
imp 24577 89
all 24578
imp 24579 89
= 24521 24575
imp 24581 89
all 24582
imp 24583 89
+ 8061 2154
= 24538 24585
imp 24586 89
all 24587
imp 24588 89
+ 24585 1
= 24590 5
imp 24591 89
all 24592
imp 24593 89
imp 24594 24553
imp 24589 24595
+ 699 692
spec 24570 24597 24572
spec 24596 703 24598
+ 7695 692
+ 24600 1
= 24601 24575
imp 24602 89
all 24603
imp 24604 89
= 24521 24600
imp 24606 89
all 24607
imp 24608 89
+ 8061 694
= 24538 24610
imp 24611 89
all 24612
imp 24613 89
+ 24610 1
= 24615 5
imp 24616 89
all 24617
imp 24618 89
imp 24619 24553
imp 24614 24620
+ 699 532
spec 24570 24622 24572
spec 24621 24597 24623
= 24571 24622
= 24520 1
imp 24626 24553
spec 125 24571 2578
spec 24627 24622 24628
= 1 24600
addS 699 127
law 24631
refl 24622
law 24633
subst 24630 24622 24571 24632 24634
mp 24625 24629 24635
mp 24609 24624 24636
+ 7695 1
= 24638 7695
imp 24639 89
all 24640
imp 24641 89
+ 8061 1
= 24643 8061
imp 24644 89
all 24645
imp 24646 89
+ 8061 5
= 24615 24648
imp 24649 89
all 24650
imp 24651 89
imp 24496 24652
imp 24647 24653
+ 24556 1
= 24655 24556
imp 24656 89
all 24657
imp 24658 89
+ 24556 17
+ 24660 1
+ 24556 5
= 24661 24662
imp 24663 89
all 24664
imp 24665 89
imp 123 24666
imp 24659 24667
all 24668
+ 9136 1
= 24670 127
imp 24671 89
all 24672
imp 24673 89
+ 9136 17
+ 24675 1
= 24676 150
imp 24677 89
all 24678
imp 24679 89
imp 123 24680
imp 24674 24681
all 24682
all 24683
spec 159 699 2578
spec 24684 699 24685
spec 24669 532 24686
spec 24654 692 24687
spec 107 699 2578
mp 24642 24688 24689
mp 698 24690 2578
mp 24605 24637 24691
mp 24584 24599 24692
+ 2295 1
= 24694 10922
imp 24695 89
all 24696
imp 24697 89
= 24576 2295
imp 24699 89
all 24700
imp 24701 89
= 24590 24539
imp 24703 89
all 24704
imp 24705 89
+ 24539 1
= 24707 5
imp 24708 89
all 24709
imp 24710 89
imp 24711 24594
imp 24706 24712
+ 24556 2717
+ 24714 1
= 24715 17
imp 24716 89
all 24717
imp 24718 89
= 24715 5
imp 24720 89
all 24721
imp 24722 89
imp 123 24723
imp 24719 24724
all 24725
spec 140 24597 2578
spec 24726 702 24727
spec 24713 703 24728
* 694 183
+ 24730 1
= 24731 2295
imp 24732 89
all 24733
imp 24734 89
= 24576 24730
imp 24736 89
all 24737
imp 24738 89
* 2154 532
= 24590 24740
imp 24741 89
all 24742
imp 24743 89
+ 24740 1
= 24745 5
imp 24746 89
all 24747
imp 24748 89
imp 24749 24594
imp 24744 24750
* 692 6
spec 24726 24752 24727
spec 24751 702 24753
= 24597 24752
= 24575 1
imp 24756 24594
spec 125 24597 2578
spec 24757 24752 24758
= 1 24730
mulS 692 5
law 24761
refl 24752
law 24763
subst 24760 24752 24597 24762 24764
mp 24755 24759 24765
mp 24739 24754 24766
= 24745 3946
imp 24768 89
all 24769
imp 24770 89
imp 7889 24771
imp 8060 24772
= 2718 2717
imp 24774 89
all 24775
imp 24776 89
* 2717 17
+ 24778 1
= 24779 4199
imp 24780 89
all 24781
imp 24782 89
imp 123 24783
imp 24777 24784
all 24785
= 5982 127
imp 24787 89
all 24788
imp 24789 89
* 5981 17
+ 24791 1
= 24792 163
imp 24793 89
all 24794
imp 24795 89
imp 123 24796
imp 24790 24797
all 24798
all 24799
spec 172 692 2578
spec 24800 692 24801
spec 24786 6 24802
spec 24773 1 24803
mp 8056 24804 8094
mp 201 24805 2578
mp 24735 24767 24806
mp 24702 24729 24807
= 703 703
spec 24696 17 2578
mp 24809 24810 11036
intro 24811
mp 24698 24808 24812
mp 24580 24693 24813
mp 24535 24574 24814
= 703 700
= 10922 1
imp 24817 24549
spec 125 703 2578
spec 24818 700 24819
= 1 10903
refl 700
law 24822
subst 24821 700 307 2578 24823
subst 24817 307 700 24824 2578
mp 24816 24820 24825
mp 24531 24815 24826
mp 24525 24526 24827
intro 24828
mp 201 24829 22851
intro 24830
dne 24831
intro 24832
intro 24833
intro 24834
gen 24835
gen 24836
gen 24837
gen 24838
gen 24839
gen 24840
mp 713 24519 24841
intro 24842
spec 22986 1 2578
subst 627 5 677 2578 7088
subst 16469 677 5 24845 16491
mp 682 24844 24846
intro 24847
mp 22988 2578 24848
intro 24849
gen 24850
mp 680 2578 24851
intro 24852
dne 24853
intro 24854
mp 686 2578 24855
spec 22530 1 2578
subst 22931 507 5 2578 16489
subst 735 507 677 16491 24858
mp 678 24857 24859
intro 24860
mp 22532 2578 24861
intro 24862
gen 24863
mp 684 2578 24864
intro 24865
dne 24866
intro 24867
mp 687 24856 24868
intro 24869
gen 24870
mp 691 24843 24871
intro 24872
= 8 51
imp 24874 89
all 24875
imp 24876 89
spec 229 1 2578
spec 228 51 24878
spec 646 51 13621
mp 668 2578 2578
intro 24881
intro 24882
mp 670 2578 24883
intro 24884
dne 24885
spec 530 51 2578
mp 655 24886 24887
mp 659 2578 2578
intro 24889
intro 24890
mp 666 24888 24891
intro 24892
dne 24893
mp 659 24880 24894
mp 24877 24879 24895
spec 20660 1 20661
mp 112 24897 13401
subst 206 0 1 2578 20079
mp 206 2578 24899
intro 24900
mp 20658 24898 24901
mp 250 24896 24902
intro 24903
intro 24904
gen 24905
gen 24906
mp 676 24873 24907
intro 24908
+ 14349 1
= 24910 14347
imp 24911 89
all 24912
imp 24913 89
= 12489 18
imp 24915 89
all 24916
imp 24917 89
imp 24918 11238
all 24919
spec 181 5 2578
spec 24920 1 24921
spec 179 51 24922
= 184 14347
imp 24924 89
all 24925
imp 24926 89
= 24910 183
imp 24928 89
all 24929
imp 24930 89
+ 12771 1
= 24932 532
imp 24933 89
all 24934
imp 24935 89
= 24932 5
imp 24937 89
all 24938
imp 24939 89
imp 7889 24940
imp 24936 24941
+ 11947 1
= 24943 17
imp 24944 89
all 24945
imp 24946 89
= 24943 5
imp 24948 89
all 24949
imp 24950 89
imp 123 24951
imp 24947 24952
all 24953
spec 140 14347 2578
spec 24954 6 24955
spec 24942 14379 24956
= 14347 6
imp 14351 24940
spec 125 14347 2578
spec 24959 6 24960
refl 6
law 24962
subst 16124 6 4546 14368 24963
subst 14351 4546 6 24964 14348
mp 24958 24961 24965
mp 24931 24957 24966
= 7 14347
imp 24968 89
all 24969
imp 24970 89
imp 201 7889
imp 24340 24972
spec 7902 208 7903
spec 24973 14379 24974
mp 188 24975 2578
= 208 14379
imp 14378 201
spec 125 208 2578
spec 24978 14379 24979
subst 14382 14379 246 14381 14396
subst 14378 246 14379 24981 14398
mp 24977 24980 24982
mp 24971 24976 24983
mp 24927 24967 24984
mp 24914 24923 24985
intro 24986
gen 24987
gen 24988
mp 648 24909 24989
intro 24990
= 551 142
imp 24992 89
imp 417 24993
imp 24994 89
imp 24995 89
all 24996
imp 24997 89
imp 24998 89
all 24999
imp 25000 89
imp 250 25001
spec 563 5 2578
spec 25002 1 25003
mp 250 25004 24902
imp 621 89
all 25006
imp 25007 89
imp 24077 89
all 25009
imp 25010 89
spec 25009 1 2578
imp 581 24077
imp 733 24102
all 25014
imp 24193 24128
all 25016
all 25017
spec 625 127 2578
spec 25018 17 25019
spec 25015 5 25020
spec 25013 1 25021
mp 555 25022 2578
mp 621 25012 25023
intro 25024
mp 25011 2578 25025
intro 25026
gen 25027
mp 557 2578 25028
intro 25029
dne 25030
mp 25008 2578 25031
intro 25032
gen 25033
mp 560 25005 25034
intro 25035
dne 25036
mp 643 2578 25037
intro 25038
= 5 5
imp 206 25040
+ 59 17
= 25042 17
imp 25043 89
all 25044
imp 25045 89
imp 25046 89
imp 201 25047
imp 25048 89
imp 250 25049
imp 25050 89
imp 25041 25051
imp 25052 89
spec 641 5 2578
intro 7088
mp 25041 2578 25055
spec 23040 1 23041
mp 250 25057 2578
mp 20657 25058 22321
intro 25059
dne 25060
intro 25061
mp 25050 25056 25062
intro 25063
mp 25053 25054 25064
intro 25065
mp 643 2578 25066
intro 25067
mp 207 25039 25068
intro 25069
dne 25070
gen 25071
gen 25072
mp 645 24991 25073
intro 25074
spec 23040 17 23041
imp 201 250
imp 16117 25077
spec 16054 208 16055
spec 25078 17 25079
spec 23225 1 23226
mp 112 25081 13401
mp 530 25080 25082
mp 554 2578 20672
intro 25084
dne 25085
mp 417 25083 25086
mp 571 25076 25087
subst 608 17 0 2578 7357
mp 20651 25088 25089
intro 25090
dne 25091
intro 25092
mp 609 2578 25093
mp 417 2578 25086
spec 612 5 2578
mp 554 2578 24208
intro 25097
dne 25098
mp 552 25096 25099
intro 25100
mp 614 25095 25101
intro 25102
intro 25103
mp 618 25094 25104
intro 25105
intro 25106
gen 25107
gen 25108
gen 25109
gen 25110
mp 626 25075 25111
intro 25112
imp 24026 89
imp 733 89
all 25115
imp 25116 89
imp 1157 25117
imp 25118 89
imp 21258 25119
imp 25120 89
imp 25121 89
all 25122
imp 25123 89
spec 25122 5 2578
imp 581 24183
imp 733 24090
all 25127
imp 24193 24116
all 25129
all 25130
spec 592 127 2578
spec 25131 17 25132
spec 25128 5 25133
spec 25126 1 25134
mp 555 25135 2578
mp 588 25125 25136
intro 25137
mp 25124 2578 25138
intro 25139
gen 25140
mp 557 2578 25141
intro 25142
dne 25143
mp 25114 2578 25144
intro 25145
gen 25146
mp 560 25005 25147
intro 25148
dne 25149
mp 605 2578 25150
intro 25151
imp 206 1265
+ 18247 1
= 25154 17
imp 25155 89
imp 396 25156
imp 25157 89
imp 25158 89
all 25159
imp 25160 89
imp 250 25161
imp 25162 89
imp 25153 25163
imp 25164 89
spec 603 0 2578
mp 25153 2578 23582
mp 25162 25167 25062
intro 25168
mp 25165 25166 25169
intro 25170
mp 605 2578 25171
intro 25172
mp 207 25152 25173
intro 25174
dne 25175
gen 25176
gen 25177
mp 607 25113 25178
intro 25179
mp 567 2578 25093
spec 582 1 2578
mp 555 25182 2578
intro 25183
intro 25184
mp 585 25181 25185
intro 25186
intro 25187
gen 25188
gen 25189
gen 25190
gen 25191
mp 593 25180 25192
intro 25193
imp 1061 89
all 25195
imp 25196 89
imp 24029 89
all 25198
imp 25199 89
= 7 183
imp 25201 89
all 25202
imp 25203 89
+ 15131 5
= 25205 142
imp 25206 89
all 25207
imp 25208 89
imp 25209 89
imp 25204 25210
imp 25211 89
imp 25212 89
all 25213
spec 549 1 2578
spec 548 17 25215
+ 2416 1
= 25217 307
imp 25218 89
imp 13419 25219
imp 25220 89
imp 25221 89
all 25222
imp 25223 89
imp 25224 89
all 25225
imp 25226 89
+ 699 1
= 25228 438
imp 25229 89
imp 13502 25230
imp 25231 89
imp 25232 89
all 25233
imp 25234 89
imp 25235 89
all 25236
imp 25237 89
spec 25236 1 2578
imp 1956 25207
imp 25240 89
spec 25222 5 2578
mp 25206 11080 2578
intro 25243
mp 25241 25242 25244
intro 25245
mp 25224 25239 25246
intro 25247
mp 25238 2578 25248
intro 25249
gen 25250
mp 25208 2578 25251
intro 25252
dne 25253
intro 25254
mp 25209 2578 2578
intro 25256
intro 25257
mp 25211 2578 25258
intro 25259
dne 25260
mp 25209 25255 25261
intro 25262
mp 25204 2578 2578
intro 25264
intro 25265
mp 25211 2578 25266
intro 25267
dne 25268
mp 25204 25263 25269
intro 25270
mp 25212 25271 2578
mp 25227 2578 25272
intro 25273
gen 25274
mp 25214 25216 25275
intro 25276
dne 25277
subst 25200 208 5 15148 25278
mp 25197 2578 25279
intro 25280
gen 25281
mp 211 15130 25282
intro 25283
dne 25284
intro 25285
gen 25286
gen 25287
mp 564 25194 25288
intro 25289
= 538 183
imp 25291 89
all 25292
imp 25293 89
imp 25294 89
imp 536 25295
imp 25296 89
imp 25297 89
all 25298
imp 25299 89
imp 548 25300
all 25301
= 25205 0
imp 25303 89
all 25304
imp 25305 89
imp 25306 89
imp 25204 25307
imp 25308 89
imp 25309 89
all 25310
imp 25311 89
ind 548
+ 58 0
= 25314 0
imp 25315 89
all 25316
imp 25317 89
imp 25318 89
imp 530 25319
imp 25320 89
spec 25310 0 2578
* 208 0
+ 25323 0
= 25324 0
spec 25316 0 2578
* 6 0
+ 25327 0
= 25328 1
mul0 208
law 25330
add0 25323
law 25332
subst 25329 25323 0 25331 25333
mp 25325 25326 25334
intro 25335
mp 25318 16050 25336
intro 25337
mp 25321 25322 25338
intro 25339
mp 25312 25313 25340
+ 702 5
= 25342 532
imp 25343 89
all 25344
imp 25345 89
imp 25346 89
imp 13419 25347
imp 25348 89
imp 25349 89
all 25350
imp 25351 89
mp 542 2578 2578
intro 25353
intro 25354
mp 544 2578 25355
intro 25356
dne 25357
+ 10906 5
= 25359 692
imp 25360 89
all 25361
imp 25362 89
imp 25363 89
imp 13502 25364
imp 25365 89
imp 25366 89
all 25367
imp 25368 89
= 6 532
imp 25370 89
= 8669 692
imp 25372 89
all 25373
imp 25374 89
+ 702 183
= 25376 532
imp 25377 89
all 25378
imp 25379 89
imp 25380 89
imp 25375 25381
imp 25382 89
spec 25367 6 2578
imp 14346 89
= 8674 5
imp 25386 89
all 25387
imp 25388 89
imp 25385 25389
imp 7889 25390
spec 225 6 2578
spec 25391 532 25392
mp 10030 25393 2578
mp 25371 25394 2578
mp 25375 2578 25395
+ 537 6
= 25397 183
spec 25378 1 2578
+ 699 183
= 25400 1
s 538
s 10890
= 25403 208
refl 25402
law 25405
subst 25404 538 17 2578 25406
addS 537 5
law 25408
subst 25401 25402 183 25407 25409
mp 25398 25399 25410
intro 25411
mp 25380 25396 25412
intro 25413
mp 25383 25384 25414
intro 25415
mp 25369 2578 25416
intro 25417
+ 702 0
= 25419 532
imp 25420 89
all 25421
imp 25422 89
imp 25423 89
imp 11299 25424
imp 25425 89
spec 25367 0 2578
spec 530 127 2578
mp 11299 2578 25428
* 532 208
+ 25430 0
= 25431 183
spec 25421 208 2578
+ 24752 0
= 25434 1
+ 537 532
= 24597 1
+ 64 1
+ 64 183
= 25438 25439
= 1 692
subst 16124 6 532 2578 24963
refl 532
law 25443
subst 25441 532 6 25442 25444
+ 58 6
refl 25446
law 25447
subst 25440 6 532 25445 25448
subst 25437 25397 183 25410 25449
mulS 532 1
law 25451
add0 25430
law 25453
subst 25435 25430 25436 25452 25454
subst 25435 25436 183 25450 25455
mp 25432 25433 25456
intro 25457
mp 25423 25429 25458
intro 25459
mp 25426 25427 25460
intro 25461
mp 25369 2578 25462
intro 25463
mp 25371 25418 25464
intro 25465
dne 25466
mp 25369 2578 25467
intro 25468
gen 25469
mp 541 25358 25470
intro 25471
dne 25472
intro 25473
mp 544 2578 11064
intro 25475
dne 25476
mp 536 25474 25477
mp 25352 2578 25478
intro 25479
gen 25480
mp 547 2578 25481
intro 25482
dne 25483
intro 25484
gen 25485
mp 25302 25341 25486
gen 25487
mp 550 25290 25488
intro 25489
gen 25082
mp 531 25490 25491
intro 25492
spec 213 1 2578
mp 207 25494 25060
intro 25495
gen 25496
mp 526 25493 25497
intro 25498
+ 17 18303
= 25500 515
imp 25501 89
all 25502
imp 25503 89
spec 5673 0 2578
+ 5 18303
= 25506 515
spec 25502 1 2578
= 18507 5661
+ 938 18303
= 25510 1
= 1 5661
subst 25512 515 16446 16500 16499
+ 16446 0
add0 16446
law 25515
+ 16446 18303
+ 18404 18303
+ 18404 1
= 25518 25519
refl 25517
law 25521
subst 25520 18303 0 18503 25522
= 25510 18507
+ 508 18303
refl 25525
law 25526
subst 25524 508 16446 16495 25527
subst 25511 25517 25514 25523 25528
subst 25511 25514 16446 25516 25529
subst 25511 16446 515 25513 25530
subst 25509 508 5 16445 25531
mp 25507 25508 25532
intro 25533
mp 25504 25505 25534
intro 25535
mp 5675 2578 25536
intro 25537
gen 25538
mp 511 2578 25539
intro 25540
dne 25541
intro 25542
gen 25543
mp 524 25499 25544
intro 25545
= 2698 2529
imp 25547 89
all 25548
imp 25549 89
imp 25550 89
all 25551
imp 25552 89
+ 438 2770
= 2769 25554
imp 25555 89
all 25556
imp 25557 89
imp 25558 89
all 25559
imp 25560 89
* 2059 148
+ 1914 25562
= 25563 2529
imp 25564 89
all 25565
imp 25566 89
spec 25559 150 2578
* 1914 150
+ 438 25569
* 1914 25
+ 142 25571
= 25570 25572
spec 25565 25 2578
= 25563 1
+ 438 19254
+ 25576 2377
+ 1914 2727
+ 25578 19748
= 25579 1
+ 307 16733
+ 25581 2377
+ 438 19676
+ 25583 19748
= 25584 1
+ 16535 16733
+ 438 19748
+ 25587 19676
= 25588 1
+ 2634 16733
+ 3167 19676
= 25591 1
+ 11692 142
+ 7199 25593
* 2059 150
+ 307 25595
= 1 25596
= 25596 1
+ 7199 11692
+ 142 25599
+ 2276 7359
+ 307 25601
= 25602 1
+ 142 11692
+ 7199 25604
+ 307 7359
+ 2276 25606
+ 2276 1
= 25607 25608
spec 11948 11692 11949
refl 25605
law 25611
subst 25609 25604 25593 25610 25612
+ 307 25608
+ 2276 9557
= 25614 25615
+ 438 8
+ 5 9569
= 25617 25618
all 25619
spec 34 142 2578
spec 25620 7199 25621
spec 25616 11692 25622
subst 25603 25605 25594 25613 25623
= 25596 9557
= 25595 1
* 1914 42
* 2059 400
= 25628 1
+ 2379 16733
+ 2526 19676
= 25631 1
+ 7199 16733
+ 2276 19676
= 25634 25608
refl 25633
law 25636
subst 25635 16733 11692 19704 25637
+ 1 19676
= 25631 25639
spec 19692 1 19693
refl 25630
law 25642
subst 25640 2379 7199 25641 25643
subst 25632 25633 25599 25638 25644
* 2059 8
+ 2526 2528
= 25646 25647
* 2092 8
+ 2768 2770
= 25649 25650
all 25651
spec 74 1914 2578
spec 25652 1 25653
spec 25648 17 25654
subst 25629 25630 25599 25645 25655
= 25595 2528
spec 9828 1 9829
refl 25571
law 25659
subst 25657 25 42 25658 25660
subst 25626 25627 25599 25656 25661
refl 25572
law 25663
subst 25625 25571 25599 25662 25664
subst 25598 25600 25594 25624 25665
subst 25597 25572 25594 25666 25664
+ 7199 142
+ 25668 11692
+ 2276 307
+ 25670 7359
= 25671 1
+ 25670 1
= 25673 25615
+ 19597 5
+ 25675 1
+ 19597 8
= 25676 25677
all 25678
spec 23 7199 2578
spec 25679 142 25680
spec 25674 11692 25681
subst 25672 25605 25594 25613 25682
+ 25668 16733
+ 25670 19676
= 25685 25673
refl 25684
law 25687
subst 25686 16733 11692 19704 25688
= 25591 25639
= 3167 1
+ 142 7199
spec 11948 7199 11949
= 3167 9557
refl 2634
law 25695
subst 25694 2379 7199 25641 25696
subst 25691 25692 25668 25693 25697
refl 25590
law 25699
subst 25690 2634 25668 25698 25700
subst 25592 25684 25669 25689 25701
subst 25592 25669 25594 25683 25702
subst 25592 25594 25572 25667 25703
= 25588 25639
refl 25586
law 25706
subst 25705 16535 2634 2578 25707
subst 25589 25590 25572 25704 25708
+ 11692 307
+ 2123 25710
= 1 25588
+ 2123 307
+ 25713 11692
+ 19571 438
+ 25715 7359
= 25716 1
+ 307 11692
+ 2123 25718
+ 438 7359
+ 19571 25720
+ 19571 1
= 25721 25722
spec 11885 11692 11886
refl 25719
law 25725
subst 25723 25718 25710 25724 25726
+ 25715 1
+ 19571 9569
= 25728 25729
+ 6088 5
+ 25731 1
+ 6088 8
= 25732 25733
all 25734
spec 23 2123 2578
spec 25735 307 25736
spec 25730 11692 25737
subst 25717 25719 25711 25727 25738
+ 25713 16733
+ 25715 19676
= 25741 25728
refl 25740
law 25743
subst 25742 16733 11692 19704 25744
= 25587 1
+ 307 2123
spec 11885 2123 11886
= 25587 9569
refl 16535
law 25750
subst 25749 2377 2123 19751 25751
subst 25746 25747 25713 25748 25752
subst 25705 16535 25713 25753 25707
subst 25589 25740 25714 25745 25754
subst 25589 25714 25711 25739 25755
subst 25712 25586 25711 25756 25707
+ 25710 2123
+ 7359 438
+ 25759 19571
= 25760 1
+ 11692 25713
+ 7359 25722
+ 7359 1
+ 19571 25764
= 25763 25765
+ 7404 8
+ 7404 1
+ 5 25768
= 25767 25769
all 25770
spec 34 11692 2578
spec 25771 2123 25772
spec 25766 307 25773
+ 11692 25747
+ 438 19571
+ 7359 25776
= 25777 25764
refl 25775
law 25779
subst 25778 25747 25713 25748 25780
+ 25759 1
+ 7359 9569
= 25782 25783
+ 7404 5
+ 25785 1
= 25786 25767
all 25787
spec 23 11692 2578
spec 25788 307 25789
spec 25784 2123 25790
subst 25761 25775 25762 25781 25791
subst 25761 25762 25711 25774 25792
+ 25710 2377
+ 25759 19748
= 25795 25782
refl 25794
law 25797
subst 25796 2377 2123 19751 25798
+ 1 19748
= 25584 25800
= 25583 1
= 25583 9569
refl 25581
law 25804
subst 25803 16733 11692 19704 25805
subst 25802 25718 25710 25724 25806
refl 25582
law 25808
subst 25801 25581 25710 25807 25809
subst 25585 25794 25758 25799 25810
subst 25585 25758 25711 25793 25811
subst 25585 25711 25586 25757 25812
subst 25585 25586 25572 25709 25813
= 25579 25800
refl 25577
law 25816
subst 25815 25576 25581 2578 25817
subst 25580 25582 25572 25814 25818
+ 8342 438
+ 2123 25820
= 1 25579
+ 25820 2123
* 142 2059
+ 25824 1914
+ 25825 19571
= 25826 1
+ 2123 438
+ 8342 25828
+ 25824 25722
+ 25824 1
+ 19571 25831
= 25830 25832
* 307 2092
+ 25834 8
+ 25834 1
+ 5 25836
= 25835 25837
all 25838
spec 34 8342 2578
spec 25839 2123 25840
spec 25833 438 25841
+ 438 2123
+ 8342 25843
+ 1914 19571
+ 25824 25845
= 25846 25831
+ 1 1914
= 7876 25848
spec 15 438 2578
spec 25849 2123 25850
refl 25844
law 25852
subst 25847 25843 25828 25851 25853
+ 25825 1
+ 25824 7876
= 25855 25856
+ 25834 5
+ 25858 1
= 25859 25835
all 25860
spec 23 8342 2578
spec 25861 438 25862
spec 25857 2123 25863
subst 25827 25844 25829 25854 25864
subst 25827 25829 25821 25842 25865
+ 25820 2377
+ 25825 19748
= 25868 25855
refl 25867
law 25870
subst 25869 2377 2123 19751 25871
= 25578 1
+ 438 8342
spec 25849 8342 25850
= 25578 7876
spec 19692 127 19693
refl 25576
law 25878
subst 25876 19254 8342 25877 25879
subst 25873 25874 25820 25875 25880
subst 25815 25576 25820 25881 25817
subst 25580 25867 25823 25872 25882
subst 25580 25823 25821 25866 25883
subst 25822 25577 25821 25884 25817
+ 2123 8342
+ 438 25886
+ 19571 25824
+ 1914 25888
= 25889 1
+ 2123 25874
+ 1914 25824
+ 19571 25892
= 25893 25722
refl 25891
law 25895
subst 25894 25874 25820 25875 25896
+ 1914 25722
+ 19571 7876
= 25898 25899
+ 2059 8
+ 5 7881
= 25901 25902
all 25903
spec 34 438 2578
spec 25904 2123 25905
spec 25900 8342 25906
subst 25890 25891 25821 25897 25907
= 25563 7876
= 25562 1
* 1914 400
* 2059 306
= 25912 1
+ 2377 19254
+ 19748 2727
= 25915 1
+ 2123 19254
+ 19571 2727
= 25918 25722
refl 25917
law 25920
subst 25919 19254 8342 25877 25921
+ 1 2727
= 25915 25923
refl 25914
law 25925
subst 25924 2377 2123 19751 25926
subst 25916 25917 25886 25922 25927
* 2059 25
+ 19748 2528
= 25929 25930
spec 25652 5 25653
spec 25931 127 25932
subst 25913 25914 25886 25928 25933
= 25562 2528
spec 12171 5 12172
refl 25569
law 25937
subst 25935 150 400 25936 25938
subst 25910 25911 25886 25934 25939
refl 25570
law 25941
subst 25909 25569 25886 25940 25942
subst 25575 25887 25821 25908 25943
subst 25575 25821 25577 25885 25944
subst 25575 25577 25572 25819 25945
mp 25573 25574 25946
intro 25947
mp 25567 25568 25948
intro 25949
mp 25561 2578 25950
intro 25951
gen 25952
mp 21813 2578 25953
intro 25954
dne 25955
mp 25553 2578 25956
intro 25957
gen 25958
mp 21816 2578 25959
intro 25960
dne 25961
mp 2641 2578 25962
intro 25963
gen 25964
mp 324 2578 25965
intro 25966
dne 25967
mp 1432 2578 25968
intro 25969
gen 25970
mp 327 2578 25971
intro 25972
dne 25973
intro 25974
intro 25975
gen 25976
gen 25977
gen 25978
gen 25979
mp 505 25546 25980
intro 25981
imp 132 89
imp 20984 767
spec 355 5 21017
spec 25984 17 25985
imp 16081 1792
spec 221 17 2578
spec 25987 5 25988
mp 25983 25989 2578
imp 20969 261
imp 261 20969
imp 25992 89
imp 25991 25993
= 20987 23163
imp 25995 89
all 25996
imp 25997 89
imp 25998 89
all 25999
imp 26000 89
imp 26001 283
imp 283 26001
imp 26003 89
imp 26002 26004
imp 26005 89
imp 14314 26006
= 23354 321
imp 26008 89
all 26009
imp 26010 89
imp 26011 89
all 26012
imp 26013 89
imp 26014 427
imp 427 26014
imp 26016 89
imp 26015 26017
imp 26018 89
imp 2002 26019
all 26020
imp 449 453
imp 453 449
imp 26023 89
imp 26022 26024
imp 26025 89
imp 120 26026
all 26027
all 26028
spec 436 5 2578
spec 26029 17 26030
spec 26021 127 26031
spec 26007 1 26032
mp 1188 26033 2578
mp 25992 2578 2578
intro 26035
intro 26036
mp 25994 26034 26037
intro 26038
dne 26039
imp 457 283
imp 17272 26041
all 26042
imp 26043 89
imp 19239 26044
imp 26045 89
imp 26046 89
imp 19310 26047
mp 26046 2578 2578
intro 26049
intro 26050
mp 26048 2578 26051
intro 26052
dne 26053
mp 26043 2578 2578
intro 26055
intro 26056
mp 26045 26054 26057
intro 26058
dne 26059
spec 26042 1 26060
= 3145 16860
imp 26062 89
all 26063
imp 26064 89
imp 26065 89
all 26066
imp 26067 89
imp 26068 457
imp 457 26068
imp 26070 89
imp 26069 26071
= 3167 17199
imp 26073 89
all 26074
imp 26075 89
imp 26076 89
all 26077
imp 26078 89
imp 26079 17272
imp 17272 26079
imp 26081 89
imp 26080 26082
imp 26083 89
imp 14314 26084
= 16745 2771
imp 26086 89
all 26087
imp 26088 89
imp 26089 89
all 26090
imp 26091 89
imp 26092 17304
imp 17304 26092
imp 26094 89
imp 26093 26095
imp 26096 89
imp 2002 26097
all 26098
imp 7395 17329
imp 17329 7395
imp 26101 89
imp 26100 26102
imp 26103 89
imp 120 26104
all 26105
all 26106
spec 436 307 2578
spec 26107 17 26108
spec 26099 127 26109
spec 26085 1 26110
mp 1188 26111 2578
mp 26069 2578 2578
intro 26113
intro 26114
mp 26072 26112 26115
intro 26116
dne 26117
imp 16565 17206
= 3025 2771
imp 26120 89
all 26121
imp 26122 89
imp 26123 89
all 26124
imp 26125 89
imp 7388 26126
all 26127
spec 356 307 2578
spec 26128 127 26129
spec 26119 17 26130
mp 21817 26131 2578
mp 26068 26118 26132
mp 457 26061 26133
imp 20866 453
imp 453 20866
imp 26136 89
imp 26135 26137
= 16535 2913
imp 26139 89
all 26140
imp 26141 89
imp 26142 89
all 26143
imp 26144 89
imp 26145 457
imp 457 26145
imp 26147 89
imp 26146 26148
imp 26149 89
imp 14314 26150
= 16558 2699
imp 26152 89
all 26153
imp 26154 89
imp 26155 89
all 26156
imp 26157 89
imp 26158 17272
imp 17272 26158
imp 26160 89
imp 26159 26161
imp 26162 89
imp 2002 26163
all 26164
imp 16690 17304
imp 17304 16690
imp 26167 89
imp 26166 26168
imp 26169 89
imp 120 26170
all 26171
all 26172
spec 436 142 2578
spec 26173 17 26174
spec 26165 127 26175
spec 26151 1 26176
mp 1188 26177 2578
mp 26135 2578 2578
intro 26179
intro 26180
mp 26138 26178 26181
intro 26182
dne 26183
mp 20866 26184 21180
mp 453 26134 26185
mp 261 26040 26186
mp 20969 2578 26187
intro 26188
gen 26189
mp 1190 25990 26190
intro 26191
dne 26192
mp 20960 25986 26193
mp 475 2578 26194
intro 26195
imp 23162 261
imp 261 23162
imp 26198 89
imp 26197 26199
= 23171 23279
imp 26201 89
all 26202
imp 26203 89
imp 26204 89
all 26205
imp 26206 89
imp 26207 283
imp 283 26207
imp 26209 89
imp 26208 26210
imp 26211 89
imp 144 26212
+ 1914 308
= 26214 321
imp 26215 89
all 26216
imp 26217 89
imp 26218 89
all 26219
imp 26220 89
imp 26221 427
imp 427 26221
imp 26223 89
imp 26222 26224
imp 26225 89
imp 9558 26226
all 26227
spec 26029 127 26030
spec 26228 17 26229
spec 26213 1 26230
mp 129 26231 2578
mp 26198 2578 2578
intro 26233
intro 26234
mp 26200 26232 26235
intro 26236
dne 26237
imp 21817 457
imp 457 21817
imp 26240 89
imp 26239 26241
imp 21824 17272
imp 17272 21824
imp 26244 89
imp 26243 26245
imp 26246 89
imp 144 26247
+ 1914 2768
= 26249 2771
imp 26250 89
all 26251
imp 26252 89
imp 26253 89
all 26254
imp 26255 89
imp 26256 17304
imp 17304 26256
imp 26258 89
imp 26257 26259
imp 26260 89
imp 9558 26261
all 26262
spec 26107 127 26108
spec 26263 17 26264
spec 26248 1 26265
mp 129 26266 2578
mp 26239 2578 2578
intro 26268
intro 26269
mp 26242 26267 26270
intro 26271
dne 26272
mp 21817 26273 2578
mp 457 26061 26274
imp 843 453
imp 453 843
imp 26277 89
imp 26276 26278
imp 17654 457
imp 457 17654
imp 26281 89
imp 26280 26282
imp 26283 89
imp 144 26284
imp 2706 17272
imp 17272 2706
imp 26287 89
imp 26286 26288
imp 26289 89
imp 9558 26290
all 26291
spec 26173 127 26174
spec 26292 17 26293
spec 26285 1 26294
mp 129 26295 2578
mp 26276 2578 2578
intro 26297
intro 26298
mp 26279 26296 26299
intro 26300
dne 26301
mp 843 26302 2578
mp 453 26275 26303
mp 261 26238 26304
mp 23162 2578 26305
intro 26306
gen 26307
mp 131 2578 26308
intro 26309
dne 26310
mp 475 2578 26311
intro 26312
mp 25983 26196 26313
intro 26314
dne 26315
intro 26316
intro 26317
intro 26318
gen 26319
gen 26320
gen 26321
gen 26322
gen 26323
mp 483 25982 26324
intro 26325
+ 148 311
= 320 26327
imp 26328 89
all 26329
imp 26330 89
imp 26331 89
all 26332
imp 26333 89
imp 26334 427
imp 427 26334
imp 26336 89
imp 26335 26337
+ 9507 441
= 835 26339
imp 26340 89
all 26341
imp 26342 89
imp 26343 89
all 26344
imp 26345 89
imp 26346 453
imp 453 26346
imp 26348 89
imp 26347 26349
imp 26350 89
+ 366 2379
= 2378 26352
imp 26353 89
all 26354
imp 26355 89
imp 26356 89
all 26357
imp 26358 89
imp 26359 457
imp 457 26359
imp 26361 89
imp 26360 26362
imp 26363 89
all 26364
spec 381 127 2578
spec 26365 17 26366
spec 26351 1 26367
mp 26335 2578 2578
intro 26369
intro 26370
mp 26338 26368 26371
intro 26372
dne 26373
= 1 150
refl 25
law 26376
subst 26375 25 5 2578 26377
subst 21026 5 25 26378 2578
mp 26334 26374 26379
intro 26380
mp 428 2578 26381
mp 26336 2578 2578
intro 26383
intro 26384
mp 26338 26368 26385
intro 26386
dne 26387
mp 427 26388 2578
subst 21026 25 5 2578 26389
intro 26390
mp 429 26382 26391
intro 26392
intro 26393
gen 26394
gen 26395
gen 26396
gen 26397
mp 437 26326 26398
intro 26399
+ 5 142
= 714 26401
imp 26402 89
all 26403
imp 26404 89
imp 26405 136
imp 499 26406
+ 5 307
= 184 26408
imp 26409 89
all 26410
imp 26411 89
imp 26412 123
imp 1523 26413
all 26414
spec 408 17 2578
spec 26415 5 26416
spec 26407 1 26417
mp 344 26418 2578
= 128 400
imp 26420 89
all 26421
imp 26422 89
imp 2005 7889
imp 2880 26424
spec 7902 17 7903
spec 26425 42 26426
mp 413 26427 2578
spec 26421 1 2578
mp 11103 26429 25658
intro 26430
mp 26423 26428 26431
mp 404 26419 26432
mp 123 10913 26433
= 7 310
imp 26435 89
all 26436
imp 26437 89
= 184 26401
imp 26439 89
all 26440
imp 26441 89
imp 26442 123
imp 492 26443
spec 26415 1 26416
spec 26444 5 26445
imp 499 17099
imp 1523 17113
all 26448
spec 356 17 2578
spec 26449 5 26450
spec 26447 1 26451
mp 344 26452 2578
mp 353 26446 26453
= 128 310
imp 26455 89
all 26456
imp 26457 89
spec 14319 11733 14320
mp 417 26459 2578
= 18 11733
spec 26456 5 2578
spec 9828 5 9829
mp 26461 26462 26463
intro 26464
mp 26458 26460 26465
mp 26438 26454 26466
mp 219 26434 26467
intro 26468
intro 26469
intro 26470
gen 26471
gen 26472
gen 26473
mp 423 26400 26474
intro 26475
+ 400 1
= 26477 17
imp 26478 89
all 26479
imp 26480 89
= 714 306
imp 26482 89
all 26483
imp 26484 89
+ 306 1
= 26486 5
imp 26487 89
all 26488
imp 26489 89
imp 26490 7889
imp 26485 26491
spec 7902 42 7903
spec 26492 5 26493
mp 404 26494 2578
imp 201 26490
imp 492 26496
+ 9824 1
= 26498 5
imp 26499 89
all 26500
imp 26501 89
imp 201 26502
imp 1523 26503
all 26504
spec 391 17 2578
spec 26505 1 26506
spec 26497 5 26507
mp 353 26508 26453
imp 1742 417
spec 398 5 2578
spec 26510 1 26511
mp 215 26512 2578
mp 396 26509 26513
mp 26481 26495 26514
mp 10067 10068 26515
intro 26516
dne 26517
intro 26518
intro 26519
gen 26520
gen 26521
gen 26522
mp 409 26476 26523
intro 26524
imp 650 89
spec 224 5 13619
imp 1742 1738
spec 221 5 2578
spec 26528 1 26529
mp 215 26530 2578
mp 219 26527 26531
imp 735 136
spec 125 5 2578
spec 26533 1 26534
subst 650 1 5 2578 7060
mp 119 26535 26536
mp 123 2578 26537
intro 26538
mp 26526 26532 26539
intro 26540
gen 26541
gen 26542
mp 399 26525 26543
intro 26544
= 128 532
imp 26546 89
all 26547
imp 26548 89
imp 7889 136
imp 26549 26550
spec 11241 6 11242
spec 26551 1 26552
spec 117 5 2578
mp 10674 26553 26554
mp 201 26555 2578
+ 18285 1
= 26557 17
imp 26558 89
all 26559
imp 26560 89
= 174 17
imp 26562 89
all 26563
imp 26564 89
= 26557 150
imp 26566 89
all 26567
imp 26568 89
+ 18294 1
= 26570 148
imp 26571 89
all 26572
imp 26573 89
= 149 5
imp 26575 89
all 26576
imp 26577 89
= 26570 5
imp 26579 89
all 26580
imp 26581 89
imp 26578 26582
imp 26574 26583
+ 307 438
+ 26585 1
= 26586 17
imp 26587 89
all 26588
imp 26589 89
= 26586 5
imp 26591 89
all 26592
imp 26593 89
imp 123 26594
imp 26590 26595
all 26596
spec 140 310 2578
spec 26597 25 26598
spec 26584 5 26599
= 26570 9641
imp 26601 89
all 26602
imp 26603 89
imp 9561 26604
imp 11291 26605
= 9557 307
imp 26607 89
all 26608
imp 26609 89
= 9508 1883
imp 26611 89
all 26612
imp 26613 89
imp 123 26614
imp 26610 26615
all 26616
= 9569 127
imp 26618 89
all 26619
imp 26620 89
+ 11567 1
= 26622 150
imp 26623 89
all 26624
imp 26625 89
imp 123 26626
imp 26621 26627
all 26628
all 26629
spec 159 17 2578
spec 26630 17 26631
spec 26617 127 26632
spec 26606 1 26633
mp 13441 26634 13496
imp 207 9561
imp 453 26636
spec 264 127 2578
spec 26637 1 26638
mp 427 26639 26380
mp 207 26640 2578
mp 2005 26635 26641
mp 26569 26600 26642
= 150 1
imp 26644 26578
spec 125 25 2578
spec 26645 5 26646
mp 120 26647 2578
mp 26565 26643 26648
intro 26649
imp 7899 21527
spec 204 17 2578
spec 26651 5 26652
mp 13393 26653 2578
= 12775 1
= 12775 128
refl 14354
law 26657
subst 26656 0 1 22321 26658
subst 26655 25 5 2578 26659
= 1 12775
subst 26661 14354 17 14768 26658
subst 8186 14354 5 26660 26662
mp 37 26654 26663
intro 26664
mp 207 26650 26665
mp 26561 2578 26666
intro 26667
gen 26668
mp 122 26556 26669
intro 26670
dne 26671
intro 26672
intro 26673
gen 26674
gen 26675
gen 26676
mp 392 26545 26677
intro 26678
imp 23513 427
spec 304 17 2578
spec 26680 1 26681
+ 366 334
+ 12775 336
= 26683 26684
imp 26685 89
all 26686
imp 26687 89
imp 26688 89
all 26689
imp 26690 89
+ 310 308
+ 14354 311
= 26692 26693
imp 26694 89
all 26695
imp 26696 89
imp 26697 89
all 26698
imp 26699 89
= 484 23355
imp 26701 89
all 26702
imp 26703 89
imp 26704 89
all 26705
imp 26706 89
imp 26700 26707
+ 306 439
+ 310 441
= 26709 26710
imp 26711 89
all 26712
imp 26713 89
imp 26714 89
all 26715
imp 26716 89
imp 26717 449
all 26718
+ 306 2377
+ 310 2379
= 26720 26721
imp 26722 89
all 26723
imp 26724 89
imp 26725 89
all 26726
imp 26727 89
imp 26728 17700
all 26729
all 26730
spec 332 17 2578
spec 26731 1 26732
spec 26719 0 26733
spec 26708 5 26734
+ 142 127
+ 26736 308
= 26737 485
imp 26738 89
all 26739
imp 26740 89
imp 26741 89
all 26742
imp 26743 89
= 1 14354
refl 14352
law 26746
subst 26745 14352 5 14358 26747
refl 8
law 26749
spec 26447 8 26451
mp 374 26751 2578
subst 17099 8 8 26750 26752
subst 26744 5 14352 26748 26753
mp 26691 26735 26754
mp 23263 26682 26755
intro 26756
mp 375 2578 26757
= 26683 346
imp 26759 89
all 26760
imp 26761 89
imp 26762 89
all 26763
imp 26764 89
+ 26736 311
= 17091 26766
imp 26767 89
all 26768
imp 26769 89
imp 26770 89
all 26771
imp 26772 89
imp 26744 26773
spec 26449 8 26450
spec 26774 5 26775
+ 11953 311
= 17091 26777
imp 26778 89
all 26779
imp 26780 89
imp 26781 89
all 26782
imp 26783 89
imp 26707 26700
imp 449 26717
all 26786
imp 17700 26728
all 26788
all 26789
spec 361 17 2578
spec 26790 1 26791
spec 26787 0 26792
spec 26785 5 26793
spec 23514 1 23515
mp 283 26795 2578
mp 23263 26794 26796
subst 26784 8 8 26750 26797
subst 26744 14352 5 14358 26798
mp 26765 26776 26799
intro 26800
mp 376 26758 26801
intro 26802
gen 26803
gen 26804
gen 26805
mp 382 26679 26806
intro 26807
= 335 23256
imp 26809 89
all 26810
imp 26811 89
imp 26812 89
all 26813
imp 26814 89
+ 17 24053
= 26816 295
imp 26817 89
all 26818
imp 26819 89
spec 26813 0 2578
= 24006 20937
spec 26818 1 2578
= 26816 1
= 163 1
+ 0 163
= 1 26826
= 26826 1
+ 0 6709
spec 3 6709 2578
= 26826 2
refl 20937
law 26832
subst 26831 70 6709 13862 26833
subst 26828 26829 6709 26830 26834
subst 26827 20937 6709 26835 26833
subst 26825 6709 20937 26836 13862
= 1 163
refl 70
law 26839
subst 26838 70 5 2578 26840
subst 735 70 20937 26837 26841
= 26816 25
refl 24006
law 26844
subst 26843 18239 0 24059 26845
subst 26824 14352 5 14358 26846
subst 26824 5 20937 26842 26847
mp 26822 26823 26848
intro 26849
mp 26820 26821 26850
intro 26851
mp 26815 2578 26852
intro 26853
gen 26854
mp 260 2578 26855
intro 26856
dne 26857
intro 26858
gen 26859
gen 26860
mp 365 26808 26861
intro 26862
+ 127 307
+ 26864 439
+ 18285 441
= 26865 26866
imp 26867 89
all 26868
imp 26869 89
imp 26870 89
all 26871
imp 26872 89
+ 142 438
+ 26874 2377
+ 18294 2379
= 26875 26876
imp 26877 89
all 26878
imp 26879 89
imp 26880 89
all 26881
imp 26882 89
+ 26864 16713
= 26884 26866
imp 26885 89
all 26886
imp 26887 89
spec 26881 5 2578
spec 26886 1 2578
= 26884 1
+ 17 320
+ 127 17782
= 26893 1
+ 17 321
+ 127 440
= 26896 1
+ 7120 310
+ 18285 439
= 1 26899
= 26899 1
+ 310 7120
+ 18285 2202
= 26903 1
+ 17 12105
+ 127 11651
+ 2202 128
= 26906 26907
spec 12469 7120 12470
spec 26908 127 26909
+ 17 12166
+ 127 12168
= 26912 128
refl 26911
law 26914
subst 26913 12166 12105 12173 26915
+ 127 143
= 26557 26917
spec 12491 127 12492
spec 26918 7120 26919
subst 26904 26911 26905 26916 26920
subst 26904 26905 26898 26910 26921
= 26899 26557
refl 312
law 26924
subst 26923 311 7120 12258 26925
subst 26901 26902 26898 26922 26926
subst 26900 312 26898 26927 26925
= 26896 128
refl 26895
law 26930
subst 26929 321 12105 17879 26931
subst 26897 26905 26898 26910 26932
subst 26897 26898 312 26928 26933
= 26893 128
refl 26892
law 26936
subst 26935 320 321 2578 26937
subst 26894 26895 312 26934 26938
+ 1691 306
= 1 26893
+ 17 17893
+ 127 11660
+ 11626 128
= 26943 26944
spec 12469 1691 12470
spec 26945 142 26946
subst 26935 320 17893 17935 26937
subst 26894 26942 26940 26947 26948
subst 26941 26892 26940 26949 26937
+ 306 1691
+ 26864 11626
= 26952 1
+ 17 17928
+ 307 11626
+ 127 26955
= 26956 128
refl 26954
law 26958
subst 26957 17928 17893 17929 26959
+ 26864 1
+ 127 9557
= 26961 26962
spec 12491 142 12492
spec 26963 1691 26964
subst 26953 26954 26942 26960 26965
subst 26953 26942 26940 26947 26966
= 26884 26961
refl 309
law 26969
subst 26968 308 1691 17931 26970
subst 26891 26951 26940 26967 26971
subst 26891 26940 26892 26950 26972
subst 26891 26892 312 26939 26973
mp 313 26890 26974
intro 26975
mp 26888 26889 26976
intro 26977
mp 26883 2578 26978
intro 26979
gen 26980
mp 324 2578 26981
intro 26982
dne 26983
mp 26873 2578 26984
intro 26985
gen 26986
mp 327 2578 26987
intro 26988
dne 26989
intro 26990
gen 26991
gen 26992
gen 26993
gen 26994
mp 362 26863 26995
intro 26996
spec 20864 1 2578
= 337 335
spec 20854 5 2578
+ 142 17656
= 1 27001
refl 335
law 27003
subst 27002 335 337 2578 27004
mp 26999 27000 27005
intro 27006
mp 20856 26998 27007
intro 27008
mp 20866 2578 27009
intro 27010
gen 27011
mp 340 2578 27012
intro 27013
dne 27014
mp 20859 2578 27015
intro 27016
gen 27017
mp 343 2578 27018
intro 27019
dne 27020
intro 27021
gen 27022
gen 27023
gen 27024
mp 357 26997 27025
intro 27026
= 17782 836
imp 27028 89
all 27029
imp 27030 89
spec 17652 5 2578
spec 27029 1 2578
= 26892 26895
+ 1 17782
+ 1 440
= 27035 27036
= 17782 440
imp 27037 27038
+ 1 25576
= 27040 13
= 25576 5
imp 27041 27042
all 27043
spec 46 320 2578
spec 27044 321 27045
spec 27039 17 27046
= 1 26896
subst 27048 26895 26898 26933 26931
subst 26901 26898 26895 27049 26927
subst 26891 312 26895 27050 2578
= 1 26884
subst 27052 309 26940 26972 26970
subst 26894 26940 309 27053 26949
subst 26894 309 26895 27051 27054
mp 27034 27047 27055
mp 322 27033 27056
intro 27057
mp 27031 27032 27058
intro 27059
mp 17654 2578 27060
intro 27061
gen 27062
mp 315 2578 27063
intro 27064
dne 27065
mp 843 2578 27066
intro 27067
gen 27068
mp 318 2578 27069
intro 27070
dne 27071
intro 27072
gen 27073
gen 27074
gen 27075
gen 27076
mp 333 27027 27077
intro 27078
+ 127 161
= 336 27080
imp 27081 89
all 27082
imp 27083 89
= 336 161
imp 27085 89
all 27086
imp 27087 89
= 311 9641
imp 27089 89
all 27090
imp 27091 89
= 311 142
imp 27093 89
all 27094
imp 27095 89
imp 27092 27096
imp 453 27097
= 441 18
imp 27099 89
all 27100
imp 27101 89
imp 27102 19310
imp 457 27103
all 27104
spec 292 127 2578
spec 27105 17 27106
spec 27098 163 27107
= 163 163
spec 27086 5 2578
mp 27109 27110 21430
intro 27111
mp 27088 27108 27112
= 271 294
spec 27082 1 2578
= 334 1
= 1 27080
refl 294
law 27118
subst 27117 294 295 2578 27119
+ 0 334
= 1 27121
= 27121 1
+ 0 2322
spec 3 2322 2578
= 27121 2
refl 295
law 27127
subst 27126 271 2322 13307 27128
subst 27123 27124 2322 27125 27129
subst 27122 295 2322 27130 27128
subst 27116 2322 295 27131 13307
subst 27116 295 294 27120 27132
mp 27114 27115 27133
intro 27134
mp 27084 27113 27135
mp 1032 2578 27136
intro 27137
gen 27138
mp 298 2578 27139
intro 27140
dne 27141
mp 275 2578 27142
intro 27143
gen 27144
mp 301 2578 27145
intro 27146
dne 27147
intro 27148
gen 27149
gen 27150
mp 305 27079 27151
intro 27152
= 271 11733
imp 27154 89
all 27155
imp 27156 89
= 336 18
imp 27158 89
all 27159
imp 27160 89
imp 27161 427
imp 19442 27162
= 311 18
imp 27164 89
all 27165
imp 27166 89
imp 27167 453
imp 19239 27168
all 27169
spec 287 17 2578
spec 27170 1 27171
spec 27163 5 27172
mp 283 27173 2578
subst 427 8 13 11983 2578
mp 27157 27174 27175
intro 27176
intro 27177
gen 27178
gen 27179
gen 27180
mp 293 27153 27181
intro 27182
= 336 366
imp 27184 89
all 27185
+ 26736 1
= 27187 142
imp 27188 89
all 27189
imp 27190 89
spec 102 142 2578
subst 457 0 17 25089 27192
intro 27193
= 128 0
imp 27195 89
all 27196
imp 27197 89
spec 269 17 2578
+ 0 142
= 26557 27200
imp 27201 89
all 27202
imp 27203 89
+ 0 5
= 12489 27205
imp 27206 89
all 27207
imp 27208 89
= 143 0
imp 27210 89
all 27211
imp 27212 89
imp 27209 27213
+ 1883 1
= 27215 18
imp 27216 89
all 27217
imp 27218 89
imp 27219 9817
all 27220
spec 181 17 2578
spec 27221 0 27222
spec 27214 127 27223
= 27187 27200
imp 27225 89
all 27226
imp 27227 89
= 26557 26736
imp 27229 89
all 27230
imp 27231 89
+ 307 142
= 26570 27233
imp 27234 89
all 27235
imp 27236 89
+ 27233 1
= 27238 5
imp 27239 89
all 27240
imp 27241 89
imp 27242 26582
imp 27237 27243
+ 0 127
spec 26597 366 26598
spec 27244 27245 27246
= 310 366
= 18285 1
imp 27249 26582
spec 125 310 2578
spec 27250 366 27251
= 1 26736
spec 12171 17 12172
refl 366
law 27255
subst 27253 366 310 27254 27256
mp 27248 27252 27257
mp 27232 27247 27258
= 143 27200
imp 27260 89
all 27261
imp 27262 89
= 27238 307
imp 27264 89
all 27265
imp 27266 89
imp 9561 27242
imp 27267 27268
+ 438 307
+ 27270 1
= 27271 17
imp 27272 89
all 27273
imp 27274 89
= 27271 5
imp 27276 89
all 27277
imp 27278 89
imp 123 27279
imp 27275 27280
all 27281
spec 140 366 2578
spec 27282 127 27283
spec 27269 27245 27284
mp 27191 27285 2578
= 127 27245
spec 11278 27245 11279
= 1 27200
spec 3 127 2578
refl 27245
law 27291
subst 27289 27245 127 27290 27292
mp 27287 27288 27293
mp 27263 27286 27294
mp 27228 27259 27295
mp 27204 27224 27296
mp 27198 27199 27297
mp 565 27194 27298
intro 27299
all 21296
imp 27301 89
= 27187 308
imp 27303 89
all 27304
imp 27305 89
= 27238 16713
imp 27307 89
all 27308
imp 27309 89
= 21309 5
imp 27311 89
all 27312
imp 27313 89
imp 27314 27242
imp 27310 27315
spec 27282 336 27283
spec 27316 127 27317
= 366 336
= 26736 1
imp 27320 27242
spec 125 366 2578
spec 27321 336 27322
= 1 308
refl 336
law 27325
subst 27324 336 366 2578 27326
mp 27319 27323 27327
mp 27306 27318 27328
all 21374
imp 27330 89
= 19293 17656
imp 27332 89
all 27333
imp 27334 89
= 21309 7458
imp 27336 89
all 27337
imp 27338 89
+ 7458 1
= 27340 5
imp 27341 89
all 27342
imp 27343 89
imp 27344 27314
imp 27339 27345
+ 19254 1
= 27347 17
imp 27348 89
all 27349
imp 27350 89
= 27347 5
imp 27352 89
all 27353
imp 27354 89
imp 123 27355
imp 27351 27356
all 27357
spec 140 336 2578
spec 27358 334 27359
spec 27346 127 27360
= 9569 438
imp 27362 89
all 27363
imp 27364 89
= 21309 439
imp 27366 89
all 27367
imp 27368 89
imp 123 27369
imp 27365 27370
= 7876 1914
imp 27372 89
all 27373
imp 27374 89
+ 16733 1
= 27376 2377
imp 27377 89
all 27378
imp 27379 89
imp 123 27380
imp 27375 27381
all 27382
= 7881 127
imp 27384 89
all 27385
imp 27386 89
+ 19748 1
= 27388 163
imp 27389 89
all 27390
imp 27391 89
imp 123 27392
imp 27387 27393
all 27394
all 27395
spec 172 142 2578
spec 27396 142 27397
spec 27383 1 27398
spec 27371 5 27399
spec 107 142 2578
mp 26610 27400 27401
mp 219 27402 26531
mp 27335 27361 27403
= 17656 1
imp 27405 27344
spec 125 334 2578
spec 27406 127 27407
mp 19652 27408 2578
mp 27331 27404 27409
mp 27302 27329 27410
mp 27191 27300 27411
mp 20505 2578 27412
intro 27413
= 441 142
imp 27415 89
all 27416
imp 27417 89
spec 27416 1 2578
= 17092 26736
= 12262 10892
= 439 142
imp 27421 27422
+ 1 16733
= 27424 13
= 16733 5
imp 27425 27426
all 27427
spec 46 311 2578
spec 27428 127 27429
spec 27423 142 27430
= 835 1
+ 17656 311
+ 7458 439
= 27434 1
* 307 25
* 438 150
= 27437 1
= 27437 441
refl 27436
law 27440
subst 27439 25 5 2578 27441
subst 27438 308 26736 2578 27442
= 1 27437
* 438 128
+ 7458 441
= 27445 27446
* 1914 8
+ 2377 2379
= 27448 27449
all 27450
spec 74 307 2578
spec 27451 17 27452
spec 27447 1 27453
subst 27444 27436 27433 27454 27441
subst 27435 27436 26736 27443 27455
= 835 12262
= 1 7458
refl 17656
law 27459
subst 27458 17656 142 2578 27460
refl 17092
law 27462
subst 27457 142 17656 27461 27463
subst 27432 27433 26736 27456 27464
mp 27420 27431 27465
mp 20502 27419 27466
intro 27467
mp 27418 2578 27468
intro 27469
gen 27470
mp 122 2578 27471
intro 27472
dne 27473
mp 20505 2578 27474
intro 27475
mp 215 27414 27476
intro 27477
dne 27478
mp 20505 2578 27479
intro 27480
gen 27481
mp 27186 2578 27482
intro 27483
dne 27484
mp 19442 2578 27485
intro 27486
gen 27487
mp 274 2578 27488
intro 27489
dne 27490
intro 27491
intro 27492
gen 27493
gen 27494
gen 27495
mp 288 27183 27496
intro 27497
spec 228 0 24878
mp 268 27499 2578
mp 112 27500 13401
intro 27501
gen 27502
mp 270 27498 27503
intro 27504
all 1073
imp 27506 89
= 128 163
imp 27508 89
all 27509
imp 27510 89
= 143 161
imp 27512 89
all 27513
imp 27514 89
= 162 5
imp 27516 89
all 27517
imp 27518 89
imp 27519 2005
imp 27515 27520
spec 9820 70 9821
spec 27521 5 27522
= 143 334
imp 27524 89
all 27525
imp 27526 89
imp 250 27527
spec 256 17 2578
spec 27528 1 27529
mp 250 27530 24902
mp 27511 27523 27531
imp 26825 27519
spec 125 70 2578
spec 27533 5 27534
mp 258 27535 2578
mp 27507 27532 27536
intro 27537
= 163 271
subst 27539 1 0 2578 26840
subst 26825 18239 0 24059 27540
subst 735 70 0 27541 26841
mp 566 2578 27542
intro 27543
mp 207 27538 27544
mp 132 2578 27545
intro 27546
gen 27547
mp 260 2578 27548
intro 27549
dne 27550
intro 27551
intro 27552
gen 27553
gen 27554
mp 265 27505 27555
intro 27556
+ 11777 1
= 27558 69
imp 27559 89
all 27560
imp 27561 89
= 25 11777
imp 27563 89
all 27564
imp 27565 89
= 128 6891
imp 27567 89
all 27568
imp 27569 89
+ 6891 1
= 27571 5
imp 27572 89
all 27573
imp 27574 89
imp 27575 136
imp 27570 27576
spec 11241 2397 11242
spec 27577 59 27578
= 5 2397
spec 26533 2397 26534
= 1 11777
refl 2397
law 27583
subst 27582 2397 5 11800 27584
mp 27580 27581 27585
mp 27566 27579 27586
= 27571 163
imp 27588 89
all 27589
imp 27590 89
imp 250 27591
imp 13441 27592
= 162 334
imp 27594 89
all 27595
imp 27596 89
imp 123 27597
imp 11291 27598
all 27599
= 21372 163
imp 27601 89
all 27602
imp 27603 89
imp 123 27604
imp 24332 27605
all 27606
all 27607
spec 172 5 2578
spec 27608 5 27609
spec 27600 51 27610
spec 27593 1 27611
mp 10022 27612 10024
mp 250 27613 2578
mp 27562 27587 27614
intro 27615
gen 27616
gen 27617
mp 257 27557 27618
intro 27619
= 236 235
= 235 19250
imp 27622 20692
imp 14317 27623
= 19250 236
imp 27625 734
imp 11238 27626
all 27627
spec 241 5 2578
spec 27628 17 27629
spec 27624 1 27630
mp 1191 27631 25990
* 127 6
= 1 27633
refl 235
law 27635
subst 27634 235 236 2578 27636
mp 27621 27632 27637
subst 627 5 17 27638 7088
mp 37 2578 27639
intro 27640
= 19250 235
imp 27642 10889
imp 147 27643
= 19654 236
imp 27645 23668
imp 9817 27646
all 27647
spec 241 17 2578
spec 27648 5 27649
spec 27644 1 27650
mp 132 27651 2578
mp 237 27652 2578
mp 37 2578 27653
intro 27654
mp 25983 27641 27655
intro 27656
dne 27657
intro 27658
gen 27659
gen 27660
gen 27661
mp 245 27620 27662
intro 27663
= 15594 0
= 142 143
= 1 11953
refl 12775
law 27668
subst 27667 12775 127 12779 27669
subst 27666 0 1 22321 27670
subst 7979 128 17 2578 27671
intro 27672
= 25438 0
= 12440 0
imp 27675 206
spec 233 64 2578
spec 27676 1 27677
+ 12423 5
= 27679 1
= 1 16090
mulS 1 5
law 27682
refl 15594
law 27684
subst 27681 15594 25438 27683 27685
subst 27680 15594 0 2578 27686
mp 27674 27678 27687
mp 206 27673 27688
intro 27689
+ 27633 15594
+ 27633 0
= 27691 27692
+ 1 16090
= 27694 14384
= 16090 0
imp 27695 27696
+ 1 16095
= 27698 13
= 16095 5
imp 27699 27700
all 27701
spec 46 15594 2578
spec 27702 0 27703
spec 27697 27633 27704
* 142 183
+ 27706 16090
= 27707 1
* 128 6
* 9641 183
= 27710 1
* 17 6
* 127 183
= 27713 1
+ 27706 0
= 1 27715
add0 27633
law 27717
refl 27692
law 27719
subst 27716 27692 27633 27718 27720
= 1 27706
refl 27633
law 27723
subst 27722 27633 27712 2578 27724
subst 27714 27633 27692 27721 27725
= 27710 22720
refl 27709
law 27728
subst 27727 128 17 2578 27729
subst 27711 27712 27692 27726 27730
+ 12400 127
+ 64 27732
+ 1 27733
= 1 27710
* 9827 4546
* 26401 14331
= 27737 1
+ 1 64
+ 27739 27732
+ 14620 1
+ 5 12440
= 27741 27742
spec 22 64 11724
spec 27743 27732 27744
* 1 4546
* 127 4546
+ 27746 27747
* 5 14331
* 142 14331
+ 27749 27750
= 27751 1
+ 27739 27747
+ 14620 27750
= 27754 27741
= 27750 1
+ 127 12400
spec 12171 12400 12172
+ 6891 163
+ 16981 161
= 27760 1
+ 127 163
+ 142 161
= 27763 143
refl 27762
law 27765
subst 27764 163 12400 13152 27766
= 27760 14930
spec 53 127 2578
refl 27759
law 27770
subst 27768 6891 127 27769 27771
subst 27761 27762 27757 27767 27772
* 142 246
+ 16981 336
= 27774 27775
spec 14698 51 14699
spec 27776 5 27777
subst 27756 27759 27757 27773 27778
subst 27756 27757 27732 27758 27779
refl 27753
law 27781
subst 27755 27747 27732 27780 27782
+ 1 27750
= 27751 27784
= 27749 1
+ 52 64
+ 2397 12423
+ 1 12423
= 27788 27789
refl 27787
law 27791
subst 27790 52 1 11836 27792
spec 11843 5 11844
subst 27786 27787 27739 27793 27794
refl 27748
law 27796
subst 27785 27746 27739 27795 27797
subst 27752 27753 27740 27783 27798
* 26401 1
+ 59 336
= 27800 27801
spec 79 127 11854
spec 27802 4546 27803
subst 27738 27748 27740 27799 27804
subst 27738 27740 27734 27745 27805
* 9827 6
* 26401 183
= 27808 27800
refl 27807
law 27810
subst 27809 6 4546 14368 27811
spec 12171 1 12172
subst 27727 128 9827 27813 27729
subst 27711 27807 27736 27812 27814
subst 27711 27736 27734 27806 27815
subst 27735 27709 27734 27816 27729
+ 27732 27739
+ 1247 142
+ 27819 14620
= 27820 1
+ 64 127
+ 1 27822
+ 12400 27823
+ 12423 142
+ 5 27825
+ 1247 27826
= 27827 1
+ 12400 27822
+ 1 27829
+ 1247 27825
+ 5 27831
= 27832 8
+ 1247 12440
+ 12423 13773
= 27834 27835
spec 14822 64 14823
spec 27836 127 27837
refl 27830
law 27839
subst 27833 27829 27733 27838 27840
spec 14822 1 14823
spec 13775 27822 27842
subst 27828 27830 27734 27841 27843
+ 127 27739
+ 12400 27845
+ 142 14620
+ 1247 27847
= 27848 13773
= 27847 1
+ 127 64
+ 1 27851
+ 142 12423
+ 5 27853
= 27854 8
spec 12171 64 12172
refl 27852
law 27857
subst 27855 27851 27822 27856 27858
spec 12193 64 12194
subst 27850 27852 27823 27859 27860
refl 27846
law 27862
subst 27849 27845 27823 27861 27863
+ 27819 1
+ 1247 143
= 27865 27866
+ 2162 5
+ 27868 1
= 27869 14818
all 27870
spec 23 12400 2578
spec 27871 127 27872
spec 27867 27739 27873
subst 27821 27846 27824 27864 27874
subst 27821 27824 27734 27844 27875
+ 27732 15594
+ 27819 16090
= 27878 27865
= 16090 1
= 16090 59
subst 27881 6 4546 14368 27685
subst 27880 27746 27739 27795 27882
refl 27877
law 27884
subst 27879 15594 27739 27883 27885
= 27707 27694
= 27706 1
= 27706 336
subst 27889 6 4546 14368 27724
subst 27888 27747 27732 27780 27890
refl 27691
law 27892
subst 27887 27633 27732 27891 27893
subst 27708 27877 27818 27886 27894
subst 27708 27818 27734 27876 27895
subst 27708 27734 27709 27817 27896
subst 27708 27709 27692 27731 27897
mp 27693 27705 27898
mp 27665 27690 27899
mp 10889 2578 27900
intro 27901
gen 27902
mp 131 2578 27903
intro 27904
dne 27905
intro 27906
intro 27907
gen 27908
gen 27909
gen 27910
mp 242 27664 27911
intro 27912
+ 5 208
= 27914 0
= 208 0
imp 27915 27916
imp 232 27917
all 27918
= 14384 0
imp 27920 1265
ind 232
mp 27921 27922 23582
= 9 0
nz 8
law 27925
s 18
= 27927 1
+ 17 6
= 1 27929
addS 5 1
law 27931
refl 27914
law 27933
subst 27930 27914 9 27932 27934
subst 27928 27914 0 2578 27935
mp 27924 27926 27936
intro 27937
dne 27938
intro 27939
intro 27940
gen 27941
mp 27919 27923 27942
gen 27943
mp 234 27913 27944
intro 27945
spec 7902 1 7903
spec 13395 5 27947
spec 8957 1 8958
mp 123 27949 2578
mp 202 27950 2578
mp 201 27948 27951
mp 219 27952 2578
mp 10067 10068 27953
intro 27954
dne 27955
intro 27956
intro 27957
gen 27958
gen 27959
mp 230 27946 27960
intro 27961
mp 207 25494 2578
spec 1443 1 2578
+ 692 5
= 27965 1
= 1 148
refl 150
law 27968
subst 27967 150 17 2578 27969
subst 608 17 150 27970 7357
= 27965 143
+ 51 9827
+ 127 208
+ 142 6
= 1 27975
= 27975 1
+ 127 246
+ 142 4546
= 27979 1
+ 51 128
+ 51 9641
= 27982 246
refl 27981
law 27984
subst 27983 128 9827 27813 27985
+ 142 246
+ 51 143
= 27987 27988
spec 12183 51 12184
spec 27989 1 27990
subst 27980 27981 27973 27986 27991
= 27975 143
refl 27974
law 27994
subst 27993 208 246 14398 27995
subst 27977 27978 27973 27992 27996
subst 27976 27974 27973 27997 27995
+ 12565 1
+ 11923 5
= 28000 1
+ 11923 1
= 28002 27988
spec 13788 127 13789
spec 28003 1 28004
subst 28001 27981 27973 27986 28005
= 27965 13
refl 714
law 28008
subst 28007 532 12565 12789 28009
subst 27966 27999 27973 28006 28010
subst 27966 27973 27974 27998 28011
subst 27972 208 5 15148 28012
subst 27966 150 17 27971 28013
mp 13390 27964 28014
intro 28015
mp 1445 2578 28016
intro 28017
gen 28018
mp 211 27963 28019
intro 28020
dne 28021
mp 13393 2578 28022
intro 28023
= 127 128
subst 28025 0 1 22321 26662
subst 8186 25 5 2578 28026
mp 37 2578 28027
intro 28028
dne 28029
mp 13393 2578 28030
intro 28031
mp 207 28024 28032
intro 28033
dne 28034
mp 13393 2578 28035
intro 28036
gen 28037
mp 122 2578 28038
intro 28039
dne 28040
intro 28041
intro 28042
gen 28043
gen 28044
mp 226 27962 28045
intro 28046
imp 201 89
= 8 183
imp 28049 89
all 28050
imp 28051 89
imp 28048 28052
all 28053
imp 221 28054
all 28055
imp 112 89
imp 28057 268
all 28058
ind 221
mp 112 2578 13401
intro 28061
dne 28062
intro 28063
gen 28064
mp 28059 28060 28065
spec 190 1 2578
spec 189 17 28067
spec 25987 1 2578
imp 2005 24316
spec 190 17 2578
spec 28070 1 28071
mp 136 28072 2578
subst 7899 208 5 15148 28073
mp 13393 2578 28074
intro 28075
mp 1742 28069 28076
mp 1738 28068 28077
subst 16077 208 5 15148 28078
mp 20566 2578 28079
intro 28080
gen 28081
mp 211 27963 28082
intro 28083
dne 28084
mp 28052 2578 28085
intro 28086
spec 112 6 2578
subst 16010 0 1 22321 28088
mp 28052 2578 28089
intro 28090
mp 207 28087 28091
intro 28092
dne 28093
intro 28094
gen 28095
intro 28096
gen 28097
mp 28056 28066 28098
mp 222 28047 28099
intro 28100
imp 27916 89
= 6 208
imp 28103 89
all 28104
imp 28105 89
imp 28102 28106
imp 213 28107
all 28108
imp 1265 89
= 0 208
imp 28111 89
all 28112
imp 28113 89
imp 28110 28114
ind 213
mp 1265 2578 20079
intro 28117
dne 28118
intro 28119
mp 28115 28116 28120
= 208 208
spec 28104 1 2578
refl 208
law 28124
mp 28122 28123 28125
intro 28126
intro 28127
intro 28128
gen 28129
mp 28109 28121 28130
mp 214 28101 28131
intro 28132
mp 201 27948 2578
spec 125 1 2578
spec 124 5 28135
mp 650 28136 23934
mp 219 28134 28137
mp 10067 10068 28138
intro 28139
intro 28140
gen 28141
gen 28142
mp 205 28133 28143
intro 28144
nz 1
law 28146
= 27914 14352
+ 1 6
= 28149 14384
= 6 0
imp 28150 28151
+ 1 183
= 28153 13
= 183 5
imp 28154 28155
all 28156
spec 46 208 2578
spec 28157 0 28158
spec 28152 5 28159
= 27929 1
subst 14330 5 14352 26748 2578
+ 17 4546
= 28163 1
spec 18426 1 18427
subst 28164 13253 14327 14338 28165
= 27929 25
subst 28167 208 246 14398 27934
subst 28161 13252 14327 28166 28168
subst 28161 14327 7 14373 28169
subst 28161 7 14352 28162 28170
mp 28148 28160 28171
mp 27916 28147 28172
mp 89 2578 28173
intro 28174
gen 28175
mp 194 2578 28176
intro 28177
dne 28178
intro 28179
gen 28180
mp 197 28145 28181
intro 28182
spec 24338 1 2578
= 18667 208
subst 627 5 25 26378 7088
= 18667 1
+ 51 42
s 25
= 1 18668
= 18668 1
+ 42 51
+ 400 51
= 28193 1
+ 1 14331
spec 13254 17 13256
+ 1 14349
+ 5 12771
= 28198 8
refl 28197
law 28200
subst 28199 14349 14331 14763 28201
= 26477 12023
spec 22 17 11724
spec 28203 51 28204
subst 28194 28197 28195 28202 28205
subst 28194 28195 28188 28196 28206
s 42
= 1 28193
+ 42 0
s 28210
+ 400 0
s 28212
= 28213 208
add0 42
law 28215
refl 28211
law 28217
subst 28214 28210 42 28216 28218
addS 42 0
law 28220
subst 28194 28211 28208 28219 28221
refl 28192
law 28223
subst 28209 28192 28208 28222 28224
= 18668 208
refl 28189
law 28227
subst 28226 25 42 25658 28228
subst 28191 28208 28192 28225 28229
subst 28191 28192 28188 28207 28230
subst 28190 28189 28188 28231 28228
+ 12565 5
= 28233 1
+ 51 150
= 28235 246
refl 14340
law 28237
subst 28236 25 42 25658 28238
= 27999 27981
spec 13788 17 13789
spec 28240 1 28241
subst 28234 14340 28188 28239 28242
= 18667 13
refl 184
law 28245
subst 28244 183 14331 14778 28246
subst 28187 14339 28188 28243 28247
subst 28187 28188 28189 28232 28248
subst 28185 25 5 28186 28249
mp 185 28184 28250
intro 28251
mp 24340 2578 28252
intro 28253
gen 28254
mp 122 2578 28255
intro 28256
dne 28257
intro 28258
gen 28259
gen 28260
mp 191 28183 28261
intro 28262
spec 145 1 2578
+ 128 5
= 28265 18
= 12489 128
= 9641 127
imp 28267 28268
= 9508 8
= 9507 5
imp 28270 28271
all 28272
spec 40 128 2578
spec 28273 17 28274
spec 28269 5 28275
+ 9641 17
= 28277 1
+ 1 400
+ 148 5
= 1 28280
= 28280 1
+ 306 5
= 28283 1
+ 5 9827
spec 32 127 12041
+ 17 9641
= 28287 25
refl 12023
law 28289
subst 28288 128 9827 27813 28290
+ 17 143
= 26486 28292
spec 11681 127 11682
spec 28293 1 28294
subst 28284 12023 28285 28291 28295
subst 28284 28285 28279 28286 28296
= 28280 13
refl 174
law 28299
subst 28298 150 400 25936 28300
subst 28282 26477 28279 28297 28301
subst 28281 174 28279 28302 28300
+ 9827 5
+ 26401 17
= 28305 1
+ 1 150
+ 5 148
= 28308 8
refl 28307
law 28310
subst 28309 150 400 25936 28311
+ 26401 1
= 28313 12192
spec 22 127 11724
spec 28314 5 28315
subst 28306 28307 28279 28312 28316
= 28277 42
refl 28265
law 28319
subst 28318 128 9827 27813 28320
subst 28278 28304 28279 28317 28321
subst 28278 28279 174 28303 28322
subst 28278 174 18 2578 28323
mp 28266 28276 28324
mp 129 28264 28325
intro 28326
mp 147 2578 28327
intro 28328
gen 28329
mp 177 2578 28330
intro 28331
dne 28332
intro 28333
gen 28334
gen 28335
gen 28336
mp 182 28263 28337
intro 28338
= 21283 161
imp 28340 89
all 28341
imp 28342 89
+ 17599 1
= 28344 1524
imp 28345 89
all 28346
imp 28347 89
+ 12400 336
+ 1524 28349
= 28350 161
spec 28346 28349 2578
+ 1247 64
+ 17599 28353
= 28354 2322
= 1 11567
refl 1883
law 28357
subst 28356 1883 142 2578 28358
subst 10858 142 1883 28359 10860
* 11567 5
+ 1247 28361
+ 17599 28362
* 11567 1
= 28363 28364
= 1 9641
refl 128
law 28367
subst 28366 128 17 2578 28368
subst 608 17 128 28369 7357
= 28363 1
+ 12400 2162
+ 7120 28372
+ 64 28373
* 1883 128
* 11567 9641
= 1 28376
= 28376 1
* 26408 9827
+ 17 438
* 28380 26401
= 28381 1
+ 64 12400
+ 7120 2162
+ 28383 28384
+ 12423 1247
+ 2202 8389
+ 28386 28387
= 28388 1
+ 12400 28384
+ 64 28390
+ 1247 28387
+ 12423 28392
= 28393 12440
+ 1247 11651
+ 2202 13773
= 28395 28396
spec 14822 7120 14823
spec 28397 2162 28398
refl 28391
law 28400
subst 28394 28390 28373 28399 28401
+ 28386 1
= 28403 27835
spec 12556 12400 12557
spec 28404 28384 28405
subst 28389 28391 28374 28402 28406
* 5 9827
* 307 9827
+ 28408 28409
* 17 26401
* 438 26401
+ 28411 28412
= 28413 1
+ 28383 28409
+ 28386 28412
= 28416 28403
= 28412 1
+ 311 1524
+ 439 17599
= 28420 1
+ 7120 1524
+ 2202 17599
= 28423 11651
refl 28422
law 28425
subst 28424 1524 2162 19390 28426
+ 1 17599
= 28420 28428
refl 28419
law 28430
subst 28429 311 7120 12258 28431
subst 28421 28422 28384 28427 28432
spec 27451 1 27452
spec 17004 127 28434
subst 28418 28419 28384 28433 28435
refl 28415
law 28437
subst 28417 28409 28384 28436 28438
+ 1 28412
= 28413 28440
= 28411 1
+ 59 12400
+ 69 1247
= 28444 14642
refl 28443
law 28446
subst 28445 59 64 6712 28447
spec 11791 1 11792
spec 72 127 28449
subst 28442 28443 28383 28448 28450
refl 28410
law 28452
subst 28441 28408 28383 28451 28453
subst 28414 28415 28385 28439 28454
* 28380 1
+ 70 441
= 28456 28457
* 150 1
+ 271 59
= 28459 28460
all 28461
spec 80 5 2578
spec 28462 307 28463
spec 28458 9827 28464
subst 28382 28410 28385 28455 28465
subst 28382 28385 28374 28407 28466
* 26408 128
* 28380 9641
= 28469 28456
refl 28468
law 28471
subst 28470 128 9827 27813 28472
* 1 9641
= 28376 28474
spec 11885 5 11886
refl 28375
law 28477
subst 28475 1883 26408 28476 28478
subst 28378 28468 28379 28473 28479
subst 28378 28379 28374 28467 28480
subst 28377 28375 28374 28481 28478
+ 7120 12400
+ 64 28483
+ 2162 28484
+ 2202 1247
+ 12423 28486
+ 8389 28487
= 28488 1
+ 2162 28483
+ 64 28490
+ 8389 28486
+ 12423 28492
= 28493 12440
= 28492 1
+ 2162 12400
+ 7120 28496
+ 8389 1247
+ 2202 28498
= 28499 11651
+ 8389 1
+ 1 8389
= 28501 28502
spec 15 2162 2578
spec 28503 12400 28504
refl 28497
law 28506
subst 28500 28496 28372 28505 28507
+ 8389 11651
+ 2202 28501
= 28509 28510
+ 8416 8
+ 8416 1
+ 5 28513
= 28512 28514
all 28515
spec 34 2162 2578
spec 28516 7120 28517
spec 28511 12400 28518
subst 28495 28497 28373 28508 28519
refl 28491
law 28521
subst 28494 28490 28373 28520 28522
+ 8389 12440
+ 12423 28501
= 28524 28525
spec 28516 64 28517
spec 28526 28483 28527
subst 28489 28491 28374 28523 28528
* 1883 1
+ 12400 28530
+ 2162 28531
+ 8389 28362
= 28533 28501
= 28362 1
+ 64 7120
+ 12400 28536
+ 12423 2202
+ 1247 28538
= 28539 1
+ 12400 7120
+ 64 28541
+ 1247 2202
+ 12423 28543
= 28544 12440
spec 14643 7120 14644
refl 28542
law 28547
subst 28545 28541 28483 28546 28548
spec 27836 7120 27837
subst 28540 28542 28484 28549 28550
= 28362 13773
= 28361 1
* 26408 1
* 28380 5
= 28555 1
+ 59 311
+ 69 439
= 28558 1
+ 64 311
+ 12423 439
= 28561 12440
refl 28560
law 28563
subst 28562 311 7120 12258 28564
= 28558 12262
refl 28557
law 28567
subst 28566 59 64 6712 28568
subst 28559 28560 28536 28565 28569
spec 28458 1 28464
subst 28556 28557 28536 28570 28571
= 28361 64
refl 28530
law 28574
subst 28573 1883 26408 28476 28575
subst 28553 28554 28536 28572 28576
refl 28531
law 28578
subst 28552 28530 28536 28577 28579
subst 28535 28537 28484 28551 28580
refl 28532
law 28582
subst 28534 28531 28484 28581 28583
+ 1 28362
= 28363 28585
+ 1524 28531
refl 28587
law 28588
subst 28586 1524 2162 19390 28589
subst 28371 28532 28485 28584 28590
subst 28371 28485 28374 28529 28591
subst 28371 28374 28375 28482 28592
subst 28365 128 17 28370 28593
subst 28355 1883 142 28360 28594
mp 28351 28352 28595
intro 28596
mp 28348 2578 28597
intro 28598
gen 28599
mp 131 2578 28600
intro 28601
dne 28602
mp 28343 2578 28603
intro 28604
gen 28605
mp 146 2578 28606
intro 28607
dne 28608
intro 28609
intro 28610
gen 28611
gen 28612
gen 28613
gen 28614
mp 173 28339 28615
intro 28616
+ 18634 1
= 28618 148
imp 28619 89
all 28620
imp 28621 89
+ 18653 1
= 28623 18634
imp 28624 89
all 28625
imp 28626 89
+ 18634 8
= 28628 148
spec 28625 8 2578
+ 18653 18
= 28631 9827
= 28631 26622
= 28631 1
+ 5 26864
+ 1 28635
+ 1883 128
+ 11567 9641
= 1 28638
= 28638 1
+ 26408 9827
+ 28380 26401
= 28642 1
+ 1 26864
+ 5 28644
spec 32 26864 12041
+ 307 9827
+ 5 28647
+ 438 26401
+ 17 28649
= 28650 25
= 28649 1
+ 1 18634
+ 5 18653
= 28654 8
spec 11885 127 11886
refl 28653
law 28657
subst 28655 18634 26864 28656 28658
+ 1914 8
+ 5 7876
= 28660 28661
all 28662
spec 34 307 2578
spec 28663 1 28664
spec 25619 127 28665
subst 28652 28653 28644 28659 28666
refl 28648
law 28668
subst 28651 28647 28644 28667 28669
+ 28380 1
+ 17 9569
= 28671 28672
spec 11681 307 11682
spec 28673 9827 28674
subst 28643 28648 28645 28670 28675
subst 28643 28645 28636 28646 28676
+ 26408 128
+ 28380 9641
= 28679 28671
refl 28678
law 28681
subst 28680 128 9827 27813 28682
+ 1 9641
= 28638 28684
refl 28637
law 28686
subst 28685 1883 26408 28476 28687
subst 28640 28678 28641 28683 28688
subst 28640 28641 28636 28677 28689
subst 28639 28637 28636 28690 28687
+ 26864 13
+ 26874 11733
= 28693 1
+ 1 26408
+ 127 28695
+ 5 28380
+ 142 28697
= 28698 1
+ 127 26408
+ 1 28700
+ 142 28380
+ 5 28702
= 28703 8
+ 142 25
= 28705 28292
spec 12183 5 12184
spec 28706 307 28707
refl 28701
law 28709
subst 28704 28700 28635 28708 28710
spec 12193 26408 12194
subst 28699 28701 28636 28711 28712
+ 307 13
+ 127 28714
+ 438 11733
+ 142 28716
= 28717 143
= 28716 1
+ 1 1883
+ 5 11567
= 28721 8
refl 28720
law 28723
subst 28722 1883 26408 28476 28724
spec 25619 5 28665
subst 28719 28720 28695 28725 28726
refl 28715
law 28728
subst 28718 28714 28695 28727 28729
+ 26874 1
+ 142 9569
= 28731 28732
= 27215 12180
all 28734
spec 23 127 2578
spec 28735 307 28736
spec 28733 13 28737
subst 28694 28715 28696 28730 28738
subst 28694 28696 28636 28713 28739
+ 26864 8
+ 26874 18
= 28742 28731
refl 28741
law 28744
subst 28743 8 13 11983 28745
+ 1 18
= 28631 28747
refl 28628
law 28749
subst 28748 18634 26864 28656 28750
subst 28634 28741 28692 28746 28751
subst 28634 28692 28636 28740 28752
subst 28634 28636 28637 28691 28753
subst 28633 128 17 28370 28754
subst 28632 1883 142 28360 28755
mp 28629 28630 28756
intro 28757
mp 28627 2578 28758
intro 28759
gen 28760
mp 131 2578 28761
intro 28762
dne 28763
mp 28622 2578 28764
intro 28765
gen 28766
mp 146 2578 28767
intro 28768
dne 28769
intro 28770
intro 28771
gen 28772
gen 28773
gen 28774
gen 28775
mp 160 28617 28776
intro 28777
= 12191 17
spec 24330 8 2578
+ 307 18
= 28781 1
= 28781 13
= 1 9507
subst 28784 9641 127 2578 9648
subst 7368 127 9641 28785 7370
+ 1 26401
+ 9507 5
= 1 28788
= 28788 1
+ 9824 5
= 28791 1
+ 5 10892
spec 32 142 12041
+ 17 1883
= 28795 25
spec 11948 1 11949
refl 12192
law 28798
subst 28796 143 10892 28797 28799
+ 17 9557
= 26498 28801
spec 11681 142 11682
spec 28802 1 28803
subst 28792 12192 28793 28800 28804
subst 28792 28793 28787 28794 28805
= 28788 13
spec 11948 5 11949
refl 12489
law 28809
subst 28807 9641 26401 28808 28810
subst 28790 28313 28787 28806 28811
subst 28789 12489 28787 28812 28810
+ 142 13
+ 307 11733
= 28815 1
+ 5 9507
= 28817 8
refl 28684
law 28819
subst 28818 9641 26401 28808 28820
spec 25620 1 25621
spec 12182 5 28822
subst 28816 28684 28787 28821 28823
= 28781 9557
refl 12191
law 28826
subst 28825 8 13 11983 28827
subst 28782 28814 28787 28824 28828
subst 28782 28787 12489 28813 28829
subst 28783 9641 127 28786 28830
subst 28782 128 17 28370 28831
mp 28779 28780 28832
intro 28833
mp 24332 2578 28834
intro 28835
gen 28836
mp 131 2578 28837
intro 28838
dne 28839
mp 11238 2578 28840
intro 28841
gen 28842
mp 131 2578 28843
intro 28844
dne 28845
intro 28846
intro 28847
gen 28848
gen 28849
gen 28850
mp 141 28778 28851
intro 28852
= 14352 1
spec 121 0 2578
= 14354 1
subst 28856 5 1 2578 14358
mp 28854 28855 28857
intro 28858
intro 28859
gen 28860
gen 28861
mp 126 28853 28862
intro 28863
= 14379 208
spec 115 51 2578
= 1 6
subst 28867 208 246 14398 28125
subst 14383 246 208 28868 14381
mp 28865 28866 28869
intro 28870
gen 28871
mp 118 28864 28872
intro 28873
spec 110 1 2578
mp 3 28875 24215
intro 28876
gen 28877
mp 113 28874 28878
intro 28879
= 14384 1
spec 105 0 2578
mp 28881 28882 14388
intro 28883
gen 28884
mp 108 28880 28885
intro 28886
= 18498 0
spec 100 0 2578
mul0 1
law 28890
mp 28888 28889 28891
intro 28892
gen 28893
mp 103 28887 28894
intro 28895
spec 95 1 2578
mp 56 28897 12332
intro 28898
gen 28899
mp 98 28896 28900
intro 28901
spec 90 51 2578
mp 53 28903 11836
intro 28904
gen 28905
mp 93 28902 28906
intro 28907
* 69 208
* 17 236
= 28909 28910
imp 84 28911
all 28912
* 59 0
* 5 18498
= 28914 28915
ind 84
* 69 0
= 28918 1
= 18239 70
= 1 18247
refl 18498
law 28922
subst 28921 18498 0 28891 28923
refl 18247
law 28925
subst 28920 0 18498 28924 28926
= 1 18239
subst 28928 18247 0 18266 28926
subst 20657 18247 28915 28927 28929
mul0 59
law 28931
subst 28919 0 28915 28930 28932
mp 28916 28917 28933
* 576 6
= 28935 1
+ 82 69
* 576 5
+ 28938 576
= 28939 1
+ 83 69
+ 15070 576
= 28942 1
+ 59 5
* 17 28944
+ 69 17
* 127 28946
= 28947 271
= 1 27712
mulS 5 1
law 28950
refl 236
law 28952
subst 28949 236 28944 28951 28953
refl 28945
law 28955
subst 28948 28944 236 28954 28956
= 1 28947
* 127 551
+ 15070 271
= 28959 28960
spec 12622 59 12623
spec 28961 5 28962
subst 28958 28945 28941 28963 28956
subst 28943 28945 28910 28957 28964
= 28939 14133
refl 28937
law 28967
subst 28966 82 83 2578 28968
subst 28940 28941 28910 28965 28969
mulS 69 1
law 28971
subst 28936 28937 28910 28970 28972
intro 28973
gen 28974
mp 28913 28934 28975
gen 28976
gen 28977
mp 87 28908 28978
intro 28979
* 366 5
= 28981 1
* 5 366
= 28983 1
+ 6709 64
+ 12400 12423
= 28986 1
+ 70 64
+ 163 12423
= 28989 1054
spec 66 1 2578
spec 65 5 28991
refl 28988
law 28993
subst 28990 64 59 28992 28994
= 28986 27789
spec 65 17 28991
refl 28985
law 28998
subst 28996 6709 70 28997 28999
subst 28987 28988 77 28995 29000
* 5 128
+ 12400 59
= 29002 29003
spec 73 17 11828
spec 29004 5 29005
subst 28984 28985 77 29001 29006
* 366 1
* 1 366
= 29008 29009
spec 66 18 2578
spec 29010 1 29011
subst 28982 18392 77 29007 29012
gen 29013
gen 29014
gen 29015
mp 81 28980 29016
intro 29017
* 17 27914
+ 69 235
= 29019 29020
imp 72 29021
all 29022
* 5 14384
+ 59 18247
= 29024 29025
ind 72
* 17 14352
= 29028 1
= 69 1
+ 59 0
+ 69 0
= 29032 551
refl 29031
law 29034
subst 29033 0 18247 28929 29035
= 1 29032
add0 59
law 29038
subst 29037 29031 59 29039 29035
subst 29030 29031 29025 29036 29040
= 29028 70
refl 29024
law 29043
subst 29042 14384 1 14388 29044
subst 29029 59 29025 29041 29045
mp 29026 29027 29046
* 127 27929
= 29048 1
* 17 9
* 127 27927
= 29051 1
+ 68 17
* 127 18
+ 29054 127
= 29055 1
+ 71 17
+ 576 163
+ 29058 127
= 29059 1
+ 70 17
+ 69 29061
+ 163 127
+ 576 29063
= 29064 577
mulS 17 1
law 29066
subst 27634 235 29061 29067 27636
refl 29062
law 29069
subst 29065 29061 235 29068 29070
+ 29058 1
+ 576 1054
= 29072 29073
+ 21496 1
+ 719 8
= 29075 29076
all 29077
spec 23 69 2578
spec 29078 70 29079
spec 29074 17 29080
subst 29060 29062 29020 29071 29081
= 29055 9827
refl 29053
law 29084
subst 29083 68 71 2578 29085
subst 29056 29057 29020 29082 29086
mulS 17 8
law 29088
subst 29052 29053 29020 29087 29089
= 29048 271
refl 29019
law 29092
subst 29091 27914 9 27932 29093
subst 29049 29050 29020 29090 29094
intro 29095
gen 29096
mp 29023 29047 29097
gen 29098
gen 29099
mp 75 29018 29100
intro 29101
= 236 15921
imp 65 29103
all 29104
= 18498 48
ind 65
= 18247 1
subst 29108 0 48 21446 28891
mp 29106 29107 29109
= 27712 1
= 28946 1
+ 64 5
* 6 17
= 1 29114
spec 62 1 2578
spec 61 5 29116
refl 15921
law 29118
subst 29115 15921 29113 29117 29119
= 28946 42
refl 28944
law 29122
subst 29121 59 64 2578 29123
subst 29112 29113 15921 29120 29124
subst 29111 28944 15921 29125 28951
intro 29126
gen 29127
mp 29105 29110 29128
gen 29129
mp 67 29102 29130
intro 29131
* 6 208
+ 236 208
= 29133 29134
imp 61 29135
all 29136
+ 18498 0
= 25323 29138
ind 61
= 25327 1
= 1 23585
add0 18498
law 29143
refl 29138
law 29145
subst 29142 29138 18498 29144 29146
subst 20657 18498 29138 29147 28924
subst 29141 0 29138 29148 25331
mp 29139 29140 29149
* 183 6
= 29151 1
+ 14607 183
= 29153 1
+ 60 6
+ 69 5
+ 29156 183
= 29157 1
+ 60 5
s 29159
+ 29156 17
s 29161
= 29162 1
+ 28944 1
s 29164
+ 28946 5
s 29166
= 29167 1
+ 28944 208
+ 28946 6
= 29170 28149
refl 29169
law 29172
subst 29171 28944 236 28954 29173
= 1 29170
addS 28944 1
law 29176
subst 29175 29169 29165 29177 29173
subst 29168 29169 29134 29174 29178
= 29162 208
+ 29156 1
+ 551 5
= 29181 29182
+ 1853 1
+ 577 5
= 29184 29185
all 29186
spec 29 59 2578
spec 29187 1 29188
spec 29183 5 29189
refl 29160
law 29191
subst 29180 29159 29164 29190 29192
subst 29163 29165 29134 29179 29193
addS 60 5
law 29195
subst 29158 29160 29134 29194 29196
= 29153 28153
subst 29198 58 60 2578 25448
subst 29154 29155 29134 29197 29199
mulS 6 1
law 29201
subst 29152 25446 29134 29200 29202
intro 29203
gen 29204
mp 29137 29150 29205
gen 29206
mp 63 29132 29207
intro 29208
* 51 208
= 29210 208
imp 56 29211
all 29212
* 51 0
= 29214 0
ind 56
mul0 51
law 29217
mp 29215 29216 29218
* 51 6
= 29220 1
+ 55 51
+ 1657 51
= 29223 1
+ 55 0
s 29225
+ 1657 0
s 29227
= 29228 1
s 55
= 1658 208
refl 29230
law 29232
subst 29231 55 1 2578 29233
= 29228 208
add0 55
law 29236
refl 29226
law 29238
subst 29235 29225 55 29237 29239
subst 29229 29230 208 29234 29240
addS 55 0
law 29242
subst 29224 29226 208 29241 29243
mulS 51 1
law 29245
subst 29221 29222 208 29244 29246
intro 29247
gen 29248
mp 29213 29219 29249
mp 57 29209 29250
intro 29251
= 2397 1
+ 18498 1
+ 18247 5
= 29255 1
= 29255 13
refl 29254
law 29258
subst 29257 18498 0 28891 29259
subst 29256 2 1 24215 29260
mulS 1 0
law 29262
subst 29253 29254 1 29261 29263
gen 29264
mp 54 29252 29265
intro 29266
* 0 208
= 29268 0
imp 49 29269
all 29270
* 0 0
= 29272 0
ind 49
mul0 0
law 29275
mp 29273 29274 29276
* 0 6
= 29278 1
+ 48 0
+ 782 0
= 29281 1
add0 48
law 29283
subst 29282 48 0 2578 29284
mulS 0 1
law 29286
subst 29279 29280 0 29285 29287
intro 29288
gen 29289
mp 29271 29277 29290
mp 50 29267 29291
intro 29292
= 128 25
imp 29294 10889
= 143 8
imp 29296 23668
all 29297
spec 40 17 2578
spec 29298 5 29299
spec 29295 1 29300
= 400 1
spec 14 5 14380
subst 29302 13 8 29303 2578
subst 26644 42 8 29304 25658
mp 36 29301 29305
intro 29306
gen 29307
gen 29308
gen 29309
mp 47 29293 29310
intro 29311
+ 17 208
= 29313 27914
imp 29314 37
imp 38 29315
all 29316
= 14352 14384
imp 29318 119
ind 38
subst 28856 14384 1 14388 2578
subst 735 14352 1 29321 26748
intro 29322
mp 29319 29320 29323
= 28189 9
inj 25 8
law 29326
+ 127 6
= 29328 1
subst 29329 27914 9 27932 2578
= 1 29328
addS 17 1
law 29332
refl 29313
law 29334
subst 29331 29313 28189 29333 29335
subst 28191 29313 9 29330 29336
mp 29325 29327 29337
mp 36 2578 29338
intro 29339
intro 29340
gen 29341
mp 29317 29324 29342
gen 29343
gen 29344
mp 41 29312 29345
intro 29346
+ 127 18
= 29348 1
+ 366 5
= 29350 1
= 383 12467
spec 11681 17 11682
spec 29352 1 29353
= 29350 13
refl 19
law 29356
subst 29355 18 11733 26463 29357
subst 29351 18263 31 29354 29358
= 1 29350
+ 366 1
= 29361 12466
spec 12491 5 12492
spec 29362 1 29363
subst 29360 19 20 29364 29357
subst 29349 19 31 29359 29365
gen 29366
gen 29367
gen 29368
mp 35 29347 29369
intro 29370
+ 17 13
+ 150 17
= 1 29373
spec 12491 1 12492
spec 11680 5 29375
refl 26
law 29377
subst 29374 26 29372 29376 29378
= 29348 128
refl 20
law 29381
subst 29380 8 13 11983 29382
subst 29349 29372 26 29379 29383
subst 29351 20 26 29384 29364
gen 29385
gen 29386
gen 29387
mp 30 29371 29388
intro 29389
+ 18 208
+ 17 27914
= 29391 29392
imp 21 29393
all 29394
+ 8 0
+ 5 14384
= 29396 29397
ind 21
+ 18 0
= 29400 1
= 18 25
= 1 14352
refl 14384
law 29404
subst 29403 14384 1 14388 29405
subst 29402 1 14384 29406 26750
add0 8
law 29408
subst 29401 8 29397 29407 29409
mp 29398 29399 29410
+ 366 6
= 29412 1
s 19
s 29350
= 29415 1
s 20
s 29348
= 29418 1
+ 17 9
+ 127 27927
= 29421 128
refl 29420
law 29423
subst 29422 9 27914 27935 29424
= 1 29421
addS 17 8
law 29427
subst 29426 29420 29417 29428 29424
subst 29419 29420 29392 29425 29429
= 29415 208
refl 29414
law 29432
subst 29431 19 20 2578 29433
subst 29416 29417 29392 29430 29434
addS 18 1
law 29436
subst 29413 29414 29392 29435 29437
intro 29438
gen 29439
mp 29395 29411 29440
gen 29441
gen 29442
mp 24 29390 29443
intro 29444
= 27914 14322
imp 14 29446
all 29447
= 14384 2
ind 14
= 1 27205
refl 2
law 29452
subst 29451 2 1 24215 29453
subst 28854 1 2 29454 14388
mp 29449 29450 29455
s 13
= 1 14325
spec 11 1 2578
spec 10 5 29459
subst 29458 14322 29457 29460 14400
= 27927 208
refl 9
law 29463
subst 29462 8 13 2578 29464
subst 27928 29457 14322 29461 29465
subst 28161 9 14322 29466 27932
intro 29467
gen 29468
mp 29448 29456 29469
gen 29470
mp 16 29445 29471
intro 29472
+ 6 208
s 27914
= 29474 29475
imp 10 29476
all 29477
+ 208 0
= 29479 14385
ind 10
+ 6 0
= 29482 1
subst 28103 1 14384 29406 28125
add0 208
law 29485
subst 29483 208 14385 29484 29486
mp 29480 29481 29487
+ 183 6
= 29489 1
s 7
s 14328
= 29492 1
s 9
s 27927
= 29495 208
refl 29494
law 29497
subst 29496 9 27914 27935 29498
= 29492 208
refl 29491
law 29501
subst 29500 7 9 2578 29502
subst 29493 29494 29475 29499 29503
addS 6 1
law 29505
subst 29490 29491 29475 29504 29506
intro 29507
gen 29508
mp 29478 29488 29509
gen 29510
mp 12 29473 29511
intro 29512
+ 0 208
= 29514 208
imp 3 29515
all 29516
= 23590 0
ind 3
mp 29518 29519 23592
+ 0 6
= 29521 1
s 2
s 27205
= 29524 208
refl 29523
law 29526
subst 29525 2 1 2578 29527
addS 0 1
law 29529
subst 29522 29523 208 29528 29530
intro 29531
gen 29532
mp 29517 29520 29533
mp 4 29513 29534"
run_cmd PeanisMeta.Checked.install ``target ``certificate `CyclicOddDoublePA.Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n1 * n2) + (((Nat.succ (Nat.succ 0)) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (((Nat.succ (Nat.succ 0)) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n1 + (n0 * n5)) = (n3 + (n0 * n6))) → False)) → False) → False)) → False) → (n1 = n3)))))))) → ((((∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (((Nat.succ (Nat.succ 0)) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((n3 + (n0 * n5)) = (n1 + (n0 * n6))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n0 * n5)) = (n2 + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → ((((((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (((Nat.succ (Nat.succ 0)) * n0) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (((Nat.succ (Nat.succ 0)) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (((Nat.succ (Nat.succ 0)) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ 0)) * n0) * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (((Nat.succ (Nat.succ 0)) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ 0)) * n0) * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n3 + (n0 * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, ((((n1 * n2) + (((Nat.succ (Nat.succ 0)) * n0) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n4))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, ((((n3 * n4) + (((Nat.succ (Nat.succ 0)) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (((Nat.succ (Nat.succ 0)) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ 0)) * n0) * n8))) → False)) → False) → False)) → False) → False)) → False) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (((Nat.succ (Nat.succ 0)) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ 0)) * n0) * n8))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False)))) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (n0 = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n1) + n5) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n1 * n2) + (((Nat.succ (Nat.succ 0)) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n6))))))) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (((Nat.succ (Nat.succ 0)) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n6))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((n1 + (n0 * n5)) = (n3 + (n0 * n6))))) → (n1 = n3)))))))) ∧ ((∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))))))) → (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (((Nat.succ (Nat.succ 0)) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n6))))))) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, ((n3 + (n0 * n5)) = (n1 + (n0 * n6))))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n0 * n5)) = (n2 + (n0 * n6)))))))))))) ∧ (((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (((Nat.succ (Nat.succ 0)) * n0) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n4))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (((Nat.succ (Nat.succ 0)) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (((Nat.succ (Nat.succ 0)) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ 0)) * n0) * n8)))))) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (((Nat.succ (Nat.succ 0)) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ 0)) * n0) * n8))))))))))))))) → (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8)))))) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8)))))))))))))))) ∧ ((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (n0 * n3)) = ((Nat.succ 0) + (n0 * n4))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8)))))) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n3 + (n0 * n8))))))))))))))) → (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ n1) + n3) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ ((∃ n3 : Nat, (((Nat.succ n2) + n3) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n3 : Nat, (∃ n4 : Nat, (((n1 * n2) + (((Nat.succ (Nat.succ 0)) * n0) * n3)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n4))))))) ∧ (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n5 : Nat, (∃ n6 : Nat, (((n3 * n4) + (((Nat.succ (Nat.succ 0)) * n0) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ 0)) * n0) * n6))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (((Nat.succ (Nat.succ 0)) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ 0)) * n0) * n8)))))) → False) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n2)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n2))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (((Nat.succ (Nat.succ 0)) * n0) * n7)) = (n3 + (((Nat.succ (Nat.succ 0)) * n0) * n8))))))))))))))))))))) :=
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

end CyclicOddDoublePA
