-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact Replay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

namespace CassiniPA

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
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
s 1
+ 22 2
* 22 4
s 24
= 23 25
imp 26 8
all 27
imp 28 8
* 2 25
+ 30 1
= 12 31
imp 32 8
all 33
imp 34 8
imp 35 8
imp 29 36
imp 37 8
v n3
s 39
s 40
+ 41 2
v n8
= 42 43
imp 44 8
all 45
imp 46 8
s 12
+ 48 2
v n4
* 40 50
s 51
= 49 52
imp 53 8
all 54
imp 55 8
v n5
* 2 52
+ 58 12
= 57 59
imp 60 8
all 61
imp 62 8
imp 63 8
imp 56 64
imp 65 8
s 4
+ 67 2
* 41 50
s 69
= 68 70
imp 71 8
all 72
imp 73 8
* 2 70
+ 75 4
= 57 76
imp 77 8
all 78
imp 79 8
imp 80 8
imp 74 81
imp 82 8
+ 12 4
s 84
+ 85 2
s 41
* 87 50
s 88
= 86 89
imp 90 8
all 91
imp 92 8
* 2 89
+ 94 84
= 57 95
imp 96 8
all 97
imp 98 8
imp 99 8
imp 93 100
imp 101 8
imp 83 102
imp 66 103
imp 47 104
all 105
all 106
all 107
s 50
+ 109 2
s 57
* 111 4
s 112
= 110 113
imp 114 8
all 115
imp 116 8
* 2 113
+ 118 50
= 12 119
imp 120 8
all 121
imp 122 8
imp 123 8
imp 117 124
imp 125 8
imp 126 8
imp 108 127
imp 128 8
imp 129 8
imp 38 130
imp 131 8
imp 132 8
imp 21 133
imp 134 8
imp 135 8
all 136
imp 137 8
imp 138 8
all 139
imp 140 8
s 43
= 42 142
imp 143 8
all 144
imp 145 8
imp 146 104
all 147
all 148
all 149
+ 40 2
s 111
* 152 4
s 153
= 151 154
imp 155 8
all 156
imp 157 8
* 2 154
+ 159 39
= 12 160
imp 161 8
all 162
imp 163 8
imp 164 8
imp 158 165
imp 166 8
imp 167 8
imp 150 168
imp 169 8
imp 170 8
imp 38 171
imp 172 8
imp 173 8
imp 21 174
imp 175 8
imp 176 8
all 177
imp 178 8
imp 179 8
all 180
imp 181 8
+ 2 2
= 39 183
imp 184 8
all 185
imp 186 8
* 2 2
* 4 2
* 4 4
+ 189 190
+ 191 1
= 188 192
imp 187 193
imp 187 8
+ 188 1
= 196 191
imp 195 197
imp 198 8
imp 194 199
imp 200 8
imp 182 201
imp 141 202
all 203
all 204
all 205"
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
= 7 17
imp 221 89
all 222
imp 223 89
imp 205 224
all 225
all 226
s 132
+ 228 1
v n5
s 230
= 229 231
imp 232 89
all 233
imp 234 89
* 228 5
+ 236 117
= 237 230
* 228 1
+ 239 17
= 240 230
imp 241 209
imp 238 242
imp 235 243
all 244
all 245
all 246
all 247
all 248
all 249
s 117
= 174 251
imp 252 89
all 253
imp 254 89
* 251 1
+ 256 17
= 257 132
imp 258 89
all 259
imp 260 89
imp 261 89
imp 255 262
imp 263 89
= 7 251
imp 265 89
all 266
imp 267 89
+ 256 5
= 269 132
imp 270 89
all 271
imp 272 89
imp 273 89
imp 268 274
imp 275 89
imp 276 109
imp 264 277
all 278
all 279
all 280
all 281
* 173 117
s 283
= 7 284
imp 285 89
all 286
imp 287 89
* 1 284
+ 289 5
= 132 290
imp 291 89
all 292
imp 293 89
imp 294 89
imp 288 295
imp 296 89
* 284 1
+ 298 5
= 299 132
imp 300 89
all 301
imp 302 89
imp 303 89
imp 288 304
imp 305 89
imp 297 306
all 307
all 308
all 309
all 310
* 251 132
s 312
= 174 313
imp 314 89
all 315
imp 316 89
* 1 313
+ 318 17
= 230 319
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
= 7 313
imp 327 89
all 328
imp 329 89
+ 318 5
= 230 331
imp 332 89
all 333
imp 334 89
imp 335 89
imp 330 336
imp 337 89
imp 338 109
imp 326 339
all 340
all 341
all 342
all 343
all 344
+ 51 1
* 51 5
s 347
= 346 348
imp 349 89
all 350
imp 351 89
* 1 348
+ 353 0
= 17 354
imp 355 89
all 356
imp 357 89
imp 358 89
imp 352 359
imp 360 89
s 51
+ 362 1
* 362 5
s 364
= 363 365
imp 366 89
all 367
imp 368 89
* 1 365
+ 370 51
= 17 371
imp 372 89
all 373
imp 374 89
imp 375 89
imp 369 376
imp 377 89
s 251
+ 379 1
= 380 0
imp 381 89
all 382
imp 383 89
* 379 132
s 385
= 7 386
imp 387 89
all 388
imp 389 89
* 1 386
+ 391 5
= 230 392
imp 393 89
all 394
imp 395 89
imp 396 89
imp 390 397
imp 398 89
s 18
+ 400 1
s 379
* 402 132
s 403
= 401 404
imp 405 89
all 406
imp 407 89
* 1 404
+ 409 18
= 230 410
imp 411 89
all 412
imp 413 89
imp 414 89
imp 408 415
imp 416 89
imp 399 417
imp 326 418
imp 384 419
all 420
all 421
all 422
+ 251 1
= 424 348
imp 425 89
all 426
imp 427 89
+ 353 117
= 17 429
imp 430 89
all 431
imp 432 89
imp 433 89
imp 428 434
imp 435 89
imp 436 89
imp 423 437
imp 438 89
imp 439 89
imp 378 440
imp 441 89
imp 442 89
imp 361 443
imp 444 89
imp 445 89
all 446
imp 447 89
imp 448 89
all 449
imp 450 89
imp 451 196
all 452
= 380 51
imp 454 89
all 455
imp 456 89
imp 457 419
all 458
all 459
all 460
= 424 365
imp 462 89
all 463
imp 464 89
+ 370 117
= 17 466
imp 467 89
all 468
imp 469 89
imp 470 89
imp 465 471
imp 472 89
imp 473 89
imp 461 474
imp 475 89
imp 476 89
imp 378 477
imp 478 89
imp 479 89
imp 361 480
imp 481 89
imp 482 89
all 483
imp 484 89
imp 485 89
all 486
imp 487 89
= 1 51
imp 488 489
all 490
imp 361 89
imp 423 492
imp 493 89
imp 494 89
imp 378 495
imp 496 89
imp 497 89
imp 361 498
imp 499 89
imp 500 89
all 501
imp 502 89
imp 503 89
all 504
imp 505 89
= 346 6
imp 507 89
all 508
imp 509 89
all 510
imp 378 89
imp 461 512
imp 513 89
imp 514 89
imp 378 515
imp 516 89
imp 517 89
imp 361 518
imp 519 89
imp 520 89
all 521
imp 522 89
imp 523 89
all 524
imp 525 89
= 269 17
imp 527 89
all 528
imp 529 89
imp 530 89
imp 268 531
imp 532 89
imp 533 89
all 534
imp 535 89
all 536
all 537
imp 306 297
all 539
all 540
all 541
all 542
imp 297 89
all 544
imp 545 89
all 546
all 547
all 548
= 346 17
imp 550 89
all 551
imp 552 89
= 346 5
imp 554 89
all 555
imp 556 89
= 346 69
imp 558 89
all 559
imp 560 89
imp 557 561
imp 553 562
all 563
all 564
* 117 1
= 566 17
imp 567 89
all 568
imp 569 89
= 566 69
imp 571 89
all 572
imp 573 89
imp 570 574
all 575
all 576
all 577
imp 178 113
all 579
all 580
= 25 69
imp 582 89
all 583
imp 584 89
imp 557 585
all 586
all 587
= 8 117
imp 589 89
all 590
imp 591 89
= 59 17
imp 593 89
all 594
imp 595 89
imp 592 596
imp 557 597
all 598
imp 126 89
imp 599 600
imp 601 89
imp 602 89
imp 557 603
imp 604 89
imp 605 89
all 606
imp 607 89
all 608
all 609
imp 557 202
all 611
* 5 5
* 5 613
s 614
= 58 615
imp 616 89
all 617
imp 618 89
imp 557 619
all 620
* 117 17
* 622 59
* 153 70
= 623 624
all 625
all 626
all 627
all 628
= 346 132
imp 630 89
all 631
imp 632 89
= 8 132
imp 634 89
all 635
imp 636 89
= 59 230
imp 638 89
all 639
imp 640 89
imp 637 641
imp 557 642
all 643
= 25 117
imp 645 89
all 646
imp 647 89
* 173 230
s 649
* 650 5
* 251 230
s 652
* 653 1
s 654
= 651 655
imp 656 89
all 657
imp 658 89
imp 659 89
all 660
imp 661 89
imp 224 662
imp 648 663
imp 644 664
imp 633 665
all 666
all 667
all 668
all 669
s 70
* 5 671
+ 672 1
* 17 673
s 674
s 69
* 676 671
= 675 677
all 678
all 679
all 680
= 59 117
imp 682 89
all 683
imp 684 89
imp 209 685
imp 557 686
all 687
= 7 117
imp 689 89
all 690
imp 691 89
* 6 132
s 693
* 694 1
* 313 17
s 696
= 695 697
imp 698 89
all 699
imp 700 89
imp 692 701
all 702
imp 703 89
all 704
imp 705 89
imp 688 706
imp 553 707
all 708
all 709
s 256
+ 622 5
* 711 712
+ 17 713
* 1 712
+ 715 17
* 716 251
+ 717 5
= 714 718
all 719
all 720
all 721
all 722
* 313 1
= 724 5
imp 725 89
all 726
imp 727 89
+ 230 5
= 729 319
imp 730 89
all 731
imp 732 89
imp 733 89
imp 317 734
imp 735 89
imp 728 736
imp 326 737
all 738
all 739
all 740
all 741
all 742
= 346 117
imp 744 89
all 745
imp 746 89
= 59 132
imp 748 89
all 749
imp 750 89
imp 592 751
imp 557 752
all 753
= 5 319
imp 755 89
all 756
imp 757 89
imp 758 89
imp 317 759
imp 760 89
= 174 230
imp 762 89
all 763
imp 764 89
v n6
* 173 766
s 767
= 7 768
imp 769 89
all 770
imp 771 89
v n7
* 1 768
+ 774 5
= 773 775
imp 776 89
all 777
imp 778 89
imp 779 89
imp 772 780
imp 781 89
= 117 775
imp 783 89
all 784
imp 785 89
imp 786 89
imp 772 787
imp 788 89
imp 782 789
imp 765 790
all 791
all 792
imp 793 89
imp 761 794
imp 795 89
imp 796 89
all 797
imp 798 89
imp 592 799
imp 754 800
imp 747 801
all 802
all 803
all 804
all 805
imp 297 637
all 807
all 808
all 809
all 810
= 133 5
imp 812 89
all 813
imp 814 89
* 173 132
s 816
= 7 817
imp 818 89
all 819
imp 820 89
* 1 817
+ 822 5
= 117 823
imp 824 89
all 825
imp 826 89
imp 827 89
imp 821 828
imp 829 89
imp 782 830
imp 765 831
all 832
all 833
imp 834 89
all 835
imp 836 89
imp 815 837
imp 599 838
imp 557 839
all 840
all 841
all 842
all 843
s 236
= 424 845
imp 846 89
all 847
imp 848 89
* 1 845
+ 850 117
= 17 851
imp 852 89
all 853
imp 854 89
imp 855 89
imp 849 856
imp 857 89
= 174 766
imp 859 89
all 860
imp 861 89
* 173 773
s 863
= 7 864
imp 865 89
all 866
imp 867 89
v n8
* 1 864
+ 870 5
= 869 871
imp 872 89
all 873
imp 874 89
imp 875 89
imp 868 876
imp 877 89
imp 878 297
imp 862 879
all 880
all 881
imp 882 89
imp 858 883
imp 884 89
imp 885 89
all 886
imp 887 89
imp 888 89
all 889
imp 890 89
all 891
all 892
all 893
all 894
* 173 869
s 896
= 7 897
imp 898 89
all 899
imp 900 89
v n9
* 1 897
+ 903 5
= 902 904
imp 905 89
all 906
imp 907 89
imp 908 89
imp 901 909
imp 910 89
imp 911 782
imp 765 912
all 913
all 914
= 174 117
imp 916 89
all 917
imp 918 89
= 230 823
imp 920 89
all 921
imp 922 89
imp 923 89
imp 821 924
imp 925 89
imp 926 782
imp 919 927
imp 915 928
all 929
all 930
all 931
all 932
all 933
all 934
all 935
s 773
= 380 937
imp 938 89
all 939
imp 940 89
imp 941 419
all 942
all 943
all 944
s 228
* 946 5
s 947
= 424 948
imp 949 89
all 950
imp 951 89
* 1 948
+ 953 117
= 17 954
imp 955 89
all 956
imp 957 89
imp 958 89
imp 952 959
imp 960 89
imp 961 89
imp 945 962
imp 963 89
imp 964 89
imp 378 965
imp 966 89
imp 967 89
imp 361 968
imp 969 89
imp 970 89
all 971
imp 972 89
imp 973 89
all 974
imp 975 89
= 380 869
imp 977 89
all 978
imp 979 89
imp 980 419
all 981
all 982
all 983
* 231 5
s 985
= 424 986
imp 987 89
all 988
imp 989 89
* 1 986
+ 991 117
= 17 992
imp 993 89
all 994
imp 995 89
imp 996 89
imp 990 997
imp 998 89
imp 999 89
imp 984 1000
imp 1001 89
imp 1002 89
imp 378 1003
imp 1004 89
imp 1005 89
imp 361 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
s 869
s 1015
= 380 1016
imp 1017 89
all 1018
imp 1019 89
imp 1020 419
all 1021
all 1022
all 1023
+ 117 132
s 1025
+ 1026 1
s 231
s 1028
* 1029 5
s 1030
= 1027 1031
imp 1032 89
all 1033
imp 1034 89
* 1 1031
+ 1036 1025
= 17 1037
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 1035 1042
imp 1043 89
imp 1044 89
imp 1024 1045
imp 1046 89
imp 1047 89
imp 378 1048
imp 1049 89
imp 1050 89
imp 361 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
imp 1014 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 976 1065
all 1066
all 1067
imp 976 89
all 1069
imp 1070 89
all 1071
= 380 773
imp 1073 89
all 1074
imp 1075 89
imp 1076 419
all 1077
all 1078
all 1079
imp 858 89
imp 1080 1081
imp 1082 89
imp 1083 89
imp 378 1084
imp 1085 89
imp 1086 89
imp 361 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
all 1096
imp 1097 89
all 1098
s 937
= 380 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 419
all 1105
all 1106
all 1107
s 946
* 1109 5
s 1110
= 424 1111
imp 1112 89
all 1113
imp 1114 89
* 1 1111
+ 1116 117
= 17 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
imp 1115 1122
imp 1123 89
imp 1124 89
imp 1108 1125
imp 1126 89
imp 1127 89
imp 378 1128
imp 1129 89
imp 1130 89
imp 361 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
= 380 902
imp 1140 89
all 1141
imp 1142 89
imp 1143 419
all 1144
all 1145
all 1146
s 766
* 1148 5
s 1149
= 229 1150
imp 1151 89
all 1152
imp 1153 89
* 1 1150
+ 1155 132
= 17 1156
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
imp 1154 1161
imp 1162 89
imp 1163 89
imp 1147 1164
imp 1165 89
imp 1166 89
imp 378 1167
imp 1168 89
imp 1169 89
imp 361 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
s 902
= 380 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 419
all 1184
all 1185
all 1186
s 1148
* 1188 5
s 1189
= 424 1190
imp 1191 89
all 1192
imp 1193 89
* 1 1190
+ 1195 117
= 17 1196
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
imp 1194 1201
imp 1202 89
imp 1203 89
imp 1187 1204
imp 1205 89
imp 1206 89
imp 378 1207
imp 1208 89
imp 1209 89
imp 361 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
= 17 8
imp 1219 89
imp 1218 1220
imp 1221 89
imp 1222 89
imp 1178 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1139 1231
all 1232
all 1233
= 229 986
imp 1235 89
all 1236
imp 1237 89
+ 991 132
= 17 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1238 1244
imp 1245 89
imp 1246 89
imp 984 1247
imp 1248 89
imp 1249 89
imp 378 1250
imp 1251 89
imp 1252 89
imp 361 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1014 109
imp 1261 1262
all 1263
all 1264
= 380 1015
imp 1266 89
all 1267
imp 1268 89
imp 1269 419
all 1270
all 1271
all 1272
* 1028 5
s 1274
= 229 1275
imp 1276 89
all 1277
imp 1278 89
* 1 1275
+ 1280 132
= 17 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
imp 1279 1286
imp 1287 89
imp 1288 89
imp 1273 1289
imp 1290 89
imp 1291 89
imp 378 1292
imp 1293 89
imp 1294 89
imp 361 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
= 424 1275
imp 1304 89
all 1305
imp 1306 89
+ 1280 117
= 17 1308
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
imp 1307 1313
imp 1314 89
imp 1315 89
imp 1273 1316
imp 1317 89
imp 1318 89
imp 378 1319
imp 1320 89
imp 1321 89
imp 361 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1330 109
imp 1303 1331
all 1332
all 1333
imp 1334 89
imp 1265 1335
imp 1336 89
all 1337
all 1265
+ 132 117
s 1340
+ 1341 1
= 1342 1031
imp 1343 89
all 1344
imp 1345 89
+ 1036 1340
= 17 1347
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
imp 1346 1352
imp 1353 89
imp 1354 89
imp 1024 1355
imp 1356 89
imp 1357 89
imp 378 1358
imp 1359 89
imp 1360 89
imp 361 1361
imp 1362 89
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1330 1369
imp 1261 1370
all 1371
all 1372
all 1373
+ 231 1
= 1375 1150
imp 1376 89
all 1377
imp 1378 89
+ 1155 230
= 17 1380
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
imp 1379 1385
imp 1386 89
imp 1387 89
imp 1147 1388
imp 1389 89
imp 1390 89
imp 378 1391
imp 1392 89
imp 1393 89
imp 361 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
= 229 1190
imp 1403 89
all 1404
imp 1405 89
+ 1195 132
= 17 1407
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
imp 1406 1412
imp 1413 89
imp 1414 89
imp 1187 1415
imp 1416 89
imp 1417 89
imp 378 1418
imp 1419 89
imp 1420 89
imp 361 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
s 1179
= 380 1430
imp 1431 89
all 1432
imp 1433 89
imp 1434 419
all 1435
all 1436
all 1437
s 1188
* 1439 5
s 1440
= 424 1441
imp 1442 89
all 1443
imp 1444 89
* 1 1441
+ 1446 117
= 17 1447
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
imp 1445 1452
imp 1453 89
imp 1454 89
imp 1438 1455
imp 1456 89
imp 1457 89
imp 378 1458
imp 1459 89
imp 1460 89
imp 361 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
= 1 18
imp 1469 1470
imp 1429 1471
imp 1402 1472
all 1473
all 1474
all 1475
all 1476
= 362 0
= 1 5
imp 1478 1479
= 346 362
imp 1481 89
all 1482
imp 1483 89
= 7 362
imp 1485 89
all 1486
imp 1487 89
* 362 1
+ 1489 5
= 1490 17
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 1488 1495
imp 1496 89
imp 1484 1497
imp 1498 89
imp 1480 1499
imp 1500 89
imp 197 489
imp 1501 1502
all 1503
all 1504
+ 1 1
= 5 1506
imp 1507 89
all 1508
imp 1509 89
= 1489 5
imp 1511 89
all 1512
imp 1513 89
imp 1510 1514
imp 1514 1510
imp 1516 89
imp 1515 1517
imp 1518 89
all 1519
= 8 0
imp 1521 89
all 1522
imp 1523 89
imp 1524 196
all 1525
= 566 18
imp 1527 89
all 1528
imp 1529 89
= 566 5
imp 1531 89
all 1532
imp 1533 89
imp 1530 1534
imp 570 1535
all 1536
all 1537
all 1538
imp 1530 570
imp 1534 1540
all 1541
all 1542
all 1543
+ 17 153
+ 0 566
= 1545 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
= 70 5
imp 1554 89
all 1555
imp 1556 89
imp 1553 1557
all 1558
all 1559
* 132 5
+ 117 1561
* 132 1
+ 17 1563
= 1562 1564
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
+ 17 1561
+ 117 1563
= 1572 1573
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1571 1580
all 1581
all 1582
all 1583
+ 69 1
= 1585 117
imp 1586 89
imp 692 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 557 1595
all 1596
all 1597
= 17 0
= 5 0
imp 1599 1600
= 7 132
imp 1602 89
all 1603
imp 1604 89
+ 622 1
= 1606 132
imp 1607 89
imp 1605 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 747 1613
imp 1614 89
imp 1601 1615
imp 1616 89
imp 1589 1617
all 1618
all 1619
all 1620
all 1621
imp 1600 196
imp 553 1592
imp 1624 89
imp 1623 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
all 1630
all 1631
= 424 230
imp 1633 89
all 1634
imp 1635 89
* 132 117
+ 1637 17
= 1638 230
imp 1639 89
imp 1636 1640
imp 1641 89
= 7 230
imp 1643 89
all 1644
imp 1645 89
+ 1561 1
= 1647 230
imp 1648 89
imp 1646 1649
imp 1650 89
= 117 5
= 17 1
imp 1653 89
imp 1652 1654
imp 1655 89
imp 1651 1656
imp 1642 1657
all 1658
all 1659
all 1660
all 1661
all 1662
all 1663
= 1 117
imp 1599 1665
+ 566 5
= 1667 132
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 692 1672
imp 1673 89
imp 747 1674
imp 1675 89
imp 1666 1676
imp 1677 89
imp 1678 1589
imp 1617 1679
imp 747 1680
all 1681
all 1682
all 1683
all 1684
imp 1678 1586
imp 1617 1686
all 1687
all 1688
all 1689
all 1690
= 1 17
imp 1600 1692
+ 70 5
= 1694 117
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
imp 224 1699
imp 1700 89
imp 553 1701
imp 1702 89
imp 1693 1703
imp 1704 89
+ 132 566
= 1545 1706
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1705 1713
all 1714
all 1715
all 1716
imp 1589 1678
all 1718
all 1719
all 1720
all 1721
imp 1705 89
all 1723
imp 1724 89
all 1725
all 1726
imp 197 113
imp 1557 1728
all 1729
all 1730
+ 17 132
* 230 5
+ 1732 1733
+ 17 117
* 230 1
+ 1735 1736
= 1734 1737
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
+ 132 1733
+ 117 1736
= 1745 1746
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
imp 1744 1753
all 1754
all 1755
all 1756
all 1757
imp 1753 1744
all 1759
all 1760
all 1761
all 1762
imp 1557 1553
all 1764
all 1765
+ 117 17
+ 1767 1563
= 1562 1768
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 1775 1534
imp 1534 1775
imp 1777 89
imp 1776 1778
imp 1779 89
all 1780
all 1781
all 1782
+ 1735 1
= 1784 5
imp 1785 89
all 1786
imp 1787 89
imp 191 1788
imp 1571 1789
all 1790
all 1791
all 1792
+ 5 117
= 174 1794
imp 1795 89
all 1796
imp 1797 89
imp 1798 113
imp 1571 1799
all 1800
all 1801
all 1802
imp 692 109
imp 919 1804
imp 1571 1805
all 1806
all 1807
all 1808
+ 117 1733
+ 17 1736
= 1810 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
= 1745 1811
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1818 1825
imp 1753 1826
all 1827
all 1828
all 1829
all 1830
+ 17 566
= 1545 1832
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
all 1839
all 1840
* 0 5
+ 117 1842
+ 17 48
= 1843 1844
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1851 109
imp 109 1851
imp 1853 89
imp 1852 1854
imp 1855 89
all 1856
all 1857
= 132 0
= 5 117
imp 1859 1860
= 346 230
imp 1862 89
all 1863
imp 1864 89
+ 1736 17
= 1866 132
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
imp 765 1871
imp 1872 89
imp 1865 1873
imp 1874 89
imp 1861 1875
imp 1876 89
imp 1859 1692
+ 1736 5
= 1879 117
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
imp 1646 1884
imp 1885 89
imp 1865 1886
imp 1887 89
imp 1878 1888
imp 1889 89
* 766 5
+ 230 1891
* 766 1
+ 132 1893
= 1892 1894
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 1901 109
imp 109 1901
imp 1903 89
imp 1902 1904
imp 1905 89
imp 1890 1906
imp 1877 1907
all 1908
all 1909
all 1910
all 1911
all 1912
imp 1599 1860
+ 566 17
= 1915 132
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
imp 919 1920
imp 1921 89
imp 747 1922
imp 1923 89
imp 1914 1924
imp 1925 89
imp 1678 109
imp 1926 1927
all 1928
all 1929
all 1930
all 1931
= 1694 0
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 224 1937
imp 1938 89
imp 553 1939
imp 1940 89
imp 1623 1941
imp 1942 89
imp 1943 196
all 1944
all 1945
= 70 117
imp 1947 89
all 1948
imp 1949 89
imp 196 1950
imp 1950 196
imp 1952 89
imp 1951 1953
imp 1954 89
imp 1705 1955
all 1956
all 1957
all 1958
+ 132 69
+ 117 70
= 1960 1961
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1600 1665
= 1694 132
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
imp 224 1974
imp 1975 89
imp 553 1976
imp 1977 89
imp 1969 1978
imp 1979 89
imp 1980 1692
all 1981
imp 191 1982
imp 1968 1983
all 1984
all 1985
all 1986
imp 1501 196
all 1988
imp 1510 1989
imp 1989 1510
imp 1991 89
imp 1990 1992
imp 1993 89
all 1994
imp 1510 89
imp 1501 489
all 1997
imp 1996 1998
imp 1998 1996
imp 2000 89
imp 1999 2001
imp 2002 89
all 2003
= 51 1506
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
+ 117 364
+ 17 1489
= 2010 2011
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
= 17 1506
imp 2019 89
all 2020
imp 2021 89
imp 2022 1510
imp 1510 2022
imp 2024 89
imp 2023 2025
imp 2026 89
imp 2018 2027
imp 2027 2018
imp 2029 89
imp 2028 2030
imp 2031 89
all 2032
all 2033
+ 138 1733
+ 1767 1736
= 2035 2036
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 2043 1753
all 2044
all 2045
all 2046
all 2047
imp 1753 2043
all 2049
all 2050
all 2051
all 2052
= 18 1506
imp 2054 89
all 2055
imp 2056 89
imp 2057 2027
imp 2027 2057
imp 2059 89
imp 2058 2060
imp 2061 89
all 2062
all 2063
+ 5 51
= 2065 1506
imp 2066 89
all 2067
imp 2068 89
imp 2069 1996
imp 1996 2069
imp 2071 89
imp 2070 2072
imp 2073 89
all 2074
= 117 1506
imp 2076 89
all 2077
imp 2078 89
* 1 1
+ 59 613
+ 2081 51
= 2080 2082
imp 2079 2083
imp 2079 89
+ 2080 51
= 2086 2081
imp 2085 2087
imp 2088 89
imp 2084 2089
imp 2090 89
imp 1330 2091
imp 1261 2092
all 2093
all 2094
= 424 1031
imp 2096 89
all 2097
imp 2098 89
+ 1036 117
= 17 2100
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
imp 2099 2105
imp 2106 89
imp 2107 89
imp 1024 2108
imp 2109 89
imp 2110 89
imp 378 2111
imp 2112 89
imp 2113 89
imp 361 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
= 251 1506
imp 2123 89
all 2124
imp 2125 89
imp 2126 2083
imp 2126 89
imp 2128 2087
imp 2129 89
imp 2127 2130
imp 2131 89
imp 2122 2132
imp 1303 2133
all 2134
all 2135
imp 2095 2136
all 2137
= 229 348
imp 2139 89
all 2140
imp 2141 89
+ 353 132
= 17 2143
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
imp 2142 2148
imp 2149 89
imp 2150 89
imp 423 2151
imp 2152 89
imp 2153 89
imp 378 2154
imp 2155 89
imp 2156 89
imp 361 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
= 0 1506
imp 2166 89
all 2167
imp 2168 89
imp 2169 2083
imp 2169 89
imp 2171 2087
imp 2172 89
imp 2170 2173
imp 2174 89
imp 488 2175
imp 2165 2176
all 2177
all 2178
ind 2095
hyp
+ 64 2080
+ 2182 51
= 613 2183
spec 452 5 2181
mp 2165 2185 2181
refl 5
law 2187
subst 1692 5 0 2186 2188
* 0 0
+ 48 2190
+ 2191 51
= 2080 2192
spec 490 1 2181
mp 488 2194 2181
refl 1
law 2196
subst 1479 1 51 2195 2197
* 51 51
= 2199 1
* 0 51
+ 2201 2190
+ 2202 51
= 1 2203
= 2203 1
+ 0 51
spec 3 51 2181
+ 1 51
= 2203 2208
= 2202 1
+ 0 0
add0 0
law 2212
+ 0 2190
= 2214 2
mul0 0
law 2216
refl 2214
law 2218
subst 2215 2190 0 2217 2219
+ 1 2190
= 2202 2221
spec 49 51 2181
refl 2202
law 2224
subst 2222 2201 0 2223 2225
subst 2210 2214 2211 2220 2226
subst 2210 2211 0 2213 2227
refl 2203
law 2229
subst 2209 2202 0 2228 2230
subst 2205 2206 51 2207 2231
subst 2204 2203 51 2232 2230
spec 56 51 2181
subst 2200 51 2203 2233 2234
subst 2193 51 1 2198 2235
subst 2184 0 5 2189 2236
intro 2237
mp 2170 2181 2238
= 0 2211
spec 2167 0 2181
= 1 2211
refl 2211
law 2243
subst 2242 2211 0 2213 2244
mp 2240 2241 2245
intro 2246
mp 2169 2181 2247
intro 2248
dne 2249
intro 2250
mp 2172 2239 2251
intro 2252
intro 2253
intro 2254
gen 2255
gen 2256
mp 2179 2180 2257
= 424 1150
imp 2259 89
all 2260
imp 2261 89
+ 1155 117
= 17 2263
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
imp 2262 2268
imp 2269 89
imp 2270 89
imp 1147 2271
imp 2272 89
imp 2273 89
imp 378 2274
imp 2275 89
imp 2276 89
imp 361 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
all 2286
spec 1098 17 2181
= 228 1506
imp 2289 89
all 2290
imp 2291 89
* 17 17
+ 69 2293
+ 2294 51
= 613 2295
imp 2292 2296
imp 2292 89
+ 613 51
= 2299 2294
imp 2298 2300
imp 2301 89
imp 2297 2302
imp 2303 89
= 5 42
* 117 117
+ 566 2306
+ 2307 51
= 2080 2308
subst 1692 5 42 2181 2188
* 1794 1794
= 2311 1
* 1 17
+ 2313 2080
+ 2313 2293
+ 2314 2315
* 17 42
+ 2317 2293
+ 2318 51
* 5 117
+ 2320 613
+ 2320 2306
+ 2321 2322
= 2323 1
+ 2293 51
+ 2325 2315
+ 2306 51
+ 2327 2322
= 2328 1
+ 2293 2293
+ 2313 2330
+ 51 2331
* 117 1794
+ 2333 2306
+ 2334 51
= 1 2335
= 2335 1
+ 2331 51
+ 2306 2306
+ 2320 2339
+ 2340 51
= 2341 1
+ 51 2330
+ 2313 2343
+ 2320 346
+ 2320 1
+ 51 2346
= 2345 2347
* 17 132
+ 2349 8
+ 2349 1
+ 5 2351
= 2350 2352
all 2353
spec 34 2313 2181
spec 2354 51 2355
spec 2348 2330 2356
+ 2330 51
+ 2313 2358
+ 2339 51
+ 2320 2360
= 2361 2346
= 2360 1
+ 51 2293
+ 2293 2364
+ 2306 346
+ 2306 1
+ 51 2367
= 2366 2368
* 132 132
+ 2370 8
+ 2370 1
+ 5 2372
= 2371 2373
all 2374
spec 34 2293 2181
spec 2375 51 2376
spec 2369 2293 2377
+ 2293 2325
+ 2306 2327
= 2380 2367
+ 1 2306
= 2367 2382
spec 15 2293 2181
spec 2383 51 2384
refl 2379
law 2386
subst 2381 2325 2364 2385 2387
+ 2339 1
+ 2306 2367
= 2389 2390
+ 2370 5
+ 2392 1
= 2393 2371
all 2394
spec 23 2293 2181
spec 2395 2293 2396
spec 2391 51 2397
subst 2363 2379 2365 2388 2398
subst 2363 2365 2343 2378 2399
refl 2359
law 2401
subst 2362 2358 2343 2400 2402
+ 2340 1
+ 2320 2389
= 2404 2405
+ 2349 5
+ 2407 1
= 2408 2350
all 2409
spec 23 2313 2181
spec 2410 2330 2411
spec 2406 51 2412
subst 2342 2359 2344 2403 2413
subst 2342 2344 2332 2357 2414
= 2335 2208
= 2334 1
+ 2315 2293
+ 2322 1
+ 2320 2367
= 2419 2420
spec 2410 2293 2411
spec 2421 2293 2422
= 2334 2382
= 2333 1
+ 70 2293
+ 153 2306
= 2427 2382
* 1 117
= 566 2429
spec 66 17 2181
spec 2430 1 2431
refl 2426
law 2433
subst 2428 70 2313 2432 2434
* 117 8
+ 153 566
= 2436 2437
* 132 8
+ 1561 1563
= 2439 2440
all 2441
spec 74 17 2181
spec 2442 1 2443
spec 2438 17 2444
subst 2425 2426 2315 2435 2445
refl 2318
law 2447
subst 2424 2317 2315 2446 2448
subst 2417 2418 2331 2423 2449
refl 2319
law 2451
subst 2416 2318 2331 2450 2452
subst 2337 2338 2332 2415 2453
subst 2336 2319 2332 2454 2452
+ 2364 2315
+ 51 2306
+ 2457 2322
= 2458 1
+ 2293 2315
+ 51 2460
+ 2306 2322
+ 51 2462
= 2463 346
+ 2306 2346
= 2465 2420
spec 2375 2313 2376
spec 2466 2293 2467
refl 2461
law 2469
subst 2464 2460 2331 2468 2470
+ 2457 1
= 2472 2368
+ 51 5
+ 2474 1
+ 51 8
= 2475 2476
all 2477
spec 23 51 2181
spec 2478 2293 2479
spec 2473 2315 2480
subst 2459 2461 2332 2471 2481
+ 1 2322
= 2328 2483
refl 2326
law 2485
subst 2484 2325 2364 2385 2486
subst 2329 2456 2332 2482 2487
subst 2329 2332 2319 2455 2488
= 2483 2328
= 1 2321
= 1 2327
= 132 1506
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
+ 2314 51
= 2293 2498
imp 2496 2499
= 2325 2314
imp 2497 2501
imp 2502 89
imp 2500 2503
= 1375 1190
imp 2505 89
all 2506
imp 2507 89
+ 1195 230
= 17 2509
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
imp 2508 2514
imp 2515 89
imp 2516 89
imp 1187 2517
imp 2518 89
imp 2519 89
imp 378 2520
imp 2521 89
imp 2522 89
imp 361 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
v n10
= 380 2532
imp 2533 89
all 2534
imp 2535 89
imp 2536 419
all 2537
all 2538
all 2539
* 937 5
s 2541
= 229 2542
imp 2543 89
all 2544
imp 2545 89
* 1 2542
+ 2547 132
= 17 2548
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
imp 2546 2553
imp 2554 89
imp 2555 89
imp 2540 2556
imp 2557 89
imp 2558 89
imp 378 2559
imp 2560 89
imp 2561 89
imp 361 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
s 2532
= 380 2571
imp 2572 89
all 2573
imp 2574 89
imp 2575 419
all 2576
all 2577
all 2578
* 1100 5
s 2580
= 424 2581
imp 2582 89
all 2583
imp 2584 89
* 1 2581
+ 2586 117
= 17 2587
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
imp 2585 2592
imp 2593 89
imp 2594 89
imp 2579 2595
imp 2596 89
imp 2597 89
imp 378 2598
imp 2599 89
imp 2600 89
imp 361 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
= 230 1506
imp 2610 89
all 2611
imp 2612 89
imp 2613 2083
imp 2613 89
imp 2615 2087
imp 2616 89
imp 2614 2617
imp 2618 89
imp 2609 2619
imp 2570 2620
v n11
= 380 2622
imp 2623 89
all 2624
imp 2625 89
imp 2626 419
all 2627
all 2628
all 2629
* 1015 5
s 2631
= 229 2632
imp 2633 89
all 2634
imp 2635 89
* 1 2632
+ 2637 132
= 17 2638
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
imp 2636 2643
imp 2644 89
imp 2645 89
imp 2630 2646
imp 2647 89
imp 2648 89
imp 378 2649
imp 2650 89
imp 2651 89
imp 361 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
s 2622
= 380 2661
imp 2662 89
all 2663
imp 2664 89
imp 2665 419
all 2666
all 2667
all 2668
* 1016 5
s 2670
= 424 2671
imp 2672 89
all 2673
imp 2674 89
* 1 2671
+ 2676 117
= 17 2677
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
imp 2675 2682
imp 2683 89
imp 2684 89
imp 2669 2685
imp 2686 89
imp 2687 89
imp 378 2688
imp 2689 89
imp 2690 89
imp 361 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
= 766 1506
imp 2700 89
all 2701
imp 2702 89
imp 2703 2083
imp 2703 89
imp 2705 2087
imp 2706 89
imp 2704 2707
imp 2708 89
imp 2699 2709
imp 2660 2710
all 2711
spec 2712 1 2181
spec 2621 17 2713
mp 2285 2714 2181
mp 2531 2715 2181
mp 2502 2181 2181
intro 2717
intro 2718
mp 2504 2716 2719
intro 2720
dne 2721
imp 1510 2615
+ 117 51
+ 132 51
= 2725 1
+ 51 117
= 1 228
= 228 1
+ 1 132
= 133 2730
spec 15 117 2181
spec 2731 51 2732
= 1 2725
+ 117 0
s 2735
+ 132 0
s 2737
= 2738 198
add0 117
law 2740
refl 2736
law 2742
subst 2739 2735 117 2741 2743
addS 117 0
law 2745
subst 2726 2736 251 2744 2746
refl 2724
law 2748
subst 2734 2724 251 2747 2749
subst 2729 2724 2727 2733 2750
refl 251
law 2752
subst 2728 251 2727 2751 2753
subst 2726 2727 251 2754 2733
= 2725 1506
imp 2756 89
all 2757
imp 2758 89
imp 2759 2497
imp 2497 2759
imp 2761 89
imp 2760 2762
spec 2074 117 2181
mp 2760 2181 2181
intro 2765
intro 2766
mp 2763 2764 2767
intro 2768
dne 2769
subst 2723 2724 251 2755 2770
mp 2292 2771 2181
mp 2497 2722 2772
refl 2325
law 2774
subst 2492 2325 2314 2773 2775
refl 2314
law 2777
subst 2491 2314 2325 2776 2778
subst 2490 2325 2314 2779 2486
subst 2324 2326 2319 2489 2780
+ 2313 2315
+ 2080 2782
= 1 2323
+ 2080 2313
+ 2785 2315
+ 613 2320
+ 2787 1
+ 613 2346
= 2788 2789
+ 2293 5
+ 2791 1
+ 2293 8
= 2792 2793
all 2794
spec 23 2080 2181
spec 2795 2313 2796
spec 2790 2315 2797
= 2323 2483
+ 1 2320
= 2346 2800
spec 15 2313 2181
spec 2801 2080 2802
refl 2316
law 2804
subst 2799 2314 2785 2803 2805
subst 2324 2786 2783 2798 2806
subst 2784 2316 2783 2807 2805
* 1 42
+ 2809 2317
* 5 1794
+ 2811 2333
= 2812 1
+ 2785 2317
+ 2787 2333
= 2815 2788
refl 2814
law 2817
subst 2816 2317 2315 2446 2818
+ 1 2333
= 2812 2820
* 5 8
+ 613 59
= 2822 2823
spec 74 1 2181
spec 73 1 2825
spec 2824 17 2826
refl 2810
law 2828
subst 2821 2809 2785 2827 2829
subst 2813 2814 2786 2819 2830
* 1794 1
+ 59 566
= 2832 2833
spec 80 1 2181
spec 79 17 2835
spec 2834 42 2836
subst 2312 2810 2786 2831 2837
subst 2312 2786 2783 2798 2838
subst 2312 2783 2316 2808 2839
subst 2312 2316 2319 2781 2840
subst 2309 42 5 2310 2841
intro 2842
mp 2297 2181 2843
= 2086 2307
+ 2311 51
= 2846 1
+ 2498 2315
+ 2321 51
+ 2849 2322
= 2850 1
= 2462 1
= 1 2334
subst 2853 2318 2331 2450 2448
subst 2852 2331 2318 2854 2468
= 2483 2462
= 1 2849
= 1 2306
mp 2500 2181 2181
intro 2859
intro 2860
mp 2504 2716 2861
intro 2862
dne 2863
imp 2615 1510
mp 2761 2181 2181
intro 2866
intro 2867
mp 2763 2764 2868
intro 2869
dne 2870
subst 2865 2724 251 2755 2871
mp 2497 2872 2181
mp 2292 2181 2873
intro 2874
dne 2875
mp 2496 2864 2876
refl 2293
law 2878
subst 2858 2293 2498 2877 2879
refl 2498
law 2881
subst 2857 2498 2293 2880 2882
refl 2460
law 2884
subst 2856 2293 2498 2883 2885
subst 2851 2460 2318 2855 2886
+ 51 2783
= 1 2850
+ 51 2785
+ 2890 2315
+ 51 2787
+ 2892 2322
= 2893 1
+ 51 2786
+ 2787 2322
+ 51 2896
= 2897 346
refl 2895
law 2899
subst 2898 2786 2783 2798 2900
+ 2892 1
+ 51 2788
= 2902 2903
spec 2478 2785 2479
spec 2904 2315 2905
subst 2894 2895 2888 2901 2906
= 2850 2483
= 2849 1
+ 2785 51
+ 2787 51
= 2911 1
+ 51 2313
+ 2080 2913
+ 613 346
+ 613 1
+ 51 2916
= 2915 2917
+ 2293 1
+ 5 2919
= 2793 2920
all 2921
spec 34 2080 2181
spec 2922 51 2923
spec 2918 2313 2924
+ 2313 51
+ 2080 2926
+ 2320 51
+ 613 2928
= 2929 2916
spec 2801 51 2802
refl 2927
law 2932
subst 2930 2926 2913 2931 2933
spec 2790 51 2797
subst 2912 2927 2914 2934 2935
subst 2912 2914 2890 2925 2936
= 2849 2208
subst 2938 2314 2785 2803 2882
subst 2909 2910 2890 2937 2939
refl 2848
law 2941
subst 2908 2498 2890 2940 2942
subst 2851 2891 2888 2907 2943
subst 2889 2848 2888 2944 2942
+ 2783 51
+ 2320 2322
+ 613 2947
+ 2948 51
= 2949 1
+ 51 2782
+ 2080 2951
spec 2918 2782 2924
+ 2782 51
+ 2080 2954
+ 2947 51
+ 613 2956
= 2957 2916
= 2956 1
+ 51 2315
+ 2313 2960
spec 2348 2315 2356
+ 2315 51
+ 2313 2963
+ 2322 51
+ 2320 2965
= 2966 2346
= 2965 1
+ 2313 2364
spec 2348 2293 2356
+ 2313 2325
+ 2320 2327
= 2972 2346
refl 2971
law 2974
subst 2973 2325 2364 2385 2975
spec 2421 51 2422
subst 2968 2971 2969 2976 2977
subst 2968 2969 2960 2970 2978
refl 2964
law 2980
subst 2967 2963 2960 2979 2981
+ 2947 1
+ 2320 2419
= 2983 2984
spec 2410 2315 2411
spec 2985 51 2986
subst 2959 2964 2961 2982 2987
subst 2959 2961 2951 2962 2988
refl 2955
law 2990
subst 2958 2954 2951 2989 2991
+ 2948 1
+ 613 2983
= 2993 2994
spec 2795 2782 2796
spec 2995 51 2996
subst 2950 2955 2952 2992 2997
subst 2950 2952 2888 2953 2998
= 2846 2208
* 42 42
+ 3001 51
refl 3002
law 3003
subst 3000 3001 2783 2839 3004
subst 2847 2946 2888 2999 3005
subst 2847 2888 2848 2945 3006
subst 2847 2848 2318 2887 3007
subst 2845 42 5 2310 3008
intro 3009
mp 2301 2844 3010
intro 3011
intro 3012
= 229 1441
imp 3014 89
all 3015
imp 3016 89
+ 1446 132
= 17 3018
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
imp 3017 3023
imp 3024 89
imp 3025 89
imp 1438 3026
imp 3027 89
imp 3028 89
imp 378 3029
imp 3030 89
imp 3031 89
imp 361 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
+ 1148 1
= 3041 2581
imp 3042 89
all 3043
imp 3044 89
+ 2586 766
= 17 3046
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
imp 3045 3051
imp 3052 89
imp 3053 89
imp 2579 3054
imp 3055 89
imp 3056 89
imp 378 3057
imp 3058 89
imp 3059 89
imp 361 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
s 2571
= 380 3069
imp 3070 89
all 3071
imp 3072 89
imp 3073 419
all 3074
all 3075
all 3076
s 1100
* 3078 5
s 3079
= 424 3080
imp 3081 89
all 3082
imp 3083 89
* 1 3080
+ 3085 117
= 17 3086
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
imp 3084 3091
imp 3092 89
imp 3093 89
imp 3077 3094
imp 3095 89
imp 3096 89
imp 378 3097
imp 3098 89
imp 3099 89
imp 361 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
= 1 1794
imp 3108 3109
imp 3068 3110
imp 2570 3111
= 1375 2632
imp 3113 89
all 3114
imp 3115 89
+ 2637 230
= 17 3117
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
imp 3116 3122
imp 3123 89
imp 3124 89
imp 2630 3125
imp 3126 89
imp 3127 89
imp 378 3128
imp 3129 89
imp 3130 89
imp 361 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
= 229 2671
imp 3140 89
all 3141
imp 3142 89
+ 2676 132
= 17 3144
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
imp 3143 3149
imp 3150 89
imp 3151 89
imp 2669 3152
imp 3153 89
imp 3154 89
imp 378 3155
imp 3156 89
imp 3157 89
imp 361 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
s 2661
= 380 3167
imp 3168 89
all 3169
imp 3170 89
imp 3171 419
all 3172
all 3173
all 3174
s 1016
* 3176 5
s 3177
= 424 3178
imp 3179 89
all 3180
imp 3181 89
* 1 3178
+ 3183 117
= 17 3184
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
imp 3182 3189
imp 3190 89
imp 3191 89
imp 3175 3192
imp 3193 89
imp 3194 89
imp 378 3195
imp 3196 89
imp 3197 89
imp 361 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 1470
imp 3166 3207
imp 3139 3208
all 3209
v n12
= 380 3211
imp 3212 89
all 3213
imp 3214 89
imp 3215 419
all 3216
all 3217
all 3218
* 1179 5
s 3220
= 1375 3221
imp 3222 89
all 3223
imp 3224 89
* 1 3221
+ 3226 230
= 17 3227
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
imp 3225 3232
imp 3233 89
imp 3234 89
imp 3219 3235
imp 3236 89
imp 3237 89
imp 378 3238
imp 3239 89
imp 3240 89
imp 361 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
s 3211
= 380 3250
imp 3251 89
all 3252
imp 3253 89
imp 3254 419
all 3255
all 3256
all 3257
* 1430 5
s 3259
= 229 3260
imp 3261 89
all 3262
imp 3263 89
* 1 3260
+ 3265 132
= 17 3266
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 3264 3271
imp 3272 89
imp 3273 89
imp 3258 3274
imp 3275 89
imp 3276 89
imp 378 3277
imp 3278 89
imp 3279 89
imp 361 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
s 3250
= 380 3289
imp 3290 89
all 3291
imp 3292 89
imp 3293 419
all 3294
all 3295
all 3296
s 1430
* 3298 5
s 3299
= 424 3300
imp 3301 89
all 3302
imp 3303 89
* 1 3300
+ 3305 117
= 17 3306
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
imp 3304 3311
imp 3312 89
imp 3313 89
imp 3297 3314
imp 3315 89
imp 3316 89
imp 378 3317
imp 3318 89
imp 3319 89
imp 361 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
imp 3328 1470
imp 3288 3329
imp 3249 3330
all 3331
all 3332
spec 1476 117 2181
spec 3333 1 3334
spec 3210 17 3335
spec 3112 5 3336
mp 2285 3337 2181
mp 2531 3338 2181
mp 3040 3339 2181
mp 2305 3013 3340
mp 2304 2181 3341
intro 3342
gen 3343
mp 2287 2288 3344
intro 3345
dne 3346
intro 3347
intro 3348
gen 3349
gen 3350
intro 3351
gen 3352
mp 2138 2258 3353
intro 3354
imp 1510 2008
imp 2008 1510
imp 3357 89
imp 3356 3358
imp 3359 89
imp 2069 3360
imp 3360 2069
imp 3362 89
imp 3361 3363
spec 2063 1 2181
spec 2062 51 3365
mp 3361 2181 2181
intro 3367
intro 3368
mp 3364 3366 3369
intro 3370
dne 3371
mp 2069 3372 2181
mp 3356 2181 2181
intro 3374
intro 3375
mp 3359 3373 3376
intro 3377
dne 3378
mp 1510 3379 2181
mp 2008 2181 3380
intro 3381
intro 3382
mp 2070 2181 3383
mp 3362 2181 2181
intro 3385
intro 3386
mp 3364 3366 3387
intro 3388
dne 3389
mp 1510 2181 2181
intro 3391
dne 3392
intro 3393
mp 3356 2181 3394
mp 2008 2181 2181
intro 3396
dne 3397
intro 3398
mp 3357 3395 3399
intro 3400
mp 3360 3390 3401
intro 3402
mp 2071 3384 3403
intro 3404
gen 3405
mp 2075 3355 3406
intro 3407
+ 132 364
= 3409 2011
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 2079 1510
imp 1510 2079
imp 3418 89
imp 3417 3419
imp 3420 89
imp 3416 3421
imp 3421 3416
imp 3423 89
imp 3422 3424
imp 3425 89
spec 2033 5 2181
spec 3426 1 3427
mp 2028 2181 2181
intro 3429
intro 3430
mp 2031 3428 3431
intro 3432
dne 3433
+ 1767 364
+ 17 17
+ 3436 1489
= 3435 3437
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
+ 138 364
+ 1767 1489
= 3445 3446
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
+ 117 1489
= 3409 3454
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3453 3461
+ 230 17
+ 3463 364
= 3464 3446
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
+ 230 364
= 3472 3454
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
imp 3471 3479
all 3480
all 3462
all 3482
spec 2047 362 2181
spec 3483 5 3484
spec 3481 1 3485
spec 3462 1 3486
+ 0 364
= 3488 3437
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
+ 0 1489
= 3435 3496
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
+ 1340 364
= 3504 3496
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
= 3488 2011
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
= 3504 2011
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 3518 3525
imp 3511 3526
+ 230 132
+ 3528 364
= 3529 3454
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
= 3529 2011
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 2018 3543
imp 3536 3544
all 3545
imp 2018 3416
imp 3461 3547
all 3548
all 3549
spec 1830 362 2181
spec 3550 8 3551
spec 3546 0 3552
spec 3527 1506 3553
= 1489 18
imp 3555 89
all 3556
imp 3557 89
+ 17 364
= 3559 3496
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 1514 3566
spec 1765 362 2181
spec 3567 8 3568
imp 2057 3558
imp 3558 2057
imp 3571 89
imp 3570 3572
spec 1519 8 2181
mp 3570 2181 2181
intro 3575
intro 3576
mp 3573 3574 3577
intro 3578
dne 3579
mp 2057 3580 2181
mp 3558 3569 3581
mp 3503 3554 3582
+ 3436 364
= 3584 3496
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
all 3589
imp 3590 89
+ 117 117
+ 3592 364
= 3593 2011
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
+ 3592 1489
= 3559 3601
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3600 3608
= 3559 3454
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 2018 3616
all 3617
spec 1583 362 2181
spec 3618 1506 3619
spec 3609 0 3620
+ 5 5
= 1489 3622
imp 3623 89
all 3624
imp 3625 89
spec 3567 1506 3568
= 3622 1506
imp 3628 89
all 3629
imp 3630 89
imp 3631 3626
imp 3626 3631
imp 3633 89
imp 3632 3634
spec 1519 1506 2181
mp 3632 2181 2181
intro 3637
intro 3638
mp 3635 3636 3639
intro 3640
dne 3641
= 1506 1506
spec 3629 1 2181
refl 1506
law 3645
mp 3643 3644 3646
intro 3647
mp 3631 3642 3648
mp 3626 3627 3649
mp 3591 3621 3650
mp 3495 3583 3651
mp 3444 3487 3652
mp 2018 3434 3653
intro 3654
mp 2058 2181 3655
mp 3571 2181 2181
intro 3657
intro 3658
mp 3573 3574 3659
intro 3660
dne 3661
imp 3566 1514
spec 1559 362 2181
spec 3663 8 3664
= 3504 3601
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3600 3525
imp 3672 3673
spec 3546 1506 3552
spec 3674 0 3675
imp 3461 3453
imp 3479 3471
all 3678
all 3677
all 3680
spec 2052 362 2181
spec 3681 5 3682
spec 3679 1 3683
spec 3677 1 3684
mp 2029 2181 2181
intro 3686
intro 3687
mp 2031 3428 3688
intro 3689
dne 3690
mp 2027 3691 2181
mp 2018 3685 3692
mp 3444 3676 3693
mp 3591 3694 3650
mp 3503 3665 3695
mp 3558 3662 3696
intro 3697
mp 2059 3656 3698
intro 3699
gen 3700
gen 3701
mp 2064 3408 3702
intro 3703
+ 230 117
+ 3705 1891
+ 1340 1893
= 3706 3707
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
+ 766 132
* 773 5
+ 3715 3716
* 773 1
+ 3528 3718
= 3717 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
* 766 17
+ 3705 3727
= 3728 3707
imp 3729 89
all 3730
imp 3731 89
spec 3724 5 2181
spec 3730 1 2181
= 3728 1
+ 1745 17
+ 230 3727
+ 3737 117
= 3738 1
+ 1746 17
+ 132 1891
+ 3741 117
= 3742 1
* 1 230
+ 3744 1735
+ 1340 1891
= 1 3746
= 3746 1
+ 1735 3744
* 5 766
+ 1025 3750
= 3751 1
+ 3744 117
+ 17 3753
+ 3750 1
+ 117 3755
+ 3750 118
= 3756 3757
+ 132 8
+ 5 133
= 3759 3760
all 3761
spec 34 17 2181
spec 3762 3744 3763
spec 3758 117 3764
+ 117 3744
+ 17 3766
+ 132 3750
+ 117 3768
= 3769 118
spec 2731 3744 2732
refl 3767
law 3772
subst 3770 3766 3753 3771 3773
+ 1025 1
+ 117 133
= 3775 3776
+ 132 5
+ 3778 1
= 3779 3759
all 3780
spec 23 17 2181
spec 3781 117 3782
spec 3777 3744 3783
subst 3752 3767 3754 3774 3784
subst 3752 3754 3745 3765 3785
+ 1025 1891
= 3787 3775
* 1 766
= 1893 3789
spec 66 230 2181
spec 3790 1 3791
refl 1737
law 3793
subst 3788 1736 3744 3792 3794
+ 1 1891
= 3746 3796
spec 2731 17 2732
refl 2036
law 3799
subst 3797 1767 1735 3798 3800
subst 3748 1737 3749 3795 3801
subst 3748 3749 3745 3786 3802
subst 3747 2036 3745 3803 3800
+ 3753 17
+ 3750 132
+ 3806 117
= 3807 1
+ 3744 1767
+ 3750 1340
= 3810 3755
refl 3809
law 3812
subst 3811 1767 1735 3798 3813
+ 3806 1
+ 3750 133
= 3815 3816
* 17 773
+ 3818 5
+ 3819 1
+ 3818 8
= 3820 3821
all 3822
spec 23 3744 2181
spec 3823 117 3824
spec 3817 17 3825
subst 3808 3809 3745 3814 3826
+ 1 117
= 3742 3828
= 3741 1
= 3741 133
refl 1746
law 3832
subst 3831 1736 3744 3792 3833
subst 3830 3766 3753 3771 3834
refl 3740
law 3836
subst 3829 1746 3753 3835 3837
subst 3743 3805 3745 3827 3838
subst 3743 3745 2036 3804 3839
= 3738 3828
refl 3736
law 3842
subst 3841 1745 1746 2181 3843
subst 3739 3740 2036 3840 3844
* 5 230
+ 3846 1732
= 1 3738
+ 3846 132
+ 3849 17
* 17 766
+ 3851 230
+ 3852 117
= 3853 1
+ 3846 138
+ 3851 3705
+ 3851 1
= 3856 3857
+ 230 1
+ 1 230
= 3859 3860
spec 15 132 2181
spec 3861 17 3862
refl 3855
law 3864
subst 3858 138 1732 3863 3865
+ 3852 1
+ 3851 3859
= 3867 3868
* 117 773
+ 3870 5
+ 3871 1
+ 3870 8
= 3872 3873
all 3874
spec 23 3846 2181
spec 3875 132 3876
spec 3869 17 3877
subst 3854 3855 3847 3866 3878
= 3737 1
+ 132 3846
spec 3861 3846 3862
= 3737 3859
spec 3790 5 3791
refl 1745
law 3885
subst 3883 1733 3846 3884 3886
subst 3880 3881 3849 3882 3887
subst 3841 1745 3849 3888 3843
subst 3739 3850 3847 3879 3889
subst 3848 3736 3847 3890 3843
+ 1732 3846
+ 117 230
+ 3893 3851
= 3894 1
+ 17 3849
+ 117 3857
+ 3851 118
= 3897 3898
spec 3762 3846 3763
spec 3899 132 3900
+ 17 3881
+ 230 3851
+ 117 3903
= 3904 118
refl 3902
law 3906
subst 3905 3881 3849 3882 3907
+ 3893 1
+ 117 3859
= 3909 3910
spec 3781 132 3782
spec 3911 3846 3912
subst 3895 3902 3896 3908 3913
subst 3895 3896 3847 3901 3914
+ 3893 3727
= 3916 3909
refl 1734
law 3918
subst 3917 1733 3846 3884 3919
+ 1 3727
= 3728 3921
refl 2035
law 3923
subst 3922 138 1732 3863 3924
subst 3735 1734 3892 3920 3925
subst 3735 3892 3847 3915 3926
subst 3735 3847 3736 3891 3927
subst 3735 3736 2036 3845 3928
mp 2037 3734 3929
intro 3930
mp 3732 3733 3931
intro 3932
mp 3726 2181 3933
intro 3934
gen 3935
mp 1749 2181 3936
intro 3937
dne 3938
mp 3714 2181 3939
intro 3940
gen 3941
mp 1752 2181 3942
intro 3943
dne 3944
intro 3945
gen 3946
gen 3947
gen 3948
gen 3949
mp 2053 3704 3950
intro 3951
+ 766 3716
+ 230 3718
= 3953 3954
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
= 3737 1894
imp 3962 89
all 3963
imp 3964 89
spec 3959 5 2181
spec 3963 1 2181
+ 17 1745
+ 17 1746
= 3968 3969
+ 1 3737
+ 1 3741
= 3971 3972
= 3737 3741
imp 3973 3974
* 773 117
+ 766 3976
+ 1 3977
= 3978 13
= 3977 5
imp 3979 3980
all 3981
spec 46 1745 2181
spec 3982 1746 3983
spec 3975 17 3984
+ 117 3737
= 3986 1
+ 117 3741
= 1 3988
= 3988 1
= 3988 118
refl 3969
law 3992
subst 3991 1746 3753 3835 3993
subst 3990 3754 3745 3765 3994
subst 3989 3969 3745 3995 3993
subst 3748 3745 3969 3996 3803
subst 3735 2036 3969 3997 2181
= 1 3728
subst 3999 2035 3847 3927 3924
= 3986 118
refl 3968
law 4002
subst 4001 1745 3849 3888 4003
subst 3987 3896 3847 3901 4004
subst 3987 3847 2035 4000 4005
subst 3987 2035 3969 3998 4006
mp 3970 3985 4007
mp 1747 3967 4008
intro 4009
mp 3965 3966 4010
intro 4011
mp 3961 2181 4012
intro 4013
gen 4014
mp 2039 2181 4015
intro 4016
dne 4017
mp 1901 2181 4018
intro 4019
gen 4020
mp 2042 2181 4021
intro 4022
dne 4023
intro 4024
gen 4025
gen 4026
gen 4027
gen 4028
mp 2048 3952 4029
intro 4030
spec 1519 1 2181
mp 1516 2181 2181
intro 4033
intro 4034
mp 1518 4032 4035
intro 4036
dne 4037
spec 3663 1 3664
= 2010 3496
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
+ 132 1489
= 2010 4047
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
imp 3416 2018
imp 4054 4055
spec 3550 1 3551
spec 3549 5 4057
spec 4056 0 4058
= 3559 4047
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 3416 4066
spec 3618 5 3619
spec 4067 1 4068
mp 2018 4069 2181
mp 3616 4059 4070
= 1489 17
imp 4072 89
all 4073
imp 4074 89
spec 3567 5 3568
imp 2022 4075
imp 4075 2022
imp 4078 89
imp 4077 4079
spec 1519 5 2181
mp 4077 2181 2181
intro 4082
intro 4083
mp 4080 4081 4084
intro 4085
dne 4086
mp 2022 4087 2181
mp 4075 4076 4088
mp 4046 4071 4089
mp 3566 4039 4090
mp 1514 4038 4091
intro 4092
mp 2023 2181 4093
mp 4078 2181 2181
intro 4095
intro 4096
mp 4080 4081 4097
intro 4098
dne 4099
spec 3663 5 3664
= 3472 2011
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 2018 4108
imp 3479 4109
all 4110
spec 3550 5 3551
spec 4111 1 4112
spec 3548 0 4113
spec 3618 1 3619
spec 3617 5 4115
mp 3616 4116 4070
mp 2018 4114 4117
spec 3567 1 3568
mp 1515 2181 2181
intro 4120
intro 4121
mp 1518 4032 4122
intro 4123
dne 4124
mp 1510 4125 2181
mp 1514 4119 4126
mp 3566 4118 4127
mp 4046 4101 4128
mp 4075 4100 4129
intro 4130
mp 2024 4094 4131
intro 4132
intro 4133
mp 2028 2181 4134
imp 2022 89
+ 51 364
= 4137 2011
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
+ 51 1489
= 2010 4145
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
= 3409 4145
imp 4153 89
all 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4144 3416
imp 4159 4160
spec 4111 51 4112
spec 4161 1 4162
imp 1478 1692
= 1490 117
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 1488 4169
imp 4170 89
imp 1484 4171
imp 4172 89
imp 4164 4173
imp 4174 89
imp 4175 89
all 4176
imp 1980 89
all 4178
imp 4179 89
spec 1726 5 2181
spec 4180 362 4181
imp 1478 1665
= 1490 132
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
imp 1488 4188
imp 4189 89
imp 1484 4190
imp 4191 89
imp 4183 4192
imp 4193 89
imp 4194 489
all 4195
imp 2085 4196
imp 4196 2085
imp 4198 89
imp 4197 4199
spec 2003 17 2181
mp 4197 2181 2181
intro 4202
intro 4203
mp 4200 4201 4204
intro 4205
dne 4206
mp 2085 4207 2181
spec 4195 1 4208
mp 4175 4209 2181
spec 3617 17 4115
+ 230 1489
= 3559 4212
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4194 4219
= 1 132
imp 1600 4221
= 1694 230
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
imp 224 4227
imp 4228 89
imp 553 4229
imp 4230 89
imp 4222 4231
imp 4232 89
+ 766 566
= 1545 4234
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4233 4241
all 4242
spec 1716 17 2181
spec 4243 362 4244
spec 4220 1 4245
mp 4175 4246 2181
mp 4066 4211 4247
subst 4108 1 51 4210 4248
mp 4159 2181 4249
intro 4250
gen 4251
mp 4177 4182 4252
intro 4253
dne 4254
mp 4152 4163 4255
= 3559 4145
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
spec 3617 51 4115
imp 1501 89
all 4265
spec 1726 1 2181
spec 1725 362 4267
imp 4175 489
all 4269
imp 4136 4270
imp 4270 4136
imp 4272 89
imp 4271 4273
spec 2003 5 2181
mp 4271 2181 2181
intro 4276
intro 4277
mp 4274 4275 4278
intro 4279
dne 4280
imp 2079 2022
imp 2022 2079
imp 4283 89
imp 4282 4284
mp 4283 2181 2181
intro 4286
intro 4287
mp 4285 2181 4288
intro 4289
dne 4290
mp 2022 4291 2181
mp 2079 2181 4292
intro 4293
mp 4136 4281 4294
spec 4269 1 4295
mp 1501 4296 2181
imp 4175 4066
+ 230 566
= 1545 4299
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 1980 4306
all 4307
spec 1716 5 2181
spec 4308 362 4309
spec 4298 1 4310
mp 1501 4311 2181
mp 3616 4116 4312
subst 3416 1 51 4297 4313
mp 4152 2181 4314
intro 4315
gen 4316
mp 4266 4268 4317
intro 4318
dne 4319
mp 4263 4264 4320
mp 4144 4256 4321
mp 2018 2181 4322
intro 4323
= 3409 3496
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 3518 3416
imp 4331 4332
spec 4111 0 4112
spec 4333 1 4334
mp 4046 4335 4089
spec 3617 0 4115
mp 2023 2181 2181
intro 4338
intro 4339
mp 2026 2181 4340
intro 4341
dne 4342
mp 2022 4343 2181
mp 1510 4125 4344
mp 1514 4119 4345
mp 3566 4337 4346
mp 3518 4336 4347
mp 2018 2181 4348
intro 4349
mp 4136 4324 4350
intro 4351
dne 4352
intro 4353
mp 2029 4135 4354
intro 4355
gen 4356
gen 4357
mp 2034 4031 4358
intro 4359
imp 1478 489
= 1490 51
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
imp 1488 4366
imp 4367 89
imp 1484 4368
imp 4369 89
imp 4361 4370
imp 4371 89
imp 4372 489
all 4373
imp 2009 4374
imp 4374 2009
imp 4376 89
imp 4375 4377
spec 2003 51 2181
mp 4376 2181 2181
intro 4380
intro 4381
mp 4378 4379 4382
intro 4383
dne 4384
= 363 362
imp 4386 89
all 4387
imp 4388 89
= 4137 4145
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
+ 51 69
+ 51 70
= 4397 4398
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
= 363 5
imp 4406 89
all 4407
imp 4408 89
imp 1600 489
= 1694 51
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
imp 224 4415
imp 4416 89
imp 553 4417
imp 4418 89
imp 4410 4419
imp 4420 89
imp 4421 489
all 4422
imp 4409 4423
imp 4405 4424
= 4397 1961
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4421 1692
all 4433
imp 191 4434
imp 4432 4435
all 4436
spec 1986 51 2181
spec 4437 51 4438
spec 4425 362 4439
= 3559 2011
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
spec 1840 362 2181
spec 4447 51 4448
mp 4396 4440 4449
+ 362 0
= 4451 362
spec 4387 0 2181
= 4451 1
+ 51 51
= 1 362
= 1 4455
= 4455 1
+ 51 0
s 4459
= 4460 198
add0 51
law 4462
refl 4460
law 4464
subst 4461 4459 51 4463 4465
addS 51 0
law 4467
subst 4458 4460 362 4466 4468
refl 4455
law 4470
subst 4457 4455 362 4469 4471
refl 362
law 4473
subst 4456 362 4455 4472 4474
+ 4455 0
add0 4455
law 4477
+ 1 0
= 4451 4479
refl 4451
law 4481
subst 4480 362 4455 4472 4482
subst 4454 4476 4455 4478 4483
subst 4454 4455 362 4475 4484
mp 4452 4453 4485
intro 4486
mp 4389 4450 4487
mp 4374 4385 4488
mp 2009 4360 4489
intro 4490
imp 4175 1502
spec 1504 5 2181
spec 4492 1 4493
mp 1501 4494 2181
imp 196 4075
imp 4075 196
imp 4497 89
imp 4496 4498
= 1489 117
imp 4500 89
all 4501
imp 4502 89
imp 196 4503
imp 4503 196
imp 4505 89
imp 4504 4506
imp 4507 89
imp 4175 4508
= 70 132
imp 4510 89
all 4511
imp 4512 89
imp 196 4513
imp 4513 196
imp 4515 89
imp 4514 4516
imp 4517 89
imp 1980 4518
all 4519
spec 1958 5 2181
spec 4520 362 4521
spec 4509 1 4522
mp 1501 4523 2181
mp 4496 2181 2181
intro 4525
intro 4526
mp 4499 4524 4527
intro 4528
dne 4529
mp 196 4530 2181
mp 4075 4100 4531
mp 2022 2181 4532
intro 4533
mp 197 4495 4534
intro 4535
gen 4536
intro 4537
mp 1999 2181 4538
= 0 51
= 346 51
imp 4541 89
all 4542
imp 4543 89
= 0 1
imp 4545 89
imp 557 4546
spec 194 0 2181
spec 4547 51 4548
spec 510 0 2181
mp 4544 4549 4550
spec 4269 1 2181
mp 1501 4552 2181
imp 4175 196
all 4554
imp 2022 4555
imp 4555 2022
imp 4557 89
imp 4556 4558
spec 1994 5 2181
mp 4556 2181 2181
intro 4561
intro 4562
mp 4559 4560 4563
intro 4564
dne 4565
mp 2022 4566 2181
spec 4554 1 4567
mp 1501 4568 2181
subst 1479 1 0 4569 2197
subst 4545 1 51 4553 4570
mp 4540 4551 4571
mp 89 2181 4572
intro 4573
gen 4574
mp 4266 4268 4575
intro 4576
dne 4577
intro 4578
intro 4579
mp 2000 4539 4580
intro 4581
gen 4582
mp 2004 4491 4583
intro 4584
+ 117 69
+ 0 70
= 4586 4587
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 1705 196
all 4595
imp 557 4596
imp 4594 4597
spec 1986 1 2181
spec 1985 0 4599
spec 4598 362 4600
mp 3566 4601 4127
= 4455 362
spec 1482 51 2181
mp 4603 4604 4475
intro 4605
mp 1484 4602 4606
intro 4607
mp 1990 2181 4608
spec 4554 1 2181
mp 1501 4610 2181
subst 3416 1 0 4611 4313
mp 4046 2181 4612
intro 4613
gen 4614
mp 4266 4268 4615
intro 4616
dne 4617
mp 3566 4039 4618
mp 1514 4038 4619
intro 4620
mp 1991 4609 4621
intro 4622
gen 4623
mp 1995 4585 4624
intro 4625
= 424 17
imp 4627 89
all 4628
imp 4629 89
= 174 132
imp 4631 89
all 4632
imp 4633 89
imp 1605 109
imp 4634 4635
imp 1818 4636
all 4637
spec 1808 5 2181
spec 4638 1 4639
spec 1806 17 4640
+ 230 153
= 4642 1706
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
+ 766 1563
= 1562 4650
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
+ 766 1561
= 4658 1564
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
imp 4665 1571
imp 4657 4666
+ 117 1893
= 3741 4668
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
+ 117 1891
+ 17 1893
= 4676 4677
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
= 3741 4677
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
imp 4684 4691
imp 4675 4692
all 4693
all 4694
spec 1830 5 2181
spec 4695 1 4696
spec 1828 117 4697
spec 4667 17 4698
imp 1599 4221
= 1667 230
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
imp 692 4705
imp 4706 89
imp 747 4707
imp 4708 89
imp 4700 4709
imp 4710 89
= 1572 4650
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4711 4718
= 1 230
imp 1600 4720
= 1694 766
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
imp 224 4726
imp 4727 89
imp 553 4728
imp 4729 89
imp 4721 4730
imp 4731 89
+ 773 566
= 1545 4733
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
imp 4732 4740
all 4741
spec 1716 117 2181
spec 4742 5 4743
spec 4719 1 4744
mp 1980 4745 2181
mp 4306 4699 4746
mp 4649 4747 2181
mp 1713 4641 4748
mp 1977 2181 2181
intro 4750
intro 4751
mp 1979 2181 4752
intro 4753
dne 4754
= 346 251
imp 4756 89
all 4757
imp 4758 89
= 346 228
imp 4760 89
all 4761
imp 4762 89
= 229 5
imp 4764 89
all 4765
imp 4766 89
imp 4767 557
imp 4763 4768
imp 113 557
imp 553 4770
all 4771
spec 130 51 2181
spec 4772 173 4773
spec 4769 5 4774
= 2 117
imp 4776 89
all 4777
imp 4778 89
imp 102 510
spec 180 0 2181
spec 4780 17 4781
spec 102 17 2181
mp 4779 4782 4783
mp 4759 4775 4784
mp 4630 4785 2181
mp 553 4755 4786
mp 224 2181 2181
intro 4788
intro 4789
mp 1975 4787 4790
intro 4791
dne 4792
mp 224 4749 4793
mp 4630 4794 2181
intro 4795
gen 4796
intro 4797
intro 4798
gen 4799
gen 4800
gen 4801
mp 1987 4626 4802
intro 4803
+ 132 153
= 4805 1546
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
+ 0 1563
= 1572 4813
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 1534
spec 1559 5 2181
spec 4821 17 4822
+ 230 1561
= 4824 1564
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
+ 17 1733
= 4832 1746
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 1818 4839
all 4840
spec 1583 5 2181
spec 4841 1 4842
spec 1581 17 4843
+ 230 1563
= 1572 4845
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 1678 4852
spec 4243 5 4244
spec 4853 1 4854
mp 1705 4855 2181
mp 1713 4844 4856
subst 4831 1 0 2181 4857
mp 4812 4823 4858
intro 4859
mp 1951 2181 4860
imp 1599 196
= 1667 0
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
imp 692 4867
imp 4868 89
imp 747 4869
imp 4870 89
imp 4862 4871
imp 4872 89
imp 4873 89
all 4874
imp 1943 89
all 4876
imp 4877 89
spec 1726 0 2181
spec 4878 5 4879
= 117 0
imp 4881 196
+ 1563 5
= 4883 0
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
imp 1605 4888
imp 4889 89
imp 633 4890
imp 4891 89
imp 4882 4892
imp 4893 89
imp 4894 196
spec 1945 17 2181
spec 4895 1 4896
mp 4873 4897 2181
= 4824 4813
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
imp 4905 109
imp 109 4905
imp 4907 89
imp 4906 4908
= 17 132
imp 4881 4910
= 424 132
imp 4912 89
all 4913
imp 4914 89
+ 1563 117
= 4916 230
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
imp 4915 4921
imp 4922 89
imp 633 4923
imp 4924 89
imp 4911 4925
imp 4926 89
+ 766 1733
+ 0 1736
= 4928 4929
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 4936 1653
imp 1653 4936
imp 4938 89
imp 4937 4939
imp 4940 89
imp 4894 4941
imp 4927 4942
= 5 230
imp 1859 4944
= 1866 766
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
imp 765 4950
imp 4951 89
imp 1865 4952
imp 4953 89
imp 4945 4954
imp 4955 89
imp 1859 196
= 1879 0
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
imp 1646 4962
imp 4963 89
imp 1865 4964
imp 4965 89
imp 4957 4966
imp 4967 89
+ 773 1891
+ 0 1893
= 4969 4970
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
all 4975
imp 4976 89
imp 4977 109
imp 109 4977
imp 4979 89
imp 4978 4980
imp 4981 89
imp 4968 4982
imp 4956 4983
all 4984
= 230 0
= 5 766
imp 4986 4987
= 346 766
imp 4989 89
all 4990
imp 4991 89
+ 1893 17
= 4993 773
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
imp 862 4998
imp 4999 89
imp 4992 5000
imp 5001 89
imp 4988 5002
imp 5003 89
imp 4986 1692
= 7 766
imp 5006 89
all 5007
imp 5008 89
+ 1893 5
= 5010 117
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
imp 5009 5015
imp 5016 89
imp 4992 5017
imp 5018 89
imp 5005 5019
imp 5020 89
+ 869 3716
+ 132 3718
= 5022 5023
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 5030 109
imp 109 5030
imp 5032 89
imp 5031 5033
imp 5034 89
imp 5021 5035
imp 5004 5036
all 5037
all 5038
= 766 0
imp 5040 1860
= 346 773
imp 5042 89
all 5043
imp 5044 89
= 174 773
imp 5046 89
all 5047
imp 5048 89
+ 3718 17
= 5050 132
imp 5051 89
all 5052
imp 5053 89
imp 5054 89
imp 5049 5055
imp 5056 89
imp 5045 5057
imp 5058 89
imp 5041 5059
imp 5060 89
imp 5040 1692
= 7 773
imp 5063 89
all 5064
imp 5065 89
+ 3718 5
= 5067 117
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
imp 5066 5072
imp 5073 89
imp 5045 5074
imp 5075 89
imp 5062 5076
imp 5077 89
* 869 5
+ 230 5079
* 869 1
+ 132 5081
= 5080 5082
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 109
imp 109 5089
imp 5091 89
imp 5090 5092
imp 5093 89
imp 5078 5094
imp 5061 5095
all 5096
all 5097
all 5098
spec 1912 17 2181
spec 5099 117 5100
spec 5039 0 5101
spec 4985 5 5102
spec 4943 1 5103
mp 1926 5104 2181
mp 4873 5105 2181
mp 4906 2181 2181
intro 5107
intro 5108
mp 4909 5106 5109
intro 5110
dne 5111
= 566 132
imp 5113 89
all 5114
imp 5115 89
= 1563 5
imp 5117 89
all 5118
imp 5119 89
= 4832 4929
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 5120 5127
spec 1765 17 2181
spec 5128 117 5129
mp 5116 5130 2181
mp 4905 5112 5131
subst 1653 1 0 4898 5132
mp 1600 2181 5133
intro 5134
gen 5135
mp 4875 4880 5136
intro 5137
dne 5138
intro 5139
mp 1952 4861 5140
intro 5141
intro 5142
gen 5143
gen 5144
gen 5145
mp 1959 4804 5146
intro 5147
= 0 0
imp 1600 5149
+ 70 0
= 5151 0
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
imp 553 5156
imp 5157 89
imp 553 5158
imp 5159 89
imp 5150 5160
imp 5161 89
= 1915 0
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
imp 919 5167
imp 5168 89
imp 747 5169
imp 5170 89
imp 1601 5171
imp 5172 89
imp 4873 109
imp 5173 5174
imp 4881 1600
+ 1563 17
= 5177 0
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
imp 4634 5182
imp 5183 89
imp 633 5184
imp 5185 89
imp 5176 5186
imp 5187 89
imp 4894 109
imp 5188 5189
all 5190
all 5175
all 5192
spec 1931 0 2181
spec 5193 5 5194
spec 5191 1 5195
spec 5175 0 5196
mp 1943 5197 2181
refl 0
law 5199
intro 5200
mp 5150 2181 5201
mp 553 2181 2181
* 5 0
+ 5204 0
= 5205 0
spec 5153 0 2181
* 17 0
+ 5208 0
= 5209 1
= 5209 4479
mul0 5
law 5212
refl 5205
law 5214
subst 5211 5204 0 5213 5215
subst 5210 2211 0 2213 5216
mp 5206 5207 5217
intro 5218
mp 5155 5203 5219
intro 5220
intro 5221
mp 5159 5202 5222
intro 5223
mp 5162 5198 5224
intro 5225
gen 5226
gen 5227
mp 1946 5148 5228
intro 5229
imp 1599 89
imp 4915 1917
imp 5232 89
= 5177 230
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
imp 4634 5238
imp 5239 89
= 117 17
imp 1636 5235
imp 5242 89
imp 5241 89
imp 109 5244
= 229 230
imp 5246 89
all 5247
imp 5248 89
+ 1561 117
= 5250 230
imp 5251 89
imp 5249 5252
imp 5253 89
= 1375 766
imp 5255 89
all 5256
imp 5257 89
* 230 17
+ 5259 132
= 5260 766
imp 5261 89
imp 5258 5262
imp 5263 89
+ 1733 1
= 5265 766
imp 5266 89
imp 5009 5267
imp 5268 89
= 132 1
imp 5270 89
imp 37 5271
imp 5272 89
imp 5269 5273
imp 5264 5274
= 3041 773
imp 5276 89
all 5277
imp 5278 89
* 766 117
+ 5280 230
= 5281 773
imp 5282 89
imp 5279 5283
imp 5284 89
+ 1891 1
= 5286 773
imp 5287 89
imp 5066 5288
imp 5289 89
= 230 1
imp 5291 89
imp 1652 5292
imp 5293 89
imp 5290 5294
imp 5285 5295
all 5296
= 424 869
imp 5298 89
all 5299
imp 5300 89
* 773 132
+ 5302 17
= 5303 869
imp 5304 89
imp 5301 5305
imp 5306 89
= 7 869
imp 5308 89
all 5309
imp 5310 89
+ 3716 1
= 5312 869
imp 5313 89
imp 5311 5314
imp 5315 89
= 132 5
imp 5317 1654
imp 5318 89
imp 5316 5319
imp 5307 5320
all 5321
all 5322
= 424 902
imp 5324 89
all 5325
imp 5326 89
* 869 117
+ 5328 17
= 5329 902
imp 5330 89
imp 5327 5331
imp 5332 89
= 7 902
imp 5334 89
all 5335
imp 5336 89
+ 5079 1
= 5338 902
imp 5339 89
imp 5337 5340
imp 5341 89
imp 5342 1656
imp 5333 5343
all 5344
all 5345
all 5346
= 1638 2532
imp 5348 89
imp 1636 5349
imp 5350 89
= 1647 2532
imp 5352 89
imp 1646 5353
imp 5354 89
imp 5355 1656
imp 5351 5356
all 5357
all 5358
all 5359
all 5360
spec 1663 230 2181
spec 5361 132 5362
spec 5347 5 5363
spec 5323 117 5364
spec 5297 1 5365
spec 5275 17 5366
mp 5254 5367 2181
mp 5243 5368 2181
mp 5241 2181 2181
intro 5370
intro 5371
mp 5245 5369 5372
intro 5373
dne 5374
intro 5375
mp 1636 2181 2181
mp 5234 5377 2181
intro 5378
mp 5243 5376 5379
mp 5241 2181 5380
intro 5381
gen 5382
mp 5236 2181 5383
intro 5384
dne 5385
intro 5386
mp 5237 2181 2181
intro 5388
intro 5389
mp 5239 2181 5390
intro 5391
dne 5392
mp 5237 5387 5393
intro 5394
mp 4634 2181 2181
intro 5396
intro 5397
mp 5239 2181 5398
intro 5399
dne 5400
mp 4634 5395 5401
intro 5402
= 5 132
imp 4881 5404
imp 633 5240
imp 5406 89
imp 5405 5407
mp 5406 2181 2181
intro 5409
intro 5410
mp 5408 2181 5411
intro 5412
dne 5413
= 0 117
imp 5415 89
= 2 132
imp 5417 89
all 5418
imp 5419 89
imp 4546 557
imp 102 5421
spec 215 0 2181
spec 5422 117 5423
spec 102 117 2181
mp 5420 5424 5425
subst 196 0 117 2181 5200
mp 4881 2181 5427
intro 5428
mp 5416 5426 5429
mp 633 5414 5430
mp 5240 5403 5431
intro 5432
mp 4915 2181 2181
mp 1916 5434 2181
intro 5435
mp 5233 5433 5436
mp 37 2181 5437
intro 5438
gen 5439
mp 1918 2181 5440
intro 5441
dne 5442
intro 5443
mp 1919 2181 2181
intro 5445
intro 5446
mp 1921 2181 5447
intro 5448
dne 5449
mp 1919 5444 5450
intro 5451
mp 919 2181 2181
intro 5453
intro 5454
mp 1921 2181 5455
intro 5456
dne 5457
mp 919 5452 5458
intro 5459
mp 1923 2181 2181
intro 5461
intro 5462
mp 1925 2181 5463
intro 5464
dne 5465
= 0 17
imp 5467 89
spec 5422 17 5423
mp 4779 5469 4783
subst 196 0 17 2181 5200
mp 1599 2181 5471
intro 5472
mp 5468 5470 5473
mp 747 5466 5474
mp 1922 5460 5475
mp 109 2181 5476
intro 5477
mp 1666 2181 2181
intro 5479
intro 5480
mp 1677 2181 5481
intro 5482
dne 5483
mp 1599 5484 2181
subst 1479 1 117 5485 2197
mp 1914 2181 2181
intro 5487
intro 5488
mp 1925 2181 5489
intro 5490
dne 5491
mp 1599 5492 2181
subst 1653 117 1 5486 5493
mp 109 2181 5494
intro 5495
mp 5231 5478 5496
intro 5497
dne 5498
intro 5499
intro 5500
gen 5501
gen 5502
gen 5503
gen 5504
mp 1932 5230 5505
intro 5506
imp 1859 89
+ 132 3716
+ 17 3718
= 5509 5510
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
= 424 766
imp 5518 89
all 5519
imp 5520 89
imp 5009 1653
imp 5521 5522
imp 5517 5523
+ 117 5079
+ 17 5081
= 5525 5526
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
all 5531
imp 5532 89
imp 5066 109
imp 5049 5534
imp 5533 5535
all 5536
spec 1808 132 2181
spec 5537 5 5538
spec 5524 1 5539
= 1892 4677
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
+ 230 1893
= 4676 5548
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
+ 766 3718
= 5509 5556
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
= 3953 5510
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 5570 5517
imp 5563 5571
+ 117 5081
= 5080 5573
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
= 5080 5526
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
imp 5533 5587
imp 5580 5588
all 5589
* 902 5
+ 132 5591
* 902 1
+ 117 5593
= 5592 5594
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
+ 117 5591
+ 17 5593
= 5602 5603
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
= 5592 5603
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 5610 5617
imp 5601 5618
all 5619
all 5620
spec 1830 132 2181
spec 5621 5 5622
spec 5590 117 5623
spec 5572 1 5624
imp 4986 4221
= 5010 230
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
imp 5009 5631
imp 5632 89
imp 4992 5633
imp 5634 89
imp 5626 5635
imp 5636 89
+ 17 3716
= 5638 5556
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 5637 5645
spec 4742 132 4743
spec 5646 5 5647
mp 1877 5648 2181
mp 5555 5625 5649
+ 230 3716
= 5651 5510
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 5658 5570
imp 3961 5659
+ 773 5079
= 5661 5573
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
= 5661 5526
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5533 5675
imp 5668 5676
all 5677
spec 5621 117 5622
spec 5678 17 5679
spec 5660 1 5680
mp 1901 5681 2181
+ 17 1891
= 5683 1894
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
+ 117 3716
= 5691 5510
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
+ 117 3718
= 5638 5699
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5698 5706
+ 17 5079
= 5708 5573
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
imp 5533 5715
all 5716
spec 1583 132 2181
spec 5717 1 5718
spec 5707 17 5719
imp 4986 1665
= 5010 132
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
imp 5009 5726
imp 5727 89
imp 4992 5728
imp 5729 89
imp 5721 5730
imp 5731 89
= 5638 3954
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 5732 5739
spec 4243 132 4244
spec 5740 1 5741
mp 1890 5742 2181
mp 5690 5720 5743
mp 4691 5682 5744
mp 5547 5650 5745
mp 4684 5540 5746
mp 1874 2181 2181
intro 5748
intro 5749
mp 1876 2181 5750
intro 5751
dne 5752
= 0 132
imp 5754 89
= 2 230
imp 5756 89
all 5757
imp 5758 89
spec 5422 132 5423
spec 102 132 2181
mp 5759 5760 5761
subst 196 0 132 2181 5200
mp 1859 2181 5763
intro 5764
mp 5755 5762 5765
mp 1865 5753 5766
mp 765 2181 2181
intro 5768
intro 5769
mp 1872 5767 5770
intro 5771
dne 5772
mp 765 5747 5773
mp 1887 2181 2181
intro 5775
intro 5776
mp 1889 2181 5777
intro 5778
dne 5779
mp 1865 5780 5766
mp 1646 2181 2181
intro 5782
intro 5783
mp 1885 5781 5784
intro 5785
dne 5786
mp 1646 5774 5787
mp 109 2181 5788
intro 5789
mp 1878 2181 2181
intro 5791
intro 5792
mp 1889 2181 5793
intro 5794
dne 5795
mp 1859 5796 2181
subst 1479 1 17 5797 2197
+ 230 1842
+ 132 48
= 5799 5800
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
imp 5807 5241
imp 5241 5807
imp 5809 89
imp 5808 5810
+ 766 1842
= 5812 1844
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5819 5270
imp 5270 5819
imp 5821 89
imp 5820 5822
imp 5823 89
spec 1857 117 2181
spec 5824 17 5825
mp 5808 2181 2181
intro 5827
intro 5828
mp 5811 5826 5829
intro 5830
dne 5831
+ 766 69
+ 230 70
= 5833 5834
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
subst 5841 132 0 2181 2181
mp 5807 5832 5842
subst 5270 17 1 5798 5843
mp 1861 2181 2181
intro 5845
intro 5846
mp 1876 2181 5847
intro 5848
dne 5849
mp 1859 5850 2181
subst 1653 117 1 5844 5851
mp 109 2181 5852
intro 5853
mp 5508 5790 5854
intro 5855
dne 5856
intro 5857
mp 1902 2181 5858
= 4676 1894
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
= 1892 4668
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
= 3953 5023
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 5517 5570
imp 5880 5881
spec 5678 5 5679
spec 5882 17 5883
= 5638 5023
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
imp 5517 5891
spec 5717 5 5718
spec 5892 117 5893
mp 5555 5894 5649
mp 5873 5884 5895
subst 1692 5 1 2181 2188
subst 5739 1 5 5897 5743
mp 5866 5896 5898
intro 5899
mp 1903 5859 5900
intro 5901
intro 5902
intro 5903
gen 5904
gen 5905
gen 5906
gen 5907
gen 5908
mp 1913 5507 5909
intro 5910
* 0 17
+ 132 5912
= 5913 1
= 1843 1
+ 17 0
add0 17
law 5917
= 1843 118
spec 49 1 2181
refl 1844
law 5921
subst 5919 48 0 5920 5922
subst 5915 5916 17 5918 5923
subst 5914 1844 17 5924 2181
= 1 5913
= 5913 133
spec 49 5 2181
refl 1843
law 5929
subst 5927 1842 0 5928 5930
subst 5914 2735 117 2741 5931
subst 5926 1843 117 5932 5930
subst 5270 1843 17 5925 5933
mp 5241 2181 5934
intro 5935
gen 5936
mp 1847 2181 5937
intro 5938
dne 5939
mp 37 2181 5940
intro 5941
gen 5942
mp 1850 2181 5943
intro 5944
dne 5945
intro 5946
mp 1852 2181 5947
+ 132 1842
= 5949 1844
imp 5950 89
all 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
+ 17 1842
= 5957 1844
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
spec 1840 0 2181
spec 5964 5 5965
subst 5956 5 1 2181 5966
intro 5967
mp 1853 5948 5968
intro 5969
gen 5970
gen 5971
mp 1858 5911 5972
intro 5973
+ 5 5208
+ 5 70
= 5975 5976
imp 5977 89
all 5978
imp 5979 89
spec 1837 0 2181
+ 1 5204
= 5982 5982
spec 5978 0 2181
refl 5982
law 5985
mp 5983 5984 5986
intro 5987
mp 5980 5981 5988
intro 5989
gen 5990
gen 5991
mp 1841 5974 5992
intro 5993
= 5651 5023
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
all 5999
+ 230 5081
= 5661 6001
imp 6002 89
all 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
+ 869 5591
+ 766 5593
= 6009 6010
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
all 6015
imp 6016 89
* 869 138
+ 773 6018
= 6019 6001
imp 6020 89
all 6021
imp 6022 89
spec 6015 140 2181
* 773 140
+ 766 6025
* 773 25
+ 132 6027
= 6026 6028
spec 6021 25 2181
= 6019 1
+ 3977 3716
* 869 132
+ 773 6033
* 869 17
+ 6034 6035
= 6036 1
* 773 17
+ 230 6038
+ 6039 3716
+ 766 5328
+ 6041 6035
= 6042 1
+ 5651 6038
+ 766 6035
+ 6045 5328
= 6046 1
+ 5023 6038
+ 5080 5328
= 6049 1
* 1 773
+ 3818 132
+ 6051 6052
* 869 140
+ 230 6054
= 1 6055
= 6055 1
+ 6051 3818
+ 132 6058
* 5 869
* 117 869
+ 6060 6061
+ 230 6062
= 6063 1
+ 132 3818
+ 6051 6065
+ 230 6061
+ 6060 6067
+ 6060 1
= 6068 6069
spec 3861 3818 3862
refl 6066
law 6072
subst 6070 6065 6052 6071 6073
+ 230 6069
+ 6060 3859
= 6075 6076
+ 766 8
+ 766 1
+ 5 6079
= 6078 6080
all 6081
spec 34 132 2181
spec 6082 6051 6083
spec 6077 3818 6084
subst 6064 6066 6053 6074 6085
= 6055 3859
= 6054 1
* 773 42
* 869 1794
= 6090 1
+ 3718 6038
+ 5079 5328
= 6093 1
+ 6051 6038
+ 6060 5328
= 6096 6069
* 1 869
= 5081 6098
spec 66 773 2181
spec 6099 17 6100
refl 6095
law 6102
subst 6097 6038 3818 6101 6103
+ 1 5328
= 6093 6105
spec 6099 1 6100
refl 6092
law 6108
subst 6106 3718 6051 6107 6109
subst 6094 6095 6058 6104 6110
* 869 8
+ 5079 5081
= 6112 6113
* 902 8
+ 5591 5593
= 6115 6116
all 6117
spec 74 773 2181
spec 6118 1 6119
spec 6114 17 6120
subst 6091 6092 6058 6111 6121
= 6054 5081
= 118 3828
spec 15 17 2181
spec 6124 1 6125
refl 6027
law 6127
subst 6123 25 42 6126 6128
subst 6088 6089 6058 6122 6129
refl 6028
law 6131
subst 6087 6027 6058 6130 6132
subst 6057 6059 6053 6086 6133
subst 6056 6028 6053 6134 6132
+ 6051 132
+ 6136 3818
+ 6060 230
+ 6138 6061
= 6139 1
+ 6138 1
= 6141 6076
* 17 902
+ 6143 5
+ 6144 1
+ 6143 8
= 6145 6146
all 6147
spec 23 6051 2181
spec 6148 132 6149
spec 6142 3818 6150
subst 6140 6066 6053 6074 6151
+ 6136 6038
+ 6138 5328
= 6154 6141
refl 6153
law 6156
subst 6155 6038 3818 6101 6157
= 6049 6105
= 5080 1
+ 132 6051
spec 3861 6051 3862
= 5080 3859
refl 5023
law 6164
subst 6163 3718 6051 6107 6165
subst 6160 6161 6136 6162 6166
refl 6048
law 6168
subst 6159 5023 6136 6167 6169
subst 6050 6153 6137 6158 6170
subst 6050 6137 6053 6152 6171
subst 6050 6053 6028 6135 6172
= 6046 6105
refl 6044
law 6175
subst 6174 5651 5023 2181 6176
subst 6047 6048 6028 6173 6177
* 5 773
+ 3818 230
+ 6179 6180
= 1 6046
+ 6179 230
+ 6183 3818
* 17 869
+ 6185 766
+ 6186 6061
= 6187 1
+ 230 3818
+ 6179 6189
+ 766 6061
+ 6185 6191
+ 6185 1
= 6192 6193
+ 1 766
= 6079 6195
spec 15 230 2181
spec 6196 3818 6197
refl 6190
law 6199
subst 6194 6189 6180 6198 6200
+ 6186 1
+ 6185 6079
= 6202 6203
* 117 902
+ 6205 5
+ 6206 1
+ 6205 8
= 6207 6208
all 6209
spec 23 6179 2181
spec 6210 230 6211
spec 6204 3818 6212
subst 6188 6190 6181 6201 6213
+ 6183 6038
+ 6186 5328
= 6216 6202
refl 6215
law 6218
subst 6217 6038 3818 6101 6219
= 6045 1
+ 230 6179
spec 6196 6179 6197
= 6045 6079
spec 6099 5 6100
refl 5651
law 6226
subst 6224 3716 6179 6225 6227
subst 6221 6222 6183 6223 6228
subst 6174 5651 6183 6229 6176
subst 6047 6215 6184 6220 6230
subst 6047 6184 6181 6214 6231
subst 6182 6044 6181 6232 6176
+ 6180 6179
+ 6061 766
+ 6235 6185
= 6236 1
+ 3818 6183
+ 6061 6193
+ 6061 1
+ 6185 6240
= 6239 6241
* 132 902
+ 6243 8
+ 6243 1
+ 5 6245
= 6244 6246
all 6247
spec 34 3818 2181
spec 6248 6179 6249
spec 6242 230 6250
+ 3818 6222
+ 766 6185
+ 6061 6253
= 6254 6240
refl 6252
law 6256
subst 6255 6222 6183 6223 6257
+ 6235 1
+ 6061 6079
= 6259 6260
+ 6243 5
+ 6262 1
= 6263 6244
all 6264
spec 23 3818 2181
spec 6265 230 6266
spec 6261 6179 6267
subst 6237 6252 6238 6258 6268
subst 6237 6238 6181 6251 6269
+ 6180 3716
+ 6235 6035
= 6272 6259
refl 6271
law 6274
subst 6273 3716 6179 6225 6275
+ 1 6035
= 6042 6277
= 6041 1
= 6041 6079
refl 6039
law 6281
subst 6280 6038 3818 6101 6282
subst 6279 6189 6180 6198 6283
refl 6040
law 6285
subst 6278 6039 6180 6284 6286
subst 6043 6271 6234 6276 6287
subst 6043 6234 6181 6270 6288
subst 6043 6181 6044 6233 6289
subst 6043 6044 6028 6178 6290
= 6036 6277
refl 6032
law 6293
subst 6292 3977 6039 2181 6294
subst 6037 6040 6028 6291 6295
+ 3870 766
+ 6179 6297
= 1 6036
+ 6297 6179
* 132 869
+ 6301 773
+ 6302 6185
= 6303 1
+ 6179 766
+ 3870 6305
+ 6301 6193
+ 6301 1
+ 6185 6308
= 6307 6309
* 230 902
+ 6311 8
+ 6311 1
+ 5 6313
= 6312 6314
all 6315
spec 34 3870 2181
spec 6316 6179 6317
spec 6310 766 6318
+ 766 6179
+ 3870 6320
+ 773 6185
+ 6301 6322
= 6323 6308
+ 773 1
+ 1 773
= 6325 6326
spec 15 766 2181
spec 6327 6179 6328
refl 6321
law 6330
subst 6324 6320 6305 6329 6331
+ 6302 1
+ 6301 6325
= 6333 6334
+ 6311 5
+ 6336 1
= 6337 6312
all 6338
spec 23 3870 2181
spec 6339 766 6340
spec 6335 6179 6341
subst 6304 6321 6306 6332 6342
subst 6304 6306 6298 6319 6343
+ 6297 3716
+ 6302 6035
= 6346 6333
refl 6345
law 6348
subst 6347 3716 6179 6225 6349
= 6034 1
+ 766 3870
spec 6327 3870 6328
= 6034 6325
spec 6099 117 6100
refl 3977
law 6356
subst 6354 3976 3870 6355 6357
subst 6351 6352 6297 6353 6358
subst 6292 3977 6297 6359 6294
subst 6037 6345 6300 6350 6360
subst 6037 6300 6298 6344 6361
subst 6299 6032 6298 6362 6294
+ 6179 3870
+ 766 6364
+ 6185 6301
+ 773 6366
= 6367 1
+ 6179 6352
+ 773 6301
+ 6185 6370
= 6371 6193
refl 6369
law 6373
subst 6372 6352 6297 6353 6374
+ 773 6193
+ 6185 6325
= 6376 6377
+ 869 8
+ 869 1
+ 5 6380
= 6379 6381
all 6382
spec 34 766 2181
spec 6383 6179 6384
spec 6378 3870 6385
subst 6368 6369 6298 6375 6386
= 6019 6325
= 6018 1
* 773 1794
* 869 1732
= 6391 1
+ 3716 3976
+ 6035 6033
= 6394 1
+ 6179 3976
+ 6185 6033
= 6397 6193
refl 6396
law 6399
subst 6398 3976 3870 6355 6400
+ 1 6033
= 6394 6402
refl 6393
law 6404
subst 6403 3716 6179 6225 6405
subst 6395 6396 6364 6401 6406
* 869 25
+ 6035 5081
= 6408 6409
spec 6118 5 6119
spec 6410 117 6411
subst 6392 6393 6364 6407 6412
= 6018 5081
spec 2731 5 2732
refl 6025
law 6416
subst 6414 140 1794 6415 6417
subst 6389 6390 6364 6413 6418
refl 6026
law 6420
subst 6388 6025 6364 6419 6421
subst 6031 6365 6298 6387 6422
subst 6031 6298 6032 6363 6423
subst 6031 6032 6028 6296 6424
mp 6029 6030 6425
intro 6426
mp 6023 6024 6427
intro 6428
mp 6017 2181 6429
intro 6430
gen 6431
mp 5997 2181 6432
intro 6433
dne 6434
mp 6008 2181 6435
intro 6436
gen 6437
mp 6000 2181 6438
intro 6439
dne 6440
mp 5880 2181 6441
intro 6442
gen 6443
mp 1749 2181 6444
intro 6445
dne 6446
mp 5873 2181 6447
intro 6448
gen 6449
mp 1752 2181 6450
intro 6451
dne 6452
intro 6453
intro 6454
gen 6455
gen 6456
gen 6457
gen 6458
mp 1831 5994 6459
intro 6460
imp 592 1653
imp 126 6462
spec 219 5 2181
spec 6463 1 6464
+ 5 132
= 424 6466
imp 6467 89
all 6468
imp 6469 89
imp 6470 126
imp 1825 6471
+ 5 230
= 174 6473
imp 6474 89
all 6475
imp 6476 89
imp 6477 113
imp 4684 6478
all 6479
spec 1802 17 2181
spec 6480 5 6481
spec 6472 1 6482
mp 1571 6483 2181
= 118 1794
imp 6485 89
all 6486
imp 6487 89
= 424 5
imp 6489 89
all 6490
imp 6491 89
imp 815 6492
imp 4915 6493
= 229 17
imp 6495 89
all 6496
imp 6497 89
imp 113 4767
imp 6498 6499
all 6500
spec 130 6 2181
spec 6501 17 6502
spec 6494 42 6503
mp 919 6504 2181
= 25 42
spec 6486 1 2181
mp 6506 6507 6126
intro 6508
mp 6488 6505 6509
mp 1798 6484 6510
mp 113 6465 6511
= 7 1735
imp 6513 89
all 6514
imp 6515 89
= 174 6466
imp 6517 89
all 6518
imp 6519 89
imp 6520 113
imp 1818 6521
spec 6480 1 6481
spec 6522 5 6523
+ 132 1736
= 4832 6525
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 1825 6532
= 5683 4668
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 4684 6540
all 6541
spec 1583 17 2181
spec 6542 5 6543
spec 6533 1 6544
mp 1571 6545 2181
mp 1580 6524 6546
= 118 1735
imp 6548 89
all 6549
imp 6550 89
imp 815 191
imp 4634 6552
+ 5 17
imp 113 6492
imp 4630 6555
all 6556
spec 130 198 2181
spec 6557 17 6558
spec 6553 6554 6559
mp 692 6560 2181
= 18 6554
spec 6549 5 2181
spec 6124 5 6125
mp 6562 6563 6564
intro 6565
mp 6551 6561 6566
mp 6516 6547 6567
mp 209 6512 6568
intro 6569
intro 6570
intro 6571
gen 6572
gen 6573
gen 6574
mp 1809 6461 6575
intro 6576
= 174 17
imp 6578 89
all 6579
imp 6580 89
spec 186 5 2181
+ 1794 1
= 6583 17
imp 6584 89
all 6585
imp 6586 89
= 424 1732
imp 6588 89
all 6589
imp 6590 89
+ 1732 1
= 6592 5
imp 6593 89
all 6594
imp 6595 89
imp 6596 6492
imp 6591 6597
spec 6501 42 6502
spec 6598 5 6599
mp 1798 6600 2181
imp 191 6596
imp 1818 6602
+ 17 230
+ 6604 1
= 6605 5
imp 6606 89
all 6607
imp 6608 89
imp 191 6609
imp 4684 6610
all 6611
spec 1792 17 2181
spec 6612 1 6613
spec 6603 5 6614
mp 1580 6615 6546
imp 600 692
spec 226 5 2181
spec 6617 1 6618
mp 205 6619 2181
mp 224 6616 6620
mp 6587 6601 6621
mp 6581 6582 6622
intro 6623
dne 6624
intro 6625
intro 6626
gen 6627
gen 6628
gen 6629
mp 1803 6577 6630
intro 6631
= 25 173
imp 6633 89
all 6634
imp 6635 89
= 118 251
imp 6637 89
all 6638
imp 6639 89
imp 6492 126
imp 6640 6641
= 133 17
imp 6643 89
all 6644
imp 6645 89
imp 113 815
imp 6646 6647
all 6648
spec 130 5 2181
spec 6649 6 6650
spec 6642 1 6651
spec 107 5 2181
mp 6636 6652 6653
mp 191 6654 2181
= 3775 17
imp 6656 89
all 6657
imp 6658 89
= 164 17
imp 6660 89
all 6661
imp 6662 89
= 3775 140
imp 6664 89
all 6665
imp 6666 89
+ 132 230
+ 6668 1
= 6669 138
imp 6670 89
all 6671
imp 6672 89
= 139 5
imp 6674 89
all 6675
imp 6676 89
= 6669 5
imp 6678 89
all 6679
imp 6680 89
imp 6677 6681
imp 6673 6682
+ 230 766
+ 6684 1
= 6685 17
imp 6686 89
all 6687
imp 6688 89
= 6685 5
imp 6690 89
all 6691
imp 6692 89
imp 113 6693
imp 6689 6694
all 6695
spec 130 1735 2181
spec 6696 25 6697
spec 6683 5 6698
= 118 117
imp 6700 89
all 6701
imp 6702 89
= 133 132
imp 6704 89
all 6705
imp 6706 89
= 3859 5
imp 6708 89
all 6709
imp 6710 89
= 6669 3778
imp 6712 89
all 6713
imp 6714 89
imp 6711 6715
imp 6707 6716
= 3859 230
imp 6718 89
all 6719
imp 6720 89
+ 3463 1
= 6722 729
imp 6723 89
all 6724
imp 6725 89
imp 113 6726
imp 6721 6727
all 6728
= 6079 117
imp 6730 89
all 6731
imp 6732 89
+ 766 17
+ 6734 1
= 6735 140
imp 6736 89
all 6737
imp 6738 89
imp 113 6739
imp 6733 6740
all 6741
all 6742
spec 149 17 2181
spec 6743 17 6744
spec 6729 117 6745
spec 6717 1 6746
spec 97 17 2181
mp 6703 6747 6748
= 1736 5
imp 6750 89
all 6751
imp 6752 89
imp 197 6711
imp 6753 6754
spec 1730 117 2181
spec 6755 1 6756
+ 138 1736
= 1745 6758
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
all 6763
imp 6764 89
imp 6765 5120
imp 5120 6765
imp 6767 89
imp 6766 6768
+ 3463 1893
= 1892 6770
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
imp 6777 6753
imp 6753 6777
imp 6779 89
imp 6778 6780
imp 6781 89
+ 1767 3718
= 5691 6783
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
all 6788
imp 6789 89
= 1893 5
imp 6791 89
all 6792
imp 6793 89
imp 6790 6794
imp 6794 6790
imp 6796 89
imp 6795 6797
imp 6798 89
all 6799
spec 1782 117 2181
spec 6800 17 6801
spec 6782 1 6802
mp 6766 2181 2181
intro 6804
intro 6805
mp 6769 6803 6806
intro 6807
dne 6808
= 1 140
refl 25
law 6811
subst 6810 25 5 2181 6812
subst 5547 5 25 6813 2181
mp 6765 6809 6814
mp 5120 6757 6815
mp 197 6816 2181
mp 815 6749 6817
mp 6667 6699 6818
= 140 1
imp 6820 6677
spec 115 25 2181
spec 6821 5 6822
mp 110 6823 2181
mp 6663 6819 6824
intro 6825
= 117 1
imp 6827 89
imp 4767 6828
spec 194 17 2181
spec 6829 5 6830
mp 4630 6831 2181
= 2735 1
= 2735 118
subst 1479 1 0 2181 2197
refl 5916
law 6836
subst 6834 0 1 6835 6837
subst 6833 25 5 2181 6838
= 1 2735
subst 6840 5916 17 5918 6837
subst 6827 5916 5 6839 6841
mp 37 6832 6842
intro 6843
mp 197 6826 6844
mp 6659 2181 6845
intro 6846
gen 6847
mp 112 6655 6848
intro 6849
dne 6850
intro 6851
intro 6852
gen 6853
gen 6854
gen 6855
mp 1793 6632 6856
intro 6857
imp 5127 5120
spec 1559 17 2181
spec 6859 1 6860
+ 1767 1561
+ 2735 1563
= 6862 6863
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
+ 1735 1733
+ 5916 1736
= 6871 6872
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
= 1810 4929
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
imp 6879 6886
+ 1732 1891
+ 1735 1893
= 6888 6889
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
imp 6896 4675
all 6897
+ 1732 3716
+ 1735 3718
= 6899 6900
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
= 5509 5699
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
all 6912
imp 6913 89
imp 6907 6914
all 6915
all 6916
spec 1757 17 2181
spec 6917 1 6918
spec 6898 0 6919
spec 6887 5 6920
+ 1340 1733
= 6922 1811
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
+ 5 0
= 1 5916
add0 5
law 6932
refl 6930
law 6934
subst 6931 6930 5 6933 6935
refl 8
law 6937
spec 6533 8 6544
mp 1775 6939 2181
subst 6532 8 8 6938 6940
subst 6929 5 6930 6936 6941
mp 6870 6921 6942
mp 4820 6861 6943
intro 6944
mp 1776 2181 6945
= 6862 1573
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
all 6951
imp 6952 89
+ 1340 1736
= 4832 6954
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
all 6959
imp 6960 89
imp 6929 6961
spec 6542 8 6543
spec 6962 5 6963
+ 2737 1736
= 4832 6965
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6886 6879
imp 4675 6896
all 6974
imp 6914 6907
all 6976
all 6977
spec 1762 17 2181
spec 6978 1 6979
spec 6975 0 6980
spec 6973 5 6981
spec 5128 1 5129
mp 1534 6983 2181
mp 4820 6982 6984
subst 6972 8 8 6938 6985
subst 6929 6930 5 6933 6986
mp 6953 6964 6987
intro 6988
mp 1777 6946 6989
intro 6990
gen 6991
gen 6992
gen 6993
mp 1783 6858 6994
intro 6995
= 1562 4813
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
all 7001
imp 7002 89
* 117 0
+ 17 7004
= 7005 1546
imp 7006 89
all 7007
imp 7008 89
spec 7001 0 2181
= 5975 4587
spec 7007 1 2181
= 7005 1
= 153 1
+ 0 153
= 1 7015
= 7015 1
+ 0 2313
spec 3 2313 2181
= 7015 2
refl 4587
law 7021
subst 7020 70 2313 2432 7022
subst 7017 7018 2313 7019 7023
subst 7016 4587 2313 7024 7022
subst 7014 2313 4587 7025 2432
= 1 153
refl 70
law 7028
subst 7027 70 5 2181 7029
subst 1653 70 4587 7026 7030
= 7005 25
mul0 17
law 7033
refl 5975
law 7035
subst 7032 5208 0 7034 7036
subst 7013 6930 5 6933 7037
subst 7013 5 4587 7031 7038
mp 7011 7012 7039
intro 7040
mp 7009 7010 7041
intro 7042
mp 7003 2181 7043
intro 7044
gen 7045
mp 1556 2181 7046
intro 7047
dne 7048
intro 7049
gen 7050
gen 7051
mp 1766 6996 7052
intro 7053
+ 3893 1891
+ 1025 1893
= 7055 7056
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
all 7061
imp 7062 89
+ 132 766
+ 7064 3716
+ 6668 3718
= 7065 7066
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
= 3916 7056
imp 7074 89
all 7075
imp 7076 89
spec 7071 5 2181
spec 7075 1 2181
= 3916 1
= 1 3787
= 3787 1
subst 7082 3749 3745 3786 3795
subst 7081 1737 3745 7083 3794
subst 3990 3745 1737 7084 3995
subst 4001 1745 1746 2181 4003
subst 3987 3969 1737 7085 7086
= 1 3986
subst 7088 3968 3847 4005 4003
subst 7080 3892 3847 3915 3920
subst 7080 3847 3968 7089 7090
subst 7080 3968 1737 7087 7091
mp 1738 7079 7092
intro 7093
mp 7077 7078 7094
intro 7095
mp 7073 2181 7096
intro 7097
gen 7098
mp 1749 2181 7099
intro 7100
dne 7101
mp 7063 2181 7102
intro 7103
gen 7104
mp 1752 2181 7105
intro 7106
dne 7107
intro 7108
gen 7109
gen 7110
gen 7111
gen 7112
mp 1763 7054 7113
intro 7114
subst 7082 3745 3969 3996 7083
subst 7080 1737 3969 7116 2181
= 1 3916
subst 7118 1734 3847 7090 3919
subst 3987 3847 1734 7119 4005
subst 3987 1734 3969 7117 7120
mp 3970 3985 7121
mp 1747 3967 7122
intro 7123
mp 3965 3966 7124
intro 7125
mp 3961 2181 7126
intro 7127
gen 7128
mp 1740 2181 7129
intro 7130
dne 7131
mp 1901 2181 7132
intro 7133
gen 7134
mp 1743 2181 7135
intro 7136
dne 7137
intro 7138
gen 7139
gen 7140
gen 7141
gen 7142
mp 1758 7115 7143
intro 7144
+ 153 1
= 7146 17
imp 7147 89
all 7148
imp 7149 89
= 118 153
imp 7151 89
all 7152
imp 7153 89
= 133 151
imp 7155 89
all 7156
imp 7157 89
= 152 5
imp 7159 89
all 7160
imp 7161 89
imp 7162 815
imp 7158 7163
= 3859 17
imp 7165 89
all 7166
imp 7167 89
imp 113 6711
imp 7168 7169
all 7170
spec 130 17 2181
spec 7171 70 7172
spec 7164 5 7173
= 133 1561
imp 7175 89
all 7176
imp 7177 89
imp 557 7178
spec 587 17 2181
spec 7179 1 7180
spec 5422 1 5423
spec 102 1 2181
mp 102 7182 7183
subst 196 0 1 2181 5200
mp 196 2181 7185
intro 7186
mp 4546 7184 7187
mp 557 7181 7188
mp 7154 7174 7189
imp 7014 7162
spec 115 70 2181
spec 7191 5 7192
mp 1554 7193 2181
mp 7150 7190 7194
intro 7195
= 153 566
subst 7197 1 0 2181 7029
subst 7014 5208 0 7034 7198
subst 1653 70 0 7199 7030
mp 1600 2181 7200
intro 7201
mp 197 7196 7202
mp 122 2181 7203
intro 7204
gen 7205
mp 1556 2181 7206
intro 7207
dne 7208
intro 7209
intro 7210
gen 7211
gen 7212
mp 1731 7145 7213
intro 7214
= 1585 132
imp 7216 89
imp 692 7217
imp 7218 89
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
all 7223
imp 7224 89
imp 557 7225
spec 1597 5 2181
spec 7226 1 7227
mp 557 7228 7188
imp 1678 89
all 7230
imp 7231 89
imp 4881 4221
= 4883 230
imp 7234 89
all 7235
imp 7236 89
imp 7237 89
imp 1605 7238
imp 7239 89
imp 633 7240
imp 7241 89
imp 7233 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
spec 7245 1 2181
imp 1610 7244
imp 1859 4720
= 1879 766
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
imp 1646 7255
imp 7256 89
imp 1865 7257
imp 7258 89
imp 7250 7259
imp 7260 89
imp 1651 7261
all 7262
= 1585 766
imp 7264 89
imp 692 7265
imp 7266 89
= 1 766
imp 1599 7268
= 1667 773
imp 7270 89
all 7271
imp 7272 89
imp 7273 89
imp 692 7274
imp 7275 89
imp 747 7276
imp 7277 89
imp 7269 7278
imp 7279 89
imp 7267 7280
all 7281
all 7282
spec 1721 117 2181
spec 7283 17 7284
spec 7263 5 7285
spec 7249 1 7286
mp 1589 7287 2181
mp 1678 7248 7288
intro 7289
mp 7247 2181 7290
intro 7291
gen 7292
mp 1591 2181 7293
intro 7294
dne 7295
mp 7232 2181 7296
intro 7297
gen 7298
mp 1594 7229 7299
intro 7300
dne 7301
mp 1725 2181 7302
intro 7303
= 5 5
imp 196 7305
+ 59 17
= 7307 17
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
imp 191 7312
imp 7313 89
imp 557 7314
imp 7315 89
imp 7306 7316
imp 7317 89
spec 1723 5 2181
intro 2188
mp 7306 2181 7320
spec 4547 1 4548
mp 557 7322 2181
mp 4545 7323 6835
intro 7324
dne 7325
intro 7326
mp 7315 7321 7327
intro 7328
mp 7318 7319 7329
intro 7330
mp 1725 2181 7331
intro 7332
mp 197 7304 7333
intro 7334
dne 7335
gen 7336
gen 7337
mp 1727 7215 7338
intro 7339
spec 4547 17 4548
= 346 173
imp 7342 89
all 7343
imp 7344 89
imp 191 557
imp 7345 7346
spec 4772 198 4773
spec 7347 17 7348
spec 4780 1 4781
mp 102 7350 7183
mp 510 7349 7351
mp 692 2181 2181
intro 7353
intro 7354
mp 1588 2181 7355
intro 7356
dne 7357
mp 692 7352 7358
mp 747 7341 7359
refl 17
law 7361
subst 1665 17 0 2181 7362
mp 5467 7360 7363
intro 7364
dne 7365
intro 7366
mp 1666 2181 7367
mp 692 2181 7358
spec 1669 5 2181
mp 1586 2181 2181
intro 7371
intro 7372
mp 1588 2181 7373
intro 7374
dne 7375
mp 1586 7370 7376
intro 7377
mp 1671 7369 7378
intro 7379
intro 7380
mp 1675 7368 7381
intro 7382
intro 7383
gen 7384
gen 7385
gen 7386
gen 7387
mp 1722 7340 7388
intro 7389
= 7146 132
imp 7391 89
imp 1605 7392
imp 7393 89
imp 7394 89
all 7395
imp 7396 89
imp 747 7397
imp 7398 89
imp 4862 7399
imp 7400 89
imp 7401 89
all 7402
= 1585 230
imp 7404 89
imp 692 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
imp 553 7410
imp 7411 89
imp 1623 7412
imp 7413 89
imp 7414 89
all 7415
imp 7416 89
spec 1631 17 2181
spec 7417 5 7418
= 1562 4845
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
spec 7424 1 2181
+ 117 5208
= 5976 7428
spec 1708 0 2181
= 1545 1
+ 153 17
= 7432 1
+ 132 7004
= 1 7434
= 7434 1
= 7434 133
refl 7428
law 7438
subst 7437 5208 0 7034 7439
subst 7436 2735 117 2741 7440
subst 7435 7428 117 7441 7439
= 152 230
imp 7443 89
imp 1646 7444
imp 7445 89
imp 7446 89
all 7447
imp 7448 89
imp 633 7449
imp 7450 89
imp 5176 7451
imp 7452 89
imp 7244 7391
imp 7453 7454
imp 1859 1600
+ 5259 1
= 7457 766
imp 7458 89
imp 5009 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
imp 1865 7464
imp 7465 89
imp 7456 7466
imp 7467 89
imp 7261 1648
imp 7468 7469
all 7470
= 1606 773
imp 7472 89
imp 1605 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 747 7478
imp 7479 89
imp 1601 7480
imp 7481 89
imp 7280 7264
imp 7482 7483
all 7484
all 7485
spec 1690 117 2181
spec 7486 17 7487
spec 7471 1 7488
spec 7455 5 7489
mp 7401 7490 2181
mp 1926 7491 2181
subst 7433 117 7428 7442 7492
+ 2313 5
= 1 7432
= 7432 42
refl 1694
law 7497
subst 7496 70 2313 2432 7498
subst 7495 1694 7494 7499 7498
+ 5 2313
spec 15 5 2181
spec 6506 2313 7502
= 1545 25
refl 5976
law 7505
subst 7504 70 2313 2432 7506
subst 7431 7501 7494 7503 7507
subst 7431 7494 1694 7500 7508
subst 7431 1694 7428 7493 7509
mp 7429 7430 7510
intro 7511
mp 1710 7427 7512
intro 7513
mp 7426 2181 7514
intro 7515
gen 7516
mp 7403 7419 7517
intro 7518
dne 7519
intro 7520
gen 7521
gen 7522
gen 7523
mp 1717 7390 7524
intro 7525
imp 4881 1599
+ 1637 1
= 7528 230
imp 7529 89
imp 1646 7530
imp 7531 89
imp 7532 89
all 7533
imp 7534 89
imp 633 7535
imp 7536 89
imp 7527 7537
imp 7538 89
imp 7244 1610
imp 7539 7540
imp 633 7541
imp 7261 1651
imp 7468 7543
imp 1865 7544
all 7545
imp 7280 7267
imp 7482 7547
imp 747 7548
all 7549
all 7550
spec 1684 117 2181
spec 7551 17 7552
spec 7546 5 7553
spec 7542 1 7554
mp 747 7555 5474
mp 1617 7556 2181
mp 1678 7557 2181
mp 1588 7558 7373
intro 7559
dne 7560
mp 1586 2181 7561
intro 7562
= 712 1
spec 3 1 2181
= 712 13
= 622 1
= 622 2313
refl 69
law 7569
subst 7568 17 0 2181 7570
subst 7567 1842 0 5928 7571
refl 1585
law 7573
subst 7566 69 0 7572 7574
subst 7564 2 1 7565 7575
subst 7564 1 117 5485 7576
mp 1586 2181 7577
intro 7578
mp 5231 7563 7579
intro 7580
dne 7581
intro 7582
intro 7583
gen 7584
gen 7585
gen 7586
gen 7587
mp 1691 7526 7588
intro 7589
mp 1614 2181 2181
intro 7591
intro 7592
mp 1616 2181 7593
intro 7594
dne 7595
mp 747 7596 2181
= 712 132
imp 7598 89
imp 4634 7599
imp 7600 89
* 230 132
+ 7602 1
= 7603 766
imp 7604 89
imp 5009 7605
imp 7606 89
= 5 17
imp 7608 89
imp 6827 7609
+ 1637 5
= 7611 230
imp 7612 89
imp 765 7613
imp 7614 89
+ 7602 17
= 7616 766
imp 7617 89
imp 5521 7618
imp 7619 89
imp 5269 5319
imp 7620 7621
= 229 773
imp 7623 89
all 7624
imp 7625 89
* 766 230
+ 7627 117
= 7628 773
imp 7629 89
imp 7626 7630
imp 7631 89
= 230 5
imp 7633 6828
imp 7634 89
imp 5290 7635
imp 7632 7636
all 7637
* 773 766
+ 7639 17
= 7640 869
imp 7641 89
imp 5301 7642
imp 7643 89
= 766 5
imp 7645 1654
imp 7646 89
imp 5316 7647
imp 7644 7648
all 7649
all 7650
spec 5347 117 5363
spec 7651 5 7652
spec 7638 1 7653
spec 7622 17 7654
mp 7615 7655 2181
mp 5243 7656 2181
mp 7608 2181 2181
intro 7658
intro 7659
mp 7610 7657 7660
intro 7661
dne 7662
subst 7607 5 17 7663 2181
intro 7664
mp 5243 7665 5379
mp 1642 2181 7666
intro 7667
gen 7668
mp 5236 2181 7669
intro 7670
dne 7671
intro 7672
mp 5237 7673 5393
intro 7674
mp 4634 7675 5401
intro 7676
mp 633 5414 2181
mp 5240 7677 7678
intro 7679
mp 1607 2181 2181
intro 7681
intro 7682
mp 1609 2181 7683
intro 7684
dne 7685
mp 1607 7680 7686
intro 7687
mp 1605 2181 2181
intro 7689
intro 7690
mp 1609 2181 7691
intro 7692
dne 7693
mp 1605 7688 7694
intro 7695
mp 1610 7696 2181
mp 7601 2181 7697
intro 7698
gen 7699
mp 1612 7597 7700
intro 7701
dne 7702
intro 7703
intro 7704
intro 7705
gen 7706
gen 7707
gen 7708
gen 7709
mp 1685 7590 7710
intro 7711
= 230 198
imp 7713 89
all 7714
spec 611 132 2181
spec 4769 132 4774
mp 4759 7717 4784
intro 5377
intro 7719
mp 1641 2181 7720
intro 7721
dne 7722
mp 1636 7718 7723
mp 1865 7716 7724
= 132 17
imp 1652 89
imp 7726 7727
imp 7728 89
= 229 6
imp 7730 89
all 7731
imp 7732 89
* 198 132
+ 7734 117
= 7735 766
imp 7736 89
imp 7733 7737
imp 7738 89
* 198 17
+ 7740 5
= 7741 766
imp 7742 89
imp 178 7743
imp 7744 89
= 118 230
imp 7746 89
all 7747
imp 7748 89
= 3859 117
imp 7750 89
all 7751
imp 7752 89
= 6079 5
imp 7754 89
all 7755
imp 7756 89
= 8 766
imp 7758 89
all 7759
imp 7760 89
imp 7761 5291
imp 7757 7762
spec 219 132 2181
spec 7763 17 7764
= 424 173
imp 7766 89
all 7767
imp 7768 89
* 6 117
+ 7770 17
= 7771 773
+ 58 132
= 7773 773
imp 7774 637
imp 7772 7775
imp 7769 7776
= 229 251
imp 7778 89
all 7779
imp 7780 89
* 173 5
+ 7782 117
= 7783 869
* 173 1
+ 7785 230
= 7786 869
imp 7787 209
imp 7784 7788
imp 7781 7789
all 7790
= 1375 228
imp 7792 89
all 7793
imp 7794 89
* 251 5
+ 7796 132
= 7797 902
= 257 902
imp 7799 209
imp 7798 7800
imp 7795 7801
all 7802
all 7803
= 237 2532
= 240 2532
imp 7806 209
imp 7805 7807
imp 235 7808
all 7809
all 7810
all 7811
= 237 2622
= 240 2622
imp 7814 209
imp 7813 7815
imp 235 7816
all 7817
all 7818
all 7819
all 7820
spec 249 766 2181
spec 7821 1 7822
spec 7812 5 7823
spec 7804 117 7824
spec 7791 17 7825
spec 7777 132 7826
mp 178 7827 2181
mp 7742 7828 2181
mp 7736 7829 2181
mp 7753 7765 7830
= 1375 173
imp 7832 89
all 7833
imp 7834 89
* 6 230
+ 7836 132
= 7837 773
+ 58 17
= 7839 773
imp 7840 7761
imp 7838 7841
imp 7835 7842
= 3041 251
imp 7844 89
all 7845
imp 7846 89
+ 7782 230
= 7848 869
+ 7785 117
= 7850 869
imp 7851 209
imp 7849 7852
imp 7847 7853
all 7854
+ 937 1
= 7856 228
imp 7857 89
all 7858
imp 7859 89
+ 7796 766
= 7861 902
imp 7862 7800
imp 7860 7863
all 7864
all 7865
spec 7812 117 7823
spec 7866 5 7867
spec 7855 132 7868
spec 7843 17 7869
mp 7733 7870 2181
mp 7736 7871 2181
mp 7742 7872 2181
mp 7749 7831 7873
mp 7726 2181 7874
+ 7734 5
= 7735 7876
= 2730 42
imp 7878 7726
= 3860 13
imp 7880 7633
all 7881
spec 46 117 2181
spec 7882 5 7883
spec 7879 7734 7884
= 7837 1
= 773 1
= 7771 7839
refl 132
law 7889
subst 4720 132 17 7874 7890
refl 7741
law 7892
subst 7888 17 132 7891 7893
= 1 7771
subst 7895 7741 766 2181 7893
subst 7887 7741 7876 7894 7896
subst 7886 766 7876 7897 2181
mp 7877 7885 7898
mp 1652 7875 7899
intro 7900
intro 7901
mp 7742 2181 2181
intro 7903
intro 7904
mp 7744 2181 7905
intro 7906
dne 7907
mp 7742 7902 7908
intro 7909
mp 178 2181 2181
intro 7911
intro 7912
mp 7744 2181 7913
intro 7914
dne 7915
mp 178 7910 7916
intro 7917
+ 2429 17
= 7919 773
imp 7920 89
imp 6492 7921
imp 7922 89
subst 7923 230 198 2181 2181
mp 7745 7918 7924
intro 7925
mp 7736 2181 2181
intro 7927
intro 7928
mp 7738 2181 7929
intro 7930
dne 7931
mp 7736 7926 7932
intro 7933
mp 7733 2181 2181
intro 7935
intro 7936
mp 7738 2181 7937
intro 7938
dne 7939
mp 7733 7934 7940
intro 7941
= 1375 5
imp 7943 89
all 7944
imp 7945 89
+ 3744 132
= 7947 773
imp 7948 89
imp 7946 7949
imp 7950 89
subst 7951 230 198 2181 2181
mp 7739 7942 7952
mp 7729 2181 7953
intro 7954
gen 7955
mp 7715 7725 7956
intro 7957
dne 7958
intro 7959
intro 7960
gen 7961
gen 7962
gen 7963
gen 7964
gen 7965
gen 7966
mp 1664 7712 7967
intro 7968
imp 7403 89
imp 1651 89
all 7971
imp 7972 89
imp 633 7973
imp 7974 89
imp 4882 7975
imp 7976 89
imp 7977 89
all 7978
imp 7979 89
spec 7978 5 2181
imp 1610 7539
imp 1651 7468
all 7983
imp 7267 7482
all 7985
all 7986
spec 1621 117 2181
spec 7987 17 7988
spec 7984 5 7989
spec 7982 1 7990
mp 1589 7991 2181
mp 1617 7981 7992
intro 7993
mp 7980 2181 7994
intro 7995
gen 7996
mp 1591 2181 7997
intro 7998
dne 7999
mp 7970 2181 8000
intro 8001
gen 8002
mp 1594 7229 8003
intro 8004
dne 8005
mp 1630 2181 8006
intro 8007
imp 196 5149
+ 5204 1
= 8010 17
imp 8011 89
imp 224 8012
imp 8013 89
imp 8014 89
all 8015
imp 8016 89
imp 557 8017
imp 8018 89
imp 8009 8019
imp 8020 89
spec 1628 0 2181
mp 8009 2181 5201
mp 8018 8023 7327
intro 8024
mp 8021 8022 8025
intro 8026
mp 1630 2181 8027
intro 8028
mp 197 8008 8029
intro 8030
dne 8031
gen 8032
gen 8033
mp 1632 7969 8034
intro 8035
mp 1601 2181 7367
spec 1611 1 2181
mp 1589 8038 2181
intro 8039
intro 8040
mp 1614 8037 8041
intro 8042
intro 8043
gen 8044
gen 8045
gen 8046
gen 8047
mp 1622 8036 8048
intro 8049
spec 611 1 2181
mp 557 8051 2181
imp 7397 89
all 8053
imp 8054 89
imp 7410 89
all 8056
imp 8057 89
subst 1692 5 198 2181 2188
= 7 173
imp 8060 89
all 8061
imp 8062 89
+ 7785 5
= 8064 132
imp 8065 89
all 8066
imp 8067 89
imp 8068 89
imp 8063 8069
imp 8070 89
imp 8071 89
all 8072
spec 537 1 2181
spec 536 17 8074
= 7 228
imp 8076 89
all 8077
imp 8078 89
+ 7796 1
= 8080 230
imp 8081 89
imp 8079 8082
imp 8083 89
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
= 7 231
imp 8091 89
all 8092
imp 8093 89
+ 236 1
= 8095 766
imp 8096 89
imp 8094 8097
imp 8098 89
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
all 8103
imp 8104 89
spec 8103 1 2181
imp 255 8066
imp 8107 89
spec 8085 5 2181
mp 255 2181 2181
mp 8065 8110 2181
intro 8111
mp 8108 8109 8112
intro 8113
mp 8087 8106 8114
intro 8115
mp 8105 2181 8116
intro 8117
gen 8118
mp 8067 2181 8119
intro 8120
dne 8121
intro 8122
mp 8068 2181 2181
intro 8124
intro 8125
mp 8070 2181 8126
intro 8127
dne 8128
mp 8068 8123 8129
intro 8130
mp 8063 2181 2181
intro 8132
intro 8133
mp 8070 2181 8134
intro 8135
dne 8136
mp 8063 8131 8137
intro 8138
mp 8071 8139 2181
mp 8090 2181 8140
intro 8141
gen 8142
mp 8073 8075 8143
intro 8144
dne 8145
subst 8058 198 5 8059 8146
mp 8055 2181 8147
intro 8148
gen 8149
mp 201 8052 8150
intro 8151
dne 8152
intro 8153
gen 8154
gen 8155
mp 1598 8050 8156
intro 8157
= 1810 6525
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
all 8163
imp 8164 89
= 3741 5548
imp 8166 89
all 8167
imp 8168 89
imp 8169 89
all 8170
imp 8171 89
spec 8170 1 2181
= 1564 1562
spec 8160 5 2181
+ 132 5259
= 1 8176
refl 1562
law 8178
subst 8177 1562 1564 2181 8179
mp 8174 8175 8180
intro 8181
mp 8162 8173 8182
intro 8183
mp 8172 2181 8184
intro 8185
gen 8186
mp 1567 2181 8187
intro 8188
dne 8189
mp 8165 2181 8190
intro 8191
gen 8192
mp 1570 2181 8193
intro 8194
dne 8195
intro 8196
gen 8197
gen 8198
gen 8199
mp 1584 8158 8200
intro 8201
= 1563 117
imp 8203 89
all 8204
imp 8205 89
+ 117 151
= 1563 8207
imp 8208 89
all 8209
imp 8210 89
= 1563 151
imp 8212 89
all 8213
imp 8214 89
= 1736 3778
imp 8216 89
all 8217
imp 8218 89
= 1736 132
imp 8220 89
all 8221
imp 8222 89
imp 8219 8223
imp 6753 8224
= 1893 18
imp 8226 89
all 8227
imp 8228 89
= 1893 17
imp 8230 89
all 8231
imp 8232 89
imp 8229 8233
imp 6794 8234
all 8235
spec 1543 117 2181
spec 8236 17 8237
spec 8225 153 8238
= 153 153
spec 8213 5 2181
refl 153
law 8242
mp 8240 8241 8243
intro 8244
mp 8215 8239 8245
= 566 1545
spec 8209 1 2181
= 1561 1
= 1 8207
refl 1545
law 8251
subst 8250 1545 1546 2181 8252
+ 0 1561
= 1 8254
= 8254 1
+ 0 2429
spec 3 2429 2181
= 8254 2
* 1 132
= 1563 8260
spec 66 117 2181
spec 8261 1 8262
refl 1546
law 8264
subst 8259 566 2429 8263 8265
subst 8256 8257 2429 8258 8266
subst 8255 1546 2429 8267 8265
subst 8249 2429 1546 8268 8263
subst 8249 1546 1545 8253 8269
mp 8247 8248 8270
intro 8271
mp 8211 8246 8272
mp 8206 2181 8273
intro 8274
gen 8275
mp 1549 2181 8276
intro 8277
dne 8278
mp 570 2181 8279
intro 8280
gen 8281
mp 1552 2181 8282
intro 8283
dne 8284
intro 8285
gen 8286
gen 8287
mp 1560 8202 8288
intro 8289
= 566 6554
imp 8291 89
all 8292
imp 8293 89
= 1563 17
imp 8295 89
all 8296
imp 8297 89
= 1563 18
imp 8299 89
all 8300
imp 8301 89
imp 8302 5120
imp 8298 8303
= 1736 17
imp 8305 89
all 8306
imp 8307 89
= 1736 18
imp 8309 89
all 8310
imp 8311 89
imp 8312 6753
imp 8308 8313
all 8314
spec 1538 17 2181
spec 8315 1 8316
spec 8304 5 8317
mp 1534 8318 2181
spec 6506 1 7502
subst 5120 8 13 8320 2181
mp 8294 8319 8321
intro 8322
intro 8323
gen 8324
gen 8325
gen 8326
mp 1544 8290 8327
intro 8328
= 1563 1767
imp 8330 89
all 8331
= 1736 117
imp 8333 89
all 8334
imp 8335 89
+ 1340 1
= 8337 132
imp 8338 89
all 8339
imp 8340 89
spec 92 132 2181
subst 6794 0 17 7363 8342
intro 8343
= 118 0
imp 8345 89
all 8346
imp 8347 89
spec 1525 17 2181
+ 0 132
= 3775 8350
imp 8351 89
all 8352
imp 8353 89
+ 0 5
= 3779 8355
imp 8356 89
all 8357
imp 8358 89
= 133 0
imp 8360 89
all 8361
imp 8362 89
imp 8359 8363
+ 729 1
= 8365 18
imp 8366 89
all 8367
imp 8368 89
imp 8369 7168
all 8370
spec 171 17 2181
spec 8371 0 8372
spec 8364 117 8373
= 8337 8350
imp 8375 89
all 8376
imp 8377 89
= 3775 1340
imp 8379 89
all 8380
imp 8381 89
= 6669 3528
imp 8383 89
all 8384
imp 8385 89
+ 3528 1
= 8387 5
imp 8388 89
all 8389
imp 8390 89
imp 8391 6681
imp 8386 8392
+ 0 117
spec 6696 1767 6697
spec 8393 8394 8395
= 1735 1767
= 1025 1
imp 8398 6681
spec 115 1735 2181
spec 8399 1767 8400
= 1 1340
refl 1767
law 8403
subst 8402 1767 1735 3798 8404
mp 8397 8401 8405
mp 8382 8396 8406
= 133 8350
imp 8408 89
all 8409
imp 8410 89
= 8387 230
imp 8412 89
all 8413
imp 8414 89
imp 6711 8391
imp 8415 8416
+ 766 230
+ 8418 1
= 8419 17
imp 8420 89
all 8421
imp 8422 89
= 8419 5
imp 8424 89
all 8425
imp 8426 89
imp 113 8427
imp 8423 8428
all 8429
spec 130 1767 2181
spec 8430 117 8431
spec 8417 8394 8432
mp 8341 8433 2181
= 117 8394
imp 5270 6711
spec 115 117 2181
spec 8436 8394 8437
= 1 8350
spec 3 117 2181
refl 8394
law 8441
subst 8439 8394 117 8440 8442
mp 8435 8438 8443
mp 8411 8434 8444
mp 8378 8407 8445
mp 8354 8374 8446
mp 8348 8349 8447
mp 1599 8344 8448
intro 8449
= 5265 132
imp 8451 89
all 8452
imp 8453 89
= 8337 1733
imp 8455 89
all 8456
imp 8457 89
= 8387 3727
imp 8459 89
all 8460
imp 8461 89
+ 3727 1
= 8463 5
imp 8464 89
all 8465
imp 8466 89
imp 8467 8391
imp 8462 8468
spec 8430 1563 8431
spec 8469 117 8470
= 1767 1563
= 1340 1
imp 8473 8391
spec 115 1767 2181
spec 8474 1563 8475
= 1 1733
refl 1563
law 8478
subst 8477 1563 1767 2181 8479
mp 8472 8476 8480
mp 8458 8471 8481
= 7457 132
imp 8483 89
all 8484
imp 8485 89
= 5265 5259
imp 8487 89
all 8488
imp 8489 89
= 8463 5280
imp 8491 89
all 8492
imp 8493 89
+ 5280 1
= 8495 5
imp 8496 89
all 8497
imp 8498 89
imp 8499 8467
imp 8494 8500
+ 3976 1
= 8502 17
imp 8503 89
all 8504
imp 8505 89
= 8502 5
imp 8507 89
all 8508
imp 8509 89
imp 113 8510
imp 8506 8511
all 8512
spec 130 1563 2181
spec 8513 1561 8514
spec 8501 117 8515
= 6079 766
imp 8517 89
all 8518
imp 8519 89
= 8463 1891
imp 8521 89
all 8522
imp 8523 89
imp 113 8524
imp 8520 8525
= 6325 773
imp 8527 89
all 8528
imp 8529 89
+ 6038 1
= 8531 3716
imp 8532 89
all 8533
imp 8534 89
imp 113 8535
imp 8530 8536
all 8537
= 6380 117
imp 8539 89
all 8540
imp 8541 89
+ 6035 1
= 8543 153
imp 8544 89
all 8545
imp 8546 89
imp 113 8547
imp 8542 8548
all 8549
all 8550
spec 162 132 2181
spec 8551 132 8552
spec 8538 1 8553
spec 8526 5 8554
spec 97 132 2181
mp 6721 8555 8556
imp 600 592
spec 211 5 2181
spec 8558 1 8559
mp 205 8560 2181
mp 209 8557 8561
mp 8490 8516 8562
= 1561 117
= 5259 1
imp 8565 8499
spec 115 1561 2181
spec 8566 117 8567
mp 8564 8568 2181
mp 8486 8563 8569
mp 8454 8482 8570
mp 8341 8450 8571
mp 8336 2181 8572
intro 8573
= 1893 132
imp 8575 89
all 8576
imp 8577 89
spec 8576 1 2181
= 6525 1340
= 3796 2730
= 1891 132
imp 8581 8582
+ 1 6038
= 8584 13
= 6038 5
imp 8585 8586
all 8587
spec 46 1736 2181
spec 8588 117 8589
spec 8583 132 8590
= 1892 1
+ 5259 1736
+ 5280 1891
= 8594 1
* 230 25
* 766 140
= 8597 1
= 8597 1893
refl 8596
law 8600
subst 8599 25 5 2181 8601
subst 8598 1733 1340 2181 8602
= 1 8597
* 766 118
+ 5280 1893
= 8605 8606
* 773 8
+ 3716 3718
= 8608 8609
all 8610
spec 74 230 2181
spec 8611 17 8612
spec 8607 1 8613
subst 8604 8596 8593 8614 8601
subst 8595 8596 1340 8603 8615
= 1892 3796
= 1 5280
refl 5259
law 8619
subst 8618 5259 132 2181 8620
refl 6525
law 8622
subst 8617 132 5259 8621 8623
subst 8592 8593 1340 8616 8624
mp 8580 8591 8625
mp 8333 8579 8626
intro 8627
mp 8578 2181 8628
intro 8629
gen 8630
mp 112 2181 8631
intro 8632
dne 8633
mp 8336 2181 8634
intro 8635
mp 205 8574 8636
intro 8637
dne 8638
mp 8336 2181 8639
intro 8640
gen 8641
mp 8332 2181 8642
intro 8643
dne 8644
mp 8298 2181 8645
intro 8646
gen 8647
mp 569 2181 8648
intro 8649
dne 8650
intro 8651
intro 8652
gen 8653
gen 8654
gen 8655
mp 1539 8329 8656
intro 8657
spec 219 1 2181
spec 218 0 8659
mp 1524 8660 2181
mp 102 8661 7183
intro 8662
gen 8663
mp 1526 8658 8664
intro 8665
spec 4073 1 2181
= 364 1
subst 1692 5 1506 2181 2188
* 4455 1
* 4455 5
= 8671 1
+ 55 55
+ 347 347
= 8674 1
+ 1 55
+ 5 347
= 8677 8
spec 56 1 2181
refl 8676
law 8680
subst 8678 55 1 8679 8681
+ 1 347
= 8674 8683
refl 8673
law 8685
subst 8684 55 1 8679 8686
subst 8675 8676 1506 8682 8687
= 8670 8673
* 2474 1
+ 55 59
= 8690 8691
all 8692
spec 80 51 2181
spec 8693 51 8694
spec 8689 1 8695
subst 8672 8673 1506 8688 8696
= 364 64
refl 1489
law 8699
subst 8698 362 4455 4472 8700
subst 8668 8670 1506 8697 8701
subst 8668 1506 5 8669 8702
mp 1511 8667 8703
intro 8704
mp 4075 2181 8705
intro 8706
gen 8707
mp 1509 2181 8708
intro 8709
dne 8710
intro 8711
mp 1515 2181 8712
spec 2020 1 2181
= 1 364
subst 8715 1489 5 2181 8700
subst 1653 1489 1506 8702 8716
mp 1507 8714 8717
intro 8718
mp 2022 2181 8719
intro 8720
gen 8721
mp 1513 2181 8722
intro 8723
dne 8724
intro 8725
mp 1516 8713 8726
intro 8727
gen 8728
mp 1520 8666 8729
intro 8730
= 8 51
imp 8732 89
all 8733
imp 8734 89
spec 218 51 8659
spec 580 1 2181
spec 579 51 8737
mp 1498 2181 2181
intro 8739
intro 8740
mp 1500 2181 8741
intro 8742
dne 8743
spec 510 51 2181
mp 1484 8744 8745
mp 1488 2181 2181
intro 8747
intro 8748
mp 1496 8746 8749
intro 8750
dne 8751
mp 1488 8738 8752
mp 8735 8736 8753
mp 557 8754 7188
intro 8755
intro 8756
gen 8757
gen 8758
mp 1505 8731 8759
intro 8760
s 3528
+ 8762 1
= 8763 1441
imp 8764 89
all 8765
imp 8766 89
+ 1446 3528
= 17 8768
imp 8769 89
all 8770
imp 8771 89
imp 8772 89
imp 8767 8773
imp 8774 89
imp 8775 89
imp 1438 8776
imp 8777 89
imp 8778 89
imp 378 8779
imp 8780 89
imp 8781 89
imp 361 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
all 8788
imp 8789 89
= 229 3080
imp 8791 89
all 8792
imp 8793 89
+ 3085 132
= 17 8795
imp 8796 89
all 8797
imp 8798 89
imp 8799 89
imp 8794 8800
imp 8801 89
imp 8802 89
imp 3077 8803
imp 8804 89
imp 8805 89
imp 378 8806
imp 8807 89
imp 8808 89
imp 361 8809
imp 8810 89
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
all 8815
imp 8816 89
imp 3108 109
imp 8817 8818
= 229 3178
imp 8820 89
all 8821
imp 8822 89
+ 3183 132
= 17 8824
imp 8825 89
all 8826
imp 8827 89
imp 8828 89
imp 8823 8829
imp 8830 89
imp 8831 89
imp 3175 8832
imp 8833 89
imp 8834 89
imp 378 8835
imp 8836 89
imp 8837 89
imp 361 8838
imp 8839 89
imp 8840 89
all 8841
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
imp 3206 109
imp 8846 8847
all 8848
spec 1265 379 2181
spec 8849 1 8850
spec 8819 18 8851
mp 1469 8852 2181
= 3041 2542
imp 8854 89
all 8855
imp 8856 89
+ 2547 766
= 17 8858
imp 8859 89
all 8860
imp 8861 89
imp 8862 89
imp 8857 8863
imp 8864 89
imp 8865 89
imp 2540 8866
imp 8867 89
imp 8868 89
imp 378 8869
imp 8870 89
imp 8871 89
imp 361 8872
imp 8873 89
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
all 8878
imp 8879 89
+ 766 117
s 8881
+ 8882 1
= 8883 3080
imp 8884 89
all 8885
imp 8886 89
+ 3085 8881
= 17 8888
imp 8889 89
all 8890
imp 8891 89
imp 8892 89
imp 8887 8893
imp 8894 89
imp 8895 89
imp 3077 8896
imp 8897 89
imp 8898 89
imp 378 8899
imp 8900 89
imp 8901 89
imp 361 8902
imp 8903 89
imp 8904 89
all 8905
imp 8906 89
imp 8907 89
all 8908
imp 8909 89
imp 2609 8910
imp 8880 8911
= 1342 3178
imp 8913 89
all 8914
imp 8915 89
+ 3183 1340
= 17 8917
imp 8918 89
all 8919
imp 8920 89
imp 8921 89
imp 8916 8922
imp 8923 89
imp 8924 89
imp 3175 8925
imp 8926 89
imp 8927 89
imp 378 8928
imp 8929 89
imp 8930 89
imp 361 8931
imp 8932 89
imp 8933 89
all 8934
imp 8935 89
imp 8936 89
all 8937
imp 8938 89
imp 2699 8939
imp 2660 8940
all 8941
spec 1373 117 2181
spec 8942 17 8943
spec 8912 5 8944
mp 1402 8945 2181
mp 1429 8946 2181
mp 8790 8853 8947
intro 8948
intro 8949
intro 8950
gen 8951
gen 8952
gen 8953
gen 8954
mp 1477 8761 8955
intro 8956
= 1027 1441
imp 8958 89
all 8959
imp 8960 89
+ 1446 1025
= 17 8962
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
imp 8961 8967
imp 8968 89
imp 8969 89
imp 1438 8970
imp 8971 89
imp 8972 89
imp 378 8973
imp 8974 89
imp 8975 89
imp 361 8976
imp 8977 89
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
imp 2285 8985
imp 8986 89
imp 8987 89
all 8988
= 424 2542
imp 8990 89
all 8991
imp 8992 89
+ 2547 117
= 17 8994
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
imp 8993 8999
imp 9000 89
imp 9001 89
imp 2540 9002
imp 9003 89
imp 9004 89
imp 378 9005
imp 9006 89
imp 9007 89
imp 361 9008
imp 9009 89
imp 9010 89
all 9011
imp 9012 89
imp 9013 89
all 9014
imp 9015 89
= 1027 3080
imp 9017 89
all 9018
imp 9019 89
+ 3085 1025
= 17 9021
imp 9022 89
all 9023
imp 9024 89
imp 9025 89
imp 9020 9026
imp 9027 89
imp 9028 89
imp 3077 9029
imp 9030 89
imp 9031 89
imp 378 9032
imp 9033 89
imp 9034 89
imp 361 9035
imp 9036 89
imp 9037 89
all 9038
imp 9039 89
imp 9040 89
all 9041
imp 9042 89
imp 9043 89
imp 9016 9044
imp 9045 89
imp 9046 89
all 9047
imp 9048 89
imp 1218 9049
spec 1067 17 2181
spec 9050 1 9051
mp 1330 9052 2181
s 3893
+ 9054 1
= 9055 3080
imp 9056 89
all 9057
imp 9058 89
+ 3085 3893
= 17 9060
imp 9061 89
all 9062
imp 9063 89
imp 9064 89
imp 9059 9065
imp 9066 89
imp 9067 89
imp 3077 9068
imp 9069 89
imp 9070 89
imp 378 9071
imp 9072 89
imp 9073 89
imp 361 9074
imp 9075 89
imp 9076 89
all 9077
imp 9078 89
imp 9079 89
all 9080
imp 9081 89
imp 9016 109
imp 2570 9083
= 424 2632
imp 9085 89
all 9086
imp 9087 89
+ 2637 117
= 17 9089
imp 9090 89
all 9091
imp 9092 89
imp 9093 89
imp 9088 9094
imp 9095 89
imp 9096 89
imp 2630 9097
imp 9098 89
imp 9099 89
imp 378 9100
imp 9101 89
imp 9102 89
imp 361 9103
imp 9104 89
imp 9105 89
all 9106
imp 9107 89
imp 9108 89
all 9109
imp 9110 89
imp 9111 109
imp 2660 9112
all 9113
spec 1265 117 2181
spec 9114 1 9115
spec 9084 17 9116
mp 2285 2181 2181
intro 9118
intro 9119
mp 8986 2181 9120
intro 9121
dne 9122
mp 2285 9117 9123
mp 1402 9124 2181
mp 8984 2181 2181
intro 9126
intro 9127
mp 8986 2181 9128
intro 9129
dne 9130
subst 9082 1 17 9125 9131
mp 8790 2181 9132
intro 9133
gen 9134
mp 8989 9053 9135
intro 9136
dne 9137
intro 9138
intro 9139
gen 9140
gen 9141
gen 9142
mp 1374 8957 9143
intro 9144
spec 1337 1 2181
mp 1265 2181 2181
intro 9147
intro 9148
mp 1336 9146 9149
intro 9150
dne 9151
gen 9152
mp 1339 9145 9153
intro 9154
= 229 1031
imp 9156 89
all 9157
imp 9158 89
+ 1036 132
= 17 9160
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
imp 9159 9165
imp 9166 89
imp 9167 89
imp 1024 9168
imp 9169 89
imp 9170 89
imp 378 9171
imp 9172 89
imp 9173 89
imp 361 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
imp 2122 109
imp 9182 9183
all 9184
all 9185
imp 9186 89
imp 1334 9187
imp 9188 89
imp 1337 9189
all 9190
imp 451 109
imp 2165 9192
all 9193
all 9194
= 229 365
imp 9196 89
all 9197
imp 9198 89
+ 370 132
= 17 9200
imp 9201 89
all 9202
imp 9203 89
imp 9204 89
imp 9199 9205
imp 9206 89
imp 9207 89
imp 461 9208
imp 9209 89
imp 9210 89
imp 378 9211
imp 9212 89
imp 9213 89
imp 361 9214
imp 9215 89
imp 9216 89
all 9217
imp 9218 89
imp 9219 89
all 9220
imp 9221 89
imp 488 109
imp 9222 9223
all 9224
all 9225
imp 9226 89
imp 9195 9227
imp 9228 89
ind 1337
spec 452 1 2181
mp 451 9231 2181
subst 1479 1 0 9232 2197
subst 1653 0 1 9233 2186
intro 9234
intro 9235
gen 9236
gen 9237
mp 9195 2181 9238
spec 490 5 2181
mp 9222 9240 2181
subst 1653 51 1 2198 9241
intro 9242
intro 9243
gen 9244
gen 9245
mp 9226 9239 9246
intro 9247
mp 9229 9230 9248
mp 1334 2181 2181
intro 9250
intro 9251
mp 1336 2181 9252
intro 9253
dne 9254
mp 1334 2181 9255
= 117 8
imp 9257 89
imp 2609 9258
imp 9259 89
imp 9260 89
imp 2570 9261
imp 9262 89
imp 9263 89
all 9264
imp 9265 89
imp 9266 89
all 9267
imp 2699 1220
imp 9269 89
imp 9270 89
imp 2660 9271
imp 9272 89
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
all 9277
imp 9278 89
imp 1469 9279
spec 1233 17 2181
spec 9280 5 9281
mp 9182 9282 2181
= 229 3221
imp 9284 89
all 9285
imp 9286 89
+ 3226 132
= 17 9288
imp 9289 89
all 9290
imp 9291 89
imp 9292 89
imp 9287 9293
imp 9294 89
imp 9295 89
imp 3219 9296
imp 9297 89
imp 9298 89
imp 378 9299
imp 9300 89
imp 9301 89
imp 361 9302
imp 9303 89
imp 9304 89
all 9305
imp 9306 89
imp 9307 89
all 9308
imp 9309 89
= 424 3260
imp 9311 89
all 9312
imp 9313 89
+ 3265 117
= 17 9315
imp 9316 89
all 9317
imp 9318 89
imp 9319 89
imp 9314 9320
imp 9321 89
imp 9322 89
imp 3258 9323
imp 9324 89
imp 9325 89
imp 378 9326
imp 9327 89
imp 9328 89
imp 361 9329
imp 9330 89
imp 9331 89
all 9332
imp 9333 89
imp 9334 89
all 9335
imp 9336 89
= 132 8
imp 9338 89
imp 9337 9339
imp 9340 89
imp 9341 89
imp 9310 9342
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
imp 9347 89
all 9348
= 1375 3080
imp 9350 89
all 9351
imp 9352 89
+ 3085 230
= 17 9354
imp 9355 89
all 9356
imp 9357 89
imp 9358 89
imp 9353 9359
imp 9360 89
imp 9361 89
imp 3077 9362
imp 9363 89
imp 9364 89
imp 378 9365
imp 9366 89
imp 9367 89
imp 361 9368
imp 9369 89
imp 9370 89
all 9371
imp 9372 89
imp 9373 89
all 9374
imp 9375 89
v n13
= 380 9377
imp 9378 89
all 9379
imp 9380 89
imp 9381 419
all 9382
all 9383
all 9384
* 2571 5
s 9386
= 229 9387
imp 9388 89
all 9389
imp 9390 89
* 1 9387
+ 9392 132
= 17 9393
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
imp 9391 9398
imp 9399 89
imp 9400 89
imp 9385 9401
imp 9402 89
imp 9403 89
imp 378 9404
imp 9405 89
imp 9406 89
imp 361 9407
imp 9408 89
imp 9409 89
all 9410
imp 9411 89
imp 9412 89
all 9413
imp 9414 89
s 9377
= 380 9416
imp 9417 89
all 9418
imp 9419 89
imp 9420 419
all 9421
all 9422
all 9423
* 3069 5
s 9425
= 424 9426
imp 9427 89
all 9428
imp 9429 89
* 1 9426
+ 9431 117
= 17 9432
imp 9433 89
all 9434
imp 9435 89
imp 9436 89
imp 9430 9437
imp 9438 89
imp 9439 89
imp 9424 9440
imp 9441 89
imp 9442 89
imp 378 9443
imp 9444 89
imp 9445 89
imp 361 9446
imp 9447 89
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
all 9452
imp 9453 89
imp 9454 1220
imp 9455 89
imp 9456 89
imp 9415 9457
imp 9458 89
imp 9459 89
all 9460
imp 9461 89
imp 9462 89
all 9463
imp 9464 89
imp 3206 9465
spec 1233 132 2181
spec 9466 17 9467
mp 9376 9468 2181
= 132 117
= 230 132
= 766 1
subst 4720 132 8 2181 7890
= 3828 18
= 3041 3221
imp 9475 89
all 9476
imp 9477 89
+ 3226 766
= 17 9479
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
imp 9478 9484
imp 9485 89
imp 9486 89
imp 3219 9487
imp 9488 89
imp 9489 89
imp 378 9490
imp 9491 89
imp 9492 89
imp 361 9493
imp 9494 89
imp 9495 89
all 9496
imp 9497 89
imp 9498 89
all 9499
imp 9500 89
= 7856 9387
imp 9502 89
all 9503
imp 9504 89
+ 9392 773
= 17 9506
imp 9507 89
all 9508
imp 9509 89
imp 9510 89
imp 9505 9511
imp 9512 89
imp 9513 89
imp 9385 9514
imp 9515 89
imp 9516 89
imp 378 9517
imp 9518 89
imp 9519 89
imp 361 9520
imp 9521 89
imp 9522 89
all 9523
imp 9524 89
imp 9525 89
all 9526
imp 9527 89
= 424 9387
imp 9529 89
all 9530
imp 9531 89
+ 9392 117
= 17 9533
imp 9534 89
all 9535
imp 9536 89
imp 9537 89
imp 9532 9538
imp 9539 89
imp 9540 89
imp 9385 9541
imp 9542 89
imp 9543 89
imp 378 9544
imp 9545 89
imp 9546 89
imp 361 9547
imp 9548 89
imp 9549 89
all 9550
imp 9551 89
imp 9552 89
all 9553
imp 9554 89
imp 9555 5270
imp 9528 9556
v n14
= 380 9558
imp 9559 89
all 9560
imp 9561 89
imp 9562 419
all 9563
all 9564
all 9565
* 2661 5
s 9567
= 229 9568
imp 9569 89
all 9570
imp 9571 89
* 1 9568
+ 9573 132
= 17 9574
imp 9575 89
all 9576
imp 9577 89
imp 9578 89
imp 9572 9579
imp 9580 89
imp 9581 89
imp 9566 9582
imp 9583 89
imp 9584 89
imp 378 9585
imp 9586 89
imp 9587 89
imp 361 9588
imp 9589 89
imp 9590 89
all 9591
imp 9592 89
imp 9593 89
all 9594
imp 9595 89
= 424 9568
imp 9597 89
all 9598
imp 9599 89
+ 9573 117
= 17 9601
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
imp 9600 9606
imp 9607 89
imp 9608 89
imp 9566 9609
imp 9610 89
imp 9611 89
imp 378 9612
imp 9613 89
imp 9614 89
imp 361 9615
imp 9616 89
imp 9617 89
all 9618
imp 9619 89
imp 9620 89
all 9621
imp 9622 89
imp 9623 109
imp 9596 9624
all 9625
all 9626
s 9558
= 380 9628
imp 9629 89
all 9630
imp 9631 89
imp 9632 419
all 9633
all 9634
all 9635
* 3167 5
s 9637
= 229 9638
imp 9639 89
all 9640
imp 9641 89
* 1 9638
+ 9643 132
= 17 9644
imp 9645 89
all 9646
imp 9647 89
imp 9648 89
imp 9642 9649
imp 9650 89
imp 9651 89
imp 9636 9652
imp 9653 89
imp 9654 89
imp 378 9655
imp 9656 89
imp 9657 89
imp 361 9658
imp 9659 89
imp 9660 89
all 9661
imp 9662 89
imp 9663 89
all 9664
imp 9665 89
= 424 9638
imp 9667 89
all 9668
imp 9669 89
+ 9643 117
= 17 9671
imp 9672 89
all 9673
imp 9674 89
imp 9675 89
imp 9670 9676
imp 9677 89
imp 9678 89
imp 9636 9679
imp 9680 89
imp 9681 89
imp 378 9682
imp 9683 89
imp 9684 89
imp 361 9685
imp 9686 89
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
imp 9693 109
imp 9666 9694
all 9695
all 9696
imp 9697 89
imp 9627 9698
mp 9627 2181 2181
intro 9700
intro 9701
mp 9699 2181 9702
intro 9703
dne 9704
spec 9626 117 9705
spec 9557 5 9706
mp 9501 9707 2181
mp 9310 9708 2181
refl 117
law 9710
subst 4221 117 5 9709 9711
= 25 18
= 1375 3260
imp 9714 89
all 9715
imp 9716 89
+ 3265 230
= 17 9718
imp 9719 89
all 9720
imp 9721 89
imp 9722 89
imp 9717 9723
imp 9724 89
imp 9725 89
imp 3258 9726
imp 9727 89
imp 9728 89
imp 378 9729
imp 9730 89
imp 9731 89
imp 361 9732
imp 9733 89
imp 9734 89
all 9735
imp 9736 89
imp 9737 89
all 9738
imp 9739 89
= 3041 9426
imp 9741 89
all 9742
imp 9743 89
+ 9431 766
= 17 9745
imp 9746 89
all 9747
imp 9748 89
imp 9749 89
imp 9744 9750
imp 9751 89
imp 9752 89
imp 9424 9753
imp 9754 89
imp 9755 89
imp 378 9756
imp 9757 89
imp 9758 89
imp 361 9759
imp 9760 89
imp 9761 89
all 9762
imp 9763 89
imp 9764 89
all 9765
imp 9766 89
imp 9454 6827
imp 9767 9768
mp 9697 2181 2181
intro 9770
intro 9771
mp 9699 2181 9772
intro 9773
dne 9774
spec 9696 17 9775
spec 9769 1 9776
mp 9740 9777 2181
mp 9337 9778 2181
subst 1665 17 1 9779 7362
subst 9713 1 17 9780 6938
subst 9474 5 117 9712 9781
subst 8473 8 132 9473 9782
subst 9472 1767 132 9783 2181
intro 9784
mp 9338 2181 2181
intro 9786
intro 9787
mp 9340 2181 9788
intro 9789
dne 9790
mp 9338 9785 9791
intro 9792
mp 9337 2181 2181
intro 9794
intro 9795
mp 9340 2181 9796
intro 9797
dne 9798
mp 9337 9793 9799
intro 9800
mp 9341 2181 2181
intro 9802
intro 9803
mp 9343 2181 9804
intro 9805
dne 9806
mp 9341 9801 9807
intro 9808
mp 9310 2181 2181
intro 9810
intro 9811
mp 9343 2181 9812
intro 9813
dne 9814
mp 9310 9809 9815
intro 9816
mp 9344 9817 2181
mp 9471 2181 9818
intro 9819
gen 9820
mp 9346 2181 9821
intro 9822
dne 9823
mp 9470 2181 9824
intro 9825
gen 9826
mp 9349 9469 9827
intro 9828
dne 9829
intro 9830
mp 9257 2181 2181
intro 9832
intro 9833
mp 9259 2181 9834
intro 9835
dne 9836
mp 9257 9831 9837
intro 9838
mp 2609 2181 2181
intro 9840
intro 9841
mp 9259 2181 9842
intro 9843
dne 9844
mp 2609 9839 9845
intro 9846
mp 9260 2181 2181
intro 9848
intro 9849
mp 9262 2181 9850
intro 9851
dne 9852
mp 9260 9847 9853
intro 9854
mp 2570 2181 2181
intro 9856
intro 9857
mp 9262 2181 9858
intro 9859
dne 9860
mp 2570 9855 9861
intro 9862
mp 9263 9863 2181
mp 5241 2181 9864
intro 9865
gen 9866
mp 9265 2181 9867
intro 9868
dne 9869
mp 37 2181 9870
intro 9871
gen 9872
mp 9268 9283 9873
intro 9874
dne 9875
intro 9876
intro 9877
gen 9878
gen 9879
mp 9186 9256 9880
intro 9881
intro 9882
gen 9883
mp 9191 9249 9884
mp 1338 9155 9885
intro 9886
imp 9268 89
imp 2699 9339
imp 9889 89
imp 9890 89
imp 2660 9891
imp 9892 89
imp 9893 89
all 9894
imp 9895 89
imp 9896 89
all 9897
imp 9898 89
* 231 17
s 9900
= 7 9901
imp 9902 89
all 9903
imp 9904 89
* 1 9901
+ 9906 5
= 117 9907
imp 9908 89
all 9909
imp 9910 89
imp 9911 89
imp 9905 9912
imp 9913 89
imp 9914 89
all 9915
= 230 290
imp 9917 89
all 9918
imp 9919 89
imp 9920 89
imp 288 9921
imp 9922 89
imp 9923 89
all 9924
imp 9925 89
all 9926
spec 548 5 2181
spec 9927 1 9928
spec 546 117 9929
= 230 8
imp 9931 89
imp 9337 9932
imp 9933 89
imp 9934 89
imp 9310 9935
imp 9936 89
imp 9937 89
all 9938
imp 9939 89
imp 9940 89
all 9941
imp 9942 89
* 1188 117
s 9944
= 7 9945
imp 9946 89
all 9947
imp 9948 89
* 1 9945
+ 9950 5
= 132 9951
imp 9952 89
all 9953
imp 9954 89
imp 9955 89
imp 9949 9956
imp 9957 89
imp 9958 89
all 9959
imp 926 89
all 9961
imp 9962 89
= 766 290
imp 9964 89
all 9965
imp 9966 89
imp 9967 89
imp 288 9968
imp 9969 89
imp 9970 89
all 9971
imp 9972 89
all 9973
spec 548 17 2181
spec 9974 5 9975
spec 9963 228 9976
= 766 8
imp 9978 89
imp 9454 9979
imp 9980 89
imp 9981 89
imp 9415 9982
imp 9983 89
imp 9984 89
all 9985
imp 9986 89
imp 9987 89
all 9988
imp 9989 89
= 230 25
imp 9991 89
imp 9337 9992
imp 9993 89
imp 9994 89
imp 3249 9995
imp 9996 89
imp 9997 89
all 9998
imp 9999 89
spec 9988 5 2181
spec 9998 1 2181
= 230 354
imp 10003 89
all 10004
imp 10005 89
imp 10006 89
imp 352 10007
imp 10008 89
= 230 371
imp 10010 89
all 10011
imp 10012 89
imp 10013 89
imp 369 10014
imp 10015 89
= 869 319
imp 10017 89
all 10018
imp 10019 89
imp 10020 89
imp 317 10021
imp 10022 89
= 869 392
imp 10024 89
all 10025
imp 10026 89
imp 10027 89
imp 390 10028
imp 10029 89
= 869 410
imp 10031 89
all 10032
imp 10033 89
imp 10034 89
imp 408 10035
imp 10036 89
imp 10030 10037
imp 10023 10038
imp 2536 10039
all 10040
all 10041
all 10042
= 230 8994
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
imp 8993 10048
imp 10049 89
imp 10050 89
imp 10043 10051
imp 10052 89
imp 10053 89
imp 10016 10054
imp 10055 89
imp 10056 89
imp 10009 10057
imp 10058 89
imp 10059 89
all 10060
imp 10061 89
spec 2658 117 2181
* 51 117
s 10064
= 346 10065
imp 10066 89
all 10067
imp 10068 89
* 1 10065
+ 10070 0
= 132 10071
imp 10072 89
all 10073
imp 10074 89
imp 10075 89
imp 10069 10076
imp 10077 89
* 362 117
s 10079
= 363 10080
imp 10081 89
all 10082
imp 10083 89
* 1 10080
+ 10085 51
= 132 10086
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
imp 10084 10091
imp 10092 89
* 251 766
s 10094
= 174 10095
imp 10096 89
all 10097
imp 10098 89
* 1 10095
+ 10100 17
= 773 10101
imp 10102 89
all 10103
imp 10104 89
imp 10105 89
imp 10099 10106
imp 10107 89
* 379 766
s 10109
= 7 10110
imp 10111 89
all 10112
imp 10113 89
* 1 10110
+ 10115 5
= 773 10116
imp 10117 89
all 10118
imp 10119 89
imp 10120 89
imp 10114 10121
imp 10122 89
* 402 766
s 10124
= 401 10125
imp 10126 89
all 10127
imp 10128 89
* 1 10125
+ 10130 18
= 773 10131
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
imp 10129 10136
imp 10137 89
imp 10123 10138
imp 10108 10139
imp 1143 10140
all 10141
all 10142
all 10143
* 1148 117
s 10145
= 174 10146
imp 10147 89
all 10148
imp 10149 89
* 1 10146
+ 10151 17
= 132 10152
imp 10153 89
all 10154
imp 10155 89
imp 10156 89
imp 10150 10157
imp 10158 89
imp 10159 89
imp 10144 10160
imp 10161 89
imp 10162 89
imp 10093 10163
imp 10164 89
imp 10165 89
imp 10078 10166
imp 10167 89
spec 10060 17 2181
mp 10078 2181 2181
mp 10093 2181 2181
+ 946 1
= 10172 3069
imp 10173 89
all 10174
imp 10175 89
* 228 773
s 10177
= 424 10178
imp 10179 89
all 10180
imp 10181 89
* 1 10178
+ 10183 117
= 869 10184
imp 10185 89
all 10186
imp 10187 89
imp 10188 89
imp 10182 10189
imp 10190 89
* 946 773
s 10192
= 7 10193
imp 10194 89
all 10195
imp 10196 89
* 1 10193
+ 10198 5
= 869 10199
imp 10200 89
all 10201
imp 10202 89
imp 10203 89
imp 10197 10204
imp 10205 89
s 140
+ 10207 1
* 1109 773
s 10209
= 10208 10210
imp 10211 89
all 10212
imp 10213 89
* 1 10210
+ 10215 140
= 869 10216
imp 10217 89
all 10218
imp 10219 89
imp 10220 89
imp 10214 10221
imp 10222 89
imp 10206 10223
imp 10191 10224
imp 10176 10225
+ 1028 1
= 10227 3167
imp 10228 89
all 10229
imp 10230 89
* 231 869
s 10232
= 174 10233
imp 10234 89
all 10235
imp 10236 89
* 1 10233
+ 10238 17
= 902 10239
imp 10240 89
all 10241
imp 10242 89
imp 10243 89
imp 10237 10244
imp 10245 89
* 1028 869
s 10247
= 7 10248
imp 10249 89
all 10250
imp 10251 89
* 1 10248
+ 10253 5
= 902 10254
imp 10255 89
all 10256
imp 10257 89
imp 10258 89
imp 10252 10259
imp 10260 89
* 1029 869
s 10262
= 401 10263
imp 10264 89
all 10265
imp 10266 89
* 1 10263
+ 10268 18
= 902 10269
imp 10270 89
all 10271
imp 10272 89
imp 10273 89
imp 10267 10274
imp 10275 89
imp 10261 10276
imp 10246 10277
imp 10231 10278
all 10279
* 251 902
s 10281
= 174 10282
imp 10283 89
all 10284
imp 10285 89
* 1 10282
+ 10287 17
= 2532 10288
imp 10289 89
all 10290
imp 10291 89
imp 10292 89
imp 10286 10293
imp 10294 89
* 379 902
s 10296
= 7 10297
imp 10298 89
all 10299
imp 10300 89
* 1 10297
+ 10302 5
= 2532 10303
imp 10304 89
all 10305
imp 10306 89
imp 10307 89
imp 10301 10308
imp 10309 89
* 402 902
s 10311
= 401 10312
imp 10313 89
all 10314
imp 10315 89
* 1 10312
+ 10317 18
= 2532 10318
imp 10319 89
all 10320
imp 10321 89
imp 10322 89
imp 10316 10323
imp 10324 89
imp 10310 10325
imp 10295 10326
imp 3293 10327
all 10328
all 10329
spec 10330 17 2181
spec 10280 5 10331
spec 10226 1 10332
+ 902 1
= 10334 1430
imp 10335 89
all 10336
imp 10337 89
= 10172 2532
imp 10339 89
all 10340
imp 10341 89
+ 2532 1
= 10343 5
imp 10344 89
all 10345
imp 10346 89
= 10172 5
imp 10348 89
all 10349
imp 10350 89
imp 10347 10351
imp 10342 10352
= 10227 17
imp 10354 89
all 10355
imp 10356 89
= 10227 5
imp 10358 89
all 10359
imp 10360 89
imp 113 10361
imp 10357 10362
all 10363
s 173
spec 130 10365 2181
spec 10364 869 10366
spec 10353 1016 10367
mp 1143 10368 2181
+ 1179 1
= 10370 1430
imp 10371 89
all 10372
imp 10373 89
= 10334 1179
imp 10375 89
all 10376
imp 10377 89
= 10343 2571
imp 10379 89
all 10380
imp 10381 89
+ 2571 1
= 10383 5
imp 10384 89
all 10385
imp 10386 89
imp 10387 10347
imp 10382 10388
+ 2622 1
= 10390 17
imp 10391 89
all 10392
imp 10393 89
= 10390 5
imp 10395 89
all 10396
imp 10397 89
imp 113 10398
imp 10394 10399
all 10400
spec 130 869 2181
spec 10401 1015 10402
spec 10389 1016 10403
spec 107 869 2181
mp 10378 10404 10405
= 10370 1179
imp 10407 89
all 10408
imp 10409 89
= 10383 2571
imp 10411 89
all 10412
imp 10413 89
imp 10387 10387
imp 10414 10415
+ 2661 1
= 10417 17
imp 10418 89
all 10419
imp 10420 89
= 10417 5
imp 10422 89
all 10423
imp 10424 89
imp 113 10425
imp 10421 10426
all 10427
spec 130 1015 2181
spec 10428 1015 10429
spec 10416 1016 10430
spec 97 1015 2181
mp 10410 10431 10432
spec 107 1015 2181
mp 10374 10433 10434
mp 10374 10406 10435
mp 10338 10369 10436
mp 1434 10333 10437
mp 10108 10438 2181
mp 10123 10439 2181
intro 10440
intro 10441
intro 10442
gen 10443
gen 10444
gen 10445
mp 10144 2181 10446
mp 10159 10447 2181
intro 10448
mp 10162 10171 10449
intro 10450
mp 10165 10170 10451
intro 10452
mp 10168 10169 10453
intro 10454
mp 10062 10063 10455
intro 10456
mp 2660 2181 10457
imp 2575 10039
all 10459
all 10460
all 10461
= 174 2581
imp 10463 89
all 10464
imp 10465 89
+ 2586 17
= 230 10467
imp 10468 89
all 10469
imp 10470 89
imp 10471 89
imp 10466 10472
imp 10473 89
imp 10474 89
imp 10462 10475
imp 10476 89
imp 10477 89
imp 10016 10478
imp 10479 89
imp 10480 89
imp 10009 10481
imp 10482 89
imp 10483 89
all 10484
imp 10485 89
spec 2697 117 2181
imp 1183 10140
all 10488
all 10489
all 10490
imp 10491 9959
imp 10492 89
imp 10493 89
imp 10093 10494
imp 10495 89
imp 10496 89
imp 10078 10497
imp 10498 89
spec 10484 17 2181
= 10172 2571
imp 10501 89
all 10502
imp 10503 89
imp 10387 10351
imp 10504 10505
spec 10364 1015 10366
spec 10506 1016 10507
mp 1183 10508 2181
mp 10374 10509 10434
mp 1434 10333 10510
mp 10108 10511 2181
mp 10123 10512 2181
intro 10513
intro 10514
intro 10515
gen 10516
gen 10517
gen 10518
mp 10491 2181 10519
mp 9958 10520 2181
intro 10521
mp 10493 10171 10522
intro 10523
mp 10496 10170 10524
intro 10525
mp 10499 10500 10526
intro 10527
mp 10486 10487 10528
intro 10529
mp 2699 2181 10530
* 1439 117
s 10532
= 401 10533
imp 10534 89
all 10535
imp 10536 89
* 1 10533
+ 10538 18
= 132 10539
imp 10540 89
all 10541
imp 10542 89
imp 10543 89
imp 10537 10544
imp 10545 89
= 1375 10533
imp 10547 89
all 10548
imp 10549 89
+ 10538 230
= 132 10551
imp 10552 89
all 10553
imp 10554 89
imp 10555 89
imp 10550 10556
imp 10557 89
* 3078 132
s 10559
= 3041 10560
imp 10561 89
all 10562
imp 10563 89
* 1 10560
+ 10565 766
= 230 10566
imp 10567 89
all 10568
imp 10569 89
imp 10570 89
imp 10564 10571
imp 10572 89
= 7 10560
imp 10574 89
all 10575
imp 10576 89
+ 10565 5
= 230 10578
imp 10579 89
all 10580
imp 10581 89
imp 10582 89
imp 10577 10583
imp 10584 89
imp 10585 5291
imp 10573 10586
* 3176 230
s 10588
= 174 10589
imp 10590 89
all 10591
imp 10592 89
* 1 10589
+ 10594 17
= 766 10595
imp 10596 89
all 10597
imp 10598 89
imp 10599 89
imp 10593 10600
imp 10601 89
= 7 10589
imp 10603 89
all 10604
imp 10605 89
+ 10594 5
= 766 10607
imp 10608 89
all 10609
imp 10610 89
imp 10611 89
imp 10606 10612
imp 10613 89
imp 10614 109
imp 10602 10615
all 10616
= 7 10095
imp 10618 89
all 10619
imp 10620 89
+ 10100 5
= 773 10622
imp 10623 89
all 10624
imp 10625 89
imp 10626 89
imp 10621 10627
imp 10628 89
imp 10629 109
imp 10108 10630
all 10631
all 10632
= 869 331
imp 10634 89
all 10635
imp 10636 89
imp 10637 89
imp 330 10638
imp 10639 89
imp 10640 109
imp 10023 10641
all 10642
all 10643
all 10644
spec 344 117 2181
spec 10645 17 10646
spec 10633 1028 10647
spec 10617 132 10648
spec 10587 8 10649
mp 10558 10650 2181
+ 1188 1
= 10652 1188
imp 10653 89
all 10654
imp 10655 89
+ 1100 1
= 10657 1100
imp 10658 89
all 10659
imp 10660 89
* 937 132
s 10662
= 424 10663
imp 10664 89
all 10665
imp 10666 89
* 1 10663
+ 10668 117
= 230 10669
imp 10670 89
all 10671
imp 10672 89
imp 10673 89
imp 10667 10674
imp 10675 89
* 1100 132
s 10677
= 7 10678
imp 10679 89
all 10680
imp 10681 89
* 1 10678
+ 10683 5
= 230 10684
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
imp 10682 10689
imp 10690 89
= 10208 10560
imp 10692 89
all 10693
imp 10694 89
+ 10565 140
= 230 10696
imp 10697 89
all 10698
imp 10699 89
imp 10700 89
imp 10695 10701
imp 10702 89
imp 10691 10703
imp 10676 10704
imp 10661 10705
+ 1016 1
= 10707 1016
imp 10708 89
all 10709
imp 10710 89
* 1015 230
s 10712
= 174 10713
imp 10714 89
all 10715
imp 10716 89
* 1 10713
+ 10718 17
= 766 10719
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
imp 10717 10724
imp 10725 89
* 1016 230
s 10727
= 7 10728
imp 10729 89
all 10730
imp 10731 89
* 1 10728
+ 10733 5
= 766 10734
imp 10735 89
all 10736
imp 10737 89
imp 10738 89
imp 10732 10739
imp 10740 89
= 401 10589
imp 10742 89
all 10743
imp 10744 89
+ 10594 18
= 766 10746
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
imp 10745 10751
imp 10752 89
imp 10741 10753
imp 10726 10754
imp 10711 10755
all 10756
imp 1434 10140
all 10758
all 10759
spec 10760 230 2181
spec 10757 5 10761
spec 10706 1 10762
spec 97 1028 2181
mp 10656 10763 10764
mp 10159 10765 2181
mp 9958 10766 2181
mp 10546 10651 10767
mp 9338 10531 10768
intro 10769
mp 9890 10458 10770
intro 10771
mp 9893 10002 10772
intro 10773
mp 10000 10001 10774
intro 10775
mp 9990 2181 10776
intro 10777
gen 10778
mp 9960 9977 10779
intro 10780
dne 10781
mp 9943 2181 10782
intro 10783
gen 10784
mp 9916 9930 10785
intro 10786
dne 10787
intro 10788
mp 1124 2181 2181
intro 10790
intro 10791
mp 1126 2181 10792
intro 10793
dne 10794
mp 1124 10789 10795
intro 10796
mp 1108 2181 2181
intro 10798
intro 10799
mp 1126 2181 10800
intro 10801
dne 10802
mp 1108 10797 10803
intro 10804
mp 1127 2181 2181
intro 10806
intro 10807
mp 1129 2181 10808
intro 10809
dne 10810
mp 1127 10805 10811
intro 10812
mp 378 2181 2181
intro 10814
intro 10815
mp 1129 2181 10816
intro 10817
dne 10818
mp 378 10813 10819
intro 10820
mp 1130 2181 2181
intro 10822
intro 10823
mp 1132 2181 10824
intro 10825
dne 10826
mp 1130 10821 10827
intro 10828
mp 361 2181 2181
intro 10830
intro 10831
mp 1132 2181 10832
intro 10833
dne 10834
mp 361 10829 10835
intro 10836
mp 1133 10837 2181
mp 9899 2181 10838
intro 10839
gen 10840
mp 1135 2181 10841
intro 10842
dne 10843
mp 9888 2181 10844
intro 10845
gen 10846
mp 1138 2181 10847
intro 10848
dne 10849
intro 10850
gen 10851
gen 10852
mp 1234 9887 10853
intro 10854
imp 1098 1071
all 10856
imp 451 89
all 10858
imp 10859 89
ind 1098
spec 10858 0 2181
mp 506 10862 2181
intro 10863
mp 10860 10861 10864
spec 1071 1 2181
intro 10866
gen 10867
mp 10857 10865 10868
mp 1099 10855 10869
intro 10870
imp 1139 89
all 10872
imp 10873 89
imp 1071 10874
all 10875
imp 488 89
all 10877
imp 10878 89
ind 1071
spec 10877 51 2181
mp 526 10881 2181
intro 10882
mp 10879 10880 10883
imp 2122 89
all 10885
imp 10886 89
imp 8989 89
imp 1330 10888
spec 1067 5 2181
spec 10889 1 10890
mp 976 10891 2181
imp 1469 89
all 10893
imp 10894 89
spec 10893 13 2181
mp 1059 2181 2181
intro 10897
intro 10898
mp 1061 2181 10899
intro 10900
dne 10901
mp 1059 10896 10902
intro 10903
mp 10895 2181 10904
intro 10905
gen 10906
mp 1064 10892 10907
intro 10908
dne 10909
mp 10887 2181 10910
intro 10911
gen 10912
mp 1070 2181 10913
intro 10914
dne 10915
intro 10916
gen 10917
mp 10876 10884 10918
mp 1072 10871 10919
intro 10920
= 9055 1441
imp 10922 89
all 10923
imp 10924 89
+ 1446 3893
= 17 10926
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
imp 10925 10931
imp 10932 89
imp 10933 89
imp 1438 10934
imp 10935 89
imp 10936 89
imp 378 10937
imp 10938 89
imp 10939 89
imp 361 10940
imp 10941 89
imp 10942 89
all 10943
imp 10944 89
imp 10945 89
all 10946
imp 10947 89
imp 10948 89
imp 2285 10949
imp 10950 89
imp 10951 89
all 10952
imp 10953 89
+ 117 766
s 10955
+ 10956 1
= 10957 3080
imp 10958 89
all 10959
imp 10960 89
+ 3085 10955
= 17 10962
imp 10963 89
all 10964
imp 10965 89
imp 10966 89
imp 10961 10967
imp 10968 89
imp 10969 89
imp 3077 10970
imp 10971 89
imp 10972 89
imp 378 10973
imp 10974 89
imp 10975 89
imp 361 10976
imp 10977 89
imp 10978 89
all 10979
imp 10980 89
imp 10981 89
all 10982
imp 10983 89
imp 10984 89
imp 9016 10985
imp 10986 89
imp 10987 89
all 10988
imp 10989 89
+ 117 773
s 10991
+ 10992 1
= 10993 3178
imp 10994 89
all 10995
imp 10996 89
+ 3183 10991
= 17 10998
imp 10999 89
all 11000
imp 11001 89
imp 11002 89
imp 10997 11003
imp 11004 89
imp 11005 89
imp 3175 11006
imp 11007 89
imp 11008 89
imp 378 11009
imp 11010 89
imp 11011 89
imp 361 11012
imp 11013 89
imp 11014 89
all 11015
imp 11016 89
imp 11017 89
all 11018
imp 11019 89
imp 11020 89
imp 9111 11021
imp 11022 89
imp 11023 89
all 11024
imp 11025 89
spec 11024 1 2181
= 132 354
imp 11028 89
all 11029
imp 11030 89
imp 11031 89
imp 352 11032
imp 11033 89
= 132 371
imp 11035 89
all 11036
imp 11037 89
imp 11038 89
imp 369 11039
imp 11040 89
= 773 319
imp 11042 89
all 11043
imp 11044 89
imp 11045 89
imp 317 11046
imp 11047 89
= 773 392
imp 11049 89
all 11050
imp 11051 89
imp 11052 89
imp 390 11053
imp 11054 89
= 773 410
imp 11056 89
all 11057
imp 11058 89
imp 11059 89
imp 408 11060
imp 11061 89
imp 11055 11062
imp 11048 11063
imp 1143 11064
all 11065
all 11066
all 11067
= 174 1150
imp 11069 89
all 11070
imp 11071 89
+ 1155 17
= 132 11073
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
imp 11072 11078
imp 11079 89
imp 11080 89
imp 11068 11081
imp 11082 89
imp 11083 89
imp 11041 11084
imp 11085 89
imp 11086 89
imp 11034 11087
imp 11088 89
imp 11089 89
all 11090
imp 11091 89
spec 9014 17 2181
* 51 17
s 11094
= 346 11095
imp 11096 89
all 11097
imp 11098 89
* 1 11095
+ 11100 0
= 117 11101
imp 11102 89
all 11103
imp 11104 89
imp 11105 89
imp 11099 11106
imp 11107 89
* 362 17
s 11109
= 363 11110
imp 11111 89
all 11112
imp 11113 89
* 1 11110
+ 11115 51
= 117 11116
imp 11117 89
all 11118
imp 11119 89
imp 11120 89
imp 11114 11121
imp 11122 89
= 174 653
imp 11124 89
all 11125
imp 11126 89
* 1 653
+ 11128 17
= 766 11129
imp 11130 89
all 11131
imp 11132 89
imp 11133 89
imp 11127 11134
imp 11135 89
* 379 230
s 11137
= 7 11138
imp 11139 89
all 11140
imp 11141 89
* 1 11138
+ 11143 5
= 766 11144
imp 11145 89
all 11146
imp 11147 89
imp 11148 89
imp 11142 11149
imp 11150 89
* 402 230
s 11152
= 401 11153
imp 11154 89
all 11155
imp 11156 89
* 1 11153
+ 11158 18
= 766 11159
imp 11160 89
all 11161
imp 11162 89
imp 11163 89
imp 11157 11164
imp 11165 89
imp 11151 11166
imp 11136 11167
imp 980 11168
all 11169
all 11170
all 11171
imp 11172 9915
imp 11173 89
imp 11174 89
imp 11123 11175
imp 11176 89
imp 11177 89
imp 11108 11178
imp 11179 89
spec 11090 5 2181
mp 11108 2181 2181
mp 11123 2181 2181
= 10172 1179
imp 11184 89
all 11185
imp 11186 89
* 228 766
s 11188
= 424 11189
imp 11190 89
all 11191
imp 11192 89
* 1 11189
+ 11194 117
= 773 11195
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
imp 11193 11200
imp 11201 89
* 946 766
s 11203
= 7 11204
imp 11205 89
all 11206
imp 11207 89
* 1 11204
+ 11209 5
= 773 11210
imp 11211 89
all 11212
imp 11213 89
imp 11214 89
imp 11208 11215
imp 11216 89
* 1109 766
s 11218
= 10208 11219
imp 11220 89
all 11221
imp 11222 89
* 1 11219
+ 11224 140
= 773 11225
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
imp 11223 11230
imp 11231 89
imp 11217 11232
imp 11202 11233
imp 11187 11234
= 10227 2571
imp 11236 89
all 11237
imp 11238 89
* 231 773
s 11240
= 174 11241
imp 11242 89
all 11243
imp 11244 89
* 1 11241
+ 11246 17
= 869 11247
imp 11248 89
all 11249
imp 11250 89
imp 11251 89
imp 11245 11252
imp 11253 89
* 1028 773
s 11255
= 7 11256
imp 11257 89
all 11258
imp 11259 89
* 1 11256
+ 11261 5
= 869 11262
imp 11263 89
all 11264
imp 11265 89
imp 11266 89
imp 11260 11267
imp 11268 89
* 1029 773
s 11270
= 401 11271
imp 11272 89
all 11273
imp 11274 89
* 1 11271
+ 11276 18
= 869 11277
imp 11278 89
all 11279
imp 11280 89
imp 11281 89
imp 11275 11282
imp 11283 89
imp 11269 11284
imp 11254 11285
imp 11239 11286
all 11287
* 251 869
s 11289
= 174 11290
imp 11291 89
all 11292
imp 11293 89
* 1 11290
+ 11295 17
= 902 11296
imp 11297 89
all 11298
imp 11299 89
imp 11300 89
imp 11294 11301
imp 11302 89
* 379 869
s 11304
= 7 11305
imp 11306 89
all 11307
imp 11308 89
* 1 11305
+ 11310 5
= 902 11311
imp 11312 89
all 11313
imp 11314 89
imp 11315 89
imp 11309 11316
imp 11317 89
* 402 869
s 11319
= 401 11320
imp 11321 89
all 11322
imp 11323 89
* 1 11320
+ 11325 18
= 902 11326
imp 11327 89
all 11328
imp 11329 89
imp 11330 89
imp 11324 11331
imp 11332 89
imp 11318 11333
imp 11303 11334
imp 2665 11335
all 11336
all 11337
spec 11338 17 2181
spec 11288 5 11339
spec 11235 1 11340
= 6380 1015
imp 11342 89
all 11343
imp 11344 89
= 10172 902
imp 11346 89
all 11347
imp 11348 89
= 10334 5
imp 11350 89
all 11351
imp 11352 89
imp 11353 10351
imp 11349 11354
spec 10364 773 10366
spec 11355 937 11356
mp 980 11357 2181
spec 107 773 2181
mp 11345 11358 11359
mp 1269 11341 11360
mp 11136 11361 2181
mp 11151 11362 2181
intro 11363
intro 11364
intro 11365
gen 11366
gen 11367
gen 11368
mp 11172 2181 11369
mp 9914 11370 2181
intro 11371
mp 11174 11183 11372
intro 11373
mp 11177 11182 11374
intro 11375
mp 11180 11181 11376
intro 11377
mp 11092 11093 11378
intro 11379
mp 9016 2181 11380
= 174 1430
imp 11382 89
all 11383
imp 11384 89
imp 782 297
imp 11385 11386
all 11387
all 11388
imp 11389 89
imp 10969 11390
imp 11391 89
imp 11392 89
all 11393
imp 11394 89
imp 11395 89
all 11396
= 174 3069
imp 11398 89
all 11399
imp 11400 89
imp 11401 879
all 11402
all 11403
imp 11404 89
imp 3191 11405
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
imp 11410 89
all 11411
imp 11412 89
imp 911 297
imp 862 11414
all 11415
all 11416
imp 11417 89
imp 858 11418
imp 11419 89
imp 11420 89
all 11421
imp 11422 89
imp 11423 89
all 11424
imp 11425 89
all 11426
= 2532 871
imp 11428 89
all 11429
imp 11430 89
imp 11431 89
imp 868 11432
imp 11433 89
imp 11434 297
imp 862 11435
all 11436
all 11437
imp 11438 89
imp 858 11439
imp 11440 89
imp 11441 89
all 11442
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
all 11447
all 11448
spec 894 17 2181
spec 11449 5 11450
spec 11427 946 11451
spec 11413 3828 11452
+ 132 773
s 11454
+ 11455 1
= 11456 3178
imp 11457 89
all 11458
imp 11459 89
+ 3183 11454
= 17 11461
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
imp 11460 11466
imp 11467 89
imp 11468 89
imp 3175 11469
imp 11470 89
imp 11471 89
imp 378 11472
imp 11473 89
imp 11474 89
imp 361 11475
imp 11476 89
imp 11477 89
all 11478
imp 11479 89
imp 11480 89
all 11481
imp 11482 89
+ 230 869
s 11484
+ 11485 1
= 11486 3300
imp 11487 89
all 11488
imp 11489 89
+ 3305 11484
= 17 11491
imp 11492 89
all 11493
imp 11494 89
imp 11495 89
imp 11490 11496
imp 11497 89
imp 11498 89
imp 3297 11499
imp 11500 89
imp 11501 89
imp 378 11502
imp 11503 89
imp 11504 89
imp 361 11505
imp 11506 89
imp 11507 89
all 11508
imp 11509 89
imp 11510 89
all 11511
imp 11512 89
= 117 354
imp 11514 89
all 11515
imp 11516 89
imp 11517 89
imp 352 11518
imp 11519 89
= 117 371
imp 11521 89
all 11522
imp 11523 89
imp 11524 89
imp 369 11525
imp 11526 89
= 766 319
imp 11528 89
all 11529
imp 11530 89
imp 11531 89
imp 317 11532
imp 11533 89
= 766 392
imp 11535 89
all 11536
imp 11537 89
imp 11538 89
imp 390 11539
imp 11540 89
= 766 410
imp 11542 89
all 11543
imp 11544 89
imp 11545 89
imp 408 11546
imp 11547 89
imp 11541 11548
imp 11534 11549
imp 3171 11550
all 11551
all 11552
all 11553
= 117 11461
imp 11555 89
all 11556
imp 11557 89
imp 11558 89
imp 11460 11559
imp 11560 89
imp 11561 89
imp 11554 11562
imp 11563 89
imp 11564 89
imp 11527 11565
imp 11566 89
imp 11567 89
imp 11520 11568
imp 11569 89
imp 11570 89
all 11571
imp 11572 89
spec 11511 5 2181
spec 11571 1 2181
* 51 132
s 11576
= 346 11577
imp 11578 89
all 11579
imp 11580 89
* 1 11577
+ 11582 0
= 230 11583
imp 11584 89
all 11585
imp 11586 89
imp 11587 89
imp 11581 11588
imp 11589 89
= 346 1100
imp 11591 89
all 11592
imp 11593 89
= 346 1016
imp 11595 89
all 11596
imp 11597 89
* 51 230
s 11599
= 7 11600
imp 11601 89
all 11602
imp 11603 89
* 1 11600
+ 11605 5
= 766 11606
imp 11607 89
all 11608
imp 11609 89
imp 11610 89
imp 11604 11611
imp 11612 89
= 7 11095
imp 11614 89
all 11615
imp 11616 89
+ 11100 5
= 117 11618
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
imp 11617 11623
imp 11624 89
imp 11613 11625
imp 11598 11626
spec 11388 0 2181
spec 11627 0 11628
spec 510 1148 2181
mp 11594 11629 11630
mp 11590 11631 2181
mp 361 2181 11632
* 362 132
s 11634
= 363 11635
imp 11636 89
all 11637
imp 11638 89
* 1 11635
+ 11640 51
= 230 11641
imp 11642 89
all 11643
imp 11644 89
imp 11645 89
imp 11639 11646
imp 11647 89
= 363 1100
imp 11649 89
all 11650
imp 11651 89
= 363 1016
imp 11653 89
all 11654
imp 11655 89
* 362 230
s 11657
= 7 11658
imp 11659 89
all 11660
imp 11661 89
* 1 11658
+ 11663 5
= 766 11664
imp 11665 89
all 11666
imp 11667 89
imp 11668 89
imp 11662 11669
imp 11670 89
= 7 11110
imp 11672 89
all 11673
imp 11674 89
+ 11115 5
= 117 11676
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
imp 11675 11681
imp 11682 89
imp 11671 11683
imp 11656 11684
spec 11388 51 2181
spec 11685 51 11686
= 346 937
imp 11688 89
all 11689
imp 11690 89
= 363 6
imp 11692 89
all 11693
imp 11694 89
imp 557 11695
spec 180 51 2181
spec 11696 1148 11697
spec 510 766 2181
mp 11691 11698 11699
mp 11652 11687 11700
mp 11648 11701 2181
mp 378 2181 11702
= 17 902
imp 11704 89
* 402 773
s 11706
= 401 11707
imp 11708 89
all 11709
imp 11710 89
* 1 11707
+ 11712 18
= 869 11713
imp 11714 89
all 11715
imp 11716 89
imp 11717 89
imp 11711 11718
imp 11719 89
+ 402 1
= 11721 3069
imp 11722 89
all 11723
imp 11724 89
+ 1109 1
= 11726 3167
imp 11727 89
all 11728
imp 11729 89
* 1109 869
s 11731
= 7 11732
imp 11733 89
all 11734
imp 11735 89
* 1 11732
+ 11737 5
= 902 11738
imp 11739 89
all 11740
imp 11741 89
imp 11742 89
imp 11736 11743
imp 11744 89
* 1109 230
s 11746
= 7 11747
imp 11748 89
all 11749
imp 11750 89
* 1 11747
+ 11752 5
= 766 11753
imp 11754 89
all 11755
imp 11756 89
imp 11757 89
imp 11751 11758
imp 11759 89
imp 11745 11760
imp 11730 11761
= 174 3289
imp 11763 89
all 11764
imp 11765 89
* 173 902
s 11767
= 7 11768
imp 11769 89
all 11770
imp 11771 89
* 1 11768
+ 11773 5
= 2532 11774
imp 11775 89
all 11776
imp 11777 89
imp 11778 89
imp 11772 11779
imp 11780 89
imp 11781 782
imp 11766 11782
all 11783
spec 11784 10365 2181
spec 11762 8 11785
= 11726 6
imp 11787 89
all 11788
imp 11789 89
imp 10351 11790
spec 180 10365 2181
spec 11791 1179 11792
mp 2575 11793 2181
mp 11725 11786 11794
* 379 773
s 11796
= 7 11797
imp 11798 89
all 11799
imp 11800 89
* 1 11797
+ 11802 5
= 869 11803
imp 11804 89
all 11805
imp 11806 89
imp 11807 89
imp 11801 11808
imp 11809 89
* 251 773
s 11811
= 174 11812
imp 11813 89
all 11814
imp 11815 89
* 1 11812
+ 11817 17
= 869 11818
imp 11819 89
all 11820
imp 11821 89
imp 11822 89
imp 11816 11823
imp 11824 89
= 10172 2661
imp 11826 89
all 11827
imp 11828 89
* 228 869
s 11830
= 424 11831
imp 11832 89
all 11833
imp 11834 89
* 1 11831
+ 11836 117
= 902 11837
imp 11838 89
all 11839
imp 11840 89
imp 11841 89
imp 11835 11842
imp 11843 89
* 946 869
s 11845
= 7 11846
imp 11847 89
all 11848
imp 11849 89
* 1 11846
+ 11851 5
= 902 11852
imp 11853 89
all 11854
imp 11855 89
imp 11856 89
imp 11850 11857
imp 11858 89
= 10208 11732
imp 11860 89
all 11861
imp 11862 89
+ 11737 140
= 902 11864
imp 11865 89
all 11866
imp 11867 89
imp 11868 89
imp 11863 11869
imp 11870 89
imp 11859 11871
imp 11844 11872
imp 11829 11873
= 10227 3250
imp 11875 89
all 11876
imp 11877 89
* 231 902
s 11879
= 174 11880
imp 11881 89
all 11882
imp 11883 89
* 1 11880
+ 11885 17
= 2532 11886
imp 11887 89
all 11888
imp 11889 89
imp 11890 89
imp 11884 11891
imp 11892 89
* 1028 902
s 11894
= 7 11895
imp 11896 89
all 11897
imp 11898 89
* 1 11895
+ 11900 5
= 2532 11901
imp 11902 89
all 11903
imp 11904 89
imp 11905 89
imp 11899 11906
imp 11907 89
* 1029 902
s 11909
= 401 11910
imp 11911 89
all 11912
imp 11913 89
* 1 11910
+ 11915 18
= 2532 11916
imp 11917 89
all 11918
imp 11919 89
imp 11920 89
imp 11914 11921
imp 11922 89
imp 11908 11923
imp 11893 11924
imp 11878 11925
all 11926
* 251 2532
s 11928
= 174 11929
imp 11930 89
all 11931
imp 11932 89
* 1 11929
+ 11934 17
= 2622 11935
imp 11936 89
all 11937
imp 11938 89
imp 11939 89
imp 11933 11940
imp 11941 89
* 379 2532
s 11943
= 7 11944
imp 11945 89
all 11946
imp 11947 89
* 1 11944
+ 11949 5
= 2622 11950
imp 11951 89
all 11952
imp 11953 89
imp 11954 89
imp 11948 11955
imp 11956 89
* 402 2532
s 11958
= 401 11959
imp 11960 89
all 11961
imp 11962 89
* 1 11959
+ 11964 18
= 2622 11965
imp 11966 89
all 11967
imp 11968 89
imp 11969 89
imp 11963 11970
imp 11971 89
imp 11957 11972
imp 11942 11973
imp 9420 11974
all 11975
all 11976
spec 11977 17 2181
spec 11927 5 11978
spec 11874 1 11979
mp 2575 11980 2181
= 424 3069
imp 11982 89
all 11983
imp 11984 89
all 11784
s 9416
= 174 11987
imp 11988 89
all 11989
imp 11990 89
* 173 2532
s 11992
= 7 11993
imp 11994 89
all 11995
imp 11996 89
* 1 11993
+ 11998 5
= 2622 11999
imp 12000 89
all 12001
imp 12002 89
imp 12003 89
imp 11997 12004
imp 12005 89
imp 12006 878
imp 11991 12007
all 12008
all 12009
= 229 3167
imp 12011 89
all 12012
imp 12013 89
* 228 230
s 12015
= 7 12016
imp 12017 89
all 12018
imp 12019 89
* 1 12016
+ 12021 5
= 766 12022
imp 12023 89
all 12024
imp 12025 89
imp 12026 89
imp 12020 12027
imp 12028 89
= 7 11831
imp 12030 89
all 12031
imp 12032 89
+ 11836 5
= 902 12034
imp 12035 89
all 12036
imp 12037 89
imp 12038 89
imp 12033 12039
imp 12040 89
imp 12029 12041
imp 12014 12042
imp 12010 12043
s 9628
= 174 12045
imp 12046 89
all 12047
imp 12048 89
* 173 2622
s 12050
= 7 12051
imp 12052 89
all 12053
imp 12054 89
* 1 12051
+ 12056 5
= 3211 12057
imp 12058 89
all 12059
imp 12060 89
imp 12061 89
imp 12055 12062
imp 12063 89
imp 12064 911
imp 12049 12065
all 12066
all 12067
imp 782 11781
imp 11766 12069
imp 12068 12070
all 12071
* 173 3211
s 12073
= 7 12074
imp 12075 89
all 12076
imp 12077 89
* 1 12074
+ 12079 5
= 9377 12080
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
imp 12078 12085
imp 12086 89
imp 12087 11781
imp 765 12088
all 12089
all 12090
imp 878 12006
imp 919 12092
imp 12091 12093
all 12094
all 12095
* 173 9377
s 12097
= 7 12098
imp 12099 89
all 12100
imp 12101 89
* 1 12098
+ 12103 5
= 9558 12104
imp 12105 89
all 12106
imp 12107 89
imp 12108 89
imp 12102 12109
imp 12110 89
= 2622 775
imp 12112 89
all 12113
imp 12114 89
imp 12115 89
imp 772 12116
imp 12117 89
imp 12111 12118
imp 765 12119
all 12120
all 12121
= 902 823
imp 12123 89
all 12124
imp 12125 89
imp 12126 89
imp 821 12127
imp 12128 89
imp 12129 12064
imp 919 12130
imp 12122 12131
all 12132
all 12133
all 12134
* 173 9558
s 12136
= 7 12137
imp 12138 89
all 12139
imp 12140 89
v n15
* 1 12137
+ 12143 5
= 12142 12144
imp 12145 89
all 12146
imp 12147 89
imp 12148 89
imp 12141 12149
imp 12150 89
imp 12151 782
imp 765 12152
all 12153
all 12154
imp 926 12087
imp 919 12156
imp 12155 12157
all 12158
all 12159
all 12160
all 12161
v n16
= 12163 904
imp 12164 89
all 12165
imp 12166 89
imp 12167 89
imp 901 12168
imp 12169 89
imp 12170 782
imp 765 12171
all 12172
all 12173
= 9558 775
imp 12175 89
all 12176
imp 12177 89
imp 12178 89
imp 772 12179
imp 12180 89
imp 926 12181
imp 919 12182
imp 12174 12183
all 12184
all 12185
all 12186
all 12187
all 12188
spec 935 773 2181
spec 12189 766 12190
spec 12162 132 12191
spec 12135 117 12192
spec 12096 1430 12193
spec 12072 17 12194
spec 12044 5 12195
mp 11986 12196 2181
= 424 379
imp 12198 89
all 12199
imp 12200 89
= 229 946
imp 12202 89
all 12203
imp 12204 89
imp 10351 4767
imp 12205 12206
= 1375 17
imp 12208 89
all 12209
imp 12210 89
imp 113 7946
imp 12211 12212
all 12213
spec 130 173 2181
spec 12214 10365 12215
spec 12207 1430 12216
spec 107 173 2181
mp 12201 12217 12218
mp 3073 12219 2181
mp 11985 12197 12220
mp 326 12221 2181
mp 11825 11981 12222
= 10172 3167
imp 12224 89
all 12225
imp 12226 89
* 946 230
s 12228
= 7 12229
imp 12230 89
all 12231
imp 12232 89
* 1 12229
+ 12234 5
= 766 12235
imp 12236 89
all 12237
imp 12238 89
imp 12239 89
imp 12233 12240
imp 12241 89
imp 12242 11859
imp 12227 12243
imp 12010 12244
spec 12072 173 12194
spec 12245 1 12246
mp 11986 12247 2181
mp 3073 12248 2181
mp 399 12249 2181
mp 11810 12223 12250
mp 11720 11795 12251
intro 12252
= 424 2532
imp 12254 89
all 12255
imp 12256 89
= 10172 6
imp 12258 89
all 12259
imp 12260 89
imp 4767 12261
spec 180 173 2181
spec 12262 902 12263
= 118 2532
imp 12265 89
all 12266
imp 12267 89
imp 6828 4767
imp 815 12269
spec 215 17 2181
spec 12270 902 12271
= 424 2571
imp 12273 89
all 12274
imp 12275 89
imp 7733 815
spec 580 17 2181
spec 12277 902 12278
imp 12261 4767
spec 580 173 2181
spec 12280 1179 12281
mp 3073 12282 2181
mp 12276 12279 12283
mp 12268 12272 12284
mp 11705 12285 2181
mp 12257 12264 12286
mp 2575 12253 12287
mp 417 2181 12288
intro 12289
s 1767
+ 12291 1
s 6
s 12293
* 12294 230
s 12295
= 12292 12296
imp 12297 89
all 12298
imp 12299 89
* 1 12296
+ 12301 1767
= 766 12302
imp 12303 89
all 12304
imp 12305 89
imp 12306 89
imp 12300 12307
imp 12308 89
subst 1665 17 902 2181 7362
s 6554
+ 12311 1
s 3167
* 12313 230
s 12314
= 12312 12315
imp 12316 89
all 12317
imp 12318 89
* 1 12315
+ 12320 6554
= 766 12321
imp 12322 89
all 12323
imp 12324 89
imp 12325 89
imp 12319 12326
imp 12327 89
* 2571 132
s 12329
= 174 12330
imp 12331 89
all 12332
imp 12333 89
* 1 12330
+ 12335 17
= 230 12336
imp 12337 89
all 12338
imp 12339 89
imp 12340 89
imp 12334 12341
imp 12342 89
= 3041 12330
imp 12344 89
all 12345
imp 12346 89
+ 12335 766
= 230 12348
imp 12349 89
all 12350
imp 12351 89
imp 12352 89
imp 12347 12353
imp 12354 89
* 2661 230
s 12356
= 7856 12357
imp 12358 89
all 12359
imp 12360 89
* 1 12357
+ 12362 773
= 766 12363
imp 12364 89
all 12365
imp 12366 89
imp 12367 89
imp 12361 12368
imp 12369 89
= 7 12357
imp 12371 89
all 12372
imp 12373 89
+ 12362 5
= 766 12375
imp 12376 89
all 12377
imp 12378 89
imp 12379 89
imp 12374 12380
imp 12381 89
imp 12382 9472
imp 12370 12383
* 3250 766
s 12385
= 174 12386
imp 12387 89
all 12388
imp 12389 89
* 1 12386
+ 12391 17
= 773 12392
imp 12393 89
all 12394
imp 12395 89
imp 12396 89
imp 12390 12397
imp 12398 89
= 7 12386
imp 12400 89
all 12401
imp 12402 89
+ 12391 5
= 773 12404
imp 12405 89
all 12406
imp 12407 89
imp 12408 89
imp 12403 12409
imp 12410 89
imp 12411 109
imp 12399 12412
all 12413
= 7 11812
imp 12415 89
all 12416
imp 12417 89
+ 11817 5
= 869 12419
imp 12420 89
all 12421
imp 12422 89
imp 12423 89
imp 12418 12424
imp 12425 89
imp 12426 109
imp 11825 12427
all 12428
all 12429
= 902 319
imp 12431 89
all 12432
imp 12433 89
imp 12434 89
imp 317 12435
imp 12436 89
= 902 331
imp 12438 89
all 12439
imp 12440 89
imp 12441 89
imp 330 12442
imp 12443 89
imp 12444 109
imp 12437 12445
all 12446
all 12447
all 12448
spec 344 132 2181
spec 12449 117 12450
spec 12430 902 12451
spec 12414 230 12452
spec 12384 5 12453
* 2571 773
s 12455
= 3041 12456
imp 12457 89
all 12458
imp 12459 89
* 1 12456
+ 12461 766
= 869 12462
imp 12463 89
all 12464
imp 12465 89
imp 12466 89
imp 12460 12467
imp 12468 89
= 10383 3069
imp 12470 89
all 12471
imp 12472 89
= 10417 3167
imp 12474 89
all 12475
imp 12476 89
* 2661 869
s 12478
= 7 12479
imp 12480 89
all 12481
imp 12482 89
* 1 12479
+ 12484 5
= 902 12485
imp 12486 89
all 12487
imp 12488 89
imp 12489 89
imp 12483 12490
imp 12491 89
imp 12492 12382
imp 12477 12493
spec 11784 902 2181
spec 12494 230 12495
= 10417 2661
imp 12497 89
all 12498
imp 12499 89
imp 10425 10425
imp 12500 12501
+ 3250 1
= 12503 17
imp 12504 89
all 12505
imp 12506 89
= 12503 5
imp 12508 89
all 12509
imp 12510 89
imp 113 12511
imp 12507 12512
all 12513
spec 130 1179 2181
spec 12514 1179 12515
spec 12502 1430 12516
spec 97 1179 2181
mp 10414 12517 12518
spec 107 1179 2181
mp 12473 12519 12520
mp 12473 12496 12521
mp 12469 12522 2181
mp 12355 12454 12523
s 7836
= 424 12525
imp 12526 89
all 12527
imp 12528 89
* 1 12525
+ 12530 117
= 766 12531
imp 12532 89
all 12533
imp 12534 89
imp 12535 89
imp 12529 12536
imp 12537 89
subst 12538 17 902 2181 2181
mp 12343 12524 12539
+ 773 5
s 12541
+ 12542 1
= 12543 12315
imp 12544 89
all 12545
imp 12546 89
+ 12320 12541
= 766 12548
imp 12549 89
all 12550
imp 12551 89
imp 12552 89
imp 12547 12553
imp 12554 89
* 3069 132
s 12556
= 7 12557
imp 12558 89
all 12559
imp 12560 89
* 1 12557
+ 12562 5
= 230 12563
imp 12564 89
all 12565
imp 12566 89
imp 12567 89
imp 12561 12568
imp 12569 89
= 10370 12557
imp 12571 89
all 12572
imp 12573 89
+ 12562 902
= 230 12575
imp 12576 89
all 12577
imp 12578 89
imp 12579 89
imp 12574 12580
imp 12581 89
* 3167 230
s 12583
= 10383 12584
imp 12585 89
all 12586
imp 12587 89
* 1 12584
+ 12589 2532
= 766 12590
imp 12591 89
all 12592
imp 12593 89
imp 12594 89
imp 12588 12595
imp 12596 89
= 7 12584
imp 12598 89
all 12599
imp 12600 89
+ 12589 5
= 766 12602
imp 12603 89
all 12604
imp 12605 89
imp 12606 89
imp 12601 12607
imp 12608 89
= 902 1
imp 12609 12610
imp 12597 12611
* 3289 766
s 12613
= 174 12614
imp 12615 89
all 12616
imp 12617 89
* 1 12614
+ 12619 17
= 773 12620
imp 12621 89
all 12622
imp 12623 89
imp 12624 89
imp 12618 12625
imp 12626 89
= 7 12614
imp 12628 89
all 12629
imp 12630 89
+ 12619 5
= 773 12632
imp 12633 89
all 12634
imp 12635 89
imp 12636 89
imp 12631 12637
imp 12638 89
imp 12639 109
imp 12627 12640
all 12641
spec 12430 1179 12451
spec 12642 869 12643
spec 12612 1 12644
* 3069 773
s 12646
= 10370 12647
imp 12648 89
all 12649
imp 12650 89
* 1 12647
+ 12652 902
= 869 12653
imp 12654 89
all 12655
imp 12656 89
imp 12657 89
imp 12651 12658
imp 12659 89
+ 3069 1
= 12661 3069
imp 12662 89
all 12663
imp 12664 89
+ 3167 1
= 12666 3167
imp 12667 89
all 12668
imp 12669 89
* 3167 869
s 12671
= 7 12672
imp 12673 89
all 12674
imp 12675 89
* 1 12672
+ 12677 5
= 902 12678
imp 12679 89
all 12680
imp 12681 89
imp 12682 89
imp 12676 12683
imp 12684 89
imp 12685 12609
imp 12670 12686
spec 11784 1179 2181
spec 12687 869 12688
spec 97 1430 2181
mp 12665 12689 12690
mp 12660 12691 2181
mp 12582 12645 12692
* 12293 230
s 12694
= 174 12695
imp 12696 89
all 12697
imp 12698 89
* 1 12695
+ 12700 17
= 766 12701
imp 12702 89
all 12703
imp 12704 89
imp 12705 89
imp 12699 12706
imp 12707 89
subst 12708 17 902 2181 2181
mp 12570 12693 12709
subst 12555 869 1 12710 2181
subst 12328 230 5 12540 12711
subst 12309 902 17 12310 12712
mp 417 2181 12713
intro 12714
mp 11705 12290 12715
intro 12716
dne 12717
intro 12718
intro 12719
intro 12720
gen 12721
gen 12722
gen 12723
mp 3077 2181 12724
mp 10969 12725 2181
intro 12726
mp 10972 11703 12727
intro 12728
mp 10975 11633 12729
intro 12730
mp 10978 11575 12731
intro 12732
mp 11573 11574 12733
intro 12734
intro 12735
mp 11389 2181 2181
intro 12737
intro 12738
mp 11391 2181 12739
intro 12740
dne 12741
mp 11389 12736 12742
intro 12743
mp 10969 2181 2181
intro 12745
intro 12746
mp 11391 2181 12747
intro 12748
dne 12749
mp 10969 12744 12750
intro 12751
mp 11392 12752 2181
mp 11513 2181 12753
intro 12754
gen 12755
mp 11394 2181 12756
intro 12757
dne 12758
mp 11483 2181 12759
intro 12760
gen 12761
mp 11397 11453 12762
intro 12763
dne 12764
mp 10984 11381 12765
intro 12766
mp 10987 11027 12767
intro 12768
mp 11026 2181 12769
intro 12770
gen 12771
mp 9916 9930 12772
intro 12773
dne 12774
intro 12775
mp 961 2181 2181
intro 12777
intro 12778
mp 963 2181 12779
intro 12780
dne 12781
mp 961 12776 12782
intro 12783
mp 945 2181 2181
intro 12785
intro 12786
mp 963 2181 12787
intro 12788
dne 12789
mp 945 12784 12790
intro 12791
mp 964 2181 2181
intro 12793
intro 12794
mp 966 2181 12795
intro 12796
dne 12797
mp 964 12792 12798
intro 12799
mp 966 2181 10816
intro 12801
dne 12802
mp 378 12800 12803
intro 12804
mp 967 2181 2181
intro 12806
intro 12807
mp 969 2181 12808
intro 12809
dne 12810
mp 967 12805 12811
intro 12812
mp 969 2181 10832
intro 12814
dne 12815
mp 361 12813 12816
intro 12817
mp 970 12818 2181
mp 10990 2181 12819
intro 12820
gen 12821
mp 972 2181 12822
intro 12823
dne 12824
mp 10954 2181 12825
intro 12826
gen 12827
mp 975 2181 12828
intro 12829
dne 12830
intro 12831
gen 12832
gen 12833
mp 1068 10921 12834
intro 12835
imp 12426 89
all 12837
imp 911 89
all 12839
imp 12840 89
= 2532 290
imp 12842 89
all 12843
imp 12844 89
imp 12845 89
imp 288 12846
imp 12847 89
imp 12848 89
all 12849
imp 12850 89
all 12851
spec 548 766 2181
spec 12852 230 12853
spec 12841 5 12854
= 7 653
imp 12856 89
all 12857
imp 12858 89
+ 11128 5
= 766 12860
imp 12861 89
all 12862
imp 12863 89
imp 12864 89
imp 12859 12865
imp 12866 89
= 174 11189
imp 12868 89
all 12869
imp 12870 89
+ 11194 17
= 773 12872
imp 12873 89
all 12874
imp 12875 89
imp 12876 89
imp 12871 12877
imp 12878 89
= 7 11189
imp 12880 89
all 12881
imp 12882 89
+ 11194 5
= 773 12884
imp 12885 89
all 12886
imp 12887 89
imp 12888 89
imp 12883 12889
imp 12890 89
imp 12891 109
imp 12879 12892
= 7 11241
imp 12894 89
all 12895
imp 12896 89
+ 11246 5
= 869 12898
imp 12899 89
all 12900
imp 12901 89
imp 12902 89
imp 12897 12903
imp 12904 89
imp 12905 109
imp 11254 12906
all 12907
= 7 11290
imp 12909 89
all 12910
imp 12911 89
+ 11295 5
= 902 12913
imp 12914 89
all 12915
imp 12916 89
imp 12917 89
imp 12912 12918
imp 12919 89
imp 12920 109
imp 11303 12921
all 12922
all 12923
= 2532 319
imp 12925 89
all 12926
imp 12927 89
imp 12928 89
imp 317 12929
imp 12930 89
= 2532 331
imp 12932 89
all 12933
imp 12934 89
imp 12935 89
imp 330 12936
imp 12937 89
imp 12938 109
imp 12931 12939
all 12940
all 12941
all 12942
spec 344 230 2181
spec 12943 132 12944
spec 12924 17 12945
spec 12908 1 12946
spec 12893 5 12947
imp 12041 12891
imp 5249 12949
imp 11781 878
imp 862 12951
all 12952
spec 12953 17 2181
spec 12950 1 12954
mp 4915 12955 2181
mp 12426 12956 2181
mp 12867 12948 12957
mp 11136 12958 2181
subst 12041 1 5 12959 2181
mp 11825 2181 12960
intro 12961
gen 12962
mp 12838 12855 12963
intro 12964
dne 12965
intro 12966
intro 12967
intro 12968
gen 12969
gen 12970
gen 12971
gen 12972
gen 12973
gen 12974
gen 12975
mp 936 12836 12976
intro 12977
imp 637 596
imp 557 12979
all 12980
= 6722 5
imp 12982 89
all 12983
imp 12984 89
imp 12985 89
imp 12981 12986
imp 12987 89
imp 12988 89
imp 557 12989
imp 12990 89
imp 12991 89
all 12992
+ 8881 1
= 12994 5
imp 12995 89
all 12996
imp 12997 89
imp 12998 89
imp 599 12999
imp 13000 89
imp 13001 89
imp 557 13002
imp 13003 89
imp 13004 89
all 13005
imp 13006 89
spec 609 118 2181
spec 13007 5 13008
imp 5049 11414
all 13010
all 13011
imp 13012 89
imp 1246 13013
imp 13014 89
imp 13015 89
all 13016
imp 13017 89
imp 13018 89
all 13019
imp 13020 89
imp 878 830
imp 862 13022
all 13023
all 13024
imp 13025 89
all 13026
= 8 230
imp 13028 89
all 13029
imp 13030 89
imp 13031 596
imp 557 13032
all 13033
imp 911 830
imp 5049 13035
all 13036
all 13037
imp 13038 89
all 13039
imp 13040 89
imp 7757 13041
imp 13034 13042
imp 557 13043
= 6325 5
imp 13045 89
all 13046
imp 13047 89
imp 11781 830
imp 765 13049
all 13050
all 13051
imp 13052 89
all 13053
imp 13054 89
imp 13048 13055
imp 599 13056
imp 557 13057
all 13058
= 6380 5
imp 13060 89
all 13061
imp 13062 89
imp 12118 830
imp 765 13064
all 13065
all 13066
imp 13067 89
all 13068
imp 13069 89
imp 13063 13070
imp 599 13071
imp 557 13072
all 13073
all 13074
spec 843 132 2181
spec 13075 117 13076
spec 13059 17 13077
spec 13044 1 13078
mp 557 13079 2181
mp 12981 13080 2181
= 3859 3463
imp 13082 89
all 13083
imp 13084 89
= 6079 8881
imp 13086 89
all 13087
imp 13088 89
imp 12998 7757
imp 13089 13090
= 6325 17
imp 13092 89
all 13093
imp 13094 89
imp 113 13048
imp 13095 13096
all 13097
spec 130 132 2181
spec 13098 3778 13099
spec 13091 1 13100
= 3778 3778
spec 13083 5 2181
refl 3778
law 13104
mp 13102 13103 13105
intro 13106
mp 13085 13101 13107
mp 12985 13108 2181
mp 6711 13081 13109
= 174 869
imp 13111 89
all 13112
imp 13113 89
imp 11781 297
imp 13114 13115
all 13116
all 13117
imp 13118 89
imp 1387 13119
imp 13120 89
imp 13121 89
all 13122
imp 13123 89
imp 13124 89
all 13125
imp 13126 89
* 231 117
s 13128
= 229 13129
imp 13130 89
all 13131
imp 13132 89
* 1 13129
+ 13134 132
= 5 13135
imp 13136 89
all 13137
imp 13138 89
imp 13139 89
imp 13133 13140
imp 13141 89
= 7 650
imp 13143 89
all 13144
imp 13145 89
* 1 650
+ 13147 5
= 132 13148
imp 13149 89
all 13150
imp 13151 89
imp 13152 89
imp 13146 13153
imp 13154 89
= 117 13148
imp 13156 89
all 13157
imp 13158 89
imp 13159 89
imp 13146 13160
imp 13161 89
imp 13155 13162
imp 5049 13163
all 13164
all 13165
imp 13166 89
imp 13142 13167
imp 13168 89
imp 13169 89
all 13170
imp 13031 685
imp 557 13172
all 13173
imp 7761 751
imp 557 13175
all 13176
* 1148 132
s 13178
= 174 13179
imp 13180 89
all 13181
imp 13182 89
* 1 13179
+ 13184 17
= 5 13185
imp 13186 89
all 13187
imp 13188 89
imp 13189 89
imp 13183 13190
imp 13191 89
= 230 775
imp 13193 89
all 13194
imp 13195 89
imp 13196 89
imp 772 13197
imp 13198 89
imp 13199 789
imp 13114 13200
all 13201
all 13202
imp 13203 89
imp 13192 13204
imp 13205 89
imp 13206 89
all 13207
imp 13208 89
imp 592 13209
imp 13177 13210
imp 747 13211
imp 592 641
imp 557 13213
all 13214
= 5 11129
imp 13216 89
all 13217
imp 13218 89
imp 13219 89
imp 11127 13220
imp 13221 89
= 766 871
imp 13223 89
all 13224
imp 13225 89
imp 13226 89
imp 868 13227
imp 13228 89
= 117 871
imp 13230 89
all 13231
imp 13232 89
imp 13233 89
imp 868 13234
imp 13235 89
imp 13229 13236
imp 765 13237
all 13238
all 13239
imp 13240 89
imp 13222 13241
imp 13242 89
imp 13243 89
all 13244
imp 13245 89
imp 637 13246
imp 13215 13247
imp 633 13248
all 13249
spec 805 1 2181
spec 804 5 13251
spec 13250 117 13252
spec 13212 17 13253
mp 553 13254 2181
mp 13174 13255 2181
= 12994 17
imp 13257 89
all 13258
imp 13259 89
= 118 8881
imp 13261 89
all 13262
imp 13263 89
+ 773 132
= 133 13265
imp 13266 89
all 13267
imp 13268 89
+ 13265 1
= 13270 5
imp 13271 89
all 13272
imp 13273 89
imp 13274 815
imp 13269 13275
spec 7171 3463 7172
spec 13276 5 13277
= 6604 3463
spec 13262 230 2181
spec 6124 230 6125
mp 13279 13280 13281
intro 13282
mp 13264 13278 13283
mp 13260 13284 2181
mp 122 13256 13285
= 174 902
imp 13287 89
all 13288
imp 13289 89
imp 12006 297
imp 13290 13291
all 13292
all 13293
imp 13294 89
imp 8865 13295
imp 13296 89
imp 13297 89
all 13298
imp 13299 89
imp 13300 89
all 13301
imp 13302 89
spec 13301 1 2181
imp 911 13162
imp 5049 13305
all 13306
all 13307
imp 13308 89
imp 13142 13309
imp 13310 89
spec 13122 17 2181
mp 13142 2181 2181
= 230 10622
imp 13314 89
all 13315
imp 13316 89
imp 13317 89
imp 10621 13318
imp 13319 89
= 132 10622
imp 13321 89
all 13322
imp 13323 89
imp 13324 89
imp 10621 13325
imp 13326 89
imp 13320 13327
imp 5301 13328
= 230 871
imp 13330 89
all 13331
imp 13332 89
imp 13333 89
imp 868 13334
imp 13335 89
imp 13229 13336
imp 13290 13337
all 13338
spec 13339 5 2181
spec 13329 1 13340
mp 5049 13341 2181
= 7 10282
imp 13343 89
all 13344
imp 13345 89
+ 10287 5
= 2532 13347
imp 13348 89
all 13349
imp 13350 89
imp 13351 89
imp 13346 13352
imp 13353 89
imp 13354 13320
imp 5301 13355
imp 12006 13229
imp 13290 13357
all 13358
spec 13359 5 2181
spec 13356 1 13360
mp 5049 13361 2181
mp 911 13362 2181
mp 13155 13342 13363
intro 13364
intro 13365
gen 13366
gen 13367
mp 13308 13313 13368
intro 13369
mp 13311 13312 13370
intro 13371
mp 13124 13304 13372
intro 13373
intro 13374
mp 13166 2181 2181
intro 13376
intro 13377
mp 13168 2181 13378
intro 13379
dne 13380
mp 13166 13375 13381
intro 13382
intro 13313
intro 13384
mp 13168 2181 13385
intro 13386
dne 13387
mp 13142 13383 13388
intro 13389
mp 13169 13390 2181
mp 13303 2181 13391
intro 13392
gen 13393
mp 13171 13286 13394
intro 13395
dne 13396
mp 13127 2181 13397
intro 13398
gen 13399
mp 13027 13110 13400
intro 13401
dne 13402
intro 13403
mp 12985 2181 2181
intro 13405
intro 13406
mp 12987 2181 13407
intro 13408
dne 13409
mp 12985 13404 13410
intro 13411
mp 12981 2181 2181
intro 13413
intro 13414
mp 12987 2181 13415
intro 13416
dne 13417
mp 12981 13412 13418
intro 13419
mp 12988 2181 2181
intro 13421
intro 13422
mp 12990 2181 13423
intro 13424
dne 13425
mp 12988 13420 13426
intro 13427
mp 557 2181 2181
intro 13429
intro 13430
mp 12990 2181 13431
intro 13432
dne 13433
mp 557 13428 13434
intro 13435
mp 12991 13436 2181
mp 13021 2181 13437
intro 13438
gen 13439
mp 12993 13009 13440
intro 13441
dne 13442
gen 13443
gen 13444
gen 13445
gen 13446
mp 895 12978 13447
intro 13448
imp 878 13162
imp 4634 13450
all 13451
all 13452
imp 13453 89
all 13454
imp 13455 89
imp 592 13456
all 13457
= 25 17
imp 13459 89
all 13460
imp 13461 89
spec 13457 5 2181
spec 97 5 2181
mp 13462 13463 13464
intro 13465
= 174 228
imp 13467 89
all 13468
imp 13469 89
imp 13470 13450
all 13471
all 13472
imp 13473 89
all 13474
imp 13475 89
imp 692 13476
imp 13457 13477
all 13478
= 2 17
imp 13480 89
all 13481
imp 13482 89
= 174 0
imp 13484 89
all 13485
imp 13486 89
imp 13487 831
all 13488
all 13489
imp 13490 89
all 13491
imp 13492 89
imp 13483 13493
ind 13457
= 766 13148
imp 13496 89
all 13497
imp 13498 89
imp 13499 89
imp 13146 13500
imp 13501 89
= 0 290
imp 13503 89
all 13504
imp 13505 89
imp 13506 89
imp 288 13507
imp 13508 89
imp 13502 13509
imp 13487 13510
all 13511
all 13512
spec 13491 0 2181
= 424 0
imp 13515 89
all 13516
imp 13517 89
imp 102 6492
imp 13518 13519
spec 6501 0 6502
spec 13520 5 13521
mp 13487 13522 2181
spec 102 5 2181
mp 13483 13523 13524
mp 6581 6582 13525
intro 13526
dne 13527
intro 13528
intro 13529
gen 13530
gen 13531
mp 13513 13514 13532
intro 13533
intro 13534
mp 13494 13495 13535
mp 592 2181 2181
= 174 231
imp 13538 89
all 13539
imp 13540 89
imp 911 789
imp 13541 13542
all 13543
all 13544
imp 13545 89
all 13546
imp 13547 89
imp 10629 89
all 13549
imp 878 89
all 13551
imp 13552 89
= 902 290
imp 13554 89
all 13555
imp 13556 89
imp 13557 89
imp 288 13558
imp 13559 89
imp 13560 89
all 13561
imp 13562 89
all 13563
spec 548 230 2181
spec 13564 132 13565
spec 13553 5 13566
= 174 1148
imp 13568 89
all 13569
imp 13570 89
imp 11781 13236
imp 13571 13572
all 13573
all 13574
imp 13575 89
all 13576
imp 13577 89
= 174 12016
imp 13579 89
all 13580
imp 13581 89
+ 12021 17
= 5 13583
imp 13584 89
all 13585
imp 13586 89
imp 13587 89
imp 13582 13588
imp 13589 89
imp 13336 13236
imp 862 13591
all 13592
all 13593
imp 13594 89
imp 13590 13595
imp 13596 89
imp 13597 89
all 13598
= 59 766
imp 13600 89
all 13601
imp 13602 89
imp 13031 13603
imp 557 13604
all 13605
* 231 766
s 13607
= 174 13608
imp 13609 89
all 13610
imp 13611 89
* 1 13608
+ 13613 17
= 5 13614
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
imp 13612 13619
imp 13620 89
= 766 904
imp 13622 89
all 13623
imp 13624 89
imp 13625 89
imp 901 13626
imp 13627 89
= 117 904
imp 13629 89
all 13630
imp 13631 89
imp 13632 89
imp 901 13633
imp 13634 89
imp 13628 13635
imp 5049 13636
all 13637
all 13638
imp 13639 89
imp 13621 13640
imp 13641 89
imp 13642 89
all 13643
imp 13644 89
imp 13031 13645
imp 13606 13646
imp 1865 13647
= 59 773
imp 13649 89
all 13650
imp 13651 89
imp 592 13652
imp 557 13653
all 13654
= 5 11818
imp 13656 89
all 13657
imp 13658 89
imp 13659 89
imp 11816 13660
imp 13661 89
= 773 11774
imp 13663 89
all 13664
imp 13665 89
imp 13666 89
imp 11772 13667
imp 13668 89
= 117 11774
imp 13670 89
all 13671
imp 13672 89
imp 13673 89
imp 11772 13674
imp 13675 89
imp 13669 13676
imp 765 13677
all 13678
all 13679
imp 13680 89
imp 13662 13681
imp 13682 89
imp 13683 89
all 13684
imp 13685 89
imp 7761 13686
imp 13655 13687
imp 4992 13688
all 13689
= 869 775
imp 13691 89
all 13692
imp 13693 89
imp 13694 89
imp 772 13695
imp 13696 89
imp 13697 789
imp 765 13698
all 13699
all 13700
imp 13701 89
imp 761 13702
imp 13703 89
imp 13704 89
all 13705
imp 13706 89
imp 592 13707
imp 754 13708
imp 747 13709
all 13710
all 13711
spec 805 5 2181
spec 13712 117 13713
spec 13690 17 13714
spec 13648 1 13715
mp 633 13716 2181
= 8 773
imp 13718 89
all 13719
imp 13720 89
imp 13721 13603
imp 557 13722
spec 13723 1 2181
mp 557 13724 2181
= 133 766
imp 13726 89
all 13727
imp 13728 89
= 25 230
imp 13730 89
all 13731
imp 13732 89
imp 6711 113
imp 13733 13734
spec 130 1 2181
spec 129 117 13736
spec 13735 230 13737
mp 637 13738 2181
mp 13729 13739 2181
mp 7761 13725 13740
intro 13741
intro 13742
gen 13743
mp 644 13717 13744
= 6325 132
imp 13746 89
all 13747
imp 13748 89
= 25 869
imp 13750 89
all 13751
imp 13752 89
imp 13063 113
imp 13753 13754
spec 129 766 13736
spec 13755 117 13756
= 7 10178
imp 13758 89
all 13759
imp 13760 89
+ 10183 5
= 869 13762
imp 13763 89
all 13764
imp 13765 89
imp 13766 89
imp 13761 13767
imp 13768 89
= 8 869
imp 13770 89
all 13771
imp 13772 89
imp 13769 13773
= 8 902
imp 13775 89
all 13776
imp 13777 89
imp 911 13778
all 13779
= 8 2532
imp 13781 89
all 13782
imp 13783 89
imp 12848 13784
all 13785
all 13786
spec 810 766 2181
spec 13787 230 13788
spec 13780 17 13789
spec 13774 1 13790
mp 10629 13791 2181
mp 13721 13757 13792
mp 13749 13793 2181
mp 637 13745 13794
= 174 937
imp 13796 89
all 13797
imp 13798 89
imp 12006 13635
imp 13799 13800
all 13801
all 13802
imp 13803 89
all 13804
imp 13805 89
spec 13804 1 2181
imp 4944 89
= 424 773
imp 13809 89
all 13810
imp 13811 89
= 766 12913
imp 13813 89
all 13814
imp 13815 89
imp 13816 89
imp 12912 13817
imp 13818 89
= 132 12913
imp 13820 89
all 13821
imp 13822 89
imp 13823 89
imp 12912 13824
imp 13825 89
imp 13819 13826
imp 13812 13827
= 230 11774
imp 13829 89
all 13830
imp 13831 89
imp 13832 89
imp 11772 13833
imp 13834 89
imp 13669 13835
imp 13114 13836
all 13837
spec 13838 5 2181
spec 13828 1 13839
mp 862 13840 2181
= 7 11929
imp 13842 89
all 13843
imp 13844 89
+ 11934 5
= 2622 13846
imp 13847 89
all 13848
imp 13849 89
imp 13850 89
imp 13845 13851
imp 13852 89
imp 13853 13819
imp 13812 13854
imp 12064 13669
imp 13114 13856
all 13857
spec 13858 5 2181
spec 13855 1 13859
mp 862 13860 2181
mp 11781 13861 2181
mp 13336 13841 13862
intro 13863
= 25 766
imp 13865 89
all 13866
imp 13867 89
imp 1654 6492
imp 126 13869
spec 215 5 2181
spec 13870 230 13871
= 424 6
imp 13873 89
all 13874
imp 13875 89
imp 13876 126
spec 580 5 2181
spec 13877 230 13878
mp 13571 13879 2181
mp 13868 13872 13880
mp 13808 13881 2181
mp 862 13864 13882
mp 13236 2181 13883
intro 13884
* 6 869
s 13886
= 174 13887
imp 13888 89
all 13889
imp 13890 89
* 1 13887
+ 13892 17
= 132 13893
imp 13894 89
all 13895
imp 13896 89
imp 13897 89
imp 13891 13898
imp 13899 89
subst 1692 5 230 2181 2188
* 1148 902
s 13902
= 7 13903
imp 13904 89
all 13905
imp 13906 89
* 1 13903
+ 13908 5
= 2532 13909
imp 13910 89
all 13911
imp 13912 89
imp 13913 89
imp 13907 13914
imp 13915 89
* 937 869
s 13917
= 7 13918
imp 13919 89
all 13920
imp 13921 89
* 1 13918
+ 13923 5
= 132 13924
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
imp 13922 13929
imp 13930 89
= 229 13903
imp 13932 89
all 13933
imp 13934 89
+ 13908 132
= 2532 13936
imp 13937 89
all 13938
imp 13939 89
imp 13940 89
imp 13935 13941
imp 13942 89
* 937 2532
s 13944
= 1375 13945
imp 13946 89
all 13947
imp 13948 89
* 1 13945
+ 13950 230
= 2622 13951
imp 13952 89
all 13953
imp 13954 89
imp 13955 89
imp 13949 13956
imp 13957 89
= 7 13945
imp 13959 89
all 13960
imp 13961 89
+ 13950 5
= 2622 13963
imp 13964 89
all 13965
imp 13966 89
imp 13967 89
imp 13962 13968
imp 13969 89
imp 13970 5270
imp 13958 13971
* 1015 2622
s 13973
= 174 13974
imp 13975 89
all 13976
imp 13977 89
* 1 13974
+ 13979 17
= 3211 13980
imp 13981 89
all 13982
imp 13983 89
imp 13984 89
imp 13978 13985
imp 13986 89
= 7 13974
imp 13988 89
all 13989
imp 13990 89
+ 13979 5
= 3211 13992
imp 13993 89
all 13994
imp 13995 89
imp 13996 89
imp 13991 13997
imp 13998 89
imp 13999 109
imp 13987 14000
all 14001
* 251 3211
s 14003
= 174 14004
imp 14005 89
all 14006
imp 14007 89
* 1 14004
+ 14009 17
= 9377 14010
imp 14011 89
all 14012
imp 14013 89
imp 14014 89
imp 14008 14015
imp 14016 89
= 7 14004
imp 14018 89
all 14019
imp 14020 89
+ 14009 5
= 9377 14022
imp 14023 89
all 14024
imp 14025 89
imp 14026 89
imp 14021 14027
imp 14028 89
imp 14029 109
imp 14017 14030
all 14031
all 14032
= 9558 319
imp 14034 89
all 14035
imp 14036 89
imp 14037 89
imp 317 14038
imp 14039 89
= 9558 331
imp 14041 89
all 14042
imp 14043 89
imp 14044 89
imp 330 14045
imp 14046 89
imp 14047 109
imp 14040 14048
all 14049
all 14050
all 14051
spec 344 902 2181
spec 14052 869 14053
spec 14033 230 14054
spec 14002 117 14055
spec 13972 1 14056
mp 13943 14057 2181
mp 13916 14058 2181
subst 13931 117 1 14059 2181
intro 14060
* 6 2532
s 14062
= 174 14063
imp 14064 89
all 14065
imp 14066 89
* 1 14063
+ 14068 17
= 2622 14069
imp 14070 89
all 14071
imp 14072 89
imp 14073 89
imp 14067 14074
imp 14075 89
refl 230
law 14077
subst 7268 230 5 13901 14078
subst 14076 5 230 14079 2181
mp 13916 14061 14080
subst 13900 230 5 13901 14081
mp 13236 2181 14082
intro 14083
mp 13808 13885 14084
intro 14085
dne 14086
intro 14087
intro 14088
gen 14089
gen 14090
mp 13575 13807 14091
intro 14092
intro 14093
mp 13594 2181 2181
intro 14095
intro 14096
mp 13596 2181 14097
intro 14098
dne 14099
mp 13594 14094 14100
intro 14101
mp 13590 2181 2181
intro 14103
intro 14104
mp 13596 2181 14105
intro 14106
dne 14107
mp 13590 14102 14108
intro 14109
mp 13597 14110 2181
mp 13806 2181 14111
intro 14112
gen 14113
mp 13599 13795 14114
intro 14115
dne 14116
mp 13578 2181 14117
intro 14118
gen 14119
mp 13550 13567 14120
intro 14121
dne 14122
mp 13548 2181 14123
intro 14124
gen 14125
mp 13455 13537 14126
intro 14127
dne 14128
intro 14129
imp 191 113
imp 6636 14131
spec 129 198 13736
spec 14132 17 14133
spec 107 1 2181
mp 107 14134 14135
mp 692 14136 2181
mp 592 14130 14137
intro 14138
intro 14139
gen 14140
mp 13479 13536 14141
mp 13458 13466 14142
intro 14143
intro 14144
intro 14145
gen 14146
gen 14147
gen 14148
gen 14149
mp 844 13449 14150
intro 14151
mp 294 2181 2181
intro 14153
intro 14154
mp 296 2181 14155
intro 14156
dne 14157
+ 5 289
= 14159 132
spec 13731 289 2181
* 5 313
+ 17 14162
= 14163 1
subst 4720 132 290 2181 7890
spec 6506 289 7502
subst 14164 290 132 14165 14166
mp 14160 14161 14167
intro 14168
mp 13733 2181 14169
intro 14170
gen 14171
mp 293 14158 14172
intro 14173
dne 14174
intro 14175
gen 14176
gen 14177
gen 14178
gen 14179
mp 811 14152 14180
intro 14181
* 12525 1
* 12016 17
s 14184
= 14183 14185
imp 14186 89
all 14187
imp 14188 89
imp 1605 14189
all 14190
imp 14191 89
all 14192
imp 209 641
imp 557 14194
all 14195
* 6 766
s 14197
* 14198 1
* 10095 17
s 14200
= 14199 14201
imp 14202 89
all 14203
imp 14204 89
imp 692 14205
all 14206
imp 14207 89
all 14208
imp 14209 89
imp 14196 14210
imp 633 14211
spec 709 17 2181
spec 14212 5 14213
mp 747 14214 2181
mp 754 14215 2181
= 424 12016
imp 14217 89
all 14218
imp 14219 89
+ 12021 117
= 5 14221
imp 14222 89
all 14223
imp 14224 89
imp 14225 89
imp 14220 14226
imp 14227 89
imp 878 13236
imp 862 14229
all 14230
all 14231
imp 14232 89
imp 14228 14233
imp 14234 89
imp 14235 89
all 14236
imp 14237 89
* 313 5
s 14239
* 312 230
+ 14241 17
* 14240 14242
+ 230 14243
= 14244 319
imp 14245 89
all 14246
imp 14247 89
imp 14248 89
imp 317 14249
imp 14250 89
* 13608 117
s 14252
* 13607 773
+ 14254 132
* 14253 14255
+ 773 14256
= 14257 775
imp 14258 89
all 14259
imp 14260 89
imp 14261 89
imp 772 14262
imp 14263 89
imp 782 14264
imp 765 14265
all 14266
all 14267
imp 14268 89
imp 14251 14269
imp 14270 89
s 298
* 283 132
+ 14273 5
* 14272 14274
+ 132 14275
spec 14236 14276 2181
= 25 312
imp 14278 89
all 14279
imp 14280 89
imp 126 13876
spec 180 5 2181
spec 14282 283 14283
= 133 312
imp 14285 89
all 14286
imp 14287 89
= 25 132
imp 14289 89
all 14290
imp 14291 89
imp 6711 126
imp 7749 14293
spec 6649 117 6650
spec 14294 283 14295
mp 14292 14296 2181
+ 11576 1
= 14298 312
imp 14299 89
all 14300
imp 14301 89
= 133 11576
imp 14303 89
all 14304
imp 14305 89
= 3859 11599
imp 14307 89
all 14308
imp 14309 89
+ 11599 1
= 14311 5
imp 14312 89
all 14313
imp 14314 89
imp 14315 6711
imp 14310 14316
= 6079 17
imp 14318 89
all 14319
imp 14320 89
imp 113 7757
imp 14321 14322
all 14323
spec 130 117 2181
spec 14324 10064 14325
spec 14317 283 14326
= 117 10064
spec 8436 10064 8437
= 1 11576
spec 56 117 2181
refl 10064
law 14332
subst 14330 10064 117 14331 14333
mp 14328 14329 14334
mp 14306 14327 14335
= 14311 236
imp 14337 89
all 14338
imp 14339 89
imp 6711 14340
imp 4763 14341
= 346 231
imp 14343 89
all 14344
imp 14345 89
+ 11094 1
= 14347 985
imp 14348 89
all 14349
imp 14350 89
imp 113 14351
imp 14346 14352
all 14353
= 14347 153
imp 14355 89
all 14356
imp 14357 89
imp 113 14358
imp 747 14359
all 14360
all 14361
spec 162 51 2181
spec 14362 173 14363
spec 14354 117 14364
spec 14342 117 14365
spec 510 17 2181
mp 4759 14366 14367
spec 97 117 2181
mp 6707 14368 14369
mp 14302 14336 14370
mp 14288 14297 14371
mp 14281 14284 14372
mp 317 2181 14373
* 1 14274
+ 14375 132
* 14376 284
+ 14377 5
= 14276 14378
spec 14246 14376 2181
s 724
* 14381 14242
+ 230 14382
* 1 14242
+ 14384 230
* 14385 313
+ 14386 17
= 14383 14387
* 12016 1
s 14389
* 12015 766
+ 14391 5
* 14390 14392
+ 766 14393
* 1 14392
+ 14395 766
* 14396 12016
+ 14397 5
= 14394 14398
all 14399
* 13608 1
s 14401
* 13607 17
+ 14403 5
* 14402 14404
+ 17 14405
* 1 14404
+ 14407 17
* 14408 13608
+ 14409 5
= 14406 14410
all 14411
all 14412
spec 722 283 2181
spec 14413 132 14414
spec 14400 5 14415
spec 14388 1 14416
mp 14379 14380 14417
intro 14418
mp 14248 14374 14419
intro 14420
mp 14251 2181 14421
* 768 1
= 14423 14256
imp 14424 89
all 14425
imp 14426 89
* 11812 1
= 14428 5
imp 14429 89
all 14430
imp 14431 89
+ 869 5
= 14433 11818
imp 14434 89
all 14435
imp 14436 89
imp 14437 89
imp 11816 14438
imp 14439 89
imp 14432 14440
imp 11825 14441
+ 14391 117
* 14185 14443
= 174 11831
imp 14445 89
all 14446
imp 14447 89
+ 11836 17
= 902 14449
imp 14450 89
all 14451
imp 14452 89
imp 14453 89
imp 14448 14454
imp 14455 89
* 11831 1
= 14457 5
imp 14458 89
all 14459
imp 14460 89
+ 902 5
= 14462 14449
imp 14463 89
all 14464
imp 14465 89
imp 14466 89
imp 14448 14467
imp 14468 89
imp 14461 14469
imp 14456 14470
all 14471
* 10282 1
= 14473 5
imp 14474 89
all 14475
imp 14476 89
+ 2532 5
= 14478 10288
imp 14479 89
all 14480
imp 14481 89
imp 14482 89
imp 10286 14483
imp 14484 89
imp 14477 14485
imp 10295 14486
all 14487
all 14488
= 2622 319
imp 14490 89
all 14491
imp 14492 89
imp 14493 89
imp 317 14494
imp 14495 89
+ 2622 5
= 14497 319
imp 14498 89
all 14499
imp 14500 89
imp 14501 89
imp 317 14502
imp 14503 89
imp 728 14504
imp 14496 14505
all 14506
all 14507
all 14508
spec 742 766 2181
spec 14509 230 14510
spec 14489 5 14511
spec 14472 1 14512
spec 14442 14444 14513
mp 782 14514 2181
= 14423 14253
imp 14516 89
all 14517
imp 14518 89
* 1148 773
s 14520
* 14521 132
s 14522
= 14428 14523
imp 14524 89
all 14525
imp 14526 89
* 14523 5
= 14428 14528
imp 14529 89
all 14530
imp 14531 89
imp 14527 14532
= 14457 17
imp 14534 89
all 14535
imp 14536 89
= 14457 69
imp 14538 89
all 14539
imp 14540 89
imp 14537 14541
all 14542
spec 577 12525 2181
spec 14543 14185 14544
spec 14533 14443 14545
* 6 773
s 14547
* 14548 1
= 14549 14523
imp 14550 89
all 14551
imp 14552 89
imp 5009 14553
spec 14554 5 2181
mp 765 14555 2181
mp 14519 14546 14556
mp 14427 14515 14557
intro 14558
intro 14559
gen 14560
gen 14561
mp 14268 14422 14562
intro 14563
mp 14271 14277 14564
intro 14565
mp 14238 2181 14566
intro 14567
gen 14568
mp 14193 14216 14569
intro 14570
dne 14571
intro 14572
intro 14573
intro 14574
gen 14575
gen 14576
gen 14577
gen 14578
mp 806 14182 14579
intro 14580
mp 317 2181 2181
intro 14582
intro 14583
mp 325 2181 14584
intro 14585
dne 14586
mp 317 2181 14587
mp 323 2181 2181
intro 14589
intro 14590
mp 325 2181 14591
intro 14592
dne 14593
= 6734 14221
imp 14595 89
all 14596
imp 14597 89
= 14389 17
imp 14599 89
all 14600
+ 773 117
+ 13613 132
= 14602 14603
imp 14604 89
all 14605
imp 14606 89
* 8 12016
+ 14608 117
= 6734 14609
spec 14605 8 2181
* 18 13608
+ 14612 132
= 3828 14613
* 5 12016
+ 14615 117
= 1 773
refl 766
law 14618
subst 14617 766 14616 2181 14619
* 17 13608
+ 14621 132
+ 14622 1
= 14623 14613
* 13608 5
= 1 14625
refl 14389
law 14627
subst 14626 14389 17 2181 14628
subst 1665 17 14389 14629 7362
+ 14622 14625
= 14631 1
* 132 230
* 1 14633
* 5 14633
+ 3846 117
+ 14635 14636
+ 5 14637
+ 3744 14638
+ 14634 14639
+ 1 14640
= 1 14613
= 14613 1
+ 14635 3846
+ 5 14644
+ 3744 14645
+ 14634 14646
+ 1 14647
+ 14648 117
* 230 766
* 5 14650
* 17 14650
+ 14652 3851
+ 17 14653
+ 3750 14654
+ 14651 14655
+ 5 14656
+ 14657 132
= 14658 1
+ 14647 117
+ 1 14660
+ 14656 132
+ 5 14662
= 14663 8
= 14662 1
+ 14646 117
+ 14634 14666
+ 14655 132
+ 14651 14668
+ 14651 1
= 14669 14670
= 14668 1
+ 14645 117
+ 3744 14673
+ 14654 132
+ 3750 14675
= 14676 3755
= 14675 1
+ 14644 117
+ 5 14679
+ 14653 132
+ 17 14681
= 14682 25
+ 14653 1
+ 14652 3857
= 14684 14685
* 766 773
* 117 14687
+ 14688 5
+ 14689 1
+ 14688 8
= 14690 14691
all 14692
spec 23 14635 2181
spec 14693 3846 14694
spec 14686 117 14695
refl 14680
law 14697
subst 14683 14679 14637 14696 14698
+ 14654 1
+ 17 14684
= 14700 14701
+ 117 8
= 164 14703
all 14704
spec 23 5 2181
spec 14705 14644 14706
spec 14702 117 14707
subst 14678 14680 14638 14699 14708
refl 14674
law 14710
subst 14677 14673 14638 14709 14711
+ 14655 1
+ 3750 14700
= 14713 14714
spec 3823 14645 3824
spec 14715 117 14716
subst 14672 14674 14639 14712 14717
refl 14667
law 14719
subst 14671 14666 14639 14718 14720
+ 14656 1
+ 14651 14713
= 14722 14723
* 17 14687
+ 14725 5
+ 14726 1
+ 14725 8
= 14727 14728
all 14729
spec 23 14634 2181
spec 14730 14646 14731
spec 14724 117 14732
subst 14665 14667 14640 14721 14733
refl 14661
law 14735
subst 14664 14660 14640 14734 14736
+ 14657 1
+ 5 14722
= 14738 14739
spec 23 1 2181
spec 22 14647 14741
spec 14740 117 14742
subst 14659 14661 14641 14737 14743
= 14613 2730
= 14612 1
+ 14633 230
+ 51 14747
* 13 14748
+ 14650 766
+ 51 14750
* 6554 14751
= 14752 1
+ 14634 3744
+ 1 14754
+ 14755 14645
+ 14651 3750
+ 5 14757
+ 14758 14654
= 14759 1
+ 14754 14645
+ 1 14761
+ 14757 14654
+ 5 14763
= 14764 8
+ 14757 1
+ 14651 3755
= 14766 14767
spec 14730 3744 14731
spec 14768 14645 14769
refl 14762
law 14771
subst 14765 14761 14647 14770 14772
+ 14758 1
+ 5 14766
= 14774 14775
spec 22 14754 14741
spec 14776 14645 14777
subst 14760 14762 14648 14773 14778
* 1 14748
* 5 14748
+ 14780 14781
* 5 14751
* 17 14751
+ 14783 14784
= 14785 1
+ 14755 14781
+ 14758 14784
= 14788 14774
= 14784 1
* 5 51
* 5 14747
+ 14791 14792
* 17 51
* 17 14750
+ 14794 14795
= 14796 1
+ 5 14792
+ 17 14795
= 14799 25
+ 14650 1
* 17 14801
+ 14652 70
= 14802 14803
all 2438
spec 74 5 2181
spec 14805 14633 14806
spec 14804 230 14807
refl 14798
law 14809
subst 14800 14792 14644 14808 14810
+ 1 14795
= 14796 14812
spec 53 5 2181
refl 14793
law 14815
subst 14813 14791 5 14814 14816
subst 14797 14798 14645 14811 14817
* 17 346
+ 14794 70
= 14819 14820
spec 14805 51 14806
spec 14821 14747 14822
subst 14790 14793 14645 14818 14823
refl 14787
law 14825
subst 14789 14781 14645 14824 14826
+ 1 14784
= 14785 14828
= 14783 1
* 1 14747
+ 52 14831
* 5 14750
+ 14791 14833
= 14834 1
+ 1 14831
+ 5 14833
= 14837 8
* 5 14801
+ 14651 59
= 14839 14840
spec 73 14633 2825
spec 14841 230 14842
refl 14836
law 14844
subst 14838 14831 14754 14843 14845
+ 1 14833
= 14834 14847
spec 53 1 2181
refl 14832
law 14850
subst 14848 52 1 14849 14851
subst 14835 14836 14755 14846 14852
* 5 346
+ 14791 59
= 14854 14855
spec 73 51 2825
spec 14856 14747 14857
subst 14830 14832 14755 14853 14858
refl 14782
law 14860
subst 14829 14780 14755 14859 14861
subst 14786 14787 14756 14827 14862
* 6554 1
+ 59 70
= 14864 14865
spec 79 5 2835
spec 14866 14748 14867
subst 14753 14782 14756 14863 14868
subst 14753 14756 14648 14779 14869
* 13 12016
* 6554 13608
= 14872 14864
= 13608 1
+ 14747 51
+ 14750 51
= 14876 1
+ 51 230
+ 14633 14878
+ 14650 346
+ 51 14801
= 14880 14881
+ 14687 8
+ 14687 1
+ 5 14884
= 14883 14885
all 14886
spec 34 14633 2181
spec 14887 51 14888
spec 14882 230 14889
+ 230 51
+ 14633 14891
+ 766 51
+ 14650 14893
= 14894 14801
spec 6196 51 6197
refl 14892
law 14897
subst 14895 14891 14878 14896 14898
+ 14750 1
+ 14650 6079
= 14900 14901
+ 14687 5
+ 14903 1
= 14904 14883
all 14905
spec 23 14633 2181
spec 14906 230 14907
spec 14902 51 14908
subst 14877 14892 14879 14899 14909
subst 14877 14879 14748 14890 14910
s 14747
= 1 14876
+ 14747 0
s 14914
+ 14750 0
s 14916
= 14917 198
add0 14747
law 14919
refl 14915
law 14921
subst 14918 14914 14747 14920 14922
addS 14747 0
law 14924
subst 14877 14915 14912 14923 14925
refl 14875
law 14927
subst 14913 14875 14912 14926 14928
= 13608 198
= 13607 1
+ 51 132
* 14932 230
* 14878 766
= 14934 1
+ 230 14633
spec 6196 14633 6197
+ 11599 14633
* 51 766
+ 14939 14650
+ 1 14650
= 14940 14941
spec 56 230 2181
refl 14938
law 14944
subst 14942 11599 230 14943 14945
* 14878 1
+ 55 1736
= 14947 14948
spec 8693 132 8694
spec 14949 230 14950
subst 14935 14938 14936 14946 14951
subst 14935 14936 14747 14937 14952
= 13607 3789
= 231 1
spec 3861 51 3862
= 1 14891
= 14891 1
+ 230 0
s 14959
= 14960 198
add0 132
law 14962
refl 2738
law 14964
subst 14961 2737 132 14963 14965
addS 132 0
law 14967
subst 14958 2738 228 14966 14968
refl 2725
law 14970
subst 14957 2725 228 14969 14971
subst 14955 2725 14932 14956 14972
refl 12015
law 14974
subst 14954 228 14932 14973 14975
subst 14931 14933 14747 14953 14976
refl 12016
law 14978
subst 14930 12015 14747 14977 14979
subst 14874 14912 14875 14929 14980
subst 14874 14875 14748 14911 14981
refl 14871
law 14983
subst 14873 12016 14748 14982 14984
= 14612 13613
refl 14608
law 14987
subst 14986 8 13 8320 14988
subst 14746 14871 14749 14985 14989
subst 14746 14749 14648 14870 14990
refl 14609
law 14992
subst 14745 14608 14648 14991 14993
subst 14643 14649 14641 14744 14994
subst 14642 14609 14641 14995 14993
+ 14638 14755
+ 3851 132
+ 14652 14998
+ 17 14999
+ 15000 14758
= 15001 1
+ 3744 14637
+ 14634 15003
+ 1 15004
+ 5 15005
+ 3750 14999
+ 14651 15007
+ 5 15008
+ 17 15009
= 15010 1
+ 5 15004
+ 1 15012
+ 17 15008
+ 5 15014
= 15015 8
= 15014 1
+ 5 15003
+ 14634 15018
+ 17 15007
+ 14651 15020
= 15021 14670
+ 17 3755
+ 3750 25
= 15023 15024
+ 5 118
= 14703 15026
all 15027
spec 34 5 2181
spec 15028 3744 15029
spec 15025 14637 15030
refl 15019
law 15032
subst 15022 15018 14639 15031 15033
+ 17 14670
+ 14651 25
= 15035 15036
spec 15028 14634 15029
spec 15037 15003 15038
subst 15017 15019 14640 15034 15039
refl 15013
law 15041
subst 15016 15012 14640 15040 15042
spec 15028 1 15029
spec 32 15004 15044
subst 15011 15013 14641 15043 15045
+ 14637 14755
+ 5 15047
+ 14999 14758
+ 17 15049
= 15050 25
= 15049 1
+ 3744 14636
+ 14634 15053
+ 1 15054
+ 14635 15055
+ 3750 14998
+ 14651 15057
+ 5 15058
+ 14652 15059
= 15060 1
+ 14635 15054
+ 1 15062
+ 14652 15058
+ 5 15064
= 15065 8
= 15064 1
+ 14635 15053
+ 14634 15068
+ 14652 15057
+ 14651 15070
= 15071 14670
+ 14652 3755
+ 14652 1
+ 3750 15074
= 15073 15075
+ 14688 1
+ 5 15077
= 14691 15078
all 15079
spec 34 14635 2181
spec 15080 3744 15081
spec 15076 14636 15082
refl 15069
law 15084
subst 15072 15068 15003 15083 15085
+ 14652 14670
+ 14651 15074
= 15087 15088
spec 15080 14634 15081
spec 15089 15053 15090
subst 15067 15069 15004 15086 15091
refl 15063
law 15093
subst 15066 15062 15004 15092 15094
+ 14652 8
+ 5 15074
= 15096 15097
spec 15080 1 15081
spec 15098 15054 15099
subst 15061 15063 15005 15095 15100
+ 14636 14755
+ 14635 15102
+ 14998 14758
+ 14652 15104
= 15105 15074
= 15104 1
+ 14634 3753
+ 1 15108
+ 3846 15109
+ 14651 3806
+ 5 15111
+ 3851 15112
= 15113 1
+ 3846 15108
+ 1 15115
+ 3851 15111
+ 5 15117
= 15118 8
= 15117 1
+ 3846 3753
+ 14634 15121
+ 3851 3806
+ 14651 15123
= 15124 14670
+ 3851 3755
+ 3750 3857
= 15126 15127
+ 3870 1
+ 5 15129
= 3873 15130
all 15131
spec 34 3846 2181
spec 15132 3744 15133
spec 15128 117 15134
refl 15122
law 15136
subst 15125 15121 15053 15135 15137
+ 3851 14670
+ 14651 3857
= 15139 15140
spec 15132 14634 15133
spec 15141 3753 15142
subst 15120 15122 15054 15138 15143
refl 15116
law 15145
subst 15119 15115 15054 15144 15146
+ 3851 8
+ 5 3857
= 15148 15149
spec 15132 1 15133
spec 15150 15108 15151
subst 15114 15116 15055 15147 15152
+ 117 14755
+ 3846 15154
+ 132 14758
+ 3851 15156
= 15157 3857
= 15156 1
+ 117 14754
+ 1 15160
+ 132 14757
+ 5 15162
= 15163 8
= 15162 1
+ 14634 3766
+ 14651 3768
= 15167 14670
refl 15166
law 15169
subst 15168 3766 3753 3771 15170
+ 132 14670
+ 14651 133
= 15172 15173
+ 230 8
+ 5 3859
= 15175 15176
all 15177
spec 34 117 2181
spec 15178 14634 15179
spec 15174 3744 15180
subst 15165 15166 15108 15171 15181
refl 15161
law 15183
subst 15164 15160 15108 15182 15184
spec 15178 1 15179
spec 3761 14754 15186
subst 15159 15161 15109 15185 15187
refl 15155
law 15189
subst 15158 15154 15109 15188 15190
+ 14998 1
+ 3851 133
= 15192 15193
spec 3875 117 3876
spec 15194 14755 15195
subst 15107 15155 15110 15191 15196
subst 15107 15110 15055 15153 15197
refl 15103
law 15199
subst 15106 15102 15055 15198 15200
+ 14999 1
+ 14652 15192
= 15202 15203
spec 14693 14636 14694
spec 15204 14755 15205
subst 15052 15103 15056 15201 15206
subst 15052 15056 15005 15101 15207
refl 15048
law 15209
subst 15051 15047 15005 15208 15210
+ 15000 1
+ 17 15202
= 15212 15213
spec 14705 14637 14706
spec 15214 14755 15215
subst 15002 15048 15006 15211 15216
subst 15002 15006 14641 15046 15217
+ 14638 14389
+ 15000 14625
= 15220 15212
= 14625 1
* 14748 1
* 14751 5
= 15224 1
* 14747 1
+ 55 15226
* 14750 5
+ 347 15228
= 15229 1
+ 1 15226
+ 5 15228
= 15232 8
= 15228 1
* 14633 1
+ 15235 1736
* 14650 5
+ 15237 1891
= 15238 1
+ 14634 1736
+ 14651 1891
= 15241 14670
refl 15240
law 15243
subst 15242 1736 3744 3792 15244
= 15238 3796
= 15237 1
* 132 3744
* 230 3750
= 15249 1
* 8260 230
* 3846 1
* 5 1736
= 15252 15253
spec 86 1 2181
spec 85 132 15255
spec 15254 230 15256
* 1563 230
* 1733 766
= 15259 3789
= 1736 3744
spec 66 132 2181
spec 15261 1 15262
refl 15258
law 15264
subst 15260 1563 8260 15263 15265
= 1 15259
* 1733 1
* 230 59
= 15268 15269
* 1891 1
* 766 59
= 15271 15272
all 15273
spec 86 132 2181
spec 15274 1 15275
spec 15270 230 15276
subst 15267 15258 15248 15277 15265
subst 15250 15258 15251 15266 15278
subst 15250 15251 14634 15257 15279
* 132 1736
* 230 1891
= 15282 1736
refl 15281
law 15284
subst 15283 1736 3744 3792 15285
* 14650 1
* 230 1893
= 15287 15288
spec 15274 230 15275
spec 15289 1 15290
subst 15247 15281 15248 15286 15291
subst 15247 15248 14634 15280 15292
refl 15236
law 15294
subst 15246 15235 14634 15293 15295
subst 15239 15240 14754 15245 15296
* 14750 1
+ 15287 1893
= 15298 15299
* 14903 1
* 14687 1
+ 15302 59
= 15301 15303
all 15304
spec 80 14633 2181
spec 15305 230 15306
spec 15300 1 15307
subst 15234 15236 14754 15297 15308
refl 15231
law 15310
subst 15233 15226 14754 15309 15311
+ 1 15228
= 15229 15313
refl 15227
law 15315
subst 15314 55 1 8679 15316
subst 15230 15231 14755 15312 15317
* 14751 1
+ 55 15298
= 15319 15320
spec 8693 14747 8694
spec 15321 1 15322
subst 15225 15227 14755 15318 15323
= 14625 64
subst 15325 12016 14748 14982 14628
subst 15222 15223 14755 15324 15326
refl 15219
law 15328
subst 15221 14389 14755 15327 15329
+ 1 14625
= 14631 15331
= 14622 1
= 14622 2730
= 14621 1
= 14621 70
refl 14615
law 15337
subst 15336 12016 14748 14982 15338
subst 15335 14781 14645 14824 15339
refl 14616
law 15341
subst 15334 14615 14645 15340 15342
subst 15333 14673 14638 14709 15343
+ 14616 14389
refl 15345
law 15346
subst 15332 14616 14638 15344 15347
subst 14632 15219 14997 15330 15348
subst 14632 14997 14641 15218 15349
subst 14632 14641 14609 14996 15350
subst 14624 14389 17 14630 15351
subst 14614 14616 766 14620 15352
mp 14610 14611 15353
intro 15354
mp 14607 2181 15355
intro 15356
gen 15357
mp 14601 2181 15358
intro 15359
dne 15360
mp 14598 2181 15361
intro 15362
gen 15363
mp 322 14594 15364
intro 15365
dne 15366
mp 733 14588 15367
intro 15368
intro 15369
intro 15370
gen 15371
gen 15372
gen 15373
gen 15374
gen 15375
mp 743 14581 15376
intro 15377
* 845 1638
+ 117 15379
= 15380 1
* 1 2320
* 17 117
* 1 15383
* 17 2306
* 1 15385
+ 17 15383
+ 5 15387
+ 15386 15388
+ 15384 15389
+ 15382 15390
+ 64 15391
* 5 1638
+ 15393 117
* 15394 228
+ 15395 17
= 1 15396
= 15396 1
+ 15386 15387
+ 15384 15399
+ 15382 15400
+ 64 15401
+ 15402 5
* 5 17
* 5 2349
* 117 132
* 5 15406
* 117 2370
* 5 15408
+ 117 15406
+ 15409 15410
+ 15407 15411
+ 15405 15412
+ 15404 15413
+ 15414 17
= 15415 1
+ 15401 5
+ 64 15417
+ 15413 17
+ 15404 15419
+ 15404 1
= 15420 15421
= 15419 1
+ 15400 5
+ 15382 15424
+ 15412 17
+ 15405 15426
+ 15405 1
= 15427 15428
= 15426 1
+ 15399 5
+ 15384 15431
+ 15411 17
+ 15407 15433
+ 15407 1
= 15434 15435
= 15433 1
+ 15387 5
+ 15386 15438
+ 15410 17
+ 15409 15440
+ 15409 1
= 15441 15442
= 15440 1
+ 5 15383
+ 17 15445
+ 117 25
+ 17 118
= 15447 15448
spec 3762 5 3763
spec 15449 15383 15450
+ 15383 5
+ 17 15452
+ 15406 17
+ 117 15454
= 15455 118
+ 15406 1
+ 1 15406
= 15457 15458
spec 15 15383 2181
spec 15459 5 15460
refl 15453
law 15462
subst 15456 15452 15445 15461 15463
+ 15410 1
+ 117 15457
= 15465 15466
spec 3781 15383 3782
spec 15467 5 15468
subst 15444 15453 15446 15464 15469
subst 15444 15446 15388 15451 15470
refl 15439
law 15472
subst 15443 15438 15388 15471 15473
+ 15411 1
+ 15409 15465
= 15475 15476
* 230 230
* 132 15478
* 17 15479
+ 15480 5
+ 15481 1
+ 15480 8
= 15482 15483
all 15484
spec 23 15386 2181
spec 15485 15387 15486
spec 15477 5 15487
subst 15437 15439 15389 15474 15488
refl 15432
law 15490
subst 15436 15431 15389 15489 15491
+ 15412 1
+ 15407 15475
= 15493 15494
* 17 14633
+ 15496 5
+ 15497 1
+ 15496 8
= 15498 15499
all 15500
spec 23 15384 2181
spec 15501 15399 15502
spec 15495 5 15503
subst 15430 15432 15390 15492 15504
refl 15425
law 15506
subst 15429 15424 15390 15505 15507
+ 15413 1
+ 15405 15493
= 15509 15510
* 117 230
* 17 15512
+ 15513 5
+ 15514 1
+ 15513 8
= 15515 15516
all 15517
spec 23 15382 2181
spec 15518 15400 15519
spec 15511 5 15520
subst 15423 15425 15391 15508 15521
refl 15418
law 15523
subst 15422 15417 15391 15522 15524
+ 15414 1
+ 15404 15509
= 15526 15527
+ 15452 1
+ 15383 8
= 15529 15530
all 15531
spec 23 64 2181
spec 15532 15401 15533
spec 15528 5 15534
subst 15416 15418 15392 15525 15535
= 15396 42
= 15395 1
+ 15384 17
+ 64 15539
* 15540 2727
+ 15407 117
+ 15404 15542
* 15543 14932
= 15544 1
+ 64 15382
+ 15546 15400
+ 15404 15405
+ 15548 1
+ 15404 15428
= 15549 15550
spec 15532 15382 15533
spec 15551 15400 15552
* 64 2727
* 15539 2727
+ 15554 15555
* 15404 14932
* 15542 14932
+ 15557 15558
= 15559 1
+ 15546 15555
+ 15548 15558
= 15562 15549
= 15558 1
+ 15384 15386
+ 15565 15387
+ 15407 15409
+ 15567 1
+ 15407 15442
= 15568 15569
spec 15501 15386 15502
spec 15570 15387 15571
* 15384 2727
* 17 2727
+ 15573 15574
* 15407 14932
* 117 14932
+ 15576 15577
= 15578 1
+ 15565 15574
+ 15567 15577
= 15581 15568
= 15577 1
+ 14794 15383
* 117 51
+ 15585 15406
= 15586 15458
spec 53 17 2181
refl 15584
law 15589
subst 15587 14794 17 15588 15590
* 117 346
+ 15585 566
= 15592 15593
spec 2442 51 2443
spec 15594 117 15595
subst 15583 15584 15387 15591 15596
refl 15580
law 15598
subst 15582 15574 15387 15597 15599
+ 1 15577
= 15578 15601
= 15576 1
* 15384 51
* 15384 117
+ 15604 15605
* 15407 51
* 15407 132
+ 15607 15608
= 15609 1
+ 15384 15605
+ 15407 15608
= 15612 15435
= 15608 1
* 15383 117
* 1 15615
* 15406 132
* 5 15617
= 15618 59
* 15406 1
* 117 1563
= 15620 15621
* 1561 1
* 132 59
= 15623 15624
all 15625
spec 86 17 2181
spec 15626 117 15627
spec 15622 117 15628
refl 15616
law 15630
subst 15619 15615 15385 15629 15631
* 15407 1
* 5 15620
= 15633 15634
spec 85 15383 15255
spec 15635 117 15636
subst 15614 15616 15386 15632 15637
refl 15611
law 15639
subst 15613 15605 15386 15638 15640
+ 1 15608
= 15609 15642
spec 53 15384 2181
refl 15606
law 15645
subst 15643 15604 15384 15644 15646
subst 15610 15611 15565 15641 15647
* 15407 346
+ 15607 15633
= 15649 15650
* 15496 8
* 15496 5
* 15496 1
+ 15653 15654
= 15652 15655
all 15656
spec 74 15384 2181
spec 15657 51 15658
spec 15651 117 15659
subst 15603 15606 15565 15648 15660
refl 15575
law 15662
subst 15602 15573 15565 15661 15663
subst 15579 15580 15566 15600 15664
* 15542 1
+ 15633 566
= 15666 15667
* 15497 1
+ 15654 59
= 15669 15670
all 15671
spec 80 15384 2181
spec 15672 17 15673
spec 15668 2727 15674
subst 15564 15575 15566 15665 15675
subst 15564 15566 15400 15572 15676
refl 15561
law 15678
subst 15563 15555 15400 15677 15679
+ 1 15558
= 15559 15681
= 15557 1
* 64 51
* 64 117
+ 15684 15685
* 15404 51
* 15404 132
+ 15687 15688
= 15689 1
+ 64 15685
+ 15404 15688
= 15692 15421
* 15404 1
* 5 70
= 15694 15695
spec 85 5 15255
spec 15696 117 15697
refl 15691
law 15699
subst 15693 15685 15382 15698 15700
+ 1 15688
= 15689 15702
spec 53 64 2181
refl 15686
law 15705
subst 15703 15684 64 15704 15706
subst 15690 15691 15546 15701 15707
* 15404 346
+ 15687 15694
= 15709 15710
* 15383 8
* 15383 5
* 15383 1
+ 15713 15714
= 15712 15715
all 15716
spec 74 64 2181
spec 15717 51 15718
spec 15711 117 15719
subst 15683 15686 15546 15708 15720
refl 15556
law 15722
subst 15682 15554 15546 15721 15723
subst 15560 15561 15547 15680 15724
* 15543 1
+ 15694 15666
= 15726 15727
* 15452 1
+ 15714 59
= 15729 15730
all 15731
spec 80 64 2181
spec 15732 15539 15733
spec 15728 2727 15734
subst 15545 15556 15547 15725 15735
subst 15545 15547 15402 15553 15736
* 15540 251
* 15543 228
= 15739 15726
refl 15738
law 15741
subst 15740 251 2727 2751 15742
* 1 228
= 15395 15744
= 15394 1
+ 64 15384
+ 15747 17
+ 15404 15407
+ 15749 1
+ 15404 15435
= 15750 15751
spec 15532 15384 15533
spec 15752 17 15753
= 15394 3828
= 15393 1
* 1 15445
* 5 25
+ 15404 59
= 15758 15759
spec 73 5 2825
spec 15760 15383 15761
= 15393 59
= 1638 1
= 1638 42
spec 8261 17 8262
refl 712
law 15767
subst 15765 622 15383 15766 15768
subst 15764 15452 15445 15461 15769
refl 715
law 15771
subst 15763 712 15445 15770 15772
subst 15756 15757 15747 15762 15773
refl 716
law 15775
subst 15755 715 15747 15774 15776
subst 15746 15748 15540 15754 15777
refl 717
law 15779
subst 15745 716 15540 15778 15780
subst 15538 15738 15541 15743 15781
subst 15538 15541 15402 15737 15782
refl 718
law 15784
subst 15537 717 15402 15783 15785
subst 15398 15403 15392 15536 15786
subst 15397 718 15392 15787 15785
+ 15386 15445
+ 15384 15789
+ 15382 15790
+ 64 15791
+ 17 15792
+ 17 15406
+ 15409 15794
+ 15407 15795
+ 15405 15796
+ 15404 15797
+ 117 15798
= 15799 1
+ 17 15791
+ 64 15801
+ 117 15797
+ 15404 15803
= 15804 15421
= 15803 1
+ 17 15790
+ 15382 15807
+ 117 15796
+ 15405 15809
= 15810 15428
= 15809 1
+ 17 15789
+ 15384 15813
+ 117 15795
+ 15407 15815
= 15816 15435
= 15815 1
+ 15386 15446
+ 117 15794
+ 15409 15820
= 15821 15442
refl 15819
law 15823
subst 15822 15446 15388 15451 15824
+ 117 15442
+ 15409 118
= 15826 15827
spec 3762 15386 3763
spec 15828 15445 15829
subst 15818 15819 15389 15825 15830
refl 15814
law 15832
subst 15817 15813 15389 15831 15833
+ 117 15435
+ 15407 118
= 15835 15836
spec 3762 15384 3763
spec 15837 15789 15838
subst 15812 15814 15390 15834 15839
refl 15808
law 15841
subst 15811 15807 15390 15840 15842
+ 117 15428
+ 15405 118
= 15844 15845
spec 3762 15382 3763
spec 15846 15790 15847
subst 15806 15808 15391 15843 15848
refl 15802
law 15850
subst 15805 15801 15391 15849 15851
+ 117 15421
+ 15404 118
= 15853 15854
spec 3762 64 3763
spec 15855 15791 15856
subst 15800 15802 15392 15852 15857
= 15380 118
= 15379 1
+ 1 2429
+ 51 15861
* 15862 15445
* 5 132
+ 5 15864
+ 51 15865
* 15866 15794
= 15867 1
+ 15382 15565
+ 64 15869
+ 15445 15870
+ 15405 15567
+ 15404 15872
+ 15794 15873
= 15874 1
+ 15386 15383
+ 15384 15876
+ 15382 15877
+ 64 15878
+ 5 15879
+ 15409 15406
+ 15407 15881
+ 15405 15882
+ 15404 15883
+ 17 15884
= 15885 1
+ 5 15878
+ 64 15887
+ 17 15883
+ 15404 15889
= 15890 15421
= 15889 1
+ 5 15877
+ 15382 15893
+ 17 15882
+ 15405 15895
= 15896 15428
= 15895 1
+ 5 15876
+ 15384 15899
+ 17 15881
+ 15407 15901
= 15902 15435
+ 17 15442
+ 15409 25
= 15904 15905
spec 15028 15386 15029
spec 15906 15383 15907
refl 15900
law 15909
subst 15903 15899 15789 15908 15910
+ 17 15435
+ 15407 25
= 15912 15913
spec 15028 15384 15029
spec 15914 15876 15915
subst 15898 15900 15790 15911 15916
refl 15894
law 15918
subst 15897 15893 15790 15917 15919
+ 17 15428
+ 15405 25
= 15921 15922
spec 15028 15382 15029
spec 15923 15877 15924
subst 15892 15894 15791 15920 15925
refl 15888
law 15927
subst 15891 15887 15791 15926 15928
+ 17 15421
+ 15404 25
= 15930 15931
spec 15028 64 15029
spec 15932 15878 15933
subst 15886 15888 15792 15929 15934
+ 15383 15870
+ 5 15936
+ 15406 15873
+ 17 15938
= 15939 25
= 15938 1
+ 15383 15869
+ 64 15942
+ 15406 15872
+ 15404 15944
= 15945 15421
= 15944 1
+ 15383 15565
+ 15382 15948
+ 15406 15567
+ 15405 15950
= 15951 15428
= 15950 1
+ 15383 15386
+ 15384 15954
+ 15406 15409
+ 15407 15956
= 15957 15435
spec 15459 15386 15460
refl 15955
law 15960
subst 15958 15954 15876 15959 15961
+ 15406 15435
+ 15407 15457
= 15963 15964
+ 14633 8
+ 14633 1
+ 5 15967
= 15966 15968
all 15969
spec 34 15383 2181
spec 15970 15384 15971
spec 15965 15386 15972
subst 15953 15955 15877 15962 15973
refl 15949
law 15975
subst 15952 15948 15877 15974 15976
+ 15406 15428
+ 15405 15457
= 15978 15979
spec 15970 15382 15971
spec 15980 15565 15981
subst 15947 15949 15878 15977 15982
refl 15943
law 15984
subst 15946 15942 15878 15983 15985
+ 15406 15421
+ 15404 15457
= 15987 15988
spec 15970 64 15971
spec 15989 15869 15990
subst 15941 15943 15879 15986 15991
refl 15937
law 15993
subst 15940 15936 15879 15992 15994
+ 15794 1
+ 17 15457
= 15996 15997
spec 14705 15383 14706
spec 15998 15870 15999
subst 15875 15937 15880 15995 16000
subst 15875 15880 15792 15935 16001
* 51 15445
* 15861 15445
+ 16003 16004
* 51 15794
* 15865 15794
+ 16006 16007
= 16008 1
+ 15445 16004
+ 15794 16007
= 16011 15996
= 16007 1
+ 15382 15386
+ 15747 16014
+ 15405 15409
+ 15749 16016
= 16017 1
+ 15384 16014
+ 64 16019
+ 15407 16016
+ 15404 16021
= 16022 15421
+ 15407 15428
+ 15405 15435
= 16024 16025
+ 15496 1
+ 5 16027
= 15499 16028
all 16029
spec 34 15384 2181
spec 16030 15382 16031
spec 16026 15386 16032
refl 16020
law 16034
subst 16023 16019 15869 16033 16035
spec 15752 16014 15753
subst 16018 16020 15870 16036 16037
* 2429 15445
+ 15757 16039
* 5 15794
* 15864 15794
+ 16041 16042
= 16043 1
+ 15747 16039
+ 15749 16042
= 16046 15750
= 16042 1
* 2429 5
* 2429 15383
+ 16049 16050
* 15864 17
* 15864 15406
+ 16052 16053
= 16054 1
+ 15382 16050
+ 15405 16053
= 16057 15428
= 16053 1
* 117 15383
* 1 16060
* 132 15406
* 5 16062
= 16063 59
= 16062 1
* 622 117
* 1637 132
= 16067 8260
refl 16066
law 16069
subst 16068 622 15383 15766 16070
= 1 16067
* 1637 1
* 132 566
= 16073 16074
all 15270
spec 86 117 2181
spec 16076 17 16077
spec 16075 117 16078
subst 16072 16066 16060 16079 16070
subst 16065 16066 15615 16071 16080
subst 16065 15615 15385 15629 16081
refl 16061
law 16083
subst 16064 16060 15385 16082 16084
* 15864 1
* 5 1563
= 16086 16087
spec 85 117 15255
spec 16088 15383 16089
subst 16059 16061 15386 16085 16090
refl 16056
law 16092
subst 16058 16050 15386 16091 16093
+ 1 16053
= 16054 16095
= 16052 1
* 1 153
* 5 151
= 16099 59
spec 8261 5 8262
refl 16098
law 16102
subst 16100 153 2320 16101 16103
spec 16088 5 16089
subst 16097 16098 15382 16104 16105
refl 16051
law 16107
subst 16096 16049 15382 16106 16108
subst 16055 16056 16014 16094 16109
* 15864 25
+ 16052 16086
= 16111 16112
* 17 230
* 16114 8
* 16114 5
* 16114 1
+ 16116 16117
= 16115 16118
all 16119
spec 74 2429 2181
spec 16120 5 16121
spec 16113 15383 16122
subst 16048 16051 16014 16110 16123
refl 16045
law 16125
subst 16047 16039 16014 16124 16126
+ 1 16042
= 16043 16128
refl 16040
law 16130
subst 16129 15757 15747 15762 16131
subst 16044 16045 16015 16127 16132
* 15865 1
+ 59 16086
= 16134 16135
spec 79 2429 2835
spec 16136 15445 16137
subst 16013 16040 16015 16133 16138
subst 16013 16015 15870 16038 16139
refl 16010
law 16141
subst 16012 16004 15870 16140 16142
+ 1 16007
= 16008 16144
= 16006 1
* 51 15383
+ 347 16147
* 51 15406
+ 11094 16149
= 16150 1
+ 5 16147
+ 17 16149
= 16153 25
spec 56 15383 2181
refl 16152
law 16156
subst 16154 16147 15383 16155 16157
+ 1 16149
= 16150 16159
spec 56 5 2181
refl 16148
law 16162
subst 16160 347 5 16161 16163
subst 16151 16152 15445 16158 16164
* 51 25
+ 11094 55
= 16166 16167
* 51 8
+ 347 55
= 16169 16170
all 16171
spec 74 51 2181
spec 16172 5 16173
spec 16168 15383 16174
subst 16146 16148 15445 16165 16175
refl 16005
law 16177
subst 16145 16003 15445 16176 16178
subst 16009 16010 15871 16143 16179
* 15866 1
+ 55 16134
= 16181 16182
spec 8693 15861 8694
spec 16183 15445 16184
subst 15868 16005 15871 16180 16185
subst 15868 15871 15792 16002 16186
* 15862 712
* 15866 1638
= 16189 16181
refl 16188
law 16191
subst 16190 712 15445 15770 16192
* 1 1638
= 15379 16194
= 845 1
+ 15861 51
+ 15865 51
= 16198 1
+ 51 2429
+ 1 16200
+ 5 346
= 16202 2476
spec 34 1 2181
spec 33 51 16204
spec 16203 2429 16205
+ 2429 51
+ 1 16207
+ 15864 51
+ 5 16209
= 16210 8
+ 15864 1
+ 1 15864
= 16212 16213
spec 15 2429 2181
spec 16214 51 16215
refl 16208
law 16217
subst 16211 16207 16200 16216 16218
+ 15865 1
+ 5 16212
= 16220 16221
spec 22 2429 14741
spec 16222 51 16223
subst 16199 16208 16201 16219 16224
subst 16199 16201 15862 16206 16225
s 15861
= 1 16198
+ 15861 0
s 16229
+ 15865 0
s 16231
= 16232 198
add0 15861
law 16234
refl 16230
law 16236
subst 16233 16229 15861 16235 16237
addS 15861 0
law 16239
subst 16199 16230 16227 16238 16240
refl 16197
law 16242
subst 16228 16197 16227 16241 16243
= 845 198
= 236 1
* 2727 1
* 14932 5
= 16248 1
+ 55 566
+ 347 1561
= 16251 1
+ 1 566
+ 5 1561
= 16254 8
refl 16253
law 16256
subst 16255 566 2429 8263 16257
+ 1 1561
= 16251 16259
refl 16250
law 16261
subst 16260 55 1 8679 16262
subst 16252 16253 15861 16258 16263
* 14932 1
+ 55 1563
= 16265 16266
spec 8693 117 8694
spec 16267 1 16268
subst 16249 16250 15861 16264 16269
= 236 64
refl 256
law 16272
subst 16271 251 2727 2751 16273
subst 16246 16247 15861 16270 16274
refl 711
law 16276
subst 16245 256 15861 16275 16277
subst 16196 16227 16197 16244 16278
subst 16196 16197 15862 16226 16279
refl 713
law 16281
subst 16195 711 15862 16280 16282
subst 15860 16188 15863 16193 16283
subst 15860 15863 15792 16187 16284
refl 714
law 16286
subst 15859 713 15792 16285 16287
subst 15381 15793 15392 15858 16288
subst 15381 15392 718 15788 16289
gen 16290
gen 16291
gen 16292
gen 16293
mp 723 15378 16294
intro 16295
imp 692 14189
all 16297
imp 16298 89
all 16299
imp 16300 89
imp 209 16301
all 16302
spec 16302 1 2181
spec 97 1 2181
mp 97 16304 16305
intro 16306
imp 268 14189
all 16308
imp 16309 89
all 16310
imp 16311 89
imp 224 16312
imp 16302 16313
all 16314
= 7 0
imp 16316 89
all 16317
imp 16318 89
imp 16319 701
all 16320
imp 16321 89
all 16322
imp 16323 89
imp 102 16324
ind 16302
s 7770
* 16327 1
* 284 0
s 16329
= 16328 16330
imp 16331 89
all 16332
imp 16333 89
imp 16319 16334
all 16335
spec 16322 0 2181
spec 186 1 2181
imp 102 191
imp 13487 16339
spec 6557 0 6558
spec 16340 1 16341
mp 16319 16342 2181
mp 102 16343 7183
mp 185 16338 16344
intro 16345
dne 16346
intro 16347
gen 16348
mp 16336 16337 16349
intro 16350
intro 16351
mp 16325 16326 16352
spec 14132 5 14133
mp 107 16354 14135
mp 224 16355 2181
mp 209 2181 16356
* 13608 17
s 16358
= 14199 16359
imp 16360 89
all 16361
imp 16362 89
imp 8079 16363
all 16364
imp 16365 89
all 16366
imp 16367 89
* 653 5
= 16369 14390
imp 16370 89
all 16371
imp 16372 89
imp 16373 89
all 16374
* 768 5
= 16376 14402
imp 16377 89
all 16378
imp 16379 89
imp 16380 89
all 16381
imp 16382 89
imp 1605 16383
imp 6707 16384
imp 13606 16385
imp 1865 16386
imp 7761 13652
imp 557 16388
all 16389
* 864 5
s 14428
= 16391 16392
imp 16393 89
all 16394
imp 16395 89
imp 16396 89
all 16397
imp 16398 89
imp 224 16399
imp 13733 16400
imp 16390 16401
imp 4992 16402
all 16403
= 59 869
imp 16405 89
all 16406
imp 16407 89
imp 637 16408
imp 557 16409
all 16410
* 897 5
* 11290 1
s 16413
= 16412 16414
imp 16415 89
all 16416
imp 16417 89
imp 16418 89
all 16419
imp 16420 89
imp 224 16421
imp 648 16422
imp 16411 16423
imp 5045 16424
all 16425
all 16426
spec 669 117 2181
spec 16427 17 16428
spec 16404 17 16429
spec 16387 5 16430
mp 633 16431 2181
mp 644 16432 2181
mp 6703 16433 6748
mp 919 16434 2181
* 14521 17
s 16436
= 14549 16437
imp 16438 89
all 16439
imp 16440 89
imp 8094 16441
all 16442
imp 16443 89
all 16444
imp 16445 89
= 7 1148
imp 16447 89
all 16448
imp 16449 89
* 13887 1
* 13918 17
s 16452
= 16451 16453
imp 16454 89
all 16455
imp 16456 89
imp 16450 16457
all 16458
imp 16459 89
all 16460
imp 16461 89
* 132 16437
+ 16463 17
* 14521 16464
s 16465
= 14549 16466
imp 16467 89
all 16468
imp 16469 89
imp 8094 16470
all 16471
* 17 14390
+ 16473 1
spec 16460 16474 2181
* 897 1
= 16476 5
imp 16477 89
all 16478
imp 16479 89
s 14625
* 14253 16481
* 117 16481
+ 16483 5
* 13608 16484
s 16485
= 1 16466
* 14521 1
s 16488
* 132 16489
+ 16490 1
* 14521 16491
s 16492
* 14523 16489
= 16493 16494
* 13918 1
s 16496
* 5 16497
+ 16498 1
* 13918 16499
s 16500
* 13918 5
s 16502
* 16503 16497
= 16501 16504
all 16505
spec 680 13608 2181
spec 16506 117 16507
spec 16495 5 16508
refl 16486
law 16510
subst 16487 16486 16482 16509 16511
imp 4221 89
* 14523 16437
= 14549 16514
imp 16515 89
all 16516
imp 16517 89
* 13918 230
s 16519
= 16476 16520
imp 16521 89
all 16522
imp 16523 89
* 16520 5
= 16476 16525
imp 16526 89
all 16527
imp 16528 89
imp 16524 16529
= 14473 17
imp 16531 89
all 16532
imp 16533 89
= 14473 69
imp 16535 89
all 16536
imp 16537 89
imp 16534 16538
all 16539
* 198 766
s 16541
spec 577 16542 2181
spec 16540 14253 16543
spec 16530 16481 16544
= 16451 16520
imp 16546 89
all 16547
imp 16548 89
imp 5009 16549
spec 16550 1 2181
spec 215 1 2181
spec 214 132 16552
spec 579 132 8737
mp 8094 16554 2181
mp 13031 16553 16555
mp 16513 16556 2181
mp 1646 16551 16557
mp 14553 16545 16558
mp 16518 2181 16559
intro 16560
* 13918 117
s 16562
* 16520 16563
= 16451 16564
imp 16565 89
all 16566
imp 16567 89
subst 1479 1 132 2181 2197
* 1148 869
s 16570
* 16571 1
= 16572 5
imp 16573 89
all 16574
imp 16575 89
* 16481 14253
= 1 16514
* 14523 1
* 1 14523
= 16579 16580
spec 66 14253 2181
spec 16581 16481 16582
refl 16482
law 16584
subst 16578 16482 16577 16583 16585
* 11241 1
= 16587 16437
imp 16588 89
all 16589
imp 16590 89
= 16572 16563
imp 16592 89
all 16593
imp 16594 89
* 16563 5
= 16572 16596
imp 16597 89
all 16598
imp 16599 89
imp 16595 16600
* 937 902
s 16602
* 16603 1
= 16604 17
imp 16605 89
all 16606
imp 16607 89
= 16604 69
imp 16609 89
all 16610
imp 16611 89
imp 16608 16612
all 16613
spec 577 11189 2181
spec 16614 16481 16615
spec 16601 14253 16616
* 11189 17
= 16618 16481
spec 16589 17 2181
mp 16619 16620 2181
intro 16621
mp 16591 16617 16622
subst 16576 16577 16482 16586 16623
subst 16568 132 1 16569 16624
mp 16518 2181 16625
intro 16626
mp 16513 16561 16627
intro 16628
dne 16629
subst 16480 16482 16486 16512 16630
intro 16631
gen 16632
mp 16472 16475 16633
intro 16634
mp 16462 2181 16635
intro 16636
gen 16637
mp 16372 2181 16638
intro 16639
dne 16640
mp 16446 2181 16641
intro 16642
gen 16643
mp 16375 16435 16644
intro 16645
dne 16646
mp 16368 2181 16647
intro 16648
gen 16649
mp 16300 16357 16650
intro 16651
dne 16652
intro 16653
intro 16654
gen 16655
mp 16315 16353 16656
mp 16303 16307 16657
intro 16658
intro 16659
gen 16660
gen 16661
mp 710 16296 16662
intro 16663
s 153
* 17 16665
+ 16666 5
* 117 16667
s 16668
= 16669 1
* 5 2293
* 1 16671
+ 2313 15404
+ 16672 16673
+ 51 16674
s 622
* 16676 16665
= 1 16677
= 16677 1
+ 51 15404
* 16680 2913
+ 51 15383
+ 51 2320
* 16682 16683
= 16684 1
+ 16672 15404
+ 2913 16686
* 5 15385
+ 16688 15383
+ 16683 16689
= 16690 1
+ 2313 16686
+ 51 16692
+ 2320 16689
+ 51 16694
= 16695 346
+ 16688 1
+ 2320 16697
+ 16688 2346
= 16698 16699
spec 2354 16672 2355
spec 16700 15404 16701
refl 16693
law 16703
subst 16696 16692 16674 16702 16704
+ 16683 1
= 16706 2347
spec 2478 2313 2479
spec 16707 16686 16708
subst 16691 16693 16675 16705 16709
* 51 2913
* 15404 2913
+ 16711 16712
* 51 16683
* 15383 16683
+ 16714 16715
= 16716 1
+ 2913 16712
+ 16683 16715
= 16719 16706
= 16715 1
+ 15404 16672
+ 15383 1
+ 1 15383
= 16723 16724
spec 15 15404 2181
spec 16725 16672 16726
* 15404 2313
+ 15687 16728
* 15383 51
* 15383 2320
+ 16730 16731
= 16732 1
+ 15404 16728
+ 15383 16731
= 16735 16723
= 16731 1
* 1 2293
* 5 16738
* 5 2306
* 17 16740
= 16741 1
* 64 2293
spec 15696 2293 15697
* 59 2293
* 69 2306
* 1 2306
= 16746 16747
= 70 2313
spec 66 5 2181
spec 16749 1 16750
refl 16745
law 16752
subst 16748 59 64 16751 16753
= 1 16746
* 153 1
* 117 59
= 16756 16757
all 16758
spec 86 5 2181
spec 16759 1 16760
spec 84 2293 16761
subst 16755 16745 16739 16762 16753
subst 16742 16745 16743 16754 16763
subst 16742 16743 16672 16744 16764
* 17 2313
* 5 16766
* 117 2320
* 17 16768
= 16769 70
= 16768 1
* 2313 17
* 2320 1
* 5 566
= 16773 16774
spec 85 17 15255
spec 16775 17 16776
* 70 17
* 153 117
= 16779 2429
refl 16778
law 16781
subst 16780 70 2313 2432 16782
= 1 16779
spec 15626 1 15627
spec 16758 17 16785
subst 16784 16778 16766 16786 16782
subst 16771 16778 16772 16783 16787
subst 16771 16772 16738 16777 16788
refl 16767
law 16790
subst 16770 16766 16738 16789 16791
* 17 566
= 15714 16793
spec 16759 17 16760
spec 16794 2313 16795
subst 16737 16767 16739 16792 16796
subst 16737 16739 16672 16765 16797
refl 16734
law 16799
subst 16736 16728 16672 16798 16800
+ 1 16731
= 16732 16802
spec 53 15404 2181
refl 16729
law 16805
subst 16803 15687 15404 16804 16806
subst 16733 16734 16722 16801 16807
* 15383 346
+ 16730 15714
= 16809 16810
* 15406 8
* 15406 5
+ 16813 15620
= 16812 16814
all 16815
spec 74 15404 2181
spec 16816 51 16817
spec 16811 2313 16818
subst 16721 16729 16722 16808 16819
subst 16721 16722 16686 16727 16820
refl 16718
law 16822
subst 16720 16712 16686 16821 16823
+ 1 16715
= 16716 16825
= 16714 1
* 51 2313
+ 2199 16828
* 51 2320
+ 2199 16830
= 16831 1
+ 51 16828
+ 51 16830
= 16834 346
spec 56 2313 2181
refl 16833
law 16837
subst 16835 16828 2313 16836 16838
+ 1 16830
= 16831 16840
refl 16829
law 16842
subst 16841 2199 51 2234 16843
subst 16832 16833 2913 16839 16844
* 51 346
+ 2199 55
= 16846 16847
spec 16172 51 16173
spec 16848 2313 16849
subst 16827 16829 2913 16845 16850
refl 16713
law 16852
subst 16826 16711 2913 16851 16853
subst 16717 16718 16687 16824 16854
* 16682 1
+ 55 15714
= 16856 16857
spec 8693 15404 8694
spec 16858 2913 16859
subst 16685 16713 16687 16855 16860
subst 16685 16687 16675 16710 16861
* 16680 671
* 16682 16665
= 16864 16856
= 16665 1
s 2313
= 1 2928
= 2928 1
+ 2313 0
s 16870
+ 2320 0
s 16872
= 16873 198
add0 2313
law 16875
refl 16871
law 16877
subst 16874 16870 2313 16876 16878
addS 2313 0
law 16880
subst 16869 16871 16867 16879 16881
refl 2926
law 16883
subst 16868 2926 16867 16882 16884
= 16665 198
refl 671
law 16887
subst 16886 70 2313 2432 16888
subst 16866 16867 2926 16885 16889
subst 16866 2926 2913 2931 16890
refl 16863
law 16892
subst 16865 671 2913 16891 16893
* 1 16665
= 16677 16895
= 16676 1
+ 15404 51
spec 16725 51 16726
s 15404
+ 15383 51
= 1 16901
= 16901 1
+ 15404 0
s 16904
+ 15383 0
s 16906
= 16907 198
add0 15404
law 16909
refl 16905
law 16911
subst 16908 16904 15404 16910 16912
addS 15404 0
law 16914
subst 16903 16905 16900 16913 16915
refl 16898
law 16917
subst 16902 16898 16900 16916 16918
= 16676 198
spec 2430 5 2431
refl 676
law 16922
subst 16920 69 15404 16921 16923
subst 16897 16900 16898 16919 16924
subst 16897 16898 16680 16899 16925
refl 677
law 16927
subst 16896 676 16680 16926 16928
subst 16679 16863 16681 16894 16929
subst 16679 16681 16675 16862 16930
subst 16678 677 16675 16931 16928
+ 16674 51
+ 2320 15383
+ 16688 16934
+ 16935 51
= 16936 1
+ 51 16673
+ 16672 16938
+ 16688 346
+ 51 16697
= 16940 16941
* 17 15408
+ 16943 8
+ 16943 1
+ 5 16945
= 16944 16946
all 16947
spec 34 16672 2181
spec 16948 51 16949
spec 16942 16673 16950
+ 16673 51
+ 16672 16952
+ 16934 51
+ 16688 16954
= 16955 16697
= 16954 1
+ 2313 16680
spec 2348 15404 2356
+ 2313 16898
+ 2320 16901
= 16961 2346
refl 16960
law 16963
subst 16962 16898 16680 16899 16964
+ 16934 1
+ 2320 16723
= 16966 16967
spec 2410 15404 2411
spec 16968 51 16969
subst 16957 16960 16958 16965 16970
subst 16957 16958 16938 16959 16971
refl 16953
law 16973
subst 16956 16952 16938 16972 16974
+ 16935 1
+ 16688 16966
= 16976 16977
+ 16943 5
+ 16979 1
= 16980 16944
all 16981
spec 23 16672 2181
spec 16982 16673 16983
spec 16978 51 16984
subst 16937 16953 16939 16975 16985
subst 16937 16939 16675 16951 16986
s 16674
= 1 16936
+ 16674 0
s 16990
+ 16935 0
s 16992
= 16993 198
add0 16674
law 16995
refl 16991
law 16997
subst 16994 16990 16674 16996 16998
addS 16674 0
law 17000
subst 16937 16991 16988 16999 17001
refl 16933
law 17003
subst 16989 16933 16988 17002 17004
= 16669 198
= 16668 1
* 1 15404
+ 17008 5
+ 1 17009
* 17 17010
* 5 15383
+ 17012 17
+ 5 17013
* 117 17014
= 17015 1
* 17 17009
+ 70 17017
* 117 17013
+ 153 17019
= 17020 1
+ 2313 17017
+ 2320 17019
= 17023 2346
= 17019 1
* 17 17008
+ 17026 69
* 117 17012
+ 17028 622
= 17029 1
+ 16672 69
+ 16688 622
= 17032 16697
refl 17031
law 17034
subst 17033 69 15404 16921 17035
+ 1 622
= 17029 17037
= 17028 1
* 17 15404
* 1 17040
* 5 16060
= 17042 59
= 16060 1
* 15404 17
spec 16794 17 16795
* 69 17
= 16066 2429
refl 17047
law 17049
subst 17048 69 15404 16921 17050
= 1 16066
* 622 1
* 117 70
= 17053 17054
spec 15626 5 15627
spec 17055 17 17056
subst 17052 17047 17040 17057 17050
subst 17044 17047 17045 17051 17058
subst 17044 17045 16671 17046 17059
refl 17041
law 17061
subst 17043 17040 16671 17060 17062
* 2313 15404
spec 16775 15404 16776
* 70 15404
* 153 15383
= 17067 15384
refl 17066
law 17069
subst 17068 70 2313 2432 17070
= 1 17067
spec 16758 15404 16785
subst 17072 17066 17026 17073 17070
subst 17039 17066 17064 17071 17074
subst 17039 17064 17041 17065 17075
subst 17039 17041 16672 17063 17076
refl 17027
law 17078
subst 17038 17026 16672 17077 17079
subst 17030 17031 16686 17036 17080
+ 17012 1
* 117 17082
+ 17028 566
= 17083 17084
spec 2442 17008 2443
spec 17085 5 17086
subst 17025 17027 16686 17081 17087
refl 17022
law 17089
subst 17024 17017 16686 17088 17090
+ 1 17019
= 17020 17092
refl 17018
law 17094
subst 17093 70 2313 2432 17095
subst 17021 17022 16692 17091 17096
spec 2438 17009 2444
subst 17016 17018 16692 17097 17098
subst 17016 16692 16674 16702 17099
= 16668 566
= 16667 1
+ 17009 1
+ 17013 5
= 17104 1
+ 17008 13
+ 17012 8
+ 5 17082
= 17107 17108
* 17 15406
+ 17110 8
+ 17110 1
+ 5 17112
= 17111 17113
all 17114
spec 34 17008 2181
spec 17115 1 17116
spec 17109 5 17117
+ 17008 8
+ 17012 18
= 17120 17082
refl 17119
law 17122
subst 17121 8 13 8320 17123
+ 17013 1
+ 17012 25
= 17125 17126
+ 17110 5
+ 17128 1
= 17129 17111
all 17130
spec 23 17008 2181
spec 17131 5 17132
spec 17127 1 17133
subst 17105 17119 17106 17124 17134
subst 17105 17106 17010 17118 17135
= 16667 13
= 16666 1
* 5 2913
* 17 16683
= 17140 1
+ 5 17008
spec 6506 17008 7502
* 5 2313
+ 14791 17144
* 17 2320
+ 14794 17146
= 17147 1
+ 5 17144
+ 17 17146
= 17150 25
= 17146 1
* 64 17
spec 15696 17 15697
* 59 17
* 69 117
= 17156 2429
refl 17155
law 17158
subst 17157 59 64 16751 17159
= 1 17156
spec 84 17 16761
subst 17161 17155 17144 17162 17159
subst 17152 17155 17153 17160 17163
subst 17152 17153 17008 17154 17164
refl 17149
law 17166
subst 17151 17144 17008 17165 17167
+ 1 17146
= 17147 17169
refl 17145
law 17171
subst 17170 14791 5 14814 17172
subst 17148 17149 17142 17168 17173
spec 14821 2313 14822
subst 17141 17145 17142 17174 17175
subst 17141 17142 17009 17143 17176
= 16666 70
refl 672
law 17179
subst 17178 671 2913 16891 17180
subst 17138 17139 17009 17177 17181
refl 673
law 17183
subst 17137 672 17009 17182 17184
subst 17102 17103 17010 17136 17185
refl 674
law 17187
subst 17101 673 17010 17186 17188
subst 17007 17011 16674 17100 17189
refl 675
law 17191
subst 17006 674 16674 17190 17192
subst 16670 16988 16933 17005 17193
subst 16670 16933 16675 16987 17194
subst 16670 16675 677 16932 17195
gen 17196
gen 17197
gen 17198
mp 681 16664 17199
intro 17200
* 10095 5
* 11189 1
s 17203
= 17202 17204
imp 17205 89
all 17206
imp 17207 89
imp 17208 89
all 17209
imp 17210 89
= 58 230
imp 17212 89
all 17213
spec 13605 198 2181
spec 510 1 2181
mp 510 17215 17216
= 118 132
imp 17218 89
all 17219
imp 17220 89
spec 6553 117 6559
+ 198 5
= 17223 17
spec 690 5 2181
+ 6 17
= 17226 1
+ 51 13
+ 173 5
= 1 17229
= 17229 1
+ 51 17
+ 17232 5
= 17233 1
+ 51 18
= 17235 346
refl 2476
law 17237
subst 17236 8 13 8320 17238
+ 17232 1
+ 51 25
= 17240 17241
spec 2478 5 2479
spec 17242 1 17243
subst 17234 2476 17228 17239 17244
= 17229 13
= 173 1
spec 6506 51 7502
+ 17 51
= 1 17249
= 17249 1
s 6930
s 5916
= 17253 198
refl 17252
law 17255
subst 17254 6930 5 6933 17256
addS 5 0
law 17258
subst 17251 17252 6 17257 17259
refl 2065
law 17261
subst 17250 2065 6 17260 17262
subst 17247 2065 2474 17248 17263
refl 7
law 17265
subst 17246 6 2474 17264 17266
subst 17231 2475 17228 17245 17267
subst 17230 7 17228 17268 17266
+ 346 5
spec 2478 1 2479
spec 2477 5 17271
= 17226 42
= 6 1
spec 15 1 2181
spec 14 51 17275
= 1 2065
= 2065 1
s 4479
= 17252 198
add0 1
law 17281
refl 17279
law 17283
subst 17280 4479 1 17282 17284
addS 1 0
law 17286
subst 17278 17279 198 17285 17287
refl 2208
law 17289
subst 17277 2208 198 17288 17290
subst 17274 2208 346 17276 17291
refl 17223
law 17293
subst 17273 198 346 17292 17294
subst 17227 17270 17228 17272 17295
subst 17227 17228 7 17269 17296
subst 17227 7 17 2181 17297
mp 17224 17225 17298
intro 17299
mp 692 17222 17300
mp 17221 17301 2181
mp 1605 17217 17302
* 10178 5
s 16587
= 17304 17305
imp 17306 89
all 17307
imp 17308 89
imp 17309 89
all 17310
imp 17311 89
* 10095 1
* 10094 10094
* 10094 17314
s 17315
= 17313 17316
imp 17317 89
all 17318
= 346 10094
imp 17320 89
all 17321
imp 17322 89
spec 620 649 2181
= 346 236
imp 17325 89
all 17326
imp 17327 89
imp 557 17328
imp 4763 17329
spec 564 173 2181
spec 17330 230 17331
mp 4759 17332 14367
mp 4992 17333 2181
mp 17323 17324 17334
* 10233 5
s 16572
= 17336 17337
imp 17338 89
all 17339
imp 17340 89
imp 17341 89
all 17342
imp 17343 89
* 228 17
* 228 10177
* 17345 17346
+ 17347 5
* 10178 17348
= 17349 17305
imp 17350 89
all 17351
imp 17352 89
* 251 10094
* 7796 17354
+ 17355 1
spec 17342 17356 2181
* 10095 17356
* 11189 17355
s 17359
= 17358 17360
spec 17351 17355 2181
= 17349 1
* 10095 17355
+ 17364 17313
* 10178 17347
+ 17366 17304
= 17367 1
+ 17364 17316
* 10177 10177
* 10177 17370
s 17371
+ 17366 17372
= 17373 1
* 767 17355
s 17375
+ 17364 17376
* 11811 17347
s 17378
+ 17366 17379
= 17380 1
+ 10095 767
* 17382 17355
s 17383
+ 10178 11811
* 17385 17347
s 17386
* 1 17347
s 17388
= 17387 17389
= 1 11241
= 11241 1
+ 251 173
* 17393 766
s 17394
+ 228 251
* 17396 773
s 17397
= 17398 1
+ 10094 767
s 17400
= 1 17385
+ 10178 1
+ 10177 1
s 17404
= 17403 17405
spec 11 10094 2181
spec 17406 767 17407
refl 17382
law 17409
subst 17402 17382 17401 17408 17410
= 17398 198
* 17396 1
+ 239 256
= 17413 17414
+ 231 5
* 17416 1
* 231 1
+ 17418 59
= 17417 17419
all 17420
spec 80 251 2181
spec 17421 173 17422
spec 17415 766 17423
refl 17395
law 17425
subst 17412 17394 17400 17424 17426
subst 17399 17401 17382 17411 17427
s 6051
= 11241 17429
+ 251 17
s 17431
= 1 17396
addS 251 17
law 17434
refl 17393
law 17436
subst 17433 17393 17432 17435 17437
= 231 198
+ 228 117
= 1 17440
refl 17431
law 17442
subst 17441 17431 132 2181 17443
refl 228
law 17445
subst 17439 132 17431 17444 17446
subst 14955 17432 17393 17438 17447
refl 11189
law 17449
subst 17430 228 17393 17448 17450
subst 17392 17395 17382 17428 17451
subst 17391 11189 17382 17452 17450
refl 17384
law 17454
subst 17390 17382 11189 17453 17455
+ 17364 17375
s 17457
+ 17366 17378
s 17459
= 17460 198
= 1 17386
* 17385 1
* 10178 1
* 11811 1
+ 17464 17465
= 17463 17466
+ 10233 5
* 17468 1
* 10233 1
+ 17470 59
= 17469 17471
all 17472
spec 80 10095 2181
spec 17473 767 17474
spec 17467 17355 17475
refl 17383
law 17477
subst 17462 17383 17457 17476 17478
refl 17458
law 17480
subst 17461 17457 17383 17479 17481
addS 17364 17375
law 17483
subst 17381 17458 17384 17482 17484
subst 17381 17384 17360 17456 17485
+ 17366 198
= 17373 17487
= 1 17378
= 17378 1
* 173 7796
* 766 17354
* 17491 17492
* 773 17346
* 1 17494
= 17495 17371
* 251 17345
= 1 17497
= 17497 1
* 251 7782
* 251 17
* 228 17501
= 17502 239
refl 17500
law 17504
subst 17503 7782 766 2181 17505
+ 17012 2320
+ 15404 17507
+ 5 17508
= 1 17502
= 17502 1
+ 5 15404
* 2727 17512
* 14932 15387
= 17514 1
+ 17512 17507
+ 15387 1
+ 17 16723
= 17517 17518
spec 14705 15404 14706
spec 17519 17507 17520
* 51 17512
* 117 17512
+ 17522 17523
* 51 15387
* 132 15387
+ 17525 17526
= 17527 1
+ 17512 17523
+ 15387 17526
= 17530 17517
= 17526 1
+ 2320 17012
+ 1 2349
= 2351 17534
spec 15 2320 2181
spec 17535 17012 17536
* 117 15404
+ 153 17538
* 132 15383
+ 151 17540
= 17541 1
+ 2320 17538
+ 2349 17540
= 17544 2351
= 17540 1
* 5 622
* 17 1637
= 17548 70
refl 17547
law 17550
subst 17549 622 15383 15766 17551
* 2320 17
* 2349 1
* 17 1563
= 17554 17555
spec 16759 117 16760
spec 17556 17 17557
* 153 17
* 151 117
= 17560 2429
refl 17559
law 17562
subst 17561 153 2320 16101 17563
= 1 17560
* 151 1
* 132 70
= 17566 17567
spec 16076 5 16077
spec 17568 17 17569
subst 17565 17559 17538 17570 17563
subst 17546 17559 17553 17564 17571
subst 17546 17553 17547 17558 17572
subst 17546 17547 17012 17552 17573
refl 17543
law 17575
subst 17545 17538 17012 17574 17576
+ 1 17540
= 17541 17578
refl 17539
law 17580
subst 17579 153 2320 16101 17581
subst 17542 17543 17533 17577 17582
* 132 25
+ 151 1563
= 17584 17585
* 230 8
+ 1733 1736
= 17587 17588
all 17589
spec 74 117 2181
spec 17590 5 17591
spec 17586 15404 17592
subst 17532 17539 17533 17583 17593
subst 17532 17533 17507 17537 17594
refl 17529
law 17596
subst 17531 17523 17507 17595 17597
+ 1 17526
= 17527 17599
= 17525 1
* 51 15404
+ 347 17602
+ 11094 16147
= 17604 1
+ 5 17602
+ 17 16147
= 17607 25
spec 56 15404 2181
refl 17606
law 17610
subst 17608 17602 15404 17609 17611
+ 1 16147
= 17604 17613
refl 17603
law 17615
subst 17614 347 5 16161 17616
subst 17605 17606 17512 17612 17617
spec 16168 15404 16174
subst 17601 17603 17512 17618 17619
refl 17524
law 17621
subst 17600 17522 17512 17620 17622
subst 17528 17529 17516 17598 17623
spec 16267 17512 16268
subst 17515 17524 17516 17624 17625
subst 17515 17516 17509 17521 17626
* 2727 7782
* 14932 17501
= 17629 16265
= 17501 1
* 17232 5
* 2727 17
= 17633 1
+ 347 69
+ 11094 622
= 17636 1
+ 5 69
+ 17 622
= 17639 25
refl 17638
law 17641
subst 17640 69 15404 16921 17642
= 17636 17037
refl 17635
law 17645
subst 17644 347 5 16161 17646
subst 17637 17638 17512 17643 17647
= 16247 16250
spec 8693 17 8694
spec 17649 5 17650
subst 17634 17635 17512 17648 17651
= 17501 2313
= 251 1
spec 6124 51 6125
= 1 2724
= 2724 1
= 2736 198
refl 17253
law 17659
subst 17658 5916 17 5918 17660
addS 17 0
law 17662
subst 17657 17253 173 17661 17663
refl 17249
law 17665
subst 17656 17249 173 17664 17666
subst 17654 17249 17232 17655 17667
refl 7782
law 17669
subst 17653 173 17232 17668 17670
subst 17631 17632 17512 17652 17671
refl 17628
law 17673
subst 17630 7782 17512 17672 17674
* 1 17501
= 17502 17676
subst 17677 251 2727 2751 17505
subst 17511 17628 17513 17675 17678
subst 17511 17513 17509 17627 17679
subst 17510 17500 17509 17680 17505
+ 5 2320
* 17232 17682
+ 17 2349
* 2727 17684
= 17685 1
+ 15404 17012
+ 17682 17687
+ 15383 17110
+ 17684 17689
= 17690 1
+ 2320 17687
+ 5 17692
+ 2349 17689
+ 17 17694
= 17695 25
= 17694 1
+ 15404 17533
+ 2349 17110
+ 15383 17699
= 17700 16723
refl 17698
law 17702
subst 17701 17533 17507 17537 17703
+ 2349 16723
+ 15383 2351
= 17705 17706
+ 15512 8
+ 15512 1
+ 5 17709
= 17708 17710
all 17711
spec 34 2320 2181
spec 17712 15404 17713
spec 17707 17012 17714
subst 17697 17698 17508 17704 17715
refl 17693
law 17717
subst 17696 17692 17508 17716 17718
+ 17684 1
+ 17 2351
= 17720 17721
spec 14705 2320 14706
spec 17722 17687 17723
subst 17691 17693 17509 17719 17724
* 51 17682
* 17 17682
+ 17726 17727
* 51 17684
* 117 17684
+ 17729 17730
= 17731 1
+ 17682 17727
+ 17684 17730
= 17734 17720
= 17730 1
+ 69 17146
* 117 2349
+ 622 17738
= 17739 1
+ 15404 17146
+ 15383 17738
= 17742 16723
= 17738 1
* 15404 117
spec 16794 117 16795
* 622 132
= 17747 8260
refl 17156
law 17749
subst 17748 69 15404 16921 17750
= 1 17747
spec 17055 117 17056
subst 17752 17156 17146 17753 17750
subst 17744 17156 17745 17751 17754
subst 17744 17745 17012 17746 17755
refl 17741
law 17757
subst 17743 17146 17012 17756 17758
+ 1 17738
= 17739 17760
refl 17737
law 17762
subst 17761 69 15404 16921 17763
subst 17740 17741 17687 17759 17764
* 117 25
+ 622 566
= 17766 17767
spec 2442 5 2443
spec 17768 2320 17769
subst 17736 17737 17687 17765 17770
refl 17733
law 17772
subst 17735 17727 17687 17771 17773
+ 1 17730
= 17731 17775
= 17729 1
+ 347 16830
* 51 2349
+ 11094 17779
= 17780 1
+ 5 16830
+ 17 17779
= 17783 25
spec 56 2320 2181
refl 17782
law 17786
subst 17784 16830 2320 17785 17787
+ 1 17779
= 17780 17789
refl 17778
law 17791
subst 17790 347 5 16161 17792
subst 17781 17782 17682 17788 17793
spec 16168 2320 16174
subst 17777 17778 17682 17794 17795
refl 17728
law 17797
subst 17776 17726 17682 17796 17798
subst 17732 17733 17688 17774 17799
spec 17649 17682 17650
subst 17686 17728 17688 17800 17801
subst 17686 17688 17509 17725 17802
* 17232 7796
* 2727 17345
= 17805 16247
= 17345 1
* 2727 5
* 14932 17
= 17809 1
+ 347 153
+ 11094 151
= 17812 1
+ 5 153
+ 17 151
= 17815 25
refl 17814
law 17817
subst 17816 153 2320 16101 17818
+ 1 151
= 17812 17820
refl 17811
law 17822
subst 17821 347 5 16161 17823
subst 17813 17814 17682 17819 17824
spec 16267 5 16268
subst 17810 17811 17682 17825 17826
= 17345 2313
refl 7796
law 17829
subst 17828 251 2727 2751 17830
subst 17807 17808 17682 17827 17831
refl 17804
law 17833
subst 17806 7796 17682 17832 17834
* 1 17345
= 17497 17836
refl 17491
law 17838
subst 17837 173 17232 17668 17839
subst 17499 17804 17683 17835 17840
subst 17499 17683 17509 17803 17841
subst 17499 17509 17500 17681 17842
subst 17499 17500 10094 17506 17843
subst 17498 17491 10094 17844 17839
* 10177 1
= 17846 17371
= 1 17494
= 17494 1
* 766 251
* 17850 10094
* 773 228
* 17852 10177
* 1 10177
= 17853 17854
= 3718 6051
spec 66 766 2181
spec 17856 251 17857
refl 17851
law 17859
subst 17855 17850 10094 17858 17860
= 1 17853
* 17852 1
* 773 239
= 17863 17864
* 5079 1
* 869 59
= 17866 17867
all 17868
spec 86 766 2181
spec 17869 251 17870
spec 17865 10094 17871
subst 17862 17851 17492 17872 17860
subst 17849 17851 17314 17861 17873
refl 17492
law 17875
subst 17848 17492 17314 17874 17876
refl 17315
law 17878
subst 17847 17314 17492 17877 17879
subst 17496 10094 17491 17845 17880
* 17345 1
* 11811 17882
* 17497 3718
= 17883 17884
* 11830 59
* 236 5081
= 17886 17887
all 17888
* 9900 59
* 985 70
= 17890 17891
all 17892
all 17893
spec 628 173 2181
spec 17894 766 17895
spec 17889 7796 17896
spec 17885 17354 17897
subst 17490 17493 17315 17881 17898
refl 17375
law 17900
subst 17489 17375 17315 17899 17901
refl 17369
law 17903
subst 17488 17315 17375 17902 17904
subst 17374 17377 17360 17486 17905
+ 17366 1
= 17367 17907
refl 17365
law 17909
subst 17908 17313 17316 2181 17910
subst 17368 17369 17360 17906 17911
+ 17347 1
* 10178 17913
+ 17366 17464
= 17914 17915
* 10233 8
+ 17336 17470
= 17917 17918
all 17919
spec 74 10095 2181
spec 17920 17355 17921
spec 17916 1 17922
subst 17363 17365 17360 17912 17923
mp 17361 17362 17924
intro 17925
mp 17353 17357 17926
intro 17927
mp 17344 2181 17928
intro 17929
gen 17930
mp 17319 17335 17931
intro 17932
dne 17933
mp 17312 2181 17934
intro 17935
gen 17936
mp 17214 17303 17937
intro 17938
dne 17939
mp 17211 2181 17940
intro 17941
gen 17942
mp 223 2181 17943
intro 17944
dne 17945
intro 17946
intro 17947
intro 17948
intro 17949
gen 17950
gen 17951
gen 17952
gen 17953
mp 670 17201 17954
intro 17955
* 1637 69
= 17957 1
* 117 83
* 117 69
* 132 17960
= 17961 1
* 117 15695
* 151 153
= 1 17964
spec 17568 70 17569
refl 624
law 17967
subst 17965 624 17963 17966 17968
= 17961 1563
= 17960 1
* 17 153
= 1 17972
= 17972 1
= 17972 70
refl 15695
law 17976
subst 17975 70 2313 2432 17977
subst 17974 17144 17008 17165 17978
subst 17973 15695 17008 17979 17977
* 17 64
= 17538 1
* 1 69
= 17547 59
refl 17983
law 17985
subst 17984 69 15404 16921 17986
* 2313 5
spec 16775 5 16776
* 70 5
= 17559 2313
refl 17990
law 17992
subst 17991 70 2313 2432 17993
= 1 17559
spec 16758 5 16785
subst 17995 17990 17981 17996 17993
subst 17982 17990 17988 17994 17997
subst 17982 17988 17983 17989 17998
subst 17982 17983 17008 17987 17999
= 17960 566
refl 83
law 18002
subst 18001 59 64 16751 18003
subst 17971 17981 17008 18000 18004
subst 17971 17008 15695 17980 18005
refl 17959
law 18007
subst 17970 83 15695 18006 18008
subst 17962 17963 624 17969 18009
spec 16075 59 16078
subst 17958 17959 624 18010 18011
gen 18012
gen 18013
gen 18014
gen 18015
mp 629 17956 18016
intro 18017
* 17 2293
s 18019
= 7785 18020
imp 18021 89
all 18022
imp 18023 89
s 59
* 6 18025
= 18026 615
spec 18022 18025 2181
s 64
* 198 18029
* 1 2080
s 18031
= 18030 18032
* 6 5
s 18034
* 12293 18035
= 18036 1
+ 2080 18031
+ 2080 18038
+ 2080 18039
+ 1 18040
+ 1 18041
+ 1 18042
+ 51 18043
+ 51 18044
* 198 198
* 198 18046
s 18047
* 6 6
* 6 18049
s 18050
= 1 18051
= 18051 1
+ 18044 51
+ 613 614
+ 613 18055
+ 613 18056
+ 5 18057
+ 5 18058
+ 5 18059
+ 51 18060
+ 18061 51
= 18062 1
+ 18043 51
+ 51 18064
+ 18060 51
+ 51 18066
= 18067 346
= 18066 1
+ 51 18042
+ 1 18070
spec 16203 18042 16205
+ 18042 51
+ 1 18073
+ 18059 51
+ 5 18075
= 18076 8
= 18075 1
+ 51 18041
+ 1 18079
spec 16203 18041 16205
+ 18041 51
+ 1 18082
+ 18058 51
+ 5 18084
= 18085 8
= 18084 1
+ 51 18040
+ 1 18088
spec 16203 18040 16205
+ 18040 51
+ 1 18091
+ 18057 51
+ 5 18093
= 18094 8
= 18093 1
+ 51 18039
+ 2080 18097
spec 2918 18039 2924
+ 18039 51
+ 2080 18100
+ 18056 51
+ 613 18102
= 18103 2916
= 18102 1
+ 51 18038
+ 2080 18106
spec 2918 18038 2924
+ 18038 51
+ 2080 18109
+ 18055 51
+ 613 18111
= 18112 2916
= 18111 1
+ 51 18031
+ 2080 18115
spec 2918 18031 2924
+ 18031 51
+ 2080 18118
+ 614 51
+ 613 18120
= 18121 2916
+ 614 1
+ 1 614
= 18123 18124
spec 15 18031 2181
spec 18125 51 18126
refl 18119
law 18128
subst 18122 18118 18115 18127 18129
+ 18055 1
+ 613 18123
= 18131 18132
spec 2795 18031 2796
spec 18133 51 18134
subst 18114 18119 18116 18130 18135
subst 18114 18116 18106 18117 18136
refl 18110
law 18138
subst 18113 18109 18106 18137 18139
+ 18056 1
+ 613 18131
= 18141 18142
spec 2795 18038 2796
spec 18143 51 18144
subst 18105 18110 18107 18140 18145
subst 18105 18107 18097 18108 18146
refl 18101
law 18148
subst 18104 18100 18097 18147 18149
+ 18057 1
+ 613 18141
= 18151 18152
spec 2795 18039 2796
spec 18153 51 18154
subst 18096 18101 18098 18150 18155
subst 18096 18098 18088 18099 18156
refl 18092
law 18158
subst 18095 18091 18088 18157 18159
+ 18058 1
+ 5 18151
= 18161 18162
spec 22 18040 14741
spec 18163 51 18164
subst 18087 18092 18089 18160 18165
subst 18087 18089 18079 18090 18166
refl 18083
law 18168
subst 18086 18082 18079 18167 18169
+ 18059 1
+ 5 18161
= 18171 18172
spec 22 18041 14741
spec 18173 51 18174
subst 18078 18083 18080 18170 18175
subst 18078 18080 18070 18081 18176
refl 18074
law 18178
subst 18077 18073 18070 18177 18179
+ 18060 1
+ 5 18171
= 18181 18182
spec 22 18042 14741
spec 18183 51 18184
subst 18069 18074 18071 18180 18185
subst 18069 18071 18044 18072 18186
refl 18065
law 18188
subst 18068 18064 18044 18187 18189
+ 18061 1
+ 51 18181
= 18191 18192
spec 2478 18043 2479
spec 18193 51 18194
subst 18063 18065 18045 18190 18195
s 18044
= 1 18062
+ 18044 0
s 18199
+ 18061 0
s 18201
= 18202 198
add0 18044
law 18204
refl 18200
law 18206
subst 18203 18199 18044 18205 18207
addS 18044 0
law 18209
subst 18063 18200 18197 18208 18210
refl 18054
law 18212
subst 18198 18054 18197 18211 18213
= 18051 198
= 18050 1
+ 1 2080
+ 1 18217
+ 51 18218
* 346 18219
+ 5 613
+ 5 18221
+ 51 18222
* 2474 18223
= 18224 1
+ 1 18039
+ 18219 18226
+ 5 18056
+ 18223 18228
= 18229 1
+ 18218 18226
+ 51 18231
+ 18222 18228
+ 51 18233
= 18234 346
= 18233 1
+ 18217 18226
+ 1 18237
+ 18221 18228
+ 5 18239
= 18240 8
= 18239 1
+ 2080 18226
+ 1 18243
+ 613 18228
+ 5 18245
= 18246 8
+ 613 8
+ 5 2916
= 18248 18249
spec 2922 1 2923
spec 18250 18039 18251
refl 18244
law 18253
subst 18247 18243 18041 18252 18254
+ 18221 1
= 18256 18249
spec 22 2080 14741
spec 18257 18226 18258
subst 18242 18244 18042 18255 18259
refl 18238
law 18261
subst 18241 18237 18042 18260 18262
+ 18222 1
+ 5 18256
= 18264 18265
spec 22 18217 14741
spec 18266 18226 18267
subst 18236 18238 18043 18263 18268
refl 18232
law 18270
subst 18235 18231 18043 18269 18271
+ 18223 1
+ 51 18264
= 18273 18274
spec 2478 18218 2479
spec 18275 18226 18276
subst 18230 18232 18044 18272 18277
* 51 18219
* 1 18219
+ 18279 18280
* 51 18223
* 5 18223
+ 18282 18283
= 18284 1
+ 18219 18280
+ 18223 18283
= 18287 18273
= 18283 1
* 1 18218
+ 52 18290
* 5 18222
+ 14791 18292
= 18293 1
+ 1 18290
+ 5 18292
= 18296 8
= 18292 1
* 1 18217
+ 2080 18299
* 5 18221
+ 613 18301
= 18302 2916
spec 2824 2080 2826
refl 18300
law 18305
subst 18303 18299 18038 18304 18306
spec 2824 18217 2826
subst 18298 18300 18039 18307 18308
refl 18295
law 18310
subst 18297 18290 18039 18309 18311
+ 1 18292
= 18293 18313
refl 18291
law 18315
subst 18314 52 1 14849 18316
subst 18294 18295 18226 18312 18317
spec 14856 18218 14857
subst 18289 18291 18226 18318 18319
refl 18286
law 18321
subst 18288 18280 18226 18320 18322
+ 1 18283
= 18284 18324
= 18282 1
* 51 18218
+ 2199 18327
* 51 18222
+ 2199 18329
= 18330 1
+ 51 18327
+ 51 18329
= 18333 346
= 18329 1
* 51 18217
+ 55 18336
* 51 18221
+ 347 18338
= 18339 1
+ 1 18336
+ 5 18338
= 18342 8
= 18338 1
* 51 2080
+ 55 18345
* 51 613
+ 347 18347
= 18348 1
+ 1 18345
+ 5 18347
= 18351 8
spec 56 2080 2181
refl 18350
law 18354
subst 18352 18345 2080 18353 18355
+ 1 18347
= 18348 18357
refl 18346
law 18359
subst 18358 55 1 8679 18360
subst 18349 18350 18217 18356 18361
spec 16172 1 16173
spec 16171 2080 18363
subst 18344 18346 18217 18362 18364
refl 18341
law 18366
subst 18343 18336 18217 18365 18367
+ 1 18338
= 18339 18369
refl 18337
law 18371
subst 18370 55 1 8679 18372
subst 18340 18341 18218 18368 18373
spec 16171 18217 18363
subst 18335 18337 18218 18374 18375
refl 18332
law 18377
subst 18334 18327 18218 18376 18378
+ 1 18329
= 18330 18380
refl 18328
law 18382
subst 18381 2199 51 2234 18383
subst 18331 18332 18219 18379 18384
spec 16848 18218 16849
subst 18326 18328 18219 18385 18386
refl 18281
law 18388
subst 18325 18279 18219 18387 18389
subst 18285 18286 18227 18323 18390
spec 8693 1 8694
spec 8692 18219 18392
subst 18225 18281 18227 18391 18393
subst 18225 18227 18044 18278 18394
* 346 18046
* 2474 18049
= 18397 8690
= 18049 1
* 346 346
* 2474 2474
= 18401 1
+ 346 18217
spec 2477 18217 17271
* 1 346
+ 16846 18405
* 51 2474
* 5 2474
+ 18407 18408
= 18409 1
+ 346 18405
+ 2474 18408
= 18412 2475
= 18408 1
+ 52 2080
+ 14791 613
+ 1 613
= 18416 18417
refl 18415
law 18419
subst 18418 52 1 14849 18420
spec 14856 1 14857
subst 18414 18415 18217 18421 18422
refl 18411
law 18424
subst 18413 18405 18217 18423 18425
+ 1 18408
= 18409 18427
= 18407 1
+ 2199 347
= 18430 1
+ 51 55
+ 51 347
= 18433 346
refl 18432
law 18435
subst 18434 55 1 8679 18436
= 18430 8683
refl 16847
law 18439
subst 18438 2199 51 2234 18440
subst 18431 18432 346 18437 18441
spec 16848 1 16849
subst 18429 16847 346 18442 18443
refl 18406
law 18445
subst 18428 16846 346 18444 18446
subst 18410 18411 18403 18426 18447
spec 8692 346 18392
subst 18402 18406 18403 18448 18449
subst 18402 18403 18219 18404 18450
* 346 198
* 2474 6
= 18453 8690
refl 18452
law 18455
subst 18454 198 346 17292 18456
* 1 6
= 18049 18458
refl 18046
law 18460
subst 18459 198 346 17292 18461
subst 18399 18452 18400 18457 18462
subst 18399 18400 18219 18451 18463
refl 18396
law 18465
subst 18398 18046 18219 18464 18466
* 1 18049
= 18050 18468
refl 18047
law 18470
subst 18469 198 346 17292 18471
subst 18216 18396 18220 18467 18472
subst 18216 18220 18044 18395 18473
refl 18048
law 18475
subst 18215 18047 18044 18474 18476
subst 18053 18197 18054 18214 18477
subst 18053 18054 18045 18196 18478
subst 18052 18048 18045 18479 18476
+ 51 346
+ 51 18217
* 18481 18482
+ 51 2474
+ 51 18221
* 18484 18485
= 18486 1
+ 1 18226
+ 51 18488
+ 18482 18489
+ 5 18228
+ 51 18491
+ 18485 18492
= 18493 1
+ 18217 18489
+ 51 18495
+ 18221 18492
+ 51 18497
= 18498 346
= 18497 1
+ 2080 18489
+ 1 18501
+ 613 18492
+ 5 18503
= 18504 8
= 18503 1
+ 2080 18488
+ 51 18507
+ 613 18491
+ 51 18509
= 18510 346
= 18509 1
spec 18250 18226 18251
subst 18512 18244 18042 18255 18513
refl 18508
law 18515
subst 18511 18507 18042 18514 18516
spec 2918 18488 2924
subst 18506 18508 18070 18517 18518
refl 18502
law 18520
subst 18505 18501 18070 18519 18521
spec 18257 18489 18258
subst 18500 18502 18071 18522 18523
subst 18500 18071 18044 18072 18524
refl 18496
law 18526
subst 18499 18495 18044 18525 18527
+ 18485 1
+ 51 18256
= 18529 18530
spec 2478 18217 2479
spec 18531 18489 18532
subst 18494 18496 18045 18528 18533
* 51 18482
* 346 18482
+ 18535 18536
* 51 18485
* 2474 18485
+ 18538 18539
= 18540 1
+ 18482 18536
+ 18485 18539
= 18543 18529
= 18539 1
+ 1 18038
+ 18482 18546
+ 5 18055
+ 18485 18548
= 18549 1
+ 18217 18546
+ 51 18551
+ 18221 18548
+ 51 18553
= 18554 346
= 18553 1
+ 2080 18546
+ 1 18557
+ 613 18548
+ 5 18559
= 18560 8
spec 18250 18038 18251
refl 18558
law 18563
subst 18561 18557 18226 18562 18564
spec 18257 18546 18258
subst 18556 18558 18488 18565 18566
refl 18552
law 18568
subst 18555 18551 18488 18567 18569
spec 18531 18546 18532
subst 18550 18552 18489 18570 18571
* 1 18482
+ 18535 18573
* 5 18485
+ 18538 18575
= 18576 1
+ 18482 18573
+ 18485 18575
= 18579 18529
= 18575 1
+ 52 18299
+ 14791 18301
= 18583 1
+ 1 18299
+ 5 18301
= 18586 8
refl 18585
law 18588
subst 18587 18299 18038 18304 18589
+ 1 18301
= 18583 18591
refl 18582
law 18593
subst 18592 52 1 14849 18594
subst 18584 18585 18546 18590 18595
spec 14856 18217 14857
subst 18581 18582 18546 18596 18597
refl 18578
law 18599
subst 18580 18573 18546 18598 18600
+ 1 18575
= 18576 18602
= 18538 1
+ 2199 18336
+ 2199 18338
= 18606 1
+ 51 18336
+ 51 18338
= 18609 346
refl 18608
law 18611
subst 18610 18336 18217 18365 18612
= 18606 18369
refl 18605
law 18615
subst 18614 2199 51 2234 18616
subst 18607 18608 18482 18613 18617
spec 16848 18217 16849
subst 18604 18605 18482 18618 18619
refl 18574
law 18621
subst 18603 18535 18482 18620 18622
subst 18577 18578 18547 18601 18623
spec 8692 18482 18392
subst 18545 18574 18547 18624 18625
subst 18545 18547 18489 18572 18626
refl 18542
law 18628
subst 18544 18536 18489 18627 18629
+ 1 18539
= 18540 18631
refl 18537
law 18633
subst 18632 18535 18482 18620 18634
subst 18541 18542 18490 18630 18635
* 18484 1
+ 55 8690
= 18637 18638
spec 8693 346 8694
spec 18639 18482 18640
subst 18487 18537 18490 18636 18641
subst 18487 18490 18045 18534 18642
* 198 1
s 18644
* 18481 18645
* 18484 18035
= 18647 18637
= 18035 1
+ 18217 51
+ 18221 51
= 18651 1
+ 51 2080
+ 1 18653
spec 16203 2080 16205
+ 1 2086
+ 5 2299
= 18657 8
= 2916 18417
spec 15 2080 2181
spec 18659 51 18660
refl 18656
law 18662
subst 18658 2086 18653 18661 18663
spec 18257 51 18258
subst 18652 18656 18654 18664 18665
subst 18652 18654 18482 18655 18666
s 18217
= 1 18651
+ 18217 0
s 18670
+ 18221 0
s 18672
= 18673 198
add0 18217
law 18675
refl 18671
law 18677
subst 18674 18670 18217 18676 18678
addS 18217 0
law 18680
subst 18652 18671 18668 18679 18681
refl 18650
law 18683
subst 18669 18650 18668 18682 18684
= 18035 198
= 18034 1
* 346 1
* 2474 5
= 18689 1
+ 55 2080
+ 347 613
= 18692 18417
refl 18691
law 18694
subst 18693 55 1 8679 18695
spec 8692 1 18392
subst 18690 18691 18217 18696 18697
= 18034 64
refl 18644
law 18700
subst 18699 198 346 17292 18701
subst 18687 18688 18217 18698 18702
refl 18645
law 18704
subst 18686 18644 18217 18703 18705
subst 18649 18668 18650 18685 18706
subst 18649 18650 18482 18667 18707
refl 18646
law 18709
subst 18648 18645 18482 18708 18710
* 1 18035
= 18036 18712
s 198
= 12293 1
+ 346 51
+ 2474 51
= 18717 1
+ 51 2208
+ 51 2065
= 18720 346
refl 18719
law 18722
subst 18721 2208 346 17276 18723
spec 2477 51 17271
subst 18718 18719 18481 18724 18725
s 346
= 1 18717
+ 346 0
s 18729
+ 2474 0
s 18731
= 18732 198
add0 346
law 18734
refl 18730
law 18736
subst 18733 18729 346 18735 18737
addS 346 0
law 18739
subst 18718 18730 18727 18738 18740
refl 18716
law 18742
subst 18728 18716 18727 18741 18743
= 12293 198
refl 18714
law 18746
subst 18745 198 346 17292 18747
subst 18715 18727 18716 18744 18748
subst 18715 18716 18481 18726 18749
* 18714 18645
refl 18751
law 18752
subst 18713 18714 18481 18750 18753
subst 18037 18646 18483 18711 18754
subst 18037 18483 18045 18643 18755
subst 18037 18045 18048 18480 18756
subst 18033 198 5 8059 18757
mp 18027 18028 18758
intro 18759
mp 18024 2181 18760
intro 18761
gen 18762
mp 201 8052 18763
intro 18764
dne 18765
intro 18766
gen 18767
mp 621 18018 18768
intro 18769
spec 203 1 2181
mp 197 18771 7325
intro 18772
gen 18773
mp 612 18770 18774
intro 18775
= 8 251
imp 18777 89
all 18778
imp 18779 89
imp 18780 596
imp 557 18781
all 18782
imp 18783 600
imp 18784 89
imp 18785 89
imp 557 18786
imp 18787 89
imp 18788 89
all 18789
imp 18790 89
imp 608 18791
all 18792
imp 1524 596
imp 557 18794
all 18795
imp 18796 205
imp 18797 89
imp 18798 89
imp 557 18799
imp 18800 89
imp 18801 89
all 18802
imp 18803 89
ind 608
= 59 173
imp 18806 89
all 18807
imp 18808 89
imp 1524 18809
imp 557 18810
all 18811
imp 107 89
imp 18812 18813
imp 18814 89
imp 18815 89
imp 510 18816
imp 18817 89
spec 18802 198 2181
mp 510 2181 17216
= 346 0
imp 18821 89
all 18822
imp 18823 89
spec 186 0 2181
spec 4772 1 4773
spec 4771 0 18826
mp 557 18827 2181
mp 1524 18828 2181
mp 18824 18825 18829
intro 18830
dne 18831
intro 18832
intro 18833
gen 18834
mp 18812 2181 18835
mp 107 18836 14135
intro 18837
mp 18815 18820 18838
intro 18839
mp 18818 18819 18840
intro 18841
mp 18804 18805 18842
= 8 228
imp 18844 89
all 18845
imp 18846 89
imp 18847 596
imp 557 18848
all 18849
imp 815 89
imp 18850 18851
imp 18852 89
imp 18853 89
imp 557 18854
imp 18855 89
imp 18856 89
all 18857
imp 18858 89
* 5 173
= 346 18860
imp 18861 89
all 18862
imp 18863 89
* 17 251
= 59 18865
imp 18866 89
all 18867
imp 18868 89
imp 18780 18869
imp 557 18870
all 18871
= 118 18860
imp 18873 89
all 18874
imp 18875 89
imp 18876 89
imp 18872 18877
imp 18878 89
imp 18879 89
imp 18864 18880
imp 18881 89
spec 18857 18458 2181
spec 564 1 2181
spec 563 6 18884
mp 557 18885 2181
spec 510 5 2181
mp 7345 18886 18887
mp 18864 2181 18888
= 1 173
imp 18890 89
= 70 153
imp 18892 89
all 18893
imp 18894 89
imp 1950 18895
spec 577 1 2181
spec 576 5 18897
spec 18896 173 18898
imp 637 685
imp 557 18900
spec 18901 1 2181
mp 557 18902 2181
spec 579 17 8737
spec 214 173 16552
mp 18780 18905 2181
mp 18891 18906 2181
mp 268 18904 18907
mp 592 18903 18908
mp 596 18899 18909
mp 18869 2181 18910
intro 18911
= 64 18860
spec 18867 5 2181
= 2313 18865
subst 1479 1 173 2181 2197
* 1 251
= 256 18917
spec 66 173 2181
spec 18918 5 18919
subst 18915 173 1 18916 18920
mp 18913 18914 18921
intro 18922
mp 18869 2181 18923
intro 18924
mp 18891 18912 18925
intro 18926
dne 18927
intro 18928
intro 18929
gen 18930
mp 18872 2181 18931
= 8 18860
imp 18933 89
all 18934
imp 18935 89
spec 7171 1 7172
spec 6648 18458 18937
mp 126 18938 2181
spec 587 1 2181
spec 586 6 18940
mp 7345 18941 18887
mp 18936 18939 18942
mp 18876 18932 18943
intro 18944
mp 18879 18889 18945
intro 18946
mp 18882 18883 18947
intro 18948
intro 18949
mp 126 2181 2181
intro 18951
intro 18952
mp 601 2181 18953
intro 18954
dne 18955
mp 126 18950 18956
intro 18957
mp 599 2181 2181
intro 18959
intro 18960
mp 601 2181 18961
intro 18962
dne 18963
mp 599 18958 18964
intro 18965
mp 602 2181 2181
intro 18967
intro 18968
mp 604 2181 18969
intro 18970
dne 18971
mp 602 18966 18972
intro 18973
mp 604 2181 13431
intro 18975
dne 18976
mp 557 18974 18977
intro 18978
mp 605 18979 2181
mp 18859 2181 18980
intro 18981
gen 18982
mp 607 2181 18983
intro 18984
dne 18985
intro 18986
gen 18987
mp 18793 18843 18988
gen 18989
mp 610 18776 18990
intro 18991
+ 14794 1
= 18993 69
imp 18994 89
all 18995
imp 18996 89
= 25 14794
imp 18998 89
all 18999
imp 19000 89
= 118 15585
imp 19002 89
all 19003
imp 19004 89
+ 15585 1
= 19006 5
imp 19007 89
all 19008
imp 19009 89
imp 19010 126
imp 19005 19011
spec 6649 14791 6650
spec 19012 59 19013
= 5 14791
imp 1653 126
spec 115 5 2181
spec 19016 14791 19017
= 1 14794
refl 14791
law 19020
subst 19019 14791 5 14814 19021
mp 19015 19018 19022
mp 19001 19014 19023
= 19006 153
imp 19025 89
all 19026
imp 19027 89
imp 557 19028
imp 6703 19029
= 152 1561
imp 19031 89
all 19032
imp 19033 89
imp 113 19034
imp 6707 19035
all 19036
= 7457 153
imp 19038 89
all 19039
imp 19040 89
imp 113 19041
imp 7753 19042
all 19043
all 19044
spec 162 5 2181
spec 19045 5 19046
spec 19037 51 19047
spec 19030 1 19048
mp 13462 19049 13464
mp 557 19050 2181
mp 18997 19024 19051
intro 19052
gen 19053
gen 19054
mp 588 18992 19055
intro 19056
+ 17249 1
= 19058 2065
imp 19059 89
all 19060
imp 19061 89
= 3779 18
imp 19063 89
all 19064
imp 19065 89
imp 19066 6646
all 19067
spec 171 5 2181
spec 19068 1 19069
spec 169 51 19070
= 174 2065
imp 19072 89
all 19073
imp 19074 89
= 19058 173
imp 19076 89
all 19077
imp 19078 89
+ 2724 1
= 19080 251
imp 19081 89
all 19082
imp 19083 89
= 19080 5
imp 19085 89
all 19086
imp 19087 89
imp 6492 19088
imp 19084 19089
+ 2725 1
= 19091 17
imp 19092 89
all 19093
imp 19094 89
= 19091 5
imp 19096 89
all 19097
imp 19098 89
imp 113 19099
imp 19095 19100
all 19101
spec 130 2065 2181
spec 19102 6 19103
spec 19090 2208 19104
= 2065 6
imp 17251 19088
spec 115 2065 2181
spec 19107 6 19108
refl 6
law 19110
subst 18890 6 2474 17264 19111
subst 17251 2474 6 19112 17248
mp 19106 19109 19113
mp 19079 19105 19114
= 7 2065
imp 19116 89
all 19117
imp 19118 89
imp 191 6492
imp 7769 19120
spec 6501 198 6502
spec 19121 2208 19122
mp 178 19123 2181
= 198 2208
imp 17274 191
spec 115 198 2181
spec 19126 2208 19127
subst 17277 2208 346 17276 17290
subst 17274 346 2208 19129 17292
mp 19125 19128 19130
mp 19119 19124 19131
mp 19075 19115 19132
mp 19062 19071 19133
intro 19134
gen 19135
gen 19136
mp 581 19057 19137
intro 19138
= 1563 622
imp 19140 89
all 19141
imp 19142 89
* 117 64
= 19144 69
spec 19141 64 2181
* 132 15404
= 19147 1
* 566 5
* 1561 17
= 19150 2313
refl 19149
law 19152
subst 19151 566 17 2181 19153
= 1 19150
spec 16076 1 16077
spec 15625 5 19156
subst 19155 19149 19144 19157 19153
subst 19148 19149 69 19154 19158
mp 19145 19146 19159
intro 19160
mp 19143 2181 19161
intro 19162
gen 19163
mp 569 2181 19164
intro 19165
dne 19166
intro 19167
gen 19168
gen 19169
gen 19170
mp 578 19139 19171
intro 19172
+ 2199 1
= 19174 69
imp 19175 89
all 19176
imp 19177 89
= 346 2199
imp 19179 89
all 19180
imp 19181 89
= 19174 5
imp 19183 89
all 19184
imp 19185 89
imp 19186 557
imp 19182 19187
spec 4772 2199 4773
spec 19188 59 19189
= 51 2199
= 51 1
imp 19192 557
spec 115 51 2181
spec 19193 2199 19194
= 1 2199
refl 2199
law 19197
subst 19196 2199 51 2234 19198
mp 19191 19195 19199
mp 19182 19190 19200
= 19174 153
imp 19202 89
all 19203
imp 19204 89
imp 557 19205
imp 747 19206
= 14347 1561
imp 19208 89
all 19209
imp 19210 89
imp 113 19211
imp 633 19212
all 19213
spec 14362 5 14363
spec 19214 51 19215
spec 19207 1 19216
mp 553 19217 2181
mp 557 19218 2181
mp 19178 19201 19219
intro 19220
intro 19221
gen 19222
gen 19223
mp 565 19173 19224
intro 19225
imp 306 89
all 19227
+ 724 5
= 19229 17
imp 19230 89
all 19231
imp 19232 89
imp 19233 89
imp 330 19234
imp 19235 89
imp 19236 89
all 19237
imp 19238 89
* 198 5
spec 537 19240 2181
spec 19239 17 19241
imp 338 89
all 19243
imp 19244 89
spec 19243 1 2181
= 19229 230
imp 19247 89
all 19248
imp 19249 89
imp 19250 89
imp 330 19251
imp 19252 89
imp 19253 338
* 650 1
+ 19255 5
= 19256 766
imp 19257 89
all 19258
imp 19259 89
imp 19260 89
imp 13146 19261
imp 19262 89
imp 19263 13502
all 19264
= 299 773
imp 19266 89
all 19267
imp 19268 89
imp 19269 89
imp 288 19270
imp 19271 89
= 773 290
imp 19273 89
all 19274
imp 19275 89
imp 19276 89
imp 288 19277
imp 19278 89
imp 19272 19279
all 19280
all 19281
spec 542 117 2181
spec 19282 17 19283
spec 19265 5 19284
spec 19254 1 19285
mp 306 19286 2181
mp 297 19246 19287
intro 19288
mp 19245 2181 19289
intro 19290
gen 19291
mp 19228 19242 19292
intro 19293
dne 19294
gen 19295
gen 19296
gen 19297
mp 549 19226 19298
intro 19299
mp 288 2181 2181
intro 19301
intro 19302
mp 305 2181 19303
intro 19304
dne 19305
mp 288 2181 19306
mp 303 2181 2181
intro 19308
intro 19309
mp 305 2181 19310
intro 19311
dne 19312
spec 321 1 2181
+ 14239 17
= 19315 42
= 724 318
spec 66 284 2181
spec 19317 1 19318
refl 299
law 19320
subst 19316 298 289 19319 19321
= 1 19315
subst 19323 299 132 2181 19321
subst 5291 299 290 19322 19324
mp 291 19314 19325
intro 19326
mp 323 2181 19327
intro 19328
gen 19329
mp 302 19313 19330
intro 19331
dne 19332
mp 294 19307 19333
intro 19334
intro 19335
gen 19336
gen 19337
gen 19338
gen 19339
mp 543 19300 19340
intro 19341
= 269 173
imp 19343 89
all 19344
imp 19345 89
imp 19346 89
imp 268 19347
imp 19348 89
imp 19349 89
all 19350
imp 19351 89
imp 536 19352
all 19353
= 8064 0
imp 19355 89
all 19356
imp 19357 89
imp 19358 89
imp 8063 19359
imp 19360 89
imp 19361 89
all 19362
imp 19363 89
ind 536
+ 58 0
= 19366 0
imp 19367 89
all 19368
imp 19369 89
imp 19370 89
imp 510 19371
imp 19372 89
spec 19362 0 2181
* 198 0
+ 19375 0
= 19376 0
spec 19368 0 2181
* 6 0
+ 19379 0
= 19380 1
mul0 198
law 19382
add0 19375
law 19384
subst 19381 19375 0 19383 19385
mp 19377 19378 19386
intro 19387
mp 19370 18820 19388
intro 19389
mp 19373 19374 19390
intro 19391
mp 19364 19365 19392
+ 239 5
= 19394 251
imp 19395 89
all 19396
imp 19397 89
imp 19398 89
imp 8079 19399
imp 19400 89
imp 19401 89
all 19402
imp 19403 89
mp 530 2181 2181
intro 19405
intro 19406
mp 532 2181 19407
intro 19408
dne 19409
+ 17418 5
= 19411 228
imp 19412 89
all 19413
imp 19414 89
imp 19415 89
imp 8094 19416
imp 19417 89
imp 19418 89
all 19419
imp 19420 89
= 6 251
imp 19422 89
+ 10365 1
= 19424 228
imp 19425 89
all 19426
imp 19427 89
+ 239 173
= 19429 251
imp 19430 89
all 19431
imp 19432 89
imp 19433 89
imp 19428 19434
imp 19435 89
spec 19419 6 2181
imp 17247 89
= 380 5
imp 19439 89
all 19440
imp 19441 89
imp 19438 19442
imp 6492 19443
spec 215 6 2181
spec 19444 251 19445
mp 13470 19446 2181
mp 19423 19447 2181
mp 19428 2181 19448
+ 256 6
= 19450 173
spec 19431 1 2181
+ 236 173
= 19453 1
s 269
+ 236 17
s 19456
= 19457 198
refl 19455
law 19459
subst 19458 269 17 2181 19460
addS 256 5
law 19462
subst 19454 19455 173 19461 19463
mp 19451 19452 19464
intro 19465
mp 19433 19449 19466
intro 19467
mp 19436 19437 19468
intro 19469
mp 19421 2181 19470
intro 19471
+ 239 0
= 19473 251
imp 19474 89
all 19475
imp 19476 89
imp 19477 89
imp 4763 19478
imp 19479 89
spec 19419 0 2181
spec 510 117 2181
mp 4763 2181 19482
* 251 198
+ 19484 0
= 19485 173
spec 19475 198 2181
* 228 6
+ 19488 0
= 19489 1
+ 256 251
+ 236 228
= 19492 1
+ 64 1
+ 64 173
= 19494 19495
subst 18890 6 251 2181 19111
subst 2728 251 6 19497 2753
+ 58 6
refl 19499
law 19500
subst 19496 6 251 19498 19501
subst 19493 19450 173 19464 19502
mulS 251 1
law 19504
add0 19484
law 19506
subst 19490 19484 19491 19505 19507
subst 19490 19491 173 19503 19508
mp 19486 19487 19509
intro 19510
mp 19477 19483 19511
intro 19512
mp 19480 19481 19513
intro 19514
mp 19421 2181 19515
intro 19516
mp 19423 19472 19517
intro 19518
dne 19519
mp 19421 2181 19520
intro 19521
gen 19522
mp 529 19410 19523
intro 19524
dne 19525
intro 19526
mp 268 2181 2181
intro 19528
intro 19529
mp 532 2181 19530
intro 19531
dne 19532
mp 268 19527 19533
mp 19404 2181 19534
intro 19535
gen 19536
mp 535 2181 19537
intro 19538
dne 19539
intro 19540
gen 19541
mp 19354 19393 19542
gen 19543
mp 538 19342 19544
intro 19545
s 362
s 19547
= 19548 354
imp 19549 89
all 19550
imp 19551 89
imp 19552 89
imp 352 19553
imp 19554 89
= 19548 371
imp 19556 89
all 19557
imp 19558 89
imp 19559 89
imp 369 19560
imp 19561 89
= 19548 319
imp 19563 89
all 19564
imp 19565 89
imp 19566 89
imp 317 19567
imp 19568 89
= 19548 392
imp 19570 89
all 19571
imp 19572 89
imp 19573 89
imp 390 19574
imp 19575 89
= 19548 410
imp 19577 89
all 19578
imp 19579 89
imp 19580 89
imp 408 19581
imp 19582 89
imp 19576 19583
imp 19569 19584
imp 457 19585
all 19586
all 19587
all 19588
imp 19562 89
imp 19589 19590
imp 19591 89
imp 19592 89
imp 19562 19593
imp 19594 89
imp 19595 89
imp 19555 19596
imp 19597 89
imp 19598 89
all 19599
imp 19600 89
spec 524 19548 2181
s 2199
= 346 19603
imp 19604 89
all 19605
imp 19606 89
* 1 19603
+ 19608 0
= 19548 19609
imp 19610 89
all 19611
imp 19612 89
imp 19613 89
imp 19607 19614
imp 19615 89
* 362 51
s 19617
= 363 19618
imp 19619 89
all 19620
imp 19621 89
* 1 19618
+ 19623 51
= 19548 19624
imp 19625 89
all 19626
imp 19627 89
imp 19628 89
imp 19622 19629
imp 19630 89
* 251 51
s 19632
= 174 19633
imp 19634 89
all 19635
imp 19636 89
* 1 19633
+ 19638 17
= 19548 19639
imp 19640 89
all 19641
imp 19642 89
imp 19643 89
imp 19637 19644
imp 19645 89
* 379 51
s 19647
= 7 19648
imp 19649 89
all 19650
imp 19651 89
* 1 19648
+ 19653 5
= 19548 19654
imp 19655 89
all 19656
imp 19657 89
imp 19658 89
imp 19652 19659
imp 19660 89
* 402 51
s 19662
= 401 19663
imp 19664 89
all 19665
imp 19666 89
* 1 19663
+ 19668 18
= 19548 19669
imp 19670 89
all 19671
imp 19672 89
imp 19673 89
imp 19667 19674
imp 19675 89
imp 19661 19676
imp 19646 19677
imp 457 19678
all 19679
all 19680
all 19681
imp 19631 89
imp 19682 19683
imp 19684 89
imp 19685 89
imp 19631 19686
imp 19687 89
imp 19688 89
imp 19616 19689
imp 19690 89
spec 19599 51 2181
= 4455 19603
spec 19605 51 2181
= 1 19603
= 19603 1
= 19603 198
refl 19603
law 19698
subst 19697 2199 51 2234 19699
subst 19696 362 4455 4472 19700
subst 19695 19603 4455 19701 19699
mp 19693 19694 19702
intro 19703
mp 19607 2181 19704
* 362 19603
+ 19706 0
= 19548 19707
spec 19611 362 2181
= 19548 1
+ 51 4455
+ 51 19711
= 1 19707
= 19707 1
+ 19712 0
add0 19712
law 19716
= 19707 4479
= 19706 1
* 4455 4455
= 19720 1
+ 4455 4455
+ 4455 1
= 19723 18481
spec 2478 51 2479
spec 19724 4455 19725
* 51 4455
+ 19727 19727
= 19728 1
+ 4455 19727
= 19730 19723
= 19727 1
+ 2199 2199
= 19733 1
+ 51 2199
= 19735 346
refl 19735
law 19737
subst 19736 2199 51 2234 19738
+ 1 2199
= 19733 19740
refl 19733
law 19742
subst 19741 2199 51 2234 19743
subst 19734 19735 4455 19739 19744
spec 16848 51 16849
subst 19732 19733 4455 19745 19746
refl 19730
law 19748
subst 19731 19727 4455 19747 19749
+ 1 19727
= 19728 19751
refl 19728
law 19753
subst 19752 19727 4455 19747 19754
subst 19729 19730 19722 19750 19755
spec 8689 4455 8695
subst 19721 19728 19722 19756 19757
subst 19721 19722 19712 19726 19758
* 4455 19603
= 19760 8670
refl 19760
law 19762
subst 19761 19603 4455 19701 19763
= 19706 19608
refl 19706
law 19766
subst 19765 362 4455 4472 19767
subst 19719 19760 19720 19764 19768
subst 19719 19720 19712 19759 19769
refl 19707
law 19771
subst 19718 19706 19712 19770 19772
subst 19714 19715 19712 19717 19773
subst 19713 19707 19712 19774 19772
+ 19711 51
= 19776 1
+ 4455 51
+ 51 19778
= 19779 346
spec 19724 51 19725
refl 19779
law 19782
subst 19780 19778 19711 19781 19783
+ 19711 1
+ 51 19723
= 19785 19786
spec 2478 4455 2479
spec 19787 51 19788
subst 19777 19779 19712 19784 19789
s 19711
= 1 19776
+ 19711 0
s 19793
= 19794 198
add0 19711
law 19796
refl 19794
law 19798
subst 19795 19793 19711 19797 19799
addS 19711 0
law 19801
subst 19777 19794 19791 19800 19802
refl 19776
law 19804
subst 19792 19776 19791 19803 19805
= 19548 198
= 19547 1
s 4455
= 1 19778
= 19778 1
s 4476
= 19812 198
refl 19812
law 19814
subst 19813 4476 4455 4478 19815
addS 4455 0
law 19817
subst 19811 19812 19809 19816 19818
refl 19778
law 19820
subst 19810 19778 19809 19819 19821
= 19547 198
refl 19547
law 19824
subst 19823 362 4455 4472 19825
subst 19808 19809 19778 19822 19826
subst 19808 19778 19711 19781 19827
refl 19548
law 19829
subst 19807 19547 19711 19828 19830
subst 19710 19791 19776 19806 19831
subst 19710 19776 19712 19790 19832
subst 19710 19712 19707 19775 19833
mp 19708 19709 19834
intro 19835
mp 19613 19705 19836
intro 19837
mp 19616 2181 19838
+ 362 51
= 19840 19618
spec 19620 51 2181
= 19840 1
= 1 19618
= 19618 1
= 19618 198
= 19617 1
* 4455 51
= 19848 1
spec 8689 51 8695
subst 19849 19733 4455 19745 19850
= 19617 52
refl 19617
law 19853
subst 19852 362 4455 4472 19854
subst 19847 19848 4455 19851 19855
refl 19618
law 19857
subst 19846 19617 4455 19856 19858
subst 19845 19809 19778 19822 19859
subst 19845 19778 19711 19781 19860
subst 19844 19618 19711 19861 19858
= 19840 2208
refl 19840
law 19864
subst 19863 362 4455 4472 19865
subst 19843 19778 19711 19781 19866
subst 19843 19711 19618 19862 19867
mp 19841 19842 19868
intro 19869
mp 19622 2181 19870
* 51 19618
+ 19872 51
= 19548 19873
spec 19626 51 2181
= 1 19873
= 19873 1
= 19873 2208
= 19872 1
* 51 19711
= 19880 1
+ 2199 19727
= 19882 1
+ 51 19727
= 19884 346
refl 19884
law 19886
subst 19885 19727 4455 19747 19887
= 19882 19751
refl 19882
law 19890
subst 19889 2199 51 2234 19891
subst 19883 19884 19711 19888 19892
spec 16848 4455 16849
subst 19881 19882 19711 19893 19894
= 19872 55
refl 19872
law 19897
subst 19896 19618 19711 19861 19898
subst 19879 19880 19711 19895 19899
refl 19873
law 19901
subst 19878 19872 19711 19900 19902
subst 19877 19776 19712 19790 19903
subst 19876 19873 19712 19904 19902
subst 19710 19712 19873 19905 19833
mp 19874 19875 19906
intro 19907
mp 19628 19871 19908
intro 19909
mp 19631 2181 19910
= 380 251
imp 19912 89
all 19913
imp 19914 89
spec 186 173 2181
= 10172 51
imp 19917 89
all 19918
imp 19919 89
imp 557 10351
imp 19920 19921
spec 10364 51 10366
spec 19922 173 19923
mp 457 19924 2181
mp 4759 19925 14367
mp 19915 19916 19926
intro 19927
dne 19928
intro 19929
intro 19930
intro 19931
gen 19932
gen 19933
gen 19934
mp 19682 2181 19935
mp 19631 19936 19910
intro 19937
mp 19685 19911 19938
intro 19939
mp 19688 19839 19940
intro 19941
mp 19691 19692 19942
intro 19943
mp 19601 19602 19944
intro 19945
mp 526 19546 19946
intro 19947
gen 7351
mp 511 19948 19949
intro 19950
imp 384 19585
all 19952
all 19953
all 19954
imp 19555 89
imp 19955 19956
imp 19957 89
imp 19958 89
imp 19562 19959
imp 19960 89
imp 19961 89
imp 19555 19962
imp 19963 89
imp 19964 89
all 19965
imp 19966 89
spec 504 19548 2181
imp 384 19678
all 19969
all 19970
all 19971
imp 19616 89
imp 19972 19973
imp 19974 89
imp 19975 89
imp 19631 19976
imp 19977 89
imp 19978 89
imp 19616 19979
imp 19980 89
spec 19965 51 2181
= 2 251
imp 19983 89
all 19984
imp 19985 89
= 10172 0
imp 19987 89
all 19988
imp 19989 89
imp 102 10351
imp 19990 19991
spec 10364 0 10366
spec 19992 173 19993
mp 384 19994 2181
spec 102 173 2181
mp 19986 19995 19996
mp 19915 19916 19997
intro 19998
dne 19999
intro 20000
intro 20001
intro 20002
gen 20003
gen 20004
gen 20005
mp 19972 2181 20006
mp 19616 20007 19838
intro 20008
mp 19975 19911 20009
intro 20010
mp 19978 19839 20011
intro 20012
mp 19981 19982 20013
intro 20014
mp 19967 19968 20015
intro 20016
mp 506 19951 20017
intro 20018
= 5 51
= 17 51
= 229 11110
imp 20022 89
all 20023
imp 20024 89
+ 11115 132
= 117 20026
imp 20027 89
all 20028
imp 20029 89
imp 20030 89
imp 20025 20031
imp 20032 89
imp 11683 6827
imp 20033 20034
= 174 10080
imp 20036 89
all 20037
imp 20038 89
+ 10085 17
= 132 20040
imp 20041 89
all 20042
imp 20043 89
imp 20044 89
imp 20039 20045
imp 20046 89
= 7 10080
imp 20048 89
all 20049
imp 20050 89
+ 10085 5
= 132 20052
imp 20053 89
all 20054
imp 20055 89
imp 20056 89
imp 20051 20057
imp 20058 89
imp 20059 109
imp 20047 20060
all 20061
= 766 331
imp 20063 89
all 20064
imp 20065 89
imp 20066 89
imp 330 20067
imp 20068 89
imp 20069 109
imp 11534 20070
all 20071
all 20072
all 20073
spec 344 5 2181
spec 20074 1 20075
spec 342 51 20076
spec 20062 17 20077
spec 20035 51 20078
mp 473 20079 2181
mp 378 20080 2181
intro 20081
mp 473 2181 2181
intro 20083
intro 20084
mp 475 2181 20085
intro 20086
dne 20087
mp 473 20082 20088
intro 20089
mp 461 2181 2181
intro 20091
intro 20092
mp 475 2181 20093
intro 20094
dne 20095
mp 461 20090 20096
intro 20097
mp 476 2181 2181
intro 20099
intro 20100
mp 478 2181 20101
intro 20102
dne 20103
mp 476 20098 20104
intro 20105
mp 478 2181 10816
intro 20107
dne 20108
mp 378 20106 20109
intro 20110
mp 479 2181 2181
intro 20112
intro 20113
mp 481 2181 20114
intro 20115
dne 20116
mp 479 20111 20117
intro 20118
mp 481 2181 10832
intro 20120
dne 20121
mp 361 20119 20122
intro 20123
mp 482 20124 2181
mp 20021 2181 20125
intro 20126
gen 20127
mp 484 2181 20128
intro 20129
dne 20130
mp 20020 2181 20131
intro 20132
gen 20133
mp 487 2181 20134
intro 20135
dne 20136
intro 20137
gen 20138
mp 491 20019 20139
intro 20140
= 229 11095
imp 20142 89
all 20143
imp 20144 89
+ 11100 132
= 117 20146
imp 20147 89
all 20148
imp 20149 89
imp 20150 89
imp 20145 20151
imp 20152 89
imp 11625 6827
imp 20153 20154
= 174 10065
imp 20156 89
all 20157
imp 20158 89
+ 10070 17
= 132 20160
imp 20161 89
all 20162
imp 20163 89
imp 20164 89
imp 20159 20165
imp 20166 89
= 7 10065
imp 20168 89
all 20169
imp 20170 89
+ 10070 5
= 132 20172
imp 20173 89
all 20174
imp 20175 89
imp 20176 89
imp 20171 20177
imp 20178 89
imp 20179 109
imp 20167 20180
all 20181
spec 342 0 20076
spec 20182 17 20183
spec 20155 0 20184
mp 436 20185 2181
mp 361 20186 2181
intro 20187
mp 436 2181 2181
intro 20189
intro 20190
mp 438 2181 20191
intro 20192
dne 20193
mp 436 20188 20194
intro 20195
mp 423 2181 2181
intro 20197
intro 20198
mp 438 2181 20199
intro 20200
dne 20201
mp 423 20196 20202
intro 20203
mp 439 2181 2181
intro 20205
intro 20206
mp 441 2181 20207
intro 20208
dne 20209
mp 439 20204 20210
intro 20211
mp 441 2181 10816
intro 20213
dne 20214
mp 378 20212 20215
intro 20216
mp 442 2181 2181
intro 20218
intro 20219
mp 444 2181 20220
intro 20221
dne 20222
mp 442 20217 20223
intro 20224
mp 444 2181 10832
intro 20226
dne 20227
mp 361 20225 20228
intro 20229
mp 445 20230 2181
mp 1599 2181 20231
intro 20232
gen 20233
mp 447 2181 20234
intro 20235
dne 20236
mp 1600 2181 20237
intro 20238
gen 20239
mp 450 2181 20240
intro 20241
dne 20242
intro 20243
gen 20244
mp 453 20141 20245
intro 20246
+ 724 17
= 20248 230
imp 20249 89
all 20250
imp 20251 89
imp 20252 89
imp 317 20253
imp 20254 89
+ 14389 117
= 20256 766
imp 20257 89
all 20258
imp 20259 89
imp 20260 89
imp 14220 20261
imp 20262 89
+ 14389 5
= 20264 766
imp 20265 89
all 20266
imp 20267 89
imp 20268 89
imp 12020 20269
imp 20270 89
imp 20271 1653
imp 20263 20272
+ 14401 17
= 20274 773
imp 20275 89
all 20276
imp 20277 89
imp 20278 89
imp 13612 20279
imp 20280 89
= 7 13608
imp 20282 89
all 20283
imp 20284 89
+ 14401 5
= 20286 773
imp 20287 89
all 20288
imp 20289 89
imp 20290 89
imp 20285 20291
imp 20292 89
imp 20293 109
imp 20281 20294
all 20295
= 257 869
imp 20297 89
all 20298
imp 20299 89
imp 20300 89
imp 255 20301
imp 20302 89
= 269 869
imp 20304 89
all 20305
imp 20306 89
imp 20307 89
imp 268 20308
imp 20309 89
imp 20310 109
imp 20303 20311
all 20312
all 20313
spec 281 132 2181
spec 20314 283 20315
spec 20296 5 20316
spec 20273 1 20317
imp 12029 20271
+ 14423 5
= 20320 773
imp 20321 89
all 20322
imp 20323 89
imp 20324 89
imp 772 20325
imp 20326 89
imp 782 20327
all 20328
= 869 290
imp 20330 89
all 20331
imp 20332 89
imp 20333 89
imp 288 20334
imp 20335 89
= 299 869
imp 20337 89
all 20338
imp 20339 89
imp 20340 89
imp 288 20341
imp 20342 89
imp 20336 20343
all 20344
all 20345
spec 310 132 2181
spec 20346 117 20347
spec 20329 17 20348
spec 20319 5 20349
mp 326 20350 2181
mp 20255 20318 20351
spec 20319 1 20349
mp 338 20353 2181
mp 19253 20352 20354
intro 20355
intro 20356
gen 20357
gen 20358
gen 20359
gen 20360
gen 20361
mp 345 20247 20362
intro 20363
mp 296 2181 19303
intro 20365
dne 20366
mp 288 2181 20367
spec 20250 1 2181
= 19315 1
subst 20370 290 132 14165 19322
mp 300 20369 20371
intro 20372
mp 20252 2181 20373
intro 20374
gen 20375
mp 293 14158 20376
intro 20377
dne 20378
mp 303 20368 20379
intro 20380
intro 20381
gen 20382
gen 20383
gen 20384
gen 20385
mp 311 20364 20386
intro 20387
imp 241 89
all 20389
= 237 19456
= 2730 3828
imp 20392 9470
spec 7882 17 7883
spec 20393 236 20394
+ 9900 132
= 20396 1
+ 17418 117
+ 9900 117
= 20398 20399
= 424 231
imp 20401 89
all 20402
imp 20403 89
= 229 1148
imp 20405 89
all 20406
imp 20407 89
+ 985 117
= 20409 766
+ 17418 132
= 20411 766
imp 20412 209
imp 20410 20413
imp 20408 20414
= 1375 937
imp 20416 89
all 20417
imp 20418 89
+ 1149 132
= 20420 773
* 1148 1
+ 20422 230
= 20423 773
imp 20424 209
imp 20421 20425
imp 20419 20426
all 20427
= 3041 1015
imp 20429 89
all 20430
imp 20431 89
+ 2541 230
= 20433 869
* 937 1
+ 20435 17
= 20436 869
imp 20437 209
imp 20434 20438
imp 20432 20439
all 20440
all 20441
= 229 1179
imp 20443 89
all 20444
imp 20445 89
+ 2631 117
= 20447 902
* 1015 1
+ 20449 17
= 20450 902
imp 20451 209
imp 20448 20452
imp 20446 20453
all 20454
all 20455
all 20456
all 7812
spec 249 230 2181
spec 20458 132 20459
spec 20457 17 20460
spec 20442 117 20461
spec 20428 1 20462
spec 20415 5 20463
mp 20404 20464 2181
mp 241 20465 2181
mp 238 20466 2181
mp 113 6465 20467
= 1375 1148
imp 20469 89
all 20470
imp 20471 89
= 20396 766
= 20398 766
imp 20474 592
imp 20473 20475
imp 20472 20476
= 3041 937
imp 20478 89
all 20479
imp 20480 89
+ 1149 230
= 20482 773
+ 20422 132
= 20484 773
imp 20485 209
imp 20483 20486
imp 20481 20487
all 20488
= 7856 1015
imp 20490 89
all 20491
imp 20492 89
+ 2541 766
= 20494 869
imp 20495 20438
imp 20493 20496
all 20497
all 20498
spec 20457 117 20460
spec 20499 17 20500
spec 20489 5 20501
spec 20477 1 20502
mp 235 20503 2181
mp 238 20504 2181
mp 241 20505 2181
mp 209 20468 20506
subst 1692 5 1 20507 2188
subst 1479 1 5 20508 2197
refl 19456
law 20510
subst 20400 5 1 20509 20511
= 1 20409
refl 240
law 20514
subst 20513 240 230 2181 20515
subst 9472 240 19456 20512 20516
subst 20397 230 19456 20517 2181
mp 20391 20395 20518
mp 5241 2181 20519
intro 20520
gen 20521
mp 20390 2181 20522
intro 20523
dne 20524
mp 37 2181 20525
intro 20526
gen 20527
mp 260 2181 20528
intro 20529
dne 20530
intro 20531
mp 273 2181 2181
intro 20533
intro 20534
mp 275 2181 20535
intro 20536
dne 20537
mp 273 20532 20538
intro 20539
mp 275 2181 19530
intro 20541
dne 20542
mp 268 20540 20543
intro 20544
mp 276 20545 2181
intro 20546
mp 261 2181 2181
intro 20548
intro 20549
mp 263 2181 20550
intro 20551
dne 20552
mp 261 20547 20553
intro 20554
intro 8110
intro 20556
mp 263 2181 20557
intro 20558
dne 20559
mp 255 20555 20560
intro 20561
mp 264 20562 2181
intro 20563
intro 20564
gen 20565
gen 20566
gen 20567
gen 20568
mp 282 20388 20569
intro 20570
s 20396
+ 20572 1
= 20573 20396
imp 20574 89
all 20575
imp 20576 89
spec 186 237 2181
+ 20409 1
= 20579 20396
imp 20580 89
all 20581
imp 20582 89
= 20573 20409
imp 20584 89
all 20585
imp 20586 89
+ 10145 230
s 20588
+ 20589 1
* 1148 17
+ 20591 132
= 20590 20592
imp 20593 89
all 20594
imp 20595 89
+ 20592 1
= 20597 5
imp 20598 89
all 20599
imp 20600 89
= 20590 5
imp 20602 89
all 20603
imp 20604 89
imp 20601 20605
imp 20596 20606
+ 10662 766
s 20608
+ 20609 1
= 20610 17
imp 20611 89
all 20612
imp 20613 89
= 20610 5
imp 20615 89
all 20616
imp 20617 89
imp 113 20618
imp 20614 20619
all 20620
s 237
spec 130 20622 2181
spec 20621 240 20623
spec 20607 237 20624
+ 9900 231
+ 20626 1
= 20627 20409
imp 20628 89
all 20629
imp 20630 89
= 20573 20626
imp 20632 89
all 20633
imp 20634 89
+ 10145 1148
= 20590 20636
imp 20637 89
all 20638
imp 20639 89
+ 20636 1
= 20641 5
imp 20642 89
all 20643
imp 20644 89
imp 20645 20605
imp 20640 20646
spec 20621 19492 20623
spec 20647 240 20648
+ 9900 228
+ 20650 1
= 20651 20626
imp 20652 89
all 20653
imp 20654 89
= 20573 20650
imp 20656 89
all 20657
imp 20658 89
+ 10145 231
= 20590 20660
imp 20661 89
all 20662
imp 20663 89
+ 20660 1
= 20665 5
imp 20666 89
all 20667
imp 20668 89
imp 20669 20605
imp 20664 20670
+ 236 251
spec 20621 20672 20623
spec 20671 19492 20673
= 20622 20672
= 20572 1
imp 20676 20605
spec 115 20622 2181
spec 20677 20672 20678
= 1 20650
addS 236 117
law 20681
refl 20672
law 20683
subst 20680 20672 20622 20682 20684
mp 20675 20679 20685
mp 20659 20674 20686
+ 9900 1
= 20688 9900
imp 20689 89
all 20690
imp 20691 89
+ 10145 1
= 20693 10145
imp 20694 89
all 20695
imp 20696 89
+ 10145 5
= 20665 20698
imp 20699 89
all 20700
imp 20701 89
imp 7946 20702
imp 20697 20703
+ 10662 1
= 20705 10662
imp 20706 89
all 20707
imp 20708 89
+ 10662 17
+ 20710 1
+ 10662 5
= 20711 20712
imp 20713 89
all 20714
imp 20715 89
imp 113 20716
imp 20709 20717
all 20718
+ 10712 1
= 20720 117
imp 20721 89
all 20722
imp 20723 89
+ 10712 17
+ 20725 1
= 20726 140
imp 20727 89
all 20728
imp 20729 89
imp 113 20730
imp 20724 20731
all 20732
all 20733
spec 149 236 2181
spec 20734 236 20735
spec 20719 251 20736
spec 20704 228 20737
spec 97 236 2181
mp 20692 20738 20739
mp 235 20740 2181
mp 20655 20687 20741
mp 20635 20649 20742
+ 985 1
= 20744 20409
imp 20745 89
all 20746
imp 20747 89
= 20627 985
imp 20749 89
all 20750
imp 20751 89
= 20641 20591
imp 20753 89
all 20754
imp 20755 89
+ 20591 1
= 20757 5
imp 20758 89
all 20759
imp 20760 89
imp 20761 20645
imp 20756 20762
+ 10662 937
+ 20764 1
= 20765 17
imp 20766 89
all 20767
imp 20768 89
= 20765 5
imp 20770 89
all 20771
imp 20772 89
imp 113 20773
imp 20769 20774
all 20775
spec 130 19492 2181
spec 20776 239 20777
spec 20763 240 20778
* 231 173
+ 20780 1
= 20781 985
imp 20782 89
all 20783
imp 20784 89
= 20627 20780
imp 20786 89
all 20787
imp 20788 89
* 1148 251
= 20641 20790
imp 20791 89
all 20792
imp 20793 89
+ 20790 1
= 20795 5
imp 20796 89
all 20797
imp 20798 89
imp 20799 20645
imp 20794 20800
spec 20776 19488 20777
spec 20801 239 20802
= 19492 19488
= 20626 1
imp 20805 20645
spec 115 19492 2181
spec 20806 19488 20807
= 1 20780
mulS 228 5
law 20810
refl 19488
law 20812
subst 20809 19488 19492 20811 20813
mp 20804 20808 20814
mp 20789 20803 20815
= 1375 231
imp 20817 89
all 20818
imp 20819 89
= 3041 1148
imp 20821 89
all 20822
imp 20823 89
= 20795 1149
imp 20825 89
all 20826
imp 20827 89
imp 6492 20828
imp 20824 20829
= 7856 937
imp 20831 89
all 20832
imp 20833 89
* 937 17
+ 20835 1
= 20836 2541
imp 20837 89
all 20838
imp 20839 89
imp 113 20840
imp 20834 20841
all 20842
+ 1015 1
= 20844 117
imp 20845 89
all 20846
imp 20847 89
* 1015 17
+ 20849 1
= 20850 153
imp 20851 89
all 20852
imp 20853 89
imp 113 20854
imp 20848 20855
all 20856
all 20857
spec 162 228 2181
spec 20858 228 20859
spec 20843 6 20860
spec 20830 1 20861
spec 97 228 2181
mp 20820 20862 20863
mp 191 20864 2181
mp 20785 20816 20865
mp 20752 20779 20866
= 240 240
spec 20746 17 2181
mp 20868 20869 20515
intro 20870
mp 20748 20867 20871
mp 20631 20743 20872
mp 20587 20625 20873
= 240 237
= 20409 1
imp 20876 20601
spec 115 240 2181
spec 20877 237 20878
= 1 20396
refl 237
law 20881
subst 20880 237 230 2181 20882
subst 20876 230 237 20883 2181
mp 20875 20879 20884
mp 20583 20874 20885
mp 20577 20578 20886
intro 20887
imp 209 89
spec 226 1 2181
spec 225 5 20890
mp 20889 20891 2181
mp 191 20888 20892
intro 20893
dne 20894
intro 20895
intro 20896
intro 20897
gen 20898
gen 20899
gen 20900
gen 20901
gen 20902
gen 20903
mp 250 20571 20904
intro 20905
imp 1479 89
spec 214 5 16552
mp 209 20908 8561
spec 19016 1 19017
subst 1479 1 5 2181 2197
mp 109 20910 20911
mp 113 2181 20912
intro 20913
mp 20907 20909 20914
intro 20915
gen 20916
gen 20917
mp 227 20906 20918
intro 20919
spec 6501 1 6502
spec 6556 5 20921
spec 13870 1 13871
mp 113 20923 2181
mp 192 20924 2181
mp 191 20922 20925
mp 209 20926 2181
mp 6581 6582 20927
intro 20928
dne 20929
intro 20930
intro 20931
gen 20932
gen 20933
mp 220 20920 20934
intro 20935
mp 197 18771 2181
= 229 117
imp 20938 89
all 20939
imp 20940 89
spec 20939 1 2181
+ 228 5
= 20943 1
= 1 138
refl 140
law 20946
subst 20945 140 17 2181 20947
subst 1665 17 140 20948 7362
= 20943 133
+ 51 3828
+ 117 198
+ 132 6
= 1 20953
= 20953 1
+ 117 346
+ 132 2474
= 20957 1
+ 51 118
+ 51 3778
= 20960 346
spec 2731 1 2732
refl 20959
law 20963
subst 20961 118 3828 20962 20964
+ 132 346
+ 51 133
= 20966 20967
spec 15178 51 15179
spec 20968 1 20969
subst 20958 20959 20951 20965 20970
= 20953 133
refl 20952
law 20973
subst 20972 198 346 17292 20974
subst 20955 20956 20951 20971 20975
subst 20954 20952 20951 20976 20974
+ 2727 1
+ 14932 5
= 20979 1
+ 14932 1
= 20981 20967
spec 2478 117 2479
spec 20982 1 20983
subst 20980 20959 20951 20965 20984
= 20943 13
refl 424
law 20987
subst 20986 251 2727 2751 20988
subst 20944 20978 20951 20985 20989
subst 20944 20951 20952 20977 20990
subst 20950 198 5 8059 20991
subst 20944 140 17 20949 20992
mp 4627 20942 20993
intro 20994
mp 20941 2181 20995
intro 20996
gen 20997
mp 201 20937 20998
intro 20999
dne 21000
mp 4630 2181 21001
intro 21002
= 117 118
subst 21004 0 1 6835 6841
subst 6827 25 5 2181 21005
mp 37 2181 21006
intro 21007
dne 21008
mp 4630 2181 21009
intro 21010
mp 197 21003 21011
intro 21012
dne 21013
mp 4630 2181 21014
intro 21015
gen 21016
mp 112 2181 21017
intro 21018
dne 21019
intro 21020
intro 21021
gen 21022
gen 21023
mp 216 20936 21024
intro 21025
imp 191 89
= 8 173
imp 21028 89
all 21029
imp 21030 89
imp 21027 21031
all 21032
imp 211 21033
all 21034
imp 102 89
imp 21036 1524
all 21037
ind 211
mp 102 2181 7183
intro 21040
dne 21041
intro 21042
gen 21043
mp 21038 21039 21044
= 25 251
imp 21046 89
all 21047
imp 21048 89
spec 180 1 2181
spec 179 17 21050
imp 18851 637
spec 21052 1 2181
imp 815 7733
spec 180 17 2181
spec 21054 1 21055
mp 126 21056 2181
subst 4767 198 5 8059 21057
mp 4630 2181 21058
intro 21059
mp 600 21053 21060
mp 592 21051 21061
subst 18847 198 5 8059 21062
mp 21049 2181 21063
intro 21064
gen 21065
mp 201 20937 21066
intro 21067
dne 21068
mp 21031 2181 21069
intro 21070
spec 102 6 2181
subst 18780 0 1 6835 21072
mp 21031 2181 21073
intro 21074
mp 197 21071 21075
intro 21076
dne 21077
intro 21078
gen 21079
intro 21080
gen 21081
mp 21035 21045 21082
mp 212 21026 21083
intro 21084
= 198 0
imp 21086 89
= 6 198
imp 21088 89
all 21089
imp 21090 89
imp 21087 21091
imp 203 21092
all 21093
imp 5149 89
= 0 198
imp 21096 89
all 21097
imp 21098 89
imp 21095 21099
ind 203
mp 5149 2181 5200
intro 21102
dne 21103
intro 21104
mp 21100 21101 21105
= 198 198
spec 21089 1 2181
refl 198
law 21109
mp 21107 21108 21110
intro 21111
intro 21112
intro 21113
gen 21114
mp 21094 21106 21115
mp 204 21085 21116
intro 21117
mp 191 20922 2181
spec 115 1 2181
spec 114 5 21120
mp 1479 21121 5897
mp 209 21119 21122
mp 6581 6582 21123
intro 21124
intro 21125
gen 21126
gen 21127
mp 195 21118 21128
intro 21129
nz 1
law 21131
+ 5 198
= 21133 6930
+ 1 6
= 21135 4479
= 6 0
imp 21136 21137
+ 1 173
= 21139 13
= 173 5
imp 21140 21141
all 21142
spec 46 198 2181
spec 21143 0 21144
spec 21138 5 21145
+ 17 6
= 21147 1
subst 17231 5 6930 6936 2181
+ 17 2474
= 21150 1
+ 17 346
= 21152 17241
spec 15028 51 15029
spec 21153 1 21154
subst 21151 2476 17228 17239 21155
= 21147 25
refl 21133
law 21158
subst 21157 198 346 17292 21159
subst 21148 16202 17228 21156 21160
subst 21148 17228 7 17269 21161
subst 21148 7 6930 21149 21162
mp 21134 21146 21163
mp 21086 21132 21164
mp 89 2181 21165
intro 21166
gen 21167
mp 184 2181 21168
intro 21169
dne 21170
intro 21171
gen 21172
mp 187 21130 21173
intro 21174
spec 7767 1 2181
+ 251 5
= 21177 198
subst 1692 5 25 6813 2188
= 21177 1
+ 51 42
s 25
= 1 10207
= 10207 1
+ 42 51
+ 1794 51
= 21186 1
+ 1 17232
spec 16203 17 16205
+ 1 17249
+ 5 2724
= 21191 8
refl 21190
law 21193
subst 21192 17249 17232 17655 21194
= 6583 15026
spec 22 17 14741
spec 21196 51 21197
subst 21187 21190 21188 21195 21198
subst 21187 21188 21181 21189 21199
s 42
= 1 21186
+ 42 0
s 21203
+ 1794 0
s 21205
= 21206 198
add0 42
law 21208
refl 21204
law 21210
subst 21207 21203 42 21209 21211
addS 42 0
law 21213
subst 21187 21204 21201 21212 21214
refl 21185
law 21216
subst 21202 21185 21201 21215 21217
= 10207 198
refl 21182
law 21220
subst 21219 25 42 6126 21221
subst 21184 21201 21185 21218 21222
subst 21184 21185 21181 21200 21223
subst 21183 21182 21181 21224 21221
+ 2727 5
= 21226 1
+ 51 140
= 21228 346
refl 17241
law 21230
subst 21229 25 42 6126 21231
= 20978 20959
spec 2478 17 2479
spec 21233 1 21234
subst 21227 17241 21181 21232 21235
= 21177 13
refl 174
law 21238
subst 21237 173 17232 17668 21239
subst 21180 17240 21181 21236 21240
subst 21180 21181 21182 21225 21241
subst 21178 25 5 21179 21242
mp 175 21176 21243
intro 21244
mp 7769 2181 21245
intro 21246
gen 21247
mp 112 2181 21248
intro 21249
dne 21250
intro 21251
gen 21252
gen 21253
mp 181 21175 21254
intro 21255
spec 135 1 2181
+ 118 5
= 21258 18
= 3779 118
= 3778 117
imp 21260 21261
= 6722 8
= 3463 5
imp 21263 21264
all 21265
spec 40 118 2181
spec 21266 17 21267
spec 21262 5 21268
+ 3778 17
= 21270 1
+ 1 1794
+ 138 5
= 1 21273
= 21273 1
+ 1732 5
= 21276 1
+ 5 3828
spec 32 117 15044
+ 17 3778
= 21280 25
refl 15026
law 21282
subst 21281 118 3828 20962 21283
+ 17 133
= 6592 21285
spec 14705 117 14706
spec 21286 1 21287
subst 21277 15026 21278 21284 21288
subst 21277 21278 21272 21279 21289
= 21273 13
refl 164
law 21292
subst 21291 140 1794 6415 21293
subst 21275 6583 21272 21290 21294
subst 21274 164 21272 21295 21293
+ 3828 5
+ 6466 17
= 21298 1
+ 1 140
+ 5 138
= 21301 8
refl 21300
law 21303
subst 21302 140 1794 6415 21304
+ 6466 1
= 21306 3760
spec 22 117 14741
spec 21307 5 21308
subst 21299 21300 21272 21305 21309
= 21270 42
refl 21258
law 21312
subst 21311 118 3828 20962 21313
subst 21271 21297 21272 21310 21314
subst 21271 21272 164 21296 21315
subst 21271 164 18 2181 21316
mp 21259 21269 21317
mp 119 21257 21318
intro 21319
mp 137 2181 21320
intro 21321
gen 21322
mp 167 2181 21323
intro 21324
dne 21325
intro 21326
gen 21327
gen 21328
gen 21329
mp 172 21256 21330
intro 21331
* 230 117
+ 21333 1
= 21334 151
imp 21335 89
all 21336
imp 21337 89
* 766 132
+ 21339 1
= 21340 21333
imp 21341 89
all 21342
imp 21343 89
+ 2320 1563
+ 21333 21345
= 21346 151
spec 21342 21345 2181
+ 2349 64
+ 21339 21349
= 21350 2429
= 1 6734
refl 729
law 21353
subst 21352 729 132 2181 21354
subst 4720 132 729 21355 7890
* 6734 5
+ 2349 21357
+ 21339 21358
* 6734 1
= 21359 21360
= 1 3778
refl 118
law 21363
subst 21362 118 17 2181 21364
subst 1665 17 118 21365 7362
= 21359 1
+ 2320 15512
+ 3744 21368
+ 64 21369
* 729 118
* 6734 3778
= 1 21372
= 21372 1
* 6473 3828
+ 17 766
* 21376 6466
= 21377 1
+ 64 2320
+ 3744 15512
+ 21379 21380
+ 15404 2349
* 132 766
+ 3750 21383
+ 21382 21384
= 21385 1
+ 2320 21380
+ 64 21387
+ 2349 21384
+ 15404 21389
= 21390 15421
+ 2349 3755
+ 3750 2351
= 21392 21393
spec 17712 3744 17713
spec 21394 15512 21395
refl 21388
law 21397
subst 21391 21387 21369 21396 21398
+ 21382 1
+ 15404 2351
= 21400 21401
spec 15532 2320 15533
spec 21402 21380 21403
subst 21386 21388 21370 21399 21404
* 5 3828
* 230 3828
+ 21406 21407
* 17 6466
* 766 6466
+ 21409 21410
= 21411 1
+ 21379 21407
+ 21382 21410
= 21414 21400
= 21410 1
+ 1736 21333
+ 1891 21339
= 21418 1
+ 3744 21333
+ 3750 21339
= 21421 3755
spec 3790 117 3791
refl 21420
law 21424
subst 21422 21333 15512 21423 21425
+ 1 21339
= 21418 21427
refl 21417
law 21429
subst 21428 1736 3744 3792 21430
subst 21419 21420 21380 21426 21431
* 766 8
+ 1891 1893
= 21433 21434
spec 8611 1 8612
spec 21435 117 21436
subst 21416 21417 21380 21432 21437
refl 21413
law 21439
subst 21415 21407 21380 21438 21440
+ 1 21410
= 21411 21442
= 21409 1
+ 59 2320
+ 69 2349
= 21446 17534
refl 21445
law 21448
subst 21447 59 64 16751 21449
spec 14805 1 14806
spec 72 117 21451
subst 21444 21445 21379 21450 21452
refl 21408
law 21454
subst 21443 21406 21379 21453 21455
subst 21412 21413 21381 21441 21456
* 21376 1
+ 70 1893
= 21458 21459
* 140 1
+ 566 59
= 21461 21462
all 21463
spec 80 5 2181
spec 21464 230 21465
spec 21460 3828 21466
subst 21378 21408 21381 21457 21467
subst 21378 21381 21370 21405 21468
* 6473 118
* 21376 3778
= 21471 21458
refl 21470
law 21473
subst 21472 118 3828 20962 21474
* 1 3778
= 21372 21476
spec 6196 5 6197
refl 21371
law 21479
subst 21477 729 6473 21478 21480
subst 21374 21470 21375 21475 21481
subst 21374 21375 21370 21469 21482
subst 21373 21371 21370 21483 21480
+ 3744 2320
+ 64 21485
+ 15512 21486
+ 3750 2349
+ 15404 21488
+ 21383 21489
= 21490 1
+ 15512 21485
+ 64 21492
+ 21383 21488
+ 15404 21494
= 21495 15421
= 21494 1
+ 15512 2320
+ 3744 21498
+ 21383 2349
+ 3750 21500
= 21501 3755
+ 21383 1
+ 1 21383
= 21503 21504
spec 15 15512 2181
spec 21505 2320 21506
refl 21499
law 21508
subst 21502 21498 21368 21507 21509
+ 21383 3755
+ 3750 21503
= 21511 21512
* 230 773
+ 21514 8
+ 21514 1
+ 5 21516
= 21515 21517
all 21518
spec 34 15512 2181
spec 21519 3744 21520
spec 21513 2320 21521
subst 21497 21499 21369 21510 21522
refl 21493
law 21524
subst 21496 21492 21369 21523 21525
+ 21383 15421
+ 15404 21503
= 21527 21528
spec 21519 64 21520
spec 21529 21485 21530
subst 21491 21493 21370 21526 21531
* 729 1
+ 2320 21533
+ 15512 21534
+ 21383 21358
= 21536 21503
= 21358 1
+ 64 3744
+ 2320 21539
+ 15404 3750
+ 2349 21541
= 21542 1
+ 2320 3744
+ 64 21544
+ 2349 3750
+ 15404 21546
= 21547 15421
spec 17535 3744 17536
refl 21545
law 21550
subst 21548 21544 21485 21549 21551
+ 2349 15421
= 21553 21401
spec 17712 64 17713
spec 21554 3744 21555
subst 21543 21545 21486 21552 21556
= 21358 2351
= 21357 1
* 6473 1
* 21376 5
= 21561 1
+ 59 1736
+ 69 1891
= 21564 1
+ 64 1736
+ 15404 1891
= 21567 15421
refl 21566
law 21569
subst 21568 1736 3744 3792 21570
= 21564 3796
refl 21563
law 21573
subst 21572 59 64 16751 21574
subst 21565 21566 21539 21571 21575
spec 21460 1 21466
subst 21562 21563 21539 21576 21577
= 21357 64
refl 21533
law 21580
subst 21579 729 6473 21478 21581
subst 21559 21560 21539 21578 21582
refl 21534
law 21584
subst 21558 21533 21539 21583 21585
subst 21538 21540 21486 21557 21586
refl 21535
law 21588
subst 21537 21534 21486 21587 21589
+ 1 21358
= 21359 21591
+ 21333 21534
refl 21593
law 21594
subst 21592 21333 15512 21423 21595
subst 21367 21535 21487 21590 21596
subst 21367 21487 21370 21532 21597
subst 21367 21370 21371 21484 21598
subst 21361 118 17 21366 21599
subst 21351 729 132 21356 21600
mp 21347 21348 21601
intro 21602
mp 21344 2181 21603
intro 21604
gen 21605
mp 121 2181 21606
intro 21607
dne 21608
mp 21338 2181 21609
intro 21610
gen 21611
mp 136 2181 21612
intro 21613
dne 21614
intro 21615
intro 21616
gen 21617
gen 21618
gen 21619
gen 21620
mp 163 21332 21621
intro 21622
+ 3705 1
= 21624 138
imp 21625 89
all 21626
imp 21627 89
+ 3715 1
= 21629 3705
imp 21630 89
all 21631
imp 21632 89
+ 3705 8
= 21634 138
spec 21631 8 2181
+ 3715 18
= 21637 3828
= 21637 6735
= 21637 1
+ 5 3893
+ 1 21641
+ 729 118
+ 6734 3778
= 1 21644
= 21644 1
+ 6473 3828
+ 21376 6466
= 21648 1
+ 1 3893
+ 5 21650
spec 32 3893 15044
+ 230 3828
+ 5 21653
+ 766 6466
+ 17 21655
= 21656 25
= 21655 1
+ 1 3705
+ 5 3715
= 21660 8
spec 6196 117 6197
refl 21659
law 21663
subst 21661 3705 3893 21662 21664
+ 773 8
+ 5 6325
= 21666 21667
all 21668
spec 34 230 2181
spec 21669 1 21670
spec 6081 117 21671
subst 21658 21659 21650 21665 21672
refl 21654
law 21674
subst 21657 21653 21650 21673 21675
+ 21376 1
+ 17 6079
= 21677 21678
spec 14705 230 14706
spec 21679 3828 21680
subst 21649 21654 21651 21676 21681
subst 21649 21651 21642 21652 21682
+ 6473 118
+ 21376 3778
= 21685 21677
refl 21684
law 21687
subst 21686 118 3828 20962 21688
+ 1 3778
= 21644 21690
refl 21643
law 21692
subst 21691 729 6473 21478 21693
subst 21646 21684 21647 21689 21694
subst 21646 21647 21642 21683 21695
subst 21645 21643 21642 21696 21693
+ 3893 13
+ 7064 6554
= 21699 1
+ 1 6473
+ 117 21701
+ 5 21376
+ 132 21703
= 21704 1
+ 117 6473
+ 1 21706
+ 132 21376
+ 5 21708
= 21709 8
+ 132 25
= 21711 21285
spec 15178 5 15179
spec 21712 230 21713
refl 21707
law 21715
subst 21710 21706 21641 21714 21716
spec 3761 6473 15186
subst 21705 21707 21642 21717 21718
+ 230 13
+ 117 21720
+ 766 6554
+ 132 21722
= 21723 133
= 21722 1
+ 1 729
+ 5 6734
= 21727 8
refl 21726
law 21729
subst 21728 729 6473 21478 21730
spec 6081 5 21671
subst 21725 21726 21701 21731 21732
refl 21721
law 21734
subst 21724 21720 21701 21733 21735
+ 7064 1
+ 132 6079
= 21737 21738
= 8365 15175
all 21740
spec 23 117 2181
spec 21741 230 21742
spec 21739 13 21743
subst 21700 21721 21702 21736 21744
subst 21700 21702 21642 21719 21745
+ 3893 8
+ 7064 18
= 21748 21737
refl 21747
law 21750
subst 21749 8 13 8320 21751
+ 1 18
= 21637 21753
refl 21634
law 21755
subst 21754 3705 3893 21662 21756
subst 21640 21747 21698 21752 21757
subst 21640 21698 21642 21746 21758
subst 21640 21642 21643 21697 21759
subst 21639 118 17 21366 21760
subst 21638 729 132 21356 21761
mp 21635 21636 21762
intro 21763
mp 21633 2181 21764
intro 21765
gen 21766
mp 121 2181 21767
intro 21768
dne 21769
mp 21628 2181 21770
intro 21771
gen 21772
mp 136 2181 21773
intro 21774
dne 21775
intro 21776
intro 21777
gen 21778
gen 21779
gen 21780
gen 21781
mp 150 21623 21782
intro 21783
= 3759 17
spec 7751 8 2181
+ 230 18
= 21787 1
= 21787 13
= 1 3463
subst 21790 3778 117 2181 13105
subst 4221 117 3778 21791 9711
+ 1 6466
+ 3463 5
= 1 21794
= 21794 1
+ 6604 5
= 21797 1
+ 5 2730
spec 32 132 15044
+ 17 729
= 21801 25
spec 3861 1 3862
refl 3760
law 21804
subst 21802 133 2730 21803 21805
+ 17 3859
= 6605 21807
spec 14705 132 14706
spec 21808 1 21809
subst 21798 3760 21799 21806 21810
subst 21798 21799 21793 21800 21811
= 21794 13
spec 3861 5 3862
refl 3779
law 21815
subst 21813 3778 6466 21814 21816
subst 21796 21306 21793 21812 21817
subst 21795 3779 21793 21818 21816
+ 132 13
+ 230 6554
= 21821 1
+ 5 3463
= 21823 8
refl 21690
law 21825
subst 21824 3778 6466 21814 21826
spec 6082 1 6083
spec 15177 5 21828
subst 21822 21690 21793 21827 21829
= 21787 3859
refl 3759
law 21832
subst 21831 8 13 8320 21833
subst 21788 21820 21793 21830 21834
subst 21788 21793 3779 21819 21835
subst 21789 3778 117 21792 21836
subst 21788 118 17 21366 21837
mp 21785 21786 21838
intro 21839
mp 7753 2181 21840
intro 21841
gen 21842
mp 121 2181 21843
intro 21844
dne 21845
mp 6646 2181 21846
intro 21847
gen 21848
mp 121 2181 21849
intro 21850
dne 21851
intro 21852
intro 21853
gen 21854
gen 21855
gen 21856
mp 131 21784 21857
intro 21858
= 6930 1
spec 111 0 2181
= 5916 1
subst 21862 5 1 2181 6933
mp 21860 21861 21863
intro 21864
intro 21865
gen 21866
gen 21867
mp 116 21859 21868
intro 21869
= 2208 198
spec 105 51 2181
= 1 6
subst 21873 198 346 17292 21110
subst 17278 346 198 21874 17276
mp 21871 21872 21875
intro 21876
gen 21877
mp 108 21870 21878
intro 21879
spec 100 1 2181
mp 3 21881 7565
intro 21882
gen 21883
mp 103 21880 21884
intro 21885
= 4479 1
spec 95 0 2181
mp 21887 21888 17282
intro 21889
gen 21890
mp 98 21886 21891
intro 21892
* 1 0
= 21894 0
spec 90 0 2181
mul0 1
law 21897
mp 21895 21896 21898
intro 21899
gen 21900
mp 93 21893 21901
intro 21902
* 69 198
* 5 198
* 17 21905
= 21904 21906
imp 84 21907
all 21908
* 59 0
* 5 21894
= 21910 21911
ind 84
* 69 0
= 21914 1
= 5208 70
= 1 5204
refl 21894
law 21918
subst 21917 21894 0 21898 21919
refl 5204
law 21921
subst 21916 0 21894 21920 21922
= 1 5208
subst 21924 5204 0 5213 21922
subst 4545 5204 21911 21923 21925
mul0 59
law 21927
subst 21915 0 21911 21926 21928
mp 21912 21913 21929
* 622 6
= 21931 1
+ 82 69
* 622 5
+ 21934 622
= 21935 1
+ 83 69
+ 17960 622
= 21938 1
+ 59 5
* 17 21940
+ 69 17
* 117 21942
= 21943 566
* 17 6
= 1 21945
mulS 5 1
law 21947
refl 21905
law 21949
subst 21946 21905 21940 21948 21950
refl 21941
law 21952
subst 21944 21940 21905 21951 21953
= 1 21943
* 117 1585
+ 17960 566
= 21956 21957
spec 2442 59 2443
spec 21958 5 21959
subst 21955 21941 21937 21960 21953
subst 21939 21941 21906 21954 21961
= 21935 17037
refl 21933
law 21964
subst 21963 82 83 2181 21965
subst 21936 21937 21906 21962 21966
mulS 69 1
law 21968
subst 21932 21933 21906 21967 21969
intro 21970
gen 21971
mp 21909 21930 21972
gen 21973
gen 21974
mp 87 21903 21975
intro 21976
* 1767 5
= 21978 1
* 1 18
* 5 1767
= 21981 1
+ 2313 64
+ 2320 15404
= 21984 1
+ 70 64
+ 153 15404
= 21987 7146
spec 66 1 2181
spec 65 5 21989
refl 21986
law 21991
subst 21988 64 59 21990 21992
+ 1 15404
= 21984 21994
spec 65 17 21989
refl 21983
law 21997
subst 21995 2313 70 21996 21998
subst 21985 21986 77 21993 21999
* 5 118
+ 2320 59
= 22001 22002
spec 73 17 2825
spec 22003 5 22004
subst 21982 21983 77 22000 22005
* 1767 1
* 1 1767
= 22007 22008
spec 66 18 2181
spec 22009 1 22010
subst 21979 21980 77 22006 22011
gen 22012
gen 22013
gen 22014
mp 81 21977 22015
intro 22016
* 17 21133
* 17 198
+ 69 22019
= 22018 22020
imp 72 22021
all 22022
* 5 4479
+ 59 5204
= 22024 22025
ind 72
* 17 6930
= 22028 1
= 69 1
+ 59 0
+ 69 0
= 22032 1585
refl 22031
law 22034
subst 22033 0 5204 21925 22035
= 1 22032
add0 59
law 22038
subst 22037 22031 59 22039 22035
subst 22030 22031 22025 22036 22040
= 22028 70
refl 22024
law 22043
subst 22042 4479 1 17282 22044
subst 22029 59 22025 22041 22045
mp 22026 22027 22046
* 117 21147
= 22048 1
* 17 9
* 117 400
= 22051 1
+ 68 17
* 117 18
+ 22054 117
= 22055 1
+ 71 17
+ 622 153
+ 22058 117
= 22059 1
+ 70 17
+ 69 22061
+ 153 117
+ 622 22063
= 22064 1606
* 117 6
= 1 22066
mulS 17 1
law 22068
refl 22019
law 22070
subst 22067 22019 22061 22069 22071
refl 22062
law 22073
subst 22065 22061 22019 22072 22074
+ 22058 1
+ 622 7146
= 22076 22077
+ 7611 1
+ 1637 8
= 22079 22080
all 22081
spec 23 69 2181
spec 22082 70 22083
spec 22078 17 22084
subst 22060 22062 22020 22075 22085
= 22055 3828
refl 22053
law 22088
subst 22087 68 71 2181 22089
subst 22056 22057 22020 22086 22090
mulS 17 8
law 22092
subst 22052 22053 22020 22091 22093
= 22048 566
addS 5 1
law 22096
refl 22018
law 22098
subst 22095 21133 9 22097 22099
subst 22049 22050 22020 22094 22100
intro 22101
gen 22102
mp 22023 22047 22103
gen 22104
gen 22105
mp 75 22017 22106
intro 22107
= 21905 19240
imp 65 22109
all 22110
= 21894 48
ind 65
= 5204 1
= 1 1842
refl 48
law 22116
subst 22115 48 0 5920 22117
subst 22114 0 48 22118 21898
mp 22112 22113 22119
= 21945 1
= 21942 1
+ 64 5
* 6 17
= 1 22124
spec 62 1 2181
spec 61 5 22126
refl 19240
law 22128
subst 22125 19240 22123 22127 22129
= 21942 42
refl 21940
law 22132
subst 22131 59 64 2181 22133
subst 22122 22123 19240 22130 22134
subst 22121 21940 19240 22135 21948
intro 22136
gen 22137
mp 22111 22120 22138
gen 22139
mp 67 22108 22140
intro 22141
* 6 198
+ 21905 198
= 22143 22144
imp 61 22145
all 22146
+ 21894 0
= 19375 22148
ind 61
= 19379 1
= 1 5205
add0 21894
law 22153
refl 22148
law 22155
subst 22152 22148 21894 22154 22156
subst 4545 21894 22148 22157 21920
subst 22151 0 22148 22158 19383
mp 22149 22150 22159
* 173 6
= 22161 1
+ 7782 173
= 22163 1
+ 60 6
+ 69 5
+ 22166 173
= 22167 1
+ 60 5
s 22169
+ 22166 17
s 22171
= 22172 1
+ 21940 1
s 22174
+ 21942 5
s 22176
= 22177 1
+ 21940 198
+ 21942 6
= 22180 21135
refl 22179
law 22182
subst 22181 21940 21905 21951 22183
= 1 22180
addS 21940 1
law 22186
subst 22185 22179 22175 22187 22183
subst 22178 22179 22144 22184 22188
= 22172 198
+ 22166 1
+ 1585 5
= 22191 22192
+ 712 1
+ 1606 5
= 22194 22195
all 22196
spec 29 59 2181
spec 22197 1 22198
spec 22193 5 22199
refl 22170
law 22201
subst 22190 22169 22174 22200 22202
subst 22173 22175 22144 22189 22203
addS 60 5
law 22205
subst 22168 22170 22144 22204 22206
= 22163 21139
subst 22208 58 60 2181 19501
subst 22164 22165 22144 22207 22209
mulS 6 1
law 22211
subst 22162 19499 22144 22210 22212
intro 22213
gen 22214
mp 22147 22160 22215
gen 22216
mp 63 22142 22217
intro 22218
* 51 198
= 22220 198
imp 56 22221
all 22222
* 51 0
= 22224 0
ind 56
mul0 51
law 22227
mp 22225 22226 22228
* 51 6
= 22230 1
+ 55 51
+ 347 51
= 22233 1
+ 55 0
s 22235
+ 347 0
s 22237
= 22238 1
s 55
= 348 198
refl 22240
law 22242
subst 22241 55 1 2181 22243
= 22238 198
add0 55
law 22246
refl 22236
law 22248
subst 22245 22235 55 22247 22249
subst 22239 22240 198 22244 22250
addS 55 0
law 22252
subst 22234 22236 198 22251 22253
mulS 51 1
law 22255
subst 22231 22232 198 22254 22256
intro 22257
gen 22258
mp 22223 22229 22259
mp 57 22219 22260
intro 22261
= 14791 1
+ 21894 1
+ 5204 5
= 22265 1
= 22265 13
refl 22264
law 22268
subst 22267 21894 0 21898 22269
subst 22266 2 1 7565 22270
mulS 1 0
law 22272
subst 22263 22264 1 22271 22273
gen 22274
mp 54 22262 22275
intro 22276
* 0 198
= 22278 0
imp 49 22279
all 22280
= 2190 0
ind 49
mp 22282 22283 2217
* 0 6
= 22285 1
+ 48 0
+ 1842 0
= 22288 1
add0 48
law 22290
subst 22289 48 0 2181 22291
mulS 0 1
law 22293
subst 22286 22287 0 22292 22294
intro 22295
gen 22296
mp 22281 22284 22297
mp 50 22277 22298
intro 22299
= 118 25
imp 22301 5241
= 133 8
imp 22303 5317
all 22304
spec 40 17 2181
spec 22305 5 22306
spec 22302 1 22307
= 1794 1
spec 14 5 17275
subst 22309 13 8 22310 2181
subst 6820 42 8 22311 6126
mp 36 22308 22312
intro 22313
gen 22314
gen 22315
gen 22316
mp 47 22300 22317
intro 22318
+ 17 198
= 22320 21133
imp 22321 37
imp 38 22322
all 22323
= 6930 4479
imp 22325 109
ind 38
subst 21862 4479 1 17282 2181
subst 1653 6930 1 22328 6936
intro 22329
mp 22326 22327 22330
= 21182 9
inj 25 8
law 22333
+ 117 6
= 22335 1
subst 22336 21133 9 22097 2181
= 1 22335
addS 17 1
law 22339
refl 22320
law 22341
subst 22338 22320 21182 22340 22342
subst 21184 22320 9 22337 22343
mp 22332 22334 22344
mp 36 2181 22345
intro 22346
intro 22347
gen 22348
mp 22324 22331 22349
gen 22350
gen 22351
mp 41 22319 22352
intro 22353
+ 117 18
= 22355 1
+ 1767 5
= 22357 1
+ 6554 1
= 1784 15448
spec 14705 17 14706
spec 22360 1 22361
= 22357 13
refl 19
law 22364
subst 22363 18 6554 6564 22365
subst 22358 22359 31 22362 22366
= 1 22357
+ 1767 1
= 22369 15447
spec 3781 5 3782
spec 22370 1 22371
subst 22368 19 20 22372 22365
subst 22356 19 31 22367 22373
gen 22374
gen 22375
gen 22376
mp 35 22354 22377
intro 22378
+ 17 13
+ 140 17
= 1 22381
spec 3781 1 3782
spec 14704 5 22383
refl 26
law 22385
subst 22382 26 22380 22384 22386
= 22355 118
refl 20
law 22389
subst 22388 8 13 8320 22390
subst 22356 22380 26 22387 22391
subst 22358 20 26 22392 22372
gen 22393
gen 22394
gen 22395
mp 30 22379 22396
intro 22397
+ 18 198
+ 17 21133
= 22399 22400
imp 21 22401
all 22402
+ 8 0
+ 5 4479
= 22404 22405
ind 21
+ 18 0
= 22408 1
= 18 25
= 1 6930
refl 4479
law 22412
subst 22411 4479 1 17282 22413
subst 22410 1 4479 22414 6938
add0 8
law 22416
subst 22409 8 22405 22415 22417
mp 22406 22407 22418
+ 1767 6
= 22420 1
s 19
s 22357
= 22423 1
s 20
s 22355
= 22426 1
+ 17 9
+ 117 400
= 22429 118
= 1 21147
subst 22431 21133 9 22097 21159
refl 22428
law 22433
subst 22430 9 21133 22432 22434
= 1 22429
addS 17 8
law 22437
subst 22436 22428 22425 22438 22434
subst 22427 22428 22400 22435 22439
= 22423 198
refl 22422
law 22442
subst 22441 19 20 2181 22443
subst 22424 22425 22400 22440 22444
addS 18 1
law 22446
subst 22421 22422 22400 22445 22447
intro 22448
gen 22449
mp 22403 22419 22450
gen 22451
gen 22452
mp 24 22398 22453
intro 22454
= 21133 17223
imp 14 22456
all 22457
= 4479 2
ind 14
= 1 8355
refl 2
law 22462
subst 22461 2 1 7565 22463
subst 21860 1 2 22464 17282
mp 22459 22460 22465
= 400 1
s 13
= 1 17226
spec 11 1 2181
spec 10 5 22470
subst 22469 17223 22468 22471 17294
= 400 198
refl 9
law 22474
subst 22473 8 13 2181 22475
subst 22467 22468 17223 22472 22476
subst 21148 9 17223 22477 22097
intro 22478
gen 22479
mp 22458 22466 22480
gen 22481
mp 16 22455 22482
intro 22483
+ 6 198
s 21133
= 22485 22486
imp 10 22487
all 22488
+ 198 0
= 22490 17279
ind 10
+ 6 0
= 22493 1
subst 21088 1 4479 22414 21110
add0 198
law 22496
subst 22494 198 17279 22495 22497
mp 22491 22492 22498
+ 173 6
= 22500 1
s 7
s 17229
= 22503 1
s 9
s 400
= 22506 198
refl 22505
law 22508
subst 22507 9 21133 22432 22509
= 22503 198
refl 22502
law 22512
subst 22511 7 9 2181 22513
subst 22504 22505 22486 22510 22514
addS 6 1
law 22516
subst 22501 22502 22486 22515 22517
intro 22518
gen 22519
mp 22489 22499 22520
gen 22521
mp 12 22484 22522
intro 22523
+ 0 198
= 22525 198
imp 3 22526
all 22527
= 2211 0
ind 3
mp 22529 22530 2213
+ 0 6
= 22532 1
s 2
s 8355
= 22535 198
refl 22534
law 22537
subst 22536 2 1 2181 22538
addS 0 1
law 22540
subst 22533 22534 198 22539 22541
intro 22542
gen 22543
mp 22528 22531 22544
mp 4 22524 22545"
run_cmd PeanisMeta.Checked.install ``target ``certificate `CassiniPA.Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ n0)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, ((n0 = (n3 + n3)) → False)) → False) → ((n2 * n2) = (((n1 * n2) + (n1 * n1)) + (Nat.succ 0)))) → (((((∀ n3 : Nat, ((n0 = (n3 + n3)) → False)) → False) → False) → (((n2 * n2) + (Nat.succ 0)) = ((n1 * n2) + (n1 * n1)))) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1))))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = (Nat.succ n0))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) + n2))))))))) → (((∃ n3 : Nat, (n0 = (n3 + n3))) → ((n2 * n2) = (((n1 * n2) + (n1 * n1)) + (Nat.succ 0)))) ∧ (((∃ n3 : Nat, (n0 = (n3 + n3))) → False) → (((n2 * n2) + (Nat.succ 0)) = ((n1 * n2) + (n1 * n1)))))))))) :=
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

end CassiniPA
