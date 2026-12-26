-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact Replay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

namespace FibDetPolyPA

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
v n1
* 0 1
v n2
v n0
* 3 4
+ 2 5
* 6 4
+ 1 4
* 1 8
* 3 9
+ 7 10
* 0 4
* 3 8
+ 12 13
* 14 1
* 4 4
* 3 16
+ 15 17
= 11 18
* 5 4
* 12 1
+ 20 21
+ 22 10
* 2 4
* 13 1
+ 24 25
+ 26 17
= 23 27
= 27 23
= 18 11
bot
imp 30 31
imp 29 32
imp 33 31
imp 34 31
imp 28 35
imp 36 31
imp 37 31
imp 19 38
imp 39 31
all 40
all 41
all 42
all 43"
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
* 6 1
* 5 1
+ 40 1
= 39 41
all 42
all 43
* 1 5
= 40 45
all 46
all 47
* 17 8
* 17 5
* 17 1
+ 50 51
= 49 52
all 53
all 54
all 55
* 18 1
+ 51 40
= 57 58
all 59
all 60
all 61
* 50 1
* 17 40
= 63 64
all 65
all 66
all 67
* 51 1
v n3
* 70 1
* 71 5
+ 69 72
* 5 8
* 17 74
+ 73 75
* 70 5
* 77 1
* 49 5
+ 78 79
* 1 1
* 17 81
+ 80 82
= 76 83
= 83 76
+ 71 49
* 86 5
+ 87 82
+ 77 51
* 89 1
+ 90 75
= 88 91
bot
imp 92 93
imp 85 94
imp 95 93
imp 96 93
imp 84 97
imp 98 93
= 91 88
hyp
v n4
* 102 17
+ 103 77
* 104 5
* 17 18
* 70 106
+ 105 107
= 108 1
* 1 17
* 1 110
* 5 17
* 1 112
* 5 70
* 1 114
* 5 112
+ 115 116
+ 113 117
+ 111 118
* 102 5
* 70 18
+ 120 121
* 122 17
* 5 5
* 70 124
+ 123 125
= 1 126
= 126 1
+ 118 111
* 17 70
* 5 130
* 17 102
* 5 132
* 17 130
+ 133 134
+ 131 135
* 5 114
+ 136 137
= 138 1
+ 111 117
+ 113 140
+ 137 1
+ 131 142
+ 131 1
+ 137 144
= 143 145
* 70 102
* 17 147
+ 148 8
+ 148 1
+ 5 150
= 149 151
all 152
spec 34 113 101
spec 153 111 154
spec 146 117 155
+ 117 111
+ 113 157
+ 135 137
+ 131 159
= 160 144
= 159 1
+ 111 116
+ 115 163
+ 133 142
+ 133 1
+ 137 166
= 165 167
v n5
* 70 169
* 17 170
+ 171 8
+ 171 1
+ 5 173
= 172 174
all 175
spec 34 115 101
spec 176 111 177
spec 168 116 178
+ 116 111
+ 115 180
+ 134 137
+ 133 182
= 183 166
+ 134 1
+ 1 134
= 185 186
spec 15 116 101
spec 187 111 188
refl 181
law 190
subst 184 180 163 189 191
+ 135 1
+ 133 185
= 193 194
+ 171 5
+ 196 1
= 197 172
all 198
spec 23 115 101
spec 199 116 200
spec 195 111 201
subst 162 181 164 192 202
subst 162 164 140 179 203
refl 158
law 205
subst 161 157 140 204 206
+ 136 1
+ 131 193
= 208 209
+ 148 5
+ 211 1
= 212 149
all 213
spec 23 113 101
spec 214 117 215
spec 210 111 216
subst 139 158 141 207 217
subst 139 141 119 156 218
+ 118 82
+ 136 125
= 221 208
= 125 1
* 1 51
* 5 77
= 225 40
* 1 70
= 71 227
spec 47 17 101
spec 228 1 229
refl 224
law 231
subst 226 51 110 230 232
* 110 1
* 114 1
* 5 71
= 235 236
spec 67 1 101
spec 66 17 238
spec 237 1 239
* 77 5
= 241 45
refl 69
law 243
subst 242 51 110 230 244
= 1 241
* 70 40
= 78 247
* 120 1
* 102 40
= 249 250
all 251
spec 67 17 101
spec 252 1 253
spec 248 1 254
subst 246 69 82 255 244
subst 223 69 234 245 256
subst 223 234 224 240 257
subst 223 224 111 233 258
refl 220
law 260
subst 222 82 111 259 261
+ 1 125
= 126 263
= 123 1
+ 227 112
+ 110 266
* 267 5
* 5 102
+ 269 130
+ 114 270
* 271 17
= 272 1
* 110 5
* 266 5
+ 274 275
* 114 17
* 270 17
+ 277 278
= 279 1
+ 113 275
+ 131 278
= 282 144
= 278 1
* 227 5
* 112 5
+ 285 286
* 269 17
* 130 17
+ 288 289
= 290 1
+ 115 286
+ 133 289
= 293 166
= 289 1
* 5 50
* 70 17
* 17 297
= 298 51
spec 228 5 229
refl 296
law 301
subst 299 50 112 300 302
* 130 1
* 17 71
= 304 305
all 248
spec 67 5 101
spec 307 17 308
spec 306 5 309
subst 295 296 116 303 310
refl 292
law 312
subst 294 286 116 311 313
+ 1 289
= 290 315
= 288 1
* 1 77
* 5 103
= 319 40
* 102 1
* 1 102
= 321 322
spec 47 70 101
spec 323 5 324
refl 318
law 326
subst 320 77 114 325 327
* 269 1
* 5 321
= 329 330
spec 66 70 238
spec 331 5 332
subst 317 318 115 328 333
refl 287
law 335
subst 316 285 115 334 336
subst 291 292 117 314 337
* 270 1
+ 329 304
= 339 340
* 17 169
+ 342 5
* 343 1
* 342 1
+ 345 40
= 344 346
all 347
spec 61 227 101
spec 348 112 349
spec 341 5 350
subst 284 287 117 338 351
refl 281
law 353
subst 283 275 117 352 354
+ 1 278
= 279 356
= 277 1
* 1 50
* 5 297
= 360 40
refl 359
law 362
subst 361 50 112 300 363
spec 237 5 239
subst 358 359 113 364 365
refl 276
law 367
subst 357 274 113 366 368
subst 280 281 118 355 369
* 271 1
+ 235 339
= 371 372
+ 132 5
* 374 1
* 132 1
+ 376 40
= 375 377
all 378
spec 61 110 101
spec 379 266 380
spec 373 5 381
subst 273 276 118 370 382
= 123 110
= 122 1
+ 110 112
+ 227 386
+ 114 1
+ 269 388
+ 269 1
+ 114 390
= 389 391
+ 342 8
+ 342 1
+ 5 394
= 393 395
all 396
spec 34 227 101
spec 397 110 398
spec 392 112 399
+ 227 49
+ 269 121
= 402 390
= 121 1
* 17 13
+ 5 17
* 70 406
= 407 1
+ 51 50
+ 77 297
= 410 1
+ 110 50
+ 114 297
= 413 388
refl 412
law 415
subst 414 50 112 300 416
+ 1 297
= 410 418
refl 409
law 420
subst 419 51 110 230 421
subst 411 412 386 417 422
* 70 8
+ 77 71
= 424 425
* 102 8
+ 120 321
= 427 428
all 429
spec 55 17 101
spec 430 1 431
spec 426 5 432
subst 408 409 386 423 433
= 121 71
+ 1 17
= 25 436
spec 15 5 101
spec 437 1 438
refl 49
law 440
subst 435 8 13 439 441
subst 404 405 386 434 442
refl 401
law 444
subst 403 49 386 443 445
+ 1 121
= 122 447
spec 323 1 324
refl 86
law 450
subst 448 71 227 449 451
subst 385 401 387 446 452
subst 385 387 267 400 453
refl 87
law 455
subst 384 86 267 454 456
subst 265 268 118 383 457
refl 88
law 459
subst 264 87 118 458 460
subst 128 220 129 262 461
subst 128 129 119 219 462
subst 127 88 119 463 460
+ 111 115
+ 113 116
+ 465 466
+ 137 133
+ 131 134
+ 468 469
= 470 1
+ 115 466
+ 111 472
+ 133 469
+ 137 474
= 475 142
+ 133 144
+ 131 166
= 477 478
spec 176 113 177
spec 479 116 480
refl 473
law 482
subst 476 472 118 481 483
+ 468 1
= 485 167
* 17 132
+ 487 5
+ 488 1
+ 487 8
= 489 490
all 491
spec 23 111 101
spec 492 115 493
spec 486 466 494
subst 471 473 119 484 495
+ 465 75
+ 468 107
= 498 485
= 107 1
+ 45 124
* 17 501
* 17 17
+ 112 503
* 70 504
= 505 1
* 17 45
* 17 124
+ 507 508
* 70 112
* 70 503
+ 510 511
= 512 1
+ 113 508
+ 131 511
= 515 144
= 511 1
* 50 5
* 297 17
= 519 110
refl 518
law 521
subst 520 50 112 300 522
= 1 519
* 297 1
* 70 51
= 525 526
spec 252 5 253
spec 527 5 528
subst 524 518 508 529 522
subst 517 518 286 523 530
subst 517 286 296 310 531
subst 517 296 116 303 532
refl 514
law 534
subst 516 508 116 533 535
+ 1 511
= 512 537
= 510 1
* 51 5
* 77 17
= 541 110
refl 540
law 543
subst 542 51 110 230 544
= 1 541
spec 248 5 254
subst 546 540 507 547 544
subst 539 540 274 545 548
subst 539 274 359 365 549
subst 539 359 113 364 550
refl 509
law 552
subst 538 507 113 551 553
subst 513 514 466 536 554
+ 112 1
* 70 556
+ 510 71
= 557 558
spec 430 45 431
spec 559 124 560
subst 506 509 466 555 561
= 107 71
= 106 1
* 5 13
* 17 406
= 566 1
+ 40 124
+ 50 503
+ 1 503
= 569 570
= 51 110
spec 47 5 101
spec 572 1 573
refl 568
law 575
subst 571 40 45 574 576
all 426
spec 55 5 101
spec 578 1 579
spec 53 5 580
subst 567 568 501 577 581
= 106 51
refl 74
law 584
subst 583 8 13 439 585
subst 564 565 501 582 586
refl 75
law 588
subst 563 74 501 587 589
subst 500 502 466 562 590
refl 497
law 592
subst 499 75 466 591 593
+ 1 107
= 108 595
= 105 1
+ 110 114
* 598 1
+ 114 132
* 600 5
= 601 1
+ 234 235
* 114 5
* 132 5
+ 604 605
= 606 1
+ 111 235
+ 137 605
= 609 142
= 605 1
* 5 227
* 17 269
= 613 1
* 45 70
* 112 1
* 5 51
= 616 617
spec 66 5 238
spec 618 70 619
* 40 70
* 50 102
= 622 322
refl 621
law 624
subst 623 40 45 574 625
= 1 622
spec 307 1 308
spec 65 70 628
subst 627 621 612 629 625
subst 614 621 615 626 630
subst 614 615 115 620 631
* 17 120
= 633 51
refl 236
law 635
subst 634 71 227 449 636
* 17 321
= 376 638
spec 307 70 308
spec 639 1 640
subst 611 236 612 637 641
subst 611 612 115 632 642
refl 608
law 644
subst 610 235 115 643 645
+ 1 605
= 606 647
= 604 1
subst 649 224 111 233 240
refl 603
law 651
subst 648 234 111 650 652
subst 607 608 465 646 653
* 600 1
+ 235 376
= 655 656
spec 379 114 380
spec 657 1 658
subst 602 603 465 654 659
= 105 45
= 104 1
+ 114 110
+ 132 1
+ 1 132
= 664 665
spec 15 114 101
spec 666 110 667
+ 114 51
+ 132 77
= 670 664
refl 669
law 672
subst 671 51 110 230 673
+ 1 77
= 104 675
refl 89
law 677
subst 676 77 114 325 678
subst 662 669 663 674 679
subst 662 663 598 668 680
refl 90
law 682
subst 661 89 598 681 683
subst 597 599 465 660 684
refl 91
law 686
subst 596 90 465 685 687
subst 109 497 467 594 688
subst 109 467 119 496 689
subst 109 119 88 464 690
mp 100 101 691
* 120 17
+ 241 693
+ 694 107
= 695 1
* 103 5
* 121 17
+ 697 698
+ 699 125
= 1 700
= 700 1
= 700 263
= 699 1
+ 115 79
+ 133 698
= 706 166
= 698 1
* 386 5
+ 114 130
* 710 17
= 711 1
+ 274 286
+ 277 289
= 714 1
+ 113 286
+ 131 289
= 717 144
refl 716
law 719
subst 718 286 116 311 720
= 714 315
refl 713
law 723
subst 722 274 113 366 724
subst 715 716 466 721 725
* 710 1
+ 235 304
= 727 728
spec 379 112 380
spec 729 5 730
subst 712 713 466 726 731
= 698 110
refl 79
law 734
subst 733 49 386 443 735
subst 708 709 466 732 736
refl 705
law 738
subst 707 79 466 737 739
+ 1 698
= 699 741
= 697 1
= 697 45
refl 78
law 745
subst 744 77 114 325 746
subst 743 235 115 643 747
refl 80
law 749
subst 742 78 115 748 750
subst 704 705 472 740 751
subst 704 472 118 481 752
refl 83
law 754
subst 703 80 118 753 755
subst 702 220 129 262 756
subst 702 129 119 219 757
subst 701 83 119 758 755
= 695 595
= 694 1
+ 111 72
+ 137 693
= 763 142
= 693 1
= 693 110
refl 72
law 767
subst 766 71 227 449 768
subst 765 285 115 334 769
refl 762
law 771
subst 764 72 115 770 772
+ 1 693
= 694 774
= 241 1
subst 776 234 111 650 245
refl 73
law 778
subst 775 69 111 777 779
subst 761 762 465 773 780
refl 76
law 782
subst 760 73 465 781 783
subst 696 497 467 594 784
subst 696 467 119 496 785
subst 696 119 83 759 786
mp 84 101 787
= 1 695
subst 789 76 119 786 783
subst 702 119 76 790 758
mp 85 101 791
= 1 108
subst 793 91 119 690 687
subst 128 119 91 794 463
mp 92 792 795
intro 796
mp 96 788 797
intro 798
mp 99 692 799
intro 800
gen 801
gen 802
gen 803
gen 804
intro 805
s 1
* 50 807
* 5 807
* 17 809
= 808 810
imp 65 811
all 812
* 40 0
* 1 0
* 5 815
= 814 816
ind 65
* 50 0
= 819 1
= 0 1
* 5 0
* 17 0
= 823 51
= 1 822
mul0 1
law 826
refl 815
law 828
subst 825 815 0 827 829
refl 822
law 831
subst 824 0 815 830 832
= 1 823
mul0 5
law 835
subst 834 822 0 836 832
subst 821 822 816 833 837
mul0 40
law 839
subst 820 0 816 838 840
mp 817 818 841
* 297 6
= 843 1
+ 63 50
* 297 5
+ 846 297
= 847 1
+ 64 50
* 70 50
+ 850 297
= 851 1
+ 40 5
* 17 853
+ 50 17
* 70 855
= 856 71
* 17 6
= 1 858
mulS 5 1
law 860
refl 809
law 862
subst 859 809 853 861 863
refl 854
law 865
subst 857 853 809 864 866
= 1 856
+ 50 1
* 70 869
+ 850 71
= 870 871
spec 430 40 431
spec 872 5 873
subst 868 854 849 874 866
subst 852 854 810 867 875
= 847 418
refl 845
law 878
subst 877 63 64 101 879
subst 848 849 810 876 880
mulS 50 1
law 882
subst 844 845 810 881 883
intro 884
gen 885
mp 813 842 886
gen 887
gen 888
mp 68 806 889
intro 890
+ 70 17
* 892 5
= 893 1
* 1 18
* 5 892
= 896 1
+ 110 45
+ 114 112
= 899 1
+ 51 45
+ 77 112
+ 77 1
= 902 903
spec 47 1 101
spec 46 5 905
refl 901
law 907
subst 904 45 40 906 908
+ 1 112
= 899 910
spec 46 17 905
refl 898
law 913
subst 911 110 51 912 914
subst 900 901 58 909 915
+ 70 1
* 5 917
+ 114 40
= 918 919
spec 55 1 101
spec 54 17 921
spec 920 5 922
subst 897 898 58 916 923
* 892 1
* 1 892
= 925 926
spec 47 18 101
spec 927 1 928
subst 894 895 58 924 929
gen 930
gen 931
gen 932
mp 62 891 933
intro 934
+ 5 807
* 17 936
* 17 807
+ 50 938
= 937 939
imp 53 940
all 941
+ 1 0
* 5 943
+ 40 822
= 944 945
ind 53
+ 5 0
* 17 948
= 949 1
= 50 1
+ 40 0
+ 50 0
= 953 869
refl 952
law 955
subst 954 0 822 837 956
= 1 953
add0 40
law 959
subst 958 952 40 960 956
subst 951 952 945 957 961
= 949 51
add0 1
law 964
refl 944
law 966
subst 963 943 1 965 967
subst 950 40 945 962 968
mp 946 947 969
+ 17 6
* 70 971
= 972 1
* 17 9
s 18
* 70 975
= 976 1
+ 49 17
+ 121 70
= 979 1
+ 52 17
+ 297 77
+ 982 70
= 983 1
+ 51 17
+ 50 985
+ 77 70
+ 297 987
+ 297 1
= 988 989
* 70 6
= 1 991
mulS 17 1
law 993
refl 938
law 995
subst 992 938 985 994 996
refl 986
law 998
subst 990 985 938 997 999
+ 982 1
+ 297 903
= 1001 1002
* 102 70
+ 1004 5
+ 1005 1
+ 1004 8
= 1006 1007
all 1008
spec 23 50 101
spec 1009 51 1010
spec 1003 17 1011
subst 984 986 939 1000 1012
+ 1 70
= 979 1014
refl 978
law 1016
subst 1015 49 52 101 1017
subst 980 981 939 1013 1018
mulS 17 8
law 1020
subst 977 978 939 1019 1021
= 972 71
addS 5 1
law 1024
refl 937
law 1026
subst 1023 936 9 1025 1027
subst 973 974 939 1022 1028
intro 1029
gen 1030
mp 942 970 1031
gen 1032
gen 1033
mp 56 935 1034
intro 1035
* 807 5
= 809 1037
imp 46 1038
all 1039
= 815 36
ind 46
= 822 1
* 0 5
= 1 1044
spec 37 1 101
refl 36
law 1047
subst 1045 36 0 1046 1048
subst 1043 0 36 1049 827
mp 1041 1042 1050
= 858 1
= 855 1
+ 45 5
* 6 17
= 1 1055
spec 43 1 101
spec 42 5 1057
refl 1037
law 1059
subst 1056 1037 1054 1058 1060
= 855 436
refl 853
law 1063
subst 1062 40 45 101 1064
subst 1053 1054 1037 1061 1065
subst 1052 853 1037 1066 861
intro 1067
gen 1068
mp 1040 1051 1069
gen 1070
mp 48 1036 1071
intro 1072
* 6 807
+ 809 807
= 1074 1075
imp 42 1076
all 1077
* 807 0
+ 815 0
= 1079 1080
ind 42
* 6 0
= 1083 1
+ 822 0
= 1 1085
add0 815
law 1087
refl 1080
law 1089
subst 1086 1080 815 1088 1090
subst 821 815 1080 1091 830
mul0 807
law 1093
subst 1084 0 1080 1092 1094
mp 1081 1082 1095
s 17
* 1097 6
= 1098 1
+ 39 6
* 1097 5
+ 1101 1097
= 1102 1
+ 41 6
+ 50 5
+ 1105 1097
= 1106 1
+ 41 5
s 1108
+ 1105 17
s 1110
= 1111 1
+ 853 1
s 1113
+ 855 5
s 1115
= 1116 1
+ 853 807
+ 855 6
+ 1 6
= 1119 1120
refl 1118
law 1122
subst 1121 853 809 864 1123
= 1 1119
addS 853 1
law 1126
subst 1125 1118 1114 1127 1123
subst 1117 1118 1075 1124 1128
= 1111 807
+ 1105 1
+ 869 5
= 1131 1132
+ 297 5
+ 1134 1
+ 989 5
= 1135 1136
all 1137
spec 29 40 101
spec 1138 1 1139
spec 1133 5 1140
refl 1109
law 1142
subst 1130 1108 1113 1141 1143
subst 1112 1114 1075 1129 1144
addS 41 5
law 1146
subst 1107 1109 1075 1145 1147
+ 1 1097
= 1102 1149
refl 1100
law 1151
subst 1150 39 41 101 1152
subst 1103 1104 1075 1148 1153
mulS 6 1
law 1155
subst 1099 1100 1075 1154 1156
intro 1157
gen 1158
mp 1078 1096 1159
gen 1160
mp 44 1073 1161
intro 1162
* 0 807
= 1164 0
imp 37 1165
all 1166
* 0 0
= 1168 0
ind 37
mul0 0
law 1171
mp 1169 1170 1172
* 0 6
= 1174 1
+ 36 0
+ 1044 0
= 1177 1
add0 36
law 1179
subst 1178 36 0 101 1180
mulS 0 1
law 1182
subst 1175 1176 0 1181 1183
intro 1184
gen 1185
mp 1167 1173 1186
mp 38 1163 1187
intro 1188
+ 70 18
= 1190 1
+ 892 5
= 1192 1
+ 406 1
+ 17 70
+ 1195 1
+ 17 917
= 1196 1197
+ 70 5
+ 1199 1
+ 70 8
= 1200 1201
all 1202
spec 23 5 101
spec 1203 17 1204
spec 1198 1 1205
= 1192 13
= 917 1014
spec 15 17 101
spec 1208 5 1209
refl 19
law 1211
subst 1207 18 406 1210 1212
subst 1193 1194 31 1206 1213
= 1 1192
+ 892 1
+ 70 25
= 1216 1217
+ 102 5
+ 1219 1
+ 102 8
= 1220 1221
all 1222
spec 23 17 101
spec 1223 5 1224
spec 1218 1 1225
subst 1215 19 20 1226 1212
subst 1191 19 31 1214 1227
gen 1228
gen 1229
gen 1230
mp 35 1189 1231
intro 1232
+ 17 13
+ 1199 17
= 1 1235
spec 1223 1 1224
spec 1202 5 1237
refl 26
law 1239
subst 1236 26 1234 1238 1240
= 1190 917
refl 20
law 1243
subst 1242 8 13 439 1244
subst 1191 1234 26 1241 1245
subst 1193 20 26 1246 1226
gen 1247
gen 1248
gen 1249
mp 30 1233 1250
intro 1251
+ 18 807
+ 17 936
= 1253 1254
imp 21 1255
all 1256
+ 8 0
+ 5 943
= 1258 1259
ind 21
+ 18 0
= 1262 1
= 18 25
= 1 948
refl 943
law 1266
subst 1265 943 1 965 1267
refl 8
law 1269
subst 1264 1 943 1268 1270
add0 8
law 1272
subst 1263 8 1259 1271 1273
mp 1260 1261 1274
+ 892 6
= 1276 1
s 19
s 1192
= 1279 1
s 20
s 1190
= 1282 1
+ 17 9
+ 70 975
= 1285 917
= 1 971
refl 936
law 1288
subst 1287 936 9 1025 1289
refl 1284
law 1291
subst 1286 9 936 1290 1292
= 1 1285
addS 17 8
law 1295
subst 1294 1284 1281 1296 1292
subst 1283 1284 1254 1293 1297
= 1279 807
refl 1278
law 1300
subst 1299 19 20 101 1301
subst 1280 1281 1254 1298 1302
addS 18 1
law 1304
subst 1277 1278 1254 1303 1305
intro 1306
gen 1307
mp 1257 1275 1308
gen 1309
gen 1310
mp 24 1252 1311
intro 1312
+ 807 5
= 936 1314
imp 14 1315
all 1316
= 943 2
ind 14
= 948 1
+ 0 5
= 1 1321
spec 3 1 101
refl 2
law 1324
subst 1322 2 1 1323 1325
subst 1320 1 2 1326 965
mp 1318 1319 1327
= 971 1
= 975 1
s 13
+ 6 17
= 1 1332
spec 11 1 101
spec 10 5 1334
refl 1314
law 1336
subst 1333 1314 1331 1335 1337
= 975 807
refl 9
law 1340
subst 1339 8 13 101 1341
subst 1330 1331 1314 1338 1342
subst 1329 9 1314 1343 1025
intro 1344
gen 1345
mp 1317 1328 1346
gen 1347
mp 16 1313 1348
intro 1349
+ 6 807
s 936
= 1351 1352
imp 10 1353
all 1354
+ 807 0
s 943
= 1356 1357
ind 10
+ 6 0
= 1360 1
= 6 807
refl 807
law 1363
subst 1362 1 943 1268 1364
add0 807
law 1366
subst 1361 807 1357 1365 1367
mp 1358 1359 1368
+ 1097 6
= 1370 1
s 7
+ 1097 5
s 1373
= 1374 1
s 9
s 975
= 1377 807
refl 1376
law 1379
subst 1378 9 936 1290 1380
= 1374 807
refl 1372
law 1383
subst 1382 7 9 101 1384
subst 1375 1376 1352 1381 1385
addS 6 1
law 1387
subst 1371 1372 1352 1386 1388
intro 1389
gen 1390
mp 1355 1369 1391
gen 1392
mp 12 1350 1393
intro 1394
+ 0 807
= 1396 807
imp 3 1397
all 1398
+ 0 0
= 1400 0
ind 3
add0 0
law 1403
mp 1401 1402 1404
+ 0 6
= 1406 1
s 2
s 1321
= 1409 807
refl 1408
law 1411
subst 1410 2 1 101 1412
addS 0 1
law 1414
subst 1407 1408 807 1413 1415
intro 1416
gen 1417
mp 1399 1405 1418
mp 4 1395 1419"
run_cmd PeanisMeta.Checked.install ``target ``certificate `FibDetPolyPA.Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((((n0 * n2) + (n1 * n3)) * n3) + (n1 * (n2 * (n2 + n3)))) = ((((n0 * n3) + (n1 * (n2 + n3))) * n2) + (n1 * (n3 * n3)))) → ((((((((n1 * n3) * n3) + ((n0 * n3) * n2)) + (n1 * (n2 * (n2 + n3)))) = ((((n0 * n2) * n3) + ((n1 * (n2 + n3)) * n2)) + (n1 * (n3 * n3)))) → ((((((((n0 * n2) * n3) + ((n1 * (n2 + n3)) * n2)) + (n1 * (n3 * n3))) = ((((n1 * n3) * n3) + ((n0 * n3) * n2)) + (n1 * (n2 * (n2 + n3))))) → ((((((n0 * n3) + (n1 * (n2 + n3))) * n2) + (n1 * (n3 * n3))) = ((((n0 * n2) + (n1 * n3)) * n3) + (n1 * (n2 * (n2 + n3))))) → False)) → False) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((n0 * n2) + (n1 * n3)) * n3) + (n1 * (n2 * (n2 + n3)))) = ((((n0 * n3) + (n1 * (n2 + n3))) * n2) + (n1 * (n3 * n3)))) ∧ ((((((n1 * n3) * n3) + ((n0 * n3) * n2)) + (n1 * (n2 * (n2 + n3)))) = ((((n0 * n2) * n3) + ((n1 * (n2 + n3)) * n2)) + (n1 * (n3 * n3)))) ∧ ((((((n0 * n2) * n3) + ((n1 * (n2 + n3)) * n2)) + (n1 * (n3 * n3))) = ((((n1 * n3) * n3) + ((n0 * n3) * n2)) + (n1 * (n2 * (n2 + n3))))) ∧ (((((n0 * n3) + (n1 * (n2 + n3))) * n2) + (n1 * (n3 * n3))) = ((((n0 * n2) + (n1 * n3)) * n3) + (n1 * (n2 * (n2 + n3)))))))))))) :=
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

end FibDetPolyPA
