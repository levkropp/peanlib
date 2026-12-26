-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact Replay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

namespace LucasPA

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
  peanis_table% "v n2
v n0
s 1
= 0 2
z
s 4
+ 5 1
v n1
= 6 7
bot
imp 8 9
all 10
imp 11 9
s 5
+ 13 1
* 5 7
s 15
= 14 16
imp 17 9
all 18
imp 19 9
* 1 16
+ 21 5
= 0 22
imp 23 9
all 24
imp 25 9
imp 26 9
imp 20 27
imp 28 9
s 0
+ 30 1
v n6
= 31 32
imp 33 9
all 34
imp 35 9
s 7
+ 37 1
v n3
* 30 39
s 40
= 38 41
imp 42 9
all 43
imp 44 9
v n4
* 1 41
+ 47 7
= 46 48
imp 49 9
all 50
imp 51 9
imp 52 9
imp 45 53
imp 54 9
v n7
* 7 56
s 57
+ 58 1
s 30
* 60 39
s 61
= 59 62
imp 63 9
all 64
imp 65 9
* 1 62
+ 67 57
= 46 68
imp 69 9
all 70
imp 71 9
imp 72 9
imp 66 73
imp 74 9
imp 55 75
imp 36 76
all 77
all 78
s 39
+ 80 1
s 46
* 82 7
s 83
= 81 84
imp 85 9
all 86
imp 87 9
* 1 84
+ 89 39
= 0 90
imp 91 9
all 92
imp 93 9
imp 94 9
imp 88 95
imp 96 9
imp 97 9
imp 79 98
imp 99 9
imp 100 9
imp 29 101
imp 102 9
imp 103 9
all 104
imp 105 9
imp 106 9
all 107
imp 108 9
v n5
* 110 7
+ 0 111
* 110 1
+ 5 113
= 112 114
imp 115 9
all 116
imp 117 9
imp 118 9
all 119
imp 120 9
imp 121 9
imp 109 122
imp 123 9
imp 124 9
all 125
imp 126 9
= 14 39
imp 128 9
all 129
imp 130 9
* 7 1
= 132 46
imp 133 9
all 134
imp 135 9
= 1 5
imp 137 9
= 1 39
imp 138 139
imp 136 140
all 141
imp 142 9
imp 131 143
imp 144 9
* 39 1
= 146 46
imp 147 9
all 148
imp 149 9
= 0 4
= 7 4
imp 151 152
= 6 39
imp 154 9
all 155
imp 156 9
= 38 46
imp 158 9
all 159
imp 160 9
* 39 0
+ 162 1
= 163 46
imp 164 9
imp 161 165
imp 166 9
imp 167 9
all 168
imp 169 9
imp 157 170
imp 171 9
imp 153 172
imp 173 9
v n9
* 7 175
s 176
+ 177 1
= 178 62
imp 179 9
all 180
imp 181 9
+ 67 176
= 46 183
imp 184 9
all 185
imp 186 9
imp 187 9
imp 182 188
imp 189 9
imp 55 190
imp 36 191
all 192
all 193
imp 194 98
imp 195 9
imp 196 9
imp 29 197
imp 198 9
imp 199 9
all 200
imp 201 9
imp 202 9
all 203
imp 204 9
* 56 7
+ 0 206
* 56 1
+ 5 208
= 207 209
imp 210 9
all 211
imp 212 9
imp 213 9
all 214
imp 215 9
imp 216 9
imp 205 217
imp 174 218
imp 150 219
imp 145 220
all 221
all 222
all 223
imp 224 145
imp 127 225
imp 12 226
imp 3 227
all 228
all 229
all 230"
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
= 246 6
imp 247 89
all 248
imp 249 89
all 250
= 246 17
imp 252 89
all 253
imp 254 89
= 246 5
imp 256 89
all 257
imp 258 89
= 246 69
imp 260 89
all 261
imp 262 89
imp 259 263
imp 255 264
all 265
all 266
* 127 1
= 268 17
imp 269 89
all 270
imp 271 89
= 268 69
imp 273 89
all 274
imp 275 89
imp 272 276
all 277
all 278
all 279
imp 188 123
all 281
all 282
= 25 69
imp 284 89
all 285
imp 286 89
imp 259 287
all 288
all 289
= 8 127
imp 291 89
all 292
imp 293 89
= 59 17
imp 295 89
all 296
imp 297 89
imp 294 298
imp 259 299
all 300
imp 136 89
imp 301 302
imp 303 89
imp 304 89
imp 259 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
s 127
= 7 313
imp 314 89
all 315
imp 316 89
* 313 1
+ 318 5
= 319 17
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
imp 326 89
all 327
imp 328 89
all 329
all 330
* 183 127
s 332
= 7 333
imp 334 89
all 335
imp 336 89
* 333 1
+ 338 5
= 339 142
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
* 1 333
+ 347 5
= 142 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 337 353
imp 354 89
imp 346 355
all 356
all 357
all 358
all 359
imp 355 89
all 361
imp 362 89
all 363
all 364
all 365
imp 259 212
all 367
* 5 5
* 5 369
s 370
= 58 371
imp 372 89
all 373
imp 374 89
imp 259 375
all 376
* 127 17
* 378 59
* 163 70
= 379 380
all 381
all 382
all 383
all 384
= 246 142
imp 386 89
all 387
imp 388 89
= 8 142
imp 390 89
all 391
imp 392 89
v n5
= 59 394
imp 395 89
all 396
imp 397 89
imp 393 398
imp 259 399
all 400
= 25 127
imp 402 89
all 403
imp 404 89
= 7 17
imp 406 89
all 407
imp 408 89
* 183 394
s 410
* 411 5
* 313 394
s 413
* 414 1
s 415
= 412 416
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 409 423
imp 405 424
imp 401 425
imp 389 426
all 427
all 428
all 429
all 430
s 70
* 5 432
+ 433 1
* 17 434
s 435
s 69
* 437 432
= 436 438
all 439
all 440
all 441
= 59 127
imp 443 89
all 444
imp 445 89
imp 219 446
imp 259 447
all 448
= 7 127
imp 450 89
all 451
imp 452 89
* 6 142
s 454
* 455 1
* 313 142
s 457
* 458 17
s 459
= 456 460
imp 461 89
all 462
imp 463 89
imp 453 464
all 465
imp 466 89
all 467
imp 468 89
imp 449 469
imp 255 470
all 471
all 472
s 318
+ 378 5
* 474 475
+ 17 476
* 1 475
+ 478 17
* 479 313
+ 480 5
= 477 481
all 482
all 483
all 484
all 485
= 184 458
imp 487 89
all 488
imp 489 89
* 1 458
+ 491 17
= 394 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
* 458 1
= 500 5
imp 501 89
all 502
imp 503 89
+ 394 5
= 505 492
imp 506 89
all 507
imp 508 89
imp 509 89
imp 490 510
imp 511 89
imp 504 512
imp 499 513
all 514
all 515
all 516
all 517
all 518
= 246 127
imp 520 89
all 521
imp 522 89
= 59 142
imp 524 89
all 525
imp 526 89
imp 294 527
imp 259 528
all 529
= 5 492
imp 531 89
all 532
imp 533 89
imp 534 89
imp 490 535
imp 536 89
= 184 394
imp 538 89
all 539
imp 540 89
v n6
* 183 542
s 543
= 7 544
imp 545 89
all 546
imp 547 89
v n7
* 1 544
+ 550 5
= 549 551
imp 552 89
all 553
imp 554 89
imp 555 89
imp 548 556
imp 557 89
= 127 551
imp 559 89
all 560
imp 561 89
imp 562 89
imp 548 563
imp 564 89
imp 558 565
imp 541 566
all 567
all 568
imp 569 89
imp 537 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 294 575
imp 530 576
imp 523 577
all 578
all 579
all 580
all 581
imp 355 393
all 583
all 584
all 585
all 586
imp 215 409
all 588
all 589
s 142
+ 591 1
s 394
= 592 593
imp 594 89
all 595
imp 596 89
* 591 5
+ 598 127
= 599 394
* 591 1
+ 601 17
= 602 394
imp 603 219
imp 600 604
imp 597 605
all 606
all 607
all 608
all 609
all 610
all 611
= 184 313
imp 613 89
all 614
imp 615 89
+ 318 17
= 617 142
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
= 319 142
imp 625 89
all 626
imp 627 89
imp 628 89
imp 317 629
imp 630 89
imp 631 119
imp 624 632
all 633
all 634
all 635
all 636
imp 355 346
all 638
all 639
all 640
all 641
= 7 458
imp 643 89
all 644
imp 645 89
+ 491 5
= 394 647
imp 648 89
all 649
imp 650 89
imp 651 89
imp 646 652
imp 653 89
imp 654 119
imp 499 655
all 656
all 657
all 658
all 659
all 660
= 143 5
imp 662 89
all 663
imp 664 89
* 183 142
s 666
= 7 667
imp 668 89
all 669
imp 670 89
* 1 667
+ 672 5
= 127 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 671 678
imp 679 89
imp 558 680
imp 541 681
all 682
all 683
imp 684 89
all 685
imp 686 89
imp 665 687
imp 301 688
imp 259 689
all 690
all 691
all 692
all 693
+ 313 1
s 598
= 695 696
imp 697 89
all 698
imp 699 89
* 1 696
+ 701 127
= 17 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 700 707
imp 708 89
= 184 542
imp 710 89
all 711
imp 712 89
* 183 549
s 714
= 7 715
imp 716 89
all 717
imp 718 89
v n8
* 1 715
+ 721 5
= 720 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 719 727
imp 728 89
imp 729 355
imp 713 730
all 731
all 732
imp 733 89
imp 709 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 89
all 740
imp 741 89
all 742
all 743
all 744
all 745
* 183 720
s 747
= 7 748
imp 749 89
all 750
imp 751 89
v n9
* 1 748
+ 754 5
= 753 755
imp 756 89
all 757
imp 758 89
imp 759 89
imp 752 760
imp 761 89
imp 762 558
imp 541 763
all 764
all 765
= 184 127
imp 767 89
all 768
imp 769 89
= 394 673
imp 771 89
all 772
imp 773 89
imp 774 89
imp 671 775
imp 776 89
imp 777 558
imp 770 778
imp 766 779
all 780
all 781
all 782
all 783
all 784
all 785
all 786
s 51
+ 788 1
* 51 5
s 790
= 789 791
imp 792 89
all 793
imp 794 89
* 1 791
+ 796 51
= 17 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 795 802
imp 803 89
= 184 549
imp 805 89
all 806
imp 807 89
v n10
* 5 809
s 810
+ 811 1
s 183
* 813 127
s 814
= 812 815
imp 816 89
all 817
imp 818 89
* 1 815
+ 820 810
= 142 821
imp 822 89
all 823
imp 824 89
imp 825 89
imp 819 826
imp 827 89
imp 355 828
imp 808 829
all 830
all 831
* 593 5
s 833
= 695 834
imp 835 89
all 836
imp 837 89
* 1 834
+ 839 127
= 17 840
imp 841 89
all 842
imp 843 89
imp 844 89
imp 838 845
imp 846 89
imp 847 89
imp 832 848
imp 849 89
imp 850 89
imp 804 851
imp 852 89
imp 853 89
all 854
imp 855 89
imp 856 89
all 857
imp 858 89
* 720 5
+ 17 860
* 720 1
+ 313 862
= 861 863
imp 864 89
all 865
imp 866 89
imp 867 89
all 868
imp 869 89
= 59 720
imp 871 89
all 872
imp 873 89
= 59 313
imp 875 89
all 876
imp 877 89
= 1 51
imp 878 879
imp 874 880
all 881
imp 882 89
imp 541 883
imp 884 89
imp 885 89
imp 870 886
imp 887 89
imp 888 89
imp 859 889
imp 890 89
imp 891 89
all 892
imp 893 89
imp 894 89
all 895
imp 896 89
imp 409 897
all 898
v n12
* 5 900
s 901
+ 902 1
= 903 815
imp 904 89
all 905
imp 906 89
+ 820 901
= 142 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 907 913
imp 914 89
imp 355 915
imp 808 916
all 917
all 918
imp 919 848
imp 920 89
imp 921 89
imp 804 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 927 89
all 928
imp 929 89
* 809 5
+ 17 931
* 809 1
+ 313 933
= 932 934
imp 935 89
all 936
imp 937 89
imp 938 89
all 939
imp 940 89
= 59 809
imp 942 89
all 943
imp 944 89
imp 945 880
all 946
imp 947 89
imp 808 948
imp 949 89
imp 950 89
imp 941 951
imp 952 89
imp 953 89
imp 930 954
imp 955 89
imp 956 89
all 957
imp 958 89
imp 355 959
imp 541 960
all 961
all 962
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 899 969
all 970
all 971
all 972
all 973
= 184 0
imp 975 89
all 976
imp 977 89
* 5 394
s 979
+ 980 1
= 981 815
imp 982 89
all 983
imp 984 89
+ 820 979
= 142 986
imp 987 89
all 988
imp 989 89
imp 990 89
imp 985 991
imp 992 89
imp 355 993
imp 978 994
all 995
all 996
imp 804 89
imp 997 998
imp 999 89
imp 1000 89
imp 804 1001
imp 1002 89
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
all 1009
* 5 549
s 1011
+ 1012 1
= 1013 815
imp 1014 89
all 1015
imp 1016 89
+ 820 1011
= 142 1018
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
imp 1017 1023
imp 1024 89
imp 355 1025
imp 713 1026
all 1027
all 1028
imp 709 89
imp 1029 1030
imp 1031 89
imp 1032 89
imp 804 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
s 542
= 184 1042
imp 1043 89
all 1044
imp 1045 89
imp 1046 1026
all 1047
all 1048
* 127 394
s 1050
+ 1051 1
s 591
* 1053 5
s 1054
= 1052 1055
imp 1056 89
all 1057
imp 1058 89
* 1 1055
+ 1060 1050
= 17 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1059 1066
imp 1067 89
imp 1068 89
imp 1049 1069
imp 1070 89
imp 1071 89
imp 804 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 1041 1080
all 1081
all 1082
all 1083
imp 1041 89
all 1085
imp 1086 89
all 1087
all 1088
+ 69 1
= 1090 127
imp 1091 89
imp 453 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
all 1098
imp 1099 89
imp 259 1100
all 1101
all 1102
= 17 0
= 1 127
imp 1104 1105
+ 268 5
= 1107 142
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 453 1112
imp 1113 89
imp 523 1114
imp 1115 89
imp 1106 1116
imp 1117 89
imp 1094 1118
all 1119
all 1120
all 1121
all 1122
= 5 0
= 1 17
imp 1124 1125
+ 70 5
= 1127 127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 409 1132
imp 1133 89
imp 255 1134
imp 1135 89
imp 1126 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
all 1141
all 1142
imp 298 879
imp 446 1144
all 1145
imp 446 879
imp 298 1147
all 1148
imp 1146 1149
all 1150
all 1151
imp 231 89
all 1153
imp 1154 89
imp 1155 206
all 1156
= 268 18
imp 1158 89
all 1159
imp 1160 89
= 268 5
imp 1162 89
all 1163
imp 1164 89
imp 1161 1165
imp 272 1166
all 1167
all 1168
all 1169
imp 1161 272
imp 1165 1171
all 1172
all 1173
all 1174
+ 17 163
+ 0 268
= 1176 1177
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
= 70 5
imp 1185 89
all 1186
imp 1187 89
imp 1184 1188
all 1189
all 1190
* 394 5
+ 142 1192
* 394 1
+ 127 1194
= 1193 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
+ 127 1192
+ 17 1194
= 1203 1204
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
= 1193 1204
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
imp 1211 1218
imp 1202 1219
all 1220
all 1221
all 1222
all 1223
* 142 5
+ 127 1225
* 142 1
+ 17 1227
= 1226 1228
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
+ 17 1225
+ 127 1227
= 1236 1237
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1235 1244
all 1245
all 1246
all 1247
= 1227 127
imp 1249 89
all 1250
imp 1251 89
imp 1235 1211
imp 1252 1253
all 1254
all 1255
all 1256
all 1257
imp 1188 1184
all 1259
all 1260
imp 527 879
imp 446 1262
all 1263
imp 298 1262
all 1265
imp 1264 1266
imp 1235 1267
all 1268
all 1269
all 1270
imp 1104 1124
= 7 142
imp 1273 89
all 1274
imp 1275 89
+ 378 1
= 1277 142
imp 1278 89
imp 1276 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 523 1284
imp 1285 89
imp 1272 1286
imp 1287 89
imp 1094 1288
all 1289
all 1290
all 1291
all 1292
imp 1124 206
imp 255 1097
imp 1295 89
imp 1294 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
all 1301
all 1302
= 695 394
imp 1304 89
all 1305
imp 1306 89
* 142 127
+ 1308 17
= 1309 394
imp 1310 89
imp 1307 1311
imp 1312 89
= 7 394
imp 1314 89
all 1315
imp 1316 89
+ 1225 1
= 1318 394
imp 1319 89
imp 1317 1320
imp 1321 89
= 127 5
= 17 1
imp 1324 89
imp 1323 1325
imp 1326 89
imp 1322 1327
imp 1313 1328
all 1329
all 1330
all 1331
all 1332
all 1333
all 1334
imp 1118 1094
imp 1288 1336
imp 523 1337
all 1338
all 1339
all 1340
all 1341
imp 1118 1091
imp 1288 1343
all 1344
all 1345
all 1346
all 1347
+ 142 268
= 1176 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1138 1356
all 1357
all 1358
all 1359
* 5 542
s 1361
+ 1362 1
= 1363 815
imp 1364 89
all 1365
imp 1366 89
+ 820 1361
= 142 1368
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
imp 1367 1373
imp 1374 89
imp 355 1375
imp 978 1376
all 1377
all 1378
= 695 791
imp 1380 89
all 1381
imp 1382 89
+ 796 127
= 17 1384
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
imp 1383 1389
imp 1390 89
imp 1391 89
imp 1379 1392
imp 1393 89
imp 1394 89
imp 804 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
imp 1403 879
all 1404
all 1405
= 695 1055
imp 1407 89
all 1408
imp 1409 89
+ 1060 127
= 17 1411
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
imp 1410 1416
imp 1417 89
imp 1418 89
imp 1049 1419
imp 1420 89
imp 1421 89
imp 804 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
* 5 720
s 1431
+ 1432 1
= 1433 815
imp 1434 89
all 1435
imp 1436 89
+ 820 1431
= 142 1438
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
imp 1437 1443
imp 1444 89
imp 355 1445
imp 808 1446
all 1447
all 1448
imp 1449 848
imp 1450 89
imp 1451 89
imp 804 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
* 1 127
= 5 1461
imp 1462 89
imp 1460 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 1430 1468
all 1469
all 1470
all 1471
= 592 834
imp 1473 89
all 1474
imp 1475 89
+ 839 142
= 17 1477
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
imp 1476 1482
imp 1483 89
imp 1484 89
imp 1449 1485
imp 1486 89
imp 1487 89
imp 804 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 1460 119
imp 1496 1497
all 1498
all 1499
all 1500
all 1501
* 5 753
s 1503
+ 1504 1
= 1505 815
imp 1506 89
all 1507
imp 1508 89
+ 820 1503
= 142 1510
imp 1511 89
all 1512
imp 1513 89
imp 1514 89
imp 1509 1515
imp 1516 89
imp 355 1517
imp 713 1518
all 1519
all 1520
imp 1521 1030
imp 1522 89
imp 1523 89
imp 804 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
+ 720 542
= 184 1533
imp 1534 89
all 1535
imp 1536 89
imp 1537 1518
all 1538
all 1539
* 394 127
s 1541
+ 1542 1
+ 542 142
s 1544
* 1545 5
s 1546
= 1543 1547
imp 1548 89
all 1549
imp 1550 89
* 1 1547
+ 1552 1541
= 17 1553
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 1551 1558
imp 1559 89
imp 1560 89
imp 1540 1561
imp 1562 89
imp 1563 89
imp 804 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1532 1572
all 1573
all 1574
imp 1041 1575
all 1576
all 1577
all 1578
imp 207 123
imp 1188 1580
all 1581
all 1582
= 48 5
imp 1584 89
all 1585
imp 1586 89
imp 1587 206
all 1588
imp 298 119
imp 1188 1590
all 1591
all 1592
= 59 51
imp 1594 89
all 1595
imp 1596 89
imp 1597 879
all 1598
* 127 142
+ 1600 69
+ 51 70
= 1601 1602
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1609 1146
all 1610
all 1611
all 1612
= 184 720
imp 1614 89
all 1615
imp 1616 89
imp 1617 1518
all 1618
all 1619
* 1042 5
s 1621
= 695 1622
imp 1623 89
all 1624
imp 1625 89
* 1 1622
+ 1627 127
= 17 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
imp 1626 1633
imp 1634 89
imp 1635 89
imp 1620 1636
imp 1637 89
imp 1638 89
imp 804 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
* 549 5
+ 17 1648
* 549 1
+ 51 1650
= 1649 1651
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
imp 1647 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 713 1446
all 1665
all 1666
imp 1667 1030
imp 1668 89
imp 1669 89
imp 804 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
= 59 542
imp 1679 89
all 1680
imp 1681 89
imp 1682 1144
all 1683
imp 1678 1684
imp 405 1685
imp 1664 1686
all 1687
all 1688
all 1689
all 1690
all 1691
= 789 5
imp 1693 89
all 1694
imp 1695 89
imp 879 89
= 1 5
imp 1697 1698
imp 298 1699
all 1700
imp 1701 89
imp 1696 1702
imp 1703 89
imp 1704 89
imp 1698 89
imp 1706 89
imp 1697 1707
imp 1708 89
imp 1709 89
imp 298 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1705 1715
imp 1696 1716
all 1717
imp 1124 89
imp 207 1719
imp 1188 1720
all 1721
all 1722
imp 409 89
imp 1696 1724
imp 1725 89
imp 1726 89
imp 298 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 1705 1732
imp 1696 1733
all 1734
* 313 549
s 1736
= 7 1737
imp 1738 89
all 1739
imp 1740 89
* 1 1737
+ 1742 5
= 720 1743
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
imp 1741 1748
imp 1749 89
= 1 394
= 5 142
imp 1751 1752
imp 1751 89
imp 1754 119
imp 1755 89
imp 1753 1756
imp 1757 89
imp 1758 89
imp 1750 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 409 1767
all 1768
* 313 753
s 1770
= 7 1771
imp 1772 89
all 1773
imp 1774 89
* 1 1771
+ 1776 5
= 809 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1775 1782
imp 1783 89
= 1 549
= 5 542
imp 1785 1786
imp 1785 89
imp 1788 119
imp 1789 89
imp 1787 1790
imp 1791 89
imp 1792 89
imp 1784 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
imp 355 1798
imp 541 1799
all 1800
all 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1769 1808
all 1809
all 1810
all 1811
all 1812
all 1813
= 142 127
imp 1815 1125
imp 1815 89
imp 1817 1698
imp 1818 89
imp 1816 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
all 1824
all 1825
all 1826
all 1827
all 1808
all 1829
all 1830
all 1831
all 1832
= 128 142
imp 1834 89
all 1835
imp 1836 89
= 25 142
imp 1838 89
all 1839
imp 1840 89
= 5 17
imp 1842 89
= 5 127
imp 1844 1125
imp 1844 89
imp 1846 1698
imp 1847 89
imp 1845 1848
imp 1849 89
imp 1850 1276
imp 1843 1851
imp 1841 1852
imp 1837 1853
all 1854
all 1855
all 1856
all 1857
= 17 127
imp 1859 89
= 17 142
imp 1861 1105
imp 1861 89
imp 1863 1125
imp 1864 89
imp 1862 1865
imp 1866 89
imp 1752 1105
imp 1752 89
imp 1869 1698
imp 1870 89
imp 1868 1871
imp 1872 89
imp 1873 37
imp 1867 1874
imp 1846 1875
imp 1860 1876
all 1877
all 1878
all 1879
all 1880
all 1881
= 184 593
imp 1883 89
all 1884
imp 1885 89
= 7 591
imp 1887 89
all 1888
imp 1889 89
imp 762 1890
imp 1886 1891
all 1892
all 1893
= 695 1042
imp 1895 89
all 1896
imp 1897 89
* 183 753
s 1899
= 7 1900
imp 1901 89
all 1902
imp 1903 89
* 1 1900
+ 1905 5
= 809 1906
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
imp 1904 1911
imp 1912 89
imp 1913 37
imp 1784 1914
imp 1046 1915
imp 1898 1916
all 1917
all 1918
all 1919
* 313 542
s 1921
= 7 1922
imp 1923 89
all 1924
imp 1925 89
* 1 1922
+ 1927 5
= 549 1928
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
imp 1926 1933
imp 1934 89
= 1 142
imp 1936 1844
imp 1936 89
imp 1938 119
imp 1939 89
imp 1937 1940
imp 1941 89
imp 1942 89
imp 1784 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 558 1948
imp 541 1949
all 1950
all 1951
imp 558 1276
imp 541 1953
all 1954
all 1955
= 695 542
imp 1957 89
all 1958
imp 1959 89
imp 729 37
imp 1750 1961
imp 713 1962
imp 1960 1963
all 1964
all 1965
all 1966
imp 1967 89
imp 1956 1968
imp 1969 89
imp 1952 1970
imp 1935 1971
imp 1920 1972
imp 1894 1973
all 1974
all 1975
all 1976
all 1977
all 1978
all 1979
all 1980
= 7 753
imp 1982 89
all 1983
imp 1984 89
imp 355 1985
imp 541 1986
all 1987
all 1988
imp 777 37
imp 654 1990
imp 713 1991
imp 1960 1992
all 1993
all 1994
all 1995
= 128 549
imp 1997 89
all 1998
imp 1999 89
imp 1996 2000
imp 1989 2001
all 2002
all 2003
all 2004
= 7 1042
imp 2006 89
all 2007
imp 2008 89
imp 355 2009
imp 1886 2010
all 2011
all 2012
imp 1046 1991
imp 1898 2014
all 2015
all 2016
all 2017
= 695 591
imp 2019 89
all 2020
imp 2021 89
imp 2018 2022
imp 2013 2023
imp 2005 2024
all 2025
all 2026
all 2027
all 2028
= 7 542
imp 2030 89
all 2031
imp 2032 89
imp 355 2033
imp 541 2034
all 2035
all 2036
imp 1996 1837
imp 2037 2038
all 2039
all 2040
all 2041
all 2042
* 6 394
s 2044
= 184 2045
imp 2046 89
all 2047
imp 2048 89
* 1 2045
+ 2050 17
= 542 2051
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
imp 2049 2056
imp 2057 89
imp 2058 89
imp 1276 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
= 695 17
imp 2066 89
all 2067
imp 2068 89
imp 2065 2069
imp 409 2070
imp 1967 2071
imp 1956 2072
all 2073
all 2074
all 2075
all 2076
all 2077
imp 777 453
imp 770 2079
all 2080
all 2081
= 695 142
imp 2083 89
all 2084
imp 2085 89
= 184 142
imp 2087 89
all 2088
imp 2089 89
= 7 414
imp 2091 89
all 2092
imp 2093 89
* 1 414
+ 2095 5
= 542 2096
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 2094 2101
imp 2102 89
= 7 411
imp 2104 89
all 2105
imp 2106 89
* 1 411
+ 2108 5
= 542 2109
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
imp 2107 2114
imp 2115 89
imp 2116 37
imp 2103 2117
imp 2090 2118
imp 2086 2119
all 2120
all 2121
all 2122
= 184 455
imp 2124 89
all 2125
imp 2126 89
* 1 455
+ 2128 17
= 394 2129
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
imp 2127 2134
imp 2135 89
imp 2136 89
imp 453 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 409 2142
all 2143
imp 2123 2144
imp 2082 2145
all 2146
all 2147
all 2148
imp 201 89
imp 2150 219
all 2151
all 2152
+ 17 1192
+ 51 1194
= 2154 2155
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
imp 1041 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
* 542 5
+ 17 2169
* 542 1
+ 51 2171
= 2170 2172
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
imp 1678 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 1532 1659
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
imp 409 2191
imp 259 2192
all 2193
imp 2194 89
imp 2185 2195
imp 2196 89
imp 2197 89
imp 219 2198
imp 2199 89
imp 2200 89
imp 259 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 2168 2206
imp 259 2207
all 2208
all 2209
all 2210
+ 161 1192
+ 378 1194
= 2212 2213
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 1202 2220
all 2221
all 2222
all 2223
all 2224
imp 1460 2180
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
+ 549 542
= 184 2231
imp 2232 89
all 2233
imp 2234 89
imp 2235 1446
all 2236
all 2237
+ 394 142
s 2239
* 2240 5
s 2241
= 695 2242
imp 2243 89
all 2244
imp 2245 89
* 1 2242
+ 2247 127
= 17 2248
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
imp 2246 2253
imp 2254 89
imp 2255 89
imp 2238 2256
imp 2257 89
imp 2258 89
imp 804 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 2180
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 2185
imp 2230 2273
all 2274
all 2275
all 2276
all 2277
+ 17 268
= 1176 2279
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
all 2286
all 2287
* 17 142
+ 2289 1192
* 17 127
+ 2291 1194
= 2290 2292
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 1202 2299
all 2300
all 2301
all 2302
all 2303
+ 394 2169
+ 142 2171
= 2305 2306
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
+ 127 2169
+ 17 2171
= 2314 2315
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
+ 1541 2169
+ 161 2171
= 2323 2324
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2322 2331
imp 2313 2332
all 2333
all 2334
all 2335
all 2336
all 2337
imp 2185 2272
imp 2230 2339
all 2340
all 2341
all 2342
all 2343
* 549 542
= 184 2345
imp 2346 89
all 2347
imp 2348 89
imp 2349 1446
all 2350
all 2351
* 394 142
s 2353
* 2354 5
s 2355
= 695 2356
imp 2357 89
all 2358
imp 2359 89
* 1 2356
+ 2361 127
= 17 2362
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
imp 2360 2367
imp 2368 89
imp 2369 89
imp 2352 2370
imp 2371 89
imp 2372 89
imp 804 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2381 2180
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
all 2386
imp 2168 2387
all 2388
all 2389
all 2390
imp 453 2191
imp 259 2392
all 2393
imp 2185 1188
imp 2394 2395
imp 2230 2396
imp 255 2397
all 2398
all 2399
all 2400
all 2401
imp 1188 1165
imp 272 2403
all 2404
all 2405
all 2406
* 0 0
+ 2408 1
= 2409 0
imp 2410 89
all 2411
imp 2412 89
* 51 51
= 246 2414
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
imp 2413 2419
imp 2420 89
s 369
+ 2422 1
* 6 6
= 2423 2424
imp 2425 89
all 2426
imp 2427 89
all 2428
+ 369 1
= 2430 369
imp 2431 89
all 2432
imp 2433 89
imp 2428 89
imp 2434 2435
imp 2436 89
all 2437
= 2430 17
imp 2439 89
all 2440
imp 2441 89
= 184 2424
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 2442 2447
imp 2448 89
= 2430 313
imp 2450 89
all 2451
imp 2452 89
s 313
+ 2454 1
= 2455 2424
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
imp 2453 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 2449 2465
all 2466
all 2467
imp 2449 89
all 2469
imp 2470 89
all 2471
= 5 51
imp 2473 89
imp 202 1705
imp 2474 2475
imp 1188 2476
all 2477
all 2478
= 789 17
imp 2480 89
all 2481
imp 2482 89
imp 201 1705
imp 2483 2484
imp 1188 2485
all 2486
all 2487
= 592 127
imp 2489 89
all 2490
imp 2491 89
s 161
+ 2493 1
= 2494 163
imp 2495 89
all 2496
imp 2497 89
imp 123 2498
imp 255 2499
imp 2492 2500
all 2501
all 2502
all 2503
all 2504
= 7 369
imp 2506 89
all 2507
imp 2508 89
imp 1696 2509
all 2510
imp 2449 409
imp 2483 2512
all 2513
all 2514
all 2512
imp 1696 2516
all 2517
* 17 17
+ 2519 1
= 2520 127
imp 2521 89
all 2522
imp 2523 89
= 2430 127
imp 2525 89
all 2526
imp 2527 89
= 695 2424
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
imp 2528 2533
imp 2534 89
imp 2535 123
imp 2524 2536
all 2537
all 2538
all 2539
all 2536
imp 298 89
imp 2541 2542
imp 1696 2543
all 2544
imp 2545 89
imp 1696 2546
imp 2547 89
imp 1704 2548
imp 2548 1704
imp 2550 89
imp 2549 2551
imp 2552 89
all 2553
imp 446 89
imp 219 2555
imp 1696 2556
all 2557
imp 1697 1125
imp 446 2559
all 2560
imp 2561 89
imp 2483 2562
imp 2563 89
imp 2558 2564
imp 2446 2565
imp 2483 2566
all 2567
all 2568
= 789 788
imp 2570 89
all 2571
imp 2572 89
= 59 788
imp 2574 89
all 2575
imp 2576 89
= 1 788
imp 1697 2578
imp 2577 2579
all 2580
imp 2581 89
imp 2573 2582
imp 2583 89
imp 1704 2542
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 1697 2589
all 2590
imp 1704 259
all 2592
= 789 127
imp 2594 89
all 2595
imp 2596 89
imp 1697 1105
imp 527 2598
all 2599
imp 2600 89
imp 2597 2601
imp 2602 89
= 268 394
imp 2604 89
all 2605
imp 2606 89
= 1277 394
imp 2608 89
imp 1276 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 523 2614
imp 2615 89
imp 1272 2616
imp 2617 89
imp 713 829
all 2619
all 2620
imp 2621 1030
imp 2622 89
imp 2623 89
imp 804 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
+ 51 862
= 861 2633
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
imp 2632 2641
imp 2618 2642
imp 2607 2643
imp 2603 2644
all 2645
all 2646
all 2647
imp 2185 89
imp 409 2649
imp 259 2650
imp 2648 2651
imp 2230 2652
all 2653
all 2654
all 2655
all 2656
+ 17 142
+ 2658 1192
+ 17 127
+ 2660 1194
= 2659 2661
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2668 1202
all 2669
all 2670
all 2671
all 2672
imp 1202 2668
all 2674
all 2675
all 2676
all 2677
+ 127 17
+ 2679 1227
= 1226 2680
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 1165
imp 1165 2687
imp 2689 89
imp 2688 2690
imp 2691 89
all 2692
all 2693
all 2694
= 1227 5
imp 2696 89
all 2697
imp 2698 89
imp 1202 2699
imp 2699 1202
imp 2701 89
imp 2700 2702
imp 2703 89
imp 120 2704
all 2705
all 2706
all 2707
all 2708
+ 1050 2169
+ 1600 2171
= 2710 2711
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
= 2171 163
imp 2719 89
all 2720
imp 2721 89
imp 2722 1188
all 2723
+ 394 69
+ 142 70
= 2725 2726
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
imp 2724 2733
imp 2718 2734
all 2735
all 2736
all 2737
all 2738
all 2739
imp 298 298
imp 102 2741
all 2742
imp 2743 89
imp 92 2744
imp 2745 89
imp 2746 89
imp 102 2747
imp 2748 89
all 2749
imp 446 298
imp 527 2751
all 2752
imp 2753 89
imp 298 2754
imp 2755 89
imp 2756 89
imp 446 2757
imp 2758 89
imp 527 298
imp 446 2760
all 2761
imp 2762 89
imp 446 2763
imp 2764 89
imp 2765 89
imp 298 2766
imp 2767 89
imp 2759 2768
all 2769
all 2770
all 2771
imp 398 298
imp 527 2773
all 2774
imp 2775 89
imp 527 2776
imp 2777 89
imp 2778 89
imp 446 2779
imp 2780 89
imp 446 2773
all 2782
imp 2783 89
imp 527 2784
imp 2785 89
imp 2786 89
imp 298 2787
imp 2788 89
imp 2781 2789
imp 1202 2790
all 2791
all 2792
all 2793
all 2794
= 127 0
imp 2796 1842
+ 1227 17
= 2798 127
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
imp 2090 2803
imp 2804 89
imp 389 2805
imp 2806 89
imp 2797 2807
imp 2808 89
imp 398 2760
all 2810
imp 2811 89
imp 446 2812
imp 2813 89
imp 2814 89
imp 527 2815
imp 2816 89
imp 2789 2817
imp 2809 2818
all 2819
all 2820
all 2821
all 2822
imp 2759 89
all 2824
imp 2825 89
imp 405 2826
all 2827
all 2828
all 2829
all 2826
all 2831
* 378 1
= 2833 163
imp 2834 89
all 2835
imp 2836 89
imp 1188 2837
all 2838
all 2839
all 2840
imp 1104 89
imp 2837 1188
imp 2842 2843
all 2844
all 2845
all 2846
= 268 142
imp 2848 89
all 2849
imp 2850 89
imp 398 527
imp 1682 2852
all 2853
imp 2854 89
imp 2851 2855
imp 2856 89
imp 2857 89
imp 2607 2858
imp 2859 89
* 17 394
= 59 2861
imp 2862 89
all 2863
imp 2864 89
= 59 2289
imp 2866 89
all 2867
imp 2868 89
= 59 2291
imp 2870 89
all 2871
imp 2872 89
imp 2869 2873
imp 2865 2874
imp 2860 2875
all 2876
all 2877
all 2878
all 2879
all 2880
imp 119 1188
all 2882
all 2883
= 55 17
imp 2885 89
all 2886
imp 2887 89
imp 298 1597
imp 446 2889
all 2890
imp 2891 89
imp 97 2892
imp 2893 89
imp 2894 89
imp 2888 2895
imp 2896 89
imp 1146 2897
all 2898
all 2899
= 59 378
imp 2901 89
all 2902
imp 2903 89
imp 2904 446
imp 446 2904
imp 2906 89
imp 2905 2907
imp 2908 89
imp 1149 2909
all 2910
all 2911
all 2912
imp 398 1144
all 2914
imp 2299 1202
imp 2915 2916
all 2917
all 2918
all 2919
all 2920
= 184 809
imp 2922 89
all 2923
imp 2924 89
v n11
* 5 2926
s 2927
+ 2928 1
= 2929 815
imp 2930 89
all 2931
imp 2932 89
+ 820 2927
= 142 2934
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
imp 2933 2939
imp 2940 89
imp 355 2941
imp 2925 2942
all 2943
all 2944
s 720
* 2946 5
s 2947
= 695 2948
imp 2949 89
all 2950
imp 2951 89
* 1 2948
+ 2953 127
= 17 2954
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
imp 2952 2959
imp 2960 89
imp 2961 89
imp 2945 2962
imp 2963 89
imp 2964 89
imp 804 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
* 753 5
+ 17 2974
* 753 1
+ 51 2976
= 2975 2977
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
imp 2973 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
= 268 720
imp 2991 89
all 2992
imp 2993 89
= 1277 720
imp 2995 89
imp 1276 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 523 3001
imp 3002 89
imp 1272 3003
imp 3004 89
v n13
* 5 3006
s 3007
+ 3008 1
= 3009 815
imp 3010 89
all 3011
imp 3012 89
+ 820 3007
= 142 3014
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
imp 3013 3019
imp 3020 89
imp 355 3021
imp 713 3022
all 3023
all 3024
imp 3025 1030
imp 3026 89
imp 3027 89
imp 804 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
* 2926 5
+ 17 3037
* 2926 1
+ 51 3039
= 3038 3040
imp 3041 89
all 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3036 3048
imp 3005 3049
imp 2994 3050
imp 2603 3051
all 3052
all 3053
all 3054
= 592 394
imp 3056 89
all 3057
imp 3058 89
imp 1617 829
all 3060
all 3061
= 592 1622
imp 3063 89
all 3064
imp 3065 89
+ 1627 142
= 17 3067
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
imp 3066 3072
imp 3073 89
imp 3074 89
imp 3062 3075
imp 3076 89
imp 3077 89
imp 804 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
+ 127 860
+ 17 862
= 3087 3088
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
= 127 17
imp 3095 3096
imp 859 3097
imp 3086 3098
imp 1307 3099
imp 3059 3100
imp 3055 3101
imp 2990 3102
all 3103
all 3104
all 3105
all 3106
all 3107
all 3108
all 3109
imp 808 2942
all 3111
all 3112
imp 3113 848
imp 3114 89
imp 3115 89
imp 804 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
+ 313 2976
= 2975 3125
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
= 59 753
imp 3133 89
all 3134
imp 3135 89
imp 3136 880
all 3137
imp 3138 89
imp 713 3139
imp 3140 89
imp 3141 89
imp 3132 3142
imp 3143 89
imp 3144 89
imp 3124 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 355 3150
imp 541 3151
all 3152
all 3153
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
all 3158
imp 808 1518
all 3160
all 3161
imp 3162 848
imp 3163 89
imp 3164 89
imp 804 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
+ 313 1650
= 1649 3174
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
= 59 549
imp 3182 89
all 3183
imp 3184 89
imp 3185 880
all 3186
imp 3187 89
imp 2090 3188
imp 3189 89
imp 3190 89
imp 3181 3191
imp 3192 89
imp 3193 89
imp 3173 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 409 3202
all 3203
imp 541 3139
imp 3205 89
imp 3206 89
imp 3132 3207
imp 3208 89
imp 3209 89
imp 3124 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 409 3218
all 3219
imp 808 3022
all 3221
all 3222
imp 3223 848
imp 3224 89
imp 3225 89
imp 804 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
+ 313 3039
= 3038 3235
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
= 59 2926
imp 3243 89
all 3244
imp 3245 89
imp 3246 880
all 3247
imp 3248 89
imp 808 3249
imp 3250 89
imp 3251 89
imp 3242 3252
imp 3253 89
imp 3254 89
imp 3234 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 355 3260
imp 541 3261
all 3262
all 3263
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3220 3270
all 3271
imp 541 948
imp 3273 89
imp 3274 89
imp 941 3275
imp 3276 89
imp 3277 89
imp 859 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
imp 409 3286
all 3287
* 900 5
+ 17 3289
* 900 1
+ 313 3291
= 3290 3292
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
= 59 900
imp 3300 89
all 3301
imp 3302 89
imp 3303 880
all 3304
imp 3305 89
imp 808 3306
imp 3307 89
imp 3308 89
imp 3299 3309
imp 3310 89
imp 3311 89
imp 930 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 355 3317
imp 541 3318
all 3319
all 3320
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 3288 3327
all 3328
all 3329
hyp
spec 973 17 3331
spec 3330 5 3332
spec 3272 1 3333
spec 970 1 3334
imp 1678 89
all 3336
imp 1532 89
all 3338
imp 3339 89
spec 1088 17 3331
spec 3340 1 3341
imp 3062 1636
imp 3343 89
imp 3344 89
imp 804 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3353 889
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
= 394 0
imp 3362 1698
= 246 542
imp 3364 89
all 3365
imp 3366 89
+ 2171 5
= 3368 17
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
imp 2033 3373
imp 3374 89
imp 3367 3375
imp 3376 89
imp 3363 3377
imp 3378 89
imp 3379 89
all 3380
spec 1142 1 3331
spec 1141 142 3382
= 184 753
imp 3384 89
all 3385
imp 3386 89
imp 3387 2942
all 3388
all 3389
s 549
* 3391 5
s 3392
= 695 3393
imp 3394 89
all 3395
imp 3396 89
* 1 3393
+ 3398 127
= 17 3399
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
imp 3397 3404
imp 3405 89
imp 3406 89
imp 3390 3407
imp 3408 89
imp 3409 89
imp 804 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3418 3145
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 3185 1144
all 3427
spec 213 1 3331
mp 207 3429 3331
imp 2925 916
all 3431
all 3432
imp 3433 2962
imp 3434 89
imp 3435 89
imp 804 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 954
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
spec 3450 1 3331
+ 593 1
= 3454 1622
imp 3455 89
all 3456
imp 3457 89
+ 1627 394
= 17 3459
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
imp 3458 3464
imp 3465 89
imp 3466 89
imp 3062 3467
imp 3468 89
imp 3469 89
imp 804 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
+ 142 860
+ 183 862
= 3479 3480
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
= 59 183
imp 3488 89
all 3489
imp 3490 89
imp 3491 879
imp 874 3492
all 3493
imp 3494 89
imp 1317 3495
imp 3496 89
imp 3497 89
imp 3487 3498
imp 3499 89
imp 3500 89
imp 3478 3501
imp 3502 89
spec 3421 17 3331
mp 3478 3331 3331
+ 394 2974
+ 17 2976
= 3506 3507
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
+ 142 862
= 3087 3515
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
+ 142 2974
= 3523 3507
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
+ 142 2976
= 2975 3531
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3530 3538
+ 127 931
+ 17 933
= 3540 3541
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
+ 127 933
= 932 3549
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 3548 3556
all 3557
spec 1247 542 3331
spec 3558 5 3559
spec 3539 17 3560
= 542 0
imp 3562 1842
= 246 549
imp 3564 89
all 3565
imp 3566 89
+ 1650 17
= 3568 127
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
imp 808 3573
imp 3574 89
imp 3567 3575
imp 3576 89
imp 3563 3577
imp 3578 89
= 549 0
imp 3580 1105
= 246 720
imp 3582 89
all 3583
imp 3584 89
= 7 720
imp 3586 89
all 3587
imp 3588 89
+ 862 5
= 3590 142
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
imp 3589 3595
imp 3596 89
imp 3585 3597
imp 3598 89
imp 3581 3599
imp 3600 89
+ 394 2976
= 2975 3602
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3601 3609
imp 1124 1936
= 1127 394
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
imp 409 3616
imp 3617 89
imp 255 3618
imp 3619 89
imp 3611 3620
imp 3621 89
+ 542 268
= 1176 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3622 3630
all 3631
spec 1359 17 3331
spec 3632 542 3633
spec 3610 5 3634
mp 3579 3635 3331
mp 3522 3561 3636
subst 3514 5 208 3331 3637
mp 3487 3331 3638
s 6
+ 3640 1
= 3641 593
imp 3642 89
all 3643
imp 3644 89
+ 813 1
= 3646 6
imp 3647 89
all 3648
imp 3649 89
imp 3650 201
spec 282 208 3331
spec 3651 142 3652
= 3646 5
imp 3654 89
all 3655
imp 3656 89
subst 3589 5 208 3331 3331
subst 3657 542 591 3331 3658
mp 3645 3653 3659
mp 1317 3331 3660
imp 3136 1144
all 3662
subst 3663 5 208 3331 3331
mp 3494 3661 3664
intro 3665
mp 3497 3639 3666
intro 3667
mp 3500 3505 3668
intro 3669
mp 3503 3504 3670
intro 3671
mp 3423 3453 3672
intro 3673
mp 3452 3331 3674
intro 3675
gen 3676
mp 211 3430 3677
intro 3678
dne 3679
intro 3680
= 394 51
= 51 394
= 789 542
imp 3684 89
all 3685
imp 3686 89
= 51 1
imp 3688 89
imp 1696 3689
spec 204 51 3331
spec 3690 394 3691
= 1 542
refl 394
law 3694
subst 3693 394 313 3331 3695
= 789 6
imp 3697 89
all 3698
imp 3699 89
imp 259 3700
spec 190 51 3331
spec 3701 127 3702
mp 389 3703 3331
subst 1696 313 394 3696 3704
mp 3687 3692 3705
subst 3693 394 51 3331 3695
mp 3683 3706 3707
intro 3708
= 2171 5
imp 3710 89
all 3711
imp 3712 89
= 2171 542
imp 3714 89
all 3715
imp 3716 89
spec 3427 394 3331
spec 92 394 3331
mp 3717 3718 3719
= 1650 5
imp 3721 89
all 3722
imp 3723 89
refl 1
law 3725
subst 1698 1 0 3331 3726
spec 102 394 3331
subst 3724 0 1 3727 3728
mp 3713 3720 3729
mp 3682 3709 3730
intro 3731
mp 207 3681 3732
intro 3733
mp 3376 3331 3331
intro 3735
intro 3736
mp 3378 3331 3737
intro 3738
dne 3739
spec 250 127 3331
subst 259 313 394 3696 3741
mp 3367 3740 3742
mp 2033 3331 3331
intro 3744
intro 3745
mp 3374 3743 3746
intro 3747
dne 3748
mp 2033 3734 3749
intro 3750
imp 3185 879
imp 298 3752
all 3753
spec 1151 1 3331
spec 1150 394 3755
imp 446 3752
all 3757
+ 127 1648
+ 17 1650
= 3759 3760
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
= 3479 3088
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 874 879
imp 527 3775
all 3776
imp 298 3775
all 3778
imp 3777 3779
imp 3774 3780
+ 127 2974
= 3782 3507
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3136 879
imp 446 3790
all 3791
imp 298 3790
all 3793
imp 3792 3794
imp 3789 3795
all 3796
spec 1270 394 3331
spec 3797 5 3798
spec 3781 1 3799
+ 127 1650
= 1649 3801
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
+ 127 862
= 861 3809
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 3095 3816
+ 127 2976
= 2975 3818
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3789 3825
all 3826
spec 1247 394 3331
spec 3827 1 3828
spec 3817 5 3829
imp 3562 1125
= 7 549
imp 3832 89
all 3833
imp 3834 89
+ 1650 5
= 3836 127
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
imp 3835 3841
imp 3842 89
imp 3567 3843
imp 3844 89
imp 3831 3845
imp 3846 89
= 861 3515
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
imp 3847 3854
imp 1124 1105
= 1127 142
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
imp 409 3861
imp 3862 89
imp 255 3863
imp 3864 89
imp 3856 3865
imp 3866 89
+ 394 268
= 1176 3868
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3867 3875
all 3876
spec 1359 5 3331
spec 3877 394 3878
spec 3855 1 3879
mp 3379 3880 3331
mp 3808 3830 3881
mp 3767 3800 3882
imp 3185 1147
all 3884
imp 874 1144
all 3886
imp 3887 3779
spec 1151 394 3331
spec 3888 5 3889
imp 3162 1485
imp 3891 89
imp 3892 89
imp 804 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3387 829
all 3902
all 3903
imp 3904 3407
imp 3905 89
imp 3906 89
imp 804 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 2641
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
= 143 394
imp 3921 89
all 3922
imp 3923 89
imp 3353 3887
imp 3924 3925
imp 2990 3926
= 184 2926
imp 3928 89
all 3929
imp 3930 89
imp 3931 916
all 3932
all 3933
s 753
* 3935 5
s 3936
= 695 3937
imp 3938 89
all 3939
imp 3940 89
* 1 3937
+ 3942 127
= 17 3943
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
imp 3941 3948
imp 3949 89
imp 3950 89
imp 3934 3951
imp 3952 89
imp 3953 89
imp 804 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
+ 51 933
= 932 3963
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
imp 3962 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
= 25 542
imp 3977 89
all 3978
imp 3979 89
imp 713 2942
all 3981
all 3982
imp 3983 1030
imp 3984 89
imp 3985 89
imp 804 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 3994 3663
imp 3980 3995
imp 3976 3996
all 3997
imp 1617 3022
all 3999
all 4000
imp 4001 1636
imp 4002 89
imp 4003 89
imp 804 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 4012 3048
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 713 916
all 4018
all 4019
imp 4020 1030
imp 4021 89
imp 4022 89
imp 804 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 945 1144
all 4032
imp 4031 4033
imp 405 4034
imp 4017 4035
all 4036
all 4037
+ 51 3291
= 3290 4039
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
imp 1647 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 3246 1144
all 4053
imp 1678 4054
imp 405 4055
imp 4052 4056
all 4057
all 4058
all 4059
spec 1691 394 3331
spec 4060 142 4061
spec 4038 127 4062
spec 3998 17 4063
spec 3927 5 4064
mp 3920 4065 3331
= 128 313
imp 4067 89
all 4068
imp 4069 89
= 143 591
imp 4071 89
all 4072
imp 4073 89
= 592 5
imp 4075 89
all 4076
imp 4077 89
imp 4078 665
imp 4074 4079
+ 394 1
= 4081 17
imp 4082 89
all 4083
imp 4084 89
= 4081 5
imp 4086 89
all 4087
imp 4088 89
imp 123 4089
imp 4085 4090
all 4091
spec 140 17 3331
spec 4092 183 4093
spec 4080 127 4094
spec 117 17 3331
mp 4070 4095 4096
mp 2086 4097 3331
mp 1837 4066 4098
mp 3901 4099 3331
mp 3885 3890 4100
mp 3758 3883 4101
mp 3754 3756 4102
mp 3428 3751 4103
mp 3426 3331 4104
intro 4105
gen 4106
mp 3381 3383 4107
intro 4108
dne 4109
mp 3361 3331 4110
intro 4111
gen 4112
mp 3337 3342 4113
intro 4114
dne 4115
intro 4116
gen 4117
mp 3204 3335 4118
imp 2033 89
imp 1696 4120
imp 4121 89
imp 4122 89
imp 1682 4123
imp 4124 89
imp 4125 89
all 4126
= 789 394
imp 4128 89
all 4129
imp 4130 89
imp 1697 1751
imp 1682 4132
all 4133
imp 4134 89
imp 4131 4135
imp 4136 89
imp 4137 89
spec 1734 142 3331
refl 142
law 4140
subst 1751 142 183 3331 4141
spec 3701 17 3702
mp 523 4143 3331
subst 1696 183 142 4142 4144
mp 4131 4139 4145
mp 4138 4146 3331
= 0 1
imp 4148 89
imp 259 4149
spec 204 0 3331
spec 4150 1 4151
= 246 788
imp 4153 89
all 4154
imp 4155 89
imp 1696 259
imp 4156 4157
imp 123 259
imp 255 4159
all 4160
spec 140 51 3331
spec 4161 788 4162
spec 4158 1 4163
spec 250 51 3331
mp 4156 4164 4165
mp 1696 4166 3331
mp 259 4152 4167
mp 4148 4168 3727
intro 4169
mp 207 3429 4170
imp 2033 2137
imp 4172 89
imp 4173 89
all 4174
imp 3835 2059
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 2033 4180
= 695 720
imp 4182 89
all 4183
imp 4184 89
imp 558 37
imp 1935 4186
imp 1617 4187
imp 4185 4188
all 4189
all 4190
all 4191
imp 2116 3835
imp 808 4193
all 4194
all 4195
imp 558 453
imp 770 4197
all 4198
all 4199
imp 2090 1962
imp 2086 4201
all 4202
all 4203
all 4204
* 6 542
s 4206
= 184 4207
imp 4208 89
all 4209
imp 4210 89
* 1 4207
+ 4212 17
= 549 4213
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
imp 4211 4218
imp 4219 89
imp 4220 89
imp 453 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 409 4226
all 4227
imp 4205 4228
imp 4200 4229
= 720 673
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
imp 671 4235
imp 4236 89
imp 4237 453
imp 770 4238
all 4239
all 4240
= 753 2096
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
imp 2094 4246
imp 4247 89
= 753 2109
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
imp 2107 4253
imp 4254 89
imp 4255 37
imp 4248 4256
imp 2090 4257
imp 2086 4258
all 4259
all 4260
all 4261
= 720 2129
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
imp 2127 4267
imp 4268 89
imp 4269 89
imp 453 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 409 4275
all 4276
imp 4262 4277
imp 4241 4278
all 4279
spec 2148 127 3331
spec 4280 17 4281
spec 4230 142 4282
imp 1617 3249
imp 4284 89
imp 4285 89
imp 3242 4286
imp 4287 89
imp 4288 89
imp 3234 4289
imp 4290 89
imp 4291 89
all 4292
v n14
* 5 4294
s 4295
+ 4296 1
= 4297 815
imp 4298 89
all 4299
imp 4300 89
+ 820 4295
= 142 4302
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
imp 4301 4307
imp 4308 89
imp 355 4309
imp 1617 4310
all 4311
all 4312
imp 4313 1636
imp 4314 89
imp 4315 89
imp 804 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 3387 3306
imp 4325 89
imp 4326 89
imp 3299 4327
imp 4328 89
imp 4329 89
imp 4324 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 1935 4335
imp 4185 4336
v n15
* 5 4338
s 4339
+ 4340 1
= 4341 815
imp 4342 89
all 4343
imp 4344 89
+ 820 4339
= 142 4346
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
imp 4345 4351
imp 4352 89
imp 355 4353
imp 808 4354
all 4355
all 4356
imp 4357 848
imp 4358 89
imp 4359 89
imp 804 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
* 3006 5
+ 17 4369
* 3006 1
+ 313 4371
= 4370 4372
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
= 59 3006
imp 4380 89
all 4381
imp 4382 89
imp 4383 880
all 4384
imp 4385 89
imp 2925 4386
imp 4387 89
imp 4388 89
imp 4379 4389
imp 4390 89
imp 4391 89
imp 4368 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 729 4397
imp 3387 4398
all 4399
spec 4400 5 3331
spec 4337 1 4401
mp 808 4402 3331
mp 2116 4403 3331
intro 3331
mp 3248 3331 3331
intro 4406
intro 4407
mp 4284 3331 4408
intro 4409
dne 4410
mp 3248 4405 4411
intro 4412
mp 1617 3331 3331
intro 4414
intro 4415
mp 4284 3331 4416
intro 4417
dne 4418
mp 1617 4413 4419
intro 4420
mp 4285 3331 3331
intro 4422
intro 4423
mp 4287 3331 4424
intro 4425
dne 4426
mp 4285 4421 4427
intro 4428
mp 3242 3331 3331
intro 4430
intro 4431
mp 4287 3331 4432
intro 4433
dne 4434
mp 3242 4429 4435
intro 4436
mp 4288 3331 3331
intro 4438
intro 4439
mp 4290 3331 4440
intro 4441
dne 4442
mp 4288 4437 4443
intro 4444
mp 3234 3331 3331
intro 4446
intro 4447
mp 4290 3331 4448
intro 4449
dne 4450
mp 3234 4445 4451
intro 4452
mp 4291 4453 3331
mp 1617 3331 4454
intro 4455
gen 4456
mp 4293 4404 4457
intro 4458
dne 4459
intro 4460
intro 4461
gen 4462
gen 4463
mp 4196 4283 4464
= 592 753
imp 4466 89
all 4467
imp 4468 89
* 591 549
s 4470
= 7 4471
imp 4472 89
all 4473
imp 4474 89
* 1 4471
+ 4476 5
= 720 4477
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
imp 4475 4482
imp 4483 89
imp 3387 4354
all 4485
all 4486
imp 4487 3407
imp 4488 89
imp 4489 89
imp 804 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
imp 4498 4392
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 4484 4503
imp 4469 4504
v n16
* 5 4506
s 4507
+ 4508 1
= 4509 815
imp 4510 89
all 4511
imp 4512 89
+ 820 4507
= 142 4514
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
imp 4513 4519
imp 4520 89
imp 355 4521
imp 808 4522
all 4523
all 4524
imp 4525 848
imp 4526 89
imp 4527 89
imp 804 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
* 4294 5
+ 17 4537
* 4294 1
+ 313 4539
= 4538 4540
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
= 59 4294
imp 4548 89
all 4549
imp 4550 89
imp 4551 880
all 4552
imp 4553 89
imp 3931 4554
imp 4555 89
imp 4556 89
imp 4547 4557
imp 4558 89
imp 4559 89
imp 4536 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 762 4565
imp 2925 4566
all 4567
spec 4568 17 3331
spec 4505 1 4569
mp 4185 4570 3331
mp 1935 4571 3331
imp 1617 4354
all 4573
all 4574
imp 4575 1636
imp 4576 89
imp 4577 89
imp 804 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
+ 591 4371
= 4370 4587
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
= 695 809
imp 4595 89
all 4596
imp 4597 89
= 59 591
imp 4599 89
all 4600
imp 4601 89
imp 4602 879
imp 4383 4603
all 4604
imp 4605 89
imp 4598 4606
imp 4607 89
imp 4608 89
imp 4594 4609
imp 4610 89
imp 4611 89
imp 4586 4612
imp 4613 89
imp 4614 89
all 4615
= 184 1737
imp 4617 89
all 4618
imp 4619 89
+ 1742 17
= 720 4621
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
imp 4620 4626
imp 4627 89
= 695 753
imp 4629 89
all 4630
imp 4631 89
= 592 809
imp 4633 89
all 4634
imp 4635 89
* 591 720
s 4637
= 7 4638
imp 4639 89
all 4640
imp 4641 89
* 1 4638
+ 4643 5
= 753 4644
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
imp 4642 4649
imp 4650 89
imp 3387 4522
all 4652
all 4653
imp 4654 3407
imp 4655 89
imp 4656 89
imp 804 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
imp 4665 4560
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
imp 4651 4670
imp 4636 4671
v n17
* 5 4673
s 4674
+ 4675 1
= 4676 815
imp 4677 89
all 4678
imp 4679 89
+ 820 4674
= 142 4681
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
imp 4680 4686
imp 4687 89
imp 355 4688
imp 808 4689
all 4690
all 4691
imp 4692 848
imp 4693 89
imp 4694 89
imp 804 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
* 4338 5
+ 17 4704
* 4338 1
+ 313 4706
= 4705 4707
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
= 184 900
imp 4715 89
all 4716
imp 4717 89
= 59 4338
imp 4719 89
all 4720
imp 4721 89
imp 4722 880
all 4723
imp 4724 89
imp 4718 4725
imp 4726 89
imp 4727 89
imp 4714 4728
imp 4729 89
imp 4730 89
imp 4703 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 1913 4736
imp 3931 4737
all 4738
spec 4739 17 3331
spec 4672 5 4740
mp 4632 4741 3331
mp 4628 4742 3331
+ 127 4369
+ 17 4371
= 4744 4745
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
= 592 3393
imp 4753 89
all 4754
imp 4755 89
+ 3398 142
= 17 4757
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
imp 4756 4762
imp 4763 89
imp 4764 89
imp 4487 4765
imp 4766 89
imp 4767 89
imp 804 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
= 3454 809
imp 4777 89
all 4778
imp 4779 89
= 268 3006
imp 4781 89
all 4782
imp 4783 89
= 1277 3006
imp 4785 89
imp 1276 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
imp 523 4791
imp 4792 89
imp 1272 4793
imp 4794 89
v n18
* 5 4796
s 4797
+ 4798 1
= 4799 815
imp 4800 89
all 4801
imp 4802 89
+ 820 4797
= 142 4804
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 4803 4809
imp 4810 89
imp 355 4811
imp 713 4812
all 4813
all 4814
imp 4815 1030
imp 4816 89
imp 4817 89
imp 804 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
* 4506 5
+ 17 4827
* 4506 1
+ 51 4829
= 4828 4830
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
imp 4826 4838
imp 4795 4839
imp 4784 4840
imp 2603 4841
all 4842
all 4843
all 4844
= 184 4338
imp 4846 89
all 4847
imp 4848 89
imp 4849 4522
all 4850
all 4851
s 3006
* 4853 5
s 4854
= 695 4855
imp 4856 89
all 4857
imp 4858 89
* 1 4855
+ 4860 127
= 17 4861
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
imp 4859 4866
imp 4867 89
imp 4868 89
imp 4852 4869
imp 4870 89
imp 4871 89
imp 804 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
+ 51 4539
= 4538 4881
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
imp 4880 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
= 184 4506
imp 4895 89
all 4896
imp 4897 89
imp 4898 4689
all 4899
all 4900
s 4294
* 4902 5
s 4903
= 695 4904
imp 4905 89
all 4906
imp 4907 89
* 1 4904
+ 4909 127
= 17 4910
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
imp 4908 4915
imp 4916 89
imp 4917 89
imp 4901 4918
imp 4919 89
imp 4920 89
imp 804 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
+ 51 4706
= 4705 4930
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
imp 4929 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
= 268 4294
imp 4944 89
all 4945
imp 4946 89
= 1277 4294
imp 4948 89
imp 1276 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
imp 523 4954
imp 4955 89
imp 1272 4956
imp 4957 89
v n19
* 5 4959
s 4960
+ 4961 1
= 4962 815
imp 4963 89
all 4964
imp 4965 89
+ 820 4960
= 142 4967
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
imp 4966 4972
imp 4973 89
imp 355 4974
imp 713 4975
all 4976
all 4977
imp 4978 1030
imp 4979 89
imp 4980 89
imp 804 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
* 4673 5
+ 17 4990
* 4673 1
+ 51 4992
= 4991 4993
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
imp 4989 5001
imp 4958 5002
imp 4947 5003
imp 2603 5004
all 5005
all 5006
all 5007
+ 1042 1
= 5009 2926
imp 5010 89
all 5011
imp 5012 89
= 3454 2926
imp 5014 89
all 5015
imp 5016 89
imp 2925 4522
all 5018
all 5019
= 3454 2948
imp 5021 89
all 5022
imp 5023 89
+ 2953 394
= 17 5025
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
imp 5024 5030
imp 5031 89
imp 5032 89
imp 5020 5033
imp 5034 89
imp 5035 89
imp 804 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
+ 142 4537
+ 17 4539
= 5045 5046
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
= 394 142
imp 5053 5054
imp 4665 5055
imp 5044 5056
imp 5017 5057
imp 5013 5058
imp 5008 5059
imp 4943 5060
= 184 4673
imp 5062 89
all 5063
imp 5064 89
imp 5065 4812
all 5066
all 5067
s 4338
* 5069 5
s 5070
= 695 5071
imp 5072 89
all 5073
imp 5074 89
* 1 5071
+ 5076 127
= 17 5077
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
imp 5075 5082
imp 5083 89
imp 5084 89
imp 5068 5085
imp 5086 89
imp 5087 89
imp 804 5088
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
all 5094
imp 5095 89
imp 5096 4838
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
= 268 4338
imp 5102 89
all 5103
imp 5104 89
= 1277 4338
imp 5106 89
imp 1276 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
imp 523 5112
imp 5113 89
imp 1272 5114
imp 5115 89
v n20
* 5 5117
s 5118
+ 5119 1
= 5120 815
imp 5121 89
all 5122
imp 5123 89
+ 820 5118
= 142 5125
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
imp 5124 5130
imp 5131 89
imp 355 5132
imp 713 5133
all 5134
all 5135
imp 5136 1030
imp 5137 89
imp 5138 89
imp 804 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
* 4796 5
+ 17 5148
* 4796 1
+ 51 5150
= 5149 5151
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
imp 5147 5159
imp 5116 5160
imp 5105 5161
imp 2603 5162
all 5163
all 5164
all 5165
+ 3391 1
= 5167 900
imp 5168 89
all 5169
imp 5170 89
= 5009 900
imp 5172 89
all 5173
imp 5174 89
imp 3931 4689
all 5176
all 5177
= 592 3937
imp 5179 89
all 5180
imp 5181 89
+ 3942 142
= 17 5183
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
imp 5182 5188
imp 5189 89
imp 5190 89
imp 5178 5191
imp 5192 89
imp 5193 89
imp 804 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 2925 4689
all 5203
all 5204
imp 5205 2962
imp 5206 89
imp 5207 89
imp 804 5208
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
+ 127 4704
+ 17 4706
= 5217 5218
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
= 542 394
imp 5225 5226
imp 5216 5227
imp 5202 5228
imp 5175 5229
imp 5171 5230
imp 5166 5231
imp 5101 5232
all 5233
= 184 4796
imp 5235 89
all 5236
imp 5237 89
imp 5238 4975
all 5239
all 5240
s 4506
* 5242 5
s 5243
= 695 5244
imp 5245 89
all 5246
imp 5247 89
* 1 5244
+ 5249 127
= 17 5250
imp 5251 89
all 5252
imp 5253 89
imp 5254 89
imp 5248 5255
imp 5256 89
imp 5257 89
imp 5241 5258
imp 5259 89
imp 5260 89
imp 804 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
imp 5269 5001
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
= 268 4506
imp 5275 89
all 5276
imp 5277 89
= 1277 4506
imp 5279 89
imp 1276 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
imp 523 5285
imp 5286 89
imp 1272 5287
imp 5288 89
v n21
* 5 5290
s 5291
+ 5292 1
= 5293 815
imp 5294 89
all 5295
imp 5296 89
+ 820 5291
= 142 5298
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
imp 5297 5303
imp 5304 89
imp 355 5305
imp 713 5306
all 5307
all 5308
imp 5309 1030
imp 5310 89
imp 5311 89
imp 804 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
* 4959 5
+ 17 5321
* 4959 1
+ 51 5323
= 5322 5324
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
imp 5320 5332
imp 5289 5333
imp 5278 5334
imp 2603 5335
all 5336
all 5337
all 5338
+ 2946 1
= 5340 3006
imp 5341 89
all 5342
imp 5343 89
= 695 3006
imp 5345 89
all 5346
imp 5347 89
imp 4718 4812
all 5349
all 5350
s 809
* 5352 5
s 5353
= 592 5354
imp 5355 89
all 5356
imp 5357 89
* 1 5354
+ 5359 142
= 17 5360
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
imp 5358 5365
imp 5366 89
imp 5367 89
imp 5351 5368
imp 5369 89
imp 5370 89
imp 804 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 808 4812
all 5380
all 5381
imp 5382 848
imp 5383 89
imp 5384 89
imp 804 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
+ 127 4827
+ 17 4829
= 5394 5395
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
= 549 17
imp 5402 5403
imp 5393 5404
imp 5379 5405
imp 5348 5406
imp 5344 5407
imp 5339 5408
imp 5274 5409
all 5410
all 5411
= 184 4959
imp 5413 89
all 5414
imp 5415 89
imp 5416 5133
all 5417
all 5418
s 4673
* 5420 5
s 5421
= 695 5422
imp 5423 89
all 5424
imp 5425 89
* 1 5422
+ 5427 127
= 17 5428
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
imp 5426 5433
imp 5434 89
imp 5435 89
imp 5419 5436
imp 5437 89
imp 5438 89
imp 804 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
imp 5447 5159
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
= 268 4673
imp 5453 89
all 5454
imp 5455 89
= 1277 4673
imp 5457 89
imp 1276 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
imp 523 5463
imp 5464 89
imp 1272 5465
imp 5466 89
v n22
* 5 5468
s 5469
+ 5470 1
= 5471 815
imp 5472 89
all 5473
imp 5474 89
+ 820 5469
= 142 5476
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
imp 5475 5481
imp 5482 89
imp 355 5483
imp 713 5484
all 5485
all 5486
imp 5487 1030
imp 5488 89
imp 5489 89
imp 804 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
* 5117 5
+ 17 5499
* 5117 1
+ 51 5501
= 5500 5502
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
imp 5498 5510
imp 5467 5511
imp 5456 5512
imp 2603 5513
all 5514
all 5515
all 5516
= 592 4294
imp 5518 89
all 5519
imp 5520 89
= 695 4294
imp 5522 89
all 5523
imp 5524 89
imp 1617 4975
all 5526
all 5527
imp 5528 3075
imp 5529 89
imp 5530 89
imp 804 5531
imp 5532 89
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
imp 808 4975
all 5540
all 5541
imp 5542 848
imp 5543 89
imp 5544 89
imp 804 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
+ 127 4990
+ 17 4992
= 5554 5555
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
imp 5562 3096
imp 5553 5563
imp 5539 5564
imp 5525 5565
imp 5521 5566
imp 5517 5567
imp 5452 5568
all 5569
all 5570
all 5571
imp 2925 5306
all 5573
all 5574
imp 5575 2962
imp 5576 89
imp 5577 89
imp 804 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 5586 5332
imp 5587 89
imp 5588 89
all 5589
imp 5590 89
v n23
* 5 5592
s 5593
+ 5594 1
= 5595 815
imp 5596 89
all 5597
imp 5598 89
+ 820 5593
= 142 5600
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
imp 5599 5605
imp 5606 89
imp 355 5607
imp 713 5608
all 5609
all 5610
imp 5611 1030
imp 5612 89
imp 5613 89
imp 804 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
* 5290 5
+ 17 5623
* 5290 1
+ 51 5625
= 5624 5626
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
imp 5622 5634
imp 3005 5635
imp 2994 5636
imp 2603 5637
all 5638
all 5639
all 5640
imp 1617 5133
all 5642
all 5643
imp 5644 3075
imp 5645 89
imp 5646 89
imp 804 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 808 5133
all 5656
all 5657
imp 5658 848
imp 5659 89
imp 5660 89
imp 804 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
+ 127 5148
+ 17 5150
= 5670 5671
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 5678 3096
imp 5669 5679
imp 5655 5680
imp 1307 5681
imp 3059 5682
imp 5641 5683
imp 5591 5684
all 5685
all 5686
all 5687
all 5688
imp 2973 5510
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
* 5468 5
+ 17 5695
* 5468 1
+ 51 5697
= 5696 5698
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
imp 3036 5706
imp 3005 5707
imp 2994 5708
imp 2603 5709
all 5710
all 5711
all 5712
+ 127 5321
+ 17 5323
= 5714 5715
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
imp 5722 3096
imp 859 5723
imp 3086 5724
imp 1307 5725
imp 3059 5726
imp 5713 5727
imp 5694 5728
all 5729
all 5730
all 5731
all 5732
all 5733
spec 3109 2926 3331
spec 5734 809 5735
spec 5689 753 5736
spec 5572 142 5737
spec 5412 127 5738
spec 5234 5 5739
spec 5061 1 5740
mp 4894 5741 3331
mp 4845 5742 3331
mp 4780 5743 3331
mp 4636 5744 3331
mp 4776 5745 3331
mp 4586 5746 3331
+ 591 4369
= 5748 4745
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
= 4744 4587
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
all 5760
imp 5761 89
+ 593 4539
= 5045 5763
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
+ 593 4537
= 5771 5046
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
all 5776
imp 5777 89
imp 5778 5053
imp 5770 5779
+ 394 4704
+ 127 4706
= 5781 5782
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
= 5781 5218
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
imp 5225 5796
imp 5789 5797
all 5798
+ 142 4827
+ 127 4829
= 5800 5801
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
= 5800 5395
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5402 5815
imp 5808 5816
all 5817
all 5818
spec 1223 2926 3331
spec 5819 5 5820
spec 5799 183 5821
spec 5780 1 5822
mp 5762 5823 3331
+ 127 4537
= 5825 5046
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
all 5830
imp 5831 89
+ 127 4539
= 4538 5833
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
imp 5832 5840
= 4705 5782
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 5225 5848
all 5849
spec 1247 2926 3331
spec 5850 1 5851
spec 5841 183 5852
mp 4594 5853 3331
mp 5755 5824 5854
mp 4752 5747 5855
intro 5856
mp 4605 3331 3331
intro 5858
intro 5859
mp 4607 3331 5860
intro 5861
dne 5862
mp 4605 5857 5863
intro 5864
mp 4598 3331 3331
intro 5866
intro 5867
mp 4607 3331 5868
intro 5869
dne 5870
mp 4598 5865 5871
intro 5872
mp 4608 3331 3331
intro 5874
intro 5875
mp 4610 3331 5876
intro 5877
dne 5878
mp 4608 5873 5879
intro 5880
mp 4594 3331 3331
intro 5882
intro 5883
mp 4610 3331 5884
intro 5885
dne 5886
mp 4594 5881 5887
intro 5888
mp 4611 3331 3331
intro 5890
intro 5891
mp 4613 3331 5892
intro 5893
dne 5894
mp 4611 5889 5895
intro 5896
mp 4586 3331 3331
intro 5898
intro 5899
mp 4613 3331 5900
intro 5901
dne 5902
mp 4586 5897 5903
intro 5904
mp 4614 5905 3331
mp 1815 3331 5906
intro 5907
gen 5908
mp 4616 4743 5909
intro 5910
dne 5911
intro 5912
mp 3305 3331 3331
intro 5914
intro 5915
mp 4325 3331 5916
intro 5917
dne 5918
mp 3305 5913 5919
intro 5920
mp 3387 3331 3331
intro 5922
intro 5923
mp 4325 3331 5924
intro 5925
dne 5926
mp 3387 5921 5927
intro 5928
mp 4326 3331 3331
intro 5930
intro 5931
mp 4328 3331 5932
intro 5933
dne 5934
mp 4326 5929 5935
intro 5936
mp 3299 3331 3331
intro 5938
intro 5939
mp 4328 3331 5940
intro 5941
dne 5942
mp 3299 5937 5943
intro 5944
mp 4329 3331 3331
intro 5946
intro 5947
mp 4331 3331 5948
intro 5949
dne 5950
mp 4329 5945 5951
intro 5952
mp 4324 3331 3331
intro 5954
intro 5955
mp 4331 3331 5956
intro 5957
dne 5958
mp 4324 5953 5959
intro 5960
mp 4332 5961 3331
mp 3096 3331 5962
intro 5963
gen 5964
mp 4334 4572 5965
intro 5966
dne 5967
intro 5968
intro 5969
intro 5970
intro 5971
gen 5972
gen 5973
gen 5974
mp 4192 4465 5975
spec 4181 1 5976
mp 1317 5977 3660
+ 591 933
= 932 5979
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
= 695 549
imp 5987 89
all 5988
imp 5989 89
imp 945 4603
all 5991
imp 5992 89
imp 5990 5993
imp 5994 89
imp 5995 89
imp 5986 5996
imp 5997 89
imp 5998 89
imp 4031 5999
imp 6000 89
imp 6001 89
all 6002
imp 4293 89
imp 2116 6004
imp 808 6005
imp 808 4310
all 6007
all 6008
imp 6009 848
imp 6010 89
imp 6011 89
imp 804 6012
imp 6013 89
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 6020 4330
imp 6021 89
imp 6022 89
all 6023
imp 6024 89
imp 558 6025
imp 1617 6026
all 6027
spec 6028 1 3331
spec 6006 5 6029
mp 2033 6030 3331
mp 2136 6031 3331
= 127 51
= 51 127
= 789 142
imp 6035 89
all 6036
imp 6037 89
spec 3690 127 3691
mp 6038 6039 3331
refl 127
law 6041
subst 1936 127 51 3331 6042
mp 6034 6040 6043
intro 6044
= 1227 313
imp 6046 89
all 6047
imp 6048 89
= 1227 753
imp 6050 89
all 6051
imp 6052 89
spec 5991 127 3331
mp 6053 6054 3331
= 1194 5
imp 6056 89
all 6057
imp 6058 89
spec 92 127 3331
subst 6059 127 183 3331 6060
mp 6049 6055 6061
mp 6033 6045 6062
intro 6063
mp 5992 3331 3331
intro 6065
intro 6066
mp 5994 3331 6067
intro 6068
dne 6069
mp 5992 6064 6070
intro 6071
mp 5990 3331 3331
intro 6073
intro 6074
mp 5994 3331 6075
intro 6076
dne 6077
mp 5990 6072 6078
intro 6079
mp 5995 3331 3331
intro 6081
intro 6082
mp 5997 3331 6083
intro 6084
dne 6085
mp 5995 6080 6086
intro 6087
mp 5986 3331 3331
intro 6089
intro 6090
mp 5997 3331 6091
intro 6092
dne 6093
mp 5986 6088 6094
intro 6095
mp 5998 3331 3331
intro 6097
intro 6098
mp 6000 3331 6099
intro 6100
dne 6101
mp 5998 6096 6102
intro 6103
mp 4031 3331 3331
intro 6105
intro 6106
mp 6000 3331 6107
intro 6108
dne 6109
mp 4031 6104 6110
intro 6111
mp 6001 6112 3331
mp 89 3331 6113
intro 6114
gen 6115
mp 6003 6032 6116
intro 6117
dne 6118
intro 6119
mp 2136 3331 3331
intro 6121
intro 6122
mp 4172 3331 6123
intro 6124
dne 6125
mp 2136 6120 6126
intro 6127
mp 4172 3331 3746
intro 6129
dne 6130
mp 2033 6128 6131
intro 6132
mp 4173 6133 3331
mp 89 3331 6134
intro 6135
gen 6136
mp 4175 5978 6137
intro 6138
dne 6139
mp 89 3331 6140
intro 6141
gen 6142
mp 211 4171 6143
intro 6144
dne 6145
intro 6146
mp 4121 3331 3746
intro 6148
dne 6149
mp 2033 6147 6150
intro 6151
mp 1696 3331 3331
intro 6153
intro 6154
mp 4121 3331 6155
intro 6156
dne 6157
mp 1696 6152 6158
intro 6159
mp 4122 3331 3331
intro 6161
intro 6162
mp 4124 3331 6163
intro 6164
dne 6165
mp 4122 6160 6166
intro 6167
mp 1682 3331 3331
intro 6169
intro 6170
mp 4124 3331 6171
intro 6172
dne 6173
mp 1682 6168 6174
intro 6175
mp 4125 6176 3331
mp 89 3331 6177
intro 6178
gen 6179
mp 4127 4147 6180
intro 6181
dne 6182
mp 89 3331 6183
intro 6184
gen 6185
mp 3156 3331 6186
intro 6187
dne 6188
mp 89 3331 6189
intro 6190
gen 6191
mp 3159 4119 6192
intro 6193
dne 6194
intro 6195
dne 6196
intro 6197
intro 6198
intro 6199
intro 6200
gen 6201
gen 6202
gen 6203
intro 6204
imp 3096 89
imp 2492 89
imp 4031 89
all 6208
imp 3036 89
all 6210
imp 6211 89
spec 1088 542 3331
spec 6212 1 6213
= 70 127
imp 3234 3048
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
= 268 809
imp 6221 89
all 6222
imp 6223 89
= 1277 809
imp 6225 89
imp 1276 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
imp 523 6231
imp 6232 89
imp 1272 6233
imp 6234 89
imp 713 4354
all 6236
all 6237
imp 6238 1030
imp 6239 89
imp 6240 89
imp 804 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
+ 51 4371
= 4370 6250
imp 6251 89
all 6252
imp 6253 89
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
imp 6249 6258
imp 6235 6259
imp 6224 6260
imp 2603 6261
all 6262
all 6263
all 6264
imp 4718 3022
all 6266
all 6267
= 695 5354
imp 6269 89
all 6270
imp 6271 89
+ 5359 127
= 17 6273
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
imp 6272 6278
imp 6279 89
imp 6280 89
imp 6268 6281
imp 6282 89
imp 6283 89
imp 804 6284
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
all 6290
imp 6291 89
imp 6292 3048
imp 6293 89
imp 6294 89
all 6295
imp 6296 89
= 184 3006
imp 6298 89
all 6299
imp 6300 89
imp 6301 4310
all 6302
all 6303
s 2926
* 6305 5
s 6306
= 695 6307
imp 6308 89
all 6309
imp 6310 89
* 1 6307
+ 6312 127
= 17 6313
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
imp 6311 6318
imp 6319 89
imp 6320 89
imp 6304 6321
imp 6322 89
imp 6323 89
imp 804 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 6332 4047
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
= 268 2926
imp 6338 89
all 6339
imp 6340 89
= 1277 2926
imp 6342 89
imp 1276 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 523 6348
imp 6349 89
imp 1272 6350
imp 6351 89
imp 713 4522
all 6353
all 6354
imp 6355 1030
imp 6356 89
imp 6357 89
imp 804 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 6366 4889
imp 6352 6367
imp 6341 6368
imp 2603 6369
all 6370
all 6371
all 6372
imp 713 4310
all 6374
all 6375
imp 6376 1030
imp 6377 89
imp 6378 89
imp 804 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
imp 6387 4047
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
imp 3589 6393
imp 259 6394
imp 6373 6395
imp 6337 6396
imp 4368 6258
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 713 4689
all 6403
all 6404
imp 6405 1030
imp 6406 89
imp 6407 89
imp 804 6408
imp 6409 89
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 6416 4938
imp 2618 6417
imp 2607 6418
imp 2603 6419
all 6420
all 6421
all 6422
imp 6259 89
imp 6424 89
all 6425
imp 6426 89
imp 6427 89
imp 409 6428
imp 259 6429
imp 6423 6430
imp 6402 6431
all 6432
imp 1460 4889
imp 6434 89
imp 6435 89
all 6436
imp 6437 89
imp 2632 4838
imp 2618 6439
imp 2607 6440
imp 2603 6441
all 6442
all 6443
all 6444
imp 1678 4889
imp 6446 89
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
imp 409 6451
imp 259 6452
imp 6445 6453
imp 6438 6454
all 6455
all 6456
spec 2656 720 3331
spec 6457 549 6458
spec 6433 542 6459
spec 6397 5 6460
mp 6297 6461 3331
mp 6265 6462 3331
= 0 5
imp 6464 89
= 2 17
imp 6466 89
all 6467
imp 6468 89
imp 4149 259
imp 112 6470
spec 225 0 3331
spec 6471 5 6472
spec 112 5 3331
mp 6469 6473 6474
= 142 394
= 3454 542
imp 6477 89
all 6478
imp 6479 89
= 5009 5
imp 6481 89
all 6482
imp 6483 89
= 394 1
imp 6485 89
imp 6484 6486
spec 204 142 3331
spec 6487 394 6488
mp 6480 6489 3331
+ 142 5
+ 394 17
= 1 6492
= 4081 394
refl 5
law 6495
subst 1125 5 0 3331 6496
add0 142
law 6498
subst 6494 0 5 6497 6499
refl 6491
law 6501
subst 6493 6491 142 6500 6502
subst 6485 6491 394 3331 6503
mp 6476 6490 6504
intro 6505
refl 0
law 6507
subst 206 0 5 3331 6508
mp 1124 6506 6509
intro 6510
mp 6465 6475 6511
mp 255 6463 6512
= 5009 549
imp 6514 89
all 6515
imp 6516 89
= 695 3391
imp 6518 89
all 6519
imp 6520 89
= 5167 5
imp 6522 89
all 6523
imp 6524 89
= 695 5
imp 6526 89
all 6527
imp 6528 89
imp 6525 6529
imp 6521 6530
= 592 17
imp 6532 89
all 6533
imp 6534 89
imp 123 4078
imp 6535 6536
all 6537
spec 140 6 3331
spec 6538 593 6539
spec 6531 542 6540
= 695 6
imp 6542 89
all 6543
imp 6544 89
imp 136 6545
spec 190 5 3331
spec 6546 394 6547
+ 5 142
= 6549 394
spec 3978 142 3331
+ 17 394
= 6552 1
+ 1 394
= 4081 6554
spec 15 142 3331
spec 6555 5 6556
subst 6493 6491 6549 6557 6502
subst 6553 6491 394 3331 6558
mp 6550 6551 6559
intro 6560
mp 3980 6548 6561
mp 1046 6541 6562
mp 6517 6563 3331
mp 808 6513 6564
imp 4031 3971
imp 6566 89
spec 6218 1 3331
+ 161 931
* 142 51
+ 6570 933
= 6569 6571
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
imp 945 1262
all 6579
+ 2291 3037
* 17 51
+ 6582 3039
= 6581 6583
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
+ 127 3037
= 6591 3040
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
imp 6590 6598
imp 4054 6599
imp 3303 1144
all 6601
+ 2289 3289
+ 2291 3291
= 6603 6604
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
all 6609
imp 6610 89
+ 142 3289
+ 127 3291
= 6612 6613
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
imp 6611 6620
imp 6602 6621
all 6622
imp 4383 1144
all 6624
+ 2289 4369
+ 2291 4371
= 6626 6627
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
+ 142 4369
+ 127 4371
= 6635 6636
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 6634 6643
imp 6625 6644
all 6645
all 6646
spec 2920 720 3331
spec 6647 1 6648
spec 6623 51 6649
spec 6600 17 6650
imp 3387 916
all 6652
all 6653
= 3454 3393
imp 6655 89
all 6656
imp 6657 89
+ 3398 394
= 17 6659
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
imp 6658 6664
imp 6665 89
imp 6666 89
imp 6654 6667
imp 6668 89
imp 6669 89
imp 804 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
all 6676
imp 6677 89
= 4081 549
imp 6679 89
all 6680
imp 6681 89
+ 542 1
= 6683 720
imp 6684 89
all 6685
imp 6686 89
imp 2925 3022
all 6688
all 6689
imp 6690 2962
imp 6691 89
imp 6692 89
imp 804 6693
imp 6694 89
imp 6695 89
all 6696
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
imp 6701 4054
imp 6687 6702
imp 6337 6703
= 184 4294
imp 6705 89
all 6706
imp 6707 89
imp 6708 4354
all 6709
all 6710
s 900
* 6712 5
s 6713
= 695 6714
imp 6715 89
all 6716
imp 6717 89
* 1 6714
+ 6719 127
= 17 6720
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
imp 6718 6725
imp 6726 89
imp 6727 89
imp 6711 6728
imp 6729 89
imp 6730 89
imp 804 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 6739 6258
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
= 25 753
imp 6745 89
all 6746
imp 6747 89
imp 6387 6602
imp 6748 6749
imp 6744 6750
all 6751
imp 1617 4522
all 6753
all 6754
imp 6755 1636
imp 6756 89
imp 6757 89
imp 804 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
imp 6766 4889
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 6249 6625
imp 405 6772
imp 6771 6773
all 6774
all 6775
imp 1647 4938
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
imp 4551 1144
all 6782
imp 1678 6783
imp 405 6784
imp 6781 6785
all 6786
all 6787
all 6788
spec 1691 720 3331
spec 6789 549 6790
spec 6776 542 6791
spec 6752 142 6792
spec 6704 17 6793
mp 6297 6794 3331
= 3454 549
imp 6796 89
all 6797
imp 6798 89
= 4081 593
imp 6800 89
all 6801
imp 6802 89
= 6683 1042
imp 6804 89
all 6805
imp 6806 89
= 6683 5
imp 6808 89
all 6809
imp 6810 89
imp 6484 6811
imp 6807 6812
+ 549 1
= 6814 17
imp 6815 89
all 6816
imp 6817 89
= 6814 5
imp 6819 89
all 6820
imp 6821 89
imp 123 6822
imp 6818 6823
all 6824
spec 140 142 3331
spec 6825 591 6826
spec 6813 542 6827
spec 117 142 3331
mp 6803 6828 6829
mp 6799 6830 3331
mp 6682 6795 6831
mp 6678 6832 3331
mp 6580 6651 6833
+ 1541 3037
+ 17 3039
= 6835 6836
imp 6837 89
all 6838
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
* 127 51
= 1 6844
spec 53 17 3331
refl 6582
law 6847
subst 6845 6582 17 6846 6848
+ 394 3039
= 3038 6850
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
= 1 163
refl 70
law 6859
subst 6858 70 127 3331 6860
+ 142 931
+ 394 933
= 6862 6863
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
all 6868
imp 6869 89
+ 394 3037
= 6871 6836
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 6878 6857
+ 127 3289
+ 17 3291
= 6880 6881
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
all 6886
imp 6887 89
= 3290 6613
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
imp 6888 6895
all 6896
spec 1247 720 3331
spec 6897 17 6898
spec 6879 127 6899
mp 6870 6900 3331
subst 6857 127 70 6861 6901
subst 6843 17 6582 6849 6902
mp 6578 6834 6903
mp 3970 6105 6904
intro 6905
mp 6567 6568 6906
intro 6907
mp 6220 6565 6908
intro 6909
= 5009 2948
imp 6911 89
all 6912
imp 6913 89
+ 2953 542
= 17 6915
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
imp 6914 6920
imp 6921 89
imp 6922 89
imp 3433 6923
imp 6924 89
imp 6925 89
imp 804 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
= 1543 2948
imp 6935 89
all 6936
imp 6937 89
+ 2953 1541
= 17 6939
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
imp 6938 6944
imp 6945 89
imp 6946 89
imp 3433 6947
imp 6948 89
imp 6949 89
imp 804 6950
imp 6951 89
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
all 6956
imp 6957 89
imp 3931 3022
all 6959
all 6960
* 542 142
s 6962
+ 6963 1
= 6964 3937
imp 6965 89
all 6966
imp 6967 89
+ 3942 6962
= 17 6969
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
imp 6968 6974
imp 6975 89
imp 6976 89
imp 6961 6977
imp 6978 89
imp 6979 89
imp 804 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
imp 6961 3951
imp 6989 89
imp 6990 89
imp 804 6991
imp 6992 89
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
all 6997
imp 6998 89
= 163 1
imp 6999 7000
imp 6988 7001
imp 4718 4310
all 7003
all 7004
imp 7005 5368
imp 7006 89
imp 7007 89
imp 804 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 7005 6281
imp 7017 89
imp 7018 89
imp 804 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
imp 7027 119
imp 7016 7028
all 7029
imp 4357 1485
imp 7031 89
imp 7032 89
imp 804 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
imp 4368 119
imp 7041 7042
all 7043
all 7044
spec 1501 549 3331
spec 7045 394 7046
spec 7030 70 7047
spec 7002 127 7048
imp 541 3022
all 7050
all 7051
* 313 5
s 7053
= 6964 7054
imp 7055 89
all 7056
imp 7057 89
* 1 7054
+ 7059 6962
= 17 7060
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
imp 7058 7065
imp 7066 89
imp 7067 89
imp 7052 7068
imp 7069 89
imp 7070 89
imp 804 7071
imp 7072 89
imp 7073 89
all 7074
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
+ 809 549
= 184 7080
imp 7081 89
all 7082
imp 7083 89
imp 7084 3022
all 7085
all 7086
* 542 127
s 7088
+ 7089 1
+ 720 394
s 7091
* 7092 5
s 7093
= 7090 7094
imp 7095 89
all 7096
imp 7097 89
* 1 7094
+ 7099 7088
= 17 7100
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
imp 7098 7105
imp 7106 89
imp 7107 89
imp 7087 7108
imp 7109 89
imp 7110 89
imp 804 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 3234 7119
+ 2926 542
= 184 7121
imp 7122 89
all 7123
imp 7124 89
imp 7125 4310
all 7126
all 7127
* 549 127
s 7129
+ 7130 1
+ 753 142
s 7132
* 7133 5
s 7134
= 7131 7135
imp 7136 89
all 7137
imp 7138 89
* 1 7135
+ 7140 7129
= 17 7141
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
imp 7139 7146
imp 7147 89
imp 7148 89
imp 7128 7149
imp 7150 89
imp 7151 89
imp 804 7152
imp 7153 89
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
all 7158
imp 7159 89
imp 6387 7160
all 7161
+ 900 542
= 184 7163
imp 7164 89
all 7165
imp 7166 89
imp 7167 4354
all 7168
all 7169
+ 809 142
s 7171
* 7172 5
s 7173
= 1543 7174
imp 7175 89
all 7176
imp 7177 89
* 1 7174
+ 7179 1541
= 17 7180
imp 7181 89
all 7182
imp 7183 89
imp 7184 89
imp 7178 7185
imp 7186 89
imp 7187 89
imp 7170 7188
imp 7189 89
imp 7190 89
imp 804 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
imp 6249 7199
all 7200
all 7201
imp 6701 7202
imp 1537 4522
all 7204
all 7205
imp 7206 1561
imp 7207 89
imp 7208 89
imp 804 7209
imp 7210 89
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
all 7215
imp 7216 89
imp 6366 7217
all 7218
all 7219
imp 6387 7220
all 7221
spec 1578 549 3331
spec 7222 142 7223
spec 7203 17 7224
mp 6678 7225 3331
spec 7162 5 7226
spec 7120 1 7227
mp 4031 7228 3331
subst 7079 6491 394 3331 7229
mp 6958 7049 7230
mp 6934 7231 3331
mp 6215 6910 7232
mp 89 3331 7233
intro 7234
gen 7235
mp 6209 6214 7236
intro 7237
dne 7238
mp 89 3331 7239
intro 7240
gen 7241
mp 1836 4098 7242
intro 7243
dne 7244
intro 7245
spec 3539 1 3560
mp 3095 7247 3331
mp 3816 7246 7248
intro 7249
= 127 1
imp 7251 89
imp 7252 4078
imp 665 7253
spec 225 17 3331
spec 7254 127 7255
= 3454 5
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
= 8 394
imp 7262 89
all 7263
imp 7264 89
imp 7261 7265
spec 2152 127 3331
spec 7266 17 7267
mp 6207 7268 3331
mp 1837 7256 7269
refl 17
law 7271
subst 1105 17 127 3331 7272
mp 3096 3331 7273
intro 7274
mp 1860 7270 7275
mp 2086 7250 7276
intro 7277
dne 7278
mp 3096 3331 7279
intro 7280
imp 7260 4089
imp 6803 7282
= 6683 17
imp 7284 89
all 7285
imp 7286 89
imp 123 6811
imp 7287 7288
all 7289
spec 140 127 3331
spec 7290 313 7291
spec 7283 17 7292
spec 117 127 3331
mp 4074 7293 7294
mp 2492 7295 3331
= 5009 394
imp 7297 89
all 7298
imp 7299 89
= 542 1
imp 7301 89
imp 6525 7302
spec 204 394 3331
spec 7303 142 7304
mp 7300 7305 3331
+ 542 17
= 1 7307
= 6683 542
add0 394
law 7310
subst 7309 0 5 6497 7311
refl 505
law 7313
subst 7308 505 394 7312 7314
subst 7301 505 142 3331 7315
mp 5054 7306 7316
intro 7317
mp 1124 7318 6509
intro 7319
mp 6465 6475 7320
mp 255 6463 7321
imp 6484 6529
imp 1898 7323
spec 6538 591 6539
spec 7324 542 7325
= 25 394
imp 7327 89
all 7328
imp 7329 89
spec 6546 142 6547
+ 5 394
= 7332 142
spec 7328 394 3331
+ 17 542
= 7335 1
+ 1 542
= 6683 7337
spec 15 394 3331
spec 7338 5 7339
subst 7308 505 7332 7340 7314
subst 7336 505 142 3331 7341
mp 7333 7334 7342
intro 7343
mp 7330 7331 7344
mp 1886 7326 7345
mp 6799 7346 3331
mp 808 7322 7347
* 394 17
+ 7349 931
* 394 51
+ 7351 933
= 7350 7352
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
all 7357
imp 7358 89
imp 398 879
imp 945 7360
all 7361
spec 6600 127 6650
= 6683 549
imp 7364 89
all 7365
imp 7366 89
= 6814 720
imp 7368 89
all 7369
imp 7370 89
imp 6999 4054
imp 7371 7372
imp 6337 7373
spec 6752 394 6792
spec 7374 127 7375
mp 6297 7376 3331
= 6814 3391
imp 7378 89
all 7379
imp 7380 89
imp 6525 6822
imp 7381 7382
+ 720 1
= 7384 17
imp 7385 89
all 7386
imp 7387 89
= 7384 5
imp 7389 89
all 7390
imp 7391 89
imp 123 7392
imp 7388 7393
all 7394
spec 140 394 3331
spec 7395 593 7396
spec 7383 542 7397
spec 117 394 3331
mp 6807 7398 7399
mp 6517 7400 3331
mp 7367 7377 7401
mp 6934 7402 3331
mp 7362 7363 7403
+ 7088 3037
= 7405 6836
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
all 7410
imp 7411 89
= 1 6570
spec 53 127 3331
refl 6844
law 7415
subst 7413 6844 127 7414 7416
+ 542 3039
= 3038 7418
imp 7419 89
all 7420
imp 7421 89
imp 7422 89
all 7423
imp 7424 89
= 1 1225
refl 268
law 7427
subst 7426 268 17 3331 7428
+ 394 931
+ 142 933
= 7430 7431
imp 7432 89
all 7433
imp 7434 89
imp 7435 89
all 7436
imp 7437 89
+ 542 3037
= 7439 6836
imp 7440 89
all 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
imp 7446 7425
spec 6897 127 6898
spec 7447 17 7448
mp 7438 7449 3331
subst 7425 17 268 7429 7450
subst 7412 127 6844 7417 7451
mp 7359 7404 7452
mp 3970 6105 7453
intro 7454
mp 6567 6568 7455
intro 7456
mp 6220 7348 7457
intro 7458
= 7090 3393
imp 7460 89
all 7461
imp 7462 89
+ 3398 7088
= 17 7464
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
imp 7463 7469
imp 7470 89
imp 7471 89
imp 6654 7472
imp 7473 89
imp 7474 89
imp 804 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
* 549 142
s 7484
+ 7485 1
= 7486 2948
imp 7487 89
all 7488
imp 7489 89
+ 2953 7484
= 17 7491
imp 7492 89
all 7493
imp 7494 89
imp 7495 89
imp 7490 7496
imp 7497 89
imp 7498 89
imp 6690 7499
imp 7500 89
imp 7501 89
imp 804 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
all 7508
imp 7509 89
= 1225 1
imp 6701 7511
imp 7510 7512
imp 3931 4310
all 7514
all 7515
imp 7516 5191
imp 7517 89
imp 7518 89
imp 804 7519
imp 7520 89
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
all 7525
imp 7526 89
imp 7516 3951
imp 7528 89
imp 7529 89
imp 804 7530
imp 7531 89
imp 7532 89
all 7533
imp 7534 89
imp 7535 89
all 7536
imp 7537 89
imp 7538 119
imp 7527 7539
all 7540
spec 7045 142 7046
spec 7541 268 7542
spec 7513 17 7543
= 7486 7054
imp 7545 89
all 7546
imp 7547 89
+ 7059 7484
= 17 7549
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
imp 7548 7554
imp 7555 89
imp 7556 89
imp 7052 7557
imp 7558 89
imp 7559 89
imp 804 7560
imp 7561 89
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
all 7566
imp 7567 89
+ 2926 549
= 184 7569
imp 7570 89
all 7571
imp 7572 89
imp 7573 3022
all 7574
all 7575
+ 753 394
s 7577
* 7578 5
s 7579
= 7131 7580
imp 7581 89
all 7582
imp 7583 89
* 1 7580
+ 7585 7129
= 17 7586
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
imp 7584 7591
imp 7592 89
imp 7593 89
imp 7576 7594
imp 7595 89
imp 7596 89
imp 804 7597
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
all 7603
imp 7604 89
imp 3234 7605
imp 7167 4310
all 7607
all 7608
* 720 127
s 7610
+ 7611 1
= 7612 7174
imp 7613 89
all 7614
imp 7615 89
+ 7179 7610
= 17 7617
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
imp 7616 7622
imp 7623 89
imp 7624 89
imp 7609 7625
imp 7626 89
imp 7627 89
imp 804 7628
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
all 7634
imp 7635 89
imp 6387 7636
all 7637
+ 3006 542
= 184 7639
imp 7640 89
all 7641
imp 7642 89
imp 7643 4354
all 7644
all 7645
+ 2926 142
s 7647
* 7648 5
s 7649
= 1543 7650
imp 7651 89
all 7652
imp 7653 89
* 1 7650
+ 7655 1541
= 17 7656
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
imp 7654 7661
imp 7662 89
imp 7663 89
imp 7646 7664
imp 7665 89
imp 7666 89
imp 804 7667
imp 7668 89
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
all 7673
imp 7674 89
imp 6249 7675
all 7676
all 7677
imp 6999 7678
spec 7222 394 7223
spec 7679 127 7680
mp 6934 7681 3331
spec 7638 5 7682
spec 7606 1 7683
mp 4031 7684 3331
subst 7568 505 142 3331 7685
mp 7483 7544 7686
mp 6678 7687 3331
mp 269 7459 7688
mp 89 3331 7689
intro 7690
gen 7691
mp 6209 6214 7692
intro 7693
dne 7694
mp 89 3331 7695
intro 7696
gen 7697
mp 146 7296 7698
intro 7699
dne 7700
intro 7701
dne 7702
mp 3096 3331 7703
intro 7704
mp 6207 7281 7705
intro 7706
dne 7707
mp 3096 3331 7708
intro 7709
mp 3096 3331 3331
intro 7711
mp 6206 7710 7712
intro 7713
dne 7714
intro 7715
intro 7716
intro 7717
intro 7718
intro 7719
intro 7720
intro 7721
gen 7722
gen 7723
gen 7724
gen 7725
gen 7726
gen 7727
gen 7728
mp 3110 6205 7729
intro 7730
= 1194 69
imp 7732 89
all 7733
imp 7734 89
imp 7735 6059
all 7736
* 127 542
+ 7738 1648
+ 1050 1650
= 7739 7740
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
all 7745
imp 7746 89
= 1650 163
imp 7748 89
all 7749
imp 7750 89
imp 7751 1188
all 7752
+ 542 69
+ 394 70
= 7754 7755
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
all 7760
imp 7761 89
imp 7753 7762
imp 7747 7763
all 7764
* 127 549
+ 7766 860
+ 1600 862
= 7767 7768
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
= 862 163
imp 7776 89
all 7777
imp 7778 89
imp 7779 1188
all 7780
+ 549 69
= 7782 2726
imp 7783 89
all 7784
imp 7785 89
imp 7786 89
all 7787
imp 7788 89
imp 7781 7789
imp 7775 7790
all 7791
all 7792
+ 1050 2974
+ 1600 2976
= 7794 7795
imp 7796 89
all 7797
imp 7798 89
imp 7799 89
all 7800
imp 7801 89
= 2976 163
imp 7803 89
all 7804
imp 7805 89
imp 7806 1188
all 7807
imp 7808 2733
imp 7802 7809
all 7810
all 7811
all 7812
spec 2739 127 3331
spec 7813 17 7814
spec 7793 5 7815
spec 7765 1 7816
spec 2735 127 7817
mp 2299 7818 3331
* 5 17
= 1194 7820
imp 7821 89
all 7822
imp 7823 89
imp 7824 6059
imp 6059 7824
imp 7826 89
imp 7825 7827
imp 1682 1147
all 7829
imp 2873 298
imp 298 2873
imp 7832 89
imp 7831 7833
imp 7834 89
imp 1266 7835
spec 2912 1 3331
spec 2911 5 7837
spec 7836 142 7838
mp 7830 7839 3331
mp 7825 3331 3331
intro 7841
intro 7842
mp 7828 7840 7843
intro 7844
dne 7845
* 1 17
= 70 7847
spec 66 5 3331
spec 7848 1 7849
subst 3713 59 64 7850 3331
mp 7824 7846 7851
intro 7852
gen 7853
mp 7737 7819 7854
intro 7855
intro 7856
gen 7857
gen 7858
gen 7859
gen 7860
mp 2921 7731 7861
intro 7862
= 59 163
imp 7864 89
all 7865
imp 7866 89
imp 446 1597
imp 298 7868
all 7869
imp 7870 89
imp 2888 7871
imp 7872 89
imp 7873 89
imp 97 7874
imp 7875 89
= 55 127
imp 7877 89
all 7878
imp 7879 89
imp 527 1597
imp 446 7881
all 7882
imp 7883 89
imp 7880 7884
imp 7885 89
imp 7886 89
imp 2888 7887
imp 7888 89
= 59 161
imp 7890 89
all 7891
imp 7892 89
= 59 1308
imp 7894 89
all 7895
imp 7896 89
= 59 6570
imp 7898 89
all 7899
imp 7900 89
imp 7897 7901
imp 7893 7902
imp 7889 7903
= 55 142
imp 7905 89
all 7906
imp 7907 89
imp 398 1597
imp 527 7909
all 7910
imp 7911 89
imp 7908 7912
imp 7913 89
imp 7914 89
imp 7880 7915
imp 7916 89
= 59 6582
imp 7918 89
all 7919
imp 7920 89
imp 2869 7921
imp 2873 7922
imp 7917 7923
all 7924
imp 1682 527
imp 398 7926
all 7927
imp 7928 89
imp 2607 7929
imp 7930 89
imp 7931 89
imp 2851 7932
imp 7933 89
imp 2865 2873
imp 2869 7935
imp 7934 7936
all 7937
all 7938
spec 2880 1 3331
spec 2879 5 7940
spec 7939 51 7941
spec 7925 17 7942
spec 7904 1 7943
spec 2899 1 3331
spec 2898 5 7945
mp 1149 7946 3331
mp 7876 7944 7947
= 7847 70
spec 7865 17 3331
= 268 1461
spec 66 17 3331
spec 7951 1 7952
subst 6858 70 7847 7953 6860
mp 7949 7950 7954
intro 7955
mp 7867 7948 7956
mp 2904 7957 3331
subst 1188 6582 17 6846 7958
intro 7959
mp 2905 3331 7960
= 70 142
imp 7962 89
all 7963
imp 7964 89
= 70 1225
imp 7966 89
all 7967
imp 7968 89
imp 7965 7969
spec 279 1 3331
spec 278 17 7971
spec 7970 5 7972
mp 446 7973 3331
intro 7974
mp 2906 7961 7975
intro 7976
intro 7977
gen 7978
gen 7979
gen 7980
mp 2913 7863 7981
intro 7982
spec 97 5 3331
mp 2888 3331 7984
spec 97 1 3331
mp 97 3331 7986
spec 2883 1 3331
spec 2882 51 7988
imp 527 1147
spec 7990 1 3331
mp 446 7991 3331
mp 298 7992 3331
mp 879 7989 7993
intro 7994
intro 7995
gen 7996
mp 2891 7987 7997
intro 7998
mp 2894 7985 7999
intro 8000
intro 8001
gen 8002
gen 8003
mp 2900 7983 8004
intro 8005
spec 92 5 3331
subst 1165 5 1 3331 8007
intro 8008
gen 8009
gen 8010
mp 2884 8006 8011
intro 8012
= 59 7738
imp 8014 89
all 8015
imp 8016 89
= 59 1050
imp 8018 89
all 8019
imp 8020 89
* 142 549
= 59 8022
imp 8023 89
all 8024
imp 8025 89
* 142 542
= 59 8027
imp 8028 89
all 8029
imp 8030 89
imp 8031 298
imp 8026 8032
all 8033
imp 8034 89
imp 8021 8035
imp 8036 89
imp 8037 89
imp 8017 8038
imp 8039 89
imp 8040 89
all 8041
* 394 720
= 59 8043
imp 8044 89
all 8045
imp 8046 89
imp 8047 2751
all 8048
imp 8049 89
imp 298 8050
imp 8051 89
imp 8052 89
imp 8026 8053
imp 8054 89
imp 8055 89
all 8056
imp 8057 89
* 5 127
* 5 142
spec 2831 8060 3331
spec 8058 8059 8061
= 70 1600
imp 8063 89
all 8064
imp 8065 89
= 268 1050
imp 8067 89
all 8068
imp 8069 89
= 268 7738
imp 8071 89
all 8072
imp 8073 89
mp 8037 3331 3331
intro 8075
intro 8076
mp 8039 3331 8077
intro 8078
dne 8079
mp 8034 3331 3331
intro 8081
intro 8082
mp 8036 8080 8083
intro 8084
dne 8085
spec 8033 17 8086
= 2861 2861
spec 8072 394 3331
refl 2861
law 8090
mp 8088 8089 8091
intro 8092
mp 8074 8087 8093
= 2289 2289
spec 8068 142 3331
refl 2289
law 8097
mp 8095 8096 8098
intro 8099
mp 8070 8094 8100
* 142 394
= 268 8102
imp 8103 89
all 8104
imp 8105 89
= 70 8102
imp 8107 89
all 8108
imp 8109 89
imp 1165 2699
imp 1252 8111
= 1194 17
imp 8113 89
all 8114
imp 8115 89
imp 1188 6059
imp 8116 8117
all 8118
spec 2406 17 3331
spec 8119 5 8120
spec 8112 1600 8121
= 268 8027
imp 8123 89
all 8124
imp 8125 89
= 268 8022
imp 8127 89
all 8128
imp 8129 89
* 394 549
= 59 8131
imp 8132 89
all 8133
imp 8134 89
imp 8135 446
imp 8047 8136
= 70 8027
imp 8138 89
all 8139
imp 8140 89
all 8137
imp 8142 89
imp 8141 8143
= 70 8022
imp 8145 89
all 8146
imp 8147 89
imp 8144 89
imp 8149 89
imp 8148 8150
mp 8149 3331 3331
intro 8152
intro 8153
mp 8151 3331 8154
intro 8155
dne 8156
mp 8142 3331 3331
intro 8158
intro 8159
mp 8144 8157 8160
intro 8161
dne 8162
spec 8137 17 8163
mp 8130 8164 3331
mp 8126 8165 3331
mp 272 8122 8166
* 394 542
= 59 8168
imp 8169 89
all 8170
imp 8171 89
* 7349 1
= 8173 1192
imp 8174 89
all 8175
imp 8176 89
imp 1188 8177
* 542 17
* 8179 1
= 8180 2169
imp 8181 89
all 8182
imp 8183 89
imp 1188 8184
all 8185
spec 2840 127 3331
spec 8186 1 8187
spec 8178 142 8188
imp 3185 1682
imp 874 8190
= 1194 542
imp 8192 89
all 8193
imp 8194 89
all 8191
imp 8196 89
imp 8195 8197
= 1194 549
imp 8199 89
all 8200
imp 8201 89
imp 8198 89
imp 8203 89
imp 8202 8204
mp 8203 3331 3331
intro 8206
intro 8207
mp 8205 3331 8208
intro 8209
dne 8210
mp 8196 3331 3331
intro 8212
intro 8213
mp 8198 8211 8214
intro 8215
dne 8216
spec 8191 1 8217
* 1225 1
= 8219 8022
imp 8220 89
all 8221
imp 8222 89
imp 2796 89
= 142 0
imp 8225 89
imp 8177 1188
imp 8226 8227
imp 3362 89
imp 8184 1188
imp 8229 8230
all 8231
spec 2846 127 3331
spec 8232 1 8233
spec 8228 542 8234
mp 8224 8235 3331
subst 7426 268 5 3331 7428
mp 8148 3331 3331
intro 8238
intro 8239
mp 8151 3331 8240
intro 8241
dne 8242
subst 8047 5 268 8237 8243
mp 8223 8236 8244
mp 3185 8218 8245
= 8219 8027
imp 8247 89
all 8248
imp 8249 89
spec 8228 394 8234
mp 8224 8251 3331
mp 8141 3331 3331
intro 8253
intro 8254
mp 8144 8157 8255
intro 8256
dne 8257
subst 8135 5 268 8237 8258
mp 8250 8252 8259
mp 1682 8246 8260
mp 398 8189 8261
subst 8172 268 5 3331 8262
mp 8110 8167 8263
mp 8106 3331 8264
intro 8265
gen 8266
mp 1164 8101 8267
intro 8268
dne 8269
mp 8066 3331 8270
intro 8271
gen 8272
mp 8042 8062 8273
intro 8274
dne 8275
mp 2873 3331 8276
intro 8277
= 1 2291
= 1461 0
spec 49 17 3331
subst 8280 0 5 6497 8281
refl 7820
law 8283
subst 8279 7820 0 8282 8284
spec 102 1 3331
subst 1188 0 7820 8285 8286
mp 2873 3331 8287
intro 8288
mp 1719 8278 8289
intro 8290
dne 8291
intro 8292
intro 8293
intro 8294
gen 8295
gen 8296
gen 8297
gen 8298
gen 8299
mp 2881 8013 8300
intro 8301
spec 270 1 3331
= 142 208
imp 8304 89
all 8305
spec 213 127 3331
mp 8224 8307 3331
= 163 17
* 163 208
= 8310 235
* 161 208
* 127 208
= 8312 8313
= 161 127
imp 8314 8315
* 1541 208
= 8317 236
= 1541 5
imp 8318 8319
all 8320
spec 244 163 3331
spec 8321 17 8322
spec 8316 1 8323
* 161 1
= 8325 268
* 161 394
= 8327 1
* 1308 5
* 2353 17
= 8330 1
* 1 394
= 1194 8332
spec 66 142 3331
spec 8333 17 8334
subst 8331 161 2289 8335 3331
* 5 1600
= 1 8330
* 1600 5
* 8102 17
= 8340 1
* 127 8060
* 142 2861
= 8343 1
* 8059 142
* 2289 1
* 17 1227
= 8346 8347
* 163 1
* 127 59
= 8349 8350
all 8351
spec 86 5 3331
spec 8352 127 8353
spec 8348 142 8354
* 163 142
= 8327 8332
* 1 142
= 1227 8358
spec 66 127 3331
spec 8359 5 8360
refl 8356
law 8362
subst 8357 163 8059 8361 8363
= 1 8327
* 142 70
= 8325 8366
* 1192 1
* 394 59
= 8368 8369
all 8370
spec 86 127 3331
spec 8371 5 8372
spec 8367 142 8373
subst 8365 8356 8342 8374 8363
subst 8344 8356 8345 8364 8375
subst 8344 8345 8337 8355 8376
* 127 1225
* 142 7349
= 8379 1227
spec 8333 5 8334
refl 8378
law 8382
subst 8380 1225 8060 8381 8383
* 8102 1
* 142 1194
= 8385 8386
spec 8371 142 8372
spec 8387 5 8388
subst 8341 8378 8342 8384 8389
subst 8341 8342 8337 8377 8390
= 8330 7847
spec 8333 127 8334
refl 8329
law 8394
subst 8392 1308 1600 8393 8395
subst 8331 8339 8337 8391 8396
subst 8338 8329 8337 8397 8395
subst 8328 8345 8337 8355 8364
subst 8328 8337 8329 8398 8399
subst 8328 8329 2289 8336 8400
subst 8326 142 208 3331 8401
mp 8311 8324 8402
mp 8309 3331 8403
intro 8404
gen 8405
mp 8306 8308 8406
intro 8407
dne 8408
mp 1185 8303 8409
intro 8410
mp 272 3331 8411
intro 8412
gen 8413
mp 2836 3331 8414
intro 8415
dne 8416
intro 8417
intro 8418
gen 8419
gen 8420
gen 8421
mp 2847 8302 8422
intro 8423
* 1308 1
= 8425 161
imp 8426 89
all 8427
imp 8428 89
spec 8427 1 3331
= 8329 1
* 127 70
* 142 163
= 8433 1227
refl 8432
law 8435
subst 8434 70 5 3331 8436
* 1 2291
= 1 8433
= 8433 1
* 127 7847
* 142 8059
= 8442 1
* 1 378
* 5 1308
= 8445 59
spec 8359 17 8360
refl 8444
law 8448
subst 8446 378 2291 8447 8449
* 1461 17
* 8060 1
* 5 1227
= 8452 8453
spec 86 1 3331
spec 85 127 8455
spec 8454 17 8456
* 268 17
* 1225 127
= 8459 1461
spec 8359 1 8360
refl 8458
law 8462
subst 8460 268 1461 8461 8463
= 1 8459
* 142 59
= 8219 8466
spec 8371 1 8372
spec 8467 17 8468
subst 8465 8458 8441 8469 8463
subst 8443 8458 8451 8464 8470
subst 8443 8451 8444 8457 8471
subst 8443 8444 8438 8450 8472
subst 8434 70 7847 7953 8436
subst 8440 8441 8438 8473 8474
subst 8439 8432 8438 8475 8436
* 2291 1
= 8339 1
* 17 1461
= 8342 1
* 7847 127
* 8059 1
* 5 268
= 8482 8483
spec 85 17 8455
spec 8484 127 8485
* 70 127
= 8356 8358
refl 8487
law 8489
subst 8488 70 7847 7953 8490
= 1 8356
all 8467
spec 86 17 3331
spec 8493 1 8494
spec 8351 127 8495
subst 8492 8487 8479 8496 8490
subst 8480 8487 8481 8491 8497
subst 8480 8481 8438 8486 8498
* 17 268
= 8378 268
refl 8500
law 8502
subst 8501 268 1461 8461 8503
* 1600 1
* 127 1227
= 8505 8506
spec 8493 127 8494
spec 8507 1 8508
subst 8478 8500 8479 8504 8509
subst 8478 8479 8438 8499 8510
= 8329 64
refl 2833
law 8513
subst 8512 378 2291 8447 8514
subst 8431 8477 8438 8511 8515
subst 8431 8438 8432 8476 8516
subst 8431 8432 163 8437 8517
mp 2834 8430 8518
intro 8519
mp 8429 3331 8520
intro 8521
gen 8522
mp 1187 3331 8523
intro 8524
dne 8525
intro 8526
gen 8527
gen 8528
gen 8529
mp 2841 8424 8530
intro 8531
= 25 17
imp 8533 89
all 8534
imp 8535 89
= 128 127
imp 8537 89
all 8538
imp 8539 89
imp 398 2751
all 8541
imp 8542 89
imp 298 8543
imp 8544 89
imp 8545 89
imp 527 8546
imp 8547 89
imp 8548 89
all 8549
imp 8550 89
imp 8540 8551
imp 1841 2826
all 8553
spec 2829 5 3331
spec 8554 5 8555
spec 8552 1 8556
spec 107 5 3331
mp 8536 8557 8558
gen 8559
gen 8560
mp 2832 8532 8561
intro 8562
= 25 313
imp 8564 89
all 8565
imp 8566 89
imp 8567 2826
all 8568
all 8569
imp 2829 8570
all 8571
= 25 0
imp 8573 89
all 8574
imp 8575 89
imp 8576 2826
all 8577
all 8578
ind 2829
imp 446 2741
all 8581
imp 8582 89
imp 92 8583
imp 8584 89
imp 8585 89
imp 298 8586
imp 8587 89
spec 2824 1 3331
= 70 17
imp 8590 89
all 8591
imp 8592 89
imp 446 446
imp 298 8594
all 8595
imp 8596 89
imp 8593 8597
imp 8598 89
imp 8599 89
imp 1188 8600
imp 8601 89
spec 1156 5 3331
mp 8576 8603 3331
subst 1125 5 0 8604 6496
spec 2749 1 3331
subst 8602 0 5 8605 8606
mp 8588 8589 8607
intro 8608
intro 8609
gen 8610
gen 8611
mp 8579 8580 8612
imp 1104 1698
= 1107 17
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
imp 453 8619
imp 8620 89
imp 523 8621
imp 8622 89
imp 8614 8623
imp 8624 89
imp 8625 89
all 8626
spec 1141 5 3382
imp 2817 89
all 8629
imp 8630 89
imp 2789 89
all 8632
imp 7330 2826
imp 3980 2826
all 8635
spec 8636 1 3331
spec 8634 17 8637
spec 282 1 3331
spec 281 127 8639
= 128 591
imp 8641 89
all 8642
imp 8643 89
imp 665 201
imp 2090 8645
imp 123 6529
imp 2069 8647
all 8648
spec 140 208 3331
spec 8649 17 8650
spec 8646 313 8651
mp 8622 3331 3331
intro 8653
intro 8654
mp 8624 3331 8655
intro 8656
dne 8657
= 0 17
imp 8659 89
= 2 127
imp 8661 89
all 8662
imp 8663 89
spec 6471 17 6472
spec 112 17 3331
mp 8664 8665 8666
subst 206 0 17 3331 6508
mp 1104 3331 8668
intro 8669
mp 8660 8667 8670
mp 523 8658 8671
mp 453 3331 3331
intro 8673
intro 8674
mp 8620 8672 8675
intro 8676
dne 8677
mp 453 8652 8678
mp 8644 8679 3331
mp 1890 8640 8680
mp 393 8638 8681
imp 1682 2773
all 8683
imp 8684 89
imp 527 8685
imp 8686 89
imp 8687 89
imp 398 8688
imp 8689 89
imp 8690 89
all 8691
imp 8692 89
spec 8691 1 3331
imp 8225 1859
= 246 394
imp 8696 89
all 8697
imp 8698 89
+ 1194 127
= 8700 142
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
imp 1307 8705
imp 8706 89
imp 8699 8707
imp 8708 89
imp 8695 8709
imp 8710 89
imp 1682 298
imp 527 8712
all 8713
imp 8714 89
imp 398 8715
imp 8716 89
imp 8717 89
imp 446 8718
imp 8719 89
imp 8720 8690
imp 8711 8721
imp 3362 1752
+ 2171 17
= 8724 394
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
imp 713 8729
imp 8730 89
imp 3367 8731
imp 8732 89
imp 8723 8733
imp 8734 89
imp 3185 298
imp 446 8736
all 8737
imp 8738 89
imp 1682 8739
imp 8740 89
imp 8741 89
imp 298 8742
imp 8743 89
imp 3185 8712
all 8745
imp 8746 89
imp 398 8747
imp 8748 89
imp 8749 89
imp 1682 8750
imp 8751 89
imp 8744 8752
imp 8735 8753
all 8754
imp 874 298
imp 446 8756
all 8757
imp 8758 89
imp 3185 8759
imp 8760 89
imp 8761 89
imp 298 8762
imp 8763 89
imp 874 2760
all 8765
imp 8766 89
imp 446 8767
imp 8768 89
imp 8769 89
imp 3185 8770
imp 8771 89
imp 8764 8772
imp 3579 8773
all 8774
all 8775
spec 2822 127 3331
spec 8776 17 8777
spec 8755 5 8778
spec 8722 1 8779
mp 2809 8780 3331
mp 2789 8781 3331
mp 2817 8694 8782
intro 8783
mp 8693 3331 8784
intro 8785
gen 8786
mp 8633 8682 8787
intro 8788
dne 8789
mp 8631 3331 8790
intro 8791
gen 8792
mp 8627 8628 8793
intro 8794
dne 8795
mp 2826 3331 8796
intro 8797
subst 8602 0 5 6497 8606
mp 8588 8589 8799
intro 8800
mp 2826 3331 8801
intro 8802
mp 1719 8798 8803
intro 8804
dne 8805
intro 8806
gen 8807
gen 8808
intro 8809
gen 8810
mp 8572 8613 8811
mp 2830 8563 8812
intro 8813
imp 398 8712
all 8815
imp 8816 89
imp 398 8817
imp 8818 89
imp 8819 89
imp 527 8820
imp 8821 89
imp 8822 8690
imp 1682 2751
all 8824
imp 8825 89
imp 298 8826
imp 8827 89
imp 8828 89
imp 398 8829
imp 8830 89
imp 446 8712
all 8832
imp 8833 89
imp 398 8834
imp 8835 89
imp 8836 89
imp 298 8837
imp 8838 89
imp 8831 8839
all 8840
spec 2771 17 3331
spec 8841 127 8842
spec 8823 1 8843
+ 142 1194
= 1203 8845
imp 8846 89
all 8847
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
+ 142 2169
+ 394 2171
= 8853 8854
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
all 8859
imp 8860 89
imp 8720 8822
imp 8861 8862
+ 394 1648
= 8864 3801
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
all 8869
imp 8870 89
imp 398 8736
all 8872
imp 8873 89
imp 1682 8874
imp 8875 89
imp 8876 89
imp 527 8877
imp 8878 89
imp 8879 8744
imp 8871 8880
all 8881
= 3479 3809
imp 8883 89
all 8884
imp 8885 89
imp 8886 89
all 8887
imp 8888 89
imp 527 8756
all 8890
imp 8891 89
imp 3185 8892
imp 8893 89
imp 8894 89
imp 446 8895
imp 8896 89
imp 8897 8764
imp 8889 8898
all 8899
all 8900
spec 2794 127 3331
spec 8901 5 8902
spec 8882 17 8903
spec 8863 1 8904
imp 8225 1105
+ 1194 5
= 8907 142
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
imp 1317 8912
imp 8913 89
imp 8699 8914
imp 8915 89
imp 8906 8916
imp 8917 89
= 2170 8854
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
all 8923
imp 8924 89
imp 8918 8925
spec 3632 127 3633
spec 8926 5 8927
mp 2809 8928 3331
mp 8852 8905 8929
mp 2789 8930 3331
mp 2781 8844 8931
intro 8932
intro 8933
gen 8934
gen 8935
gen 8936
gen 8937
mp 2823 8814 8938
intro 8939
+ 127 69
+ 0 70
= 8941 8942
imp 8943 89
all 8944
imp 8945 89
imp 8946 89
all 8947
imp 8948 89
spec 1190 1 3331
spec 1189 5 8950
+ 142 69
= 8952 8942
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
all 8957
imp 8958 89
= 8941 2726
imp 8960 89
all 8961
imp 8962 89
imp 8963 89
all 8964
imp 8965 89
+ 142 163
= 8967 3868
imp 8968 89
all 8969
imp 8970 89
imp 8971 89
all 8972
imp 8973 89
+ 394 163
= 8975 2279
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
= 8967 2279
imp 8983 89
all 8984
imp 8985 89
imp 8986 89
all 8987
imp 8988 89
imp 8982 8989
imp 8974 8990
+ 394 1225
= 8992 1237
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
all 8997
imp 8998 89
= 8992 1228
imp 9000 89
all 9001
imp 9002 89
imp 9003 89
all 9004
imp 9005 89
imp 1235 9006
imp 8999 9007
all 9008
spec 1223 1 3331
spec 1222 5 9010
spec 9009 17 9011
spec 8991 0 9012
+ 127 70
= 8952 9014
imp 9015 89
all 9016
imp 9017 89
imp 9018 89
all 9019
imp 9020 89
imp 8982 3875
spec 1247 1 3331
spec 1246 17 9023
spec 9022 5 9024
= 70 394
imp 9026 89
all 9027
imp 9028 89
= 2305 2315
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
all 9034
imp 9035 89
imp 9036 8982
imp 9029 9037
= 268 542
imp 9039 89
all 9040
imp 9041 89
imp 3767 1235
imp 9042 9043
all 9044
spec 1257 1 3331
spec 1256 127 9046
spec 9045 17 9047
spec 9038 5 9048
mp 2778 3331 3331
intro 9050
intro 9051
mp 2780 3331 9052
intro 9053
dne 9054
mp 527 3331 3331
intro 9056
intro 9057
mp 2777 9055 9058
intro 9059
dne 9060
mp 527 9049 9061
mp 1202 9062 3331
mp 9021 9025 9063
mp 8966 9013 9064
spec 1260 1 3331
spec 1259 17 9066
mp 446 3331 3331
intro 9068
intro 9069
mp 2780 3331 9070
intro 9071
dne 9072
mp 446 9067 9073
mp 8959 9065 9074
mp 8949 8951 9075
mp 298 3331 9076
mp 527 3331 9061
imp 1682 446
imp 398 9079
all 9080
imp 9081 89
imp 9029 9082
imp 9083 89
imp 9084 89
imp 7965 9085
mp 9084 3331 3331
intro 9087
intro 9088
mp 9086 3331 9089
intro 9090
dne 9091
mp 9081 3331 3331
intro 9093
intro 9094
mp 9083 9092 9095
intro 9096
dne 9097
spec 9080 1 9098
= 2725 8942
imp 9100 89
all 9101
imp 9102 89
imp 9103 89
all 9104
imp 9105 89
spec 1189 127 8950
+ 542 163
= 9108 3868
imp 9109 89
all 9110
imp 9111 89
imp 9112 89
all 9113
imp 9114 89
= 9108 2279
imp 9116 89
all 9117
imp 9118 89
imp 9119 89
all 9120
imp 9121 89
imp 8982 9122
imp 9115 9123
+ 549 1225
= 9125 1237
imp 9126 89
all 9127
imp 9128 89
imp 9129 89
all 9130
imp 9131 89
= 9125 1228
imp 9133 89
all 9134
imp 9135 89
imp 9136 89
all 9137
imp 9138 89
imp 1235 9139
imp 9132 9140
all 9141
spec 1222 127 9010
spec 9142 17 9143
spec 9124 0 9144
= 8952 7755
imp 9146 89
all 9147
imp 9148 89
imp 9149 89
all 9150
imp 9151 89
spec 9022 127 9024
= 70 542
imp 9154 89
all 9155
imp 9156 89
= 8864 3760
imp 9158 89
all 9159
imp 9160 89
imp 9161 89
all 9162
imp 9163 89
imp 9164 8982
imp 9157 9165
= 268 549
imp 9167 89
all 9168
imp 9169 89
imp 3095 1235
imp 9170 9171
all 9172
spec 1256 142 9046
spec 9173 17 9174
spec 9166 127 9175
mp 398 9176 3331
+ 542 1648
= 9178 3760
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
all 9183
imp 9184 89
+ 542 1650
= 1649 9186
imp 9187 89
all 9188
imp 9189 89
imp 9190 89
all 9191
imp 9192 89
imp 9185 9193
all 3817
spec 1247 142 3331
spec 9195 127 9196
spec 9194 17 9197
mp 2313 9198 3331
mp 8861 9177 9199
mp 9152 9153 9200
mp 2733 9145 9201
mp 446 9067 3331
mp 8959 9202 9203
mp 9106 9107 9204
mp 527 9099 9205
mp 398 9206 3331
intro 9207
intro 9208
gen 9209
mp 2783 9078 9210
intro 9211
mp 2786 9077 9212
intro 9213
intro 9214
intro 9215
gen 9216
gen 9217
gen 9218
gen 9219
mp 2795 8940 9220
intro 9221
mp 2756 3331 3331
intro 9223
intro 9224
mp 2758 3331 9225
intro 9226
dne 9227
mp 298 3331 3331
intro 9229
intro 9230
mp 2755 9228 9231
intro 9232
dne 9233
mp 298 3331 9234
mp 2758 3331 9070
intro 9236
dne 9237
mp 446 3331 9238
imp 527 446
imp 398 9240
imp 6215 89
all 9242
imp 9243 89
all 9241
imp 9245 89
imp 9244 9246
imp 9247 89
imp 9248 89
imp 7965 9249
mp 9248 3331 3331
intro 9251
intro 9252
mp 9250 3331 9253
intro 9254
dne 9255
mp 9245 3331 3331
intro 9257
intro 9258
mp 9247 9256 9259
intro 9260
dne 9261
spec 9241 1 9262
mp 527 9263 3331
mp 446 9264 3331
intro 9265
intro 9266
gen 9267
mp 2762 9239 9268
intro 9269
mp 2765 9235 9270
intro 9271
intro 9272
gen 9273
gen 9274
gen 9275
mp 2772 9222 9276
intro 9277
mp 102 3331 8286
spec 92 1 3331
mp 92 3331 9280
intro 4405
gen 9282
mp 2743 9281 9283
intro 9284
mp 2746 9279 9285
intro 9286
gen 9287
mp 2750 9278 9288
intro 9289
imp 147 89
imp 4089 89
imp 9292 7265
spec 221 127 3331
spec 9293 17 9294
mp 9291 9295 3331
= 8975 3623
imp 9297 89
all 9298
imp 9299 89
imp 9300 89
all 9301
imp 9302 89
imp 9303 1188
imp 1188 9303
imp 9305 89
imp 9304 9306
+ 542 1225
+ 549 1227
= 9308 9309
imp 9310 89
all 9311
imp 9312 89
imp 9313 89
all 9314
imp 9315 89
imp 9316 1165
imp 1165 9316
imp 9318 89
imp 9317 9319
imp 9320 89
imp 3921 9321
+ 549 1192
= 9323 1195
imp 9324 89
all 9325
imp 9326 89
imp 9327 89
all 9328
imp 9329 89
imp 9330 2699
imp 2699 9330
imp 9332 89
imp 9331 9333
imp 9334 89
imp 4086 9335
all 9336
+ 127 2171
= 8853 9338
imp 9339 89
all 9340
imp 9341 89
imp 9342 89
all 9343
imp 9344 89
imp 9345 6059
imp 6059 9345
imp 9347 89
imp 9346 9348
imp 9349 89
imp 120 9350
all 9351
all 9352
spec 2708 5 3331
spec 9353 127 9354
spec 9337 142 9355
spec 9322 1 9356
mp 1834 9357 3331
mp 9305 3331 3331
intro 9359
intro 9360
mp 9307 9358 9361
intro 9362
dne 9363
= 1650 1225
imp 9365 89
all 9366
imp 9367 89
imp 9368 1165
spec 9369 1 3331
+ 8102 1648
+ 8027 1650
= 9371 9372
imp 9373 89
all 9374
imp 9375 89
imp 9376 89
all 9377
imp 9378 89
imp 9379 2722
imp 2722 9379
imp 9381 89
imp 9380 9382
+ 2291 70
= 9384 2289
+ 1600 1
= 9386 1050
+ 8168 860
+ 8131 862
= 9388 9389
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
all 9394
imp 9395 89
imp 9396 3724
imp 3724 9396
imp 9398 89
imp 9397 9399
imp 9400 89
imp 9387 9401
+ 8102 1
= 9403 5
* 542 549
+ 9405 2974
= 9406 3818
imp 9407 89
all 9408
imp 9409 89
imp 9410 89
all 9411
imp 9412 89
= 862 5
imp 9414 89
all 9415
imp 9416 89
imp 9413 9417
imp 9417 9413
imp 9419 89
imp 9418 9420
imp 9421 89
imp 9404 9422
all 9423
= 6862 3549
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
all 9429
imp 9430 89
= 2976 5
imp 9432 89
all 9433
imp 9434 89
imp 9431 9435
imp 9435 9431
imp 9437 89
imp 9436 9438
imp 9439 89
imp 120 9440
all 9441
all 9442
spec 2708 394 3331
spec 9443 2291 9444
spec 9424 2289 9445
spec 9402 70 9446
+ 1600 163
= 9448 1
* 17 128
* 127 6491
= 9451 268
refl 9450
law 9453
subst 9452 128 142 3331 9454
+ 7847 2291
= 1 9451
= 9451 1
+ 1 127
* 17 9459
* 127 6549
= 9461 1
+ 70 2291
+ 163 1600
+ 1 1600
= 9464 9465
refl 9463
law 9467
subst 9466 70 7847 7953 9468
* 127 8
+ 163 268
= 9470 9471
* 142 8
+ 1225 1227
= 9473 9474
all 9475
spec 74 17 3331
spec 9476 1 9477
spec 9472 127 9478
subst 9462 9463 9456 9469 9479
+ 1 142
= 143 9481
spec 15 127 3331
spec 9482 1 9483
subst 9452 128 9459 9484 9454
subst 9458 9460 9456 9480 9485
subst 9457 9450 9456 9486 9454
+ 2291 7847
= 9386 9465
spec 15 2291 3331
spec 9489 7847 9490
= 9448 9386
refl 9384
law 9493
subst 9492 70 7847 7953 9494
subst 9449 9488 9456 9491 9495
subst 9449 9456 9450 9487 9496
subst 9449 9450 2289 9455 9497
mp 9385 9447 9498
mp 9380 3331 3331
intro 9500
intro 9501
mp 9383 9499 9502
intro 9503
dne 9504
+ 8027 1648
+ 8102 1650
= 9506 9507
imp 9508 89
all 9509
imp 9510 89
imp 9511 89
all 9512
imp 9513 89
+ 8131 860
= 9515 3088
imp 9516 89
all 9517
imp 9518 89
imp 9519 89
all 9520
imp 9521 89
= 861 9389
imp 9523 89
all 9524
imp 9525 89
imp 9526 89
all 9527
imp 9528 89
imp 9522 9529
spec 3827 2289 3828
spec 9530 2291 9531
mp 9514 9532 3331
mp 9379 9505 9533
mp 2722 9370 9534
mp 1188 9364 9535
mp 9303 3331 9536
intro 9537
gen 9538
mp 1836 9296 9539
intro 9540
dne 9541
mp 9152 9153 9542
mp 2733 3331 9543
intro 9544
imp 9115 1188
imp 1188 9115
imp 9547 89
imp 9546 9548
= 4081 142
+ 542 1227
= 9125 9551
imp 9552 89
all 9553
imp 9554 89
imp 9555 89
all 9556
imp 9557 89
imp 9558 1165
imp 1165 9558
imp 9560 89
imp 9559 9561
imp 9562 89
imp 9550 9563
+ 720 1192
= 9565 1195
imp 9566 89
all 9567
imp 9568 89
imp 9569 89
all 9570
imp 9571 89
imp 9572 2699
imp 2699 9572
imp 9574 89
imp 9573 9575
imp 9576 89
imp 6808 9577
all 9578
spec 9353 142 9354
spec 9579 127 9580
spec 9564 1 9581
mp 144 9582 3331
mp 9547 3331 3331
intro 9584
intro 9585
mp 9549 9583 9586
intro 9587
dne 9588
imp 9514 2722
imp 2722 9514
imp 9591 89
imp 9590 9592
+ 2289 70
= 9594 2291
+ 1050 1
= 9596 1600
+ 8168 862
= 9515 9598
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
all 9603
imp 9604 89
imp 9605 3724
imp 3724 9605
imp 9607 89
imp 9606 9608
imp 9609 89
imp 9597 9610
+ 8027 1
= 9612 5
* 542 720
+ 9614 2974
= 9615 3818
imp 9616 89
all 9617
imp 9618 89
imp 9619 89
all 9620
imp 9621 89
imp 9622 9417
imp 9417 9622
imp 9624 89
imp 9623 9625
imp 9626 89
imp 9613 9627
all 9628
spec 9443 2289 9444
spec 9629 2291 9630
spec 9611 70 9631
+ 1050 163
= 9633 1
* 17 143
* 127 505
= 9636 268
refl 9635
law 9638
subst 9637 143 127 3331 9639
+ 7847 2289
= 1 9636
= 9636 1
* 17 9481
* 127 7332
= 9645 1
+ 70 2289
+ 163 1050
+ 1 1050
= 9648 9649
refl 9647
law 9651
subst 9650 70 7847 7953 9652
spec 9472 142 9478
subst 9646 9647 9641 9653 9654
spec 6555 1 6556
subst 9637 143 9481 9656 9639
subst 9643 9644 9641 9655 9657
subst 9642 9635 9641 9658 9639
+ 2289 7847
= 9596 9649
spec 15 2289 3331
spec 9661 7847 9662
= 9633 9596
refl 9594
law 9665
subst 9664 70 7847 7953 9666
subst 9634 9660 9641 9663 9667
subst 9634 9641 9635 9659 9668
subst 9634 9635 2291 9640 9669
mp 9595 9632 9670
mp 9590 3331 3331
intro 9672
intro 9673
mp 9593 9671 9674
intro 9675
dne 9676
mp 9514 9677 3331
mp 2722 9370 9678
mp 1188 9589 9679
mp 9115 3331 9680
intro 9681
gen 9682
mp 146 3331 9683
intro 9684
dne 9685
mp 2733 3331 9686
intro 9687
mp 9291 9545 9688
intro 9689
dne 9690
intro 9691
intro 9692
gen 9693
gen 9694
gen 9695
gen 9696
gen 9697
mp 2740 9290 9698
intro 9699
+ 148 1194
= 1193 9701
imp 9702 89
all 9703
imp 9704 89
imp 9705 89
all 9706
imp 9707 89
imp 9708 2699
imp 2699 9708
imp 9710 89
imp 9709 9711
+ 6492 2171
= 2305 9713
imp 9714 89
all 9715
imp 9716 89
imp 9717 89
all 9718
imp 9719 89
imp 9720 6059
imp 6059 9720
imp 9722 89
imp 9721 9723
imp 9724 89
+ 2679 1650
= 3759 9726
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
all 9731
imp 9732 89
imp 9733 3713
imp 3713 9733
imp 9735 89
imp 9734 9736
imp 9737 89
all 9738
spec 2694 127 3331
spec 9739 17 9740
spec 9725 1 9741
mp 9709 3331 3331
intro 9743
intro 9744
mp 9712 9742 9745
intro 9746
dne 9747
= 1 150
refl 25
law 9750
subst 9749 25 5 3331 9751
subst 9036 5 25 9752 3331
mp 9708 9748 9753
intro 9754
mp 2700 3331 9755
mp 9710 3331 3331
intro 9757
intro 9758
mp 9712 9742 9759
intro 9760
dne 9761
mp 2699 9762 3331
subst 9036 25 5 3331 9763
intro 9764
mp 2701 9756 9765
intro 9766
intro 9767
gen 9768
gen 9769
gen 9770
gen 9771
mp 2709 9700 9772
intro 9773
+ 0 1227
= 1236 9775
imp 9776 89
all 9777
imp 9778 89
imp 9779 89
all 9780
imp 9781 89
+ 0 1194
= 2154 9783
imp 9784 89
all 9785
imp 9786 89
imp 9787 89
all 9788
imp 9789 89
imp 9790 2699
spec 1190 17 3331
spec 9791 1 9792
+ 2679 1225
+ 127 0
+ 9795 1227
= 9794 9796
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
+ 2660 1192
+ 17 0
+ 9805 1194
= 9804 9806
imp 9807 89
all 9808
imp 9809 89
imp 9810 89
all 9811
imp 9812 89
= 1203 9783
imp 9814 89
all 9815
imp 9816 89
imp 9817 89
all 9818
imp 9819 89
imp 9813 9820
+ 2658 2169
+ 2660 2171
= 9822 9823
imp 9824 89
all 9825
imp 9826 89
imp 9827 89
all 9828
imp 9829 89
imp 9830 9345
all 9831
+ 2658 1648
+ 2660 1650
= 9833 9834
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
all 9839
imp 9840 89
+ 142 1648
= 9842 3801
imp 9843 89
all 9844
imp 9845 89
imp 9846 89
all 9847
imp 9848 89
imp 9841 9849
all 9850
all 9851
spec 2672 17 3331
spec 9852 1 9853
spec 9832 0 9854
spec 9821 5 9855
+ 142 127
+ 9857 1192
= 9858 1204
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
all 9863
imp 9864 89
+ 5 0
= 1 9805
add0 5
law 9868
refl 9866
law 9870
subst 9867 9866 5 9869 9871
= 2154 8845
imp 9873 89
all 9874
imp 9875 89
imp 9876 89
all 9877
imp 9878 89
refl 8
law 9880
imp 1218 9879
= 2170 9338
imp 9883 89
all 9884
imp 9885 89
imp 9886 89
all 9887
imp 9888 89
imp 2322 9889
all 9890
spec 1247 17 3331
spec 9891 5 9892
spec 9882 8 9893
mp 2687 9894 3331
subst 9879 8 8 9881 9895
subst 9865 5 9866 9872 9896
mp 9803 9856 9897
mp 9782 9793 9898
intro 9899
mp 2688 3331 9900
= 9794 1237
imp 9902 89
all 9903
imp 9904 89
imp 9905 89
all 9906
imp 9907 89
+ 9857 1194
= 2154 9909
imp 9910 89
all 9911
imp 9912 89
imp 9913 89
all 9914
imp 9915 89
imp 9865 9916
spec 9891 8 9892
spec 9917 5 9918
+ 142 0
+ 9920 1194
= 2154 9921
imp 9922 89
all 9923
imp 9924 89
imp 9925 89
all 9926
imp 9927 89
imp 9820 9813
imp 9345 9830
all 9930
imp 9849 9841
all 9932
all 9933
spec 2677 17 3331
spec 9934 1 9935
spec 9931 0 9936
spec 9929 5 9937
imp 2699 9790
spec 1260 17 3331
spec 9939 1 9940
mp 1165 9941 3331
mp 9782 9938 9942
subst 9928 8 8 9881 9943
subst 9865 9866 5 9869 9944
mp 9908 9919 9945
intro 9946
mp 2689 9901 9947
intro 9948
gen 9949
gen 9950
gen 9951
mp 2695 9774 9952
intro 9953
+ 127 394
+ 9955 2169
+ 127 142
+ 9957 2171
= 9956 9958
imp 9959 89
all 9960
imp 9961 89
imp 9962 89
all 9963
imp 9964 89
+ 142 542
+ 9966 1648
+ 142 394
+ 9968 1650
= 9967 9969
imp 9970 89
all 9971
imp 9972 89
imp 9973 89
all 9974
imp 9975 89
+ 9955 8179
= 9977 9958
imp 9978 89
all 9979
imp 9980 89
spec 9974 5 3331
spec 9979 1 3331
= 9977 1
+ 17 1193
+ 394 8179
+ 127 9986
= 9987 1
+ 17 1195
+ 127 8853
= 9990 1
+ 8332 2660
+ 9957 2169
= 1 9993
= 9993 1
+ 2660 8332
+ 9957 1361
= 9997 1
+ 8332 127
+ 17 9999
+ 1361 1
+ 127 10001
+ 1361 128
= 10002 10003
+ 142 8
+ 5 143
= 10005 10006
all 10007
spec 34 17 3331
spec 10008 8332 10009
spec 10004 127 10010
+ 127 8332
+ 17 10012
+ 142 1361
+ 127 10014
= 10015 128
spec 9482 8332 9483
refl 10013
law 10018
subst 10016 10012 9999 10017 10019
+ 9957 1
+ 127 143
= 10021 10022
+ 6491 1
= 10024 10005
all 10025
spec 23 17 3331
spec 10026 127 10027
spec 10023 8332 10028
subst 9998 10013 10000 10020 10029
subst 9998 10000 9992 10011 10030
= 9993 10021
* 1 542
= 2171 10033
spec 66 394 3331
spec 10034 1 10035
refl 2661
law 10037
subst 10032 1194 8332 10036 10038
subst 9995 9996 9992 10031 10039
subst 9994 2661 9992 10040 10038
= 9990 128
= 8853 1
= 8853 143
refl 1195
law 10045
subst 10044 1194 8332 10036 10046
subst 10043 10012 9999 10017 10047
refl 9989
law 10049
subst 10042 1195 9999 10048 10050
subst 9991 10000 9992 10011 10051
subst 9991 9992 2661 10041 10052
= 9987 128
refl 9985
law 10055
subst 10054 1193 1195 3331 10056
subst 9988 9989 2661 10053 10057
+ 979 2658
= 1 9987
+ 979 142
+ 17 10061
* 17 542
+ 10063 1
+ 127 10064
+ 10063 128
= 10065 10066
spec 10008 979 10009
spec 10067 142 10068
= 9986 1
+ 142 979
spec 6555 979 6556
= 9986 4081
spec 10034 5 10035
refl 1193
law 10075
subst 10073 1192 979 10074 10076
subst 10070 10071 10061 10072 10077
subst 10054 1193 10061 10078 10056
subst 9988 10062 10059 10069 10079
subst 10060 9985 10059 10080 10056
+ 2658 979
+ 9955 10063
= 10083 1
+ 17 10071
+ 394 10063
+ 127 10086
= 10087 128
refl 10085
law 10089
subst 10088 10071 10061 10072 10090
+ 9955 1
+ 127 4081
= 10092 10093
spec 10026 142 10027
spec 10094 979 10095
subst 10084 10085 10062 10091 10096
subst 10084 10062 10059 10069 10097
= 9977 10092
refl 2659
law 10100
subst 10099 1192 979 10074 10101
subst 9984 10082 10059 10098 10102
subst 9984 10059 9985 10081 10103
subst 9984 9985 2661 10058 10104
mp 2662 9983 10105
intro 10106
mp 9981 9982 10107
intro 10108
mp 9976 3331 10109
intro 10110
gen 10111
mp 1198 3331 10112
intro 10113
dne 10114
mp 9965 3331 10115
intro 10116
gen 10117
mp 1201 3331 10118
intro 10119
dne 10120
intro 10121
gen 10122
gen 10123
gen 10124
gen 10125
mp 2678 9954 10126
intro 10127
+ 394 1650
= 9178 10129
imp 10130 89
all 10131
imp 10132 89
imp 10133 89
all 10134
imp 10135 89
= 9986 2306
imp 10137 89
all 10138
imp 10139 89
spec 10134 5 3331
spec 10138 1 3331
= 9985 9989
+ 1 9986
+ 1 8853
= 10144 10145
= 9986 8853
imp 10146 10147
+ 542 7129
+ 1 10149
= 10150 13
= 10149 5
imp 10151 10152
all 10153
spec 46 1193 3331
spec 10154 1195 10155
spec 10148 17 10156
= 1 9990
subst 10158 9989 9992 10052 10050
subst 9995 9992 9989 10159 10040
subst 9984 2661 9989 10160 3331
= 1 9977
subst 10162 2659 10059 10103 10101
subst 9988 10059 2659 10163 10080
subst 9988 2659 9989 10161 10164
mp 10143 10157 10165
mp 1196 10142 10166
intro 10167
mp 10140 10141 10168
intro 10169
mp 10136 3331 10170
intro 10171
gen 10172
mp 2664 3331 10173
intro 10174
dne 10175
mp 2313 3331 10176
intro 10177
gen 10178
mp 2667 3331 10179
intro 10180
dne 10181
intro 10182
gen 10183
gen 10184
gen 10185
gen 10186
mp 2673 10128 10187
intro 10188
imp 2642 89
imp 10190 89
all 10191
imp 10192 89
imp 10193 89
imp 409 10194
imp 259 10195
all 10196
imp 10197 89
imp 2190 10198
imp 10199 89
imp 10200 89
imp 219 10201
imp 10202 89
imp 10203 89
imp 259 10204
imp 10205 89
imp 10206 89
all 10207
imp 3994 2985
imp 10209 89
imp 10210 89
all 10211
imp 10212 89
imp 10213 89
imp 409 10214
imp 259 10215
all 10216
imp 10217 89
imp 10193 10218
imp 10219 89
imp 10220 89
imp 219 10221
imp 10222 89
imp 10223 89
imp 259 10224
imp 10225 89
imp 10226 89
all 10227
imp 10228 89
imp 2190 10229
imp 259 10230
imp 1041 2641
imp 10232 89
imp 10233 89
all 10234
imp 10235 89
imp 1678 2985
imp 10237 89
imp 10238 89
all 10239
imp 10240 89
imp 1532 3971
imp 10242 89
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
imp 409 10247
imp 259 10248
all 10249
imp 10250 89
imp 10241 10251
imp 10252 89
imp 10253 89
imp 219 10254
imp 10255 89
imp 10256 89
imp 259 10257
imp 10258 89
imp 10259 89
all 10260
imp 10261 89
imp 10236 10262
imp 259 10263
all 10264
spec 2210 127 3331
spec 10265 17 10266
spec 10231 1 10267
mp 259 10268 3331
mp 2185 10269 3331
imp 859 2641
imp 10271 89
imp 10272 89
all 10273
imp 10274 89
imp 453 10214
imp 259 10276
all 10277
imp 10193 1188
imp 10278 10279
imp 10275 10280
imp 255 10281
imp 3124 2985
imp 10283 89
imp 10284 89
all 10285
imp 10286 89
imp 6567 89
all 10288
imp 10289 89
imp 10290 89
imp 453 10291
imp 259 10292
all 10293
imp 10213 1188
imp 10294 10295
imp 10287 10296
imp 255 10297
all 10298
imp 1460 3971
imp 10300 89
imp 10301 89
all 10302
imp 10303 89
imp 1532 3048
imp 10305 89
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
imp 453 10310
imp 259 10311
all 10312
imp 1678 3971
imp 10314 89
imp 10315 89
all 10316
imp 10317 89
imp 10318 1188
imp 10313 10319
imp 10304 10320
imp 255 10321
all 10322
all 10323
spec 2401 142 3331
spec 10324 127 10325
spec 10299 1 10326
spec 10282 17 10327
mp 259 10328 3331
mp 2190 10329 3331
mp 10197 10330 3331
mp 1664 10331 3331
spec 2590 1 3331
imp 6529 1325
spec 204 5 3331
spec 10334 127 10335
imp 4078 6529
imp 2022 10337
spec 6538 183 6539
spec 10338 127 10339
spec 6546 17 6547
mp 405 10341 3331
mp 616 10340 10342
mp 2086 10343 3331
mp 2090 10336 10344
= 1 69
subst 1698 1 51 3331 3726
spec 53 5 3331
subst 8590 51 1 10347 10348
refl 59
law 10350
subst 10346 59 5 10349 10351
subst 1324 59 127 3331 10352
mp 1844 10345 10353
intro 10354
mp 1697 10333 10355
= 8483 394
* 753 542
= 184 10358
imp 10359 89
all 10360
imp 10361 89
imp 10362 916
all 10363
all 10364
* 7485 5
s 10366
= 695 10367
imp 10368 89
all 10369
imp 10370 89
* 1 10367
+ 10372 127
= 17 10373
imp 10374 89
all 10375
imp 10376 89
imp 10377 89
imp 10371 10378
imp 10379 89
imp 10380 89
imp 10365 10381
imp 10382 89
imp 10383 89
imp 804 10384
imp 10385 89
imp 10386 89
all 10387
imp 10388 89
imp 10389 89
all 10390
imp 10391 89
imp 10392 3971
imp 10393 89
imp 10394 89
all 10395
* 809 542
= 184 10397
imp 10398 89
all 10399
imp 10400 89
imp 10401 3022
all 10402
all 10403
* 720 142
s 10405
* 10406 5
s 10407
= 695 10408
imp 10409 89
all 10410
imp 10411 89
* 1 10408
+ 10413 127
= 17 10414
imp 10415 89
all 10416
imp 10417 89
imp 10418 89
imp 10412 10419
imp 10420 89
imp 10421 89
imp 10404 10422
imp 10423 89
imp 10424 89
imp 804 10425
imp 10426 89
imp 10427 89
all 10428
imp 10429 89
imp 10430 89
all 10431
imp 10432 89
imp 10433 3048
imp 10434 89
imp 10435 89
all 10436
imp 10437 89
imp 6654 3407
imp 10439 89
imp 10440 89
imp 804 10441
imp 10442 89
imp 10443 89
all 10444
imp 10445 89
imp 10446 89
all 10447
imp 10448 89
imp 10449 3971
imp 10450 89
imp 10451 89
all 10452
imp 10453 89
imp 3049 89
imp 10455 89
all 10456
imp 10457 89
imp 2349 4310
all 10459
all 10460
imp 10461 2370
imp 10462 89
imp 10463 89
imp 804 10464
imp 10465 89
imp 10466 89
all 10467
imp 10468 89
imp 10469 89
all 10470
imp 10471 89
imp 10472 4047
imp 10473 89
imp 10474 89
all 10475
imp 10476 89
all 10477
imp 10458 10478
imp 1041 4047
imp 10480 89
imp 10481 89
all 10482
imp 10483 89
imp 2381 6258
imp 10485 89
imp 10486 89
all 10487
imp 10488 89
all 10489
imp 10484 10490
all 10491
spec 2390 549 3331
spec 10492 542 10493
spec 10479 127 10494
mp 10454 10495 3331
spec 10438 1 10496
= 1225 0
imp 1104 10498
* 127 7349
+ 10500 1
= 10501 549
imp 10502 89
imp 1276 10503
imp 10504 89
imp 10505 89
all 10506
imp 10507 89
imp 523 10508
imp 10509 89
imp 10499 10510
imp 10511 89
imp 1697 1936
imp 398 10513
all 10514
imp 10515 89
imp 6038 10516
imp 10517 89
= 1227 720
imp 10519 89
all 10520
imp 10521 89
= 7349 0
imp 2796 10523
* 142 7088
+ 10525 1
= 10526 720
imp 10527 89
imp 1317 10528
imp 10529 89
imp 10530 89
all 10531
imp 10532 89
imp 389 10533
imp 10534 89
imp 10524 10535
imp 10536 89
* 809 549
= 184 10538
imp 10539 89
all 10540
imp 10541 89
imp 10542 3022
all 10543
all 10544
* 720 394
s 10546
* 10547 5
s 10548
= 695 10549
imp 10550 89
all 10551
imp 10552 89
* 1 10549
+ 10554 127
= 17 10555
imp 10556 89
all 10557
imp 10558 89
imp 10559 89
imp 10553 10560
imp 10561 89
imp 10562 89
imp 10545 10563
imp 10564 89
imp 10565 89
imp 804 10566
imp 10567 89
imp 10568 89
all 10569
imp 10570 89
imp 10571 89
all 10572
imp 10573 89
imp 10574 3048
imp 10537 10575
imp 10522 10576
imp 10518 10577
= 1194 753
imp 10579 89
all 10580
imp 10581 89
imp 8225 1124
+ 7349 1
= 10584 753
imp 10585 89
imp 2033 10586
imp 10587 89
imp 10588 89
all 10589
imp 10590 89
imp 8699 10591
imp 10592 89
imp 10583 10593
imp 10594 89
imp 10595 6388
imp 10582 10596
imp 4137 10597
all 10598
spec 6264 17 3331
spec 10599 1225 10600
spec 10578 1 10601
mp 2603 10602 3331
* 17 1225
= 10604 542
spec 9168 1225 3331
mp 10605 10606 3331
intro 10607
mp 9170 10603 10608
+ 10604 0
= 10610 542
imp 10611 89
imp 523 10612
imp 10613 89
imp 10505 10537
= 1318 720
imp 10616 89
imp 1317 10617
imp 10618 89
imp 10619 10595
all 10620
= 1090 753
imp 10622 89
imp 453 10623
imp 10624 89
imp 10625 6235
all 10626
all 10627
spec 1292 542 3331
spec 10628 17 10629
spec 10621 1225 10630
spec 10615 0 10631
spec 2592 17 3331
mp 2603 10633 3331
mp 523 3331 10634
+ 10500 0
= 10636 1
* 5 2289
= 1 10500
= 10500 1
* 17 8060
* 127 2861
= 10642 1
* 7820 142
= 8477 8500
spec 8352 17 8353
spec 10645 142 10646
* 69 142
* 378 394
= 10649 8332
spec 7951 5 7952
refl 10648
law 10652
subst 10650 69 7820 10651 10653
= 1 10649
= 2833 8432
spec 8493 5 8494
spec 10656 142 10657
subst 10655 10648 10641 10658 10653
subst 10643 10648 10644 10654 10659
subst 10643 10644 10638 10647 10660
= 10500 268
refl 10604
law 10663
subst 10662 1225 8060 8381 10664
subst 10640 10641 10638 10661 10665
subst 10639 10604 10638 10666 10664
+ 10638 0
add0 10638
law 10669
+ 1 0
= 10636 10671
refl 10610
law 10673
subst 10672 10604 10638 10666 10674
subst 10637 10668 10638 10670 10675
subst 10637 10638 10604 10667 10676
subst 10637 10604 542 3331 10677
mp 10611 10635 10678
intro 10679
mp 10614 10632 10680
mp 10512 10609 10681
mp 10392 10682 3331
mp 3970 10683 3331
intro 10684
mp 3970 3331 3331
intro 10686
intro 10687
mp 10393 3331 10688
intro 10689
dne 10690
mp 3970 10685 10691
intro 10692
mp 10392 3331 3331
intro 10694
intro 10695
mp 10393 3331 10696
intro 10697
dne 10698
mp 10392 10693 10699
intro 10700
mp 10394 10701 3331
mp 89 3331 10702
intro 10703
gen 10704
mp 10396 10497 10705
intro 10706
dne 10707
intro 10708
= 10604 1
* 142 69
= 10711 1
= 1227 1308
subst 10346 59 17 3331 10351
refl 378
law 10715
subst 10713 17 59 10714 10716
subst 10712 378 394 3331 10717
* 1 8059
= 1 10711
* 127 64
* 142 7820
= 10722 1
* 1 163
* 5 161
= 10725 59
refl 10724
law 10727
subst 10726 163 8059 8361 10728
* 1461 5
spec 8454 5 8456
* 268 5
* 1225 17
= 10733 7847
refl 10732
law 10735
subst 10734 268 1461 8461 10736
= 1 10733
spec 8467 5 8468
subst 10738 10732 10721 10739 10736
subst 10723 10732 10730 10737 10740
subst 10723 10730 10724 10731 10741
subst 10723 10724 10719 10729 10742
= 10711 1227
refl 8350
law 10745
subst 10744 59 64 7850 10746
subst 10712 10721 10719 10743 10747
subst 10720 8350 10719 10748 10746
* 5 1461
= 10641 1
* 64 127
* 7820 1
* 5 70
= 10753 10754
spec 85 5 8455
spec 10755 127 10756
* 59 127
= 10648 8358
refl 10758
law 10760
subst 10759 59 64 7850 10761
= 1 10648
spec 8352 1 8353
spec 84 127 10764
subst 10763 10758 10750 10765 10761
subst 10751 10758 10752 10762 10766
subst 10751 10752 10719 10757 10767
= 10604 70
refl 8483
law 10770
subst 10769 268 1461 8461 10771
subst 10710 10750 10719 10768 10772
subst 10710 10719 8350 10749 10773
subst 10710 8350 394 10718 10774
mp 10357 10709 10775
mp 89 3331 10776
intro 10777
gen 10778
mp 297 3331 10779
intro 10780
dne 10781
intro 10782
mp 2585 3331 9231
intro 10784
dne 10785
mp 298 10783 10786
intro 10787
mp 1704 3331 3331
intro 10789
intro 10790
mp 2585 3331 10791
intro 10792
dne 10793
mp 1704 10788 10794
intro 10795
mp 2586 10796 3331
mp 89 3331 10797
intro 10798
gen 10799
mp 2588 10356 10800
intro 10801
dne 10802
mp 89 3331 10803
intro 10804
gen 10805
mp 445 10332 10806
intro 10807
dne 10808
intro 10809
mp 10197 3331 3331
intro 10811
intro 10812
mp 10199 3331 10813
intro 10814
dne 10815
mp 10197 10810 10816
intro 10817
mp 2190 3331 3331
intro 10819
intro 10820
mp 10199 3331 10821
intro 10822
dne 10823
mp 2190 10818 10824
intro 10825
mp 10200 3331 3331
intro 10827
intro 10828
mp 10202 3331 10829
intro 10830
dne 10831
mp 10200 10826 10832
intro 10833
mp 219 3331 3331
intro 10835
intro 10836
mp 10202 3331 10837
intro 10838
dne 10839
mp 219 10834 10840
intro 10841
mp 10203 3331 3331
intro 10843
intro 10844
mp 10205 3331 10845
intro 10846
dne 10847
mp 10203 10842 10848
intro 10849
mp 259 3331 3331
intro 10851
intro 10852
mp 10205 3331 10853
intro 10854
dne 10855
mp 259 10850 10856
intro 10857
mp 10206 10858 3331
mp 89 3331 10859
intro 10860
gen 10861
mp 10208 10270 10862
intro 10863
dne 10864
intro 10865
intro 10866
intro 10867
intro 10868
intro 10869
gen 10870
gen 10871
gen 10872
gen 10873
mp 2657 10189 10874
intro 10875
spec 117 51 3331
mp 4156 4164 10877
mp 1703 3331 6155
intro 10879
dne 10880
mp 1696 10878 10881
intro 10882
gen 10883
mp 2593 10876 10884
intro 10885
imp 409 2590
all 10887
all 10888
= 7 6
imp 10890 89
all 10891
imp 10892 89
= 7 183
imp 10894 89
all 10895
imp 10896 89
imp 10897 2590
spec 10888 208 3331
spec 10898 1 10899
spec 107 208 3331
mp 10893 10900 10901
gen 10902
intro 10903
all 10898
imp 10888 10905
all 10906
= 7 0
imp 10908 89
all 10909
imp 10910 89
imp 10911 2590
all 10912
ind 10888
spec 196 1 3331
imp 112 201
imp 978 10916
spec 8649 0 8650
spec 10917 1 10918
mp 10911 10919 3331
spec 112 1 3331
mp 112 10920 10921
mp 195 10915 10922
intro 10923
dne 10924
intro 10925
gen 10926
mp 10913 10914 10927
spec 1734 1 3331
imp 3689 1696
imp 259 10930
spec 225 51 3331
spec 10931 1 10932
spec 6471 1 6472
mp 112 10934 10921
subst 206 0 1 3331 6508
mp 206 3331 10936
intro 10937
mp 4149 10935 10938
mp 259 10933 10939
refl 51
law 10941
subst 879 51 1 3331 10942
mp 879 3331 10943
intro 10944
mp 3689 10940 10945
mp 1696 10929 10946
mp 1705 10947 3331
imp 1704 2555
imp 10949 89
imp 10950 89
all 10951
imp 10952 89
imp 453 2590
spec 10954 1 3331
mp 409 10955 3331
spec 3690 1 3691
mp 1696 10957 3331
mp 3688 10958 10347
intro 10959
mp 1697 10956 10960
imp 527 89
imp 1704 10962
imp 10963 89
imp 10964 89
all 10965
imp 10966 89
spec 10965 1 3331
imp 1165 1188
imp 9244 10969
spec 2406 1 3331
spec 2405 5 10971
spec 10970 17 10972
mp 298 10973 3331
mp 9244 10974 3331
mp 446 10789 10975
intro 10976
mp 10950 10968 10977
intro 10978
intro 10979
mp 298 10980 10786
intro 10981
mp 1704 10982 10794
intro 10983
mp 2586 10984 3331
mp 10967 3331 10985
intro 10986
gen 10987
mp 2588 10961 10988
intro 10989
dne 10990
intro 10991
mp 409 3331 3331
intro 10993
intro 10994
mp 1725 3331 10995
intro 10996
dne 10997
mp 409 10992 10998
intro 10999
mp 1725 3331 6155
intro 11001
dne 11002
mp 1696 11000 11003
intro 11004
mp 1726 3331 3331
intro 11006
intro 11007
mp 1728 3331 11008
intro 11009
dne 11010
mp 1726 11005 11011
intro 11012
mp 1728 3331 9231
intro 11014
dne 11015
mp 298 11013 11016
intro 11017
mp 1729 11018 3331
mp 10953 3331 11019
intro 11020
gen 11021
mp 1731 10948 11022
intro 11023
dne 11024
mp 2589 3331 11025
intro 11026
imp 92 89
imp 1704 11028
imp 11029 89
spec 2587 1 3331
mp 92 10789 9280
intro 11032
mp 11030 11031 11033
intro 11034
mp 2589 3331 11035
intro 11036
mp 1705 11027 11037
intro 11038
dne 11039
mp 2589 3331 11040
intro 11041
* 788 1
= 11043 5
imp 11044 89
all 11045
imp 11046 89
imp 11047 89
imp 2584 11048
imp 11049 89
spec 2587 788 3331
mp 2584 3331 3331
spec 102 788 3331
subst 11047 0 1 3727 11053
mp 11047 11052 11054
intro 11055
mp 11050 11051 11056
intro 11057
mp 2589 3331 11058
intro 11059
mp 207 11042 11060
intro 11061
dne 11062
intro 11063
intro 11064
imp 1276 2590
spec 11066 1 3331
imp 136 201
imp 770 11068
spec 8649 5 8650
spec 11069 17 11070
mp 409 11071 3331
imp 6545 136
spec 282 5 3331
spec 11073 17 11074
mp 616 11075 3331
mp 405 11072 11076
mp 453 11067 11077
intro 11078
gen 11079
mp 10888 11065 11080
intro 11081
gen 11082
intro 11083
gen 11084
mp 10907 10928 11085
mp 10889 10904 11086
mp 2591 10886 11087
intro 11088
= 8 51
imp 11090 89
all 11091
imp 11092 89
imp 2577 89
imp 11093 11094
imp 1696 11095
all 11096
s 788
+ 11098 1
* 788 788
= 11099 11100
imp 11101 89
all 11102
imp 11103 89
= 11099 2424
imp 11105 89
all 11106
imp 11107 89
imp 219 11094
imp 1696 11109
all 11110
imp 11111 2584
imp 11108 11112
imp 2573 11113
spec 2568 788 3331
spec 11114 51 11115
+ 788 0
= 11117 788
spec 2571 0 3331
= 11117 1
+ 51 51
= 1 11121
= 11121 1
+ 51 0
s 11124
= 11125 208
add0 51
law 11127
refl 11125
law 11129
subst 11126 11124 51 11128 11130
addS 51 0
law 11132
subst 11123 11125 788 11131 11133
refl 11121
law 11135
subst 11122 11121 788 11134 11136
refl 788
law 11138
subst 2578 788 11121 11137 11139
+ 11121 0
add0 11121
law 11142
= 11117 10671
refl 11117
law 11145
subst 11144 788 11121 11137 11146
subst 11120 11141 11121 11143 11147
subst 11120 11121 788 11140 11148
mp 11118 11119 11149
intro 11150
mp 2573 11116 11151
+ 11098 51
= 11153 11100
spec 11102 51 3331
= 11153 1
+ 51 11121
+ 51 11157
= 1 11100
= 11100 1
* 11121 11121
= 11161 1
+ 11121 11121
+ 11121 1
+ 51 246
= 11164 11165
+ 51 5
+ 11167 1
+ 51 8
= 11168 11169
all 11170
spec 23 51 3331
spec 11171 51 11172
spec 11166 11121 11173
* 51 11121
+ 11175 11175
= 11176 1
+ 11121 11175
= 11178 11164
= 11175 1
+ 2414 2414
= 11181 1
+ 51 2414
= 11183 246
spec 56 51 3331
refl 11183
law 11186
subst 11184 2414 51 11185 11187
+ 1 2414
= 11181 11189
refl 11181
law 11191
subst 11190 2414 51 11185 11192
subst 11182 11183 11121 11188 11193
* 51 246
+ 2414 55
= 11195 11196
* 51 8
+ 790 55
= 11198 11199
all 11200
spec 74 51 3331
spec 11201 51 11202
spec 11197 51 11203
subst 11180 11181 11121 11194 11204
refl 11178
law 11206
subst 11179 11175 11121 11205 11207
+ 1 11175
= 11176 11209
refl 11176
law 11211
subst 11210 11175 11121 11205 11212
subst 11177 11178 11163 11208 11213
* 11121 1
+ 55 55
= 11215 11216
* 11167 1
+ 55 59
= 11218 11219
all 11220
spec 80 51 3331
spec 11221 51 11222
spec 11217 11121 11223
subst 11162 11176 11163 11214 11224
subst 11162 11163 11158 11174 11225
* 11121 788
= 11227 11215
refl 11227
law 11229
subst 11228 788 11121 11137 11230
* 1 788
= 11100 11232
refl 11100
law 11234
subst 11233 788 11121 11137 11235
subst 11160 11227 11161 11231 11236
subst 11160 11161 11158 11226 11237
subst 11159 11100 11158 11238 11235
+ 11157 51
= 11240 1
+ 11121 51
+ 51 11242
= 11243 246
spec 11166 51 11173
refl 11243
law 11246
subst 11244 11242 11157 11245 11247
+ 11157 1
+ 51 11164
= 11249 11250
spec 11171 11121 11172
spec 11251 51 11252
subst 11241 11243 11158 11248 11253
+ 1 51
= 11153 11255
= 11098 1
s 11121
= 1 11242
= 11242 1
s 11141
= 11261 208
refl 11261
law 11263
subst 11262 11141 11121 11143 11264
addS 11121 0
law 11266
subst 11260 11261 11258 11265 11267
refl 11242
law 11269
subst 11259 11242 11258 11268 11270
= 11098 208
refl 11098
law 11273
subst 11272 788 11121 11137 11274
subst 11257 11258 11242 11271 11275
subst 11257 11242 11157 11245 11276
refl 11153
law 11278
subst 11256 11098 11157 11277 11279
subst 11156 11240 11158 11254 11280
subst 11156 11158 11100 11239 11281
mp 11154 11155 11282
intro 11283
mp 11104 11152 11284
= 789 51
imp 11286 89
all 11287
imp 11288 89
spec 196 51 3331
imp 123 1696
imp 2483 11291
all 11292
spec 140 788 3331
spec 11293 1 11294
spec 11292 51 11295
mp 1696 11296 3331
mp 11093 11297 3331
mp 11289 11290 11298
intro 11299
intro 11300
intro 11301
gen 11302
mp 11097 11285 11303
mp 2584 11089 11304
intro 11305
= 2430 142
imp 11307 89
all 11308
imp 11309 89
= 592 2424
imp 11311 89
all 11312
imp 11313 89
imp 11314 89
imp 11310 11315
imp 11316 89
imp 11317 123
all 11318
imp 11319 2555
imp 1696 11320
all 11321
imp 11322 89
imp 2483 11323
imp 11324 89
imp 2564 11325
imp 11325 2564
imp 11327 89
imp 11326 11328
spec 2553 5 3331
mp 11327 3331 3331
intro 11331
intro 11332
mp 11329 11330 11333
intro 11334
dne 11335
mp 2483 3331 3331
imp 294 10962
imp 1696 11338
spec 11339 1 3331
mp 1696 11340 3331
imp 6529 89
imp 11342 294
spec 2152 5 3331
spec 11343 1 11344
imp 11317 89
all 11346
spec 2471 17 3331
= 592 142
imp 11349 89
all 11350
imp 11351 89
spec 196 127 3331
* 313 313
+ 11354 1
= 11355 142
imp 11356 89
all 11357
imp 11358 89
= 592 11354
imp 11360 89
all 11361
imp 11362 89
* 591 591
= 3454 11364
imp 11365 89
all 11366
imp 11367 89
+ 11364 1
= 11369 5
imp 11370 89
all 11371
imp 11372 89
imp 11373 7260
imp 11368 11374
= 5009 17
imp 11376 89
all 11377
imp 11378 89
imp 123 6484
imp 11379 11380
all 11381
* 183 183
spec 140 313 3331
spec 11382 11383 11384
spec 11375 127 11385
mp 11363 11386 3331
= 11355 369
imp 11388 89
all 11389
imp 11390 89
= 11369 2519
imp 11392 89
all 11393
imp 11394 89
= 2520 5
imp 11396 89
all 11397
imp 11398 89
imp 11399 11373
imp 11395 11400
* 593 593
+ 11402 1
= 11403 17
imp 11404 89
all 11405
imp 11406 89
= 11403 5
imp 11408 89
all 11409
imp 11410 89
imp 123 11411
imp 11407 11412
all 11413
* 1 1
spec 140 11383 3331
spec 11414 11415 11416
spec 11401 127 11417
= 11369 69
imp 11419 89
all 11420
imp 11421 89
imp 4078 11422
imp 6535 11423
= 3454 127
imp 11425 89
all 11426
imp 11427 89
* 593 17
+ 11429 1
= 11430 163
imp 11431 89
all 11432
imp 11433 89
imp 123 11434
imp 11428 11435
all 11436
= 5009 127
imp 11438 89
all 11439
imp 11440 89
* 1042 17
+ 11442 1
= 11443 163
imp 11444 89
all 11445
imp 11446 89
imp 123 11447
imp 11441 11448
all 11449
all 11450
spec 172 183 3331
spec 11451 1 11452
spec 11437 183 11453
spec 11424 1 11454
imp 136 4078
imp 2492 11456
= 3454 17
imp 11458 89
all 11459
imp 11460 89
imp 123 7260
imp 11461 11462
all 11463
spec 140 183 3331
spec 11464 5 11465
spec 11457 1 11466
mp 2069 11467 3331
= 2430 394
imp 11469 89
all 11470
imp 11471 89
= 3454 2424
imp 11473 89
all 11474
imp 11475 89
imp 11476 89
imp 11472 11477
imp 11478 89
imp 11479 136
spec 11480 1 3331
mp 11317 11481 3331
mp 123 11468 11482
mp 6529 11455 11483
mp 6529 11484 11483
mp 11391 11418 11485
mp 11310 3331 3331
intro 11487
intro 11488
mp 11316 3331 11489
intro 11490
dne 11491
mp 11310 11486 11492
mp 11359 11387 11493
mp 11352 11353 11494
mp 89 3331 11495
intro 11496
gen 11497
mp 11347 11348 11498
intro 11499
dne 11500
intro 11501
mp 2150 11345 11502
mp 219 11341 11503
mp 446 11504 3331
intro 11505
intro 11506
intro 11507
gen 11508
mp 11322 11337 11509
intro 11510
mp 11325 11336 11511
intro 11512
intro 11513
intro 11514
gen 11515
gen 11516
mp 2569 11306 11517
intro 11518
mp 1696 3331 10881
imp 2535 89
all 11521
spec 2471 5 3331
imp 6529 1705
imp 2597 11524
imp 1165 11525
spec 2487 5 3331
spec 11526 17 11527
mp 9244 11528 3331
mp 2483 11529 3331
= 695 183
imp 11531 89
all 11532
imp 11533 89
imp 201 6529
imp 11534 11535
spec 6538 208 6539
spec 11536 17 11537
spec 6546 1 6547
imp 11317 136
spec 11540 1 3331
mp 2535 11541 3331
mp 123 11539 11542
mp 188 11538 11543
imp 11317 1276
spec 2517 17 3331
mp 2597 3331 3331
intro 11547
intro 11548
mp 2602 3331 11549
intro 11550
dne 11551
mp 2597 11546 11552
spec 11545 1 11553
mp 2535 11554 3331
mp 453 11544 11555
mp 770 11530 11556
mp 2603 11557 3331
mp 89 3331 11558
intro 11559
gen 11560
mp 11522 11523 11561
intro 11562
dne 11563
intro 11564
intro 11565
intro 11566
gen 11567
mp 2545 11520 11568
intro 11569
intro 11570
mp 2549 3331 11571
mp 1696 10929 3331
mp 1705 11573 3331
imp 11479 123
all 11575
imp 11576 10962
imp 1696 11577
spec 11578 1 3331
spec 1722 1 3331
spec 1721 17 11580
= 64 17
spec 444 5 3331
= 7820 1
subst 10346 59 64 7850 10351
subst 11584 59 17 3331 11585
mp 11582 11583 11586
intro 11587
mp 446 11581 11588
spec 4150 17 4151
spec 4158 17 4163
mp 4156 11591 10877
mp 2597 11592 3331
mp 523 11590 11593
subst 1105 17 0 3331 7272
mp 8659 11594 11595
intro 11596
mp 2842 11589 11597
mp 206 11598 10936
intro 11599
mp 4149 10935 11600
mp 259 10933 11601
spec 10334 17 10335
mp 770 11603 3331
subst 1324 59 17 3331 10352
mp 1842 11604 11605
intro 11606
mp 879 11607 10943
intro 11608
mp 3689 11602 11609
mp 1696 11579 11610
= 2520 142
imp 11612 89
all 11613
imp 11614 89
* 127 127
+ 11616 1
= 11617 394
imp 11618 89
all 11619
imp 11620 89
imp 11621 11480
= 2520 542
imp 11623 89
all 11624
imp 11625 89
= 2430 542
imp 11627 89
all 11628
imp 11629 89
= 5009 2424
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
imp 11630 11635
imp 11636 89
imp 11637 123
imp 11626 11638
all 11639
spec 2539 127 3331
spec 11640 5 11641
spec 11622 1 11642
all 1279
imp 11644 89
= 2520 378
imp 11646 89
all 11647
imp 11648 89
= 11617 1308
imp 11650 89
all 11651
imp 11652 89
+ 1308 1
= 11654 5
imp 11655 89
all 11656
imp 11657 89
= 11617 5
imp 11659 89
all 11660
imp 11661 89
imp 11658 11662
imp 11653 11663
* 142 142
+ 11665 1
= 11666 17
imp 11667 89
all 11668
imp 11669 89
= 11666 5
imp 11671 89
all 11672
imp 11673 89
imp 123 11674
imp 11670 11675
all 11676
spec 140 369 3331
spec 11677 69 11678
spec 11664 127 11679
= 11617 1225
imp 11681 89
all 11682
imp 11683 89
imp 136 11684
imp 1837 11685
= 162 1192
imp 11687 89
all 11688
imp 11689 89
imp 123 11690
imp 3924 11691
all 11692
= 4081 127
imp 11694 89
all 11695
imp 11696 89
= 10584 163
imp 11698 89
all 11699
imp 11700 89
imp 123 11701
imp 11697 11702
all 11703
all 11704
spec 172 5 3331
spec 11705 17 11706
spec 11693 5 11707
spec 11686 5 11708
imp 132 89
imp 665 89
imp 11711 393
spec 221 17 3331
spec 11712 5 11713
mp 11710 11714 3331
mp 405 11709 11715
mp 8536 11716 8558
mp 11649 11680 11717
= 69 127
= 378 1
imp 11720 11658
spec 125 69 3331
spec 11721 127 11722
mp 11719 11723 3331
mp 11645 11718 11724
mp 11615 11643 11725
mp 11317 11726 3331
intro 11727
gen 11728
mp 11319 11611 11729
mp 446 11730 11588
mp 89 3331 11731
intro 11732
all 11540
spec 11578 5 3331
mp 2483 11735 3331
= 11617 142
imp 11737 89
all 11738
imp 11739 89
= 11666 394
imp 11741 89
all 11742
imp 11743 89
imp 11479 665
imp 11744 11745
spec 11640 17 11641
spec 11746 1 11747
= 11617 378
imp 11749 89
all 11750
imp 11751 89
= 11666 1308
imp 11753 89
all 11754
imp 11755 89
imp 11658 11674
imp 11756 11757
* 394 394
+ 11759 1
= 11760 17
imp 11761 89
all 11762
imp 11763 89
= 11760 5
imp 11765 89
all 11766
imp 11767 89
imp 123 11768
imp 11764 11769
all 11770
spec 140 2519 3331
spec 11771 69 11772
spec 11758 127 11773
= 143 142
imp 11775 89
all 11776
imp 11777 89
= 11666 1225
imp 11779 89
all 11780
imp 11781 89
imp 665 11782
imp 11778 11783
imp 6494 89
all 11785
imp 11786 89
= 10584 1192
imp 11788 89
all 11789
imp 11790 89
imp 123 11791
imp 11787 11792
all 11793
= 6683 127
imp 11795 89
all 11796
imp 11797 89
+ 8179 1
= 11799 163
imp 11800 89
all 11801
imp 11802 89
imp 123 11803
imp 11798 11804
all 11805
all 11806
spec 172 17 3331
spec 11807 17 11808
spec 11794 17 11809
spec 11784 5 11810
spec 107 17 3331
mp 8540 11811 11812
mp 132 11813 3331
mp 11752 11774 11814
mp 11645 11815 11724
mp 11740 11748 11816
mp 11317 11817 3331
intro 11818
gen 11819
mp 11734 11736 11820
mp 9244 11821 3331
mp 89 3331 11822
intro 11823
mp 215 11733 11824
intro 11825
dne 11826
mp 89 3331 11827
intro 11828
gen 11829
mp 297 3331 11830
intro 11831
dne 11832
intro 11833
mp 409 11834 10998
intro 11835
mp 1696 11836 11003
intro 11837
mp 1726 11838 11011
intro 11839
mp 298 11840 11016
intro 11841
mp 1729 11842 3331
mp 89 3331 11843
intro 11844
gen 11845
mp 1731 11574 11846
intro 11847
dne 11848
intro 11849
dne 11850
intro 11851
mp 2545 3331 3331
intro 11853
intro 11854
mp 2547 3331 11855
intro 11856
dne 11857
mp 2545 11852 11858
intro 11859
mp 2547 3331 6155
intro 11861
dne 11862
mp 1696 11860 11863
intro 11864
mp 2548 11865 3331
intro 11866
mp 2550 11572 11867
intro 11868
gen 11869
mp 2554 11519 11870
intro 11871
spec 2152 1 3331
spec 2151 5 11873
= 695 127
imp 11875 89
all 11876
imp 11877 89
spec 196 17 3331
+ 2424 1
= 11880 127
imp 11881 89
all 11882
imp 11883 89
= 592 11383
imp 11885 89
all 11886
imp 11887 89
+ 11383 1
= 11889 5
imp 11890 89
all 11891
imp 11892 89
imp 11893 4078
imp 11888 11894
* 208 208
spec 11464 11896 11465
spec 11895 17 11897
mp 2532 3331 3331
intro 11899
intro 11900
mp 2534 3331 11901
intro 11902
dne 11903
mp 2532 11898 11904
= 11880 2519
imp 11906 89
all 11907
imp 11908 89
= 11889 11616
imp 11910 89
all 11911
imp 11912 89
imp 11662 11893
imp 11913 11914
= 11355 17
imp 11916 89
all 11917
imp 11918 89
= 11355 5
imp 11920 89
all 11921
imp 11922 89
imp 123 11923
imp 11919 11924
all 11925
spec 140 11896 3331
spec 11926 369 11927
spec 11915 17 11928
= 11889 163
imp 11930 89
all 11931
imp 11932 89
imp 201 11933
imp 770 11934
* 313 17
+ 11936 1
= 11937 1225
imp 11938 89
all 11939
imp 11940 89
imp 123 11941
imp 2086 11942
all 11943
* 591 17
+ 11945 1
= 11946 163
imp 11947 89
all 11948
imp 11949 89
imp 123 11950
imp 2492 11951
all 11952
all 11953
spec 172 208 3331
spec 11954 5 11955
spec 11944 208 11956
spec 11935 5 11957
mp 409 11958 3331
mp 409 11959 3331
mp 11909 11929 11960
mp 2524 11961 3331
mp 11884 11905 11962
mp 11878 11879 11963
intro 11964
mp 1724 11874 11965
intro 11966
intro 11967
gen 11968
gen 11969
gen 11970
mp 2540 11872 11971
intro 11972
imp 2535 453
imp 2597 11974
spec 2514 5 3331
spec 11975 1 11976
mp 2483 11977 3331
mp 2449 11978 3331
intro 11979
gen 11980
intro 11981
gen 11982
mp 2518 11973 11983
intro 11984
imp 302 453
spec 589 5 3331
spec 11986 1 11987
= 184 17
imp 11989 89
all 11990
imp 11991 89
spec 196 5 3331
= 2520 17
imp 11994 89
all 11995
imp 11996 89
= 184 2519
imp 11998 89
all 11999
imp 12000 89
= 695 11616
imp 12002 89
all 12003
imp 12004 89
imp 11662 6529
imp 12005 12006
spec 6538 369 6539
spec 12007 5 12008
spec 2510 5 3331
mp 2483 12010 3331
mp 12001 12009 12011
= 2520 369
imp 12013 89
all 12014
imp 12015 89
= 11617 2519
imp 12017 89
all 12018
imp 12019 89
imp 11399 11662
imp 12020 12021
spec 11677 11415 11678
spec 12022 5 12023
= 11617 69
imp 12025 89
all 12026
imp 12027 89
imp 136 12028
imp 132 12029
spec 11705 1 11706
spec 170 5 12031
spec 12030 1 12032
mp 123 12033 3331
mp 123 12034 3331
mp 12016 12024 12035
mp 2442 3331 3331
intro 12037
intro 12038
mp 2448 3331 12039
intro 12040
dne 12041
mp 2442 12036 12042
mp 11997 12012 12043
mp 11992 11993 12044
intro 12045
mp 215 11988 12046
intro 12047
intro 12048
gen 12049
gen 12050
mp 2515 11985 12051
intro 12052
+ 791 1
= 12054 369
imp 12055 89
all 12056
imp 12057 89
= 7 791
imp 12059 89
all 12060
imp 12061 89
* 51 17
s 12063
= 184 12064
imp 12065 89
all 12066
imp 12067 89
+ 12064 1
= 12069 5
imp 12070 89
all 12071
imp 12072 89
imp 12073 201
imp 12068 12074
s 55
spec 8649 12076 8650
spec 12075 11415 12077
= 208 12076
= 6 1
imp 12080 201
spec 125 208 3331
spec 12081 12076 12082
= 1 791
= 791 1
spec 15 1 3331
spec 14 51 12086
+ 5 51
= 1 12088
= 12088 1
s 10671
s 9866
= 12092 208
add0 1
law 12094
refl 12091
law 12096
subst 12093 10671 1 12095 12097
addS 1 0
law 12099
subst 12090 12091 208 12098 12100
refl 11255
law 12102
subst 12089 11255 208 12101 12103
= 791 208
spec 56 1 3331
refl 12076
law 12107
subst 12105 55 1 12106 12108
subst 12085 208 11255 12104 12109
subst 12085 11255 246 12087 12110
subst 12084 12076 246 12111 12108
subst 12080 11255 246 12087 12104
subst 12080 246 12076 12112 12113
mp 12079 12083 12114
mp 12062 12078 12115
= 12069 2519
imp 12117 89
all 12118
imp 12119 89
imp 11399 12073
imp 12120 12121
* 51 127
s 12123
+ 12124 1
= 12125 17
imp 12126 89
all 12127
imp 12128 89
= 12125 5
imp 12130 89
all 12131
imp 12132 89
imp 123 12133
imp 12129 12134
all 12135
spec 140 12076 3331
spec 12136 11415 12137
spec 12122 11415 12138
= 12069 69
imp 12140 89
all 12141
imp 12142 89
imp 123 12143
imp 255 12144
imp 2483 12145
= 12069 163
imp 12147 89
all 12148
imp 12149 89
imp 123 12150
imp 255 12151
imp 2597 12152
all 12153
all 12154
spec 2504 51 3331
spec 12155 1 12156
spec 12154 1 12157
spec 12146 1 12158
mp 1696 12159 3331
mp 1696 10878 3331
mp 259 12160 12161
spec 107 1 3331
mp 107 12162 12163
mp 12058 12139 12164
= 11415 11415
= 369 1
imp 12167 11399
spec 125 11415 3331
spec 12168 11415 12169
refl 11415
law 12171
mp 12166 12170 12172
mp 2434 12165 12173
mp 12058 12116 12174
intro 12175
gen 12176
mp 2511 12053 12177
intro 12178
= 2494 11945
imp 12180 89
all 12181
imp 12182 89
* 593 127
= 1543 12184
imp 12185 89
all 12186
imp 12187 89
+ 12184 1
= 12189 5
imp 12190 89
all 12191
imp 12192 89
= 1543 5
imp 12194 89
all 12195
imp 12196 89
imp 12193 12197
imp 12188 12198
= 6964 17
imp 12200 89
all 12201
imp 12202 89
= 6964 5
imp 12204 89
all 12205
imp 12206 89
imp 123 12207
imp 12203 12208
all 12209
s 163
spec 140 12211 3331
spec 12210 7053 12212
spec 12199 70 12213
+ 161 51
+ 12215 1
= 12216 11945
imp 12217 89
all 12218
imp 12219 89
= 2494 12215
imp 12221 89
all 12222
imp 12223 89
+ 1541 51
= 1543 12225
imp 12226 89
all 12227
imp 12228 89
+ 12225 1
= 12230 5
imp 12231 89
all 12232
imp 12233 89
imp 12234 12197
imp 12229 12235
+ 163 51
spec 12210 12237 12212
spec 12236 7053 12238
= 12211 12237
= 2493 1
imp 12241 12197
spec 125 12211 3331
spec 12242 12237 12243
+ 51 8059
= 1 12215
= 12215 1
+ 8059 51
+ 2289 1
+ 1 2289
= 12249 12250
spec 15 8059 3331
spec 12251 51 12252
= 12215 11255
refl 12237
law 12255
subst 12254 163 8059 8361 12256
subst 12247 12248 12245 12253 12257
subst 12246 12237 12245 12258 12256
s 8059
+ 2289 51
= 1 12261
= 12261 1
+ 8059 0
s 12264
+ 2289 0
s 12266
= 12267 208
add0 8059
law 12269
refl 12265
law 12271
subst 12268 12264 8059 12270 12272
addS 8059 0
law 12274
subst 12263 12265 12260 12273 12275
refl 12248
law 12277
subst 12262 12248 12260 12276 12278
= 2493 208
refl 12211
law 12281
subst 12280 163 8059 8361 12282
subst 12241 12260 12248 12279 12283
subst 12241 12248 12245 12253 12284
subst 12241 12245 12237 12259 12285
mp 12240 12244 12286
mp 12224 12239 12287
+ 161 17
+ 12289 1
= 12290 11945
imp 12291 89
all 12292
imp 12293 89
= 12216 12289
imp 12295 89
all 12296
imp 12297 89
+ 1541 127
= 12230 12299
imp 12300 89
all 12301
imp 12302 89
+ 12299 1
= 12304 5
imp 12305 89
all 12306
imp 12307 89
imp 12308 12234
imp 12303 12309
+ 6962 51
+ 12311 1
= 12312 17
imp 12313 89
all 12314
imp 12315 89
= 12312 5
imp 12317 89
all 12318
imp 12319 89
imp 123 12320
imp 12316 12321
all 12322
+ 163 5
spec 140 12237 3331
spec 12323 12324 12325
spec 12310 7053 12326
= 162 161
imp 12328 89
all 12329
imp 12330 89
+ 1541 1
= 12332 1541
imp 12333 89
all 12334
imp 12335 89
+ 1541 5
= 12230 12337
imp 12338 89
all 12339
imp 12340 89
imp 259 12341
imp 12336 12342
+ 6962 1
= 12344 6962
imp 12345 89
all 12346
imp 12347 89
+ 6962 17
+ 12349 1
+ 6962 5
= 12350 12351
imp 12352 89
all 12353
imp 12354 89
imp 123 12355
imp 12348 12356
all 12357
* 549 394
+ 12359 1
= 12360 127
imp 12361 89
all 12362
imp 12363 89
+ 12359 17
+ 12365 1
= 12366 150
imp 12367 89
all 12368
imp 12369 89
imp 123 12370
imp 12364 12371
all 12372
all 12373
spec 159 163 3331
spec 12374 163 12375
spec 12358 51 12376
spec 12343 5 12377
spec 107 163 3331
mp 12331 12378 12379
mp 255 12380 3331
mp 12298 12327 12381
= 12324 7053
= 12289 1
imp 12384 12308
spec 125 12324 3331
spec 12385 7053 12386
+ 5 8059
= 1 11945
= 11945 1
+ 51 127
* 12391 5
+ 51 142
* 12393 17
= 12394 1
+ 790 163
+ 12063 161
= 12397 1
+ 5 163
+ 17 161
= 12400 25
refl 12399
law 12402
subst 12401 163 8059 8361 12403
+ 1 161
= 12397 12405
spec 56 5 3331
refl 12396
law 12408
subst 12406 790 5 12407 12409
subst 12398 12399 12388 12404 12410
* 12393 1
+ 55 1227
= 12412 12413
spec 11221 127 11222
spec 12414 5 12415
subst 12395 12396 12388 12411 12416
= 11945 7847
= 591 1
+ 127 51
spec 9482 51 9483
+ 142 51
= 1 12422
= 12422 1
s 9795
s 9920
= 12426 208
add0 127
law 12428
refl 12425
law 12430
subst 12427 9795 127 12429 12431
addS 127 0
law 12433
subst 12424 12425 313 12432 12434
refl 12420
law 12436
subst 12423 12420 313 12435 12437
subst 12419 12420 12391 12421 12438
refl 7053
law 12440
subst 12418 313 12391 12439 12441
subst 12390 12392 12388 12417 12442
subst 12389 7053 12388 12443 12441
+ 8059 5
spec 12251 5 12252
= 12289 42
refl 12324
law 12448
subst 12447 163 8059 8361 12449
subst 12384 12445 12388 12446 12450
subst 12384 12388 7053 12444 12451
mp 12383 12387 12452
mp 12294 12382 12453
mp 12220 12288 12454
mp 12183 12214 12455
= 3454 142
imp 12457 89
all 12458
imp 12459 89
= 12189 1225
imp 12461 89
all 12462
imp 12463 89
imp 136 12464
imp 12460 12465
= 11443 1192
imp 12467 89
all 12468
imp 12469 89
imp 123 12470
imp 7300 12471
all 12472
= 5167 127
imp 12474 89
all 12475
imp 12476 89
* 3391 17
+ 12478 1
= 12479 163
imp 12480 89
all 12481
imp 12482 89
imp 123 12483
imp 12477 12484
all 12485
all 12486
spec 172 313 3331
spec 12487 17 12488
spec 12473 5 12489
spec 12466 1 12490
mp 2492 12491 3331
mp 123 12492 3331
mp 11950 12456 12493
intro 12494
intro 12495
intro 12496
gen 12497
gen 12498
gen 12499
gen 12500
mp 2505 12179 12501
intro 12502
= 17 51
imp 12504 89
imp 1325 1705
imp 12505 12506
imp 1165 12507
spec 2478 5 3331
spec 12508 1 12509
mp 1188 12510 3331
= 51 5
spec 3690 5 3691
mp 2483 12513 3331
subst 1125 5 51 3331 6496
mp 12512 12514 12515
intro 12516
mp 2474 12511 12517
spec 10334 1 10335
mp 201 12519 3331
mp 202 12518 12520
intro 12521
intro 12522
intro 12523
gen 12524
gen 12525
mp 2488 12503 12526
intro 12527
mp 1701 3331 3331
intro 12529
intro 12530
mp 1703 3331 12531
intro 12532
dne 12533
spec 1700 5 12534
mp 1188 12535 3331
mp 2474 12536 3331
mp 119 3331 12537
intro 12538
intro 12539
intro 12540
intro 12541
gen 12542
gen 12543
mp 2479 12528 12544
intro 12545
= 2430 183
imp 12547 89
all 12548
imp 12549 89
= 3646 2424
imp 12551 89
all 12552
imp 12553 89
imp 12554 89
imp 12550 12555
imp 12556 89
imp 12557 89
all 12558
imp 12559 89
imp 2471 12560
all 12561
= 2430 0
imp 12563 89
all 12564
imp 12565 89
= 246 2424
imp 12567 89
all 12568
imp 12569 89
imp 12570 89
imp 12566 12571
imp 12572 89
imp 12573 89
all 12574
imp 12575 89
ind 2471
spec 12574 0 3331
mp 2421 12578 3331
intro 12579
mp 12576 12577 12580
= 2430 591
imp 12582 89
all 12583
imp 12584 89
+ 1053 1
= 12586 2424
imp 12587 89
all 12588
imp 12589 89
imp 12590 89
imp 12585 12591
imp 12592 89
imp 12593 89
all 12594
imp 12595 89
imp 2535 12596
spec 2467 5 3331
spec 12597 1 12598
mp 2449 12599 3331
mp 2465 3331 12600
intro 12601
gen 12602
mp 2470 3331 12603
intro 12604
dne 12605
intro 12606
gen 12607
mp 12562 12581 12608
mp 2472 12546 12609
intro 12610
= 11880 183
imp 12612 89
all 12613
imp 12614 89
* 3640 3640
= 3646 12616
imp 12617 89
all 12618
imp 12619 89
imp 12620 89
imp 12615 12621
imp 12622 89
spec 2463 208 3331
* 813 813
= 7 12625
imp 12626 89
all 12627
imp 12628 89
imp 12629 89
imp 11893 12630
imp 12631 89
= 8 11383
imp 12633 89
all 12634
imp 12635 89
= 2424 1
imp 12636 12637
imp 11893 12638
spec 229 11896 3331
spec 12639 6 12640
= 2455 5
imp 12642 89
all 12643
imp 12644 89
imp 12645 89
= 8 313
imp 12647 89
all 12648
imp 12649 89
imp 12646 12650
spec 2152 6 3331
spec 12651 11896 12652
mp 12555 12653 3331
mp 12615 12641 12654
mp 2446 3331 3331
intro 12656
intro 12657
mp 2448 3331 12658
intro 12659
dne 12660
mp 2446 12655 12661
spec 2437 208 3331
subst 12632 11896 6 12662 12663
mp 12623 12624 12664
intro 12665
mp 2465 3331 12666
intro 12667
spec 2463 1 3331
= 25 183
imp 12670 89
all 12671
imp 12672 89
imp 136 11399
imp 2524 12674
= 11617 17
imp 12676 89
all 12677
imp 12678 89
imp 123 11662
imp 12679 12680
all 12681
spec 140 11415 3331
spec 12682 5 12683
spec 12675 6 12684
mp 2442 12685 12042
spec 117 5 3331
mp 12673 12686 12687
mp 12550 3331 12688
mp 12554 12689 3331
intro 12690
mp 12557 12669 12691
intro 12692
mp 2465 3331 12693
intro 12694
mp 12555 12668 12695
intro 12696
dne 12697
intro 12698
gen 12699
gen 12700
mp 2468 12611 12701
intro 12702
spec 107 11415 3331
mp 2434 3331 12704
spec 2428 1 3331
mp 2428 12705 12706
intro 12707
gen 12708
mp 2438 12703 12709
intro 12710
s 11415
+ 1 1
+ 12712 12713
= 12714 11896
spec 2426 12713 3331
+ 5 5
+ 2422 12717
= 12718 1
+ 1 11415
+ 1 12720
+ 51 12721
= 1 2424
* 246 246
* 11167 11167
= 12725 1
+ 246 12720
spec 11171 1 11172
spec 11170 12720 12728
* 1 246
+ 11195 12730
* 51 11167
* 5 11167
+ 12732 12733
= 12734 1
+ 246 12730
+ 11167 12733
= 12737 11168
= 12733 1
+ 52 11415
* 5 51
+ 12741 369
+ 1 369
= 12742 12743
spec 53 1 3331
refl 12740
law 12746
subst 12744 52 1 12745 12747
* 5 246
+ 12741 59
= 12749 12750
spec 74 1 3331
spec 73 51 12752
spec 12751 1 12753
subst 12739 12740 12720 12748 12754
refl 12736
law 12756
subst 12738 12730 12720 12755 12757
+ 1 12733
= 12734 12759
= 12732 1
+ 2414 790
= 12762 1
+ 51 55
+ 51 790
= 12765 246
refl 12764
law 12767
subst 12766 55 1 12106 12768
+ 1 790
= 12762 12770
refl 11196
law 12772
subst 12771 2414 51 11185 12773
subst 12763 12764 246 12769 12774
spec 11197 1 11203
subst 12761 11196 246 12775 12776
refl 12731
law 12778
subst 12760 11195 246 12777 12779
subst 12735 12736 12727 12758 12780
spec 11221 1 11222
spec 11220 246 12782
subst 12726 12731 12727 12781 12783
subst 12726 12727 12722 12729 12784
* 246 208
* 11167 6
= 12787 11218
refl 12786
law 12789
subst 12788 208 246 12113 12790
* 1 6
= 2424 12792
refl 11896
law 12794
subst 12793 208 246 12113 12795
subst 12637 12786 12724 12791 12796
subst 12637 12724 12722 12785 12797
subst 12723 11896 12722 12798 12795
+ 51 11415
+ 12800 12713
+ 51 369
+ 12802 12717
= 12803 1
+ 11415 12713
+ 51 12805
+ 369 12717
+ 51 12807
= 12808 246
= 12807 1
+ 11415 1
+ 1 12811
+ 369 5
+ 5 12813
= 12814 8
= 2430 12743
spec 15 11415 3331
spec 12816 1 12817
refl 12812
law 12819
subst 12815 12811 12720 12818 12820
+ 369 8
+ 5 2430
= 12822 12823
+ 2519 8
+ 5 2520
= 12825 12826
all 12827
spec 34 11415 3331
spec 12828 1 12829
spec 12824 1 12830
subst 12810 12812 12721 12821 12831
refl 12806
law 12833
subst 12809 12805 12721 12832 12834
+ 12802 1
+ 51 2430
= 12836 12837
spec 11171 11415 11172
spec 12838 12713 12839
subst 12804 12806 12722 12835 12840
+ 1 12717
= 12718 12842
= 2422 1
+ 11415 51
spec 12816 51 12817
+ 369 51
= 1 12847
= 12847 1
+ 11415 0
s 12850
+ 369 0
s 12852
= 12853 208
add0 11415
law 12855
refl 12851
law 12857
subst 12854 12850 11415 12856 12858
addS 11415 0
law 12860
subst 12849 12851 12712 12859 12861
refl 12845
law 12863
subst 12848 12845 12712 12862 12864
subst 12844 12845 12800 12846 12865
refl 12714
law 12867
subst 12843 12712 12800 12866 12868
subst 12719 12801 12722 12841 12869
subst 12719 12722 11896 12799 12870
mp 12715 12716 12871
intro 12872
gen 12873
mp 2429 12711 12874
intro 12875
+ 2408 0
= 12877 0
spec 2411 0 3331
= 12877 1
+ 0 0
add0 0
law 12882
= 12877 10671
mul0 0
law 12885
refl 12877
law 12887
subst 12884 2408 0 12886 12888
subst 12880 12881 0 12883 12889
mp 12878 12879 12890
intro 12891
mp 2413 3331 12892
= 11124 2414
spec 2416 0 3331
= 11124 1
= 1 2414
refl 2414
law 12898
subst 12897 2414 51 11185 12899
subst 12896 51 2414 12900 11128
mp 12894 12895 12901
intro 12902
mp 2418 12893 12903
intro 12904
mp 2421 12876 12905
intro 12906
= 1227 17
imp 12908 89
all 12909
imp 12910 89
= 1194 127
imp 12912 89
all 12913
imp 12914 89
= 8466 17
spec 12913 59 3331
* 394 69
= 12918 1
* 7349 5
= 12920 1
= 12920 64
refl 8219
law 12923
subst 12922 1225 127 3331 12924
subst 12921 268 17 3331 12925
= 1 12920
* 394 70
= 8173 12928
* 2169 1
* 542 59
= 12930 12931
all 12932
spec 86 142 3331
spec 12933 5 12934
spec 12929 1 12935
subst 12927 8219 8466 12936 12924
subst 12919 8219 17 12926 12937
mp 12916 12917 12938
intro 12939
mp 12915 3331 12940
intro 12941
gen 12942
mp 271 3331 12943
intro 12944
dne 12945
mp 12911 3331 12946
intro 12947
gen 12948
mp 271 3331 12949
intro 12950
dne 12951
intro 12952
intro 12953
gen 12954
gen 12955
gen 12956
mp 2407 12907 12957
intro 12958
+ 163 1
= 12960 17
imp 12961 89
imp 1276 12962
imp 12963 89
imp 12964 89
all 12965
imp 12966 89
imp 12967 89
all 12968
spec 1102 1 3331
spec 1101 5 12970
mp 255 12971 3331
imp 1317 10214
imp 259 12973
spec 12974 1 3331
mp 259 12975 10939
mp 1276 12976 3331
* 753 549
+ 12978 542
= 184 12979
imp 12980 89
all 12981
imp 12982 89
imp 12983 829
all 12984
all 12985
+ 12359 142
s 12987
* 12988 5
s 12989
= 695 12990
imp 12991 89
all 12992
imp 12993 89
* 1 12990
+ 12995 127
= 17 12996
imp 12997 89
all 12998
imp 12999 89
imp 13000 89
imp 12994 13001
imp 13002 89
imp 13003 89
imp 12986 13004
imp 13005 89
imp 13006 89
imp 804 13007
imp 13008 89
imp 13009 89
all 13010
imp 13011 89
imp 13012 89
all 13013
imp 13014 89
imp 13015 2641
imp 13016 89
imp 13017 89
all 13018
imp 13019 89
= 184 12978
imp 13021 89
all 13022
imp 13023 89
imp 13024 829
all 13025
all 13026
s 12359
* 13028 5
s 13029
= 695 13030
imp 13031 89
all 13032
imp 13033 89
* 1 13030
+ 13035 127
= 17 13036
imp 13037 89
all 13038
imp 13039 89
imp 13040 89
imp 13034 13041
imp 13042 89
imp 13043 89
imp 13027 13044
imp 13045 89
imp 13046 89
imp 804 13047
imp 13048 89
imp 13049 89
all 13050
imp 13051 89
imp 13052 89
all 13053
imp 13054 89
imp 13055 2641
imp 13056 89
imp 13057 89
all 13058
imp 13059 89
* 809 720
= 184 13061
imp 13062 89
all 13063
imp 13064 89
imp 13065 2942
all 13066
all 13067
* 720 542
s 13069
* 13070 5
s 13071
= 695 13072
imp 13073 89
all 13074
imp 13075 89
* 1 13072
+ 13077 127
= 17 13078
imp 13079 89
all 13080
imp 13081 89
imp 13082 89
imp 13076 13083
imp 13084 89
imp 13085 89
imp 13068 13086
imp 13087 89
imp 13088 89
imp 804 13089
imp 13090 89
imp 13091 89
all 13092
imp 13093 89
imp 13094 89
all 13095
imp 13096 89
imp 13097 2985
imp 13098 89
imp 13099 89
all 13100
imp 13101 89
+ 13061 542
= 184 13103
imp 13104 89
all 13105
imp 13106 89
imp 13107 2942
all 13108
all 13109
+ 13069 142
s 13111
* 13112 5
s 13113
= 695 13114
imp 13115 89
all 13116
imp 13117 89
* 1 13114
+ 13119 127
= 17 13120
imp 13121 89
all 13122
imp 13123 89
imp 13124 89
imp 13118 13125
imp 13126 89
imp 13127 89
imp 13110 13128
imp 13129 89
imp 13130 89
imp 804 13131
imp 13132 89
imp 13133 89
all 13134
imp 13135 89
imp 13136 89
all 13137
imp 13138 89
imp 13139 2985
imp 13140 89
imp 13141 89
all 13142
imp 13143 89
imp 13144 10213
imp 13102 13145
imp 930 3971
imp 13147 89
imp 13148 89
all 13149
imp 13150 89
imp 2235 916
all 13152
all 13153
imp 13154 2256
imp 13155 89
imp 13156 89
imp 804 13157
imp 13158 89
imp 13159 89
all 13160
imp 13161 89
imp 13162 89
all 13163
imp 13164 89
imp 13165 3971
imp 13166 89
imp 13167 89
all 13168
imp 13169 89
imp 13170 10290
imp 13151 13171
all 13172
imp 1460 3048
imp 13174 89
imp 13175 89
all 13176
imp 13177 89
imp 2267 3048
imp 13179 89
imp 13180 89
all 13181
imp 13182 89
imp 1678 3048
imp 13184 89
imp 13185 89
all 13186
imp 13187 89
imp 13183 13188
imp 13178 13189
all 13190
all 13191
spec 2277 394 3331
spec 13192 142 13193
spec 13173 163 13194
spec 13146 1 13195
imp 10401 2942
all 13197
all 13198
imp 13199 10422
imp 13200 89
imp 13201 89
imp 804 13202
imp 13203 89
imp 13204 89
all 13205
imp 13206 89
imp 13207 89
all 13208
imp 13209 89
imp 13210 2985
imp 13211 89
imp 13212 89
all 13213
imp 13214 89
imp 2349 916
all 13216
all 13217
imp 13218 2370
imp 13219 89
imp 13220 89
imp 804 13221
imp 13222 89
imp 13223 89
all 13224
imp 13225 89
imp 13226 89
all 13227
imp 13228 89
imp 13229 3971
imp 13230 89
imp 13231 89
all 13232
imp 13233 89
all 13234
imp 10213 13235
imp 1041 3971
imp 13237 89
imp 13238 89
all 13239
imp 13240 89
imp 2381 3048
imp 13242 89
imp 13243 89
all 13244
imp 13245 89
all 13246
imp 13241 13247
all 13248
spec 2390 394 3331
spec 13249 142 13250
spec 13236 127 13251
mp 3920 13252 3331
spec 13215 5 13253
mp 13060 13196 13254
+ 161 5
= 1 13256
refl 12960
law 13258
subst 13257 12960 17 3331 13259
subst 10213 17 12960 13260 3331
mp 13020 13255 13261
mp 10193 12977 13262
intro 13263
dne 13264
mp 1252 3331 13265
intro 13266
spec 1250 5 3331
= 161 1
= 161 162
+ 163 0
+ 161 0
= 1 13272
= 13272 1
= 13272 10671
refl 13271
law 13276
subst 13275 163 8059 8361 13277
subst 13274 12264 8059 12270 13278
subst 13273 13271 8059 13279 13277
subst 13269 8059 13271 13280 8361
subst 13270 0 1 3727 13281
subst 13269 12960 17 3331 13282
mp 8309 13268 13283
intro 13284
mp 1252 3331 13285
intro 13286
mp 207 13267 13287
intro 13288
dne 13289
intro 13290
mp 12961 3331 3331
intro 13292
intro 13293
mp 12963 3331 13294
intro 13295
dne 13296
mp 12961 13291 13297
intro 13298
mp 1276 3331 3331
intro 13300
intro 13301
mp 12963 3331 13302
intro 13303
dne 13304
mp 1276 13299 13305
intro 13306
mp 12964 13307 3331
mp 1252 3331 13308
intro 13309
gen 13310
mp 12966 3331 13311
intro 13312
dne 13313
mp 272 3331 13314
intro 13315
gen 13316
mp 12969 12972 13317
intro 13318
dne 13319
intro 13320
intro 13321
intro 13322
intro 13323
gen 13324
gen 13325
gen 13326
gen 13327
mp 2402 12959 13328
intro 13329
* 549 1042
= 184 13331
imp 13332 89
all 13333
imp 13334 89
imp 13335 1446
all 13336
all 13337
* 394 591
s 13339
* 13340 5
s 13341
= 695 13342
imp 13343 89
all 13344
imp 13345 89
* 1 13342
+ 13347 127
= 17 13348
imp 13349 89
all 13350
imp 13351 89
imp 13352 89
imp 13346 13353
imp 13354 89
imp 13355 89
imp 13338 13356
imp 13357 89
imp 13358 89
imp 804 13359
imp 13360 89
imp 13361 89
all 13362
imp 13363 89
imp 13364 89
all 13365
imp 13366 89
imp 13367 2180
imp 13368 89
imp 13369 89
all 13370
imp 13371 89
imp 2386 13372
all 13373
* 542 0
= 184 13375
imp 13376 89
all 13377
imp 13378 89
imp 13379 1026
all 13380
all 13381
* 142 0
s 13383
* 13384 5
s 13385
= 695 13386
imp 13387 89
all 13388
imp 13389 89
* 1 13386
+ 13391 127
= 17 13392
imp 13393 89
all 13394
imp 13395 89
imp 13396 89
imp 13390 13397
imp 13398 89
imp 13399 89
imp 13382 13400
imp 13401 89
imp 13402 89
imp 804 13403
imp 13404 89
imp 13405 89
all 13406
imp 13407 89
imp 13408 89
all 13409
imp 13410 89
imp 13411 2163
imp 13412 89
imp 13413 89
all 13414
imp 13415 89
ind 2386
* 1 0
* 5 0
= 1 13419
mul0 1
law 13421
refl 13418
law 13423
subst 13420 13418 0 13422 13424
imp 1379 998
imp 13426 89
imp 13427 89
imp 804 13428
imp 13429 89
imp 13430 89
all 13431
imp 13432 89
imp 13433 89
all 13434
imp 13435 89
+ 51 1225
+ 51 1227
= 13437 13438
imp 13439 89
all 13440
imp 13441 89
imp 13442 89
all 13443
imp 13444 89
imp 13445 89
imp 13436 13446
imp 13447 89
imp 978 1026
all 13449
all 13450
imp 13451 1392
imp 13452 89
imp 13453 89
imp 804 13454
imp 13455 89
imp 13456 89
all 13457
imp 13458 89
imp 13459 89
all 13460
imp 13461 89
imp 13462 2163
imp 13463 89
imp 13464 89
spec 13465 51 3331
spec 1009 5 3331
mp 13436 3331 13467
= 2154 1204
imp 13469 89
all 13470
imp 13471 89
imp 13472 89
all 13473
imp 13474 89
spec 2287 17 3331
spec 13475 51 13476
mp 13445 13468 13477
intro 13478
mp 13448 13466 13479
intro 13480
subst 2185 0 13418 13425 13481
mp 13416 13417 13482
+ 59 5
+ 69 17
= 13485 1
+ 64 5
* 17 6
= 1 13488
= 13488 1
* 17 11167
= 13491 1
+ 5 64
= 25 42
spec 15 5 3331
spec 13494 64 13495
+ 6582 69
= 13497 1
+ 5 59
+ 17 69
= 13500 25
refl 13499
law 13502
subst 13501 59 64 7850 13503
+ 1 69
= 13497 13505
refl 12750
law 13507
subst 13506 12741 5 10348 13508
subst 13498 13499 13493 13504 13509
* 17 246
+ 6582 70
= 13511 13512
all 9472
spec 74 5 3331
spec 13514 51 13515
spec 13513 1 13516
subst 13492 12750 13493 13510 13517
subst 13492 13493 13487 13496 13518
= 13488 70
refl 236
law 13521
subst 13520 208 246 12113 13522
subst 13490 12749 13487 13519 13523
subst 13489 236 13487 13524 13522
= 13485 42
refl 13484
law 13527
subst 13526 59 64 7850 13528
subst 13486 13487 236 13525 13529
* 720 549
= 184 13531
imp 13532 89
all 13533
imp 13534 89
imp 13535 1518
all 13536
all 13537
* 542 394
s 13539
* 13540 5
s 13541
= 695 13542
imp 13543 89
all 13544
imp 13545 89
* 1 13542
+ 13547 127
= 17 13548
imp 13549 89
all 13550
imp 13551 89
imp 13552 89
imp 13546 13553
imp 13554 89
imp 13555 89
imp 13538 13556
imp 13557 89
imp 13558 89
imp 804 13559
imp 13560 89
imp 13561 89
all 13562
imp 13563 89
imp 13564 89
all 13565
imp 13566 89
imp 13567 1659
imp 13568 89
imp 13569 89
all 13570
imp 13571 89
+ 13531 542
= 184 13573
imp 13574 89
all 13575
imp 13576 89
imp 13577 1518
all 13578
all 13579
+ 13539 142
s 13581
* 13582 5
s 13583
= 695 13584
imp 13585 89
all 13586
imp 13587 89
* 1 13584
+ 13589 127
= 17 13590
imp 13591 89
all 13592
imp 13593 89
imp 13594 89
imp 13588 13595
imp 13596 89
imp 13597 89
imp 13580 13598
imp 13599 89
imp 13600 89
imp 804 13601
imp 13602 89
imp 13603 89
all 13604
imp 13605 89
imp 13606 89
all 13607
imp 13608 89
imp 13609 1659
imp 13610 89
imp 13611 89
all 13612
imp 13613 89
imp 2190 13614
imp 13572 13615
imp 2235 829
all 13617
all 13618
imp 13619 2256
imp 13620 89
imp 13621 89
imp 804 13622
imp 13623 89
imp 13624 89
all 13625
imp 13626 89
imp 13627 89
all 13628
imp 13629 89
imp 13630 2641
imp 13631 89
imp 13632 89
all 13633
imp 13634 89
imp 10193 13635
imp 10275 13636
all 13637
imp 1460 2985
imp 13639 89
imp 13640 89
all 13641
imp 13642 89
imp 2267 2985
imp 13644 89
imp 13645 89
all 13646
imp 13647 89
imp 10241 13648
imp 13643 13649
all 13650
all 13651
spec 2343 127 3331
spec 13652 17 13653
spec 13638 59 13654
spec 13616 5 13655
mp 2386 13656 3331
mp 2230 13657 3331
subst 2190 13484 236 13530 13658
intro 13659
gen 13660
mp 13374 13483 13661
intro 13662
gen 13663
gen 13664
gen 13665
mp 2391 13330 13666
intro 13667
+ 720 549
= 184 13669
imp 13670 89
all 13671
imp 13672 89
imp 13673 1518
all 13674
all 13675
+ 542 394
s 13677
* 13678 5
s 13679
= 695 13680
imp 13681 89
all 13682
imp 13683 89
* 1 13680
+ 13685 127
= 17 13686
imp 13687 89
all 13688
imp 13689 89
imp 13690 89
imp 13684 13691
imp 13692 89
imp 13693 89
imp 13676 13694
imp 13695 89
imp 13696 89
imp 804 13697
imp 13698 89
imp 13699 89
all 13700
imp 13701 89
imp 13702 89
all 13703
imp 13704 89
imp 13705 1659
imp 13706 89
imp 13707 89
all 13708
imp 13709 89
imp 3173 1659
imp 13711 89
imp 13712 89
all 13713
+ 753 720
= 184 13715
imp 13716 89
all 13717
imp 13718 89
imp 13719 829
all 13720
all 13721
s 2231
* 13723 5
s 13724
= 695 13725
imp 13726 89
all 13727
imp 13728 89
* 1 13725
+ 13730 127
= 17 13731
imp 13732 89
all 13733
imp 13734 89
imp 13735 89
imp 13729 13736
imp 13737 89
imp 13738 89
imp 13722 13739
imp 13740 89
imp 13741 89
imp 804 13742
imp 13743 89
imp 13744 89
all 13745
imp 13746 89
imp 13747 89
all 13748
imp 13749 89
imp 13750 2641
imp 13751 89
imp 13752 89
all 13753
imp 13754 89
s 1308
+ 13756 1
= 13757 13680
imp 13758 89
all 13759
imp 13760 89
+ 13685 1308
= 17 13762
imp 13763 89
all 13764
imp 13765 89
imp 13766 89
imp 13761 13767
imp 13768 89
imp 13769 89
imp 13676 13770
imp 13771 89
imp 13772 89
imp 804 13773
imp 13774 89
imp 13775 89
all 13776
imp 13777 89
imp 13778 89
all 13779
imp 13780 89
+ 378 1648
= 13782 1651
imp 13783 89
all 13784
imp 13785 89
imp 13786 89
all 13787
imp 13788 89
imp 13789 89
imp 13781 13790
imp 13791 89
spec 13753 59 3331
= 1543 13725
imp 13794 89
all 13795
imp 13796 89
+ 13730 1541
= 17 13798
imp 13799 89
all 13800
imp 13801 89
imp 13802 89
imp 13797 13803
imp 13804 89
imp 13805 89
imp 13722 13806
imp 13807 89
imp 13808 89
imp 804 13809
imp 13810 89
imp 13811 89
all 13812
imp 13813 89
imp 13814 89
all 13815
imp 13816 89
imp 3353 13817
+ 809 542
= 184 13819
imp 13820 89
all 13821
imp 13822 89
imp 13823 2942
all 13824
all 13825
+ 720 142
s 13827
* 13828 5
s 13829
= 7090 13830
imp 13831 89
all 13832
imp 13833 89
* 1 13830
+ 13835 7088
= 17 13836
imp 13837 89
all 13838
imp 13839 89
imp 13840 89
imp 13834 13841
imp 13842 89
imp 13843 89
imp 13826 13844
imp 13845 89
imp 13846 89
imp 804 13847
imp 13848 89
imp 13849 89
all 13850
imp 13851 89
imp 13852 89
all 13853
imp 13854 89
imp 3994 13855
all 13856
imp 1620 3075
imp 13858 89
imp 13859 89
imp 804 13860
imp 13861 89
imp 13862 89
all 13863
imp 13864 89
imp 13865 89
all 13866
imp 13867 89
imp 7125 916
all 13869
all 13870
= 1543 7135
imp 13872 89
all 13873
imp 13874 89
+ 7140 1541
= 17 13876
imp 13877 89
all 13878
imp 13879 89
imp 13880 89
imp 13875 13881
imp 13882 89
imp 13883 89
imp 13871 13884
imp 13885 89
imp 13886 89
imp 804 13887
imp 13888 89
imp 13889 89
all 13890
imp 13891 89
imp 13892 89
all 13893
imp 13894 89
imp 4031 13895
all 13896
all 13897
imp 3915 13898
imp 1537 3022
all 13900
all 13901
imp 13902 1561
imp 13903 89
imp 13904 89
imp 804 13905
imp 13906 89
imp 13907 89
all 13908
imp 13909 89
imp 13910 89
all 13911
imp 13912 89
imp 3036 13913
all 13914
all 13915
imp 3994 13916
all 13917
spec 1578 142 3331
spec 13918 127 13919
spec 13899 5 13920
mp 13868 13921 3331
spec 13857 17 13922
spec 13818 1 13923
mp 3173 13924 3331
mp 13781 3331 13925
+ 1308 860
= 13927 3088
imp 13928 89
all 13929
imp 13930 89
imp 13931 89
all 13932
imp 13933 89
+ 2414 862
= 861 13935
imp 13936 89
all 13937
imp 13938 89
imp 13939 89
all 13940
imp 13941 89
= 3759 1651
imp 13943 89
all 13944
imp 13945 89
imp 13946 89
all 13947
imp 13948 89
= 3479 2633
imp 13950 89
all 13951
imp 13952 89
imp 13953 89
all 13954
imp 13955 89
+ 12063 862
= 13927 13957
imp 13958 89
all 13959
imp 13960 89
imp 13961 89
all 13962
imp 13963 89
imp 3095 13964
imp 13956 13965
= 3506 2977
imp 13967 89
all 13968
imp 13969 89
imp 13970 89
all 13971
imp 13972 89
+ 1541 2974
+ 12063 2976
= 13974 13975
imp 13976 89
all 13977
imp 13978 89
imp 13979 89
all 13980
imp 13981 89
imp 3789 13982
imp 13973 13983
all 13984
+ 542 931
= 13986 7431
imp 13987 89
all 13988
imp 13989 89
imp 13990 89
all 13991
imp 13992 89
+ 7088 931
+ 161 933
= 13994 13995
imp 13996 89
all 13997
imp 13998 89
imp 13999 89
all 14000
imp 14001 89
imp 3548 14002
imp 13993 14003
all 14004
all 14005
+ 142 3039
= 6871 14007
imp 14008 89
all 14009
imp 14010 89
imp 14011 89
all 14012
imp 14013 89
= 6591 6836
imp 14015 89
all 14016
imp 14017 89
imp 14018 89
all 14019
imp 14020 89
+ 161 3039
= 6835 14022
imp 14023 89
all 14024
imp 14025 89
imp 14026 89
all 14027
imp 14028 89
imp 14021 14029
imp 14014 14030
all 14031
all 14032
all 14033
spec 2337 394 3331
spec 14034 5 14035
spec 14006 51 14036
spec 13985 1 14037
spec 13966 51 14038
mp 13949 14039 3331
mp 1658 14040 3331
subst 13942 59 59 10351 14041
subst 13934 2414 51 11185 14042
mp 13789 13926 14043
intro 14044
mp 13792 13793 14045
intro 14046
intro 14047
mp 1658 3331 3331
intro 14049
intro 14050
mp 13711 3331 14051
intro 14052
dne 14053
mp 1658 14048 14054
intro 14055
mp 3173 3331 3331
intro 14057
intro 14058
mp 13711 3331 14059
intro 14060
dne 14061
mp 3173 14056 14062
intro 14063
mp 13712 14064 3331
mp 13755 3331 14065
intro 14066
gen 14067
mp 13714 3331 14068
intro 14069
dne 14070
intro 14071
mp 2179 3331 3331
intro 14073
intro 14074
mp 2226 3331 14075
intro 14076
dne 14077
mp 2179 14072 14078
intro 14079
mp 1460 3331 3331
intro 14081
intro 14082
mp 2226 3331 14083
intro 14084
dne 14085
mp 1460 14080 14086
intro 14087
mp 2227 14088 3331
mp 13710 3331 14089
intro 14090
gen 14091
mp 2229 3331 14092
intro 14093
dne 14094
intro 14095
intro 14096
gen 14097
gen 14098
gen 14099
gen 14100
mp 2344 13668 14101
intro 14102
+ 1308 2169
= 14104 2324
imp 14105 89
all 14106
imp 14107 89
imp 14108 89
all 14109
imp 14110 89
+ 1308 2171
= 2323 14112
imp 14113 89
all 14114
imp 14115 89
imp 14116 89
all 14117
imp 14118 89
+ 6962 1648
+ 2353 1650
= 14120 14121
imp 14122 89
all 14123
imp 14124 89
imp 14125 89
all 14126
imp 14127 89
+ 2353 1648
= 14129 3760
imp 14130 89
all 14131
imp 14132 89
imp 14133 89
all 14134
imp 14135 89
= 14120 3760
imp 14137 89
all 14138
imp 14139 89
imp 14140 89
all 14141
imp 14142 89
imp 14136 14143
imp 14128 14144
+ 12359 860
= 14146 3809
imp 14147 89
all 14148
imp 14149 89
imp 14150 89
all 14151
imp 14152 89
= 14146 3088
imp 14154 89
all 14155
imp 14156 89
imp 14157 89
all 14158
imp 14159 89
imp 3095 14160
imp 14153 14161
all 14162
= 3523 3818
imp 14164 89
all 14165
imp 14166 89
imp 14167 89
all 14168
imp 14169 89
imp 3789 3530
imp 14170 14171
all 14172
all 14173
spec 1223 142 3331
spec 14174 163 14175
spec 14163 69 14176
spec 14145 70 14177
+ 8179 1648
+ 7349 1650
= 14179 14180
imp 14181 89
all 14182
imp 14183 89
imp 14184 89
all 14185
imp 14186 89
imp 10136 14187
+ 549 860
= 14189 3809
imp 14190 89
all 14191
imp 14192 89
imp 14193 89
all 14194
imp 14195 89
* 549 17
+ 14197 860
+ 378 862
= 14198 14199
imp 14200 89
all 14201
imp 14202 89
imp 14203 89
all 14204
imp 14205 89
imp 14196 14206
all 14207
+ 161 2974
+ 378 2976
= 14209 14210
imp 14211 89
all 14212
imp 14213 89
imp 14214 89
all 14215
imp 14216 89
imp 14170 14217
all 14218
all 14219
spec 2224 142 3331
spec 14220 127 14221
spec 14208 17 14222
spec 14188 5 14223
mp 2313 14224 3331
mp 14119 14178 14225
+ 2289 1648
+ 2291 1650
= 14227 14228
imp 14229 89
all 14230
imp 14231 89
imp 14232 89
all 14233
imp 14234 89
imp 9849 14235
+ 394 860
= 14237 3809
imp 14238 89
all 14239
imp 14240 89
imp 14241 89
all 14242
imp 14243 89
+ 2861 860
+ 2291 862
= 14245 14246
imp 14247 89
all 14248
imp 14249 89
imp 14250 89
all 14251
imp 14252 89
imp 14244 14253
all 14254
+ 2289 2974
+ 2291 2976
= 14256 14257
imp 14258 89
all 14259
imp 14260 89
imp 14261 89
all 14262
imp 14263 89
imp 14170 14264
all 14265
all 14266
spec 2303 142 3331
spec 14267 5 14268
spec 14255 1 14269
spec 14236 17 14270
mp 2322 14271 3331
mp 14111 14226 14272
intro 14273
intro 14274
gen 14275
gen 14276
gen 14277
gen 14278
gen 14279
mp 2338 14103 14280
intro 14281
* 542 378
+ 1050 14283
= 14284 2711
imp 14285 89
all 14286
imp 14287 89
spec 9512 69 3331
+ 2289 12918
+ 2291 12928
= 14290 14291
spec 14286 70 3331
= 14284 1
* 17 1193
* 127 9986
= 14296 1
* 17 1195
* 127 8853
= 14299 1
* 1 2861
+ 14301 2291
* 542 163
+ 1600 14303
= 1 14304
= 14304 1
+ 2291 14301
spec 9489 14301 9490
= 14304 9386
= 14303 1
* 394 7847
* 542 8059
= 14312 1
* 1 7349
* 5 7088
= 14315 59
spec 10034 17 10035
refl 14314
law 14318
subst 14316 7349 2861 14317 14319
* 8332 17
* 1361 1
* 5 2171
= 14322 14323
spec 85 394 8455
spec 14324 17 14325
* 1194 17
* 2169 127
= 14328 1461
refl 14327
law 14330
subst 14329 1194 8332 10036 14331
= 1 14328
* 1648 1
* 549 59
= 14334 14335
all 14336
spec 86 394 3331
spec 14337 1 14338
spec 12932 17 14339
subst 14333 14327 14311 14340 14331
subst 14313 14327 14321 14332 14341
subst 14313 14321 14314 14326 14342
subst 14313 14314 14301 14320 14343
= 14303 2171
refl 12928
law 14346
subst 14345 70 7847 7953 14347
subst 14310 14311 14301 14344 14348
refl 14291
law 14350
subst 14309 12928 14301 14349 14351
subst 14306 14307 14302 14308 14352
subst 14305 14291 14302 14353 14351
* 17 9999
+ 1361 142
* 127 14356
= 14357 1
* 17 8332
+ 14359 2291
* 127 1361
+ 14361 1600
= 14362 9465
= 14361 1
* 7847 394
spec 8484 394 8485
* 70 394
* 163 542
= 14368 10033
refl 14367
law 14370
subst 14369 70 7847 7953 14371
= 1 14368
spec 8351 394 8495
subst 14373 14367 14359 14374 14371
subst 14364 14367 14365 14372 14375
subst 14364 14365 14301 14366 14376
refl 14360
law 14378
subst 14363 14359 14301 14377 14379
* 127 10001
+ 14361 268
= 14381 14382
spec 9476 8332 9477
spec 14383 127 14384
subst 14358 14360 14302 14380 14385
= 14299 268
refl 14298
law 14388
subst 14387 1195 9999 10048 14389
subst 14300 14355 14302 14386 14390
subst 14300 14302 14291 14354 14391
= 14296 268
refl 14295
law 14394
subst 14393 1193 1195 3331 14395
subst 14297 14298 14291 14392 14396
* 5 2861
+ 14398 2289
= 1 14296
* 17 10061
+ 10063 394
* 127 14402
= 14403 1
* 17 979
+ 14405 2289
* 127 10063
+ 14407 1050
= 14408 9649
= 14407 1
* 7820 394
spec 10645 394 10646
* 69 394
* 378 542
= 14414 10033
refl 14413
law 14416
subst 14415 69 7820 10651 14417
= 1 14414
spec 10656 394 10657
subst 14419 14413 14405 14420 14417
subst 14410 14413 14411 14418 14421
subst 14410 14411 14398 14412 14422
refl 14406
law 14424
subst 14409 14405 14398 14423 14425
* 127 10064
+ 14407 268
= 14427 14428
spec 9476 979 9477
spec 14429 142 14430
subst 14404 14406 14399 14426 14431
subst 14393 1193 10061 10078 14395
subst 14297 14401 14399 14432 14433
subst 14400 14295 14399 14434 14395
+ 2289 14398
spec 9661 14398 9662
= 14284 9596
= 14283 1
* 394 7820
* 542 2291
= 14441 1
* 5 7349
* 17 7088
= 14444 70
refl 14443
law 14446
subst 14445 7349 2861 14317 14447
* 979 17
* 10063 1
* 17 2171
= 14450 14451
spec 8352 394 8353
spec 14452 17 14453
* 1192 17
* 8179 127
= 14456 1461
refl 14455
law 14458
subst 14457 1192 979 10074 14459
= 1 14456
* 542 70
= 8180 14462
spec 14337 5 14338
spec 14463 17 14464
subst 14461 14455 14440 14465 14459
subst 14442 14455 14449 14460 14466
subst 14442 14449 14443 14454 14467
subst 14442 14443 14398 14448 14468
= 14283 2171
refl 12918
law 14471
subst 14470 69 7820 10651 14472
subst 14439 14440 14398 14469 14473
refl 14290
law 14475
subst 14438 12918 14398 14474 14476
subst 14294 14436 14399 14437 14477
subst 14294 14399 14295 14435 14478
subst 14294 14295 14291 14397 14479
mp 14292 14293 14480
intro 14481
mp 14288 14289 14482
intro 14483
mp 9514 3331 14484
intro 14485
gen 14486
mp 1198 3331 14487
intro 14488
dne 14489
mp 2718 3331 14490
intro 14491
gen 14492
mp 1201 3331 14493
intro 14494
dne 14495
intro 14496
gen 14497
gen 14498
gen 14499
gen 14500
mp 2304 14282 14501
intro 14502
* 17 0
+ 5 14504
+ 5 70
= 14505 14506
imp 14507 89
all 14508
imp 14509 89
spec 2284 0 3331
+ 1 13419
= 14512 14512
spec 14508 0 3331
refl 14512
law 14515
mp 14513 14514 14516
intro 14517
mp 14510 14511 14518
intro 14519
gen 14520
gen 14521
mp 2288 14503 14522
intro 14523
imp 13714 89
imp 3353 2641
imp 14526 89
imp 14527 89
all 14528
imp 14529 89
imp 3353 89
all 14531
imp 3994 89
all 14533
imp 14534 89
spec 1088 142 3331
spec 14535 17 14536
imp 3418 2985
imp 14538 89
imp 14539 89
all 14540
imp 14541 89
spec 14540 1 3331
mp 3353 3331 3331
+ 161 860
= 14545 2633
imp 14546 89
all 14547
imp 14548 89
imp 14549 89
all 14550
imp 14551 89
+ 161 862
= 861 14553
imp 14554 89
all 14555
imp 14556 89
imp 14557 89
all 14558
imp 14559 89
+ 1541 2976
= 3782 14561
imp 14562 89
all 14563
imp 14564 89
imp 14565 89
all 14566
imp 14567 89
= 13974 3507
imp 14569 89
all 14570
imp 14571 89
imp 14572 89
all 14573
imp 14574 89
imp 14575 3789
imp 14568 14576
= 6862 3541
imp 14578 89
all 14579
imp 14580 89
imp 14581 89
all 14582
imp 14583 89
imp 3548 14584
imp 9431 14585
all 14586
+ 142 3037
+ 127 3039
= 14588 14589
imp 14590 89
all 14591
imp 14592 89
imp 14593 89
all 14594
imp 14595 89
= 14588 6836
imp 14597 89
all 14598
imp 14599 89
imp 14600 89
all 14601
imp 14602 89
imp 14021 14603
imp 14596 14604
all 14605
all 14606
spec 1223 542 3331
spec 14607 1 14608
spec 14587 70 14609
spec 14577 51 14610
= 14545 3088
imp 14612 89
all 14613
imp 14614 89
imp 14615 89
all 14616
imp 14617 89
= 2975 14561
imp 14619 89
all 14620
imp 14621 89
imp 14622 89
all 14623
imp 14624 89
imp 14575 14625
spec 3558 70 3559
spec 14626 1 14627
+ 12123 2976
= 2975 14629
imp 14630 89
all 14631
imp 14632 89
imp 14633 89
all 14634
imp 14635 89
+ 7349 2974
= 14637 13975
imp 14638 89
all 14639
imp 14640 89
imp 14641 89
all 14642
imp 14643 89
imp 13973 14644
= 13986 3549
imp 14646 89
all 14647
imp 14648 89
imp 14649 89
all 14650
imp 14651 89
+ 8179 931
+ 378 933
= 14653 14654
imp 14655 89
all 14656
imp 14657 89
imp 14658 89
all 14659
imp 14660 89
imp 14652 14661
all 14662
+ 161 3037
+ 378 3039
= 14664 14665
imp 14666 89
all 14667
imp 14668 89
imp 14669 89
all 14670
imp 14671 89
imp 14596 14672
all 14673
all 14674
spec 2224 542 3331
spec 14675 17 14676
spec 14663 51 14677
spec 14645 1 14678
mp 13956 14679 3331
subst 14636 70 70 6860 14680
subst 14575 55 1 12106 14681
mp 14618 14628 14682
mp 14560 14611 14683
= 592 13725
imp 14685 89
all 14686
imp 14687 89
+ 13730 142
= 17 14689
imp 14690 89
all 14691
imp 14692 89
imp 14693 89
imp 14688 14694
imp 14695 89
imp 14696 89
imp 13722 14697
imp 14698 89
imp 14699 89
imp 804 14700
imp 14701 89
imp 14702 89
all 14703
imp 14704 89
imp 14705 89
all 14706
imp 14707 89
+ 809 753
= 184 14709
imp 14710 89
all 14711
imp 14712 89
imp 14713 2942
all 14714
all 14715
s 13669
* 14717 5
s 14718
= 6964 14719
imp 14720 89
all 14721
imp 14722 89
* 1 14719
+ 14724 6962
= 17 14725
imp 14726 89
all 14727
imp 14728 89
imp 14729 89
imp 14723 14730
imp 14731 89
imp 14732 89
imp 14716 14733
imp 14734 89
imp 14735 89
imp 804 14736
imp 14737 89
imp 14738 89
all 14739
imp 14740 89
imp 14741 89
all 14742
imp 14743 89
= 695 14719
imp 14745 89
all 14746
imp 14747 89
+ 14724 127
= 17 14749
imp 14750 89
all 14751
imp 14752 89
imp 14753 89
imp 14748 14754
imp 14755 89
imp 14756 89
imp 14716 14757
imp 14758 89
imp 14759 89
imp 804 14760
imp 14761 89
imp 14762 89
all 14763
imp 14764 89
imp 14765 89
all 14766
imp 14767 89
imp 14768 7000
imp 14744 14769
+ 2926 809
= 184 14771
imp 14772 89
all 14773
imp 14774 89
imp 14775 916
all 14776
all 14777
s 13715
* 14779 5
s 14780
= 592 14781
imp 14782 89
all 14783
imp 14784 89
* 1 14781
+ 14786 142
= 17 14787
imp 14788 89
all 14789
imp 14790 89
imp 14791 89
imp 14785 14792
imp 14793 89
imp 14794 89
imp 14778 14795
imp 14796 89
imp 14797 89
imp 804 14798
imp 14799 89
imp 14800 89
all 14801
imp 14802 89
imp 14803 89
all 14804
imp 14805 89
= 695 14781
imp 14807 89
all 14808
imp 14809 89
+ 14786 127
= 17 14811
imp 14812 89
all 14813
imp 14814 89
imp 14815 89
imp 14810 14816
imp 14817 89
imp 14818 89
imp 14778 14819
imp 14820 89
imp 14821 89
imp 804 14822
imp 14823 89
imp 14824 89
all 14825
imp 14826 89
imp 14827 89
all 14828
imp 14829 89
imp 14830 119
imp 14806 14831
all 14832
imp 3223 1485
imp 14834 89
imp 14835 89
imp 804 14836
imp 14837 89
imp 14838 89
all 14839
imp 14840 89
imp 14841 89
all 14842
imp 14843 89
imp 3234 119
imp 14844 14845
all 14846
all 14847
spec 1501 394 3331
spec 14848 9857 14849
spec 14833 70 14850
spec 14770 5 14851
= 7090 14719
imp 14853 89
all 14854
imp 14855 89
+ 14724 7088
= 17 14857
imp 14858 89
all 14859
imp 14860 89
imp 14861 89
imp 14856 14862
imp 14863 89
imp 14864 89
imp 14716 14865
imp 14866 89
imp 14867 89
imp 804 14868
imp 14869 89
imp 14870 89
all 14871
imp 14872 89
imp 14873 89
all 14874
imp 14875 89
imp 3418 14876
imp 13871 7149
imp 14878 89
imp 14879 89
imp 804 14880
imp 14881 89
imp 14882 89
all 14883
imp 14884 89
imp 14885 89
all 14886
imp 14887 89
imp 4031 14888
all 14889
imp 3904 6667
imp 14891 89
imp 14892 89
imp 804 14893
imp 14894 89
imp 14895 89
all 14896
imp 14897 89
imp 14898 89
all 14899
imp 14900 89
imp 7167 3022
all 14902
all 14903
imp 14904 7188
imp 14905 89
imp 14906 89
imp 804 14907
imp 14908 89
imp 14909 89
all 14910
imp 14911 89
imp 14912 89
all 14913
imp 14914 89
imp 3036 14915
all 14916
all 14917
imp 2973 14918
imp 1537 4310
all 14920
all 14921
imp 14922 1561
imp 14923 89
imp 14924 89
imp 804 14925
imp 14926 89
imp 14927 89
all 14928
imp 14929 89
imp 14930 89
all 14931
imp 14932 89
imp 6387 14933
all 14934
all 14935
imp 4031 14936
all 14937
spec 1578 394 3331
spec 14938 142 14939
spec 14919 17 14940
mp 14901 14941 3331
spec 14890 127 14942
spec 14877 1 14943
mp 3353 14944 3331
mp 13817 14852 14945
mp 14708 14946 3331
subst 6858 70 5 14947 6860
subst 2984 5 70 14948 3331
mp 14552 14684 14949
mp 2640 14544 14950
intro 14951
mp 14527 14543 14952
intro 14953
mp 14542 3331 14954
intro 14955
gen 14956
mp 14532 14537 14957
intro 14958
dne 14959
intro 14960
mp 13706 3331 14051
intro 14962
dne 14963
mp 1658 14961 14964
intro 14965
mp 13705 3331 3331
intro 14967
intro 14968
mp 13706 3331 14969
intro 14970
dne 14971
mp 13705 14966 14972
intro 14973
mp 13707 14974 3331
mp 14530 3331 14975
intro 14976
gen 14977
mp 13709 3331 14978
intro 14979
dne 14980
intro 14981
mp 2179 14982 14078
intro 14983
mp 1460 14984 14086
intro 14985
mp 2227 14986 3331
mp 14525 3331 14987
intro 14988
gen 14989
mp 2229 3331 14990
intro 14991
dne 14992
intro 14993
intro 14994
gen 14995
gen 14996
gen 14997
gen 14998
mp 2278 14524 14999
intro 15000
+ 1541 14283
= 15002 14112
imp 15003 89
all 15004
imp 15005 89
spec 14126 69 3331
+ 161 12918
+ 378 12928
= 15008 15009
spec 15004 70 3331
= 15002 1
* 1193 17
* 9986 127
= 15014 1
* 1195 17
* 8853 127
= 15017 1
+ 1308 14303
= 1 15019
= 15019 1
+ 1 14303
= 15019 15022
refl 15009
law 15024
subst 15023 378 2291 8447 15025
subst 15021 14291 14307 14352 15026
subst 15021 14307 14302 14308 15027
subst 15020 15009 14302 15028 15025
* 9999 17
* 14356 127
= 15031 1
+ 14321 378
* 1361 127
+ 15034 1308
= 15035 1
+ 14301 378
* 5 7738
+ 15038 1308
+ 15038 1
= 15039 15040
refl 15037
law 15042
subst 15041 378 2291 8447 15043
+ 1 1308
= 15035 15045
= 15034 1
subst 15047 14314 14301 14320 14326
refl 15033
law 15049
subst 15046 14321 14301 15048 15050
subst 15036 15037 14302 15044 15051
* 14356 1
+ 14322 1227
= 15053 15054
* 17 549
+ 15056 5
* 15057 1
* 15056 1
+ 15059 59
= 15058 15060
all 15061
spec 80 8332 3331
spec 15062 127 15063
spec 15055 17 15064
subst 15032 15033 14302 15052 15065
= 15017 1461
refl 15016
law 15068
subst 15067 1195 9999 10048 15069
subst 15018 15030 14302 15066 15070
subst 15018 14302 15009 15029 15071
= 15014 1461
refl 15013
law 15074
subst 15073 1193 1195 3331 15075
subst 15015 15016 15009 15072 15076
= 1 15014
* 10061 17
* 14402 127
= 15080 1
+ 14449 161
* 10063 127
+ 15083 1541
= 15084 1
+ 14398 161
* 17 7738
+ 15087 1541
+ 15087 1
= 15088 15089
refl 15086
law 15091
subst 15090 161 2289 8335 15092
+ 1 1541
= 15084 15094
= 15083 1
subst 15096 14443 14398 14448 14454
refl 15082
law 15098
subst 15095 14449 14398 15097 15099
subst 15085 15086 14399 15093 15100
* 14402 1
+ 14450 1194
= 15102 15103
+ 7766 5
* 15105 1
* 7766 1
+ 15107 59
= 15106 15108
all 15109
spec 80 979 3331
spec 15110 142 15111
spec 15104 17 15112
subst 15081 15082 14399 15101 15113
subst 15073 1193 10061 10078 15075
subst 15015 15079 14399 15114 15115
subst 15078 15013 14399 15116 15075
+ 1 14283
= 15002 15118
refl 15008
law 15120
subst 15119 161 2289 8335 15121
subst 15012 14290 14436 14477 15122
subst 15012 14436 14399 14437 15123
subst 15012 14399 15013 15117 15124
subst 15012 15013 15009 15077 15125
mp 15010 15011 15126
intro 15127
mp 15006 15007 15128
intro 15129
mp 14128 3331 15130
intro 15131
gen 15132
mp 1198 3331 15133
intro 15134
dne 15135
mp 14119 3331 15136
intro 15137
gen 15138
mp 1201 3331 15139
intro 15140
dne 15141
intro 15142
gen 15143
gen 15144
gen 15145
gen 15146
mp 2225 15001 15147
intro 15148
imp 10208 89
imp 2185 15150
imp 259 15151
imp 409 15152
all 15153
all 15154
imp 10897 15152
imp 409 10231
all 15157
spec 15158 208 3331
spec 15156 1 15159
mp 10893 15160 10901
gen 15161
intro 15162
all 15156
imp 15154 15164
all 15165
imp 10911 2208
all 15167
ind 15154
mp 15168 15169 10927
imp 2192 89
imp 15171 89
imp 259 15172
imp 15173 89
imp 15174 89
all 15175
imp 15176 89
imp 15177 89
imp 107 2198
imp 15179 89
imp 15180 89
imp 259 15181
imp 15182 89
spec 10207 1 3331
mp 107 3331 12163
mp 2185 3331 3331
imp 453 10194
imp 15187 89
imp 15188 89
imp 259 15189
imp 15190 89
imp 15191 89
all 15192
imp 15193 89
spec 15192 1 3331
mp 2190 10993 3331
intro 15196
mp 15171 10851 15197
intro 15198
mp 15174 15195 15199
intro 15200
mp 15194 3331 15201
intro 15202
intro 15203
intro 15204
gen 15205
mp 2194 15186 15206
intro 15207
mp 2197 15185 15208
intro 15209
mp 15180 10851 15210
intro 15211
mp 15183 15184 15212
intro 15213
mp 15150 3331 15214
intro 15215
imp 294 10221
imp 15217 89
imp 15218 89
imp 259 15219
imp 15220 89
imp 15221 89
all 15222
imp 15223 89
imp 409 10291
imp 259 15225
all 15226
imp 15227 89
imp 10213 15228
imp 15229 89
imp 15230 89
imp 219 15231
imp 15232 89
imp 15233 89
imp 259 15234
imp 15235 89
imp 15236 89
all 15237
imp 15238 89
imp 10193 15239
imp 259 15240
imp 453 15241
spec 15242 1 3331
mp 409 15243 3331
mp 259 15244 3331
mp 2190 15245 3331
imp 393 15231
imp 15247 89
imp 15248 89
imp 259 15249
imp 15250 89
imp 15251 89
all 15252
imp 15253 89
spec 15252 1 3331
imp 136 123
imp 405 15256
spec 140 1 3331
spec 139 5 15258
spec 15257 17 15259
mp 219 15260 3331
imp 6529 136
imp 4070 15262
= 143 17
imp 15264 89
all 15265
imp 15266 89
imp 123 665
imp 15267 15268
all 15269
spec 140 5 3331
spec 15270 6 15271
spec 15263 17 15272
mp 12673 15273 12687
mp 770 15274 3331
mp 405 15261 15275
mp 294 3331 15276
mp 10193 3331 3331
mp 10217 15278 3331
intro 15279
mp 10220 15277 15280
intro 15281
mp 15218 10851 15282
intro 15283
mp 15221 15255 15284
intro 15285
intro 15286
mp 10217 3331 3331
intro 15288
intro 15289
mp 10219 3331 15290
intro 15291
dne 15292
mp 10217 15287 15293
intro 15294
intro 15278
intro 15296
mp 10219 3331 15297
intro 15298
dne 15299
mp 10193 15295 15300
intro 15301
mp 10220 3331 3331
intro 15303
intro 15304
mp 10222 3331 15305
intro 15306
dne 15307
mp 10220 15302 15308
intro 15309
mp 10222 3331 10837
intro 15311
dne 15312
mp 219 15310 15313
intro 15314
mp 10223 3331 3331
intro 15316
intro 15317
mp 10225 3331 15318
intro 15319
dne 15320
mp 10223 15315 15321
intro 15322
mp 10225 3331 10853
intro 15324
dne 15325
mp 259 15323 15326
intro 15327
mp 10226 15328 3331
mp 15254 3331 15329
intro 15330
gen 15331
mp 10228 15246 15332
intro 15333
dne 15334
intro 15335
mp 2192 3331 10821
intro 15337
dne 15338
mp 2190 15336 15339
intro 15340
mp 2192 3331 10995
intro 15342
dne 15343
mp 409 15341 15344
intro 15345
mp 15171 3331 3331
intro 15347
intro 15348
mp 15173 3331 15349
intro 15350
dne 15351
mp 15171 15346 15352
intro 15353
mp 15173 3331 10853
intro 15355
dne 15356
mp 259 15354 15357
intro 15358
mp 15174 15359 3331
mp 15224 3331 15360
intro 15361
gen 15362
mp 15176 3331 15363
intro 15364
dne 15365
mp 15150 3331 15366
intro 15367
mp 15178 15216 15368
intro 15369
dne 15370
intro 15371
intro 15372
intro 15373
imp 1276 15241
spec 15375 1 3331
mp 453 15376 11077
intro 15377
gen 15378
mp 15158 15374 15379
intro 15380
gen 15381
intro 15382
gen 15383
mp 15166 15170 15384
mp 15155 15163 15385
gen 15386
gen 15387
mp 2211 15149 15388
intro 15389
imp 219 89
spec 589 1 3331
spec 588 5 15392
mp 15391 15393 3331
mp 201 3331 15394
intro 15395
dne 15396
intro 15397
gen 15398
gen 15399
mp 2153 15390 15400
intro 15401
imp 136 6529
imp 11878 15403
spec 6538 5 6539
spec 15404 5 15405
imp 2142 89
imp 541 4187
imp 1307 15408
all 15409
all 15410
all 15411
imp 2116 1276
imp 2090 15413
all 15414
all 15415
imp 558 1317
imp 541 15417
all 15418
all 15419
imp 2065 11878
imp 453 15421
imp 1967 15422
imp 15420 15423
imp 729 1276
imp 713 15425
all 15426
all 15427
* 313 720
s 15429
= 7 15430
imp 15431 89
all 15432
imp 15433 89
* 1 15430
+ 15435 5
= 753 15436
imp 15437 89
all 15438
imp 15439 89
imp 15440 89
imp 15434 15441
imp 15442 89
imp 762 37
imp 15443 15444
imp 808 15445
imp 5990 15446
all 15447
all 15448
all 15449
imp 1317 4221
imp 15451 89
imp 15452 89
all 15453
imp 15454 89
imp 15455 89
imp 15456 6535
imp 409 15457
imp 15450 15458
imp 15428 15459
all 15460
imp 762 1276
imp 541 15462
all 15463
all 15464
imp 713 1915
imp 1960 15466
all 15467
all 15468
all 15469
* 6 549
s 15471
= 184 15472
imp 15473 89
all 15474
imp 15475 89
* 1 15472
+ 15477 17
= 720 15478
imp 15479 89
all 15480
imp 15481 89
imp 15482 89
imp 15476 15483
imp 15484 89
imp 15485 89
imp 1276 15486
imp 15487 89
imp 15488 89
all 15489
imp 15490 89
imp 15491 89
imp 15492 2069
imp 409 15493
imp 15470 15494
imp 15465 15495
all 15496
all 15497
= 809 551
imp 15499 89
all 15500
imp 15501 89
imp 15502 89
imp 548 15503
imp 15504 89
imp 15505 1276
imp 541 15506
all 15507
all 15508
= 2926 1743
imp 15510 89
all 15511
imp 15512 89
imp 15513 89
imp 1741 15514
imp 15515 89
= 2926 722
imp 15517 89
all 15518
imp 15519 89
imp 15520 89
imp 719 15521
imp 15522 89
imp 15523 37
imp 15516 15524
imp 713 15525
imp 1960 15526
all 15527
all 15528
all 15529
= 753 2051
imp 15531 89
all 15532
imp 15533 89
imp 15534 89
imp 2049 15535
imp 15536 89
imp 15537 89
imp 1276 15538
imp 15539 89
imp 15540 89
all 15541
imp 15542 89
imp 15543 89
imp 15544 2069
imp 409 15545
imp 15530 15546
imp 15509 15547
all 15548
all 15549
all 15550
spec 2077 127 3331
spec 15551 17 15552
spec 15498 5 15553
spec 15461 5 15554
spec 15424 1 15555
mp 15416 15556 3331
mp 15412 15557 3331
mp 409 15558 3331
mp 15407 15559 3331
mp 11992 15406 15560
mp 8536 15561 8558
mp 11992 11993 15562
intro 15563
dne 15564
intro 15565
gen 15566
intro 15567
intro 15568
gen 15569
gen 15570
gen 15571
mp 2149 15402 15572
intro 15573
imp 762 355
imp 808 15575
all 15576
all 15577
imp 15578 89
imp 847 15579
imp 15580 89
imp 15581 89
all 15582
imp 15583 89
imp 15584 89
all 15585
imp 1913 355
imp 1617 15587
all 15588
all 15589
imp 15590 89
imp 1635 15591
imp 15592 89
imp 15593 89
all 15594
imp 15595 89
imp 15596 89
all 15597
imp 15598 89
* 183 809
s 15600
= 7 15601
imp 15602 89
all 15603
imp 15604 89
* 1 15601
+ 15606 5
= 2926 15607
imp 15608 89
all 15609
imp 15610 89
imp 15611 89
imp 15605 15612
imp 15613 89
imp 15614 355
imp 713 15615
all 15616
all 15617
imp 15618 89
imp 709 15619
imp 15620 89
imp 15621 89
all 15622
imp 15623 89
imp 15624 89
all 15625
imp 15626 89
all 15627
= 900 722
imp 15629 89
all 15630
imp 15631 89
imp 15632 89
imp 719 15633
imp 15634 89
imp 15635 355
imp 713 15636
all 15637
all 15638
imp 15639 89
imp 709 15640
imp 15641 89
imp 15642 89
all 15643
imp 15644 89
imp 15645 89
all 15646
imp 15647 89
all 15648
all 15649
spec 745 142 3331
spec 15650 127 15651
spec 15628 17 15652
spec 15599 1 15653
= 695 2946
imp 15655 89
all 15656
imp 15657 89
= 184 2946
imp 15659 89
all 15660
imp 15661 89
imp 15662 1991
imp 15658 15663
all 15664
all 15665
all 15666
= 184 3391
imp 15668 89
all 15669
imp 15670 89
imp 15671 2034
all 15672
all 15673
= 394 348
imp 15675 89
all 15676
imp 15677 89
imp 15678 89
imp 337 15679
imp 15680 89
imp 15681 3835
imp 15662 15682
all 15683
all 15684
= 695 3935
imp 15686 89
all 15687
imp 15688 89
= 184 3935
imp 15690 89
all 15691
imp 15692 89
= 542 647
imp 15694 89
all 15695
imp 15696 89
imp 15697 89
imp 646 15698
imp 15699 89
= 542 673
imp 15701 89
all 15702
imp 15703 89
imp 15704 89
imp 671 15705
imp 15706 89
imp 15707 37
imp 15700 15708
imp 15693 15709
imp 15689 15710
all 15711
all 15712
all 15713
imp 15714 7300
imp 15685 15715
imp 355 3589
imp 15693 15717
all 15718
all 15719
= 695 5352
imp 15721 89
all 15722
imp 15723 89
= 184 5352
imp 15725 89
all 15726
imp 15727 89
imp 15728 1991
imp 15724 15729
all 15730
all 15731
all 15732
= 5167 542
imp 15734 89
all 15735
imp 15736 89
imp 15733 15737
imp 15720 15738
all 15739
spec 2042 127 3331
spec 2004 591 15741
spec 15740 5 15742
spec 15716 1 15743
imp 1786 89
imp 1784 3835
imp 4185 15746
imp 15614 3589
imp 3387 15748
all 15749
spec 15750 5 3331
spec 15747 1 15751
mp 808 15752 3331
imp 15614 2116
imp 3387 15754
all 15755
all 15756
* 183 2926
s 15758
= 7 15759
imp 15760 89
all 15761
imp 15762 89
* 1 15759
+ 15764 5
= 900 15765
imp 15766 89
all 15767
imp 15768 89
imp 15769 89
imp 15763 15770
imp 15771 89
imp 15772 558
imp 2925 15773
all 15774
all 15775
imp 654 1784
imp 4185 15777
imp 15776 15778
* 183 900
s 15780
= 7 15781
imp 15782 89
all 15783
imp 15784 89
* 1 15781
+ 15786 5
= 3006 15787
imp 15788 89
all 15789
imp 15790 89
imp 15791 89
imp 15785 15792
imp 15793 89
imp 15794 729
imp 3931 15795
all 15796
all 15797
imp 2116 15614
imp 3387 15799
imp 15798 15800
all 15801
* 183 3006
s 15803
= 7 15804
imp 15805 89
all 15806
imp 15807 89
* 1 15804
+ 15809 5
= 4294 15810
imp 15811 89
all 15812
imp 15813 89
imp 15814 89
imp 15808 15815
imp 15816 89
imp 15817 762
imp 541 15818
all 15819
all 15820
imp 558 15772
imp 770 15822
imp 15821 15823
all 15824
all 15825
* 183 4294
s 15827
= 7 15828
imp 15829 89
all 15830
imp 15831 89
* 1 15828
+ 15833 5
= 4338 15834
imp 15835 89
all 15836
imp 15837 89
imp 15838 89
imp 15832 15839
imp 15840 89
imp 15841 15505
imp 541 15842
all 15843
all 15844
imp 4237 15794
imp 770 15846
imp 15845 15847
all 15848
all 15849
all 15850
* 183 4338
s 15852
= 7 15853
imp 15854 89
all 15855
imp 15856 89
* 1 15853
+ 15858 5
= 4506 15859
imp 15860 89
all 15861
imp 15862 89
imp 15863 89
imp 15857 15864
imp 15865 89
imp 15866 558
imp 541 15867
all 15868
all 15869
imp 777 15817
imp 770 15871
imp 15870 15872
all 15873
all 15874
all 15875
all 15876
= 4673 755
imp 15878 89
all 15879
imp 15880 89
imp 15881 89
imp 752 15882
imp 15883 89
imp 15884 558
imp 541 15885
all 15886
all 15887
= 4338 551
imp 15889 89
all 15890
imp 15891 89
imp 15892 89
imp 548 15893
imp 15894 89
imp 777 15895
imp 770 15896
imp 15888 15897
all 15898
all 15899
all 15900
all 15901
all 15902
spec 786 720 3331
spec 15903 549 15904
spec 15877 127 15905
spec 15851 17 15906
spec 15826 542 15907
spec 15802 5 15908
spec 15779 1 15909
mp 15757 15910 3331
mp 808 15911 3331
mp 355 15912 3331
mp 762 15753 15913
intro 15914
= 25 549
imp 15916 89
all 15917
imp 15918 89
imp 1325 6529
imp 136 15920
spec 225 5 3331
spec 15921 542 15922
spec 11073 542 11074
mp 15671 15924 3331
mp 15919 15923 15925
mp 15745 15926 3331
mp 808 15915 15927
mp 2033 3331 15928
intro 15929
* 3391 127
s 15931
= 3454 15932
imp 15933 89
all 15934
imp 15935 89
* 1 15932
+ 15937 394
= 142 15938
imp 15939 89
all 15940
imp 15941 89
imp 15942 89
imp 15936 15943
imp 15944 89
= 7 15932
imp 15946 89
all 15947
imp 15948 89
+ 15937 5
= 142 15950
imp 15951 89
all 15952
imp 15953 89
imp 15954 89
imp 15949 15955
imp 15956 89
* 2946 142
s 15958
= 184 15959
imp 15960 89
all 15961
imp 15962 89
* 1 15959
+ 15964 17
= 394 15965
imp 15966 89
all 15967
imp 15968 89
imp 15969 89
imp 15963 15970
imp 15971 89
= 7 15959
imp 15973 89
all 15974
imp 15975 89
+ 15964 5
= 394 15977
imp 15978 89
all 15979
imp 15980 89
imp 15981 89
imp 15976 15982
imp 15983 89
imp 15984 119
imp 15972 15985
* 3935 394
s 15987
= 184 15988
imp 15989 89
all 15990
imp 15991 89
* 1 15988
+ 15993 17
= 542 15994
imp 15995 89
all 15996
imp 15997 89
imp 15998 89
imp 15992 15999
imp 16000 89
= 7 15988
imp 16002 89
all 16003
imp 16004 89
+ 15993 5
= 542 16006
imp 16007 89
all 16008
imp 16009 89
imp 16010 89
imp 16005 16011
imp 16012 89
imp 16013 119
imp 16001 16014
all 16015
= 184 1922
imp 16017 89
all 16018
imp 16019 89
+ 1927 17
= 549 16021
imp 16022 89
all 16023
imp 16024 89
imp 16025 89
imp 16020 16026
imp 16027 89
imp 1935 119
imp 16028 16029
all 16030
all 16031
= 720 492
imp 16033 89
all 16034
imp 16035 89
imp 16036 89
imp 490 16037
imp 16038 89
= 720 647
imp 16040 89
all 16041
imp 16042 89
imp 16043 89
imp 646 16044
imp 16045 89
imp 16046 119
imp 16039 16047
all 16048
all 16049
all 16050
spec 660 127 3331
spec 16051 17 16052
spec 16032 542 16053
spec 16016 1 16054
spec 15986 142 16055
subst 2136 5 542 3331 3331
mp 15957 16056 16057
mp 15945 16058 3331
subst 1698 1 142 16059 3726
subst 3835 142 1 16060 3331
mp 2033 3331 16061
intro 16062
mp 15745 15930 16063
intro 16064
dne 16065
intro 16066
intro 16067
gen 16068
gen 16069
mp 15674 15744 16070
= 17 549
imp 16072 89
= 5 549
imp 16074 89
* 591 809
s 16076
= 7 16077
imp 16078 89
all 16079
imp 16080 89
* 1 16077
+ 16082 5
= 2926 16083
imp 16084 89
all 16085
imp 16086 89
imp 16087 89
imp 16081 16088
imp 16089 89
* 313 809
s 16091
= 7 16092
imp 16093 89
all 16094
imp 16095 89
* 1 16092
+ 16097 5
= 2926 16098
imp 16099 89
all 16100
imp 16101 89
imp 16102 89
imp 16096 16103
imp 16104 89
imp 16105 3096
imp 16090 16106
imp 4632 16107
imp 4469 16108
* 593 2926
s 16110
= 7 16111
imp 16112 89
all 16113
imp 16114 89
* 1 16111
+ 16116 5
= 900 16117
imp 16118 89
all 16119
imp 16120 89
imp 16121 89
imp 16115 16122
imp 16123 89
= 142 5
imp 15772 16125
imp 16124 16126
imp 2925 16127
imp 4780 16128
all 16129
= 695 2926
imp 16131 89
all 16132
imp 16133 89
* 313 900
s 16135
= 7 16136
imp 16137 89
all 16138
imp 16139 89
* 1 16136
+ 16141 5
= 3006 16142
imp 16143 89
all 16144
imp 16145 89
imp 16146 89
imp 16140 16147
imp 16148 89
imp 15794 37
imp 16149 16150
imp 3931 16151
imp 16134 16152
all 16153
all 16154
spec 16155 17 3331
spec 16130 5 16156
spec 16109 1 16157
mp 4185 16158 3331
mp 1617 16159 3331
* 591 394
s 16161
= 7 16162
imp 16163 89
all 16164
imp 16165 89
* 1 16162
+ 16167 5
= 542 16168
imp 16169 89
all 16170
imp 16171 89
imp 16172 89
imp 16166 16173
imp 16174 89
imp 16175 16090
imp 4469 16176
imp 15798 16177
imp 4718 15818
all 16179
all 16180
imp 2925 15822
imp 16181 16182
all 16183
imp 15841 1913
imp 541 16185
all 16186
all 16187
imp 729 15794
imp 770 16189
imp 16188 16190
all 16191
all 16192
= 2926 551
imp 16194 89
all 16195
imp 16196 89
imp 16197 89
imp 548 16198
imp 16199 89
imp 15866 16200
imp 541 16201
all 16202
all 16203
= 753 673
imp 16205 89
all 16206
imp 16207 89
imp 16208 89
imp 671 16209
imp 16210 89
imp 16211 15817
imp 770 16212
imp 16204 16213
all 16214
all 16215
all 16216
* 183 4506
s 16218
= 7 16219
imp 16220 89
all 16221
imp 16222 89
* 1 16219
+ 16224 5
= 4673 16225
imp 16226 89
all 16227
imp 16228 89
imp 16229 89
imp 16223 16230
imp 16231 89
imp 16232 558
imp 541 16233
all 16234
all 16235
imp 777 15841
imp 770 16237
imp 16236 16238
all 16239
all 16240
all 16241
all 16242
= 4796 755
imp 16244 89
all 16245
imp 16246 89
imp 16247 89
imp 752 16248
imp 16249 89
imp 16250 558
imp 541 16251
all 16252
all 16253
= 4506 551
imp 16255 89
all 16256
imp 16257 89
imp 16258 89
imp 548 16259
imp 16260 89
imp 777 16261
imp 770 16262
imp 16254 16263
all 16264
all 16265
all 16266
all 16267
all 16268
spec 786 753 3331
spec 16269 720 16270
spec 16243 142 16271
spec 16217 127 16272
spec 16193 549 16273
spec 16184 17 16274
spec 16178 1 16275
mp 15776 16276 3331
mp 4185 16277 3331
mp 654 16278 3331
mp 1784 16160 16279
imp 2103 16105
imp 4632 16281
imp 15798 16282
spec 16184 5 16274
spec 16283 1 16284
mp 15776 16285 3331
mp 1617 16286 3331
mp 777 16287 3331
mp 1913 16280 16288
intro 16289
= 25 720
imp 16291 89
all 16292
imp 16293 89
spec 15921 549 15922
spec 11073 549 11074
mp 15662 16296 3331
mp 16294 16295 16297
mp 16075 16298 3331
mp 1617 16290 16299
mp 37 3331 16300
intro 16301
* 6 809
s 16303
= 5167 16304
imp 16305 89
all 16306
imp 16307 89
* 1 16304
+ 16309 549
= 2926 16310
imp 16311 89
all 16312
imp 16313 89
imp 16314 89
imp 16308 16315
imp 16316 89
imp 16317 89
imp 1985 16318
imp 16319 89
imp 16320 89
all 16321
imp 16322 89
= 5009 1771
imp 16324 89
all 16325
imp 16326 89
+ 1776 542
= 809 16328
imp 16329 89
all 16330
imp 16331 89
imp 16332 89
imp 16327 16333
imp 16334 89
imp 16335 89
imp 4185 16336
imp 16337 89
spec 16321 17 3331
mp 4185 3331 3331
= 5009 15959
imp 16341 89
all 16342
imp 16343 89
+ 15964 542
= 394 16345
imp 16346 89
all 16347
imp 16348 89
imp 16349 89
imp 16344 16350
imp 16351 89
* 5352 542
s 16353
= 184 16354
imp 16355 89
all 16356
imp 16357 89
* 1 16354
+ 16359 17
= 549 16360
imp 16361 89
all 16362
imp 16363 89
imp 16364 89
imp 16358 16365
imp 16366 89
= 7 16354
imp 16368 89
all 16369
imp 16370 89
+ 16359 5
= 549 16372
imp 16373 89
all 16374
imp 16375 89
imp 16376 89
imp 16371 16377
imp 16378 89
imp 16379 119
imp 16367 16380
all 16381
imp 1750 119
imp 4628 16383
all 16384
all 16385
= 753 492
imp 16387 89
all 16388
imp 16389 89
imp 16390 89
imp 490 16391
imp 16392 89
= 753 647
imp 16394 89
all 16395
imp 16396 89
imp 16397 89
imp 646 16398
imp 16399 89
imp 16400 119
imp 16393 16401
all 16402
all 16403
all 16404
spec 660 142 3331
spec 16405 127 16406
spec 16386 549 16407
spec 16382 1 16408
spec 16015 394 16409
subst 2058 5 549 3331 3331
mp 15984 16410 16411
mp 16352 16412 3331
subst 16090 1 394 16413 16279
mp 16335 16340 16414
intro 16415
mp 16338 16339 16416
intro 16417
mp 16323 3331 16418
intro 16419
dne 16420
mp 37 3331 16421
intro 16422
mp 16075 16302 16423
intro 16424
dne 16425
intro 16426
= 128 720
imp 16428 89
all 16429
imp 16430 89
spec 7254 549 7255
= 592 6
imp 16433 89
all 16434
imp 16435 89
imp 16436 665
spec 282 17 3331
spec 16437 549 16438
mp 15658 16439 3331
mp 16431 16432 16440
mp 16073 16441 3331
mp 4185 16427 16442
mp 37 3331 16443
intro 16444
= 5009 1900
imp 16446 89
all 16447
imp 16448 89
+ 1905 542
= 809 16450
imp 16451 89
all 16452
imp 16453 89
imp 16454 89
imp 16449 16455
imp 16456 89
imp 16457 89
imp 1617 16458
imp 16459 89
spec 16321 5 3331
subst 2058 17 549 3331 3331
mp 15984 16410 16462
mp 16352 16463 3331
subst 16105 1 394 16464 16288
mp 16457 4414 16465
intro 16466
mp 16460 16461 16467
intro 16468
mp 16323 3331 16469
intro 16470
dne 16471
intro 16472
mp 1617 16473 16299
mp 37 3331 16474
intro 16475
subst 1125 5 549 3331 6496
subst 7251 549 5 16477 3331
mp 37 3331 16478
intro 16479
mp 16075 16476 16480
intro 16481
dne 16482
mp 37 3331 16483
intro 16484
mp 16073 16445 16485
intro 16486
dne 16487
intro 16488
intro 16489
intro 16490
intro 16491
gen 16492
gen 16493
gen 16494
mp 15667 16071 16495
intro 16496
mp 15578 3331 3331
intro 16498
intro 16499
mp 15580 3331 16500
intro 16501
dne 16502
mp 15578 16497 16503
intro 16504
mp 847 3331 3331
intro 16506
intro 16507
mp 15580 3331 16508
intro 16509
dne 16510
mp 847 16505 16511
intro 16512
mp 15581 16513 3331
mp 12460 3331 16514
intro 16515
gen 16516
mp 15583 3331 16517
intro 16518
dne 16519
mp 2492 3331 16520
intro 16521
gen 16522
mp 15586 15654 16523
intro 16524
dne 16525
intro 16526
intro 16527
intro 16528
intro 16529
gen 16530
gen 16531
gen 16532
gen 16533
gen 16534
mp 2078 15574 16535
intro 16536
imp 541 2010
all 16538
all 16539
imp 1996 8644
imp 16540 16541
all 16542
all 16543
all 16544
imp 2042 16545
all 16546
imp 355 10911
imp 541 16548
all 16549
all 16550
= 128 0
imp 16552 89
all 16553
imp 16554 89
imp 1996 16555
imp 16551 16556
all 16557
all 16558
all 16559
ind 2042
= 7 12064
imp 16562 89
all 16563
imp 16564 89
* 1 12064
+ 16566 5
= 127 16567
imp 16568 89
all 16569
imp 16570 89
imp 16571 89
imp 16565 16572
imp 16573 89
imp 16574 89
all 16575
imp 15681 89
all 16577
imp 16578 89
all 16579
spec 365 5 3331
spec 16580 1 16581
spec 363 0 16582
= 143 0
imp 16584 89
all 16585
imp 16586 89
= 7 12124
imp 16588 89
all 16589
imp 16590 89
* 1 12124
+ 16592 5
= 142 16593
imp 16594 89
all 16595
imp 16596 89
imp 16597 89
imp 16591 16598
imp 16599 89
imp 16600 10911
imp 8699 16601
imp 777 10911
imp 713 16603
all 16604
spec 16605 0 3331
spec 16602 1 16606
= 0 127
imp 16608 89
= 2 142
imp 16610 89
all 16611
imp 16612 89
spec 6471 127 6472
spec 112 127 3331
mp 16613 16614 16615
subst 206 0 127 3331 6508
mp 2796 3331 16617
intro 16618
mp 16609 16616 16619
mp 389 16607 16620
mp 16574 16621 3331
mp 10911 10919 16622
mp 112 16623 10921
mp 195 10915 16624
intro 16625
dne 16626
mp 16587 3331 16627
intro 16628
gen 16629
mp 16576 16583 16630
intro 16631
dne 16632
mp 16555 3331 16633
intro 16634
spec 112 0 3331
subst 1155 0 17 11595 16636
mp 16555 3331 16637
intro 16638
mp 2842 16635 16639
intro 16640
dne 16641
intro 16642
intro 16643
gen 16644
gen 16645
gen 16646
mp 16560 16561 16647
= 127 208
imp 16649 89
all 16650
spec 213 17 3331
mp 2842 16652 3331
= 143 593
imp 16654 89
all 16655
imp 16656 89
= 8 1042
imp 16658 89
all 16659
imp 16660 89
subst 1936 127 208 3331 6042
= 184 591
imp 16663 89
all 16664
imp 16665 89
imp 16666 2118
imp 2022 16667
all 16668
all 16669
all 16670
= 7 3391
imp 16672 89
all 16673
imp 16674 89
imp 777 16675
imp 616 16676
all 16677
all 16678
= 7 809
imp 16680 89
all 16681
imp 16682 89
imp 355 16683
imp 541 16684
all 16685
all 16686
imp 1996 16431
imp 16687 16688
all 16689
all 16690
all 16691
= 7 2926
imp 16693 89
all 16694
imp 16695 89
imp 355 16696
imp 541 16697
all 16698
all 16699
= 128 753
imp 16701 89
all 16702
imp 16703 89
imp 1996 16704
imp 16700 16705
all 16706
all 16707
all 16708
= 542 348
imp 16710 89
all 16711
imp 16712 89
imp 16713 89
imp 337 16714
imp 16715 89
= 7 2946
imp 16717 89
all 16718
imp 16719 89
imp 16716 16720
imp 16666 16721
all 16722
all 16723
= 695 593
imp 16725 89
all 16726
imp 16727 89
= 549 647
imp 16729 89
all 16730
imp 16731 89
imp 16732 89
imp 646 16733
imp 16734 89
= 549 673
imp 16736 89
all 16737
imp 16738 89
imp 16739 89
imp 671 16740
imp 16741 89
imp 16742 37
imp 16735 16743
imp 1886 16744
imp 16728 16745
all 16746
all 16747
all 16748
imp 16749 1046
imp 16724 16750
imp 16709 16751
= 7 900
imp 16753 89
all 16754
imp 16755 89
imp 355 16756
imp 541 16757
all 16758
all 16759
= 128 809
imp 16761 89
all 16762
imp 16763 89
imp 1996 16764
imp 16760 16765
all 16766
all 16767
all 16768
= 7 3935
imp 16770 89
all 16771
imp 16772 89
imp 355 16773
imp 1886 16774
all 16775
all 16776
imp 2018 6521
imp 16777 16778
imp 16769 16779
all 16780
= 7 3006
imp 16782 89
all 16783
imp 16784 89
imp 355 16785
imp 541 16786
all 16787
all 16788
= 128 2926
imp 16790 89
all 16791
imp 16792 89
imp 1996 16793
imp 16789 16794
all 16795
all 16796
all 16797
= 7 5352
imp 16799 89
all 16800
imp 16801 89
imp 355 16802
imp 1886 16803
all 16804
all 16805
imp 2018 15658
imp 16806 16807
imp 16798 16808
all 16809
all 16810
spec 2028 142 3331
spec 16811 1 16812
spec 16781 17 16813
spec 16752 5 16814
mp 16692 16815 3331
imp 2116 16720
imp 770 16817
all 16818
all 16819
subst 16820 127 208 3331 3331
mp 16679 16816 16821
imp 2090 4187
imp 2086 16823
all 16824
all 16825
all 16826
subst 16827 127 208 3331 3331
mp 16671 16822 16828
subst 16661 208 127 16662 16829
mp 16657 3331 16830
intro 16831
gen 16832
mp 16651 16653 16833
intro 16834
dne 16835
mp 8644 3331 16836
intro 16837
= 8 593
imp 16839 89
all 16840
imp 16841 89
spec 112 313 3331
subst 16842 0 17 11595 16843
mp 8644 3331 16844
intro 16845
mp 2842 16838 16846
intro 16847
dne 16848
intro 16849
intro 16850
gen 16851
gen 16852
gen 16853
intro 16854
gen 16855
mp 16547 16648 16856
mp 2043 16537 16857
intro 16858
s 11945
= 7 16860
imp 16861 89
all 16862
imp 16863 89
* 1 16860
+ 16865 5
= 127 16866
imp 16867 89
all 16868
imp 16869 89
imp 16870 89
imp 16864 16871
imp 16872 89
imp 16873 89
all 16874
spec 363 17 16582
= 1 753
= 5 394
imp 16877 16878
imp 16877 89
imp 16880 119
imp 16881 89
imp 16879 16882
imp 16883 89
imp 16884 89
imp 1750 16885
imp 16886 89
imp 16887 89
all 16888
imp 16889 89
imp 355 16890
imp 1617 16891
all 16892
all 16893
imp 16894 89
all 16895
imp 16896 89
imp 16897 89
all 16898
= 1 809
imp 16900 1786
imp 16900 89
imp 16902 119
imp 16903 89
imp 16901 16904
imp 16905 89
imp 16906 89
imp 15443 16907
imp 16908 89
imp 16909 89
all 16910
imp 16911 89
imp 355 16912
imp 541 16913
all 16914
all 16915
imp 16916 89
all 16917
imp 16918 89
imp 16919 89
all 16920
imp 16921 89
= 1 2926
imp 16923 1786
imp 16923 89
imp 16925 119
imp 16926 89
imp 16924 16927
imp 16928 89
imp 16929 89
imp 1784 16930
imp 16931 89
imp 16932 89
all 16933
imp 16934 89
imp 355 16935
imp 541 16936
all 16937
all 16938
imp 16939 89
all 16940
imp 16941 89
imp 16942 89
all 16943
imp 16944 89
all 16945
imp 16105 1793
imp 16947 89
imp 16948 89
all 16949
imp 16950 89
imp 355 16951
imp 541 16952
all 16953
all 16954
imp 16955 89
all 16956
imp 16957 89
imp 16958 89
all 16959
imp 16960 89
all 16961
all 16962
= 900 1777
imp 16964 89
all 16965
imp 16966 89
imp 16967 89
imp 1775 16968
imp 16969 89
imp 16970 1793
imp 16971 89
imp 16972 89
all 16973
imp 16974 89
imp 355 16975
imp 541 16976
all 16977
all 16978
imp 16979 89
all 16980
imp 16981 89
imp 16982 89
all 16983
imp 16984 89
all 16985
all 16986
all 16987
spec 1832 17 3331
spec 16988 5 16989
spec 16963 142 16990
spec 16946 1 16991
spec 16922 127 16992
= 3454 1042
imp 16994 89
all 16995
imp 16996 89
= 5009 3391
imp 16998 89
all 16999
imp 17000 89
imp 1617 1986
all 17002
all 17003
imp 3387 1991
imp 4632 17005
all 17006
all 17007
all 17008
imp 17009 89
imp 17004 17010
imp 17011 89
= 5167 6
imp 17013 89
all 17014
imp 17015 89
imp 6822 17016
spec 190 394 3331
spec 17017 542 17018
imp 15681 16683
imp 3387 17020
all 17021
all 17022
imp 2925 15709
imp 4598 17024
all 17025
all 17026
all 17027
imp 17028 7371
imp 17023 17029
imp 2925 16697
all 17031
all 17032
imp 3931 1991
imp 16134 17034
all 17035
all 17036
all 17037
= 7384 753
imp 17039 89
all 17040
imp 17041 89
imp 17038 17042
imp 17033 17043
all 17044
spec 16768 394 3331
spec 17045 5 17046
spec 17030 1 17047
mp 17004 17048 3331
mp 17009 17049 3331
mp 7367 17019 17050
intro 17051
mp 17009 3331 3331
intro 17053
intro 17054
mp 17011 3331 17055
intro 17056
dne 17057
mp 17009 17052 17058
intro 17059
mp 17004 3331 3331
intro 17061
intro 17062
mp 17011 3331 17063
intro 17064
dne 17065
mp 17004 17060 17066
intro 17067
* 1042 142
s 17069
= 695 17070
imp 17071 89
all 17072
imp 17073 89
* 1 17070
+ 17075 127
= 394 17076
imp 17077 89
all 17078
imp 17079 89
imp 17080 89
imp 17074 17081
imp 17082 89
imp 15693 1962
imp 15689 17084
all 17085
all 17086
all 17087
imp 558 16773
imp 15662 17089
all 17090
all 17091
imp 729 16802
imp 15693 17093
all 17094
all 17095
imp 15728 15445
imp 15724 17097
all 17098
all 17099
all 17100
* 3391 394
s 17102
= 7 17103
imp 17104 89
all 17105
imp 17106 89
* 1 17103
+ 17108 5
= 542 17109
imp 17110 89
all 17111
imp 17112 89
imp 17113 89
imp 17107 17114
imp 17115 89
imp 16900 1844
imp 17117 16904
imp 17118 89
imp 17119 89
imp 15443 17120
imp 17121 89
imp 17122 89
all 17123
imp 17124 89
imp 777 17125
imp 3387 17126
all 17127
all 17128
imp 777 16683
imp 3387 17130
all 17131
all 17132
imp 2925 2118
imp 4598 17134
all 17135
all 17136
all 17137
imp 17138 89
imp 17133 17139
imp 17140 89
imp 17129 17141
imp 17116 17142
imp 17101 17143
imp 17096 17144
imp 15728 1891
all 17146
all 17147
= 695 6305
imp 17149 89
all 17150
imp 17151 89
= 184 6305
imp 17153 89
all 17154
imp 17155 89
imp 17156 1915
imp 17152 17157
all 17158
all 17159
all 17160
* 2946 542
s 17162
= 7 17163
imp 17164 89
all 17165
imp 17166 89
* 1 17163
+ 17168 5
= 549 17169
imp 17170 89
all 17171
imp 17172 89
imp 17173 89
imp 17167 17174
imp 17175 89
imp 2116 1948
imp 2925 17177
all 17178
all 17179
imp 2925 15413
all 17181
all 17182
imp 3931 4187
imp 16134 17184
all 17185
all 17186
all 17187
imp 17188 89
imp 17183 17189
imp 17190 89
imp 17180 17191
imp 17176 17192
imp 17161 17193
imp 17148 17194
all 17195
imp 1913 1890
imp 1886 17197
all 17198
all 17199
imp 15614 37
imp 16105 17201
imp 1046 17202
imp 1898 17203
all 17204
all 17205
all 17206
imp 16105 1943
imp 17208 89
imp 17209 89
all 17210
imp 17211 89
imp 558 17212
imp 541 17213
all 17214
all 17215
imp 17216 1970
imp 1750 17217
imp 17207 17218
imp 17200 17219
all 17220
all 17221
imp 15614 1890
imp 1886 17223
all 17224
all 17225
* 313 2926
s 17227
= 7 17228
imp 17229 89
all 17230
imp 17231 89
* 1 17228
+ 17233 5
= 900 17234
imp 17235 89
all 17236
imp 17237 89
imp 17238 89
imp 17232 17239
imp 17240 89
imp 15772 37
imp 17241 17242
imp 1046 17243
imp 1898 17244
all 17245
all 17246
all 17247
= 720 551
imp 17249 89
all 17250
imp 17251 89
imp 17252 89
imp 548 17253
imp 17254 89
imp 17241 1943
imp 17256 89
imp 17257 89
all 17258
imp 17259 89
imp 17255 17260
imp 541 17261
all 17262
all 17263
imp 17255 1276
imp 541 17265
all 17266
all 17267
= 753 1743
imp 17269 89
all 17270
imp 17271 89
imp 17272 89
imp 1741 17273
imp 17274 89
= 753 722
imp 17276 89
all 17277
imp 17278 89
imp 17279 89
imp 719 17280
imp 17281 89
imp 17282 37
imp 17275 17283
imp 713 17284
imp 1960 17285
all 17286
all 17287
all 17288
imp 17289 89
imp 17268 17290
imp 17291 89
imp 17264 17292
imp 15443 17293
imp 17248 17294
imp 17226 17295
all 17296
all 17297
all 17298
imp 15772 1890
imp 1886 17300
all 17301
all 17302
imp 1046 16151
imp 1898 17304
all 17305
all 17306
all 17307
imp 16149 1943
imp 17309 89
imp 17310 89
all 17311
imp 17312 89
imp 558 17313
imp 541 17314
all 17315
all 17316
imp 17317 1970
imp 1784 17318
imp 17308 17319
imp 17303 17320
all 17321
all 17322
all 17323
all 17324
= 3006 755
imp 17326 89
all 17327
imp 17328 89
imp 17329 89
imp 752 17330
imp 17331 89
imp 17332 1890
imp 1886 17333
all 17334
all 17335
= 4294 1777
imp 17337 89
all 17338
imp 17339 89
imp 17340 89
imp 1775 17341
imp 17342 89
= 4294 1906
imp 17344 89
all 17345
imp 17346 89
imp 17347 89
imp 1904 17348
imp 17349 89
imp 17350 37
imp 17343 17351
imp 1046 17352
imp 1898 17353
all 17354
all 17355
all 17356
= 2926 1928
imp 17358 89
all 17359
imp 17360 89
imp 17361 89
imp 1926 17362
imp 17363 89
imp 17343 1943
imp 17365 89
imp 17366 89
all 17367
imp 17368 89
imp 558 17369
imp 541 17370
all 17371
all 17372
imp 17373 1970
imp 17364 17374
imp 17357 17375
imp 17336 17376
all 17377
all 17378
all 17379
all 17380
all 17381
spec 1980 142 3331
spec 17382 127 17383
spec 17325 5 17384
spec 17299 1 17385
spec 17222 394 17386
spec 17196 542 17387
spec 17145 17 17388
mp 17092 17389 3331
mp 17088 17390 3331
mp 17083 17391 3331
mp 16894 17392 3331
mp 17012 17068 17393
mp 17001 3331 17394
intro 17395
gen 17396
mp 16896 3331 17397
intro 17398
dne 17399
mp 16997 3331 17400
intro 17401
gen 17402
mp 16899 16993 17403
intro 17404
dne 17405
mp 597 3331 17406
intro 17407
gen 17408
mp 16875 16876 17409
intro 17410
dne 17411
intro 17412
intro 17413
intro 17414
gen 17415
gen 17416
gen 17417
gen 17418
mp 2029 16859 17419
intro 17420
imp 16090 1759
imp 17422 89
imp 17423 89
all 17424
imp 17425 89
imp 1750 17426
imp 1960 17427
imp 3693 16878
imp 3693 89
imp 17430 119
imp 17431 89
imp 17429 17432
imp 17433 89
imp 17434 89
imp 17241 17435
imp 17436 89
imp 17437 89
all 17438
imp 17439 89
imp 762 17440
imp 808 17441
all 17442
spec 17443 5 3331
spec 17428 1 17444
mp 541 17445 3331
mp 558 17446 3331
imp 1105 89
= 4081 542
imp 17449 89
all 17450
imp 17451 89
imp 16878 1936
imp 16878 89
imp 17454 1698
imp 17455 89
imp 17453 17456
imp 17457 89
imp 17458 2033
imp 1869 17459
imp 3980 17460
imp 17452 17461
imp 1786 1751
imp 15745 1698
imp 17464 89
imp 17463 17465
imp 17466 89
imp 17467 3835
imp 17454 17468
imp 15919 17469
imp 7367 17470
all 17471
imp 16074 1125
imp 16075 1698
imp 17474 89
imp 17473 17475
imp 17476 89
imp 17477 3589
imp 1843 17478
imp 16294 17479
imp 16431 17480
all 17481
all 17482
spec 1857 142 3331
spec 17483 127 17484
spec 17472 1 17485
spec 17462 5 17486
= 3454 6
imp 17488 89
all 17489
imp 17490 89
imp 17491 4089
spec 282 127 3331
spec 17492 142 17493
* 1042 753
s 17495
= 592 17496
imp 17497 89
all 17498
imp 17499 89
* 1 17496
+ 17501 142
= 809 17502
imp 17503 89
all 17504
imp 17505 89
imp 17506 89
imp 17500 17507
imp 17508 89
= 5009 1042
imp 17510 89
all 17511
imp 17512 89
= 5167 3391
imp 17514 89
all 17515
imp 17516 89
* 3391 809
s 17518
= 7 17519
imp 17520 89
all 17521
imp 17522 89
* 1 17519
+ 17524 5
= 2926 17525
imp 17526 89
all 17527
imp 17528 89
imp 17529 89
imp 17523 17530
imp 17531 89
imp 17532 2009
imp 17517 17533
imp 15772 16675
imp 15662 17535
all 17536
spec 17537 394 3331
spec 17534 127 17538
spec 107 593 3331
mp 17513 17539 17540
mp 17509 17541 3331
mp 597 17494 17542
mp 3924 17487 17543
= 7 593
imp 17545 89
all 17546
imp 17547 89
spec 281 142 8639
= 592 3391
imp 17550 89
all 17551
imp 17552 89
imp 16090 2009
imp 17553 17554
spec 17537 17 3331
spec 17555 1 17556
= 592 549
imp 17558 89
all 17559
imp 17560 89
imp 6822 4078
imp 17561 17562
spec 11464 394 11465
spec 17563 593 17564
mp 1960 17565 3331
mp 6807 17566 7399
mp 1898 17557 17567
mp 1784 17568 3331
mp 17548 17549 17569
mp 7265 17544 17570
= 17 394
imp 4078 7252
spec 204 17 3331
spec 17573 394 17574
mp 1960 17575 3331
= 592 1771
imp 17577 89
all 17578
imp 17579 89
+ 1776 142
= 809 17581
imp 17582 89
all 17583
imp 17584 89
imp 17585 89
imp 17580 17586
imp 17587 89
= 127 542
imp 17532 17589
imp 16090 17590
imp 17517 17591
imp 17553 17592
= 3454 2946
imp 17594 89
all 17595
imp 17596 89
imp 15662 16127
imp 17597 17598
all 17599
imp 15693 16151
imp 15689 17601
all 17602
all 17603
spec 17604 17 3331
spec 17600 394 17605
spec 17593 127 17606
mp 1898 17607 17567
mp 17513 17608 17540
subst 16090 1 127 3331 3331
mp 17588 17609 17610
mp 17509 17611 3331
mp 17572 17576 17612
intro 17613
mp 17448 17571 17614
mp 1942 17615 3331
intro 17616
mp 1942 3331 3331
intro 17618
intro 17619
mp 1944 3331 17620
intro 17621
dne 17622
mp 1942 17617 17623
intro 17624
mp 1784 3331 3331
intro 17626
intro 17627
mp 1944 3331 17628
intro 17629
dne 17630
mp 1784 17625 17631
intro 17632
mp 1945 17633 3331
mp 541 3331 17634
intro 17635
gen 17636
mp 1947 17447 17637
intro 17638
dne 17639
intro 17640
intro 17641
gen 17642
gen 17643
mp 1956 3331 17644
imp 16124 17435
imp 17646 89
imp 17647 89
all 17648
imp 17649 89
imp 4651 17650
imp 17561 17651
imp 16149 1793
imp 17653 89
imp 17654 89
all 17655
imp 17656 89
imp 1913 17657
imp 1617 17658
all 17659
spec 17660 17 3331
spec 17652 1 17661
mp 1960 17662 3331
mp 1750 17663 3331
* 591 2926
s 17665
= 7 17666
imp 17667 89
all 17668
imp 17669 89
* 1 17666
+ 17671 5
= 900 17672
imp 17673 89
all 17674
imp 17675 89
imp 17676 89
imp 17670 17677
imp 17678 89
imp 3693 17572
imp 17430 1324
imp 17681 89
imp 17680 17682
imp 17683 89
imp 17684 89
imp 17679 17685
imp 17686 89
imp 17687 89
all 17688
= 184 15430
imp 17690 89
all 17691
imp 17692 89
+ 15435 17
= 753 17694
imp 17695 89
all 17696
imp 17697 89
imp 17698 89
imp 17693 17699
imp 17700 89
= 592 720
imp 17702 89
all 17703
imp 17704 89
* 591 753
s 17706
= 7 17707
imp 17708 89
all 17709
imp 17710 89
* 1 17707
+ 17712 5
= 809 17713
imp 17714 89
all 17715
imp 17716 89
imp 17717 89
imp 17711 17718
imp 17719 89
* 593 900
s 17721
= 7 17722
imp 17723 89
all 17724
imp 17725 89
* 1 17722
+ 17727 5
= 3006 17728
imp 17729 89
all 17730
imp 17731 89
imp 17732 89
imp 17726 17733
imp 17734 89
imp 17735 1793
imp 17736 89
imp 17737 89
all 17738
imp 17739 89
imp 17720 17740
imp 17705 17741
* 313 3006
s 17743
= 7 17744
imp 17745 89
all 17746
imp 17747 89
* 1 17744
+ 17749 5
= 4294 17750
imp 17751 89
all 17752
imp 17753 89
imp 17754 89
imp 17748 17755
imp 17756 89
= 1 720
imp 17758 16074
imp 17758 89
imp 17760 119
imp 17761 89
imp 17759 17762
imp 17763 89
imp 17764 89
imp 17757 17765
imp 17766 89
imp 17767 89
all 17768
imp 17769 89
imp 15614 17770
imp 3387 17771
all 17772
spec 17773 17 3331
spec 17742 5 17774
mp 5990 17775 3331
mp 17701 17776 3331
= 592 2946
imp 17778 89
all 17779
imp 17780 89
= 5009 3935
imp 17782 89
all 17783
imp 17784 89
= 3454 3935
imp 17786 89
all 17787
imp 17788 89
* 1042 900
s 17790
= 7 17791
imp 17792 89
all 17793
imp 17794 89
* 1 17791
+ 17796 5
= 3006 17797
imp 17798 89
all 17799
imp 17800 89
imp 17801 89
imp 17795 17802
imp 17803 89
imp 17735 5054
imp 17804 17805
imp 17789 17806
imp 17785 17807
= 5167 5352
imp 17809 89
all 17810
imp 17811 89
* 3391 3006
s 17813
= 7 17814
imp 17815 89
all 17816
imp 17817 89
* 1 17814
+ 17819 5
= 4294 17820
imp 17821 89
all 17822
imp 17823 89
imp 17824 89
imp 17818 17825
imp 17826 89
= 542 5
imp 15817 17828
imp 17827 17829
imp 15728 17830
imp 17812 17831
all 17832
* 313 4294
s 17834
= 7 17835
imp 17836 89
all 17837
imp 17838 89
* 1 17835
+ 17840 5
= 4338 17841
imp 17842 89
all 17843
imp 17844 89
imp 17845 89
imp 17839 17846
imp 17847 89
imp 15841 37
imp 17848 17849
imp 17156 17850
imp 17152 17851
all 17852
all 17853
spec 17854 142 3331
spec 17833 127 17855
spec 17808 1 17856
= 7384 2946
imp 17858 89
all 17859
imp 17860 89
= 3454 720
imp 17862 89
all 17863
imp 17864 89
= 5009 753
imp 17866 89
all 17867
imp 17868 89
+ 753 1
= 17870 5
imp 17871 89
all 17872
imp 17873 89
imp 17874 6484
imp 17869 17875
= 5167 17
imp 17877 89
all 17878
imp 17879 89
imp 123 6525
imp 17880 17881
all 17882
spec 140 591 3331
spec 17883 549 17884
spec 17876 3391 17885
mp 17865 17886 3331
spec 117 549 3331
mp 17861 17887 17888
mp 17597 17857 17889
= 3454 753
imp 17891 89
all 17892
imp 17893 89
imp 17874 7260
imp 17894 17895
spec 11382 549 11384
spec 17896 3391 17897
mp 17705 17898 3331
mp 17861 17899 17888
mp 17781 17890 17900
imp 1786 17572
imp 15745 37
imp 17903 89
imp 17902 17904
imp 17905 89
= 17 542
imp 17907 89
imp 16072 3693
imp 16073 1125
imp 17910 89
imp 17909 17911
imp 17912 89
imp 16074 3693
imp 17914 17475
imp 17915 89
imp 17916 37
imp 17913 17917
imp 15745 17918
imp 17908 17919
= 127 549
imp 17921 89
= 127 720
imp 17923 1785
imp 17923 89
imp 17925 1105
imp 17926 89
imp 17924 17927
imp 17928 89
= 5 720
imp 17930 1785
imp 17930 89
imp 17932 1698
imp 17933 89
imp 17931 17934
imp 17935 89
imp 17936 1323
imp 17929 17937
imp 16075 17938
imp 17922 17939
all 17940
= 17 720
imp 17942 89
= 17 753
imp 17944 17758
imp 17944 89
imp 17946 1125
imp 17947 89
imp 17945 17948
imp 17949 89
= 5 753
imp 17951 17758
imp 17951 89
imp 17953 1698
imp 17954 89
imp 17952 17955
imp 17956 89
imp 17957 37
imp 17950 17958
imp 17932 17959
imp 17943 17960
all 17961
all 17962
= 17 809
imp 17964 1105
imp 17964 89
imp 17966 1125
imp 17967 89
imp 17965 17968
imp 17969 89
= 5 809
imp 17971 1105
imp 17971 89
imp 17973 1698
imp 17974 89
imp 17972 17975
imp 17976 89
imp 17977 37
imp 17970 17978
imp 1846 17979
imp 1860 17980
all 17981
all 17982
all 17983
spec 1881 542 3331
spec 17984 394 17985
spec 17963 5 17986
spec 17941 1 17987
spec 17920 17 17988
= 142 549
spec 6487 549 6488
mp 17865 17991 3331
* 2946 2926
s 17993
= 5009 17994
imp 17995 89
all 17996
imp 17997 89
* 1 17994
+ 17999 542
= 900 18000
imp 18001 89
all 18002
imp 18003 89
imp 18004 89
imp 17998 18005
imp 18006 89
= 5009 16111
imp 18008 89
all 18009
imp 18010 89
+ 16116 542
= 900 18012
imp 18013 89
all 18014
imp 18015 89
imp 18016 89
imp 18011 18017
imp 18018 89
= 5340 2946
imp 18020 89
all 18021
imp 18022 89
+ 3935 1
= 18024 3935
imp 18025 89
all 18026
imp 18027 89
* 3935 900
s 18029
= 7 18030
imp 18031 89
all 18032
imp 18033 89
* 1 18030
+ 18035 5
= 3006 18036
imp 18037 89
all 18038
imp 18039 89
imp 18040 89
imp 18034 18041
imp 18042 89
= 394 720
imp 18043 18044
imp 17804 18045
imp 18028 18046
imp 17785 18047
spec 17833 549 17855
spec 18048 394 18049
mp 17597 18050 17889
spec 107 3391 3331
mp 18023 18051 18052
subst 17804 5 394 3331 3331
mp 18019 18053 18054
mp 18007 18055 3331
mp 17990 17992 18056
intro 18057
mp 17454 17989 18058
= 142 1
imp 18060 89
imp 7260 18061
spec 204 127 3331
spec 18062 549 18063
mp 17705 18064 3331
= 5009 17666
imp 18066 89
all 18067
imp 18068 89
+ 17671 542
= 900 18070
imp 18071 89
all 18072
imp 18073 89
imp 18074 89
imp 18069 18075
imp 18076 89
= 142 720
imp 18043 18078
imp 17735 18079
imp 18028 18080
imp 17789 18081
= 5009 5352
imp 18083 89
all 18084
imp 18085 89
* 1042 3006
s 18087
= 7 18088
imp 18089 89
all 18090
imp 18091 89
* 1 18088
+ 18093 5
= 4294 18094
imp 18095 89
all 18096
imp 18097 89
imp 18098 89
imp 18092 18099
imp 18100 89
= 394 5
imp 15817 18102
imp 18101 18103
imp 15728 18104
imp 18086 18105
all 18106
spec 17854 127 3331
spec 18107 549 18108
spec 18082 394 18109
mp 17781 18110 17900
mp 18023 18111 18052
subst 17735 1 394 3331 3331
mp 18077 18112 18113
mp 18007 18114 3331
mp 17921 18065 18115
intro 18116
mp 1754 18059 18117
mp 17906 18118 3331
mp 17684 18119 3331
subst 17804 5 1 18120 3331
mp 16124 17901 18121
mp 17679 18122 3331
intro 18123
mp 17684 3331 3331
intro 18125
intro 18126
mp 17686 3331 18127
intro 18128
dne 18129
mp 17684 18124 18130
intro 18131
mp 17679 3331 3331
intro 18133
intro 18134
mp 17686 3331 18135
intro 18136
dne 18137
mp 17679 18132 18138
intro 18139
mp 17687 18140 3331
mp 1815 3331 18141
intro 18142
gen 18143
mp 17689 17777 18144
intro 18145
dne 18146
intro 18147
mp 1758 3331 3331
intro 18149
intro 18150
mp 17422 3331 18151
intro 18152
dne 18153
mp 1758 18148 18154
intro 18155
mp 16090 3331 3331
intro 18157
intro 18158
mp 17422 3331 18159
intro 18160
dne 18161
mp 16090 18156 18162
intro 18163
mp 17423 18164 3331
mp 3096 3331 18165
intro 18166
gen 18167
mp 17425 17664 18168
intro 18169
dne 18170
intro 18171
intro 18172
intro 18173
intro 18174
gen 18175
gen 18176
gen 18177
mp 1967 17645 18178
intro 18179
intro 18180
intro 18181
intro 18182
intro 18183
gen 18184
gen 18185
gen 18186
gen 18187
gen 18188
gen 18189
gen 18190
mp 1981 17421 18191
intro 18192
mp 1870 3331 3331
intro 18194
intro 18195
mp 1872 3331 18196
intro 18197
dne 18198
mp 1869 18199 3331
mp 1864 3331 3331
intro 18201
intro 18202
mp 1866 3331 18203
intro 18204
dne 18205
mp 1863 18206 3331
subst 1698 1 17 18207 3726
subst 7251 1 5 18200 18208
mp 37 3331 18209
intro 18210
mp 1868 3331 3331
intro 18212
intro 18213
mp 1872 3331 18214
intro 18215
dne 18216
mp 1752 18217 3331
subst 7251 1 127 18218 18208
mp 1859 3331 18219
intro 18220
dne 18221
mp 37 3331 18222
intro 18223
mp 1869 18211 18224
intro 18225
dne 18226
mp 37 3331 18227
intro 18228
mp 1862 3331 3331
intro 18230
intro 18231
mp 1866 3331 18232
intro 18233
dne 18234
mp 1861 18235 3331
subst 1698 1 5 18200 3726
subst 1324 1 127 18236 18237
mp 1844 3331 18238
intro 18239
dne 18240
mp 37 3331 18241
intro 18242
subst 1125 5 142 3331 6496
subst 7251 142 5 18244 3331
mp 37 3331 18245
intro 18246
mp 1869 18243 18247
intro 18248
dne 18249
mp 37 3331 18250
intro 18251
mp 1863 18229 18252
intro 18253
dne 18254
intro 18255
intro 18256
intro 18257
intro 18258
gen 18259
gen 18260
gen 18261
gen 18262
gen 18263
mp 1882 18193 18264
intro 18265
mp 1847 3331 3331
intro 18267
intro 18268
mp 1849 3331 18269
intro 18270
dne 18271
mp 1846 18272 3331
subst 1698 1 5 18273 3726
spec 15921 127 15922
mp 1841 18275 3331
mp 1846 18276 3331
subst 1317 5 1 18274 18277
mp 1276 3331 18278
intro 18279
mp 1845 3331 3331
intro 18281
intro 18282
mp 1849 3331 18283
intro 18284
dne 18285
mp 1844 18286 3331
subst 1698 1 17 18287 3726
mp 1837 7256 3331
subst 1324 127 17 7273 3331
mp 1842 3331 18290
intro 18291
mp 1860 18289 18292
subst 1317 17 1 18288 18293
mp 1276 3331 18294
intro 18295
mp 1846 18280 18296
intro 18297
dne 18298
intro 18299
intro 18300
intro 18301
intro 18302
gen 18303
gen 18304
gen 18305
gen 18306
mp 1858 18266 18307
intro 18308
imp 15443 17435
imp 18310 89
imp 18311 89
all 18312
imp 18313 89
imp 18314 89
all 18315
imp 18316 89
imp 409 18317
all 18318
imp 16105 17765
imp 18320 89
imp 18321 89
all 18322
imp 18323 89
imp 355 18324
imp 541 18325
all 18326
all 18327
imp 18328 89
all 18329
imp 18330 89
imp 18331 89
all 18332
imp 18333 89
imp 18319 18334
imp 1785 1752
imp 18336 1790
imp 18337 89
imp 18338 89
imp 1784 18339
imp 18340 89
imp 18341 89
all 18342
imp 18343 89
imp 18344 89
all 18345
imp 18346 89
imp 409 18347
all 18348
imp 16877 1786
imp 18350 16882
imp 18351 89
imp 18352 89
imp 17241 18353
imp 18354 89
imp 18355 89
all 18356
imp 18357 89
imp 355 18358
imp 541 18359
all 18360
all 18361
imp 18362 89
all 18363
imp 18364 89
imp 18365 89
all 18366
imp 18367 89
imp 18349 18368
all 18369
imp 16105 1759
imp 18371 89
imp 18372 89
all 18373
imp 18374 89
imp 18375 89
all 18376
imp 18377 89
imp 409 18378
all 18379
imp 355 17657
imp 541 18381
all 18382
all 18383
imp 18384 89
all 18385
imp 18386 89
imp 18387 89
all 18388
imp 18389 89
imp 18380 18390
all 18391
all 18392
= 900 1743
imp 18394 89
all 18395
imp 18396 89
imp 18397 89
imp 1741 18398
imp 18399 89
imp 18400 1759
imp 18401 89
imp 18402 89
all 18403
imp 18404 89
imp 18405 89
all 18406
imp 18407 89
imp 409 18408
all 18409
imp 17343 1793
imp 18411 89
imp 18412 89
all 18413
imp 18414 89
imp 355 18415
imp 541 18416
all 18417
all 18418
imp 18419 89
all 18420
imp 18421 89
imp 18422 89
all 18423
imp 18424 89
imp 18410 18425
all 18426
all 18427
all 18428
spec 1813 142 3331
spec 18429 127 18430
spec 18393 17 18431
spec 18370 5 18432
spec 18335 1 18433
imp 558 89
all 18435
imp 729 89
all 18437
imp 18438 89
= 753 348
imp 18440 89
all 18441
imp 18442 89
imp 18443 89
imp 337 18444
imp 18445 89
imp 18446 89
all 18447
imp 18448 89
all 18449
spec 365 394 3331
spec 18450 142 18451
spec 18439 1 18452
imp 4651 17435
imp 18454 89
imp 18455 89
all 18456
imp 18457 89
imp 18458 89
all 18459
imp 18460 89
imp 17458 89
all 18462
imp 17907 1751
imp 17908 1698
imp 18465 89
imp 18464 18466
imp 18467 89
imp 18468 89
all 18469
imp 18470 89
imp 17921 1125
imp 17922 1698
imp 18473 89
imp 18472 18474
imp 18475 89
imp 18476 89
all 18477
imp 18478 89
all 18479
spec 1827 1 3331
spec 1826 142 18481
spec 18480 127 18482
spec 18471 1 18483
* 593 753
s 18485
= 7 18486
imp 18487 89
all 18488
imp 18489 89
* 1 18486
+ 18491 5
= 809 18492
imp 18493 89
all 18494
imp 18495 89
imp 18496 89
imp 18490 18497
imp 18498 89
imp 18499 1793
imp 18500 89
imp 18501 89
all 18502
imp 18503 89
imp 18504 89
all 18505
imp 18506 89
spec 18505 1 3331
imp 4628 18462
imp 18509 89
spec 18456 5 3331
mp 4628 3331 3331
mp 17458 18512 3331
intro 18513
mp 18510 18511 18514
intro 18515
mp 18458 18508 18516
intro 18517
mp 18507 3331 18518
intro 18519
gen 18520
mp 18463 18484 18521
intro 18522
dne 18523
mp 18461 3331 18524
intro 18525
gen 18526
mp 18436 18453 18527
intro 18528
dne 18529
intro 18530
gen 18531
mp 1769 18434 18532
gen 18533
gen 18534
gen 18535
gen 18536
gen 18537
mp 1833 18309 18538
intro 18539
imp 3096 1698
= 1 1
imp 6206 18542
imp 18543 89
imp 18541 18544
imp 18545 89
spec 1822 1 3331
dne 7712
intro 18548
mp 18541 3331 18549
intro 3726
mp 18543 18550 18551
intro 18552
mp 18546 18547 18553
intro 18554
mp 1824 3331 18555
intro 18556
= 5 5
imp 3096 18558
imp 6206 119
imp 18560 89
imp 18559 18561
imp 18562 89
spec 1822 5 3331
intro 6496
mp 18559 3331 18565
mp 18560 18566 18549
intro 18567
mp 18563 18564 18568
intro 18569
mp 1824 3331 18570
intro 18571
mp 6206 18557 18572
intro 18573
dne 18574
gen 18575
gen 18576
gen 18577
gen 18578
mp 1828 18540 18579
intro 18580
imp 10897 1767
all 18582
imp 1886 1799
all 18584
all 18585
imp 18586 89
all 18587
imp 18588 89
imp 18589 89
all 18590
imp 18591 89
imp 18583 18592
imp 1809 18593
all 18594
imp 1935 1943
imp 18596 89
imp 18597 89
all 18598
imp 18599 89
imp 18600 89
all 18601
imp 18602 89
imp 10911 18603
all 18604
imp 355 18314
imp 978 18606
all 18607
all 18608
imp 18609 89
all 18610
imp 18611 89
imp 18612 89
all 18613
imp 18614 89
imp 18605 18615
ind 1809
= 0 348
imp 18618 89
all 18619
imp 18620 89
imp 18621 89
imp 337 18622
imp 18623 89
imp 18624 1764
imp 978 18625
all 18626
all 18627
imp 18628 89
all 18629
imp 18630 89
spec 18613 0 3331
* 183 0
s 18633
= 7 18634
imp 18635 89
all 18636
imp 18637 89
* 1 18634
+ 18639 5
= 0 18640
imp 18641 89
all 18642
imp 18643 89
imp 18644 89
imp 18638 18645
imp 18646 89
imp 18647 18600
imp 978 18648
all 18649
all 18650
spec 18629 0 3331
= 695 0
imp 18653 89
all 18654
imp 18655 89
imp 112 6529
imp 18656 18657
spec 6538 0 6539
spec 18658 5 18659
mp 978 18660 3331
mp 6469 18661 6474
mp 11992 11993 18662
intro 18663
dne 18664
intro 18665
intro 18666
gen 18667
gen 18668
mp 18651 18652 18669
intro 18670
mp 18631 18632 18671
intro 18672
intro 18673
mp 18616 18617 18674
imp 317 18317
spec 18676 1 3331
spec 11069 6 11070
mp 409 18678 3331
mp 12673 18679 12687
mp 10897 18677 18680
intro 18681
gen 18682
mp 1769 3331 18683
imp 1046 18325
all 18685
all 18686
imp 18687 89
all 18688
imp 18689 89
imp 18690 89
all 18691
imp 18692 89
imp 16877 17930
imp 18694 16882
imp 18695 89
imp 18696 89
imp 17241 18697
imp 18698 89
imp 18699 89
all 18700
imp 18701 89
imp 355 18702
imp 15671 18703
all 18704
all 18705
imp 18706 89
all 18707
imp 18708 89
imp 18709 89
all 18710
imp 18711 89
* 593 720
s 18713
= 7 18714
imp 18715 89
all 18716
imp 18717 89
* 1 18714
+ 18719 5
= 753 18720
imp 18721 89
all 18722
imp 18723 89
imp 18724 89
imp 18718 18725
imp 18726 89
imp 18727 17435
imp 18728 89
imp 18729 89
all 18730
imp 18731 89
imp 18732 89
all 18733
= 695 313
imp 18735 89
all 18736
imp 18737 89
imp 1798 89
all 18739
imp 18740 89
imp 1890 18741
spec 18742 17 3331
spec 107 183 3331
mp 18738 18743 18744
imp 16900 17951
imp 18746 16904
imp 18747 89
imp 18748 89
imp 16149 18749
imp 18750 89
imp 18751 89
all 18752
imp 18753 89
imp 355 18754
imp 15662 18755
all 18756
all 18757
imp 18758 89
all 18759
imp 18760 89
imp 18761 89
all 18762
imp 18763 89
imp 558 355
imp 1617 18765
all 18766
all 18767
imp 18768 89
imp 1635 18769
imp 18770 89
imp 18771 89
all 18772
imp 18773 89
imp 18774 89
all 18775
imp 3387 730
all 18777
all 18778
imp 18779 89
imp 3406 18780
imp 18781 89
imp 18782 89
all 18783
imp 18784 89
imp 18785 89
all 18786
imp 18787 89
imp 713 15575
all 18789
all 18790
imp 18791 89
imp 709 18792
imp 18793 89
imp 18794 89
all 18795
imp 18796 89
imp 18797 89
all 18798
imp 18799 89
all 18800
= 809 722
imp 18802 89
all 18803
imp 18804 89
imp 18805 89
imp 719 18806
imp 18807 89
imp 18808 355
imp 713 18809
all 18810
all 18811
imp 18812 89
imp 709 18813
imp 18814 89
imp 18815 89
all 18816
imp 18817 89
imp 18818 89
all 18819
imp 18820 89
all 18821
all 18822
spec 745 17 3331
spec 18823 5 18824
spec 18801 127 18825
spec 18788 1 18826
imp 16923 17971
imp 18828 16927
imp 18829 89
imp 18830 89
imp 17757 18831
imp 18832 89
imp 18833 89
all 18834
imp 18835 89
imp 355 18836
imp 15693 18837
all 18838
all 18839
imp 18840 89
all 18841
imp 18842 89
imp 18843 89
all 18844
imp 18845 89
= 1 900
= 5 2926
imp 18847 18848
imp 18847 89
imp 18850 119
imp 18851 89
imp 18849 18852
imp 18853 89
imp 18854 89
imp 17848 18855
imp 18856 89
imp 18857 89
all 18858
imp 18859 89
imp 355 18860
imp 15728 18861
all 18862
all 18863
imp 18864 89
all 18865
imp 18866 89
imp 18867 89
all 18868
imp 18869 89
imp 15681 18836
imp 15693 18871
all 18872
all 18873
imp 18874 89
all 18875
imp 18876 89
spec 18868 5 3331
spec 18875 1 3331
* 591 3006
s 18880
= 7 18881
imp 18882 89
all 18883
imp 18884 89
* 1 18881
+ 18886 5
= 4294 18887
imp 18888 89
all 18889
imp 18890 89
imp 18891 89
imp 18885 18892
imp 18893 89
imp 18894 18831
imp 18895 89
imp 18896 89
all 18897
imp 18898 89
imp 1750 18899
imp 4632 18900
imp 762 18860
imp 2925 18902
all 18903
spec 18904 5 3331
spec 18901 1 18905
mp 1617 18906 3331
imp 762 2116
imp 2925 18908
all 18909
all 18910
imp 1913 558
imp 3931 18912
all 18913
all 18914
imp 654 1750
imp 4632 18916
imp 18915 18917
imp 15614 729
imp 4718 18919
all 18920
all 18921
imp 2116 762
imp 2925 18923
imp 18922 18924
all 18925
imp 15772 762
imp 541 18927
all 18928
all 18929
imp 558 1913
imp 770 18931
imp 18930 18932
all 18933
all 18934
imp 15794 15505
imp 541 18936
all 18937
all 18938
imp 4237 15614
imp 770 18940
imp 18939 18941
all 18942
all 18943
all 18944
imp 15817 558
imp 541 18946
all 18947
all 18948
imp 777 15772
imp 770 18950
imp 18949 18951
all 18952
all 18953
all 18954
all 18955
= 4338 755
imp 18957 89
all 18958
imp 18959 89
imp 18960 89
imp 752 18961
imp 18962 89
imp 18963 558
imp 541 18964
all 18965
all 18966
= 3006 551
imp 18968 89
all 18969
imp 18970 89
imp 18971 89
imp 548 18972
imp 18973 89
imp 777 18974
imp 770 18975
imp 18967 18976
all 18977
all 18978
all 18979
all 18980
all 18981
spec 786 542 3331
spec 18982 394 18983
spec 18956 127 18984
spec 18945 17 18985
spec 18935 549 18986
spec 18926 5 18987
spec 18918 1 18988
mp 18911 18989 3331
mp 1617 18990 3331
mp 355 18991 3331
mp 558 18907 18992
intro 18993
mp 1617 18994 16299
mp 18754 3331 18995
intro 18996
imp 16923 17964
imp 16925 1324
imp 18999 89
imp 18998 19000
imp 19001 89
imp 19002 89
imp 15817 19003
imp 19004 89
imp 19005 89
all 19006
imp 19007 89
* 5352 3006
s 19009
= 7 19010
imp 19011 89
all 19012
imp 19013 89
* 1 19010
+ 19015 5
= 4294 19016
imp 19017 89
all 19018
imp 19019 89
imp 19020 89
imp 19014 19021
imp 19022 89
imp 19023 18831
imp 19024 89
imp 19025 89
all 19026
imp 19027 89
* 2946 127
s 19029
= 7 19030
imp 19031 89
all 19032
imp 19033 89
* 1 19030
+ 19035 5
= 142 19036
imp 19037 89
all 19038
imp 19039 89
imp 19040 89
imp 19034 19041
imp 19042 89
= 3454 19030
imp 19044 89
all 19045
imp 19046 89
+ 19035 394
= 142 19048
imp 19049 89
all 19050
imp 19051 89
imp 19052 89
imp 19047 19053
imp 19054 89
* 3935 142
s 19056
= 5009 19057
imp 19058 89
all 19059
imp 19060 89
* 1 19057
+ 19062 542
= 394 19063
imp 19064 89
all 19065
imp 19066 89
imp 19067 89
imp 19061 19068
imp 19069 89
= 7 19057
imp 19071 89
all 19072
imp 19073 89
+ 19062 5
= 394 19075
imp 19076 89
all 19077
imp 19078 89
imp 19079 89
imp 19074 19080
imp 19081 89
imp 19082 6485
imp 19070 19083
* 5352 394
s 19085
= 184 19086
imp 19087 89
all 19088
imp 19089 89
* 1 19086
+ 19091 17
= 542 19092
imp 19093 89
all 19094
imp 19095 89
imp 19096 89
imp 19090 19097
imp 19098 89
= 7 19086
imp 19100 89
all 19101
imp 19102 89
+ 19091 5
= 542 19104
imp 19105 89
all 19106
imp 19107 89
imp 19108 89
imp 19103 19109
imp 19110 89
imp 19111 119
imp 19099 19112
all 19113
spec 16032 549 16053
spec 19114 142 19115
spec 19084 1 19116
mp 19055 19117 3331
subst 2136 5 549 3331 3331
mp 19043 19118 19119
subst 19028 142 1 19120 3331
subst 19008 549 5 16477 19121
mp 18754 3331 19122
intro 19123
mp 16075 18997 19124
intro 19125
dne 19126
intro 19127
intro 19128
gen 19129
gen 19130
mp 18758 18879 19131
intro 19132
mp 18877 18878 19133
intro 19134
intro 19135
mp 18768 3331 3331
intro 19137
intro 19138
mp 18770 3331 19139
intro 19140
dne 19141
mp 18768 19136 19142
intro 19143
mp 1635 3331 3331
intro 19145
intro 19146
mp 18770 3331 19147
intro 19148
dne 19149
mp 1635 19144 19150
intro 19151
mp 18771 19152 3331
mp 18870 3331 19153
intro 19154
gen 19155
mp 18773 3331 19156
intro 19157
dne 19158
mp 18846 3331 19159
intro 19160
gen 19161
mp 18776 18827 19162
intro 19163
dne 19164
mp 18764 3331 19165
intro 19166
gen 19167
mp 18734 18745 19168
intro 19169
dne 19170
mp 18712 3331 19171
intro 19172
gen 19173
mp 1804 3331 19174
intro 19175
dne 19176
mp 18693 3331 19177
intro 19178
gen 19179
mp 1807 18684 19180
intro 19181
dne 19182
intro 19183
intro 19184
gen 19185
mp 18595 18675 19186
gen 19187
gen 19188
gen 19189
gen 19190
mp 1814 18581 19191
intro 19192
spec 1717 1 3331
mp 1696 19194 3331
mp 1705 19195 3331
imp 453 89
imp 1696 19197
imp 19198 89
imp 19199 89
imp 446 19200
imp 19201 89
imp 19202 89
all 19203
imp 19204 89
spec 19203 1 3331
spec 1721 5 11580
mp 298 19207 3331
spec 4150 5 4151
spec 4158 5 4163
mp 4156 19210 10877
mp 2483 19211 3331
mp 255 19209 19212
mp 6464 19213 6497
intro 19214
mp 1719 19208 19215
mp 206 19216 10936
intro 19217
mp 4149 10935 19218
mp 259 10933 19219
mp 3689 19220 10945
mp 1696 3331 19221
spec 225 1 3331
spec 224 5 19223
spec 1582 1 3331
spec 1581 5 19225
mp 298 19226 3331
mp 1719 19227 19215
mp 219 19224 19228
mp 1706 19229 3331
mp 409 19222 19230
intro 19231
mp 1726 9229 19232
intro 19233
mp 1729 19206 19234
intro 19235
intro 19236
mp 1706 3331 3331
intro 19238
intro 19239
mp 1708 3331 19240
intro 19241
dne 19242
mp 1706 19237 19243
intro 19244
mp 1697 3331 3331
intro 19246
intro 19247
mp 1708 3331 19248
intro 19249
dne 19250
mp 1697 19245 19251
intro 19252
mp 1709 3331 3331
intro 19254
intro 19255
mp 1711 3331 19256
intro 19257
dne 19258
mp 1709 19253 19259
intro 19260
mp 1711 3331 9231
intro 19262
dne 19263
mp 298 19261 19264
intro 19265
mp 1712 19266 3331
mp 19205 3331 19267
intro 19268
gen 19269
mp 1714 19196 19270
intro 19271
dne 19272
intro 19273
intro 19274
gen 19275
mp 1735 19193 19276
intro 19277
spec 1588 1 3331
subst 298 5 0 3331 3331
mp 1587 19279 19280
mp 206 3331 19281
intro 19282
intro 19283
intro 19284
gen 19285
gen 19286
mp 1723 19278 19287
intro 19288
imp 1125 89
imp 19290 89
imp 1697 19291
imp 19292 89
imp 19293 89
imp 446 19294
imp 19295 89
imp 19296 89
all 19297
imp 19298 89
spec 19297 1 3331
mp 1706 19246 3331
intro 19301
mp 1709 9229 19302
intro 19303
mp 1712 19300 19304
intro 19305
mp 19299 3331 19306
intro 19307
dne 19308
intro 19309
intro 19310
gen 19311
mp 1701 6153 19312
intro 19313
mp 1704 3331 19314
intro 19315
dne 19316
intro 19317
intro 19318
gen 19319
mp 1718 19289 19320
intro 19321
imp 874 1262
all 19323
imp 3124 89
all 19325
imp 6209 89
spec 1088 394 3331
spec 19327 5 19328
imp 3136 7360
all 19330
imp 398 3790
all 19332
imp 1682 879
imp 298 19334
all 19335
imp 1684 19336
spec 1151 127 3331
spec 19337 549 19338
= 14637 2977
imp 19340 89
all 19341
imp 19342 89
imp 19343 89
all 19344
imp 19345 89
+ 7088 69
= 19347 1602
imp 19348 89
all 19349
imp 19350 89
imp 19351 89
all 19352
imp 19353 89
imp 19354 1684
spec 1612 1 3331
spec 1611 127 19356
spec 19355 549 19357
subst 3970 5 268 8237 3331
mp 19346 19358 19359
mp 19333 19339 19360
intro 19361
= 592 2948
imp 19363 89
all 19364
imp 19365 89
+ 2953 142
= 17 19367
imp 19368 89
all 19369
imp 19370 89
imp 19371 89
imp 19366 19372
imp 19373 89
imp 19374 89
imp 2945 19375
imp 19376 89
imp 19377 89
imp 804 19378
imp 19379 89
imp 19380 89
all 19381
imp 19382 89
imp 19383 89
all 19384
imp 19385 89
= 7090 2948
imp 19387 89
all 19388
imp 19389 89
+ 2953 7088
= 17 19391
imp 19392 89
all 19393
imp 19394 89
imp 19395 89
imp 19390 19396
imp 19397 89
imp 19398 89
imp 2945 19399
imp 19400 89
imp 19401 89
imp 804 19402
imp 19403 89
imp 19404 89
all 19405
imp 19406 89
imp 19407 89
all 19408
imp 19409 89
= 7486 3937
imp 19411 89
all 19412
imp 19413 89
+ 3942 7484
= 17 19415
imp 19416 89
all 19417
imp 19418 89
imp 19419 89
imp 19414 19420
imp 19421 89
imp 19422 89
imp 3934 19423
imp 19424 89
imp 19425 89
imp 804 19426
imp 19427 89
imp 19428 89
all 19429
imp 19430 89
imp 19431 89
all 19432
imp 19433 89
imp 3962 7511
imp 19434 19435
imp 6268 5368
imp 19437 89
imp 19438 89
imp 804 19439
imp 19440 89
imp 19441 89
all 19442
imp 19443 89
imp 19444 89
all 19445
imp 19446 89
imp 6292 119
imp 19447 19448
all 19449
imp 6009 1485
imp 19451 89
imp 19452 89
imp 804 19453
imp 19454 89
imp 19455 89
all 19456
imp 19457 89
imp 19458 89
all 19459
imp 19460 89
imp 6020 119
imp 19461 19462
all 19463
all 19464
spec 1501 542 3331
spec 19465 394 19466
spec 19450 268 19467
spec 19436 5 19468
imp 541 916
all 19470
all 19471
imp 19472 7557
imp 19473 89
imp 19474 89
imp 804 19475
imp 19476 89
imp 19477 89
all 19478
imp 19479 89
imp 19480 89
all 19481
imp 19482 89
imp 1617 916
all 19484
all 19485
imp 19486 1636
imp 19487 89
imp 19488 89
imp 804 19489
imp 19490 89
imp 19491 89
all 19492
imp 19493 89
imp 19494 89
all 19495
imp 19496 89
+ 809 720
= 184 19498
imp 19499 89
all 19500
imp 19501 89
imp 19502 916
all 19503
all 19504
s 1533
* 19506 5
s 19507
= 7131 19508
imp 19509 89
all 19510
imp 19511 89
* 1 19508
+ 19513 7129
= 17 19514
imp 19515 89
all 19516
imp 19517 89
imp 19518 89
imp 19512 19519
imp 19520 89
imp 19521 89
imp 19505 19522
imp 19523 89
imp 19524 89
imp 804 19525
imp 19526 89
imp 19527 89
all 19528
imp 19529 89
imp 19530 89
all 19531
imp 19532 89
imp 19497 19533
imp 7125 3022
all 19535
all 19536
= 7612 7135
imp 19538 89
all 19539
imp 19540 89
+ 7140 7610
= 17 19542
imp 19543 89
all 19544
imp 19545 89
imp 19546 89
imp 19541 19547
imp 19548 89
imp 19549 89
imp 19537 19550
imp 19551 89
imp 19552 89
imp 804 19553
imp 19554 89
imp 19555 89
all 19556
imp 19557 89
imp 19558 89
all 19559
imp 19560 89
imp 3036 19561
all 19562
= 5009 3393
imp 19564 89
all 19565
imp 19566 89
+ 3398 542
= 17 19568
imp 19569 89
all 19570
imp 19571 89
imp 19572 89
imp 19567 19573
imp 19574 89
imp 19575 89
imp 3390 19576
imp 19577 89
imp 19578 89
imp 804 19579
imp 19580 89
imp 19581 89
all 19582
imp 19583 89
imp 19584 89
all 19585
imp 19586 89
imp 7609 7188
imp 19588 89
imp 19589 89
imp 804 19590
imp 19591 89
imp 19592 89
all 19593
imp 19594 89
imp 19595 89
all 19596
imp 19597 89
imp 6387 19598
all 19599
all 19600
imp 3444 19601
imp 1537 4354
all 19603
all 19604
imp 19605 1561
imp 19606 89
imp 19607 89
imp 804 19608
imp 19609 89
imp 19610 89
all 19611
imp 19612 89
imp 19613 89
all 19614
imp 19615 89
imp 6249 19616
all 19617
all 19618
imp 3036 19619
all 19620
spec 1578 542 3331
spec 19621 142 19622
spec 19602 127 19623
mp 19587 19624 3331
spec 19563 17 19625
spec 19534 1 19626
mp 3124 19627 3331
subst 19483 148 394 3331 19628
mp 19410 19469 19629
mp 19386 19630 3331
mp 1162 19362 19631
mp 19331 3331 19632
intro 19633
gen 19634
mp 19326 19329 19635
intro 19636
dne 19637
intro 19638
mp 2640 3331 3331
intro 19640
intro 19641
mp 3916 3331 19642
intro 19643
dne 19644
mp 2640 19639 19645
intro 19646
mp 3915 3331 3331
intro 19648
intro 19649
mp 3916 3331 19650
intro 19651
dne 19652
mp 3915 19647 19653
intro 19654
mp 3917 19655 3331
mp 19324 3331 19656
intro 19657
gen 19658
mp 3919 3331 19659
intro 19660
dne 19661
mp 3885 3331 19662
intro 19663
gen 19664
mp 404 3331 19665
intro 19666
dne 19667
intro 19668
intro 19669
intro 19670
gen 19671
gen 19672
gen 19673
gen 19674
gen 19675
mp 1692 19322 19676
intro 19677
spec 1598 1 3331
+ 51 69
= 19680 8942
imp 19681 89
all 19682
imp 19683 89
imp 19684 89
all 19685
imp 19686 89
spec 1189 51 8950
+ 8102 69
= 19689 8942
imp 19690 89
all 19691
imp 19692 89
imp 19693 89
all 19694
imp 19695 89
+ 8102 70
= 19680 19697
imp 19698 89
all 19699
imp 19700 89
imp 19701 89
all 19702
imp 19703 89
+ 51 163
+ 8168 268
= 19705 19706
imp 19707 89
all 19708
imp 19709 89
imp 19710 89
all 19711
imp 19712 89
+ 8168 163
= 19714 2279
imp 19715 89
all 19716
imp 19717 89
imp 19718 89
all 19719
imp 19720 89
= 19705 2279
imp 19722 89
all 19723
imp 19724 89
imp 19725 89
all 19726
imp 19727 89
imp 19721 19728
imp 19713 19729
= 13437 1237
imp 19731 89
all 19732
imp 19733 89
imp 19734 89
all 19735
imp 19736 89
= 13437 1228
imp 19738 89
all 19739
imp 19740 89
imp 19741 89
all 19742
imp 19743 89
imp 1235 19744
imp 19737 19745
all 19746
spec 1222 51 9010
spec 19747 2291 19748
spec 19730 0 19749
= 19689 1602
imp 19751 89
all 19752
imp 19753 89
imp 19754 89
all 19755
imp 19756 89
= 1176 19706
imp 19758 89
all 19759
imp 19760 89
imp 19761 89
all 19762
imp 19763 89
imp 19721 19764
spec 1246 2291 9023
spec 19765 51 19766
+ 8102 163
+ 51 268
= 19768 19769
imp 19770 89
all 19771
imp 19772 89
imp 19773 89
all 19774
imp 19775 89
+ 8168 1225
= 19777 1228
imp 19778 89
all 19779
imp 19780 89
imp 19781 89
all 19782
imp 19783 89
imp 19784 19721
imp 9244 19785
imp 1211 1235
imp 2851 19787
all 19788
spec 1256 5 9046
spec 19789 2291 19790
spec 19786 51 19791
mp 298 19792 3331
mp 19776 19793 3331
mp 19757 19767 19794
mp 19704 19750 19795
= 59 1600
imp 19797 89
all 19798
imp 19799 89
spec 1259 2291 9066
spec 7970 127 7972
mp 446 19802 3331
mp 19800 19801 19803
mp 19696 19796 19804
mp 19687 19688 19805
mp 1597 19679 19806
intro 19807
intro 19808
gen 19809
intro 19810
gen 19811
gen 19812
gen 19813
mp 1613 19678 19814
intro 19815
spec 1592 1 3331
spec 1591 51 19817
mp 1597 19818 3331
mp 97 19819 7986
intro 19820
gen 19821
mp 1599 19816 19822
intro 19823
imp 294 1324
imp 136 19825
spec 229 5 3331
spec 19826 1 19827
imp 207 136
imp 1165 19829
spec 1582 5 3331
spec 19830 1 19831
mp 1188 19832 3331
mp 207 19833 3331
mp 123 19828 19834
mp 1719 19227 3331
mp 219 19835 19836
mp 119 3331 19837
intro 19838
subst 119 0 5 6497 3331
intro 19840
= 48 17
imp 19842 89
all 19843
imp 19844 89
spec 1588 5 3331
subst 446 1 0 3331 3331
mp 19845 19846 19847
mp 1124 19841 19848
subst 1698 1 5 19849 3726
mp 119 3331 19850
intro 19851
mp 207 19839 19852
intro 19853
dne 19854
mp 119 3331 19855
intro 19856
subst 1324 0 1 3727 3331
intro 19858
mp 206 19859 19281
mp 119 3331 19860
intro 19861
mp 1719 19857 19862
intro 19863
dne 19864
intro 19865
intro 19866
gen 19867
gen 19868
mp 1593 19824 19869
intro 19870
spec 49 1 3331
* 0 5
= 1 19873
refl 48
law 19875
subst 19874 48 5 3331 19876
subst 1324 48 0 19872 19877
mp 1124 3331 19878
intro 19879
gen 19880
mp 1586 3331 19881
intro 19882
dne 19883
intro 19884
gen 19885
mp 1589 19871 19886
intro 19887
all 12962
imp 19889 89
= 128 163
imp 19891 89
all 19892
imp 19893 89
= 143 161
imp 19895 89
all 19896
imp 19897 89
= 162 5
imp 19899 89
all 19900
imp 19901 89
imp 19902 665
imp 19898 19903
spec 4092 70 4093
spec 19904 5 19905
= 143 1225
imp 19907 89
all 19908
imp 19909 89
imp 259 19910
spec 289 17 3331
spec 19911 1 19912
mp 259 19913 10939
mp 19894 19906 19914
imp 7000 19902
spec 125 70 3331
spec 19916 5 19917
mp 1185 19918 3331
mp 19890 19915 19919
intro 19920
mul0 17
law 19922
= 163 268
subst 19924 1 0 3331 6860
subst 7000 14504 0 19923 19925
subst 6858 70 5 3331 6860
subst 1324 70 0 19926 19927
mp 1124 3331 19928
intro 19929
mp 207 19921 19930
mp 132 3331 19931
intro 19932
gen 19933
mp 1187 3331 19934
intro 19935
dne 19936
intro 19937
intro 19938
gen 19939
gen 19940
mp 1583 19888 19941
intro 19942
imp 1046 1518
all 19944
all 19945
imp 19946 1419
imp 19947 89
imp 19948 89
imp 804 19949
imp 19950 89
imp 19951 89
all 19952
imp 19953 89
imp 19954 89
all 19955
imp 19956 89
+ 720 1042
= 184 19958
imp 19959 89
all 19960
imp 19961 89
imp 19962 1518
all 19963
all 19964
+ 542 591
s 19966
* 19967 5
s 19968
= 1543 19969
imp 19970 89
all 19971
imp 19972 89
* 1 19969
+ 19974 1541
= 17 19975
imp 19976 89
all 19977
imp 19978 89
imp 19979 89
imp 19973 19980
imp 19981 89
imp 19982 89
imp 19965 19983
imp 19984 89
imp 19985 89
imp 804 19986
imp 19987 89
imp 19988 89
all 19989
imp 19990 89
imp 19991 89
all 19992
imp 19993 89
imp 19957 19994
all 19995
imp 1574 19996
all 19997
imp 978 1446
all 19999
all 20000
imp 20001 1392
imp 20002 89
imp 20003 89
imp 804 20004
imp 20005 89
imp 20006 89
all 20007
imp 20008 89
imp 20009 89
all 20010
imp 20011 89
+ 549 0
= 184 20013
imp 20014 89
all 20015
imp 20016 89
imp 20017 1446
all 20018
all 20019
+ 394 0
s 20021
* 20022 5
s 20023
= 13757 20024
imp 20025 89
all 20026
imp 20027 89
* 1 20024
+ 20029 1308
= 17 20030
imp 20031 89
all 20032
imp 20033 89
imp 20034 89
imp 20028 20035
imp 20036 89
imp 20037 89
imp 20020 20038
imp 20039 89
imp 20040 89
imp 804 20041
imp 20042 89
imp 20043 89
all 20044
imp 20045 89
imp 20046 89
all 20047
imp 20048 89
imp 20012 20049
all 20050
ind 1574
+ 720 0
= 184 20053
imp 20054 89
all 20055
imp 20056 89
imp 20057 1518
all 20058
all 20059
+ 542 0
s 20061
* 20062 5
s 20063
= 695 20064
imp 20065 89
all 20066
imp 20067 89
* 1 20064
+ 20069 127
= 17 20070
imp 20071 89
all 20072
imp 20073 89
imp 20074 89
imp 20068 20075
imp 20076 89
imp 20077 89
imp 20060 20078
imp 20079 89
imp 20080 89
imp 804 20081
imp 20082 89
imp 20083 89
all 20084
imp 20085 89
imp 20086 89
all 20087
imp 20088 89
imp 978 1518
all 20090
all 20091
imp 20092 1392
imp 20093 89
imp 20094 89
imp 804 20095
imp 20096 89
imp 20097 89
all 20098
imp 20099 89
imp 20100 89
all 20101
imp 20102 89
imp 20103 879
spec 1405 127 3331
spec 20104 1 20105
mp 20012 20106 3331
subst 1698 1 51 20107 3726
subst 8590 51 1 20108 10348
subst 10346 59 5 20109 10351
imp 541 1518
all 20111
all 20112
= 3454 7054
imp 20114 89
all 20115
imp 20116 89
+ 7059 394
= 17 20118
imp 20119 89
all 20120
imp 20121 89
imp 20122 89
imp 20117 20123
imp 20124 89
imp 20125 89
imp 20113 20126
imp 20127 89
imp 20128 89
imp 804 20129
imp 20130 89
imp 20131 89
all 20132
imp 20133 89
imp 20134 89
all 20135
imp 20136 89
= 1 9795
add0 17
law 20139
refl 9805
law 20141
subst 20138 9805 17 20140 20142
subst 20137 17 9805 20143 3331
subst 20089 5 59 20110 20144
intro 20145
gen 20146
mp 20051 20052 20147
= 5 8332
imp 20149 89
imp 859 20150
imp 20151 89
imp 20152 89
all 20153
imp 15671 829
all 20155
all 20156
s 593
* 20158 5
s 20159
= 695 20160
imp 20161 89
all 20162
imp 20163 89
* 1 20160
+ 20165 127
= 17 20166
imp 20167 89
all 20168
imp 20169 89
imp 20170 89
imp 20164 20171
imp 20172 89
imp 20173 89
imp 20157 20174
imp 20175 89
imp 20176 89
imp 804 20177
imp 20178 89
imp 20179 89
all 20180
imp 20181 89
imp 20182 89
all 20183
imp 20184 89
imp 1617 2942
all 20186
all 20187
imp 20188 1636
imp 20189 89
imp 20190 89
imp 804 20191
imp 20192 89
imp 20193 89
all 20194
imp 20195 89
imp 20196 89
all 20197
imp 20198 89
= 5 10033
imp 20200 89
imp 20199 20201
imp 20202 89
imp 20203 89
all 20204
imp 20205 89
imp 20185 20206
imp 1046 2942
all 20208
all 20209
imp 20210 1419
imp 20211 89
imp 20212 89
imp 804 20213
imp 20214 89
imp 20215 89
all 20216
imp 20217 89
imp 20218 89
all 20219
imp 20220 89
* 1 549
= 5 20222
imp 20223 89
imp 930 20224
imp 20225 89
imp 20226 89
all 20227
imp 20228 89
imp 20221 20229
all 20230
spec 1471 142 3331
spec 20231 5 20232
spec 20207 1 20233
mp 19957 20234 3331
+ 753 3391
= 184 20236
imp 20237 89
all 20238
imp 20239 89
imp 20240 829
all 20241
all 20242
+ 549 593
s 20244
* 20245 5
s 20246
= 6964 20247
imp 20248 89
all 20249
imp 20250 89
* 1 20247
+ 20252 6962
= 17 20253
imp 20254 89
all 20255
imp 20256 89
imp 20257 89
imp 20251 20258
imp 20259 89
imp 20260 89
imp 20243 20261
imp 20262 89
imp 20263 89
imp 804 20264
imp 20265 89
imp 20266 89
all 20267
imp 20268 89
imp 20269 89
all 20270
imp 20271 89
+ 809 2946
= 184 20273
imp 20274 89
all 20275
imp 20276 89
imp 20277 2942
all 20278
all 20279
s 19958
* 20281 5
s 20282
= 695 20283
imp 20284 89
all 20285
imp 20286 89
* 1 20283
+ 20288 127
= 17 20289
imp 20290 89
all 20291
imp 20292 89
imp 20293 89
imp 20287 20294
imp 20295 89
imp 20296 89
imp 20280 20297
imp 20298 89
imp 20299 89
imp 804 20300
imp 20301 89
imp 20302 89
all 20303
imp 20304 89
imp 20305 89
all 20306
imp 20307 89
* 268 394
* 1225 542
= 20310 1
* 127 8332
* 142 1361
= 20313 1227
subst 1125 5 8332 3331 6496
refl 20312
law 20316
subst 20314 8332 5 20315 20317
* 1 1050
= 1 20313
= 20313 1
* 1461 394
spec 8454 394 8456
= 20310 10033
refl 20309
law 20325
subst 20324 268 1461 8461 20326
= 1 20310
spec 8467 394 8468
subst 20328 20309 20312 20329 20326
subst 20321 20309 20322 20327 20330
subst 20321 20322 20319 20323 20331
subst 20320 20312 20319 20332 20317
subst 20311 20322 20319 20323 20327
subst 20311 20319 20312 20333 20334
subst 20311 20312 163 20318 20335
imp 541 2942
all 20337
all 20338
* 7484 753
s 20340
+ 20341 1
= 20342 7054
imp 20343 89
all 20344
imp 20345 89
+ 7059 20340
= 17 20347
imp 20348 89
all 20349
imp 20350 89
imp 20351 89
imp 20346 20352
imp 20353 89
imp 20354 89
imp 20339 20355
imp 20356 89
imp 20357 89
imp 804 20358
imp 20359 89
imp 20360 89
all 20361
imp 20362 89
imp 20363 89
all 20364
imp 20365 89
s 148
+ 142 183
+ 394 127
s 20369
= 20370 1
+ 51 2658
+ 394 313
= 1 20373
= 20373 1
+ 51 17
+ 142 20376
+ 394 12391
= 20378 1
+ 51 148
+ 51 20369
= 20381 246
spec 6555 17 6556
refl 20380
law 20384
subst 20382 148 2658 20383 20385
+ 394 246
+ 51 4081
= 20387 20388
+ 542 8
+ 5 6683
= 20390 20391
all 20392
spec 34 142 3331
spec 20393 51 20394
spec 20389 17 20395
subst 20379 20380 20372 20386 20396
= 20373 4081
= 313 1
+ 17 51
= 128 9459
spec 15 17 3331
spec 20401 51 20402
= 1 12420
= 12420 1
s 9805
= 12425 208
refl 20406
law 20408
subst 20407 9805 17 20140 20409
addS 17 0
law 20411
subst 20405 20406 183 20410 20412
refl 20400
law 20414
subst 20404 20400 183 20413 20415
subst 20399 20400 20376 20403 20416
refl 20368
law 20418
subst 20398 183 20376 20417 20419
subst 20375 20377 20372 20397 20420
subst 20374 20368 20372 20421 20419
+ 2658 51
+ 9955 51
= 20424 1
+ 17 12393
+ 127 246
+ 51 128
= 20427 20428
spec 10008 51 10009
spec 20429 142 20430
+ 17 12422
+ 394 51
+ 127 20433
= 20434 128
spec 6555 51 6556
refl 20432
law 20437
subst 20435 12422 12393 20436 20438
spec 10094 51 10095
subst 20425 20432 20426 20439 20440
subst 20425 20426 20372 20431 20441
s 2658
= 1 20424
+ 2658 0
s 20445
+ 9955 0
s 20447
= 20448 208
add0 2658
law 20450
refl 20446
law 20452
subst 20449 20445 2658 20451 20453
addS 2658 0
law 20455
subst 20425 20446 20443 20454 20456
refl 20423
law 20458
subst 20444 20423 20443 20457 20459
= 20370 208
refl 20367
law 20462
subst 20461 148 2658 20383 20463
subst 20371 20443 20423 20460 20464
subst 20371 20423 20372 20442 20465
subst 20371 20372 20368 20422 20466
+ 753 549
= 184 20468
imp 20469 89
all 20470
imp 20471 89
imp 20472 829
all 20473
all 20474
+ 549 394
s 20476
* 20477 5
s 20478
= 7090 20479
imp 20480 89
all 20481
imp 20482 89
* 1 20479
+ 20484 7088
= 17 20485
imp 20486 89
all 20487
imp 20488 89
imp 20489 89
imp 20483 20490
imp 20491 89
imp 20492 89
imp 20475 20493
imp 20494 89
imp 20495 89
imp 804 20496
imp 20497 89
imp 20498 89
all 20499
imp 20500 89
imp 20501 89
all 20502
imp 20503 89
imp 19502 2942
all 20505
all 20506
= 695 19508
imp 20508 89
all 20509
imp 20510 89
+ 19513 127
= 17 20512
imp 20513 89
all 20514
imp 20515 89
imp 20516 89
imp 20511 20517
imp 20518 89
imp 20519 89
imp 20507 20520
imp 20521 89
imp 20522 89
imp 804 20523
imp 20524 89
imp 20525 89
all 20526
imp 20527 89
imp 20528 89
all 20529
imp 20530 89
s 19498
= 184 20532
imp 20533 89
all 20534
imp 20535 89
imp 20536 2942
all 20537
all 20538
* 127 753
s 20540
+ 20541 1
s 19506
* 20543 5
s 20544
= 20542 20545
imp 20546 89
all 20547
imp 20548 89
* 1 20545
+ 20550 20540
= 17 20551
imp 20552 89
all 20553
imp 20554 89
imp 20555 89
imp 20549 20556
imp 20557 89
imp 20558 89
imp 20539 20559
imp 20560 89
imp 20561 89
imp 804 20562
imp 20563 89
imp 20564 89
all 20565
imp 20566 89
imp 20567 89
all 20568
imp 20569 89
imp 20531 20570
imp 1046 916
all 20572
all 20573
* 127 809
s 20575
+ 20576 1
= 20577 1055
imp 20578 89
all 20579
imp 20580 89
+ 1060 20575
= 17 20582
imp 20583 89
all 20584
imp 20585 89
imp 20586 89
imp 20581 20587
imp 20588 89
imp 20589 89
imp 20574 20590
imp 20591 89
imp 20592 89
imp 804 20593
imp 20594 89
imp 20595 89
all 20596
imp 20597 89
imp 20598 89
all 20599
imp 20600 89
imp 4031 20601
all 20602
spec 1083 394 3331
spec 20603 148 20604
spec 20571 268 20605
imp 20507 19522
imp 20607 89
imp 20608 89
imp 804 20609
imp 20610 89
imp 20611 89
all 20612
imp 20613 89
imp 20614 89
all 20615
imp 20616 89
imp 20199 20617
spec 20618 1 3331
mp 859 20619 3331
mp 20504 20606 20620
subst 20366 20367 20368 20467 20621
subst 20308 20309 163 20336 20622
intro 20623
mp 20149 3331 3331
intro 20625
intro 20626
mp 20151 3331 20627
intro 20628
dne 20629
mp 20149 20624 20630
intro 20631
mp 859 3331 3331
intro 20633
intro 20634
mp 20151 3331 20635
intro 20636
dne 20637
mp 859 20632 20638
intro 20639
mp 20152 20640 3331
mp 20272 3331 20641
intro 20642
gen 20643
mp 20154 20235 20644
intro 20645
dne 20646
intro 20647
gen 20648
intro 20649
gen 20650
mp 19998 20148 20651
intro 20652
gen 20653
gen 20654
gen 20655
mp 1579 19943 20656
intro 20657
imp 15671 1446
all 20659
all 20660
= 592 20160
imp 20662 89
all 20663
imp 20664 89
+ 20165 142
= 17 20666
imp 20667 89
all 20668
imp 20669 89
imp 20670 89
imp 20665 20671
imp 20672 89
imp 20673 89
imp 20661 20674
imp 20675 89
imp 20676 89
imp 804 20677
imp 20678 89
imp 20679 89
all 20680
imp 20681 89
imp 20682 89
all 20683
imp 20684 89
imp 20661 20174
imp 20686 89
imp 20687 89
imp 804 20688
imp 20689 89
imp 20690 89
all 20691
imp 20692 89
imp 20693 89
all 20694
imp 20695 89
imp 20696 119
imp 20685 20697
all 20698
all 20699
imp 1500 20700
all 20701
= 592 791
imp 20703 89
all 20704
imp 20705 89
+ 796 142
= 17 20707
imp 20708 89
all 20709
imp 20710 89
imp 20711 89
imp 20706 20712
imp 20713 89
imp 20714 89
imp 13451 20715
imp 20716 89
imp 20717 89
imp 804 20718
imp 20719 89
imp 20720 89
all 20721
imp 20722 89
imp 20723 89
all 20724
imp 20725 89
imp 13462 119
imp 20726 20727
all 20728
all 20729
ind 1500
imp 20012 879
spec 1405 17 3331
spec 20732 1 20733
mp 13462 20734 3331
subst 1698 1 51 20735 3726
spec 20732 5 20733
mp 20726 20737 3331
subst 1324 51 1 20736 20738
intro 20739
intro 20740
gen 20741
gen 20742
mp 20730 20731 20743
= 17 8358
imp 20745 89
imp 1647 20746
imp 20747 89
imp 20748 89
all 20749
imp 15662 1518
all 20751
all 20752
s 1042
* 20754 5
s 20755
= 695 20756
imp 20757 89
all 20758
imp 20759 89
* 1 20756
+ 20761 127
= 17 20762
imp 20763 89
all 20764
imp 20765 89
imp 20766 89
imp 20760 20767
imp 20768 89
imp 20769 89
imp 20753 20770
imp 20771 89
imp 20772 89
imp 804 20773
imp 20774 89
imp 20775 89
all 20776
imp 20777 89
imp 20778 89
all 20779
imp 20780 89
imp 3915 20150
imp 20782 89
imp 20783 89
all 20784
imp 20785 89
imp 20781 20786
imp 1046 829
all 20788
all 20789
imp 20790 1419
imp 20791 89
imp 20792 89
imp 804 20793
imp 20794 89
imp 20795 89
all 20796
imp 20797 89
imp 20798 89
all 20799
imp 20800 89
imp 3124 20201
imp 20802 89
imp 20803 89
all 20804
imp 20805 89
imp 20801 20806
all 20807
spec 1471 127 3331
spec 20808 17 20809
spec 20787 5 20810
mp 20685 20811 3331
= 17 8332
imp 20813 89
imp 3915 20814
imp 20815 89
imp 20816 89
all 20817
= 592 20756
imp 20819 89
all 20820
imp 20821 89
+ 20761 142
= 17 20823
imp 20824 89
all 20825
imp 20826 89
imp 20827 89
imp 20822 20828
imp 20829 89
imp 20830 89
imp 20753 20831
imp 20832 89
imp 20833 89
imp 804 20834
imp 20835 89
imp 20836 89
all 20837
imp 20838 89
imp 20839 89
all 20840
imp 20841 89
imp 15693 829
all 20843
all 20844
s 3391
* 20846 5
s 20847
= 695 20848
imp 20849 89
all 20850
imp 20851 89
* 1 20848
+ 20853 127
= 17 20854
imp 20855 89
all 20856
imp 20857 89
imp 20858 89
imp 20852 20859
imp 20860 89
imp 20861 89
imp 20845 20862
imp 20863 89
imp 20864 89
imp 804 20865
imp 20866 89
imp 20867 89
all 20868
imp 20869 89
imp 20870 89
all 20871
imp 20872 89
imp 2973 20201
imp 20874 89
imp 20875 89
all 20876
imp 20877 89
imp 20873 20878
spec 20231 127 20232
spec 20879 5 20880
mp 20842 20881 3331
= 10063 1
mp 20813 3331 3331
intro 20884
intro 20885
mp 20815 3331 20886
intro 20887
dne 20888
subst 1105 17 8332 20889 7272
= 10063 10033
imp 3904 4765
imp 20892 89
imp 20893 89
imp 804 20894
imp 20895 89
imp 20896 89
all 20897
imp 20898 89
imp 20899 89
all 20900
imp 20901 89
imp 2945 5033
imp 20903 89
imp 20904 89
imp 804 20905
imp 20906 89
imp 20907 89
all 20908
imp 20909 89
imp 20910 89
all 20911
imp 20912 89
imp 2973 1324
imp 20913 20914
imp 3934 5191
imp 20916 89
imp 20917 89
imp 804 20918
imp 20919 89
imp 20920 89
all 20921
imp 20922 89
imp 20923 89
all 20924
imp 20925 89
imp 3962 119
imp 20926 20927
all 20928
spec 20929 5 3331
spec 20915 1 20930
= 127 979
imp 20932 89
imp 20902 20933
mp 20902 3331 3331
intro 20935
intro 20936
mp 20934 3331 20937
intro 20938
dne 20939
mp 20902 20931 20940
mp 20815 3331 19650
intro 20942
dne 20943
mp 3915 20941 20944
refl 979
law 20946
subst 20891 5 1 20945 20947
subst 20883 8332 17 20890 20948
mp 20932 3331 3331
intro 20950
intro 20951
mp 20934 3331 20952
intro 20953
dne 20954
subst 18060 979 17 20949 20955
mp 3096 3331 20956
intro 20957
gen 20958
mp 20818 20882 20959
intro 20960
dne 20961
mp 37 3331 20962
intro 20963
gen 20964
mp 20750 20812 20965
intro 20966
dne 20967
intro 20968
intro 20969
gen 20970
gen 20971
intro 20972
gen 20973
mp 20702 20744 20974
gen 20975
mp 1502 20658 20976
intro 20977
imp 20750 89
= 127 8332
imp 20980 89
imp 3915 20981
imp 20982 89
imp 20983 89
all 20984
imp 20985 89
s 11429
= 7 20987
imp 20988 89
all 20989
imp 20990 89
* 1 20987
+ 20992 5
= 127 20993
imp 20994 89
all 20995
imp 20996 89
imp 20997 89
imp 20991 20998
imp 20999 89
imp 21000 89
all 21001
spec 363 127 16582
= 142 10033
imp 21004 89
imp 2973 21005
imp 21006 89
imp 21007 89
all 21008
imp 21009 89
spec 21008 1 3331
= 142 797
imp 21012 89
all 21013
imp 21014 89
imp 21015 89
imp 795 21016
imp 21017 89
= 542 1510
imp 21019 89
all 21020
imp 21021 89
imp 21022 89
imp 1509 21023
imp 21024 89
imp 16716 21025
imp 1617 21026
all 21027
all 21028
= 184 1622
imp 21030 89
all 21031
imp 21032 89
+ 1627 17
= 142 21034
imp 21035 89
all 21036
imp 21037 89
imp 21038 89
imp 21033 21039
imp 21040 89
imp 21041 89
imp 21029 21042
imp 21043 89
imp 21044 89
imp 21018 21045
imp 21046 89
imp 21047 89
all 21048
imp 21049 89
spec 3913 17 3331
= 789 12064
imp 21052 89
all 21053
imp 21054 89
+ 16566 51
= 127 21056
imp 21057 89
all 21058
imp 21059 89
imp 21060 89
imp 21055 21061
imp 21062 89
* 813 142
s 21064
= 1433 21065
imp 21066 89
all 21067
imp 21068 89
* 1 21065
+ 21070 1431
= 394 21071
imp 21072 89
all 21073
imp 21074 89
imp 21075 89
imp 21069 21076
imp 21077 89
imp 777 21078
imp 808 21079
all 21080
all 21081
imp 21082 21001
imp 21083 89
imp 21084 89
imp 21063 21085
imp 21086 89
spec 21048 5 3331
mp 21063 3331 3331
* 2454 394
s 21090
= 1505 21091
imp 21092 89
all 21093
imp 21094 89
* 1 21091
+ 21096 1503
= 542 21097
imp 21098 89
all 21099
imp 21100 89
imp 21101 89
imp 21095 21102
imp 21103 89
imp 2103 21104
imp 15658 21105
* 813 542
s 21107
= 812 21108
imp 21109 89
all 21110
imp 21111 89
* 1 21108
+ 21113 810
= 549 21114
imp 21115 89
all 21116
imp 21117 89
imp 21118 89
imp 21112 21119
imp 21120 89
imp 558 21121
imp 15693 21122
all 21123
spec 21124 5 3331
spec 21106 1 21125
imp 7392 6529
imp 4185 21127
spec 6538 542 6539
spec 21128 1042 21129
mp 808 21130 3331
spec 117 542 3331
mp 7381 21131 21132
mp 15671 21126 21133
mp 777 21134 3331
intro 21135
intro 21136
gen 21137
gen 21138
mp 21082 3331 21139
mp 21000 21140 3331
intro 21141
mp 21084 21089 21142
intro 21143
mp 21087 21088 21144
intro 21145
mp 21050 21051 21146
intro 21147
mp 3915 3331 21148
* 20158 17
s 21150
= 1363 21151
imp 21152 89
all 21153
imp 21154 89
* 1 21151
+ 21156 1361
= 127 21157
imp 21158 89
all 21159
imp 21160 89
imp 21161 89
imp 21155 21162
imp 21163 89
= 592 21151
imp 21165 89
all 21166
imp 21167 89
+ 21156 142
= 127 21169
imp 21170 89
all 21171
imp 21172 89
imp 21173 89
imp 21168 21174
imp 21175 89
* 20754 127
s 21177
= 3454 21178
imp 21179 89
all 21180
imp 21181 89
* 1 21178
+ 21183 394
= 142 21184
imp 21185 89
all 21186
imp 21187 89
imp 21188 89
imp 21182 21189
imp 21190 89
= 7 21178
imp 21192 89
all 21193
imp 21194 89
+ 21183 5
= 142 21196
imp 21197 89
all 21198
imp 21199 89
imp 21200 89
imp 21195 21201
imp 21202 89
imp 21203 18060
imp 21191 21204
* 20846 142
s 21206
= 184 21207
imp 21208 89
all 21209
imp 21210 89
* 1 21207
+ 21212 17
= 394 21213
imp 21214 89
all 21215
imp 21216 89
imp 21217 89
imp 21211 21218
imp 21219 89
= 7 21207
imp 21221 89
all 21222
imp 21223 89
+ 21212 5
= 394 21225
imp 21226 89
all 21227
imp 21228 89
imp 21229 89
imp 21224 21230
imp 21231 89
imp 21232 119
imp 21220 21233
all 21234
= 184 414
imp 21236 89
all 21237
imp 21238 89
+ 2095 17
= 542 21240
imp 21241 89
all 21242
imp 21243 89
imp 21244 89
imp 21239 21245
imp 21246 89
imp 2103 119
imp 21247 21248
all 21249
all 21250
= 549 492
imp 21252 89
all 21253
imp 21254 89
imp 21255 89
imp 490 21256
imp 21257 89
imp 16735 119
imp 21258 21259
all 21260
all 21261
all 21262
spec 660 17 3331
spec 21263 5 21264
spec 21251 591 21265
spec 21235 127 21266
spec 21205 8332 21267
mp 21176 21268 3331
= 3454 593
imp 21270 89
all 21271
imp 21272 89
* 1042 127
s 21274
= 7 21275
imp 21276 89
all 21277
imp 21278 89
* 1 21275
+ 21280 5
= 142 21281
imp 21282 89
all 21283
imp 21284 89
imp 21285 89
imp 21279 21286
imp 21287 89
= 1013 21178
imp 21289 89
all 21290
imp 21291 89
+ 21183 1011
= 142 21293
imp 21294 89
all 21295
imp 21296 89
imp 21297 89
imp 21292 21298
imp 21299 89
imp 21288 21300
imp 17513 21301
imp 15671 21079
all 21303
spec 21304 142 3331
spec 21302 1 21305
spec 107 591 3331
mp 21273 21306 21307
mp 21000 21308 3331
mp 21164 21269 21309
mp 20980 21149 21310
intro 21311
mp 20983 21011 21312
intro 21313
mp 21010 3331 21314
intro 21315
gen 21316
mp 21002 21003 21317
intro 21318
dne 21319
intro 21320
mp 1418 3331 3331
intro 21322
intro 21323
mp 1420 3331 21324
intro 21325
dne 21326
mp 1418 21321 21327
intro 21328
mp 1049 3331 3331
intro 21330
intro 21331
mp 1420 3331 21332
intro 21333
dne 21334
mp 1049 21329 21335
intro 21336
mp 1421 3331 3331
intro 21338
intro 21339
mp 1423 3331 21340
intro 21341
dne 21342
mp 1421 21337 21343
intro 21344
mp 804 3331 3331
intro 21346
intro 21347
mp 1423 3331 21348
intro 21349
dne 21350
mp 804 21345 21351
intro 21352
mp 1424 21353 3331
mp 20986 3331 21354
intro 21355
gen 21356
mp 1426 3331 21357
intro 21358
dne 21359
mp 20979 3331 21360
intro 21361
gen 21362
mp 1429 3331 21363
intro 21364
dne 21365
intro 21366
gen 21367
gen 21368
gen 21369
mp 1472 20978 21370
intro 21371
= 592 12064
imp 21373 89
all 21374
imp 21375 89
+ 16566 142
= 127 21377
imp 21378 89
all 21379
imp 21380 89
imp 21381 89
imp 21376 21382
imp 21383 89
imp 16574 7251
imp 21384 21385
= 184 12124
imp 21387 89
all 21388
imp 21389 89
+ 16592 17
= 142 21391
imp 21392 89
all 21393
imp 21394 89
imp 21395 89
imp 21390 21396
imp 21397 89
imp 16600 119
imp 21398 21399
all 21400
= 542 492
imp 21402 89
all 21403
imp 21404 89
imp 21405 89
imp 490 21406
imp 21407 89
imp 15700 119
imp 21408 21409
all 21410
all 21411
all 21412
spec 660 5 3331
spec 21413 1 21414
spec 658 0 21415
spec 21401 17 21416
spec 21386 51 21417
mp 1391 21418 3331
mp 804 21419 3331
intro 21420
mp 1391 3331 3331
intro 21422
intro 21423
mp 1393 3331 21424
intro 21425
dne 21426
mp 1391 21421 21427
intro 21428
mp 1379 3331 3331
intro 21430
intro 21431
mp 1393 3331 21432
intro 21433
dne 21434
mp 1379 21429 21435
intro 21436
mp 1394 3331 3331
intro 21438
intro 21439
mp 1396 3331 21440
intro 21441
dne 21442
mp 1394 21437 21443
intro 21444
mp 1396 3331 21348
intro 21446
dne 21447
mp 804 21445 21448
intro 21449
mp 1397 21450 3331
mp 12504 3331 21451
intro 21452
gen 21453
mp 1399 3331 21454
intro 21455
dne 21456
mp 2473 3331 21457
intro 21458
gen 21459
mp 1402 3331 21460
intro 21461
dne 21462
intro 21463
gen 21464
gen 21465
mp 1406 21372 21466
intro 21467
imp 1104 206
= 12960 142
imp 21470 89
imp 1276 21471
imp 21472 89
imp 21473 89
all 21474
imp 21475 89
imp 523 21476
imp 21477 89
imp 21469 21478
imp 21479 89
imp 21480 89
all 21481
= 1090 394
imp 21483 89
imp 453 21484
imp 21485 89
imp 21486 89
all 21487
imp 21488 89
imp 255 21489
imp 21490 89
imp 1294 21491
imp 21492 89
imp 21493 89
all 21494
imp 21495 89
spec 1302 17 3331
spec 21496 5 21497
+ 394 1227
= 1226 21499
imp 21500 89
all 21501
imp 21502 89
imp 21503 89
all 21504
imp 21505 89
spec 21504 1 3331
+ 127 14504
= 14506 21508
spec 1351 0 3331
= 1176 1
+ 163 17
= 21512 1
* 127 0
+ 142 21514
= 1 21515
= 21515 1
= 21515 143
refl 21508
law 21519
subst 21518 14504 0 19923 21520
subst 21517 9795 127 12429 21521
subst 21516 21508 127 21522 21520
imp 1104 1844
+ 268 17
= 21525 142
imp 21526 89
all 21527
imp 21528 89
imp 21529 89
imp 770 21530
imp 21531 89
imp 523 21532
imp 21533 89
imp 21524 21534
imp 21535 89
imp 2796 1124
= 162 394
imp 21538 89
imp 1317 21539
imp 21540 89
imp 21541 89
all 21542
imp 21543 89
imp 389 21544
imp 21545 89
imp 21537 21546
imp 21547 89
imp 2796 1936
+ 1227 5
= 21550 394
imp 21551 89
all 21552
imp 21553 89
imp 21554 89
imp 1276 21555
imp 21556 89
imp 389 21557
imp 21558 89
imp 21549 21559
imp 21560 89
imp 21561 21470
imp 21548 21562
= 10584 542
imp 21564 89
imp 2033 21565
imp 21566 89
imp 21567 89
all 21568
imp 21569 89
imp 8699 21570
imp 21571 89
imp 10583 21572
imp 21573 89
imp 8225 1751
= 8907 542
imp 21576 89
all 21577
imp 21578 89
imp 21579 89
imp 1317 21580
imp 21581 89
imp 8699 21582
imp 21583 89
imp 21575 21584
imp 21585 89
imp 21586 1319
imp 21574 21587
all 21588
= 1277 549
imp 21590 89
imp 1276 21591
imp 21592 89
imp 21593 89
all 21594
imp 21595 89
imp 523 21596
imp 21597 89
imp 1272 21598
imp 21599 89
imp 1104 3693
= 1107 549
imp 21602 89
all 21603
imp 21604 89
imp 21605 89
imp 453 21606
imp 21607 89
imp 523 21608
imp 21609 89
imp 21601 21610
imp 21611 89
= 1090 542
imp 21612 21613
imp 21600 21614
all 21615
all 21616
spec 1347 127 3331
spec 21617 17 21618
spec 21589 1 21619
spec 21563 5 21620
mp 21480 21621 3331
mp 21536 21622 3331
subst 21513 127 21508 21523 21623
+ 7847 5
= 1 21512
= 21512 42
refl 1127
law 21628
subst 21627 70 7847 7953 21629
subst 21626 1127 21625 21630 21629
+ 5 7847
spec 13494 7847 13495
= 1176 25
refl 14506
law 21635
subst 21634 70 7847 7953 21636
subst 21511 21632 21625 21633 21637
subst 21511 21625 1127 21631 21638
subst 21511 1127 21508 21624 21639
mp 21509 21510 21640
intro 21641
mp 1353 21507 21642
intro 21643
mp 21506 3331 21644
intro 21645
gen 21646
mp 21482 21498 21647
intro 21648
dne 21649
intro 21650
gen 21651
gen 21652
gen 21653
mp 1360 21468 21654
intro 21655
imp 2796 1104
= 11654 394
imp 21658 89
imp 1317 21659
imp 21660 89
imp 21661 89
all 21662
imp 21663 89
imp 389 21664
imp 21665 89
imp 21657 21666
imp 21667 89
imp 21561 1281
imp 21668 21669
imp 389 21670
imp 21586 1322
imp 21574 21672
imp 8699 21673
all 21674
imp 21613 89
imp 453 21676
imp 21677 89
imp 21612 21678
imp 21600 21679
imp 523 21680
all 21681
all 21682
spec 1341 127 3331
spec 21683 17 21684
spec 21675 5 21685
spec 21671 1 21686
mp 523 21687 8671
mp 1288 21688 3331
mp 1118 21689 3331
mp 1091 3331 3331
intro 21691
intro 21692
mp 1093 21690 21693
intro 21694
dne 21695
mp 1091 3331 21696
intro 21697
= 475 1
mp 1106 3331 3331
intro 21700
intro 21701
mp 1117 3331 21702
intro 21703
dne 21704
mp 1104 21705 3331
spec 3 1 3331
= 475 13
spec 49 5 3331
= 378 7847
refl 69
law 21711
subst 21710 17 0 3331 21712
subst 11720 19873 0 21709 21713
refl 1090
law 21715
subst 21708 69 0 21714 21716
subst 21699 2 1 21707 21717
subst 21699 1 127 21706 21718
mp 1091 3331 21719
intro 21720
mp 2842 21698 21721
intro 21722
dne 21723
intro 21724
intro 21725
gen 21726
gen 21727
gen 21728
gen 21729
mp 1348 21656 21730
intro 21731
mp 1285 3331 3331
intro 21733
intro 21734
mp 1287 3331 21735
intro 21736
dne 21737
mp 523 21738 3331
= 475 142
imp 21740 89
imp 2090 21741
imp 21742 89
= 2798 394
imp 21744 89
all 21745
imp 21746 89
imp 21747 89
imp 2090 21748
imp 21749 89
imp 1307 21745
imp 21751 89
+ 2353 1
= 21753 542
imp 21754 89
imp 2033 21755
imp 21756 89
imp 7251 1843
+ 1308 5
= 21759 394
imp 21760 89
imp 541 21761
imp 21762 89
+ 2353 17
= 21764 542
imp 21765 89
imp 1960 21766
imp 21767 89
+ 1192 1
= 21769 542
imp 21770 89
imp 2033 21771
imp 21772 89
imp 16125 1325
imp 21774 89
imp 21773 21775
imp 21768 21776
+ 13539 127
= 21778 549
imp 21779 89
imp 17561 21780
imp 21781 89
+ 2169 1
= 21783 549
imp 21784 89
imp 3835 21785
imp 21786 89
imp 18102 7252
imp 21788 89
imp 21787 21789
imp 21782 21790
all 21791
+ 2345 17
= 21793 720
imp 21794 89
imp 4185 21795
imp 21796 89
+ 1648 1
= 21798 720
imp 21799 89
imp 3589 21800
imp 21801 89
imp 17828 1325
imp 21803 89
imp 21802 21804
imp 21797 21805
all 21806
all 21807
+ 7610 17
= 21809 753
imp 21810 89
imp 4632 21811
imp 21812 89
+ 860 1
= 21814 753
imp 21815 89
imp 1985 21816
imp 21817 89
imp 21818 1327
imp 21813 21819
all 21820
all 21821
all 21822
= 1309 809
imp 21824 89
imp 1307 21825
imp 21826 89
= 1318 809
imp 21828 89
imp 1317 21829
imp 21830 89
imp 21831 1327
imp 21827 21832
all 21833
all 21834
all 21835
all 21836
spec 1334 394 3331
spec 21837 142 21838
spec 21823 127 21839
spec 21808 5 21840
spec 21792 1 21841
spec 21777 17 21842
mp 21763 21843 3331
mp 21752 21844 3331
mp 1842 3331 3331
intro 21846
intro 21847
mp 21758 21845 21848
intro 21849
dne 21850
subst 21757 5 17 21851 3331
intro 21852
mp 1307 3331 3331
mp 21744 21854 3331
intro 21855
mp 21752 21853 21856
mp 1313 3331 21857
intro 21858
gen 21859
mp 21746 3331 21860
intro 21861
dne 21862
intro 21863
mp 21747 3331 3331
intro 21865
intro 21866
mp 21749 3331 21867
intro 21868
dne 21869
mp 21747 21864 21870
intro 21871
mp 2090 3331 3331
intro 21873
intro 21874
mp 21749 3331 21875
intro 21876
dne 21877
mp 2090 21872 21878
intro 21879
imp 2796 1752
imp 389 21750
imp 21882 89
imp 21881 21883
mp 21882 3331 3331
intro 21885
intro 21886
mp 21884 3331 21887
intro 21888
dne 21889
mp 389 21890 3331
mp 21750 21880 21891
intro 21892
mp 1278 3331 3331
intro 21894
intro 21895
mp 1280 3331 21896
intro 21897
dne 21898
mp 1278 21893 21899
intro 21900
mp 1280 3331 13302
intro 21902
dne 21903
mp 1276 21901 21904
intro 21905
mp 1281 21906 3331
mp 21743 3331 21907
intro 21908
gen 21909
mp 1283 21739 21910
intro 21911
dne 21912
intro 21913
intro 21914
intro 21915
gen 21916
gen 21917
gen 21918
gen 21919
mp 1342 21732 21920
intro 21921
= 394 208
imp 21923 89
all 21924
spec 367 142 3331
= 246 313
imp 21927 89
all 21928
imp 21929 89
= 246 591
imp 21931 89
all 21932
imp 21933 89
imp 4078 259
imp 21934 21935
spec 4161 183 4162
spec 21936 142 21937
imp 112 250
spec 190 0 3331
spec 21939 17 21940
mp 8664 21941 8666
mp 21930 21938 21942
intro 21854
intro 21944
mp 1312 3331 21945
intro 21946
dne 21947
mp 1307 21943 21948
mp 8699 21926 21949
= 142 17
imp 1323 89
imp 21951 21952
imp 21953 89
* 208 142
+ 21955 127
= 21956 542
imp 21957 89
imp 16436 21958
imp 21959 89
* 208 17
+ 21961 5
= 21962 542
imp 21963 89
imp 188 21964
imp 21965 89
= 128 394
imp 21967 89
all 21968
imp 21969 89
= 8 542
imp 21971 89
all 21972
imp 21973 89
imp 21974 6485
imp 6811 21975
spec 229 142 3331
spec 21976 17 21977
* 6 127
+ 21979 17
= 21980 549
+ 58 142
= 21982 549
imp 21983 393
imp 21981 21984
imp 11534 21985
= 592 313
imp 21987 89
all 21988
imp 21989 89
* 183 5
+ 21991 127
= 21992 720
* 183 1
+ 21994 394
= 21995 720
imp 21996 219
imp 21993 21997
imp 21990 21998
all 21999
= 3454 591
imp 22001 89
all 22002
imp 22003 89
+ 7053 142
= 22005 753
= 617 753
imp 22007 219
imp 22006 22008
imp 22004 22009
all 22010
all 22011
= 599 809
= 602 809
imp 22014 219
imp 22013 22015
imp 597 22016
all 22017
all 22018
all 22019
= 599 2926
= 602 2926
imp 22022 219
imp 22021 22023
imp 597 22024
all 22025
all 22026
all 22027
all 22028
spec 611 542 3331
spec 22029 1 22030
spec 22020 5 22031
spec 22012 127 22032
spec 22000 17 22033
spec 21986 142 22034
mp 188 22035 3331
mp 21963 22036 3331
mp 21957 22037 3331
mp 11697 21978 22038
= 3454 183
imp 22040 89
all 22041
imp 22042 89
+ 2044 142
= 22044 549
+ 58 17
= 22046 549
imp 22047 21974
imp 22045 22048
imp 22043 22049
= 5009 313
imp 22051 89
all 22052
imp 22053 89
+ 21991 394
= 22055 720
+ 21994 127
= 22057 720
imp 22058 219
imp 22056 22059
imp 22054 22060
all 22061
= 5167 591
imp 22063 89
all 22064
imp 22065 89
+ 7053 542
= 22067 753
imp 22068 22008
imp 22066 22069
all 22070
all 22071
spec 22020 127 22031
spec 22072 5 22073
spec 22062 142 22074
spec 22050 17 22075
mp 16436 22076 3331
mp 21957 22077 3331
mp 21963 22078 3331
mp 21970 22039 22079
mp 21951 3331 22080
+ 21955 5
= 21956 22082
= 9481 42
imp 22084 21951
= 6554 13
imp 22086 18102
all 22087
spec 46 127 3331
spec 22088 5 22089
spec 22085 21955 22090
= 22044 1
= 549 1
= 21980 22046
subst 1751 142 17 22080 4141
refl 21962
law 22096
subst 22094 17 142 22095 22097
= 1 21980
subst 22099 21962 542 3331 22097
subst 22093 21962 22082 22098 22100
subst 22092 542 22082 22101 3331
mp 22083 22091 22102
mp 1323 22081 22103
intro 22104
intro 22105
mp 21963 3331 3331
intro 22107
intro 22108
mp 21965 3331 22109
intro 22110
dne 22111
mp 21963 22106 22112
intro 22113
mp 188 3331 3331
intro 22115
intro 22116
mp 21965 3331 22117
intro 22118
dne 22119
mp 188 22114 22120
intro 22121
+ 1461 17
= 22123 549
imp 22124 89
imp 6529 22125
imp 22126 89
subst 22127 394 208 3331 3331
mp 21966 22122 22128
intro 22129
mp 21957 3331 3331
intro 22131
intro 22132
mp 21959 3331 22133
intro 22134
dne 22135
mp 21957 22130 22136
intro 22137
mp 16436 3331 3331
intro 22139
intro 22140
mp 21959 3331 22141
intro 22142
dne 22143
mp 16436 22138 22144
intro 22145
+ 8332 142
= 22147 549
imp 22148 89
imp 7260 22149
imp 22150 89
subst 22151 394 208 3331 3331
mp 21960 22146 22152
mp 21954 3331 22153
intro 22154
gen 22155
mp 21925 21950 22156
intro 22157
dne 22158
intro 22159
intro 22160
gen 22161
gen 22162
gen 22163
gen 22164
gen 22165
gen 22166
mp 1335 21922 22167
intro 22168
= 1090 142
imp 22170 89
imp 453 22171
imp 22172 89
imp 22173 89
all 22174
imp 22175 89
imp 22176 89
all 22177
imp 22178 89
imp 259 22179
spec 1102 5 3331
spec 22180 1 22181
mp 259 22182 10939
imp 21482 89
imp 2796 206
imp 1322 89
all 22186
imp 22187 89
imp 389 22188
imp 22189 89
imp 22185 22190
imp 22191 89
imp 22192 89
all 22193
imp 22194 89
spec 22193 5 3331
imp 1281 21668
imp 1322 21574
all 22198
imp 21678 21600
all 22200
all 22201
spec 1292 127 3331
spec 22202 17 22203
spec 22199 5 22204
spec 22197 1 22205
mp 1094 22206 3331
mp 1288 22196 22207
intro 22208
mp 22195 3331 22209
intro 22210
gen 22211
mp 1096 3331 22212
intro 22213
dne 22214
mp 22184 3331 22215
intro 22216
gen 22217
mp 1099 22183 22218
intro 22219
dne 22220
mp 1301 3331 22221
intro 22222
= 0 0
imp 206 22224
+ 13419 1
= 22226 17
imp 22227 89
imp 409 22228
imp 22229 89
imp 22230 89
all 22231
imp 22232 89
imp 259 22233
imp 22234 89
imp 22225 22235
imp 22236 89
spec 1299 0 3331
intro 6508
mp 22225 3331 22239
mp 259 4152 3331
mp 4148 22241 3727
intro 22242
dne 22243
intro 22244
mp 22234 22240 22245
intro 22246
mp 22237 22238 22247
intro 22248
mp 1301 3331 22249
intro 22250
mp 207 22223 22251
intro 22252
dne 22253
gen 22254
gen 22255
mp 1303 22169 22256
intro 22257
= 246 183
imp 22259 89
all 22260
imp 22261 89
imp 201 259
imp 22262 22263
spec 4161 208 4162
spec 22264 17 22265
spec 21939 1 21940
mp 112 22267 10921
mp 250 22266 22268
mp 1093 3331 8675
intro 22270
dne 22271
mp 453 22269 22272
mp 523 11590 22273
mp 8659 22274 11595
intro 22275
dne 22276
intro 22277
mp 1272 3331 22278
spec 1282 1 3331
mp 1094 22280 3331
intro 22281
intro 22282
mp 1285 22279 22283
intro 22284
intro 22285
gen 22286
gen 22287
gen 22288
gen 22289
mp 1293 22258 22290
intro 22291
imp 527 7360
spec 22293 1 3331
spec 1189 17 8950
= 8975 1349
imp 22296 89
all 22297
imp 22298 89
imp 22299 89
all 22300
imp 22301 89
imp 8989 8982
imp 22302 22303
= 9308 1237
imp 22305 89
all 22306
imp 22307 89
imp 22308 89
all 22309
imp 22310 89
= 9308 1228
imp 22312 89
all 22313
imp 22314 89
imp 22315 89
all 22316
imp 22317 89
imp 1235 22318
imp 22311 22319
all 22320
spec 1222 17 9010
spec 22321 5 22322
spec 22304 0 22323
imp 8989 1356
spec 1246 5 9023
spec 22325 17 22326
= 8853 2315
imp 22328 89
all 22329
imp 22330 89
imp 22331 89
all 22332
imp 22333 89
imp 22334 8989
imp 9029 22335
spec 9045 5 9047
spec 22336 17 22337
mp 527 22338 3331
imp 9036 8925
imp 3767 3808
all 22341
spec 1247 127 3331
spec 22342 17 22343
spec 22340 5 22344
mp 1202 22345 3331
mp 8852 22339 22346
mp 8966 22327 22347
mp 9021 22324 22348
spec 1259 5 9066
mp 298 22350 3331
mp 8949 22349 22351
mp 8959 22295 22352
mp 446 22294 22353
mp 527 22354 3331
intro 22355
intro 22356
gen 22357
intro 22358
intro 22359
gen 22360
gen 22361
gen 22362
mp 1271 22292 22363
intro 22364
= 1226 9775
imp 22366 89
all 22367
imp 22368 89
imp 22369 89
all 22370
imp 22371 89
+ 17 21514
= 22373 1177
imp 22374 89
all 22375
imp 22376 89
spec 22370 0 3331
= 14505 8942
spec 22375 1 3331
= 22373 1
+ 0 163
= 1 22382
= 22382 1
+ 0 7847
spec 3 7847 3331
= 22382 2
refl 8942
law 22388
subst 22387 70 7847 7953 22389
subst 22384 22385 7847 22386 22390
subst 22383 8942 7847 22391 22389
subst 7000 7847 8942 22392 7953
subst 1324 70 8942 22393 19927
= 22373 25
refl 14505
law 22396
subst 22395 14504 0 19923 22397
subst 22381 9866 5 9869 22398
subst 22381 5 8942 22394 22399
mp 22379 22380 22400
intro 22401
mp 22377 22378 22402
intro 22403
mp 22372 3331 22404
intro 22405
gen 22406
mp 1187 3331 22407
intro 22408
dne 22409
intro 22410
gen 22411
gen 22412
mp 1261 22365 22413
intro 22414
+ 142 1650
= 8864 22416
imp 22417 89
all 22418
imp 22419 89
imp 22420 89
all 22421
imp 22422 89
+ 542 860
+ 394 862
= 22424 22425
imp 22426 89
all 22427
imp 22428 89
imp 22429 89
all 22430
imp 22431 89
* 549 378
+ 394 22433
= 22434 22416
imp 22435 89
all 22436
imp 22437 89
spec 22430 69 3331
* 542 69
+ 142 22440
+ 127 14462
= 22441 22442
spec 22436 70 3331
= 22434 1
* 8179 5
+ 142 22446
* 7129 17
+ 394 22448
= 22449 1
+ 127 8180
* 7129 5
+ 142 22452
= 22453 1
* 1 10063
+ 22455 127
* 549 163
+ 142 22457
= 1 22458
= 22458 1
+ 127 22455
spec 9482 22455 9483
= 22458 143
= 22457 1
* 542 7847
* 549 8059
= 22466 1
* 1 8179
* 5 7129
= 22469 59
= 1650 20222
spec 66 542 3331
spec 22471 17 22472
refl 22468
law 22474
subst 22470 8179 10063 22473 22475
* 10033 17
* 1011 1
* 5 1650
= 22478 22479
spec 85 542 8455
spec 22480 17 22481
* 2171 17
* 1648 127
= 22484 1461
spec 22471 1 22472
refl 22483
law 22487
subst 22485 2171 10033 22486 22488
= 1 22484
* 860 1
* 720 59
= 22491 22492
all 22493
spec 86 542 3331
spec 22494 1 22495
spec 14336 17 22496
subst 22490 22483 22465 22497 22488
subst 22467 22483 22477 22489 22498
subst 22467 22477 22468 22482 22499
subst 22467 22468 22455 22476 22500
= 22457 1650
refl 14462
law 22503
subst 22502 70 7847 7953 22504
subst 22464 22465 22455 22501 22505
refl 22442
law 22507
subst 22463 14462 22455 22506 22508
subst 22460 22461 22456 22462 22509
subst 22459 22442 22456 22510 22508
= 22453 143
= 22452 1
* 7766 5
= 22514 1
* 17 10033
* 127 1011
= 22517 1
* 7847 542
spec 8484 542 8485
* 70 542
* 163 549
= 22522 20222
refl 22521
law 22524
subst 22523 70 7847 7953 22525
= 1 22522
spec 8351 542 8495
subst 22527 22521 22516 22528 22525
subst 22518 22521 22519 22526 22529
subst 22518 22519 22455 22520 22530
* 127 1648
= 22532 268
refl 14451
law 22534
subst 22533 2171 10033 22486 22535
* 127 1650
= 15107 22537
spec 8493 542 8494
spec 22538 1 22539
subst 22515 14451 22516 22536 22540
subst 22515 22516 22455 22531 22541
= 22452 64
refl 8180
law 22544
subst 22543 8179 10063 22473 22545
subst 22513 14450 22455 22542 22546
refl 22451
law 22548
subst 22512 8180 22455 22547 22549
subst 22454 22461 22456 22462 22550
subst 22454 22456 22442 22511 22551
+ 142 64
= 8853 22553
= 1 7129
refl 8179
law 22556
subst 22555 8179 394 3331 22557
subst 22554 394 8179 22558 10046
subst 10043 22451 22442 22552 22559
subst 10070 1195 22442 22560 3331
+ 394 7847
= 22449 22562
refl 22447
law 22564
subst 22563 8179 394 3331 22565
subst 22450 1193 22442 22561 22566
* 5 10063
+ 22568 142
= 1 22449
+ 142 22568
spec 6555 22568 6556
= 22449 4081
= 22448 1
* 10063 5
* 7766 17
= 22576 1
* 17 1361
* 127 15056
= 22579 1
* 7820 542
spec 10645 542 10646
* 69 542
* 378 549
= 22584 20222
refl 22583
law 22586
subst 22585 69 7820 10651 22587
= 1 22584
spec 10656 542 10657
subst 22589 22583 22578 22590 22587
subst 22580 22583 22581 22588 22591
subst 22580 22581 22568 22582 22592
* 17 2169
* 127 14197
= 22595 268
spec 22471 5 22472
refl 22594
law 22598
subst 22596 2169 1361 22597 22599
spec 22538 5 22539
subst 22577 22594 22578 22600 22601
subst 22577 22578 22568 22593 22602
= 22448 7847
refl 22446
law 22605
subst 22604 8179 10063 22473 22606
subst 22574 22575 22568 22603 22607
subst 22573 22446 22568 22608 22565
subst 22450 22571 22569 22572 22609
subst 22570 22447 22569 22610 22565
= 22434 4081
= 22433 1
* 542 7820
* 549 2291
= 22615 1
* 5 8179
* 17 7129
= 22618 70
refl 22617
law 22620
subst 22619 8179 10063 22473 22621
* 1361 17
* 17 1650
= 15059 22624
spec 8352 542 8353
spec 22625 17 22626
* 2169 17
* 14197 127
= 22629 1461
refl 22628
law 22631
subst 22630 2169 1361 22597 22632
= 1 22629
* 14197 1
* 549 70
= 22635 22636
spec 22494 5 22495
spec 22637 17 22638
subst 22634 22628 22614 22639 22632
subst 22616 22628 22623 22633 22640
subst 22616 22623 22617 22627 22641
subst 22616 22617 22568 22622 22642
= 22433 1650
refl 22440
law 22645
subst 22644 69 7820 10651 22646
subst 22613 22614 22568 22643 22647
refl 22441
law 22649
subst 22612 22440 22568 22648 22650
subst 22445 22571 22569 22572 22651
subst 22445 22569 22447 22611 22652
subst 22445 22447 22442 22567 22653
mp 22443 22444 22654
intro 22655
mp 22438 22439 22656
intro 22657
mp 22432 3331 22658
intro 22659
gen 22660
mp 1198 3331 22661
intro 22662
dne 22663
mp 22423 3331 22664
intro 22665
gen 22666
mp 1201 3331 22667
intro 22668
dne 22669
mp 9345 3331 22670
intro 22671
gen 22672
mp 1251 3331 22673
intro 22674
dne 22675
intro 22676
intro 22677
gen 22678
gen 22679
gen 22680
gen 22681
mp 1258 22415 22682
intro 22683
spec 8859 1 3331
= 1228 1226
spec 8847 5 3331
+ 142 7349
= 1 22688
refl 1226
law 22690
subst 22689 1226 1228 3331 22691
mp 22686 22687 22692
intro 22693
mp 8849 22685 22694
intro 22695
mp 8861 3331 22696
intro 22697
gen 22698
mp 1231 3331 22699
intro 22700
dne 22701
mp 8852 3331 22702
intro 22703
gen 22704
mp 1234 3331 22705
intro 22706
dne 22707
intro 22708
gen 22709
gen 22710
gen 22711
mp 1248 22684 22712
intro 22713
= 2305 9338
imp 22715 89
all 22716
imp 22717 89
imp 22718 89
all 22719
imp 22720 89
= 9178 22416
imp 22722 89
all 22723
imp 22724 89
imp 22725 89
all 22726
imp 22727 89
= 14189 22425
imp 22729 89
all 22730
imp 22731 89
imp 22732 89
all 22733
imp 22734 89
+ 720 2974
+ 542 2976
= 22736 22737
imp 22738 89
all 22739
imp 22740 89
imp 22741 89
all 22742
imp 22743 89
* 720 148
+ 549 22745
= 22746 22425
imp 22747 89
all 22748
imp 22749 89
spec 22742 150 3331
* 549 150
+ 542 22752
* 549 25
+ 142 22754
= 22753 22755
spec 22748 25 3331
= 22746 1
+ 10149 1648
+ 549 10405
* 720 17
+ 22760 22761
= 22762 1
+ 394 14197
+ 22764 1648
+ 542 7610
+ 22766 22761
= 22767 1
+ 8864 14197
+ 542 22761
+ 22770 7610
= 22771 1
+ 22416 14197
+ 14237 7610
= 22774 1
+ 15056 142
+ 20222 22776
* 720 150
+ 394 22778
= 1 22779
= 22779 1
+ 20222 15056
+ 142 22782
* 127 720
+ 1431 22784
+ 394 22785
= 22786 1
+ 142 15056
+ 20222 22788
+ 394 22784
+ 1431 22790
+ 1431 1
= 22791 22792
spec 6555 15056 6556
refl 22789
law 22795
subst 22793 22788 22776 22794 22796
+ 394 22792
+ 1431 4081
= 22798 22799
spec 20393 20222 20394
spec 22800 15056 22801
subst 22787 22789 22777 22797 22802
= 22779 4081
= 22778 1
* 549 42
+ 5 127
* 720 22807
= 22808 1
+ 1650 14197
+ 860 7610
= 22811 1
+ 20222 14197
+ 1431 7610
= 22814 22792
* 1 720
= 862 22816
spec 66 549 3331
spec 22817 17 22818
refl 22813
law 22820
subst 22815 14197 15056 22819 22821
+ 1 7610
= 22811 22823
spec 22817 1 22818
refl 22810
law 22826
subst 22824 1650 20222 22825 22827
subst 22812 22813 22782 22822 22828
* 720 8
+ 860 862
= 22830 22831
* 753 8
+ 2974 2976
= 22833 22834
all 22835
spec 74 549 3331
spec 22836 1 22837
spec 22832 17 22838
subst 22809 22810 22782 22829 22839
= 22778 862
spec 20401 1 20402
refl 22754
law 22843
subst 22841 25 42 22842 22844
subst 22805 22806 22782 22840 22845
refl 22755
law 22847
subst 22804 22754 22782 22846 22848
subst 22781 22783 22777 22803 22849
subst 22780 22755 22777 22850 22848
+ 20222 142
+ 22852 15056
+ 1431 394
+ 22854 22784
= 22855 1
+ 22854 1
= 22857 22799
* 17 753
+ 22859 5
+ 22860 1
+ 22859 8
= 22861 22862
all 22863
spec 23 20222 3331
spec 22864 142 22865
spec 22858 15056 22866
subst 22856 22789 22777 22797 22867
+ 22852 14197
+ 22854 7610
= 22870 22857
refl 22869
law 22872
subst 22871 14197 15056 22819 22873
= 22774 22823
= 14237 1
+ 142 20222
spec 6555 20222 6556
= 14237 4081
refl 22416
law 22880
subst 22879 1650 20222 22825 22881
subst 22876 22877 22852 22878 22882
refl 22773
law 22884
subst 22875 22416 22852 22883 22885
subst 22775 22869 22853 22874 22886
subst 22775 22853 22777 22868 22887
subst 22775 22777 22755 22851 22888
= 22771 22823
refl 22769
law 22891
subst 22890 8864 22416 3331 22892
subst 22772 22773 22755 22889 22893
+ 15056 394
+ 1011 22895
= 1 22771
+ 1011 394
+ 22898 15056
* 17 720
+ 22900 542
+ 22901 22784
= 22902 1
+ 394 15056
+ 1011 22904
+ 542 22784
+ 22900 22906
+ 22900 1
= 22907 22908
spec 7338 15056 7339
refl 22905
law 22911
subst 22909 22904 22895 22910 22912
+ 22901 1
+ 22900 6683
= 22914 22915
+ 20540 5
+ 22917 1
+ 20540 8
= 22918 22919
all 22920
spec 23 1011 3331
spec 22921 394 22922
spec 22916 15056 22923
subst 22903 22905 22896 22913 22924
+ 22898 14197
+ 22901 7610
= 22927 22914
refl 22926
law 22929
subst 22928 14197 15056 22819 22930
= 22770 1
+ 394 1011
spec 7338 1011 7339
= 22770 6683
spec 22817 5 22818
refl 8864
law 22937
subst 22935 1648 1011 22936 22938
subst 22932 22933 22898 22934 22939
subst 22890 8864 22898 22940 22892
subst 22772 22926 22899 22931 22941
subst 22772 22899 22896 22925 22942
subst 22897 22769 22896 22943 22892
+ 22895 1011
+ 22784 542
+ 22946 22900
= 22947 1
+ 15056 22898
+ 22784 22908
+ 22784 1
+ 22900 22951
= 22950 22952
* 142 753
+ 22954 8
+ 22954 1
+ 5 22956
= 22955 22957
all 22958
spec 34 15056 3331
spec 22959 1011 22960
spec 22953 394 22961
+ 15056 22933
+ 542 22900
+ 22784 22964
= 22965 22951
refl 22963
law 22967
subst 22966 22933 22898 22934 22968
+ 22946 1
+ 22784 6683
= 22970 22971
+ 22954 5
+ 22973 1
= 22974 22955
all 22975
spec 23 15056 3331
spec 22976 394 22977
spec 22972 1011 22978
subst 22948 22963 22949 22969 22979
subst 22948 22949 22896 22962 22980
+ 22895 1648
+ 22946 22761
= 22983 22970
refl 22982
law 22985
subst 22984 1648 1011 22936 22986
+ 1 22761
= 22767 22988
= 22766 1
= 22766 6683
refl 22764
law 22992
subst 22991 14197 15056 22819 22993
subst 22990 22904 22895 22910 22994
refl 22765
law 22996
subst 22989 22764 22895 22995 22997
subst 22768 22982 22945 22987 22998
subst 22768 22945 22896 22981 22999
subst 22768 22896 22769 22944 23000
subst 22768 22769 22755 22894 23001
= 22762 22988
refl 22759
law 23004
subst 23003 10149 22764 3331 23005
subst 22763 22765 22755 23002 23006
+ 7766 542
+ 1011 23008
= 1 22762
+ 23008 1011
* 142 720
+ 23012 549
+ 23013 22900
= 23014 1
+ 1011 542
+ 7766 23016
+ 23012 22908
+ 23012 1
+ 22900 23019
= 23018 23020
* 394 753
+ 23022 8
+ 23022 1
+ 5 23024
= 23023 23025
all 23026
spec 34 7766 3331
spec 23027 1011 23028
spec 23021 542 23029
+ 542 1011
+ 7766 23031
+ 549 22900
+ 23012 23033
= 23034 23019
+ 1 549
= 6814 23036
spec 15 542 3331
spec 23037 1011 23038
refl 23032
law 23040
subst 23035 23031 23016 23039 23041
+ 23013 1
+ 23012 6814
= 23043 23044
+ 23022 5
+ 23046 1
= 23047 23023
all 23048
spec 23 7766 3331
spec 23049 542 23050
spec 23045 1011 23051
subst 23015 23032 23017 23042 23052
subst 23015 23017 23009 23030 23053
+ 23008 1648
+ 23013 22761
= 23056 23043
refl 23055
law 23058
subst 23057 1648 1011 22936 23059
= 22760 1
+ 542 7766
spec 23037 7766 23038
= 22760 6814
spec 22817 127 22818
refl 10149
law 23066
subst 23064 7129 7766 23065 23067
subst 23061 23062 23008 23063 23068
subst 23003 10149 23008 23069 23005
subst 22763 23055 23011 23060 23070
subst 22763 23011 23009 23054 23071
subst 23010 22759 23009 23072 23005
+ 1011 7766
+ 542 23074
+ 22900 23012
+ 549 23076
= 23077 1
+ 1011 23062
+ 549 23012
+ 22900 23080
= 23081 22908
refl 23079
law 23083
subst 23082 23062 23008 23063 23084
+ 549 22908
+ 22900 6814
= 23086 23087
+ 720 8
+ 5 7384
= 23089 23090
all 23091
spec 34 542 3331
spec 23092 1011 23093
spec 23088 7766 23094
subst 23078 23079 23009 23085 23095
= 22746 6814
= 22745 1
* 549 22807
* 720 2658
= 23100 1
+ 1648 7129
+ 22761 10405
= 23103 1
+ 1011 7129
+ 22900 10405
= 23106 22908
refl 23105
law 23108
subst 23107 7129 7766 23065 23109
+ 1 10405
= 23103 23111
refl 23102
law 23113
subst 23112 1648 1011 22936 23114
subst 23104 23105 23074 23110 23115
* 720 25
+ 22761 862
= 23117 23118
spec 22836 5 22837
spec 23119 127 23120
subst 23101 23102 23074 23116 23121
= 22745 862
spec 9482 5 9483
refl 22752
law 23125
subst 23123 150 22807 23124 23126
subst 23098 23099 23074 23122 23127
refl 22753
law 23129
subst 23097 22752 23074 23128 23130
subst 22758 23075 23009 23096 23131
subst 22758 23009 22759 23073 23132
subst 22758 22759 22755 23007 23133
mp 22756 22757 23134
intro 23135
mp 22750 22751 23136
intro 23137
mp 22744 3331 23138
intro 23139
gen 23140
mp 22419 3331 23141
intro 23142
dne 23143
mp 22735 3331 23144
intro 23145
gen 23146
mp 22422 3331 23147
intro 23148
dne 23149
mp 22728 3331 23150
intro 23151
gen 23152
mp 1198 3331 23153
intro 23154
dne 23155
mp 22721 3331 23156
intro 23157
gen 23158
mp 1201 3331 23159
intro 23160
dne 23161
intro 23162
intro 23163
gen 23164
gen 23165
gen 23166
gen 23167
mp 1224 22714 23168
intro 23169
+ 127 161
= 1227 23171
imp 23172 89
all 23173
imp 23174 89
= 1227 161
imp 23176 89
all 23177
imp 23178 89
= 1194 6491
imp 23180 89
all 23181
imp 23182 89
= 1194 142
imp 23184 89
all 23185
imp 23186 89
imp 23183 23187
imp 6059 23188
= 2171 18
imp 23190 89
all 23191
imp 23192 89
= 2171 17
imp 23194 89
all 23195
imp 23196 89
imp 23193 23197
imp 3713 23198
all 23199
spec 1174 127 3331
spec 23200 17 23201
spec 23189 163 23202
= 163 163
spec 23177 5 3331
refl 163
law 23206
mp 23204 23205 23207
intro 23208
mp 23179 23203 23209
= 268 1176
spec 23173 1 3331
= 1 23171
refl 1176
law 23214
subst 23213 1176 1177 3331 23215
+ 0 1225
= 1 23217
= 23217 1
+ 0 1461
spec 3 1461 3331
= 23217 2
refl 1177
law 23223
subst 23222 268 1461 8461 23224
subst 23219 23220 1461 23221 23225
subst 23218 1177 1461 23226 23224
subst 7511 1461 1177 23227 8461
subst 7511 1177 1176 23216 23228
mp 23211 23212 23229
intro 23230
mp 23175 23210 23231
mp 1252 3331 23232
intro 23233
gen 23234
mp 1180 3331 23235
intro 23236
dne 23237
mp 272 3331 23238
intro 23239
gen 23240
mp 1183 3331 23241
intro 23242
dne 23243
intro 23244
gen 23245
gen 23246
mp 1191 23170 23247
intro 23248
+ 5 17
= 268 23250
imp 23251 89
all 23252
imp 23253 89
= 1227 18
imp 23255 89
all 23256
imp 23257 89
imp 23258 2699
imp 12911 23259
= 1194 18
imp 23261 89
all 23262
imp 23263 89
imp 23264 6059
imp 8116 23265
all 23266
spec 1169 17 3331
spec 23267 1 23268
spec 23260 5 23269
mp 1165 23270 3331
spec 13494 1 13495
subst 2699 8 13 23272 3331
mp 23254 23271 23273
intro 23274
intro 23275
gen 23276
gen 23277
gen 23278
mp 1175 23249 23279
intro 23280
= 1227 2679
imp 23282 89
all 23283
+ 9857 1
= 23285 142
imp 23286 89
all 23287
imp 23288 89
spec 102 142 3331
subst 3713 0 17 11595 23290
intro 23291
spec 1156 17 3331
+ 0 142
= 10021 23294
imp 23295 89
all 23296
imp 23297 89
+ 0 5
= 10024 23299
imp 23300 89
all 23301
imp 23302 89
imp 23303 16587
+ 505 1
= 23305 18
imp 23306 89
all 23307
imp 23308 89
imp 23309 4085
all 23310
spec 181 17 3331
spec 23311 0 23312
spec 23304 127 23313
= 23285 23294
imp 23315 89
all 23316
imp 23317 89
= 10021 9857
imp 23319 89
all 23320
imp 23321 89
+ 9968 1
= 23323 2239
imp 23324 89
all 23325
imp 23326 89
+ 2239 1
= 23328 5
imp 23329 89
all 23330
imp 23331 89
= 23323 5
imp 23333 89
all 23334
imp 23335 89
imp 23332 23336
imp 23327 23337
+ 0 127
+ 394 542
+ 23340 1
= 23341 17
imp 23342 89
all 23343
imp 23344 89
= 23341 5
imp 23346 89
all 23347
imp 23348 89
imp 123 23349
imp 23345 23350
all 23351
spec 140 2660 3331
spec 23352 2679 23353
spec 23338 23339 23354
= 2660 2679
= 9957 1
imp 23357 23336
spec 125 2660 3331
spec 23358 2679 23359
= 1 9857
spec 9482 17 9483
refl 2679
law 23363
subst 23361 2679 2660 23362 23364
mp 23356 23360 23365
mp 23322 23355 23366
= 143 23294
imp 23368 89
all 23369
imp 23370 89
= 23328 394
imp 23372 89
all 23373
imp 23374 89
imp 4089 23332
imp 23375 23376
+ 13677 1
= 23378 17
imp 23379 89
all 23380
imp 23381 89
= 23378 5
imp 23383 89
all 23384
imp 23385 89
imp 123 23386
imp 23382 23387
all 23388
spec 140 2679 3331
spec 23389 127 23390
spec 23377 23339 23391
mp 23289 23392 3331
= 127 23339
imp 18060 4089
spec 125 127 3331
spec 23395 23339 23396
= 1 23294
spec 3 127 3331
refl 23339
law 23400
subst 23398 23339 127 23399 23401
mp 23394 23397 23402
mp 23371 23393 23403
mp 23318 23367 23404
mp 23298 23314 23405
mp 16555 23293 23406
mp 1104 23292 23407
intro 23408
= 21769 142
imp 23410 89
all 23411
imp 23412 89
= 23285 1192
imp 23414 89
all 23415
imp 23416 89
= 23328 8179
imp 23418 89
all 23419
imp 23420 89
= 11799 5
imp 23422 89
all 23423
imp 23424 89
imp 23425 23332
imp 23421 23426
spec 23389 1227 23390
spec 23427 127 23428
= 2679 1227
= 9857 1
imp 23431 23332
spec 125 2679 3331
spec 23432 1227 23433
= 1 1192
refl 1227
law 23436
subst 23435 1227 2679 3331 23437
mp 23430 23434 23438
mp 23417 23429 23439
= 10584 142
imp 23441 89
all 23442
imp 23443 89
= 21769 7349
imp 23445 89
all 23446
imp 23447 89
= 11799 7088
imp 23449 89
all 23450
imp 23451 89
+ 7088 1
= 23453 5
imp 23454 89
all 23455
imp 23456 89
imp 23457 23425
imp 23452 23458
+ 7129 1
= 23460 17
imp 23461 89
all 23462
imp 23463 89
= 23460 5
imp 23465 89
all 23466
imp 23467 89
imp 123 23468
imp 23464 23469
all 23470
spec 140 1227 3331
spec 23471 1225 23472
spec 23459 127 23473
imp 7309 89
all 23475
imp 23476 89
= 11799 2169
imp 23478 89
all 23479
imp 23480 89
imp 123 23481
imp 23477 23482
= 6814 549
imp 23484 89
all 23485
imp 23486 89
+ 14197 1
= 23488 1648
imp 23489 89
all 23490
imp 23491 89
imp 123 23492
imp 23487 23493
all 23494
= 7384 127
imp 23496 89
all 23497
imp 23498 89
+ 22761 1
= 23500 163
imp 23501 89
all 23502
imp 23503 89
imp 123 23504
imp 23499 23505
all 23506
all 23507
spec 172 142 3331
spec 23508 142 23509
spec 23495 1 23510
spec 23483 5 23511
spec 107 142 3331
mp 11787 23512 23513
imp 302 294
spec 221 5 3331
spec 23515 1 23516
mp 215 23517 3331
mp 219 23514 23518
mp 23448 23474 23519
= 1225 127
= 7349 1
imp 23522 23457
spec 125 1225 3331
spec 23523 127 23524
mp 23521 23525 3331
mp 23444 23520 23526
mp 23413 23440 23527
mp 23289 23409 23528
mp 12915 3331 23529
intro 23530
= 2171 142
imp 23532 89
all 23533
imp 23534 89
spec 23533 1 3331
= 8845 9857
+ 1 2169
= 23538 9481
= 2169 142
imp 23539 23540
+ 1 14197
= 23542 13
= 14197 5
imp 23543 23544
all 23545
spec 46 1194 3331
spec 23546 127 23547
spec 23541 142 23548
= 2305 1
+ 7349 1194
+ 7088 2169
= 23552 1
* 394 25
* 542 150
= 23555 1
= 23555 2171
refl 23554
law 23558
subst 23557 25 5 3331 23559
subst 23556 1192 9857 3331 23560
= 1 23555
* 542 128
+ 7088 2171
= 23563 23564
* 549 8
+ 1648 1650
= 23566 23567
all 23568
spec 74 394 3331
spec 23569 17 23570
spec 23565 1 23571
subst 23562 23554 23551 23572 23559
subst 23553 23554 9857 23561 23573
= 2305 23538
= 1 7088
refl 7349
law 23577
subst 23576 7349 142 3331 23578
refl 8845
law 23580
subst 23575 142 7349 23579 23581
subst 23550 23551 9857 23574 23582
mp 23537 23549 23583
mp 12912 23536 23584
intro 23585
mp 23535 3331 23586
intro 23587
gen 23588
mp 122 3331 23589
intro 23590
dne 23591
mp 12915 3331 23592
intro 23593
mp 215 23531 23594
intro 23595
dne 23596
mp 12915 3331 23597
intro 23598
gen 23599
mp 23284 3331 23600
intro 23601
dne 23602
mp 12911 3331 23603
intro 23604
gen 23605
mp 271 3331 23606
intro 23607
dne 23608
intro 23609
intro 23610
gen 23611
gen 23612
gen 23613
mp 1170 23281 23614
intro 23615
spec 229 1 3331
spec 228 0 23617
mp 1155 23618 3331
mp 112 23619 10921
intro 23620
gen 23621
mp 1157 23616 23622
intro 23623
intro 7993
intro 23625
gen 23626
intro 23627
gen 23628
gen 23629
mp 1152 23624 23630
intro 23631
imp 1118 89
all 23633
imp 23634 89
imp 21561 89
all 23636
imp 23637 89
spec 23636 1 3331
imp 1281 21561
imp 1322 21586
all 23641
imp 21678 21612
all 23643
all 23644
spec 1122 127 3331
spec 23645 17 23646
spec 23642 5 23647
spec 23640 1 23648
mp 1094 23649 3331
mp 1118 23639 23650
intro 23651
mp 23638 3331 23652
intro 23653
gen 23654
mp 1096 3331 23655
intro 23656
dne 23657
mp 23635 3331 23658
intro 23659
gen 23660
mp 1099 22183 23661
intro 23662
dne 23663
mp 1141 3331 23664
intro 23665
imp 206 18558
+ 59 17
= 23668 17
imp 23669 89
all 23670
imp 23671 89
imp 23672 89
imp 201 23673
imp 23674 89
imp 259 23675
imp 23676 89
imp 23667 23677
imp 23678 89
spec 1139 5 3331
mp 23667 3331 18565
mp 23676 23681 22245
intro 23682
mp 23679 23680 23683
intro 23684
mp 1141 3331 23685
intro 23686
mp 207 23666 23687
intro 23688
dne 23689
gen 23690
gen 23691
mp 1143 23632 23692
intro 23693
mp 1106 3331 22278
mp 453 3331 22272
spec 1109 5 3331
mp 1093 3331 21693
intro 23698
dne 23699
mp 1091 23697 23700
intro 23701
mp 1111 23696 23702
intro 23703
intro 23704
mp 1115 23695 23705
intro 23706
intro 23707
gen 23708
gen 23709
gen 23710
gen 23711
mp 1123 23694 23712
intro 23713
spec 367 1 3331
mp 259 23715 3331
imp 21476 89
all 23717
imp 23718 89
imp 21489 89
all 23720
imp 23721 89
subst 1125 5 208 3331 6496
+ 21994 5
= 23724 142
imp 23725 89
all 23726
imp 23727 89
imp 23728 89
imp 10897 23729
imp 23730 89
imp 23731 89
all 23732
spec 330 1 3331
spec 329 17 23734
+ 7053 1
= 23736 394
imp 23737 89
imp 1890 23738
imp 23739 89
imp 23740 89
all 23741
imp 23742 89
imp 23743 89
all 23744
imp 23745 89
+ 598 1
= 23747 542
imp 23748 89
imp 17548 23749
imp 23750 89
imp 23751 89
all 23752
imp 23753 89
imp 23754 89
all 23755
imp 23756 89
spec 23755 1 3331
imp 616 23726
imp 23759 89
spec 23741 5 3331
mp 616 3331 3331
mp 23725 23762 3331
intro 23763
mp 23760 23761 23764
intro 23765
mp 23743 23758 23766
intro 23767
mp 23757 3331 23768
intro 23769
gen 23770
mp 23727 3331 23771
intro 23772
dne 23773
intro 23774
mp 23728 3331 3331
intro 23776
intro 23777
mp 23730 3331 23778
intro 23779
dne 23780
mp 23728 23775 23781
intro 23782
mp 10897 3331 3331
intro 23784
intro 23785
mp 23730 3331 23786
intro 23787
dne 23788
mp 10897 23783 23789
intro 23790
mp 23731 23791 3331
mp 23746 3331 23792
intro 23793
gen 23794
mp 23733 23735 23795
intro 23796
dne 23797
subst 23722 208 5 23723 23798
mp 23719 3331 23799
intro 23800
gen 23801
mp 211 23716 23802
intro 23803
dne 23804
intro 23805
gen 23806
gen 23807
mp 1103 23714 23808
intro 23809
imp 1430 89
all 23811
imp 23812 89
imp 1087 23813
all 23814
imp 1403 89
all 23816
imp 23817 89
ind 1087
spec 23816 51 3331
spec 1009 1 3331
mp 1009 23820 23821
intro 23822
mp 23818 23819 23823
imp 20696 89
all 23825
imp 23826 89
spec 23825 7847 3331
s 7738
+ 23829 1
= 23830 20160
imp 23831 89
all 23832
imp 23833 89
+ 20165 7738
= 17 23835
imp 23836 89
all 23837
imp 23838 89
imp 23839 89
imp 23834 23840
imp 23841 89
imp 23842 89
imp 20661 23843
imp 23844 89
imp 23845 89
imp 804 23846
imp 23847 89
imp 23848 89
all 23849
imp 23850 89
imp 23851 89
all 23852
imp 23853 89
imp 1460 23854
s 7766
+ 23856 1
= 23857 1055
imp 23858 89
all 23859
imp 23860 89
+ 1060 7766
= 17 23862
imp 23863 89
all 23864
imp 23865 89
imp 23866 89
imp 23861 23867
imp 23868 89
imp 23869 89
imp 19946 23870
imp 23871 89
imp 23872 89
imp 804 23873
imp 23874 89
imp 23875 89
all 23876
imp 23877 89
imp 23878 89
all 23879
imp 23880 89
imp 1532 23881
all 23882
spec 1083 17 3331
spec 23883 5 23884
spec 23855 1 23885
mp 1041 23886 3331
mp 1080 23828 23887
intro 23888
mp 23827 3331 23889
intro 23890
gen 23891
mp 1086 3331 23892
intro 23893
dne 23894
intro 23895
gen 23896
mp 23815 23824 23897
gen 23898
mp 1089 23810 23899
intro 23900
s 8027
+ 23902 1
= 23903 20160
imp 23904 89
all 23905
imp 23906 89
+ 20165 8027
= 17 23908
imp 23909 89
all 23910
imp 23911 89
imp 23912 89
imp 23907 23913
imp 23914 89
imp 23915 89
imp 20661 23916
imp 23917 89
imp 23918 89
imp 804 23919
imp 23920 89
imp 23921 89
all 23922
imp 23923 89
imp 23924 89
all 23925
imp 23926 89
s 8131
+ 23928 1
= 23929 20756
imp 23930 89
all 23931
imp 23932 89
+ 20761 8131
= 17 23934
imp 23935 89
all 23936
imp 23937 89
imp 23938 89
imp 23933 23939
imp 23940 89
imp 23941 89
imp 20753 23942
imp 23943 89
imp 23944 89
imp 804 23945
imp 23946 89
imp 23947 89
all 23948
imp 23949 89
imp 23950 89
all 23951
imp 23952 89
imp 2116 355
imp 15662 23954
all 23955
all 23956
imp 23957 89
imp 23941 23958
imp 23959 89
imp 23960 89
all 23961
imp 23962 89
imp 23963 89
all 23964
imp 15693 18765
all 23966
all 23967
imp 23968 89
imp 20861 23969
imp 23970 89
imp 23971 89
all 23972
imp 23973 89
imp 23974 89
all 23975
imp 23976 89
imp 17282 355
imp 713 23978
all 23979
all 23980
imp 23981 89
imp 709 23982
imp 23983 89
imp 23984 89
all 23985
imp 23986 89
imp 23987 89
all 23988
imp 23989 89
all 23990
all 23991
spec 745 5 3331
spec 23992 1 23993
spec 743 313 23994
spec 23977 2289 23995
s 9614
+ 23997 1
= 23998 20848
imp 23999 89
all 24000
imp 24001 89
+ 20853 9614
= 17 24003
imp 24004 89
all 24005
imp 24006 89
imp 24007 89
imp 24002 24008
imp 24009 89
imp 24010 89
imp 20845 24011
imp 24012 89
imp 24013 89
imp 804 24014
imp 24015 89
imp 24016 89
all 24017
imp 24018 89
imp 24019 89
all 24020
imp 24021 89
imp 15728 2942
all 24023
all 24024
* 549 753
s 24026
+ 24027 1
s 2946
* 24029 5
s 24030
= 24028 24031
imp 24032 89
all 24033
imp 24034 89
* 1 24031
+ 24036 24026
= 17 24037
imp 24038 89
all 24039
imp 24040 89
imp 24041 89
imp 24035 24042
imp 24043 89
imp 24044 89
imp 24025 24045
imp 24046 89
imp 24047 89
imp 804 24048
imp 24049 89
imp 24050 89
all 24051
imp 24052 89
imp 24053 89
all 24054
imp 24055 89
= 127 797
imp 24057 89
all 24058
imp 24059 89
imp 24060 89
imp 795 24061
imp 24062 89
= 394 821
imp 24064 89
all 24065
imp 24066 89
imp 24067 89
imp 819 24068
imp 24069 89
imp 15681 24070
imp 15693 24071
all 24072
all 24073
= 127 24003
imp 24075 89
all 24076
imp 24077 89
imp 24078 89
imp 24002 24079
imp 24080 89
imp 24081 89
imp 24074 24082
imp 24083 89
imp 24084 89
imp 24063 24085
imp 24086 89
imp 24087 89
all 24088
imp 24089 89
spec 24054 5 3331
spec 24088 1 3331
= 789 12124
imp 24093 89
all 24094
imp 24095 89
+ 16592 51
= 142 24097
imp 24098 89
all 24099
imp 24100 89
imp 24101 89
imp 24096 24102
imp 24103 89
= 246 1042
imp 24105 89
all 24106
imp 24107 89
= 246 3391
imp 24109 89
all 24110
imp 24111 89
* 51 142
s 24113
= 7 24114
imp 24115 89
all 24116
imp 24117 89
* 1 24114
+ 24119 5
= 394 24120
imp 24121 89
all 24122
imp 24123 89
imp 24124 89
imp 24118 24125
imp 24126 89
imp 24127 16574
imp 24112 24128
spec 23956 0 3331
spec 24129 51 24130
spec 250 394 3331
mp 24108 24131 24132
mp 24104 24133 3331
mp 804 3331 24134
* 813 394
s 24136
= 1505 24137
imp 24138 89
all 24139
imp 24140 89
* 1 24137
+ 24142 1503
= 542 24143
imp 24144 89
all 24145
imp 24146 89
imp 24147 89
imp 24141 24148
imp 24149 89
= 3646 2946
imp 24151 89
all 24152
imp 24153 89
= 2455 3935
imp 24155 89
all 24156
imp 24157 89
* 2454 542
s 24159
= 7 24160
imp 24161 89
all 24162
imp 24163 89
* 1 24160
+ 24165 5
= 549 24166
imp 24167 89
all 24168
imp 24169 89
imp 24170 89
imp 24164 24171
imp 24172 89
* 2454 142
s 24174
= 7 24175
imp 24176 89
all 24177
imp 24178 89
* 1 24175
+ 24180 5
= 394 24181
imp 24182 89
all 24183
imp 24184 89
imp 24185 89
imp 24179 24186
imp 24187 89
imp 24173 24188
imp 24158 24189
imp 729 2116
imp 15728 24191
all 24192
spec 24193 6 3331
spec 24190 22816 24194
= 2455 6
imp 24196 89
all 24197
imp 24198 89
imp 6529 24199
spec 190 6 3331
spec 24200 549 24201
mp 1617 24202 3331
mp 24154 24195 24203
= 812 24160
imp 24205 89
all 24206
imp 24207 89
+ 24165 810
= 549 24209
imp 24210 89
all 24211
imp 24212 89
imp 24213 89
imp 24208 24214
imp 24215 89
imp 1935 24216
imp 4632 24217
* 813 549
s 24219
= 2929 24220
imp 24221 89
all 24222
imp 24223 89
* 1 24220
+ 24225 2927
= 720 24226
imp 24227 89
all 24228
imp 24229 89
imp 24230 89
imp 24224 24231
imp 24232 89
imp 729 24233
imp 2925 24234
all 24235
spec 24236 5 3331
spec 24218 1 24237
mp 1617 24238 3331
all 24193
imp 17156 763
all 24241
all 24242
imp 654 1935
imp 15689 24244
imp 24243 24245
= 184 6712
imp 24247 89
all 24248
imp 24249 89
imp 1913 729
imp 24250 24251
all 24252
all 24253
imp 2116 729
imp 15728 24255
imp 24254 24256
all 24257
imp 15614 762
imp 541 24259
all 24260
all 24261
imp 558 762
imp 770 24263
imp 24262 24264
all 24265
all 24266
imp 15772 15505
imp 541 24268
all 24269
all 24270
imp 4237 1913
imp 770 24272
imp 24271 24273
all 24274
all 24275
all 24276
imp 15794 558
imp 541 24278
all 24279
all 24280
imp 777 15614
imp 770 24282
imp 24281 24283
all 24284
all 24285
all 24286
all 24287
= 4294 755
imp 24289 89
all 24290
imp 24291 89
imp 24292 89
imp 752 24293
imp 24294 89
imp 24295 558
imp 541 24296
all 24297
all 24298
= 900 551
imp 24300 89
all 24301
imp 24302 89
imp 24303 89
imp 548 24304
imp 24305 89
imp 777 24306
imp 770 24307
imp 24299 24308
all 24309
all 24310
all 24311
all 24312
all 24313
spec 786 394 3331
spec 24314 142 24315
spec 24288 127 24316
spec 24277 17 24317
spec 24267 3391 24318
spec 24258 5 24319
spec 24246 1 24320
mp 24240 24321 3331
mp 15662 24322 3331
mp 355 24323 3331
mp 2116 24239 24324
mp 24150 24204 24325
intro 24326
mp 1617 24327 16299
mp 1517 3331 24328
intro 24329
* 17 809
s 24331
+ 24332 1
* 3640 142
s 24334
= 24333 24335
imp 24336 89
all 24337
imp 24338 89
* 1 24335
+ 24340 24331
= 394 24341
imp 24342 89
all 24343
imp 24344 89
imp 24345 89
imp 24339 24346
imp 24347 89
s 3935
* 24349 142
s 24350
= 812 24351
imp 24352 89
all 24353
imp 24354 89
* 1 24351
+ 24356 810
= 394 24357
imp 24358 89
all 24359
imp 24360 89
imp 24361 89
imp 24355 24362
imp 24363 89
= 5167 19030
imp 24365 89
all 24366
imp 24367 89
+ 19035 549
= 142 24369
imp 24370 89
all 24371
imp 24372 89
imp 24373 89
imp 24368 24374
imp 24375 89
= 5340 19057
imp 24377 89
all 24378
imp 24379 89
+ 19062 720
= 394 24381
imp 24382 89
all 24383
imp 24384 89
imp 24385 89
imp 24380 24386
imp 24387 89
imp 19082 22093
imp 24388 24389
spec 19114 542 19115
spec 24390 1 24391
* 2946 394
s 24393
= 5167 24394
imp 24395 89
all 24396
imp 24397 89
* 1 24394
+ 24399 549
= 542 24400
imp 24401 89
all 24402
imp 24403 89
imp 24404 89
imp 24398 24405
imp 24406 89
* 3935 542
s 24408
= 7 24409
imp 24410 89
all 24411
imp 24412 89
* 1 24409
+ 24414 5
= 549 24415
imp 24416 89
all 24417
imp 24418 89
imp 24419 89
imp 24413 24420
imp 24421 89
imp 24422 19082
imp 18028 24423
spec 24193 549 3331
spec 24424 542 24425
mp 18023 24426 18052
mp 24407 24427 3331
mp 24376 24392 24428
mp 19043 24429 19119
subst 24364 542 1 24430 3331
subst 24348 549 5 16477 24431
mp 1517 3331 24432
intro 24433
mp 16075 24330 24434
intro 24435
dne 24436
intro 24437
intro 24438
gen 24439
gen 24440
mp 20753 3331 24441
mp 23941 24442 3331
intro 24443
mp 23944 24135 24444
intro 24445
mp 23947 24092 24446
intro 24447
mp 24090 24091 24448
intro 24449
intro 24450
mp 23957 3331 3331
intro 24452
intro 24453
mp 23959 3331 24454
intro 24455
dne 24456
mp 23957 24451 24457
intro 24458
mp 23941 3331 3331
intro 24460
intro 24461
mp 23959 3331 24462
intro 24463
dne 24464
mp 23941 24459 24465
intro 24466
mp 23960 24467 3331
mp 24056 3331 24468
intro 24469
gen 24470
mp 23962 3331 24471
intro 24472
dne 24473
mp 24022 3331 24474
intro 24475
gen 24476
mp 23965 23996 24477
intro 24478
dne 24479
intro 24480
mp 709 3331 3331
intro 24482
intro 24483
mp 1031 3331 24484
intro 24485
dne 24486
mp 709 24481 24487
intro 24488
mp 1029 3331 3331
intro 24490
intro 24491
mp 1031 3331 24492
intro 24493
dne 24494
mp 1029 24489 24495
intro 24496
mp 1032 3331 3331
intro 24498
intro 24499
mp 1034 3331 24500
intro 24501
dne 24502
mp 1032 24497 24503
intro 24504
mp 1034 3331 21348
intro 24506
dne 24507
mp 804 24505 24508
intro 24509
mp 1035 24510 3331
mp 23953 3331 24511
intro 24512
gen 24513
mp 1037 3331 24514
intro 24515
dne 24516
mp 23927 3331 24517
intro 24518
gen 24519
mp 1040 3331 24520
intro 24521
dne 24522
intro 24523
gen 24524
gen 24525
gen 24526
mp 1084 23901 24527
intro 24528
= 51 797
imp 24530 89
all 24531
imp 24532 89
imp 24533 89
imp 795 24534
imp 24535 89
= 51 348
imp 24537 89
all 24538
imp 24539 89
imp 24540 89
imp 337 24541
imp 24542 89
s 8060
+ 24544 1
= 24545 815
imp 24546 89
all 24547
imp 24548 89
+ 820 8060
= 51 24550
imp 24551 89
all 24552
imp 24553 89
imp 24554 89
imp 24549 24555
imp 24556 89
imp 24543 24557
imp 978 24558
all 24559
all 24560
imp 24536 89
imp 24561 24562
imp 24563 89
imp 24564 89
imp 24536 24565
imp 24566 89
imp 24567 89
all 24568
imp 24569 89
spec 1007 51 3331
s 2414
= 789 24572
imp 24573 89
all 24574
imp 24575 89
* 1 24572
+ 24577 51
= 51 24578
imp 24579 89
all 24580
imp 24581 89
imp 24582 89
imp 24576 24583
imp 24584 89
* 183 51
s 24586
= 7 24587
imp 24588 89
all 24589
imp 24590 89
* 1 24587
+ 24592 5
= 51 24593
imp 24594 89
all 24595
imp 24596 89
imp 24597 89
imp 24591 24598
imp 24599 89
+ 12260 1
* 813 51
s 24602
= 24601 24603
imp 24604 89
all 24605
imp 24606 89
* 1 24603
+ 24608 8059
= 51 24609
imp 24610 89
all 24611
imp 24612 89
imp 24613 89
imp 24607 24614
imp 24615 89
imp 24600 24616
imp 978 24617
all 24618
all 24619
imp 24585 89
imp 24620 24621
imp 24622 89
imp 24623 89
imp 24585 24624
imp 24625 89
spec 24568 51 3331
= 11117 24572
spec 24574 0 3331
= 1 24572
= 24572 1
= 24572 208
refl 24572
law 24633
subst 24632 2414 51 11185 24634
subst 24631 788 11121 11137 24635
subst 24630 24572 11121 24636 24634
subst 11120 11121 24572 24637 11148
mp 24628 24629 24638
intro 24639
mp 24576 3331 24640
* 0 24572
+ 24642 51
= 51 24643
spec 24580 0 3331
= 1 24643
= 24643 1
+ 0 51
spec 3 51 3331
= 24643 11255
= 24642 1
* 0 11121
spec 49 11121 3331
= 24642 48
refl 24642
law 24655
subst 24654 24572 11121 24636 24656
subst 24651 24652 0 24653 24657
refl 24643
law 24659
subst 24650 24642 0 24658 24660
subst 24647 24648 51 24649 24661
subst 24646 24643 51 24662 24660
mp 24644 24645 24663
intro 24664
mp 24582 24641 24665
intro 24666
mp 24585 3331 24667
mp 24620 3331 18669
mp 24585 24669 24667
intro 24670
mp 24623 24668 24671
intro 24672
mp 24626 24627 24673
intro 24674
mp 24570 24571 24675
intro 24676
gen 24677
mp 1010 24529 24678
intro 24679
imp 10897 897
all 24681
imp 1886 960
all 24683
all 24684
imp 24685 89
all 24686
imp 24687 89
imp 24688 89
all 24689
imp 24690 89
imp 24682 24691
imp 970 24692
all 24693
imp 10911 3202
all 24695
imp 978 3151
all 24697
all 24698
imp 24699 89
all 24700
imp 24701 89
imp 24702 89
all 24703
imp 24704 89
imp 24696 24705
ind 970
imp 18624 894
imp 978 24708
all 24709
all 24710
imp 24711 89
all 24712
imp 24713 89
spec 24703 0 3331
imp 18647 3199
imp 978 24716
all 24717
all 24718
spec 24712 0 3331
mp 24719 24720 18669
intro 24721
mp 24714 24715 24722
intro 24723
intro 24724
mp 24706 24707 24725
imp 3150 89
all 24727
imp 24728 89
imp 317 24729
spec 24730 1 3331
mp 10897 24731 18680
intro 24732
gen 24733
mp 899 3331 24734
imp 355 6004
imp 1046 24736
all 24737
all 24738
imp 24739 89
all 24740
imp 24741 89
imp 24742 89
all 24743
imp 24744 89
imp 355 6025
imp 15671 24746
all 24747
all 24748
imp 24749 89
all 24750
imp 24751 89
imp 24752 89
all 24753
imp 24754 89
imp 959 89
all 24756
imp 24757 89
imp 1890 24758
spec 24759 17 3331
mp 18738 24760 18744
imp 355 4397
imp 15662 24762
all 24763
all 24764
imp 24765 89
all 24766
imp 24767 89
imp 24768 89
all 24769
imp 24770 89
imp 355 4565
imp 15693 24772
all 24773
all 24774
imp 24775 89
all 24776
imp 24777 89
imp 24778 89
all 24779
imp 24780 89
imp 355 4736
imp 15728 24782
all 24783
all 24784
imp 24785 89
all 24786
imp 24787 89
imp 24788 89
all 24789
imp 24790 89
imp 15681 4565
imp 15693 24792
all 24793
all 24794
imp 24795 89
all 24796
imp 24797 89
spec 24789 5 3331
spec 24796 1 3331
imp 6766 4560
imp 24801 89
imp 24802 89
all 24803
imp 24804 89
imp 1750 24805
imp 4632 24806
imp 762 4736
imp 2925 24808
all 24809
spec 24810 5 3331
spec 24807 1 24811
mp 1617 24812 3331
mp 558 24813 18992
intro 24814
mp 1617 24815 16299
mp 4397 3331 24816
intro 24817
+ 591 4539
= 4538 24819
imp 24820 89
all 24821
imp 24822 89
imp 24823 89
all 24824
imp 24825 89
imp 4551 4603
all 24827
imp 24828 89
imp 16134 24829
imp 24830 89
imp 24831 89
imp 24826 24832
imp 24833 89
imp 24834 89
imp 6366 24835
imp 24836 89
imp 24837 89
all 24838
imp 24839 89
imp 6708 4522
all 24841
all 24842
imp 24843 6728
imp 24844 89
imp 24845 89
imp 804 24846
imp 24847 89
imp 24848 89
all 24849
imp 24850 89
imp 24851 89
all 24852
imp 24853 89
imp 24854 4560
imp 24855 89
imp 24856 89
all 24857
imp 24858 89
subst 24859 142 1 19120 3331
subst 24840 549 5 16477 24860
mp 4397 3331 24861
intro 24862
mp 16075 24818 24863
intro 24864
dne 24865
intro 24866
intro 24867
gen 24868
gen 24869
mp 24765 24800 24870
intro 24871
mp 24798 24799 24872
intro 24873
intro 24874
mp 18768 24875 19142
intro 24876
mp 1635 24877 19150
intro 24878
mp 18771 24879 3331
mp 24791 3331 24880
intro 24881
gen 24882
mp 18773 3331 24883
intro 24884
dne 24885
mp 24781 3331 24886
intro 24887
gen 24888
mp 18776 18827 24889
intro 24890
dne 24891
mp 24771 3331 24892
intro 24893
gen 24894
mp 3425 24761 24895
intro 24896
dne 24897
mp 24755 3331 24898
intro 24899
gen 24900
mp 965 3331 24901
intro 24902
dne 24903
mp 24745 3331 24904
intro 24905
gen 24906
mp 968 24735 24907
intro 24908
dne 24909
intro 24910
intro 24911
gen 24912
mp 24694 24726 24913
gen 24914
gen 24915
gen 24916
mp 974 24680 24917
intro 24918
imp 1750 89
all 24920
imp 762 89
all 24922
imp 24923 89
= 809 348
imp 24925 89
all 24926
imp 24927 89
imp 24928 89
imp 337 24929
imp 24930 89
imp 24931 89
all 24932
imp 24933 89
all 24934
spec 365 542 3331
spec 24935 394 24936
spec 24924 5 24937
* 591 542
s 24939
= 184 24940
imp 24941 89
all 24942
imp 24943 89
* 1 24940
+ 24945 17
= 549 24946
imp 24947 89
all 24948
imp 24949 89
imp 24950 89
imp 24944 24951
imp 24952 89
= 7 24940
imp 24954 89
all 24955
imp 24956 89
+ 24945 5
= 549 24958
imp 24959 89
all 24960
imp 24961 89
imp 24962 89
imp 24957 24963
imp 24964 89
imp 24965 119
imp 24953 24966
* 593 549
s 24968
= 184 24969
imp 24970 89
all 24971
imp 24972 89
* 1 24969
+ 24974 17
= 720 24975
imp 24976 89
all 24977
imp 24978 89
imp 24979 89
imp 24973 24980
imp 24981 89
= 7 24969
imp 24983 89
all 24984
imp 24985 89
+ 24974 5
= 720 24987
imp 24988 89
all 24989
imp 24990 89
imp 24991 89
imp 24986 24992
imp 24993 89
imp 24994 119
imp 24982 24995
all 24996
imp 15443 119
imp 17701 24998
all 24999
all 25000
= 809 492
imp 25002 89
all 25003
imp 25004 89
imp 25005 89
imp 490 25006
imp 25007 89
= 809 647
imp 25009 89
all 25010
imp 25011 89
imp 25012 89
imp 646 25013
imp 25014 89
imp 25015 119
imp 25008 25016
all 25017
all 25018
all 25019
spec 660 394 3331
spec 25020 142 25021
spec 25001 17 25022
spec 24997 1 25023
spec 24967 5 25024
imp 4651 24965
imp 3059 25026
imp 713 24251
all 25028
spec 25029 17 3331
spec 25027 1 25030
mp 2086 25031 3331
mp 1750 25032 3331
mp 2103 25025 25033
mp 21247 25034 3331
subst 4651 1 5 25035 3331
mp 4628 3331 25036
intro 25037
gen 25038
mp 24921 24938 25039
intro 25040
dne 25041
intro 25042
intro 25043
intro 25044
gen 25045
gen 25046
gen 25047
gen 25048
gen 25049
gen 25050
gen 25051
mp 787 24919 25052
intro 25053
imp 393 298
imp 259 25055
all 25056
+ 6492 1
= 25058 5
imp 25059 89
all 25060
imp 25061 89
imp 25062 89
imp 25057 25063
imp 25064 89
imp 25065 89
imp 259 25066
imp 25067 89
imp 25068 89
all 25069
+ 542 127
+ 25071 1
= 25072 5
imp 25073 89
all 25074
imp 25075 89
imp 25076 89
imp 301 25077
imp 25078 89
imp 25079 89
imp 259 25080
imp 25081 89
imp 25082 89
all 25083
imp 25084 89
spec 311 128 3331
spec 25085 5 25086
imp 1484 15579
imp 25088 89
imp 25089 89
all 25090
imp 25091 89
imp 25092 89
all 25093
imp 25094 89
imp 729 680
imp 713 25096
all 25097
all 25098
imp 25099 89
all 25100
imp 7265 298
imp 259 25102
all 25103
imp 762 680
imp 808 25105
all 25106
all 25107
imp 25108 89
all 25109
imp 25110 89
imp 6811 25111
imp 25104 25112
imp 259 25113
imp 1913 680
imp 541 25115
all 25116
all 25117
imp 25118 89
all 25119
imp 25120 89
imp 6822 25121
imp 301 25122
imp 259 25123
all 25124
imp 16200 680
imp 541 25126
all 25127
all 25128
imp 25129 89
all 25130
imp 25131 89
imp 7392 25132
imp 301 25133
imp 259 25134
all 25135
all 25136
spec 693 142 3331
spec 25137 127 25138
spec 25125 17 25139
spec 25114 1 25140
mp 259 25141 3331
mp 25057 25142 3331
= 4081 6492
imp 25144 89
all 25145
imp 25146 89
= 6683 25071
imp 25148 89
all 25149
imp 25150 89
imp 25076 6811
imp 25151 25152
spec 6825 6491 6826
spec 25153 1 25154
= 6491 6491
spec 25145 5 3331
mp 25156 25157 6502
intro 25158
mp 25147 25155 25159
mp 25062 25160 3331
mp 4089 25143 25161
imp 3466 15591
imp 25163 89
imp 25164 89
all 25165
imp 25166 89
imp 25167 89
all 25168
imp 25169 89
s 12184
= 592 25171
imp 25172 89
all 25173
imp 25174 89
* 1 25171
+ 25176 142
= 5 25177
imp 25178 89
all 25179
imp 25180 89
imp 25181 89
imp 25175 25182
imp 25183 89
= 142 2109
imp 25185 89
all 25186
imp 25187 89
imp 25188 89
imp 2107 25189
imp 25190 89
= 127 2109
imp 25192 89
all 25193
imp 25194 89
imp 25195 89
imp 2107 25196
imp 25197 89
imp 25191 25198
imp 808 25199
all 25200
all 25201
imp 25202 89
imp 25184 25203
imp 25204 89
imp 25205 89
all 25206
imp 7265 446
imp 259 25208
all 25209
imp 21974 527
imp 259 25211
all 25212
= 184 17070
imp 25214 89
all 25215
imp 25216 89
+ 17075 17
= 5 25218
imp 25219 89
all 25220
imp 25221 89
imp 25222 89
imp 25217 25223
imp 25224 89
= 394 551
imp 25226 89
all 25227
imp 25228 89
imp 25229 89
imp 548 25230
imp 25231 89
imp 25232 565
imp 1617 25233
all 25234
all 25235
imp 25236 89
imp 25225 25237
imp 25238 89
imp 25239 89
all 25240
imp 25241 89
imp 294 25242
imp 25213 25243
imp 523 25244
imp 294 398
imp 259 25246
all 25247
= 5 21240
imp 25249 89
all 25250
imp 25251 89
imp 25252 89
imp 21239 25253
imp 25254 89
= 542 722
imp 25256 89
all 25257
imp 25258 89
imp 25259 89
imp 719 25260
imp 25261 89
= 127 722
imp 25263 89
all 25264
imp 25265 89
imp 25266 89
imp 719 25267
imp 25268 89
imp 25262 25269
imp 541 25270
all 25271
all 25272
imp 25273 89
imp 25255 25274
imp 25275 89
imp 25276 89
all 25277
imp 25278 89
imp 393 25279
imp 25248 25280
imp 389 25281
all 25282
spec 581 1 3331
spec 580 5 25284
spec 25283 127 25285
spec 25245 17 25286
mp 255 25287 3331
mp 25210 25288 3331
= 25072 17
imp 25290 89
all 25291
imp 25292 89
= 128 25071
imp 25294 89
all 25295
imp 25296 89
+ 549 142
= 143 25298
imp 25299 89
all 25300
imp 25301 89
+ 25298 1
= 25303 5
imp 25304 89
all 25305
imp 25306 89
imp 25307 665
imp 25302 25308
spec 4092 6492 4093
spec 25309 5 25310
= 6552 6492
spec 25295 394 3331
spec 20401 394 20402
mp 25312 25313 25314
intro 25315
mp 25297 25311 25316
mp 25293 25317 3331
mp 132 25289 25318
imp 3387 15615
all 25320
all 25321
imp 25322 89
imp 19575 25323
imp 25324 89
imp 25325 89
all 25326
imp 25327 89
imp 25328 89
all 25329
imp 25330 89
spec 25329 1 3331
imp 762 25198
imp 808 25333
all 25334
all 25335
imp 25336 89
imp 25184 25337
imp 25338 89
spec 25165 17 3331
mp 25184 3331 3331
= 394 1928
imp 25342 89
all 25343
imp 25344 89
imp 25345 89
imp 1926 25346
imp 25347 89
= 142 1928
imp 25349 89
all 25350
imp 25351 89
imp 25352 89
imp 1926 25353
imp 25354 89
imp 25348 25355
imp 4185 25356
= 394 722
imp 25358 89
all 25359
imp 25360 89
imp 25361 89
imp 719 25362
imp 25363 89
imp 25262 25364
imp 3387 25365
all 25366
spec 25367 5 3331
spec 25357 1 25368
mp 808 25369 3331
imp 1784 25348
imp 4185 25371
imp 15614 25262
imp 3387 25373
all 25374
spec 25375 5 3331
spec 25372 1 25376
mp 808 25377 3331
mp 762 25378 3331
mp 25191 25370 25379
intro 25380
intro 25381
gen 25382
gen 25383
mp 25336 25341 25384
intro 25385
mp 25339 25340 25386
intro 25387
mp 25167 25332 25388
intro 25389
intro 25390
mp 25202 3331 3331
intro 25392
intro 25393
mp 25204 3331 25394
intro 25395
dne 25396
mp 25202 25391 25397
intro 25398
intro 25341
intro 25400
mp 25204 3331 25401
intro 25402
dne 25403
mp 25184 25399 25404
intro 25405
mp 25205 25406 3331
mp 25331 3331 25407
intro 25408
gen 25409
mp 25207 25319 25410
intro 25411
dne 25412
mp 25170 3331 25413
intro 25414
gen 25415
mp 25101 25162 25416
intro 25417
dne 25418
intro 25419
mp 25062 3331 3331
intro 25421
intro 25422
mp 25064 3331 25423
intro 25424
dne 25425
mp 25062 25420 25426
intro 25427
mp 25057 3331 3331
intro 25429
intro 25430
mp 25064 3331 25431
intro 25432
dne 25433
mp 25057 25428 25434
intro 25435
mp 25065 3331 3331
intro 25437
intro 25438
mp 25067 3331 25439
intro 25440
dne 25441
mp 25065 25436 25442
intro 25443
mp 25067 3331 10853
intro 25445
dne 25446
mp 259 25444 25447
intro 25448
mp 25068 25449 3331
mp 25095 3331 25450
intro 25451
gen 25452
mp 25070 25087 25453
intro 25454
dne 25455
gen 25456
gen 25457
gen 25458
gen 25459
mp 746 25054 25460
intro 25461
imp 729 25198
imp 2090 25463
all 25464
all 25465
imp 25466 89
all 25467
imp 25468 89
imp 294 25469
all 25470
spec 25470 5 3331
mp 8536 25472 8558
intro 25473
imp 16666 25463
all 25475
all 25476
imp 25477 89
all 25478
imp 25479 89
imp 453 25480
imp 25470 25481
all 25482
imp 978 681
all 25484
all 25485
imp 25486 89
all 25487
imp 25488 89
imp 6469 25489
ind 25470
imp 2116 18624
imp 978 25492
all 25493
all 25494
spec 25487 0 3331
mp 25495 25496 18669
intro 25497
intro 25498
mp 25490 25491 25499
mp 294 3331 3331
imp 762 565
imp 1886 25502
all 25503
all 25504
imp 25505 89
all 25506
imp 25507 89
imp 1935 89
all 25509
spec 18439 5 18452
imp 1913 25269
imp 1046 25512
all 25513
all 25514
imp 25515 89
all 25516
imp 25517 89
= 184 16162
imp 25519 89
all 25520
imp 25521 89
+ 16167 17
= 5 25523
imp 25524 89
all 25525
imp 25526 89
imp 25527 89
imp 25522 25528
imp 25529 89
imp 25364 25269
imp 713 25531
all 25532
all 25533
imp 25534 89
imp 25530 25535
imp 25536 89
imp 25537 89
all 25538
imp 7265 1682
imp 259 25540
all 25541
* 593 542
s 25543
= 184 25544
imp 25545 89
all 25546
imp 25547 89
* 1 25544
+ 25549 17
= 5 25550
imp 25551 89
all 25552
imp 25553 89
imp 25554 89
imp 25548 25555
imp 25556 89
= 542 755
imp 25558 89
all 25559
imp 25560 89
imp 25561 89
imp 752 25562
imp 25563 89
= 127 755
imp 25565 89
all 25566
imp 25567 89
imp 25568 89
imp 752 25569
imp 25570 89
imp 25564 25571
imp 808 25572
all 25573
all 25574
imp 25575 89
imp 25557 25576
imp 25577 89
imp 25578 89
all 25579
imp 25580 89
imp 7265 25581
imp 25542 25582
imp 8699 25583
imp 294 3185
imp 259 25585
all 25586
= 5 4621
imp 25588 89
all 25589
imp 25590 89
imp 25591 89
imp 4620 25592
imp 25593 89
= 549 1906
imp 25595 89
all 25596
imp 25597 89
imp 25598 89
imp 1904 25599
imp 25600 89
= 127 1906
imp 25602 89
all 25603
imp 25604 89
imp 25605 89
imp 1904 25606
imp 25607 89
imp 25601 25608
imp 541 25609
all 25610
all 25611
imp 25612 89
imp 25594 25613
imp 25614 89
imp 25615 89
all 25616
imp 25617 89
imp 21974 25618
imp 25587 25619
imp 3367 25620
all 25621
imp 17255 565
imp 541 25623
all 25624
all 25625
imp 25626 89
imp 537 25627
imp 25628 89
imp 25629 89
all 25630
imp 25631 89
imp 294 25632
imp 530 25633
imp 523 25634
all 25635
all 25636
spec 581 5 3331
spec 25637 127 25638
spec 25622 17 25639
spec 25584 1 25640
mp 389 25641 3331
= 8 549
imp 25643 89
all 25644
imp 25645 89
imp 25646 1682
imp 259 25647
spec 25648 1 3331
mp 259 25649 3331
= 143 542
imp 25651 89
all 25652
imp 25653 89
imp 4089 123
imp 7330 25655
spec 139 127 15258
spec 25656 394 25657
mp 393 25658 3331
mp 25654 25659 3331
mp 21974 25650 25660
intro 25661
intro 25662
gen 25663
mp 401 25642 25664
= 6814 142
imp 25666 89
all 25667
imp 25668 89
imp 7392 123
imp 16294 25670
spec 139 542 15258
spec 25671 127 25672
= 8 720
imp 25674 89
all 25675
imp 25676 89
imp 4484 25677
= 8 753
imp 25679 89
all 25680
imp 25681 89
imp 762 25682
all 25683
= 8 809
imp 25685 89
all 25686
imp 25687 89
imp 24931 25688
all 25689
all 25690
spec 586 542 3331
spec 25691 394 25692
spec 25684 17 25693
spec 25678 1 25694
mp 1935 25695 3331
mp 25646 25673 25696
mp 25669 25697 3331
mp 393 25665 25698
imp 15614 25571
imp 15671 25700
all 25701
all 25702
imp 25703 89
all 25704
imp 25705 89
spec 25704 1 3331
= 542 15436
imp 25708 89
all 25709
imp 25710 89
imp 25711 89
imp 15434 25712
imp 25713 89
= 142 15436
imp 25715 89
all 25716
imp 25717 89
imp 25718 89
imp 15434 25719
imp 25720 89
imp 25714 25721
imp 5990 25722
= 394 1906
imp 25724 89
all 25725
imp 25726 89
imp 25727 89
imp 1904 25728
imp 25729 89
imp 25601 25730
imp 1617 25731
all 25732
spec 25733 5 3331
spec 25723 1 25734
mp 713 25735 3331
imp 16105 25714
imp 5990 25737
imp 15772 25601
imp 1617 25739
all 25740
spec 25741 5 3331
spec 25738 1 25742
mp 713 25743 3331
mp 1913 25744 3331
mp 25364 25736 25745
intro 25746
spec 15921 394 15922
spec 11073 394 11074
mp 1046 25749 3331
mp 3980 25748 25750
mp 17454 25751 3331
mp 713 25747 25752
mp 25269 3331 25753
intro 25754
* 6 720
s 25756
= 184 25757
imp 25758 89
all 25759
imp 25760 89
* 1 25757
+ 25762 17
= 142 25763
imp 25764 89
all 25765
imp 25766 89
imp 25767 89
imp 25761 25768
imp 25769 89
subst 1125 5 394 3331 6496
= 7 17496
imp 25772 89
all 25773
imp 25774 89
+ 17501 5
= 809 25776
imp 25777 89
all 25778
imp 25779 89
imp 25780 89
imp 25775 25781
imp 25782 89
* 3391 720
s 25784
= 7 25785
imp 25786 89
all 25787
imp 25788 89
* 1 25785
+ 25790 5
= 142 25791
imp 25792 89
all 25793
imp 25794 89
imp 25795 89
imp 25789 25796
imp 25797 89
= 3454 17519
imp 25799 89
all 25800
imp 25801 89
+ 17524 394
= 2926 25803
imp 25804 89
all 25805
imp 25806 89
imp 25807 89
imp 25802 25808
imp 25809 89
imp 17532 18060
imp 25810 25811
= 184 17994
imp 25813 89
all 25814
imp 25815 89
+ 17999 17
= 900 25817
imp 25818 89
all 25819
imp 25820 89
imp 25821 89
imp 25816 25822
imp 25823 89
= 7 17994
imp 25825 89
all 25826
imp 25827 89
+ 17999 5
= 900 25829
imp 25830 89
all 25831
imp 25832 89
imp 25833 89
imp 25828 25834
imp 25835 89
imp 25836 119
imp 25824 25837
all 25838
= 184 16136
imp 25840 89
all 25841
imp 25842 89
+ 16141 17
= 3006 25844
imp 25845 89
all 25846
imp 25847 89
imp 25848 89
imp 25843 25849
imp 25850 89
imp 16149 119
imp 25851 25852
all 25853
all 25854
= 4294 492
imp 25856 89
all 25857
imp 25858 89
imp 25859 89
imp 490 25860
imp 25861 89
= 4294 647
imp 25863 89
all 25864
imp 25865 89
imp 25866 89
imp 646 25867
imp 25868 89
imp 25869 119
imp 25862 25870
all 25871
all 25872
all 25873
spec 660 753 3331
spec 25874 720 25875
spec 25855 394 25876
spec 25839 127 25877
spec 25812 1 25878
mp 17509 25879 3331
mp 25783 25880 3331
subst 25798 127 1 25881 3331
intro 25882
= 184 16304
imp 25884 89
all 25885
imp 25886 89
+ 16309 17
= 2926 25888
imp 25889 89
all 25890
imp 25891 89
imp 25892 89
imp 25887 25893
imp 25894 89
subst 3693 394 5 25771 3695
subst 25895 5 394 25896 3331
mp 25783 25883 25897
subst 25770 394 5 25771 25898
mp 25269 3331 25899
intro 25900
mp 17454 25755 25901
intro 25902
dne 25903
intro 25904
intro 25905
gen 25906
gen 25907
mp 25515 25707 25908
intro 25909
intro 25910
mp 25534 3331 3331
intro 25912
intro 25913
mp 25536 3331 25914
intro 25915
dne 25916
mp 25534 25911 25917
intro 25918
mp 25530 3331 3331
intro 25920
intro 25921
mp 25536 3331 25922
intro 25923
dne 25924
mp 25530 25919 25925
intro 25926
mp 25537 25927 3331
mp 25706 3331 25928
intro 25929
gen 25930
mp 25539 25699 25931
intro 25932
dne 25933
mp 25518 3331 25934
intro 25935
gen 25936
mp 25510 25511 25937
intro 25938
dne 25939
mp 25508 3331 25940
intro 25941
gen 25942
mp 25468 25501 25943
intro 25944
dne 25945
intro 25946
imp 201 123
imp 12673 25948
spec 139 208 15258
spec 25949 17 25950
spec 117 1 3331
mp 117 25951 25952
mp 453 25953 3331
mp 294 25947 25954
intro 25955
intro 25956
gen 25957
mp 25483 25500 25958
mp 25471 25474 25959
intro 25960
intro 25961
intro 25962
gen 25963
gen 25964
gen 25965
gen 25966
mp 694 25462 25967
intro 25968
+ 500 5
= 25970 394
imp 25971 89
all 25972
imp 25973 89
imp 25974 89
imp 646 25975
imp 25976 89
+ 500 17
= 25978 394
imp 25979 89
all 25980
imp 25981 89
imp 25982 89
imp 490 25983
imp 25984 89
= 695 16162
imp 25986 89
all 25987
imp 25988 89
* 16162 1
+ 25990 127
= 25991 542
imp 25992 89
all 25993
imp 25994 89
imp 25995 89
imp 25989 25996
imp 25997 89
+ 25990 5
= 25999 542
imp 26000 89
all 26001
imp 26002 89
imp 26003 89
imp 16166 26004
imp 26005 89
imp 26006 1324
imp 25998 26007
* 25544 1
+ 26009 17
= 26010 549
imp 26011 89
all 26012
imp 26013 89
imp 26014 89
imp 25548 26015
imp 26016 89
= 7 25544
imp 26018 89
all 26019
imp 26020 89
+ 26009 5
= 26022 549
imp 26023 89
all 26024
imp 26025 89
imp 26026 89
imp 26021 26027
imp 26028 89
imp 26029 119
imp 26017 26030
all 26031
= 617 720
imp 26033 89
all 26034
imp 26035 89
imp 26036 89
imp 616 26037
imp 26038 89
= 319 720
imp 26040 89
all 26041
imp 26042 89
imp 26043 89
imp 317 26044
imp 26045 89
imp 26046 119
imp 26039 26047
all 26048
all 26049
spec 636 142 3331
spec 26050 332 26051
spec 26032 5 26052
spec 26008 1 26053
imp 16175 26006
* 544 1
+ 26056 5
= 26057 549
imp 26058 89
all 26059
imp 26060 89
imp 26061 89
imp 548 26062
imp 26063 89
imp 558 26064
all 26065
= 720 348
imp 26067 89
all 26068
imp 26069 89
imp 26070 89
imp 337 26071
imp 26072 89
= 339 720
imp 26074 89
all 26075
imp 26076 89
imp 26077 89
imp 337 26078
imp 26079 89
imp 26073 26080
all 26081
all 26082
spec 641 142 3331
spec 26083 127 26084
spec 26066 17 26085
spec 26055 5 26086
mp 499 26087 3331
mp 25985 26054 26088
spec 26055 1 26086
mp 654 26090 3331
mp 25977 26089 26091
intro 26092
intro 26093
gen 26094
gen 26095
gen 26096
gen 26097
gen 26098
mp 661 25969 26099
intro 26100
mp 337 3331 3331
intro 26102
intro 26103
mp 354 3331 26104
intro 26105
dne 26106
mp 337 3331 26107
mp 352 3331 3331
intro 26109
intro 26110
mp 354 3331 26111
intro 26112
dne 26113
spec 25980 1 3331
* 458 5
+ 26116 17
= 26117 1
subst 1751 142 348 3331 4141
= 26117 42
= 500 491
spec 66 333 3331
spec 26121 1 26122
refl 339
law 26124
subst 26120 338 347 26123 26125
subst 26118 348 142 26119 26126
mp 340 26115 26127
intro 26128
mp 25982 3331 26129
intro 26130
gen 26131
mp 351 26114 26132
intro 26133
dne 26134
mp 343 26108 26135
intro 26136
intro 26137
gen 26138
gen 26139
gen 26140
gen 26141
mp 642 26101 26142
intro 26143
imp 603 89
all 26145
+ 598 17
= 599 26147
= 9481 9459
imp 26149 1815
spec 22088 17 22089
spec 26150 598 26151
+ 11429 142
= 26153 1
* 593 1
+ 26155 127
+ 11429 127
= 26156 26157
= 592 1042
imp 26159 89
all 26160
imp 26161 89
+ 833 127
= 26163 542
+ 26155 142
= 26165 542
imp 26166 219
imp 26164 26167
imp 26162 26168
= 3454 3391
imp 26170 89
all 26171
imp 26172 89
+ 1621 142
= 26174 549
* 1042 1
+ 26176 394
= 26177 549
imp 26178 219
imp 26175 26179
imp 26173 26180
all 26181
= 5009 2946
imp 26183 89
all 26184
imp 26185 89
+ 3392 394
= 26187 720
* 3391 1
+ 26189 17
= 26190 720
imp 26191 219
imp 26188 26192
imp 26186 26193
all 26194
all 26195
= 592 3935
imp 26197 89
all 26198
imp 26199 89
+ 2947 127
= 26201 753
* 2946 1
+ 26203 17
= 26204 753
imp 26205 219
imp 26202 26206
imp 26200 26207
all 26208
all 26209
all 26210
all 22020
spec 611 394 3331
spec 26212 142 26213
spec 26211 17 26214
spec 26196 127 26215
spec 26182 1 26216
spec 26169 5 26217
mp 16728 26218 3331
mp 603 26219 3331
mp 600 26220 3331
mp 123 19828 26221
= 26153 542
= 26156 542
imp 26224 294
imp 26223 26225
imp 16997 26226
+ 1621 394
= 26228 549
+ 26176 142
= 26230 549
imp 26231 219
imp 26229 26232
imp 17001 26233
all 26234
= 5167 2946
imp 26236 89
all 26237
imp 26238 89
+ 3392 542
= 26240 720
imp 26241 26192
imp 26239 26242
all 26243
all 26244
spec 26211 127 26214
spec 26245 17 26246
spec 26235 5 26247
spec 26227 1 26248
mp 597 26249 3331
mp 600 26250 3331
mp 603 26251 3331
mp 219 26222 26252
subst 1125 5 1 26253 6496
subst 1698 1 5 26254 3726
refl 26147
law 26256
subst 26158 5 1 26255 26257
= 1 26163
refl 602
law 26260
subst 26259 602 394 3331 26261
subst 7301 602 26147 26258 26262
subst 26154 394 26147 26263 3331
mp 26148 26152 26264
mp 3096 3331 26265
intro 26266
gen 26267
mp 26146 3331 26268
intro 26269
dne 26270
mp 37 3331 26271
intro 26272
gen 26273
mp 620 3331 26274
intro 26275
dne 26276
intro 26277
mp 628 3331 3331
intro 26279
intro 26280
mp 630 3331 26281
intro 26282
dne 26283
mp 628 26278 26284
intro 26285
mp 317 3331 3331
intro 26287
intro 26288
mp 630 3331 26289
intro 26290
dne 26291
mp 317 26286 26292
intro 26293
mp 631 26294 3331
intro 26295
mp 621 3331 3331
intro 26297
intro 26298
mp 623 3331 26299
intro 26300
dne 26301
mp 621 26296 26302
intro 26303
intro 23762
intro 26305
mp 623 3331 26306
intro 26307
dne 26308
mp 616 26304 26309
intro 26310
mp 624 26311 3331
intro 26312
intro 26313
gen 26314
gen 26315
gen 26316
gen 26317
mp 637 26144 26318
intro 26319
s 26153
+ 26321 1
= 26322 26153
imp 26323 89
all 26324
imp 26325 89
spec 196 599 3331
+ 26163 1
= 26328 26153
imp 26329 89
all 26330
imp 26331 89
= 26322 26163
imp 26333 89
all 26334
imp 26335 89
+ 21274 394
s 26337
+ 26338 1
+ 11442 142
= 26339 26340
imp 26341 89
all 26342
imp 26343 89
+ 26340 1
= 26345 5
imp 26346 89
all 26347
imp 26348 89
= 26339 5
imp 26350 89
all 26351
imp 26352 89
imp 26349 26353
imp 26344 26354
* 3391 142
+ 26356 542
s 26357
+ 26358 1
= 26359 17
imp 26360 89
all 26361
imp 26362 89
= 26359 5
imp 26364 89
all 26365
imp 26366 89
imp 123 26367
imp 26363 26368
all 26369
s 599
spec 140 26371 3331
spec 26370 602 26372
spec 26355 599 26373
+ 11429 593
+ 26375 1
= 26376 26163
imp 26377 89
all 26378
imp 26379 89
= 26322 26375
imp 26381 89
all 26382
imp 26383 89
+ 21274 1042
= 26339 26385
imp 26386 89
all 26387
imp 26388 89
+ 26385 1
= 26390 5
imp 26391 89
all 26392
imp 26393 89
imp 26394 26353
imp 26389 26395
+ 598 591
spec 26370 26397 26372
spec 26396 602 26398
+ 11429 591
+ 26400 1
= 26401 26375
imp 26402 89
all 26403
imp 26404 89
= 26322 26400
imp 26406 89
all 26407
imp 26408 89
+ 21274 593
= 26339 26410
imp 26411 89
all 26412
imp 26413 89
+ 26410 1
= 26415 5
imp 26416 89
all 26417
imp 26418 89
imp 26419 26353
imp 26414 26420
+ 598 313
spec 26370 26422 26372
spec 26421 26397 26423
= 26371 26422
= 26321 1
imp 26426 26353
spec 125 26371 3331
spec 26427 26422 26428
= 1 26400
addS 598 127
law 26431
refl 26422
law 26433
subst 26430 26422 26371 26432 26434
mp 26425 26429 26435
mp 26409 26424 26436
= 11430 11429
imp 26438 89
all 26439
imp 26440 89
+ 21274 1
= 26442 21274
imp 26443 89
all 26444
imp 26445 89
+ 21274 5
= 26415 26447
imp 26448 89
all 26449
imp 26450 89
imp 7260 26451
imp 26446 26452
+ 26356 1
= 26454 26356
imp 26455 89
all 26456
imp 26457 89
+ 26356 17
+ 26459 1
+ 26356 5
= 26460 26461
imp 26462 89
all 26463
imp 26464 89
imp 123 26465
imp 26458 26466
all 26467
+ 24393 1
= 26469 127
imp 26470 89
all 26471
imp 26472 89
+ 24393 17
+ 26474 1
= 26475 150
imp 26476 89
all 26477
imp 26478 89
imp 123 26479
imp 26473 26480
all 26481
all 26482
spec 159 598 3331
spec 26483 598 26484
spec 26468 313 26485
spec 26453 591 26486
spec 107 598 3331
mp 26441 26487 26488
mp 597 26489 3331
mp 26405 26437 26490
mp 26384 26399 26491
+ 833 1
= 26493 26163
imp 26494 89
all 26495
imp 26496 89
= 26376 833
imp 26498 89
all 26499
imp 26500 89
= 26390 11442
imp 26502 89
all 26503
imp 26504 89
= 11443 5
imp 26506 89
all 26507
imp 26508 89
imp 26509 26394
imp 26505 26510
+ 26356 3391
+ 26512 1
= 26513 17
imp 26514 89
all 26515
imp 26516 89
= 26513 5
imp 26518 89
all 26519
imp 26520 89
imp 123 26521
imp 26517 26522
all 26523
spec 140 26397 3331
spec 26524 601 26525
spec 26511 602 26526
* 593 183
+ 26528 1
= 26529 833
imp 26530 89
all 26531
imp 26532 89
= 26376 26528
imp 26534 89
all 26535
imp 26536 89
* 1042 313
= 26390 26538
imp 26539 89
all 26540
imp 26541 89
+ 26538 1
= 26543 5
imp 26544 89
all 26545
imp 26546 89
imp 26547 26394
imp 26542 26548
* 591 6
spec 26524 26550 26525
spec 26549 601 26551
= 26397 26550
= 26375 1
imp 26554 26394
spec 125 26397 3331
spec 26555 26550 26556
= 1 26528
mulS 591 5
law 26559
refl 26550
law 26561
subst 26558 26550 26397 26560 26562
mp 26553 26557 26563
mp 26537 26552 26564
= 26543 1621
imp 26566 89
all 26567
imp 26568 89
imp 6529 26569
imp 17513 26570
= 12479 3392
imp 26572 89
all 26573
imp 26574 89
imp 123 26575
imp 17517 26576
all 26577
= 5340 127
imp 26579 89
all 26580
imp 26581 89
* 2946 17
+ 26583 1
= 26584 163
imp 26585 89
all 26586
imp 26587 89
imp 123 26588
imp 26582 26589
all 26590
all 26591
spec 172 591 3331
spec 26592 591 26593
spec 26578 6 26594
spec 26571 1 26595
mp 21273 26596 21307
mp 201 26597 3331
mp 26533 26565 26598
mp 26501 26527 26599
= 602 602
spec 26495 17 3331
mp 26601 26602 26261
intro 26603
mp 26497 26600 26604
mp 26380 26492 26605
mp 26336 26374 26606
= 602 599
= 26163 1
imp 26609 26349
spec 125 602 3331
spec 26610 599 26611
= 1 26153
refl 599
law 26614
subst 26613 599 394 3331 26615
subst 26609 394 599 26616 3331
mp 26608 26612 26617
mp 26332 26607 26618
mp 26326 26327 26619
intro 26620
mp 201 26621 15394
intro 26622
dne 26623
intro 26624
intro 26625
intro 26626
gen 26627
gen 26628
gen 26629
gen 26630
gen 26631
gen 26632
mp 612 26320 26633
intro 26634
mp 219 19224 23518
imp 1324 136
spec 125 5 3331
spec 26637 1 26638
subst 1698 1 5 3331 3726
mp 119 26639 26640
mp 123 3331 26641
intro 26642
mp 1706 26636 26643
intro 26644
gen 26645
gen 26646
mp 590 26635 26647
intro 26648
+ 5 347
= 26650 142
spec 7328 347 3331
* 5 458
+ 17 26653
= 26654 1
spec 13494 347 13495
subst 26655 348 142 26119 26656
mp 26651 26652 26657
intro 26658
mp 7330 3331 26659
intro 26660
gen 26661
mp 351 26114 26662
intro 26663
dne 26664
intro 26665
gen 26666
gen 26667
gen 26668
gen 26669
mp 587 26649 26670
intro 26671
* 2045 1
* 16162 17
s 26674
= 26673 26675
imp 26676 89
all 26677
imp 26678 89
imp 1276 26679
all 26680
imp 26681 89
all 26682
imp 219 398
imp 259 26684
all 26685
* 4207 1
* 1922 17
s 26688
= 26687 26689
imp 26690 89
all 26691
imp 26692 89
imp 453 26693
all 26694
imp 26695 89
all 26696
imp 26697 89
imp 26686 26698
imp 389 26699
spec 472 17 3331
spec 26700 5 26701
mp 523 26702 3331
mp 530 26703 3331
+ 16167 127
= 5 26705
imp 26706 89
all 26707
imp 26708 89
imp 26709 89
imp 25989 26710
imp 26711 89
imp 729 25269
imp 713 26713
all 26714
all 26715
imp 26716 89
imp 26712 26717
imp 26718 89
imp 26719 89
all 26720
imp 26721 89
s 26116
* 457 394
+ 26724 17
* 26723 26725
+ 394 26726
= 26727 492
imp 26728 89
all 26729
imp 26730 89
imp 26731 89
imp 490 26732
imp 26733 89
* 25544 127
s 26735
* 25543 549
+ 26737 142
* 26736 26738
+ 549 26739
= 26740 551
imp 26741 89
all 26742
imp 26743 89
imp 26744 89
imp 548 26745
imp 26746 89
imp 558 26747
imp 541 26748
all 26749
all 26750
imp 26751 89
imp 26734 26752
imp 26753 89
s 338
* 332 142
+ 26756 5
* 26755 26757
+ 142 26758
spec 26720 26759 3331
= 25 457
imp 26761 89
all 26762
imp 26763 89
spec 6546 332 6547
= 143 457
imp 26766 89
all 26767
imp 26768 89
imp 4089 136
imp 21970 26770
spec 15270 127 15271
spec 26771 332 26772
mp 1841 26773 3331
+ 24113 1
= 26775 457
imp 26776 89
all 26777
imp 26778 89
= 143 24113
imp 26780 89
all 26781
imp 26782 89
* 51 394
= 4081 26784
imp 26785 89
all 26786
imp 26787 89
+ 26784 1
= 26789 5
imp 26790 89
all 26791
imp 26792 89
imp 26793 4089
imp 26788 26794
spec 7290 12123 7291
spec 26795 332 26796
= 127 12123
spec 23395 12123 23396
= 1 24113
spec 56 127 3331
refl 12123
law 26802
subst 26800 12123 127 26801 26803
mp 26798 26799 26804
mp 26783 26797 26805
= 26789 598
imp 26807 89
all 26808
imp 26809 89
imp 4089 26810
imp 21934 26811
= 246 593
imp 26813 89
all 26814
imp 26815 89
+ 12063 1
= 26817 833
imp 26818 89
all 26819
imp 26820 89
imp 123 26821
imp 26816 26822
all 26823
= 26817 163
imp 26825 89
all 26826
imp 26827 89
imp 123 26828
imp 523 26829
all 26830
all 26831
spec 172 51 3331
spec 26832 183 26833
spec 26824 127 26834
spec 26812 127 26835
spec 250 17 3331
mp 21930 26836 26837
spec 107 127 3331
mp 11778 26838 26839
mp 26779 26806 26840
mp 26769 26774 26841
mp 26764 26765 26842
mp 490 3331 26843
* 1 26757
+ 26845 142
* 26846 333
+ 26847 5
= 26759 26848
spec 26729 26846 3331
s 500
* 26851 26725
+ 394 26852
* 1 26725
+ 26854 394
* 26855 458
+ 26856 17
= 26853 26857
s 25990
* 16161 542
+ 26860 5
* 26859 26861
+ 542 26862
* 1 26861
+ 26864 542
* 26865 16162
+ 26866 5
= 26863 26867
all 26868
s 26009
* 25543 17
+ 26871 5
* 26870 26872
+ 17 26873
* 1 26872
+ 26875 17
* 26876 25544
+ 26877 5
= 26874 26878
all 26879
all 26880
spec 485 332 3331
spec 26881 142 26882
spec 26869 5 26883
spec 26858 1 26884
mp 26849 26850 26885
intro 26886
mp 26731 26844 26887
intro 26888
mp 26734 3331 26889
= 26056 26739
imp 26891 89
all 26892
imp 26893 89
* 1737 1
= 26895 5
imp 26896 89
all 26897
imp 26898 89
+ 720 5
= 26900 4621
imp 26901 89
all 26902
imp 26903 89
imp 26904 89
imp 4620 26905
imp 26906 89
imp 26899 26907
imp 4628 26908
+ 26860 127
* 26675 26910
= 184 4638
imp 26912 89
all 26913
imp 26914 89
+ 4643 17
= 753 26916
imp 26917 89
all 26918
imp 26919 89
imp 26920 89
imp 26915 26921
imp 26922 89
* 4638 1
= 26924 5
imp 26925 89
all 26926
imp 26927 89
+ 753 5
= 26929 26916
imp 26930 89
all 26931
imp 26932 89
imp 26933 89
imp 26915 26934
imp 26935 89
imp 26928 26936
imp 26923 26937
all 26938
= 184 1771
imp 26940 89
all 26941
imp 26942 89
+ 1776 17
= 809 26944
imp 26945 89
all 26946
imp 26947 89
imp 26948 89
imp 26943 26949
imp 26950 89
* 1771 1
= 26952 5
imp 26953 89
all 26954
imp 26955 89
+ 809 5
= 26957 26944
imp 26958 89
all 26959
imp 26960 89
imp 26961 89
imp 26943 26962
imp 26963 89
imp 26956 26964
imp 26951 26965
all 26966
all 26967
= 2926 492
imp 26969 89
all 26970
imp 26971 89
imp 26972 89
imp 490 26973
imp 26974 89
+ 2926 5
= 26976 492
imp 26977 89
all 26978
imp 26979 89
imp 26980 89
imp 490 26981
imp 26982 89
imp 504 26983
imp 26975 26984
all 26985
all 26986
all 26987
spec 518 542 3331
spec 26988 394 26989
spec 26968 5 26990
spec 26939 1 26991
spec 26909 26911 26992
mp 558 26993 3331
= 26056 26736
imp 26995 89
all 26996
imp 26997 89
* 1042 549
s 26999
* 27000 142
s 27001
= 26895 27002
imp 27003 89
all 27004
imp 27005 89
* 27002 5
= 26895 27007
imp 27008 89
all 27009
imp 27010 89
imp 27006 27011
= 26924 17
imp 27013 89
all 27014
imp 27015 89
= 26924 69
imp 27017 89
all 27018
imp 27019 89
imp 27016 27020
all 27021
spec 279 2045 3331
spec 27022 26675 27023
spec 27012 26910 27024
* 15472 1
= 27026 27002
imp 27027 89
all 27028
imp 27029 89
imp 2033 27030
spec 27031 5 3331
mp 541 27032 3331
mp 26998 27025 27033
mp 26894 26994 27034
intro 27035
intro 27036
gen 27037
gen 27038
mp 26751 26890 27039
intro 27040
mp 26754 26760 27041
intro 27042
mp 26722 3331 27043
intro 27044
gen 27045
mp 26683 26704 27046
intro 27047
dne 27048
intro 27049
intro 27050
intro 27051
gen 27052
gen 27053
gen 27054
gen 27055
mp 582 26672 27056
intro 27057
mp 490 3331 3331
intro 27059
intro 27060
mp 498 3331 27061
intro 27062
dne 27063
mp 490 3331 27064
mp 496 3331 3331
intro 27066
intro 27067
mp 498 3331 27068
intro 27069
dne 27070
= 7307 26705
imp 27072 89
all 27073
imp 27074 89
= 25990 17
imp 27076 89
all 27077
+ 549 127
+ 25549 142
= 27079 27080
imp 27081 89
all 27082
imp 27083 89
* 8 16162
+ 27085 127
= 7307 27086
spec 27082 8 3331
* 18 25544
+ 27089 142
= 9459 27090
* 5 16162
+ 27092 127
refl 542
law 27094
subst 1785 542 27093 3331 27095
* 17 25544
+ 27097 142
+ 27098 1
= 27099 27090
* 25544 5
= 1 27101
refl 25990
law 27103
subst 27102 25990 17 3331 27104
subst 1105 17 25990 27105 7272
+ 27098 27101
= 27107 1
* 1 8102
* 5 8102
+ 979 127
+ 27110 27111
+ 5 27112
+ 8332 27113
+ 27109 27114
+ 1 27115
= 1 27090
= 27090 1
+ 27110 979
+ 5 27119
+ 8332 27120
+ 27109 27121
+ 1 27122
+ 27123 127
* 5 8168
* 17 8168
+ 27126 10063
+ 17 27127
+ 1361 27128
+ 27125 27129
+ 5 27130
+ 27131 142
= 27132 1
+ 27122 127
+ 1 27134
+ 27130 142
+ 5 27136
= 27137 8
= 27136 1
+ 27121 127
+ 27109 27140
+ 27129 142
+ 27125 27142
+ 27125 1
= 27143 27144
= 27142 1
+ 27120 127
+ 8332 27147
+ 27128 142
+ 1361 27149
= 27150 10001
= 27149 1
+ 27119 127
+ 5 27153
+ 27127 142
+ 17 27155
= 27156 25
+ 27127 1
+ 27126 10064
= 27158 27159
* 127 9405
+ 27161 5
+ 27162 1
+ 27161 8
= 27163 27164
all 27165
spec 23 27110 3331
spec 27166 979 27167
spec 27160 127 27168
refl 27154
law 27170
subst 27157 27153 27112 27169 27171
+ 27128 1
+ 17 27158
= 27173 27174
+ 127 8
= 174 27176
all 27177
spec 23 5 3331
spec 27178 27119 27179
spec 27175 127 27180
subst 27152 27154 27113 27172 27181
refl 27148
law 27183
subst 27151 27147 27113 27182 27184
+ 27129 1
+ 1361 27173
= 27186 27187
+ 15057 1
+ 15056 8
= 27189 27190
all 27191
spec 23 8332 3331
spec 27192 27120 27193
spec 27188 127 27194
subst 27146 27148 27114 27185 27195
refl 27141
law 27197
subst 27145 27140 27114 27196 27198
+ 27130 1
+ 27125 27186
= 27200 27201
* 17 9405
+ 27203 5
+ 27204 1
+ 27203 8
= 27205 27206
all 27207
spec 23 27109 3331
spec 27208 27121 27209
spec 27202 127 27210
subst 27139 27141 27115 27199 27211
refl 27135
law 27213
subst 27138 27134 27115 27212 27214
+ 27131 1
+ 5 27200
= 27216 27217
spec 23 1 3331
spec 22 27122 27219
spec 27218 127 27220
subst 27133 27135 27116 27215 27221
= 27090 9481
= 27089 1
+ 8102 394
+ 51 27225
* 13 27226
+ 8168 542
+ 51 27228
* 23250 27229
= 27230 1
+ 27109 8332
+ 1 27232
+ 27233 27120
+ 27125 1361
+ 5 27235
+ 27236 27128
= 27237 1
+ 27232 27120
+ 1 27239
+ 27235 27128
+ 5 27241
= 27242 8
+ 27235 1
+ 27125 10001
= 27244 27245
spec 27208 8332 27209
spec 27246 27120 27247
refl 27240
law 27249
subst 27243 27239 27122 27248 27250
+ 27236 1
+ 5 27244
= 27252 27253
spec 22 27232 27219
spec 27254 27120 27255
subst 27238 27240 27123 27251 27256
* 1 27226
* 5 27226
+ 27258 27259
* 5 27229
* 17 27229
+ 27261 27262
= 27263 1
+ 27233 27259
+ 27236 27262
= 27266 27252
= 27262 1
* 5 27225
+ 12741 27269
* 17 27228
+ 6582 27271
= 27272 1
+ 5 27269
+ 17 27271
= 27275 25
+ 8168 1
* 17 27277
+ 27126 70
= 27278 27279
spec 13514 8102 13515
spec 27280 394 27281
refl 27274
law 27283
subst 27276 27269 27119 27282 27284
+ 1 27271
= 27272 27286
refl 27270
law 27288
subst 27287 12741 5 10348 27289
subst 27273 27274 27120 27285 27290
spec 13513 27225 13516
subst 27268 27270 27120 27291 27292
refl 27265
law 27294
subst 27267 27259 27120 27293 27295
+ 1 27262
= 27263 27297
= 27261 1
* 1 27225
+ 52 27300
* 5 27228
+ 12741 27302
= 27303 1
+ 1 27300
+ 5 27302
= 27306 8
* 5 27277
+ 27125 59
= 27308 27309
spec 73 8102 12752
spec 27310 394 27311
refl 27305
law 27313
subst 27307 27300 27232 27312 27314
+ 1 27302
= 27303 27316
refl 27301
law 27318
subst 27317 52 1 12745 27319
subst 27304 27305 27233 27315 27320
spec 12751 27225 12753
subst 27299 27301 27233 27321 27322
refl 27260
law 27324
subst 27298 27258 27233 27323 27325
subst 27264 27265 27234 27296 27326
* 23250 1
+ 59 70
= 27328 27329
spec 80 1 3331
spec 79 5 27331
spec 27330 27226 27332
subst 27231 27260 27234 27327 27333
subst 27231 27234 27123 27257 27334
* 13 16162
* 23250 25544
= 27337 27328
= 25544 1
+ 27225 51
+ 27228 51
= 27341 1
+ 51 394
+ 8102 27343
+ 8168 246
+ 51 27277
= 27345 27346
+ 9405 8
+ 9405 1
+ 5 27349
= 27348 27350
all 27351
spec 34 8102 3331
spec 27352 51 27353
spec 27347 394 27354
+ 8102 20433
+ 542 51
+ 8168 27357
= 27358 27277
spec 7338 51 7339
refl 27356
law 27361
subst 27359 20433 27343 27360 27362
+ 27228 1
+ 8168 6683
= 27364 27365
+ 9405 5
+ 27367 1
= 27368 27348
all 27369
spec 23 8102 3331
spec 27370 394 27371
spec 27366 51 27372
subst 27342 27356 27344 27363 27373
subst 27342 27344 27226 27355 27374
s 27225
= 1 27341
+ 27225 0
s 27378
+ 27228 0
s 27380
= 27381 208
add0 27225
law 27383
refl 27379
law 27385
subst 27382 27378 27225 27384 27386
addS 27225 0
law 27388
subst 27342 27379 27376 27387 27389
refl 27340
law 27391
subst 27377 27340 27376 27390 27392
= 25544 208
= 25543 1
* 12393 394
* 27343 542
= 27397 1
+ 394 8102
spec 7338 8102 7339
+ 26784 8102
* 51 542
+ 27402 8168
+ 1 8168
= 27403 27404
spec 56 394 3331
refl 27401
law 27407
subst 27405 26784 394 27406 27408
* 27343 1
+ 55 1194
= 27410 27411
spec 11221 142 11222
spec 27412 394 27413
subst 27398 27401 27399 27409 27414
subst 27398 27399 27225 27400 27415
= 25543 10033
= 593 1
= 1 20433
= 20433 1
= 20022 208
refl 12426
law 27422
subst 27421 9920 142 6499 27423
addS 142 0
law 27425
subst 27420 12426 591 27424 27426
refl 12422
law 27428
subst 27419 12422 591 27427 27429
subst 27418 12422 12393 20436 27430
refl 16161
law 27432
subst 27417 591 12393 27431 27433
subst 27395 27396 27225 27416 27434
refl 16162
law 27436
subst 27394 16161 27225 27435 27437
subst 27339 27376 27340 27393 27438
subst 27339 27340 27226 27375 27439
refl 27336
law 27441
subst 27338 16162 27226 27440 27442
= 27089 25549
refl 27085
law 27445
subst 27444 8 13 23272 27446
subst 27224 27336 27227 27443 27447
subst 27224 27227 27123 27335 27448
refl 27086
law 27450
subst 27223 27085 27123 27449 27451
subst 27118 27124 27116 27222 27452
subst 27117 27086 27116 27453 27451
+ 27113 27233
+ 10063 142
+ 27126 27456
+ 17 27457
+ 27458 27236
= 27459 1
+ 8332 27112
+ 27109 27461
+ 1 27462
+ 5 27463
+ 1361 27457
+ 27125 27465
+ 5 27466
+ 17 27467
= 27468 1
+ 5 27462
+ 1 27470
+ 17 27466
+ 5 27472
= 27473 8
= 27472 1
+ 5 27461
+ 27109 27476
+ 17 27465
+ 27125 27478
= 27479 27144
+ 17 10001
+ 1361 25
= 27481 27482
+ 5 128
= 27176 27484
all 27485
spec 34 5 3331
spec 27486 8332 27487
spec 27483 27112 27488
refl 27477
law 27490
subst 27480 27476 27114 27489 27491
+ 17 27144
+ 27125 25
= 27493 27494
spec 27486 27109 27487
spec 27495 27461 27496
subst 27475 27477 27115 27492 27497
refl 27471
law 27499
subst 27474 27470 27115 27498 27500
spec 27486 1 27487
spec 32 27462 27502
subst 27469 27471 27116 27501 27503
+ 27112 27233
+ 5 27505
+ 27457 27236
+ 17 27507
= 27508 25
= 27507 1
+ 8332 27111
+ 27109 27511
+ 1 27512
+ 27110 27513
+ 1361 27456
+ 27125 27515
+ 5 27516
+ 27126 27517
= 27518 1
+ 27110 27512
+ 1 27520
+ 27126 27516
+ 5 27522
= 27523 8
= 27522 1
+ 27110 27511
+ 27109 27526
+ 27126 27515
+ 27125 27528
= 27529 27144
+ 27126 10001
+ 27126 1
+ 1361 27532
= 27531 27533
+ 27161 1
+ 5 27535
= 27164 27536
all 27537
spec 34 27110 3331
spec 27538 8332 27539
spec 27534 27111 27540
refl 27527
law 27542
subst 27530 27526 27461 27541 27543
+ 27126 27144
+ 27125 27532
= 27545 27546
spec 27538 27109 27539
spec 27547 27511 27548
subst 27525 27527 27462 27544 27549
refl 27521
law 27551
subst 27524 27520 27462 27550 27552
+ 27126 8
+ 5 27532
= 27554 27555
spec 27538 1 27539
spec 27556 27512 27557
subst 27519 27521 27463 27553 27558
+ 27111 27233
+ 27110 27560
+ 27456 27236
+ 27126 27562
= 27563 27532
= 27562 1
+ 27109 9999
+ 1 27566
+ 979 27567
+ 27125 14356
+ 5 27569
+ 10063 27570
= 27571 1
+ 979 27566
+ 1 27573
+ 10063 27569
+ 5 27575
= 27576 8
= 27575 1
+ 979 9999
+ 27109 27579
+ 10063 14356
+ 27125 27581
= 27582 27144
+ 10063 10001
+ 1361 10064
= 27584 27585
+ 7766 8
+ 7766 1
+ 5 27588
= 27587 27589
all 27590
spec 34 979 3331
spec 27591 8332 27592
spec 27586 127 27593
refl 27580
law 27595
subst 27583 27579 27511 27594 27596
+ 10063 27144
+ 27125 10064
= 27598 27599
spec 27591 27109 27592
spec 27600 9999 27601
subst 27578 27580 27512 27597 27602
refl 27574
law 27604
subst 27577 27573 27512 27603 27605
+ 10063 8
+ 5 10064
= 27607 27608
spec 27591 1 27592
spec 27609 27566 27610
subst 27572 27574 27513 27606 27611
+ 127 27233
+ 979 27613
+ 142 27236
+ 10063 27615
= 27616 10064
= 27615 1
+ 127 27232
+ 1 27619
+ 142 27235
+ 5 27621
= 27622 8
= 27621 1
+ 27109 10012
+ 27125 10014
= 27626 27144
refl 27625
law 27628
subst 27627 10012 9999 10017 27629
+ 142 27144
+ 27125 143
= 27631 27632
+ 394 8
+ 5 4081
= 27634 27635
all 27636
spec 34 127 3331
spec 27637 27109 27638
spec 27633 8332 27639
subst 27624 27625 27566 27630 27640
refl 27620
law 27642
subst 27623 27619 27566 27641 27643
spec 27637 1 27638
spec 10007 27232 27645
subst 27618 27620 27567 27644 27646
refl 27614
law 27648
subst 27617 27613 27567 27647 27649
+ 27456 1
+ 10063 143
= 27651 27652
+ 15105 1
= 27654 27587
all 27655
spec 23 979 3331
spec 27656 127 27657
spec 27653 27233 27658
subst 27565 27614 27568 27650 27659
subst 27565 27568 27513 27612 27660
refl 27561
law 27662
subst 27564 27560 27513 27661 27663
+ 27457 1
+ 27126 27651
= 27665 27666
spec 27166 27111 27167
spec 27667 27233 27668
subst 27510 27561 27514 27664 27669
subst 27510 27514 27463 27559 27670
refl 27506
law 27672
subst 27509 27505 27463 27671 27673
+ 27458 1
+ 17 27665
= 27675 27676
spec 27178 27112 27179
spec 27677 27233 27678
subst 27460 27506 27464 27674 27679
subst 27460 27464 27116 27504 27680
+ 27113 25990
+ 27458 27101
= 27683 27675
= 27101 1
* 27226 1
* 27229 5
= 27687 1
* 27225 1
+ 55 27689
* 27228 5
+ 790 27691
= 27692 1
+ 1 27689
+ 5 27691
= 27695 8
= 27691 1
+ 8385 1194
* 8168 5
+ 27699 2169
= 27700 1
+ 27109 1194
+ 27125 2169
= 27703 27144
refl 27702
law 27705
subst 27704 1194 8332 10036 27706
= 27700 23538
= 27699 1
* 142 8332
* 394 1361
= 27711 1
* 8358 394
* 979 1
* 5 1194
= 27714 27715
spec 85 142 8455
spec 27716 394 27717
* 1227 394
* 1192 542
= 27720 10033
spec 8333 1 8334
refl 27719
law 27723
subst 27721 1227 8358 27722 27724
= 1 27720
spec 12933 1 12934
spec 8370 394 27727
subst 27726 27719 27710 27728 27724
subst 27712 27719 27713 27725 27729
subst 27712 27713 27109 27718 27730
* 394 2169
= 27732 1194
refl 8386
law 27734
subst 27733 1194 8332 10036 27735
* 8168 1
* 394 2171
= 27737 27738
spec 12933 394 12934
spec 27739 1 27740
subst 27709 8386 27710 27736 27741
subst 27709 27710 27109 27731 27742
refl 27698
law 27744
subst 27708 8385 27109 27743 27745
subst 27701 27702 27232 27707 27746
* 27228 1
+ 27737 2171
= 27748 27749
* 27367 1
* 9405 1
+ 27752 59
= 27751 27753
all 27754
spec 80 8102 3331
spec 27755 394 27756
spec 27750 1 27757
subst 27697 27698 27232 27747 27758
refl 27694
law 27760
subst 27696 27689 27232 27759 27761
+ 1 27691
= 27692 27763
refl 27690
law 27765
subst 27764 55 1 12106 27766
subst 27693 27694 27233 27762 27767
* 27229 1
+ 55 27748
= 27769 27770
spec 11221 27225 11222
spec 27771 1 27772
subst 27688 27690 27233 27768 27773
= 27101 64
subst 27775 16162 27226 27440 27104
subst 27685 27686 27233 27774 27776
refl 27682
law 27778
subst 27684 25990 27233 27777 27779
+ 1 27101
= 27107 27781
= 27098 1
= 27098 9481
= 27097 1
= 27097 70
refl 27092
law 27787
subst 27786 16162 27226 27440 27788
subst 27785 27259 27120 27293 27789
refl 27093
law 27791
subst 27784 27092 27120 27790 27792
subst 27783 27147 27113 27182 27793
+ 27093 25990
refl 27795
law 27796
subst 27782 27093 27113 27794 27797
subst 27108 27682 27455 27780 27798
subst 27108 27455 27116 27681 27799
subst 27108 27116 27086 27454 27800
subst 27100 25990 17 27106 27801
subst 27091 27093 542 27096 27802
mp 27087 27088 27803
intro 27804
mp 27084 3331 27805
intro 27806
gen 27807
mp 27078 3331 27808
intro 27809
dne 27810
mp 27075 3331 27811
intro 27812
gen 27813
mp 495 27071 27814
intro 27815
dne 27816
mp 509 27065 27817
intro 27818
intro 27819
intro 27820
gen 27821
gen 27822
gen 27823
gen 27824
gen 27825
mp 519 27058 27826
intro 27827
* 696 1309
+ 127 27829
= 27830 1
* 17 11616
* 1 27832
+ 17 2291
+ 5 27834
+ 27833 27835
+ 8438 27836
+ 10719 27837
+ 64 27838
* 5 1309
+ 27840 127
* 27841 591
+ 27842 17
= 1 27843
= 27843 1
+ 27833 27834
+ 8438 27846
+ 10719 27847
+ 64 27848
+ 27849 5
* 127 11665
* 5 27851
+ 127 1600
+ 27852 27853
+ 8337 27854
+ 10638 27855
+ 7820 27856
+ 27857 17
= 27858 1
+ 27848 5
+ 64 27860
+ 27856 17
+ 7820 27862
+ 7820 1
= 27863 27864
= 27862 1
+ 27847 5
+ 10719 27867
+ 27855 17
+ 10638 27869
+ 10638 1
= 27870 27871
= 27869 1
+ 27846 5
+ 8438 27874
+ 27854 17
+ 8337 27876
+ 8337 1
= 27877 27878
= 27876 1
+ 27834 5
+ 27833 27881
+ 27853 17
+ 27852 27883
+ 27852 1
= 27884 27885
= 27883 1
+ 5 2291
+ 17 27888
+ 127 25
+ 17 128
= 27890 27891
spec 10008 5 10009
spec 27892 2291 27893
+ 2291 5
+ 17 27895
+ 1600 17
+ 127 27897
= 27898 128
spec 9489 5 9490
refl 27896
law 27901
subst 27899 27895 27888 27900 27902
+ 27853 1
+ 127 9386
= 27904 27905
spec 10026 2291 10027
spec 27906 5 27907
subst 27887 27896 27889 27903 27908
subst 27887 27889 27835 27894 27909
refl 27882
law 27911
subst 27886 27881 27835 27910 27912
+ 27854 1
+ 27852 27904
= 27914 27915
* 142 11759
* 17 27917
+ 27918 5
+ 27919 1
+ 27918 8
= 27920 27921
all 27922
spec 23 27833 3331
spec 27923 27834 27924
spec 27916 5 27925
subst 27880 27882 27836 27913 27926
refl 27875
law 27928
subst 27879 27874 27836 27927 27929
+ 27855 1
+ 8337 27914
= 27931 27932
* 17 8102
+ 27934 5
+ 27935 1
+ 27934 8
= 27936 27937
all 27938
spec 23 8438 3331
spec 27939 27846 27940
spec 27933 5 27941
subst 27873 27875 27837 27930 27942
refl 27868
law 27944
subst 27872 27867 27837 27943 27945
+ 27856 1
+ 10638 27931
= 27947 27948
* 17 1050
+ 27950 5
+ 27951 1
+ 27950 8
= 27952 27953
all 27954
spec 23 10719 3331
spec 27955 27847 27956
spec 27949 5 27957
subst 27866 27868 27838 27946 27958
refl 27861
law 27960
subst 27865 27860 27838 27959 27961
+ 27857 1
+ 7820 27947
= 27963 27964
+ 27895 1
+ 2291 8
= 27966 27967
all 27968
spec 23 64 3331
spec 27969 27848 27970
spec 27965 5 27971
subst 27859 27861 27839 27962 27972
= 27843 42
= 27842 1
+ 8438 17
+ 64 27976
* 27977 12391
+ 8337 127
+ 7820 27979
* 27980 12393
= 27981 1
+ 64 10719
+ 27983 27847
+ 7820 10638
+ 27985 1
+ 7820 27871
= 27986 27987
spec 27969 10719 27970
spec 27988 27847 27989
* 64 12391
* 27976 12391
+ 27991 27992
* 7820 12393
* 27979 12393
+ 27994 27995
= 27996 1
+ 27983 27992
+ 27985 27995
= 27999 27986
= 27995 1
+ 8438 27833
+ 28002 27834
+ 8337 27852
+ 28004 1
+ 8337 27885
= 28005 28006
spec 27939 27833 27940
spec 28007 27834 28008
* 8438 12391
* 17 12391
+ 28010 28011
* 8337 12393
* 127 12393
+ 28013 28014
= 28015 1
+ 28002 28011
+ 28004 28014
= 28018 28005
= 28014 1
+ 6582 2291
+ 6844 1600
= 28022 9465
refl 28021
law 28024
subst 28023 6582 17 6846 28025
* 127 246
+ 6844 268
= 28027 28028
spec 9476 51 9477
spec 28029 127 28030
subst 28020 28021 27834 28026 28031
refl 28017
law 28033
subst 28019 28011 27834 28032 28034
+ 1 28014
= 28015 28036
= 28013 1
* 8438 51
* 8438 127
+ 28039 28040
* 8337 51
* 8337 142
+ 28042 28043
= 28044 1
+ 8438 28040
+ 8337 28043
= 28047 27878
= 28043 1
* 2291 127
* 1 28050
* 1600 142
* 5 28052
= 28053 59
spec 8507 127 8508
refl 28051
law 28056
subst 28054 28050 27832 28055 28057
* 8337 1
* 5 8505
= 28059 28060
spec 85 2291 8455
spec 28061 127 28062
subst 28049 28051 27833 28058 28063
refl 28046
law 28065
subst 28048 28040 27833 28064 28066
+ 1 28043
= 28044 28068
spec 53 8438 3331
refl 28041
law 28071
subst 28069 28039 8438 28070 28072
subst 28045 28046 28002 28067 28073
* 8337 246
+ 28042 28059
= 28075 28076
* 27934 8
* 27934 5
* 27934 1
+ 28079 28080
= 28078 28081
all 28082
spec 74 8438 3331
spec 28083 51 28084
spec 28077 127 28085
subst 28038 28041 28002 28074 28086
refl 28012
law 28088
subst 28037 28010 28002 28087 28089
subst 28016 28017 28003 28035 28090
* 27979 1
+ 28059 268
= 28092 28093
* 27935 1
+ 28080 59
= 28095 28096
all 28097
spec 80 8438 3331
spec 28098 17 28099
spec 28094 12391 28100
subst 28001 28012 28003 28091 28101
subst 28001 28003 27847 28009 28102
refl 27998
law 28104
subst 28000 27992 27847 28103 28105
+ 1 27995
= 27996 28107
= 27994 1
* 64 51
+ 28110 10752
* 7820 51
+ 28112 10644
= 28113 1
+ 64 10752
+ 7820 10644
= 28116 27864
refl 28115
law 28118
subst 28117 10752 10719 10757 28119
+ 1 10644
= 28113 28121
spec 53 64 3331
refl 28111
law 28124
subst 28122 28110 64 28123 28125
subst 28114 28115 27983 28120 28126
* 7820 246
+ 28112 10753
= 28128 28129
* 2291 8
* 2291 5
+ 28132 8477
= 28131 28133
all 28134
spec 74 64 3331
spec 28135 51 28136
spec 28130 127 28137
subst 28109 28111 27983 28127 28138
refl 27993
law 28140
subst 28108 27991 27983 28139 28141
subst 27997 27998 27984 28106 28142
* 27980 1
+ 10753 28092
= 28144 28145
* 27895 1
+ 8477 59
= 28147 28148
all 28149
spec 80 64 3331
spec 28150 27976 28151
spec 28146 12391 28152
subst 27982 27993 27984 28143 28153
subst 27982 27984 27849 27990 28154
* 27977 313
* 27980 591
= 28157 28144
refl 28156
law 28159
subst 28158 313 12391 12439 28160
* 1 591
= 27842 28162
= 27841 1
+ 64 8438
+ 28165 17
+ 7820 8337
+ 28167 1
+ 7820 27878
= 28168 28169
spec 27969 8438 27970
spec 28170 17 28171
= 27841 9459
= 27840 1
* 1 27888
* 5 25
+ 7820 59
= 28176 28177
spec 73 5 12752
spec 28178 2291 28179
= 27840 59
= 1309 1
= 1309 42
refl 475
law 28184
subst 28183 378 2291 8447 28185
subst 28182 27895 27888 27900 28186
refl 478
law 28188
subst 28181 475 27888 28187 28189
subst 28174 28175 28165 28180 28190
refl 479
law 28192
subst 28173 478 28165 28191 28193
subst 28164 28166 27977 28172 28194
refl 480
law 28196
subst 28163 479 27977 28195 28197
subst 27975 28156 27978 28161 28198
subst 27975 27978 27849 28155 28199
refl 481
law 28201
subst 27974 480 27849 28200 28202
subst 27845 27850 27839 27973 28203
subst 27844 481 27839 28204 28202
+ 27833 27888
+ 8438 28206
+ 10719 28207
+ 64 28208
+ 17 28209
+ 17 1600
+ 27852 28211
+ 8337 28212
+ 10638 28213
+ 7820 28214
+ 127 28215
= 28216 1
+ 17 28208
+ 64 28218
+ 127 28214
+ 7820 28220
= 28221 27864
= 28220 1
+ 17 28207
+ 10719 28224
+ 127 28213
+ 10638 28226
= 28227 27871
= 28226 1
+ 17 28206
+ 8438 28230
+ 127 28212
+ 8337 28232
= 28233 27878
= 28232 1
+ 27833 27889
+ 127 28211
+ 27852 28237
= 28238 27885
refl 28236
law 28240
subst 28239 27889 27835 27894 28241
+ 127 27885
+ 27852 128
= 28243 28244
spec 10008 27833 10009
spec 28245 27888 28246
subst 28235 28236 27836 28242 28247
refl 28231
law 28249
subst 28234 28230 27836 28248 28250
+ 127 27878
+ 8337 128
= 28252 28253
spec 10008 8438 10009
spec 28254 28206 28255
subst 28229 28231 27837 28251 28256
refl 28225
law 28258
subst 28228 28224 27837 28257 28259
+ 127 27871
+ 10638 128
= 28261 28262
spec 10008 10719 10009
spec 28263 28207 28264
subst 28223 28225 27838 28260 28265
refl 28219
law 28267
subst 28222 28218 27838 28266 28268
+ 127 27864
+ 7820 128
= 28270 28271
spec 10008 64 10009
spec 28272 28208 28273
subst 28217 28219 27839 28269 28274
= 27830 128
= 27829 1
+ 1 1461
+ 51 28278
* 28279 27888
+ 5 8060
+ 51 28281
* 28282 28211
= 28283 1
+ 10719 28002
+ 64 28285
+ 27888 28286
+ 10638 28004
+ 7820 28288
+ 28211 28289
= 28290 1
+ 27833 2291
+ 8438 28292
+ 10719 28293
+ 64 28294
+ 5 28295
+ 27852 1600
+ 8337 28297
+ 10638 28298
+ 7820 28299
+ 17 28300
= 28301 1
+ 5 28294
+ 64 28303
+ 17 28299
+ 7820 28305
= 28306 27864
= 28305 1
+ 5 28293
+ 10719 28309
+ 17 28298
+ 10638 28311
= 28312 27871
= 28311 1
+ 5 28292
+ 8438 28315
+ 17 28297
+ 8337 28317
= 28318 27878
+ 17 27885
+ 27852 25
= 28320 28321
spec 27486 27833 27487
spec 28322 2291 28323
refl 28316
law 28325
subst 28319 28315 28206 28324 28326
+ 17 27878
+ 8337 25
= 28328 28329
spec 27486 8438 27487
spec 28330 28292 28331
subst 28314 28316 28207 28327 28332
refl 28310
law 28334
subst 28313 28309 28207 28333 28335
+ 17 27871
+ 10638 25
= 28337 28338
spec 27486 10719 27487
spec 28339 28293 28340
subst 28308 28310 28208 28336 28341
refl 28304
law 28343
subst 28307 28303 28208 28342 28344
+ 17 27864
+ 7820 25
= 28346 28347
spec 27486 64 27487
spec 28348 28294 28349
subst 28302 28304 28209 28345 28350
+ 2291 28286
+ 5 28352
+ 1600 28289
+ 17 28354
= 28355 25
= 28354 1
+ 2291 28285
+ 64 28358
+ 1600 28288
+ 7820 28360
= 28361 27864
= 28360 1
+ 2291 28002
+ 10719 28364
+ 1600 28004
+ 10638 28366
= 28367 27871
= 28366 1
+ 2291 27833
+ 8438 28370
+ 1600 27852
+ 8337 28372
= 28373 27878
spec 9489 27833 9490
refl 28371
law 28376
subst 28374 28370 28292 28375 28377
+ 1600 27878
+ 8337 9386
= 28379 28380
+ 8102 8
+ 5 9403
= 28382 28383
all 28384
spec 34 2291 3331
spec 28385 8438 28386
spec 28381 27833 28387
subst 28369 28371 28293 28378 28388
refl 28365
law 28390
subst 28368 28364 28293 28389 28391
+ 1600 27871
+ 10638 9386
= 28393 28394
spec 28385 10719 28386
spec 28395 28002 28396
subst 28363 28365 28294 28392 28397
refl 28359
law 28399
subst 28362 28358 28294 28398 28400
+ 1600 27864
+ 7820 9386
= 28402 28403
spec 28385 64 28386
spec 28404 28285 28405
subst 28357 28359 28295 28401 28406
refl 28353
law 28408
subst 28356 28352 28295 28407 28409
+ 28211 1
+ 17 9386
= 28411 28412
spec 27178 2291 27179
spec 28413 28286 28414
subst 28291 28353 28296 28410 28415
subst 28291 28296 28209 28351 28416
* 51 27888
* 28278 27888
+ 28418 28419
* 51 28211
* 28281 28211
+ 28421 28422
= 28423 1
+ 27888 28419
+ 28211 28422
= 28426 28411
= 28422 1
+ 10719 27833
+ 28165 28429
+ 10638 27852
+ 28167 28431
= 28432 1
+ 8438 28429
+ 64 28434
+ 8337 28431
+ 7820 28436
= 28437 27864
+ 8337 27871
+ 10638 27878
= 28439 28440
+ 27934 1
+ 5 28442
= 27937 28443
all 28444
spec 34 8438 3331
spec 28445 10719 28446
spec 28441 27833 28447
refl 28435
law 28449
subst 28438 28434 28285 28448 28450
spec 28170 28429 28171
subst 28433 28435 28286 28451 28452
* 1461 27888
+ 28175 28454
* 5 28211
* 8060 28211
+ 28456 28457
= 28458 1
+ 28165 28454
+ 28167 28457
= 28461 28168
= 28457 1
* 1461 2291
+ 10730 28464
* 8060 17
* 8060 1600
+ 28466 28467
= 28468 1
+ 10719 28464
+ 10638 28467
= 28471 27871
= 28467 1
* 127 2291
* 1 28474
* 142 1600
* 5 28476
= 28477 59
= 28476 1
* 378 127
* 1308 142
= 28481 8358
refl 28480
law 28483
subst 28482 378 2291 8447 28484
= 1 28481
* 142 268
= 8425 28487
spec 8371 17 8372
spec 28488 127 28489
subst 28486 28480 28474 28490 28484
subst 28479 28480 28050 28485 28491
subst 28479 28050 27832 28055 28492
refl 28475
law 28494
subst 28478 28474 27832 28493 28495
spec 8454 2291 8456
subst 28473 28475 27833 28496 28497
refl 28470
law 28499
subst 28472 28464 27833 28498 28500
+ 1 28467
= 28468 28502
= 28466 1
subst 28504 10724 10719 10729 10731
refl 28465
law 28506
subst 28503 10730 10719 28505 28507
subst 28469 28470 28429 28501 28508
* 8060 25
+ 28466 8452
= 28510 28511
* 2861 8
* 2861 5
* 2861 1
+ 28514 28515
= 28513 28516
all 28517
spec 74 1461 3331
spec 28518 5 28519
spec 28512 2291 28520
subst 28463 28465 28429 28509 28521
refl 28460
law 28523
subst 28462 28454 28429 28522 28524
+ 1 28457
= 28458 28526
refl 28455
law 28528
subst 28527 28175 28165 28180 28529
subst 28459 28460 28430 28525 28530
* 28281 1
+ 59 8452
= 28532 28533
spec 79 1461 27331
spec 28534 27888 28535
subst 28428 28455 28430 28531 28536
subst 28428 28430 28286 28453 28537
refl 28425
law 28539
subst 28427 28419 28286 28538 28540
+ 1 28422
= 28423 28542
= 28421 1
* 51 2291
+ 790 28545
* 51 1600
+ 12063 28547
= 28548 1
+ 5 28545
+ 17 28547
= 28551 25
spec 56 2291 3331
refl 28550
law 28554
subst 28552 28545 2291 28553 28555
+ 1 28547
= 28548 28557
refl 28546
law 28559
subst 28558 790 5 12407 28560
subst 28549 28550 27888 28556 28561
* 51 25
+ 12063 55
= 28563 28564
spec 11201 5 11202
spec 28565 2291 28566
subst 28544 28546 27888 28562 28567
refl 28420
law 28569
subst 28543 28418 27888 28568 28570
subst 28424 28425 28287 28541 28571
* 28282 1
+ 55 28532
= 28573 28574
spec 11221 28278 11222
spec 28575 27888 28576
subst 28284 28420 28287 28572 28577
subst 28284 28287 28209 28417 28578
* 28279 475
* 28282 1309
= 28581 28573
refl 28580
law 28583
subst 28582 475 27888 28187 28584
* 1 1309
= 27829 28586
= 696 1
+ 28278 51
+ 28281 51
= 28590 1
+ 51 1461
+ 1 28592
+ 5 246
= 28594 11169
spec 34 1 3331
spec 33 51 28596
spec 28595 1461 28597
+ 1461 51
+ 1 28599
+ 8060 51
+ 5 28601
= 28602 8
+ 8060 1
+ 1 8060
= 28604 28605
spec 15 1461 3331
spec 28606 51 28607
refl 28600
law 28609
subst 28603 28599 28592 28608 28610
+ 28281 1
+ 5 28604
= 28612 28613
spec 22 1461 27219
spec 28614 51 28615
subst 28591 28600 28593 28611 28616
subst 28591 28593 28279 28598 28617
s 28278
= 1 28590
+ 28278 0
s 28621
+ 28281 0
s 28623
= 28624 208
add0 28278
law 28626
refl 28622
law 28628
subst 28625 28621 28278 28627 28629
addS 28278 0
law 28631
subst 28591 28622 28619 28630 28632
refl 28589
law 28634
subst 28620 28589 28619 28633 28635
= 696 208
= 598 1
* 12391 1
* 12393 5
= 28640 1
+ 55 268
+ 790 1225
= 28643 1
+ 1 268
+ 5 1225
= 28646 8
refl 28645
law 28648
subst 28647 268 1461 8461 28649
+ 1 1225
= 28643 28651
refl 28642
law 28653
subst 28652 55 1 12106 28654
subst 28644 28645 28278 28650 28655
spec 12414 1 12415
subst 28641 28642 28278 28656 28657
= 598 64
refl 318
law 28660
subst 28659 313 12391 12439 28661
subst 28638 28639 28278 28658 28662
refl 474
law 28664
subst 28637 318 28278 28663 28665
subst 28588 28619 28589 28636 28666
subst 28588 28589 28279 28618 28667
refl 476
law 28669
subst 28587 474 28279 28668 28670
subst 28277 28580 28280 28585 28671
subst 28277 28280 28209 28579 28672
refl 477
law 28674
subst 28276 476 28209 28673 28675
subst 27831 28210 27839 28275 28676
subst 27831 27839 481 28205 28677
gen 28678
gen 28679
gen 28680
gen 28681
mp 486 27828 28682
intro 28683
imp 453 26679
all 28685
imp 28686 89
all 28687
imp 28688 89
imp 219 28689
all 28690
spec 28690 1 3331
mp 107 28692 12163
intro 28693
imp 317 26679
all 28695
imp 28696 89
all 28697
imp 28698 89
imp 409 28699
imp 28690 28700
all 28701
imp 10911 464
all 28703
imp 28704 89
all 28705
imp 28706 89
imp 112 28707
ind 28690
s 21979
* 28710 1
* 333 0
s 28712
= 28711 28713
imp 28714 89
all 28715
imp 28716 89
imp 10911 28717
all 28718
spec 28705 0 3331
mp 28719 28720 10927
intro 28721
intro 28722
mp 28708 28709 28723
spec 25949 5 25950
mp 117 28725 25952
mp 409 28726 3331
mp 219 3331 28727
* 25544 17
s 28729
= 26687 28730
imp 28731 89
all 28732
imp 28733 89
imp 1890 28734
all 28735
imp 28736 89
all 28737
imp 28738 89
* 414 5
= 28740 26859
imp 28741 89
all 28742
imp 28743 89
imp 28744 89
all 28745
* 544 5
= 28747 26870
imp 28748 89
all 28749
imp 28750 89
imp 28751 89
all 28752
imp 28753 89
imp 1276 28754
imp 11778 28755
imp 25542 28756
imp 8699 28757
imp 21974 3185
imp 259 28759
all 28760
* 715 5
s 26895
= 28762 28763
imp 28764 89
all 28765
imp 28766 89
imp 28767 89
all 28768
imp 28769 89
imp 409 28770
imp 7330 28771
imp 28761 28772
imp 3367 28773
all 28774
imp 393 874
imp 259 28776
all 28777
* 748 5
* 15430 1
s 28780
= 28779 28781
imp 28782 89
all 28783
imp 28784 89
imp 28785 89
all 28786
imp 28787 89
imp 409 28788
imp 405 28789
imp 28778 28790
imp 3567 28791
all 28792
all 28793
spec 430 127 3331
spec 28794 17 28795
spec 28775 17 28796
spec 28758 5 28797
mp 389 28798 3331
mp 401 28799 3331
mp 8540 28800 11812
mp 770 28801 3331
* 27000 17
s 28803
= 27026 28804
imp 28805 89
all 28806
imp 28807 89
imp 17548 28808
all 28809
imp 28810 89
all 28811
imp 28812 89
* 25757 1
* 25785 17
s 28815
= 28814 28816
imp 28817 89
all 28818
imp 28819 89
imp 2009 28820
all 28821
imp 28822 89
all 28823
imp 28824 89
* 142 28804
+ 28826 17
* 27000 28827
s 28828
= 27026 28829
imp 28830 89
all 28831
imp 28832 89
imp 17548 28833
all 28834
* 17 26859
+ 28836 1
spec 28823 28837 3331
* 748 1
= 28839 5
imp 28840 89
all 28841
imp 28842 89
s 27101
* 26736 28844
* 127 28844
+ 28846 5
* 25544 28847
s 28848
= 1 28829
* 27000 1
s 28851
* 142 28852
+ 28853 1
* 27000 28854
s 28855
* 27002 28852
= 28856 28857
* 25785 1
s 28859
* 5 28860
+ 28861 1
* 25785 28862
s 28863
* 25785 5
s 28865
* 28866 28860
= 28864 28867
all 28868
spec 441 25544 3331
spec 28869 127 28870
spec 28858 5 28871
refl 28849
law 28873
subst 28850 28849 28845 28872 28874
* 27002 28804
= 27026 28876
imp 28877 89
all 28878
imp 28879 89
* 25785 394
s 28881
= 28839 28882
imp 28883 89
all 28884
imp 28885 89
* 28882 5
= 28839 28887
imp 28888 89
all 28889
imp 28890 89
imp 28886 28891
= 26952 17
imp 28893 89
all 28894
imp 28895 89
= 26952 69
imp 28897 89
all 28898
imp 28899 89
imp 28896 28900
all 28901
* 208 542
s 28903
spec 279 28904 3331
spec 28902 26736 28905
spec 28892 28844 28906
= 28814 28882
imp 28908 89
all 28909
imp 28910 89
imp 2033 28911
spec 28912 1 3331
spec 224 142 19223
mp 17548 17549 3331
mp 7265 28914 28915
mp 1938 28916 3331
mp 1317 28913 28917
mp 27030 28907 28918
mp 28880 3331 28919
intro 28920
* 25785 127
s 28922
* 28882 28923
= 28814 28924
imp 28925 89
all 28926
imp 28927 89
subst 1698 1 142 3331 3726
* 1042 720
s 28930
* 28931 1
= 28932 5
imp 28933 89
all 28934
imp 28935 89
* 28844 26736
= 1 28876
* 27002 1
* 1 27002
= 28939 28940
spec 66 26736 3331
spec 28941 28844 28942
refl 28845
law 28944
subst 28938 28845 28937 28943 28945
* 24969 1
= 28947 28804
imp 28948 89
all 28949
imp 28950 89
= 28932 28923
imp 28952 89
all 28953
imp 28954 89
* 28923 5
= 28932 28956
imp 28957 89
all 28958
imp 28959 89
imp 28955 28960
* 3391 753
s 28962
* 28963 1
= 28964 17
imp 28965 89
all 28966
imp 28967 89
= 28964 69
imp 28969 89
all 28970
imp 28971 89
imp 28968 28972
all 28973
spec 279 24940 3331
spec 28974 28844 28975
spec 28961 26736 28976
* 24940 17
= 28978 28844
spec 28949 17 3331
mp 28979 28980 3331
intro 28981
mp 28951 28977 28982
subst 28936 28937 28845 28946 28983
subst 28928 142 1 28929 28984
mp 28880 3331 28985
intro 28986
mp 1938 28921 28987
intro 28988
dne 28989
subst 28843 28845 28849 28875 28990
intro 28991
gen 28992
mp 28835 28838 28993
intro 28994
mp 28825 3331 28995
intro 28996
gen 28997
mp 28743 3331 28998
intro 28999
dne 29000
mp 28813 3331 29001
intro 29002
gen 29003
mp 28746 28802 29004
intro 29005
dne 29006
mp 28739 3331 29007
intro 29008
gen 29009
mp 28688 28728 29010
intro 29011
dne 29012
intro 29013
intro 29014
gen 29015
mp 28702 28724 29016
mp 28691 28694 29017
intro 29018
intro 29019
gen 29020
gen 29021
mp 473 28684 29022
intro 29023
* 17 12211
+ 29025 5
* 127 29026
s 29027
= 29028 1
* 5 2519
* 1 29030
+ 7847 7820
+ 29031 29032
+ 51 29033
s 378
* 29035 12211
= 1 29036
= 29036 1
+ 51 7820
+ 51 7847
* 29039 29040
+ 51 2291
* 29042 12245
= 29043 1
+ 29031 7820
+ 29040 29045
* 5 27832
+ 29047 2291
+ 12245 29048
= 29049 1
+ 7847 29045
+ 51 29051
+ 8059 29048
+ 51 29053
= 29054 246
+ 29047 1
+ 8059 29056
+ 8059 1
+ 29047 29058
= 29057 29059
+ 2289 8
+ 5 12249
= 29061 29062
all 29063
spec 34 7847 3331
spec 29064 29031 29065
spec 29060 7820 29066
refl 29052
law 29068
subst 29055 29051 29033 29067 29069
+ 12245 1
+ 51 29058
= 29071 29072
spec 11171 7847 11172
spec 29073 29045 29074
subst 29050 29052 29034 29070 29075
* 51 29040
* 7820 29040
+ 29077 29078
* 51 12245
* 2291 12245
+ 29080 29081
= 29082 1
+ 29040 29078
+ 12245 29081
= 29085 29071
= 29081 1
+ 7820 29031
+ 2291 1
+ 1 2291
= 29089 29090
spec 15 7820 3331
spec 29091 29031 29092
* 7820 7847
+ 28112 29094
* 2291 51
* 2291 8059
+ 29096 29097
= 29098 1
+ 7820 29094
+ 2291 29097
= 29101 29089
= 29097 1
* 1 2519
* 5 29104
* 5 11616
* 17 29106
= 29107 1
* 64 2519
spec 10755 2519 10756
* 59 2519
* 69 11616
* 1 11616
= 29112 29113
refl 29111
law 29115
subst 29114 59 64 7850 29116
= 1 29112
spec 84 2519 10764
subst 29118 29111 29105 29119 29116
subst 29108 29111 29109 29117 29120
subst 29108 29109 29031 29110 29121
* 17 7847
* 5 29123
* 127 8059
* 17 29125
= 29126 70
= 29125 1
* 7847 17
spec 8484 17 8485
* 70 17
* 163 127
= 29132 1461
refl 29131
law 29134
subst 29133 70 7847 7953 29135
= 1 29132
spec 8351 17 8495
subst 29137 29131 29123 29138 29135
subst 29128 29131 29129 29136 29139
subst 29128 29129 29104 29130 29140
refl 29124
law 29142
subst 29127 29123 29104 29141 29143
spec 10645 7847 10646
subst 29103 29124 29105 29144 29145
subst 29103 29105 29031 29122 29146
refl 29100
law 29148
subst 29102 29094 29031 29147 29149
+ 1 29097
= 29098 29151
spec 53 7820 3331
refl 29095
law 29154
subst 29152 28112 7820 29153 29155
subst 29099 29100 29088 29150 29156
* 2291 246
+ 29096 8477
= 29158 29159
* 1600 8
+ 8339 8505
= 29161 29162
all 29163
spec 74 7820 3331
spec 29164 51 29165
spec 29160 7847 29166
subst 29087 29095 29088 29157 29167
subst 29087 29088 29045 29093 29168
refl 29084
law 29170
subst 29086 29078 29045 29169 29171
+ 1 29081
= 29082 29173
= 29080 1
* 51 7847
+ 2414 29176
* 51 8059
+ 2414 29178
= 29179 1
+ 51 29176
+ 51 29178
= 29182 246
spec 56 7847 3331
refl 29181
law 29185
subst 29183 29176 7847 29184 29186
+ 1 29178
= 29179 29188
refl 29177
law 29190
subst 29189 2414 51 11185 29191
subst 29180 29181 29040 29187 29192
spec 11197 7847 11203
subst 29175 29177 29040 29193 29194
refl 29079
law 29196
subst 29174 29077 29040 29195 29197
subst 29083 29084 29046 29172 29198
* 29042 1
+ 55 8477
= 29200 29201
spec 11221 7820 11222
spec 29202 29040 29203
subst 29044 29079 29046 29199 29204
subst 29044 29046 29034 29076 29205
* 29039 432
* 29042 12211
= 29208 29200
= 12211 1
+ 7847 51
+ 1 8059
= 29058 29212
spec 15 7847 3331
spec 29213 51 29214
s 7847
= 1 12248
= 12248 1
+ 7847 0
s 29219
= 12265 208
add0 7847
law 29222
refl 29220
law 29224
subst 29221 29219 7847 29223 29225
addS 7847 0
law 29227
subst 29218 29220 29216 29226 29228
refl 29211
law 29230
subst 29217 29211 29216 29229 29231
= 12211 208
refl 432
law 29234
subst 29233 70 7847 7953 29235
subst 29210 29216 29211 29232 29236
subst 29210 29211 29040 29215 29237
refl 29207
law 29239
subst 29209 432 29040 29238 29240
* 1 12211
= 29036 29242
= 29035 1
+ 7820 51
spec 29091 51 29092
s 7820
+ 2291 51
= 1 29248
= 29248 1
+ 7820 0
s 29251
+ 2291 0
s 29253
= 29254 208
add0 7820
law 29256
refl 29252
law 29258
subst 29255 29251 7820 29257 29259
addS 7820 0
law 29261
subst 29250 29252 29247 29260 29262
refl 29245
law 29264
subst 29249 29245 29247 29263 29265
= 29035 208
refl 437
law 29268
subst 29267 69 7820 10651 29269
subst 29244 29247 29245 29266 29270
subst 29244 29245 29039 29246 29271
refl 438
law 29273
subst 29243 437 29039 29272 29274
subst 29038 29207 29041 29241 29275
subst 29038 29041 29034 29206 29276
subst 29037 438 29034 29277 29274
+ 29033 51
+ 8059 2291
+ 29047 29280
+ 29281 51
= 29282 1
+ 51 29032
+ 29031 29284
+ 29047 246
+ 51 29056
= 29286 29287
* 17 27851
+ 29289 8
+ 29289 1
+ 5 29291
= 29290 29292
all 29293
spec 34 29031 3331
spec 29294 51 29295
spec 29288 29032 29296
+ 29032 51
+ 29031 29298
+ 29280 51
+ 29047 29300
= 29301 29056
= 29300 1
+ 7847 29039
+ 8059 246
= 29305 29072
spec 29064 51 29065
spec 29306 7820 29307
+ 7847 29245
+ 8059 29248
= 29310 29058
refl 29309
law 29312
subst 29311 29245 29039 29246 29313
+ 29280 1
+ 8059 29089
= 29315 29316
+ 2289 5
+ 29318 1
= 29319 29061
all 29320
spec 23 7847 3331
spec 29321 7820 29322
spec 29317 51 29323
subst 29303 29309 29304 29314 29324
subst 29303 29304 29284 29308 29325
refl 29299
law 29327
subst 29302 29298 29284 29326 29328
+ 29281 1
+ 29047 29315
= 29330 29331
+ 29289 5
+ 29333 1
= 29334 29290
all 29335
spec 23 29031 3331
spec 29336 29032 29337
spec 29332 51 29338
subst 29283 29299 29285 29329 29339
subst 29283 29285 29034 29297 29340
s 29033
= 1 29282
+ 29033 0
s 29344
+ 29281 0
s 29346
= 29347 208
add0 29033
law 29349
refl 29345
law 29351
subst 29348 29344 29033 29350 29352
addS 29033 0
law 29354
subst 29283 29345 29342 29353 29355
refl 29279
law 29357
subst 29343 29279 29342 29356 29358
= 29028 208
= 29027 1
* 1 7820
+ 29362 5
+ 1 29363
* 17 29364
* 5 2291
+ 29366 17
+ 5 29367
* 127 29368
= 29369 1
* 17 29363
+ 70 29371
* 127 29367
+ 163 29373
= 29374 1
+ 7847 29371
+ 8059 29373
= 29377 29058
= 29373 1
* 17 29362
+ 29380 69
* 127 29366
+ 29382 378
= 29383 1
+ 29031 69
+ 29047 378
= 29386 29056
refl 29385
law 29388
subst 29387 69 7820 10651 29389
+ 1 378
= 29383 29391
= 29382 1
* 17 7820
* 1 29394
* 5 28474
= 29396 59
= 28474 1
* 7820 17
spec 10645 17 10646
* 69 17
= 28480 1461
refl 29401
law 29403
subst 29402 69 7820 10651 29404
= 1 28480
spec 10656 17 10657
subst 29406 29401 29394 29407 29404
subst 29398 29401 29399 29405 29408
subst 29398 29399 29030 29400 29409
refl 29395
law 29411
subst 29397 29394 29030 29410 29412
* 7847 7820
spec 8484 7820 8485
* 70 7820
* 163 2291
= 29417 8438
refl 29416
law 29419
subst 29418 70 7847 7953 29420
= 1 29417
spec 8351 7820 8495
subst 29422 29416 29380 29423 29420
subst 29393 29416 29414 29421 29424
subst 29393 29414 29395 29415 29425
subst 29393 29395 29031 29413 29426
refl 29381
law 29428
subst 29392 29380 29031 29427 29429
subst 29384 29385 29045 29390 29430
+ 29366 1
* 127 29432
+ 29382 268
= 29433 29434
spec 9476 29362 9477
spec 29435 5 29436
subst 29379 29381 29045 29431 29437
refl 29376
law 29439
subst 29378 29371 29045 29438 29440
+ 1 29373
= 29374 29442
refl 29372
law 29444
subst 29443 70 7847 7953 29445
subst 29375 29376 29051 29441 29446
spec 9472 29363 9478
subst 29370 29372 29051 29447 29448
subst 29370 29051 29033 29067 29449
= 29027 268
= 29026 1
+ 29363 1
+ 29367 5
= 29454 1
+ 29362 13
+ 29366 8
+ 5 29432
= 29457 29458
* 17 1600
+ 29460 8
+ 29460 1
+ 5 29462
= 29461 29463
all 29464
spec 34 29362 3331
spec 29465 1 29466
spec 29459 5 29467
+ 29362 8
+ 29366 18
= 29470 29432
refl 29469
law 29472
subst 29471 8 13 23272 29473
+ 29367 1
+ 29366 25
= 29475 29476
+ 29460 5
+ 29478 1
= 29479 29461
all 29480
spec 23 29362 3331
spec 29481 5 29482
spec 29477 1 29483
subst 29455 29469 29456 29474 29484
subst 29455 29456 29364 29468 29485
= 29026 13
= 29025 1
* 5 29040
* 17 12245
= 29490 1
+ 5 29362
spec 13494 29362 13495
* 5 7847
+ 12741 29494
* 17 8059
+ 6582 29496
= 29497 1
+ 5 29494
+ 17 29496
= 29500 25
= 29496 1
* 64 17
spec 10755 17 10756
* 59 17
* 69 127
= 29506 1461
refl 29505
law 29508
subst 29507 59 64 7850 29509
= 1 29506
spec 84 17 10764
subst 29511 29505 29494 29512 29509
subst 29502 29505 29503 29510 29513
subst 29502 29503 29362 29504 29514
refl 29499
law 29516
subst 29501 29494 29362 29515 29517
+ 1 29496
= 29497 29519
refl 29495
law 29521
subst 29520 12741 5 10348 29522
subst 29498 29499 29492 29518 29523
spec 13513 7847 13516
subst 29491 29495 29492 29524 29525
subst 29491 29492 29363 29493 29526
= 29025 70
refl 433
law 29529
subst 29528 432 29040 29238 29530
subst 29488 29489 29363 29527 29531
refl 434
law 29533
subst 29487 433 29363 29532 29534
subst 29452 29453 29364 29486 29535
refl 435
law 29537
subst 29451 434 29364 29536 29538
subst 29361 29365 29033 29450 29539
refl 436
law 29541
subst 29360 435 29033 29540 29542
subst 29029 29342 29279 29359 29543
subst 29029 29279 29034 29341 29544
subst 29029 29034 438 29278 29545
gen 29546
gen 29547
gen 29548
mp 442 29024 29549
intro 29550
* 1922 5
* 24940 1
s 29553
= 29552 29554
imp 29555 89
all 29556
imp 29557 89
imp 29558 89
all 29559
imp 29560 89
= 58 394
imp 29562 89
all 29563
spec 25541 208 3331
spec 250 1 3331
mp 250 29565 29566
spec 8646 127 8651
+ 208 5
= 29569 17
spec 451 5 3331
+ 6 17
= 29572 1
+ 51 13
+ 183 5
= 1 29575
= 29575 1
+ 20376 5
= 29578 1
+ 51 18
= 29580 246
refl 11169
law 29582
subst 29581 8 13 23272 29583
+ 20376 1
+ 51 25
= 29585 29586
spec 11171 5 11172
spec 29587 1 29588
subst 29579 11169 29574 29584 29589
= 29575 13
= 183 1
spec 13494 51 13495
= 1 20400
= 20400 1
= 20406 208
refl 12092
law 29597
subst 29596 9866 5 9869 29598
addS 5 0
law 29600
subst 29595 12092 6 29599 29601
refl 12088
law 29603
subst 29594 12088 6 29602 29604
subst 29592 12088 11167 29593 29605
refl 7
law 29607
subst 29591 6 11167 29606 29608
subst 29577 11168 29574 29590 29609
subst 29576 7 29574 29610 29608
+ 246 5
spec 11170 5 12728
= 29572 42
refl 29569
law 29615
subst 29614 208 246 12113 29616
subst 29573 29612 29574 29613 29617
subst 29573 29574 7 29611 29618
subst 29573 7 17 3331 29619
mp 29570 29571 29620
intro 29621
mp 453 29568 29622
mp 1837 29623 3331
mp 1276 29567 29624
* 4471 5
s 28947
= 29626 29627
imp 29628 89
all 29629
imp 29630 89
imp 29631 89
all 29632
imp 29633 89
* 1922 1
* 1921 1921
* 1921 29636
s 29637
= 29635 29638
imp 29639 89
all 29640
= 246 1921
imp 29642 89
all 29643
imp 29644 89
spec 376 410 3331
= 246 598
imp 29647 89
all 29648
imp 29649 89
imp 259 29650
imp 21934 29651
spec 266 183 3331
spec 29652 394 29653
mp 21930 29654 26837
mp 3367 29655 3331
mp 29645 29646 29656
* 18714 5
s 28932
= 29658 29659
imp 29660 89
all 29661
imp 29662 89
imp 29663 89
all 29664
imp 29665 89
* 591 4470
* 11945 29667
+ 29668 5
* 4471 29669
= 29670 29627
imp 29671 89
all 29672
imp 29673 89
* 313 1921
* 7053 29675
+ 29676 1
spec 29664 29677 3331
* 1922 29677
* 24940 29676
s 29680
= 29679 29681
spec 29672 29676 3331
= 29670 1
* 1922 29676
+ 29685 29635
* 4471 29668
+ 29687 29626
= 29688 1
+ 29685 29638
* 4470 4470
* 4470 29691
s 29692
+ 29687 29693
= 29694 1
* 543 29676
s 29696
+ 29685 29697
* 1736 29668
s 29699
+ 29687 29700
= 29701 1
+ 1922 543
* 29703 29676
s 29704
+ 4471 1736
* 29706 29668
s 29707
* 1 29668
s 29709
= 29708 29710
= 1 24969
= 24969 1
+ 313 183
* 29714 542
s 29715
+ 591 313
* 29717 549
s 29718
= 29719 1
+ 1921 543
s 29721
= 1 29706
+ 4471 1
+ 4470 1
s 29725
= 29724 29726
spec 11 1921 3331
spec 29727 543 29728
refl 29703
law 29730
subst 29723 29703 29722 29729 29731
= 29719 208
* 29717 1
+ 601 318
= 29734 29735
+ 593 5
* 29737 1
+ 26155 59
= 29738 29739
all 29740
spec 80 313 3331
spec 29741 183 29742
spec 29736 542 29743
refl 29716
law 29745
subst 29733 29715 29721 29744 29746
subst 29720 29722 29703 29732 29747
s 20222
= 24969 29749
+ 313 17
s 29751
= 1 29717
addS 313 17
law 29754
refl 29714
law 29756
subst 29753 29714 29752 29755 29757
= 593 208
+ 591 127
= 1 29760
refl 29751
law 29762
subst 29761 29751 142 3331 29763
refl 591
law 29765
subst 29759 142 29751 29764 29766
subst 27418 29752 29714 29758 29767
refl 24940
law 29769
subst 29750 591 29714 29768 29770
subst 29713 29716 29703 29748 29771
subst 29712 24940 29703 29772 29770
refl 29705
law 29774
subst 29711 29703 24940 29773 29775
+ 29685 29696
s 29777
+ 29687 29699
s 29779
= 29780 208
= 1 29707
* 29706 1
* 4471 1
* 1736 1
+ 29784 29785
= 29783 29786
+ 18714 5
* 29788 1
* 18714 1
+ 29790 59
= 29789 29791
all 29792
spec 80 1922 3331
spec 29793 543 29794
spec 29787 29676 29795
refl 29704
law 29797
subst 29782 29704 29777 29796 29798
refl 29778
law 29800
subst 29781 29777 29704 29799 29801
addS 29685 29696
law 29803
subst 29702 29778 29705 29802 29804
subst 29702 29705 29681 29776 29805
+ 29687 208
= 29694 29807
= 1 29699
= 29699 1
* 183 7053
* 542 29675
* 29811 29812
* 549 29667
* 1 29814
= 29815 29692
* 313 11945
= 1 29817
= 29817 1
* 313 21991
* 591 11936
= 29821 601
refl 29820
law 29823
subst 29822 21991 542 3331 29824
+ 29366 8059
+ 7820 29826
+ 5 29827
= 1 29821
= 29821 1
+ 5 7820
* 12391 29831
* 12393 27834
= 29833 1
+ 29831 29826
+ 27834 1
+ 17 29089
= 29836 29837
spec 27178 7820 27179
spec 29838 29826 29839
* 51 29831
* 127 29831
+ 29841 29842
* 51 27834
* 142 27834
+ 29844 29845
= 29846 1
+ 29831 29842
+ 27834 29845
= 29849 29836
= 29845 1
+ 8059 29366
spec 12251 29366 12252
* 127 7820
+ 163 29854
* 142 2291
+ 161 29856
= 29857 1
+ 8059 29854
+ 2289 29856
= 29860 12249
= 29856 1
* 5 378
* 17 1308
= 29864 70
refl 29863
law 29866
subst 29865 378 2291 8447 29867
* 8059 17
spec 8348 17 8354
* 163 17
* 161 127
= 29872 1461
refl 29871
law 29874
subst 29873 163 8059 8361 29875
= 1 29872
spec 8367 17 8373
subst 29877 29871 29854 29878 29875
subst 29862 29871 29869 29876 29879
subst 29862 29869 29863 29870 29880
subst 29862 29863 29366 29868 29881
refl 29859
law 29883
subst 29861 29854 29366 29882 29884
+ 1 29856
= 29857 29886
refl 29855
law 29888
subst 29887 163 8059 8361 29889
subst 29858 29859 29852 29885 29890
* 142 25
+ 161 1227
= 29892 29893
* 394 8
+ 1192 1194
= 29895 29896
all 29897
spec 74 127 3331
spec 29898 5 29899
spec 29894 7820 29900
subst 29851 29855 29852 29891 29901
subst 29851 29852 29826 29853 29902
refl 29848
law 29904
subst 29850 29842 29826 29903 29905
+ 1 29845
= 29846 29907
= 29844 1
* 51 7820
+ 790 29910
+ 12063 28545
= 29912 1
+ 5 29910
+ 17 28545
= 29915 25
spec 56 7820 3331
refl 29914
law 29918
subst 29916 29910 7820 29917 29919
+ 1 28545
= 29912 29921
refl 29911
law 29923
subst 29922 790 5 12407 29924
subst 29913 29914 29831 29920 29925
spec 28565 7820 28566
subst 29909 29911 29831 29926 29927
refl 29843
law 29929
subst 29908 29841 29831 29928 29930
subst 29847 29848 29835 29906 29931
spec 12414 29831 12415
subst 29834 29843 29835 29932 29933
subst 29834 29835 29828 29840 29934
* 12391 21991
* 12393 11936
= 29937 12412
= 11936 1
* 20376 5
* 12391 17
= 29941 1
+ 790 69
+ 12063 378
= 29944 1
+ 5 69
+ 17 378
= 29947 25
refl 29946
law 29949
subst 29948 69 7820 10651 29950
= 29944 29391
refl 29943
law 29953
subst 29952 790 5 12407 29954
subst 29945 29946 29831 29951 29955
= 28639 28642
spec 11221 17 11222
spec 29957 5 29958
subst 29942 29943 29831 29956 29959
= 11936 7847
refl 21991
law 29962
subst 29961 183 20376 20417 29963
subst 29939 29940 29831 29960 29964
refl 29936
law 29966
subst 29938 21991 29831 29965 29967
* 1 11936
= 29821 29969
subst 29970 313 12391 12439 29824
subst 29830 29936 29832 29968 29971
subst 29830 29832 29828 29935 29972
subst 29829 29820 29828 29973 29824
* 20376 12388
+ 17 2289
* 12391 29976
= 29977 1
+ 7820 29366
+ 12388 29979
+ 2291 29460
+ 29976 29981
= 29982 1
+ 8059 29979
+ 5 29984
+ 2289 29981
+ 17 29986
= 29987 25
= 29986 1
+ 7820 29852
+ 2289 29460
+ 2291 29991
= 29992 29089
refl 29990
law 29994
subst 29993 29852 29826 29853 29995
+ 2289 29089
+ 2291 12249
= 29997 29998
+ 1050 8
+ 5 9596
= 30000 30001
all 30002
spec 34 8059 3331
spec 30003 7820 30004
spec 29999 29366 30005
subst 29989 29990 29827 29996 30006
refl 29985
law 30008
subst 29988 29984 29827 30007 30009
+ 29976 1
+ 17 12249
= 30011 30012
spec 27178 8059 27179
spec 30013 29979 30014
subst 29983 29985 29828 30010 30015
* 51 12388
* 17 12388
+ 30017 30018
* 51 29976
* 127 29976
+ 30020 30021
= 30022 1
+ 12388 30018
+ 29976 30021
= 30025 30011
= 30021 1
+ 69 29496
* 127 2289
+ 378 30029
= 30030 1
+ 7820 29496
+ 2291 30029
= 30033 29089
= 30029 1
* 7820 127
spec 10645 127 10646
* 378 142
= 30038 8358
refl 29506
law 30040
subst 30039 69 7820 10651 30041
= 1 30038
spec 10656 127 10657
subst 30043 29506 29496 30044 30041
subst 30035 29506 30036 30042 30045
subst 30035 30036 29366 30037 30046
refl 30032
law 30048
subst 30034 29496 29366 30047 30049
+ 1 30029
= 30030 30051
refl 30028
law 30053
subst 30052 69 7820 10651 30054
subst 30031 30032 29979 30050 30055
* 127 25
+ 378 268
= 30057 30058
spec 9476 5 9477
spec 30059 8059 30060
subst 30027 30028 29979 30056 30061
refl 30024
law 30063
subst 30026 30018 29979 30062 30064
+ 1 30021
= 30022 30066
= 30020 1
+ 790 29178
* 51 2289
+ 12063 30070
= 30071 1
+ 5 29178
+ 17 30070
= 30074 25
spec 56 8059 3331
refl 30073
law 30077
subst 30075 29178 8059 30076 30078
+ 1 30070
= 30071 30080
refl 30069
law 30082
subst 30081 790 5 12407 30083
subst 30072 30073 12388 30079 30084
spec 28565 8059 28566
subst 30068 30069 12388 30085 30086
refl 30019
law 30088
subst 30067 30017 12388 30087 30089
subst 30023 30024 29980 30065 30090
spec 29957 12388 29958
subst 29978 30019 29980 30091 30092
subst 29978 29980 29828 30016 30093
* 20376 7053
* 12391 11945
= 30096 28639
refl 30095
law 30098
subst 30097 7053 12388 12443 30099
* 1 11945
= 29817 30101
refl 29811
law 30103
subst 30102 183 20376 20417 30104
subst 29819 30095 29975 30100 30105
subst 29819 29975 29828 30094 30106
subst 29819 29828 29820 29974 30107
subst 29819 29820 1921 29825 30108
subst 29818 29811 1921 30109 30104
* 4470 1
= 30111 29692
= 1 29814
= 29814 1
* 542 313
* 30115 1921
* 549 591
* 30117 4470
* 1 4470
= 30118 30119
spec 22471 313 22472
refl 30116
law 30122
subst 30120 30115 1921 30121 30123
= 1 30118
* 30117 1
* 549 601
= 30126 30127
spec 22494 313 22495
spec 30128 1921 30129
subst 30125 30116 29812 30130 30123
subst 30114 30116 29636 30124 30131
refl 29812
law 30133
subst 30113 29812 29636 30132 30134
refl 29637
law 30136
subst 30112 29636 29812 30135 30137
subst 29816 1921 29811 30110 30138
* 11945 1
* 1736 30140
* 29817 1650
= 30141 30142
* 4637 59
* 598 862
= 30144 30145
all 30146
* 11429 59
* 833 70
= 30148 30149
all 30150
all 30151
spec 384 183 3331
spec 30152 542 30153
spec 30147 7053 30154
spec 30143 29675 30155
subst 29810 29813 29637 30139 30156
refl 29696
law 30158
subst 29809 29696 29637 30157 30159
refl 29690
law 30161
subst 29808 29637 29696 30160 30162
subst 29695 29698 29681 29806 30163
+ 29687 1
= 29688 30165
refl 29686
law 30167
subst 30166 29635 29638 3331 30168
subst 29689 29690 29681 30164 30169
+ 29668 1
* 4471 30171
+ 29687 29784
= 30172 30173
* 18714 8
+ 29658 29790
= 30175 30176
all 30177
spec 74 1922 3331
spec 30178 29676 30179
spec 30174 1 30180
subst 29684 29686 29681 30170 30181
mp 29682 29683 30182
intro 30183
mp 29674 29678 30184
intro 30185
mp 29666 3331 30186
intro 30187
gen 30188
mp 29641 29657 30189
intro 30190
dne 30191
mp 29634 3331 30192
intro 30193
gen 30194
mp 29564 29625 30195
intro 30196
dne 30197
mp 29561 3331 30198
intro 30199
gen 30200
mp 408 3331 30201
intro 30202
dne 30203
intro 30204
intro 30205
intro 30206
intro 30207
gen 30208
gen 30209
gen 30210
gen 30211
mp 431 29551 30212
intro 30213
* 1308 69
= 30215 1
* 127 83
* 127 69
* 142 30218
= 30219 1
* 127 10754
* 161 163
= 1 30222
spec 8367 70 8373
refl 380
law 30225
subst 30223 380 30221 30224 30226
= 30219 1227
= 30218 1
* 17 163
= 1 30230
= 30230 1
= 30230 70
refl 10754
law 30234
subst 30233 70 7847 7953 30235
subst 30232 29494 29362 29515 30236
subst 30231 10754 29362 30237 30235
* 17 64
= 29854 1
* 1 69
= 29863 59
refl 30241
law 30243
subst 30242 69 7820 10651 30244
* 7847 5
spec 8484 5 8485
* 70 5
= 29871 7847
refl 30248
law 30250
subst 30249 70 7847 7953 30251
= 1 29871
spec 8351 5 8495
subst 30253 30248 30239 30254 30251
subst 30240 30248 30246 30252 30255
subst 30240 30246 30241 30247 30256
subst 30240 30241 29362 30245 30257
= 30218 268
refl 83
law 30260
subst 30259 59 64 7850 30261
subst 30229 30239 29362 30258 30262
subst 30229 29362 10754 30238 30263
refl 30217
law 30265
subst 30228 83 10754 30264 30266
subst 30220 30221 380 30227 30267
spec 28488 59 28489
subst 30216 30217 380 30268 30269
gen 30270
gen 30271
gen 30272
gen 30273
mp 385 30214 30274
intro 30275
* 17 2519
s 30277
= 21994 30278
imp 30279 89
all 30280
imp 30281 89
s 59
* 6 30283
= 30284 371
spec 30280 30283 3331
s 64
* 208 30287
* 1 11415
s 30289
= 30288 30290
* 6 5
s 30292
* 3640 30293
= 30294 1
+ 11415 30289
+ 11415 30296
+ 11415 30297
+ 1 30298
+ 1 30299
+ 1 30300
+ 51 30301
+ 51 30302
* 208 11896
s 30304
* 6 2424
s 30306
= 1 30307
= 30307 1
+ 30302 51
+ 369 370
+ 369 30311
+ 369 30312
+ 5 30313
+ 5 30314
+ 5 30315
+ 51 30316
+ 30317 51
= 30318 1
+ 30301 51
+ 51 30320
+ 30316 51
+ 51 30322
= 30323 246
= 30322 1
+ 51 30300
+ 1 30326
spec 28595 30300 28597
+ 30300 51
+ 1 30329
+ 30315 51
+ 5 30331
= 30332 8
= 30331 1
+ 51 30299
+ 1 30335
spec 28595 30299 28597
+ 30299 51
+ 1 30338
+ 30314 51
+ 5 30340
= 30341 8
= 30340 1
+ 51 30298
+ 1 30344
spec 28595 30298 28597
+ 30298 51
+ 1 30347
+ 30313 51
+ 5 30349
= 30350 8
= 30349 1
+ 51 30297
+ 11415 30353
+ 369 246
= 30355 12837
spec 12828 51 12829
spec 30356 30297 30357
+ 30297 51
+ 11415 30359
+ 30312 51
+ 369 30361
= 30362 2430
= 30361 1
+ 51 30296
+ 11415 30365
spec 30356 30296 30357
+ 30296 51
+ 11415 30368
+ 30311 51
+ 369 30370
= 30371 2430
= 30370 1
+ 51 30289
+ 11415 30374
spec 30356 30289 30357
+ 30289 51
+ 11415 30377
+ 370 51
+ 369 30379
= 30380 2430
+ 370 1
+ 1 370
= 30382 30383
spec 15 30289 3331
spec 30384 51 30385
refl 30378
law 30387
subst 30381 30377 30374 30386 30388
+ 30311 1
+ 369 30382
= 30390 30391
+ 2519 5
+ 30393 1
= 30394 12825
all 30395
spec 23 11415 3331
spec 30396 30289 30397
spec 30392 51 30398
subst 30373 30378 30375 30389 30399
subst 30373 30375 30365 30376 30400
refl 30369
law 30402
subst 30372 30368 30365 30401 30403
+ 30312 1
+ 369 30390
= 30405 30406
spec 30396 30296 30397
spec 30407 51 30408
subst 30364 30369 30366 30404 30409
subst 30364 30366 30353 30367 30410
refl 30360
law 30412
subst 30363 30359 30353 30411 30413
+ 30313 1
+ 369 30405
= 30415 30416
spec 30396 30297 30397
spec 30417 51 30418
subst 30352 30360 30354 30414 30419
subst 30352 30354 30344 30358 30420
refl 30348
law 30422
subst 30351 30347 30344 30421 30423
+ 30314 1
+ 5 30415
= 30425 30426
spec 22 30298 27219
spec 30427 51 30428
subst 30343 30348 30345 30424 30429
subst 30343 30345 30335 30346 30430
refl 30339
law 30432
subst 30342 30338 30335 30431 30433
+ 30315 1
+ 5 30425
= 30435 30436
spec 22 30299 27219
spec 30437 51 30438
subst 30334 30339 30336 30434 30439
subst 30334 30336 30326 30337 30440
refl 30330
law 30442
subst 30333 30329 30326 30441 30443
+ 30316 1
+ 5 30435
= 30445 30446
spec 22 30300 27219
spec 30447 51 30448
subst 30325 30330 30327 30444 30449
subst 30325 30327 30302 30328 30450
refl 30321
law 30452
subst 30324 30320 30302 30451 30453
+ 30317 1
+ 51 30445
= 30455 30456
spec 11171 30301 11172
spec 30457 51 30458
subst 30319 30321 30303 30454 30459
s 30302
= 1 30318
+ 30302 0
s 30463
+ 30317 0
s 30465
= 30466 208
add0 30302
law 30468
refl 30464
law 30470
subst 30467 30463 30302 30469 30471
addS 30302 0
law 30473
subst 30319 30464 30461 30472 30474
refl 30310
law 30476
subst 30462 30310 30461 30475 30477
= 30307 208
= 30306 1
* 246 12722
+ 5 369
+ 5 30482
+ 51 30483
* 11167 30484
= 30485 1
+ 1 30297
+ 12722 30487
+ 5 30312
+ 30484 30489
= 30490 1
+ 12721 30487
+ 51 30492
+ 30483 30489
+ 51 30494
= 30495 246
= 30494 1
+ 12720 30487
+ 1 30498
+ 30482 30489
+ 5 30500
= 30501 8
= 30500 1
+ 11415 30487
+ 1 30504
+ 369 30489
+ 5 30506
= 30507 8
spec 12824 30297 12830
refl 30505
law 30510
subst 30508 30504 30299 30509 30511
+ 30482 1
= 30513 12823
spec 22 11415 27219
spec 30514 30487 30515
subst 30503 30505 30300 30512 30516
refl 30499
law 30518
subst 30502 30498 30300 30517 30519
+ 30483 1
+ 5 30513
= 30521 30522
spec 22 12720 27219
spec 30523 30487 30524
subst 30497 30499 30301 30520 30525
refl 30493
law 30527
subst 30496 30492 30301 30526 30528
+ 30484 1
+ 51 30521
= 30530 30531
spec 11171 12721 11172
spec 30532 30487 30533
subst 30491 30493 30302 30529 30534
* 51 12722
* 1 12722
+ 30536 30537
* 51 30484
* 5 30484
+ 30539 30540
= 30541 1
+ 12722 30537
+ 30484 30540
= 30544 30530
= 30540 1
* 1 12721
+ 52 30547
* 5 30483
+ 12741 30549
= 30550 1
+ 1 30547
+ 5 30549
= 30553 8
= 30549 1
* 1 12720
+ 11415 30556
* 5 30482
+ 369 30558
= 30559 2430
* 5 8
+ 369 59
= 30561 30562
spec 73 1 12752
spec 30563 11415 30564
refl 30557
law 30566
subst 30560 30556 30296 30565 30567
spec 30563 12720 30564
subst 30555 30557 30297 30568 30569
refl 30552
law 30571
subst 30554 30547 30297 30570 30572
+ 1 30549
= 30550 30574
refl 30548
law 30576
subst 30575 52 1 12745 30577
subst 30551 30552 30487 30573 30578
spec 12751 12721 12753
subst 30546 30548 30487 30579 30580
refl 30543
law 30582
subst 30545 30537 30487 30581 30583
+ 1 30540
= 30541 30585
= 30539 1
* 51 12721
+ 2414 30588
* 51 30483
+ 2414 30590
= 30591 1
+ 51 30588
+ 51 30590
= 30594 246
= 30590 1
* 51 12720
+ 55 30597
* 51 30482
+ 790 30599
= 30600 1
+ 1 30597
+ 5 30599
= 30603 8
= 30599 1
* 51 11415
+ 55 30606
* 51 369
+ 790 30608
= 30609 1
+ 1 30606
+ 5 30608
= 30612 8
spec 56 11415 3331
refl 30611
law 30615
subst 30613 30606 11415 30614 30616
+ 1 30608
= 30609 30618
refl 30607
law 30620
subst 30619 55 1 12106 30621
subst 30610 30611 12720 30617 30622
spec 11201 1 11202
spec 11200 11415 30624
subst 30605 30607 12720 30623 30625
refl 30602
law 30627
subst 30604 30597 12720 30626 30628
+ 1 30599
= 30600 30630
refl 30598
law 30632
subst 30631 55 1 12106 30633
subst 30601 30602 12721 30629 30634
spec 11200 12720 30624
subst 30596 30598 12721 30635 30636
refl 30593
law 30638
subst 30595 30588 12721 30637 30639
+ 1 30590
= 30591 30641
refl 30589
law 30643
subst 30642 2414 51 11185 30644
subst 30592 30593 12722 30640 30645
spec 11197 12721 11203
subst 30587 30589 12722 30646 30647
refl 30538
law 30649
subst 30586 30536 12722 30648 30650
subst 30542 30543 30488 30584 30651
spec 11220 12722 12782
subst 30486 30538 30488 30652 30653
subst 30486 30488 30302 30535 30654
* 246 11896
* 11167 2424
= 30657 11218
refl 30656
law 30659
subst 30658 11896 12722 12798 30660
* 1 2424
= 30306 30662
refl 30304
law 30664
subst 30663 208 246 12113 30665
subst 30480 30656 30481 30661 30666
subst 30480 30481 30302 30655 30667
refl 30305
law 30669
subst 30479 30304 30302 30668 30670
subst 30309 30461 30310 30478 30671
subst 30309 30310 30303 30460 30672
subst 30308 30305 30303 30673 30670
+ 51 12720
* 11165 30675
+ 51 11167
+ 51 30482
* 30677 30678
= 30679 1
+ 1 30487
+ 51 30681
+ 30675 30682
+ 5 30489
+ 51 30684
+ 30678 30685
= 30686 1
+ 12720 30682
+ 51 30688
+ 30482 30685
+ 51 30690
= 30691 246
= 30690 1
+ 11415 30682
+ 1 30694
+ 369 30685
+ 5 30696
= 30697 8
= 30696 1
+ 11415 30681
+ 51 30700
+ 369 30684
+ 51 30702
= 30703 246
= 30702 1
spec 12824 30487 12830
subst 30705 30505 30300 30512 30706
refl 30701
law 30708
subst 30704 30700 30300 30707 30709
spec 30356 30681 30357
subst 30699 30701 30326 30710 30711
refl 30695
law 30713
subst 30698 30694 30326 30712 30714
spec 30514 30682 30515
subst 30693 30695 30327 30715 30716
subst 30693 30327 30302 30328 30717
refl 30689
law 30719
subst 30692 30688 30302 30718 30720
+ 30678 1
+ 51 30513
= 30722 30723
spec 11171 12720 11172
spec 30724 30682 30725
subst 30687 30689 30303 30721 30726
* 51 30675
* 246 30675
+ 30728 30729
* 51 30678
* 11167 30678
+ 30731 30732
= 30733 1
+ 30675 30729
+ 30678 30732
= 30736 30722
= 30732 1
+ 1 30296
+ 30675 30739
+ 5 30311
+ 30678 30741
= 30742 1
+ 12720 30739
+ 51 30744
+ 30482 30741
+ 51 30746
= 30747 246
= 30746 1
+ 11415 30739
+ 1 30750
+ 369 30741
+ 5 30752
= 30753 8
spec 12824 30296 12830
refl 30751
law 30756
subst 30754 30750 30487 30755 30757
spec 30514 30739 30515
subst 30749 30751 30681 30758 30759
refl 30745
law 30761
subst 30748 30744 30681 30760 30762
spec 30724 30739 30725
subst 30743 30745 30682 30763 30764
* 1 30675
+ 30728 30766
* 5 30678
+ 30731 30768
= 30769 1
+ 30675 30766
+ 30678 30768
= 30772 30722
= 30768 1
+ 52 30556
+ 12741 30558
= 30776 1
+ 1 30556
+ 5 30558
= 30779 8
refl 30778
law 30781
subst 30780 30556 30296 30565 30782
+ 1 30558
= 30776 30784
refl 30775
law 30786
subst 30785 52 1 12745 30787
subst 30777 30778 30739 30783 30788
spec 12751 12720 12753
subst 30774 30775 30739 30789 30790
refl 30771
law 30792
subst 30773 30766 30739 30791 30793
+ 1 30768
= 30769 30795
= 30731 1
+ 2414 30597
+ 2414 30599
= 30799 1
+ 51 30597
+ 51 30599
= 30802 246
refl 30801
law 30804
subst 30803 30597 12720 30626 30805
= 30799 30630
refl 30798
law 30808
subst 30807 2414 51 11185 30809
subst 30800 30801 30675 30806 30810
spec 11197 12720 11203
subst 30797 30798 30675 30811 30812
refl 30767
law 30814
subst 30796 30728 30675 30813 30815
subst 30770 30771 30740 30794 30816
spec 11220 30675 12782
subst 30738 30767 30740 30817 30818
subst 30738 30740 30682 30765 30819
refl 30735
law 30821
subst 30737 30729 30682 30820 30822
+ 1 30732
= 30733 30824
refl 30730
law 30826
subst 30825 30728 30675 30813 30827
subst 30734 30735 30683 30823 30828
* 30677 1
+ 55 11218
= 30830 30831
spec 11221 246 11222
spec 30832 30675 30833
subst 30680 30730 30683 30829 30834
subst 30680 30683 30303 30727 30835
* 208 1
s 30837
* 11165 30838
* 30677 30293
= 30840 30830
= 30293 1
+ 12720 51
+ 30482 51
= 30844 1
+ 1 12800
spec 28595 11415 28597
+ 1 12845
+ 5 12847
= 30849 8
refl 30848
law 30851
subst 30850 12845 12800 12846 30852
spec 30514 51 30515
subst 30845 30848 30846 30853 30854
subst 30845 30846 30675 30847 30855
s 12720
= 1 30844
+ 12720 0
s 30859
+ 30482 0
s 30861
= 30862 208
add0 12720
law 30864
refl 30860
law 30866
subst 30863 30859 12720 30865 30867
addS 12720 0
law 30869
subst 30845 30860 30857 30868 30870
refl 30843
law 30872
subst 30858 30843 30857 30871 30873
= 30293 208
= 30292 1
* 246 1
* 11167 5
= 30878 1
+ 55 11415
+ 790 369
= 30881 12743
refl 30880
law 30883
subst 30882 55 1 12106 30884
spec 11220 1 12782
subst 30879 30880 12720 30885 30886
= 30292 64
refl 30837
law 30889
subst 30888 208 246 12113 30890
subst 30876 30877 12720 30887 30891
refl 30838
law 30893
subst 30875 30837 12720 30892 30894
subst 30842 30857 30843 30874 30895
subst 30842 30843 30675 30856 30896
refl 30839
law 30898
subst 30841 30838 30675 30897 30899
* 1 30293
= 30294 30901
s 208
= 3640 1
+ 246 51
+ 11167 51
= 30906 1
+ 51 11255
+ 51 12088
= 30909 246
refl 30908
law 30911
subst 30910 11255 246 12087 30912
spec 11170 51 12728
subst 30907 30908 11165 30913 30914
s 246
= 1 30906
+ 246 0
s 30918
+ 11167 0
s 30920
= 30921 208
add0 246
law 30923
refl 30919
law 30925
subst 30922 30918 246 30924 30926
addS 246 0
law 30928
subst 30907 30919 30916 30927 30929
refl 30905
law 30931
subst 30917 30905 30916 30930 30932
= 3640 208
refl 30903
law 30935
subst 30934 208 246 12113 30936
subst 30904 30916 30905 30933 30937
subst 30904 30905 11165 30915 30938
* 30903 30838
refl 30940
law 30941
subst 30902 30903 11165 30939 30942
subst 30295 30839 30676 30900 30943
subst 30295 30676 30303 30836 30944
subst 30295 30303 30305 30674 30945
subst 30291 208 5 23723 30946
mp 30285 30286 30947
intro 30948
mp 30282 3331 30949
intro 30950
gen 30951
mp 211 23716 30952
intro 30953
dne 30954
intro 30955
gen 30956
mp 377 30276 30957
intro 30958
mp 207 3429 22243
intro 30960
gen 30961
mp 368 30959 30962
intro 30963
imp 346 89
all 30965
= 25970 17
imp 30967 89
all 30968
imp 30969 89
imp 30970 89
imp 646 30971
imp 30972 89
imp 30973 89
all 30974
imp 30975 89
* 208 5
spec 330 30977 3331
spec 30976 17 30978
imp 654 89
all 30980
imp 30981 89
spec 30980 1 3331
imp 25977 654
* 411 1
+ 30985 5
= 30986 542
imp 30987 89
all 30988
imp 30989 89
imp 30990 89
imp 2107 30991
imp 30992 89
imp 30993 2116
all 30994
= 339 549
imp 30996 89
all 30997
imp 30998 89
imp 30999 89
imp 337 31000
imp 31001 89
= 549 348
imp 31003 89
all 31004
imp 31005 89
imp 31006 89
imp 337 31007
imp 31008 89
imp 31002 31009
all 31010
all 31011
spec 359 127 3331
spec 31012 17 31013
spec 30995 5 31014
spec 30984 1 31015
mp 346 31016 3331
mp 355 30983 31017
intro 31018
mp 30982 3331 31019
intro 31020
gen 31021
mp 30966 30979 31022
intro 31023
dne 31024
gen 31025
gen 31026
gen 31027
mp 366 30964 31028
intro 31029
mp 345 3331 26104
intro 31031
dne 31032
mp 337 3331 31033
mp 343 3331 3331
intro 31035
intro 31036
mp 345 3331 31037
intro 31038
dne 31039
spec 494 1 3331
= 1 26117
subst 31042 339 142 3331 26125
subst 6485 339 348 26126 31043
mp 349 31041 31044
intro 31045
mp 496 3331 31046
intro 31047
gen 31048
mp 342 31040 31049
intro 31050
dne 31051
mp 352 31034 31052
intro 31053
intro 31054
gen 31055
gen 31056
gen 31057
gen 31058
mp 360 31030 31059
intro 31060
= 319 183
imp 31062 89
all 31063
imp 31064 89
imp 31065 89
imp 317 31066
imp 31067 89
imp 31068 89
all 31069
imp 31070 89
imp 329 31071
all 31072
= 23724 0
imp 31074 89
all 31075
imp 31076 89
imp 31077 89
imp 10897 31078
imp 31079 89
imp 31080 89
all 31081
imp 31082 89
ind 329
+ 58 0
= 31085 0
imp 31086 89
all 31087
imp 31088 89
imp 31089 89
imp 250 31090
imp 31091 89
spec 31081 0 3331
mp 250 3331 29566
* 208 0
+ 31095 0
= 31096 0
spec 31087 0 3331
* 6 0
+ 31099 0
= 31100 1
mul0 208
law 31102
add0 31095
law 31104
subst 31101 31095 0 31103 31105
mp 31097 31098 31106
intro 31107
mp 31089 31094 31108
intro 31109
mp 31092 31093 31110
intro 31111
mp 31083 31084 31112
+ 601 5
= 31114 313
imp 31115 89
all 31116
imp 31117 89
imp 31118 89
imp 1890 31119
imp 31120 89
imp 31121 89
all 31122
imp 31123 89
mp 323 3331 3331
intro 31125
intro 31126
mp 325 3331 31127
intro 31128
dne 31129
+ 26155 5
= 31131 591
imp 31132 89
all 31133
imp 31134 89
imp 31135 89
imp 17548 31136
imp 31137 89
imp 31138 89
all 31139
imp 31140 89
= 6 313
imp 31142 89
= 3646 591
imp 31144 89
all 31145
imp 31146 89
+ 601 183
= 31148 313
imp 31149 89
all 31150
imp 31151 89
imp 31152 89
imp 31147 31153
imp 31154 89
spec 31139 6 3331
imp 29592 89
imp 31157 12645
imp 6529 31158
spec 225 6 3331
spec 31159 313 31160
mp 16666 31161 3331
mp 31143 31162 3331
mp 31147 3331 31163
+ 318 6
= 31165 183
spec 31150 1 3331
+ 598 183
= 31168 1
s 319
s 26147
= 31171 208
refl 31170
law 31173
subst 31172 319 17 3331 31174
addS 318 5
law 31176
subst 31169 31170 183 31175 31177
mp 31166 31167 31178
intro 31179
mp 31152 31164 31180
intro 31181
mp 31155 31156 31182
intro 31183
mp 31141 3331 31184
intro 31185
+ 601 0
= 31187 313
imp 31188 89
all 31189
imp 31190 89
imp 31191 89
imp 21934 31192
imp 31193 89
spec 31139 0 3331
mp 21934 3331 3741
* 313 208
+ 31197 0
= 31198 183
spec 31189 208 3331
+ 26550 0
= 31201 1
+ 318 313
= 26397 1
+ 64 1
+ 64 183
= 31205 31206
= 1 591
= 1 183
refl 6
law 31210
subst 31209 6 313 3331 31211
refl 313
law 31213
subst 31208 313 6 31212 31214
+ 58 6
refl 31216
law 31217
subst 31207 6 313 31215 31218
subst 31204 31165 183 31178 31219
mulS 313 1
law 31221
add0 31197
law 31223
subst 31202 31197 31203 31222 31224
subst 31202 31203 183 31220 31225
mp 31199 31200 31226
intro 31227
mp 31191 31196 31228
intro 31229
mp 31194 31195 31230
intro 31231
mp 31141 3331 31232
intro 31233
mp 31143 31186 31234
intro 31235
dne 31236
mp 31141 3331 31237
intro 31238
gen 31239
mp 322 31130 31240
intro 31241
dne 31242
intro 31243
mp 325 3331 26289
intro 31245
dne 31246
mp 317 31244 31247
mp 31124 3331 31248
intro 31249
gen 31250
mp 328 3331 31251
intro 31252
dne 31253
intro 31254
gen 31255
mp 31073 31113 31256
gen 31257
mp 331 31061 31258
intro 31259
imp 12650 298
imp 259 31261
all 31262
imp 31263 302
imp 31264 89
imp 31265 89
imp 259 31266
imp 31267 89
imp 31268 89
all 31269
imp 31270 89
imp 310 31271
all 31272
imp 1155 298
imp 259 31274
all 31275
imp 31276 215
imp 31277 89
imp 31278 89
imp 259 31279
imp 31280 89
imp 31281 89
all 31282
imp 31283 89
ind 310
imp 1155 3491
imp 259 31286
all 31287
imp 117 89
imp 31288 31289
imp 31290 89
imp 31291 89
imp 250 31292
imp 31293 89
spec 31282 208 3331
= 246 0
imp 31296 89
all 31297
imp 31298 89
spec 196 0 3331
spec 4161 1 4162
spec 4160 0 31301
mp 259 31302 3331
mp 1155 31303 3331
mp 31299 31300 31304
intro 31305
dne 31306
intro 31307
intro 31308
gen 31309
mp 31288 3331 31310
mp 117 31311 25952
intro 31312
mp 31291 31094 31313
intro 31314
mp 31294 31295 31315
intro 31316
mp 31284 31285 31317
= 8 591
imp 31319 89
all 31320
imp 31321 89
imp 31322 298
imp 259 31323
all 31324
imp 31325 11711
imp 31326 89
imp 31327 89
imp 259 31328
imp 31329 89
imp 31330 89
all 31331
imp 31332 89
* 5 183
= 246 31334
imp 31335 89
all 31336
imp 31337 89
* 17 313
= 59 31339
imp 31340 89
all 31341
imp 31342 89
imp 12650 31343
imp 259 31344
all 31345
= 128 31334
imp 31347 89
all 31348
imp 31349 89
imp 31350 89
imp 31346 31351
imp 31352 89
imp 31353 89
imp 31338 31354
imp 31355 89
spec 31331 12792 3331
spec 266 1 3331
spec 265 6 31358
mp 259 31359 3331
spec 250 5 3331
mp 22262 31360 31361
mp 31338 3331 31362
imp 31209 89
= 70 163
imp 31365 89
all 31366
imp 31367 89
imp 9244 31368
spec 278 5 7971
spec 31369 183 31370
imp 393 446
imp 259 31372
spec 31373 1 3331
mp 259 31374 3331
spec 281 17 8639
spec 224 183 19223
mp 12650 31377 3331
mp 31364 31378 3331
mp 317 31376 31379
mp 294 31375 31380
mp 298 31371 31381
mp 31343 3331 31382
intro 31383
= 64 31334
spec 31341 5 3331
= 7847 31339
subst 1698 1 183 3331 3726
* 1 313
= 318 31389
spec 66 183 3331
spec 31390 5 31391
subst 31387 183 1 31388 31392
mp 31385 31386 31393
intro 31394
mp 31343 3331 31395
intro 31396
mp 31364 31384 31397
intro 31398
dne 31399
intro 31400
intro 31401
gen 31402
mp 31346 3331 31403
= 8 31334
imp 31405 89
all 31406
imp 31407 89
spec 4092 1 4093
spec 15269 12792 31409
mp 136 31410 3331
spec 289 1 3331
spec 288 6 31412
mp 22262 31413 31361
mp 31408 31411 31414
mp 31350 31404 31415
intro 31416
mp 31353 31363 31417
intro 31418
mp 31356 31357 31419
intro 31420
intro 31421
mp 136 3331 3331
intro 31423
intro 31424
mp 303 3331 31425
intro 31426
dne 31427
mp 136 31422 31428
intro 31429
mp 301 3331 3331
intro 31431
intro 31432
mp 303 3331 31433
intro 31434
dne 31435
mp 301 31430 31436
intro 31437
mp 304 3331 3331
intro 31439
intro 31440
mp 306 3331 31441
intro 31442
dne 31443
mp 304 31438 31444
intro 31445
mp 306 3331 10853
intro 31447
dne 31448
mp 259 31446 31449
intro 31450
mp 307 31451 3331
mp 31333 3331 31452
intro 31453
gen 31454
mp 309 3331 31455
intro 31456
dne 31457
intro 31458
gen 31459
mp 31273 31318 31460
gen 31461
mp 312 31260 31462
intro 31463
+ 6582 1
= 31465 69
imp 31466 89
all 31467
imp 31468 89
= 25 6582
imp 31470 89
all 31471
imp 31472 89
= 128 6844
imp 31474 89
all 31475
imp 31476 89
+ 6844 1
= 31478 5
imp 31479 89
all 31480
imp 31481 89
imp 31482 136
imp 31477 31483
spec 15270 12741 15271
spec 31484 59 31485
= 5 12741
spec 26637 12741 26638
= 1 6582
refl 12741
law 31490
subst 31489 12741 5 10348 31491
mp 31487 31488 31492
mp 31473 31486 31493
= 31478 163
imp 31495 89
all 31496
imp 31497 89
imp 259 31498
imp 8540 31499
= 162 1225
imp 31501 89
all 31502
imp 31503 89
imp 123 31504
imp 11778 31505
all 31506
spec 11705 5 11706
spec 31507 51 31508
spec 31500 1 31509
mp 8536 31510 8558
mp 259 31511 3331
mp 31469 31494 31512
intro 31513
gen 31514
gen 31515
mp 290 31464 31516
intro 31517
+ 20400 1
= 31519 12088
imp 31520 89
all 31521
imp 31522 89
= 10024 18
imp 31524 89
all 31525
imp 31526 89
imp 31527 15267
all 31528
spec 181 5 3331
spec 31529 1 31530
spec 179 51 31531
= 184 12088
imp 31533 89
all 31534
imp 31535 89
= 31519 183
imp 31537 89
all 31538
imp 31539 89
+ 12420 1
= 31541 313
imp 31542 89
all 31543
imp 31544 89
= 31541 5
imp 31546 89
all 31547
imp 31548 89
imp 6529 31549
imp 31545 31550
+ 12422 1
= 31552 17
imp 31553 89
all 31554
imp 31555 89
= 31552 5
imp 31557 89
all 31558
imp 31559 89
imp 123 31560
imp 31556 31561
all 31562
spec 140 12088 3331
spec 31563 6 31564
spec 31551 11255 31565
= 12088 6
imp 29595 31549
spec 125 12088 3331
spec 31568 6 31569
subst 31209 6 11167 29606 31211
subst 29595 11167 6 31571 29593
mp 31567 31570 31572
mp 31540 31566 31573
= 7 12088
imp 31575 89
all 31576
imp 31577 89
spec 11536 11255 11537
mp 188 31579 3331
= 208 11255
spec 12081 11255 12082
subst 12089 11255 246 12087 12103
subst 12080 246 11255 31583 12113
mp 31581 31582 31584
mp 31578 31580 31585
mp 31536 31574 31586
mp 31523 31532 31587
intro 31588
gen 31589
gen 31590
mp 283 31518 31591
intro 31592
= 1227 378
imp 31594 89
all 31595
imp 31596 89
= 10721 69
spec 31595 64 3331
subst 10734 268 17 3331 10736
subst 10723 10732 69 31600 10740
mp 31598 31599 31601
intro 31602
mp 31597 3331 31603
intro 31604
gen 31605
mp 271 3331 31606
intro 31607
dne 31608
intro 31609
gen 31610
gen 31611
gen 31612
mp 280 31593 31613
intro 31614
+ 2414 1
= 31616 69
imp 31617 89
all 31618
imp 31619 89
= 31616 5
imp 31621 89
all 31622
imp 31623 89
imp 31624 259
imp 2418 31625
spec 4161 2414 4162
spec 31626 59 31627
= 51 2414
imp 3688 259
spec 125 51 3331
spec 31630 2414 31631
mp 31629 31632 12900
mp 2418 31628 31633
= 31616 163
imp 31635 89
all 31636
imp 31637 89
imp 259 31638
imp 523 31639
= 26817 1225
imp 31641 89
all 31642
imp 31643 89
imp 123 31644
imp 389 31645
all 31646
spec 26832 5 26833
spec 31647 51 31648
spec 31640 1 31649
mp 255 31650 3331
mp 259 31651 3331
mp 31620 31634 31652
intro 31653
intro 31654
gen 31655
gen 31656
mp 267 31615 31657
intro 31658
gen 22268
mp 251 31659 31660
intro 31661
= 236 235
= 235 8313
imp 31664 1859
imp 1837 31665
= 8313 236
imp 31667 1323
imp 15267 31668
all 31669
spec 241 5 3331
spec 31670 17 31671
spec 31666 1 31672
mp 405 31673 11715
* 127 6
= 1 31675
refl 235
law 31677
subst 31676 235 236 3331 31678
mp 31663 31674 31679
subst 1125 5 17 31680 6496
mp 37 3331 31681
intro 31682
= 8313 235
imp 31684 3096
imp 147 31685
* 142 208
= 31687 236
imp 31688 16125
imp 4085 31689
all 31690
spec 241 17 3331
spec 31691 5 31692
spec 31686 1 31693
mp 132 31694 3331
mp 237 31695 3331
mp 37 3331 31696
intro 31697
mp 11710 31683 31698
intro 31699
dne 31700
intro 31701
gen 31702
gen 31703
gen 31704
mp 245 31662 31705
intro 31706
= 12792 0
= 142 143
= 1 9920
refl 9795
law 31711
subst 31710 9795 127 12429 31712
subst 31709 0 1 3727 31713
subst 18060 128 17 3331 31714
intro 31715
= 31205 0
= 27864 0
imp 31718 206
spec 233 64 3331
spec 31719 1 31720
+ 7820 5
= 31722 1
= 1 31334
mulS 1 5
law 31725
refl 12792
law 31727
subst 31724 12792 31205 31726 31728
subst 31723 12792 0 3331 31729
mp 31717 31721 31730
mp 206 31716 31731
intro 31732
+ 31675 12792
+ 31675 0
= 31734 31735
+ 1 31334
= 31737 10671
= 31334 0
imp 31738 31739
+ 1 31339
= 31741 13
= 31339 5
imp 31742 31743
all 31744
spec 46 12792 3331
spec 31745 0 31746
spec 31740 31675 31747
* 142 183
+ 31749 31334
= 31750 1
* 128 6
* 6491 183
= 31753 1
* 127 183
= 31755 1
+ 31749 0
= 1 31757
add0 31675
law 31759
refl 31735
law 31761
subst 31758 31735 31675 31760 31762
= 1 31749
refl 31675
law 31765
subst 31764 31675 13488 3331 31766
subst 31756 31675 31735 31763 31767
* 1 183
= 31753 31769
refl 31752
law 31771
subst 31770 128 17 3331 31772
subst 31754 13488 31735 31768 31773
+ 8059 127
+ 64 31775
+ 1 31776
= 1 31753
* 9459 11167
* 6549 20376
= 31780 1
+ 1 64
+ 31782 31775
+ 29831 1
+ 5 27864
= 31784 31785
spec 22 64 27219
spec 31786 31775 31787
* 1 11167
* 127 11167
+ 31789 31790
* 5 20376
* 142 20376
+ 31792 31793
= 31794 1
+ 31782 31790
+ 29831 31793
= 31797 31784
= 31793 1
+ 127 8059
spec 9482 8059 9483
+ 6844 163
+ 6570 161
= 31803 1
+ 127 163
+ 142 161
= 31806 143
refl 31805
law 31808
subst 31807 163 8059 8361 31809
= 31803 12405
refl 31802
law 31812
subst 31811 6844 127 7414 31813
subst 31804 31805 31800 31810 31814
* 142 246
+ 6570 1227
= 31816 31817
spec 29898 51 29899
spec 31818 5 31819
subst 31799 31802 31800 31815 31820
subst 31799 31800 31775 31801 31821
refl 31796
law 31823
subst 31798 31790 31775 31822 31824
+ 1 31793
= 31794 31826
= 31792 1
+ 52 64
+ 12741 7820
+ 1 7820
= 31830 31831
refl 31829
law 31833
subst 31832 52 1 12745 31834
spec 12751 5 12753
subst 31828 31829 31782 31835 31836
refl 31791
law 31838
subst 31827 31789 31782 31837 31839
subst 31795 31796 31783 31825 31840
* 6549 1
+ 59 1227
= 31842 31843
spec 79 127 27331
spec 31844 11167 31845
subst 31781 31791 31783 31841 31846
subst 31781 31783 31777 31788 31847
* 9459 6
* 6549 183
= 31850 31842
refl 31849
law 31852
subst 31851 6 11167 29606 31853
subst 31770 128 9459 9484 31772
subst 31754 31849 31779 31854 31855
subst 31754 31779 31777 31848 31856
subst 31778 31752 31777 31857 31772
+ 31775 31782
+ 2289 142
+ 31860 29831
= 31861 1
+ 64 127
+ 1 31863
+ 8059 31864
+ 7820 142
+ 5 31866
+ 2289 31867
= 31868 1
+ 8059 31863
+ 1 31870
+ 2289 31866
+ 5 31872
= 31873 8
+ 2289 27864
+ 7820 12249
= 31875 31876
spec 30003 64 30004
spec 31877 127 31878
refl 31871
law 31880
subst 31874 31870 31776 31879 31881
spec 30003 1 30004
spec 29063 31863 31883
subst 31869 31871 31777 31882 31884
+ 127 31782
+ 8059 31886
+ 142 29831
+ 2289 31888
= 31889 12249
= 31888 1
+ 127 64
+ 1 31892
+ 142 7820
+ 5 31894
= 31895 8
spec 9482 64 9483
refl 31893
law 31898
subst 31896 31892 31863 31897 31899
spec 10007 64 27645
subst 31891 31893 31864 31900 31901
refl 31887
law 31903
subst 31890 31886 31864 31902 31904
+ 31860 1
+ 2289 143
= 31906 31907
+ 1050 5
+ 31909 1
= 31910 30000
all 31911
spec 23 8059 3331
spec 31912 127 31913
spec 31908 31782 31914
subst 31862 31887 31865 31905 31915
subst 31862 31865 31777 31885 31916
+ 31775 12792
+ 31860 31334
= 31919 31906
= 31334 1
= 31334 59
subst 31922 6 11167 29606 31728
subst 31921 31789 31782 31837 31923
refl 31918
law 31925
subst 31920 12792 31782 31924 31926
= 31750 31737
= 31749 1
= 31749 1227
subst 31930 6 11167 29606 31766
subst 31929 31790 31775 31822 31931
refl 31734
law 31933
subst 31928 31675 31775 31932 31934
subst 31751 31918 31859 31927 31935
subst 31751 31859 31777 31917 31936
subst 31751 31777 31752 31858 31937
subst 31751 31752 31735 31774 31938
mp 31736 31748 31939
mp 31708 31733 31940
mp 3096 3331 31941
intro 31942
gen 31943
mp 131 3331 31944
intro 31945
dne 31946
intro 31947
intro 31948
gen 31949
gen 31950
gen 31951
mp 242 31707 31952
intro 31953
+ 5 208
= 31955 0
= 208 0
imp 31956 31957
imp 232 31958
all 31959
= 10671 0
imp 31961 22224
ind 232
mp 31962 31963 22239
= 9 0
nz 8
law 31966
s 18
= 31968 1
+ 17 6
= 1 31970
addS 5 1
law 31972
refl 31955
law 31974
subst 31971 31955 9 31973 31975
subst 31969 31955 0 3331 31976
mp 31965 31967 31977
intro 31978
dne 31979
intro 31980
intro 31981
gen 31982
mp 31960 31964 31983
gen 31984
mp 234 31954 31985
intro 31986
spec 6538 1 6539
spec 8648 5 31988
spec 15921 1 15922
mp 123 31990 3331
mp 202 31991 3331
mp 201 31989 31992
mp 219 31993 3331
mp 11992 11993 31994
intro 31995
dne 31996
intro 31997
intro 31998
gen 31999
gen 32000
mp 230 31987 32001
intro 32002
spec 2490 1 3331
+ 591 5
= 32005 1
= 1 148
refl 150
law 32008
subst 32007 150 17 3331 32009
subst 1105 17 150 32010 7272
= 32005 143
+ 51 9459
+ 127 208
+ 142 6
= 1 32015
= 32015 1
+ 142 11167
= 32018 1
+ 51 6491
= 32020 246
refl 20428
law 32022
subst 32021 128 9459 9484 32023
+ 142 246
+ 51 143
= 32025 32026
spec 27637 51 27638
spec 32027 1 32028
subst 32019 20428 32013 32024 32029
= 32015 143
refl 32014
law 32032
subst 32031 208 246 12113 32033
subst 32017 20427 32013 32030 32034
subst 32016 32014 32013 32035 32033
+ 12391 1
+ 12393 5
= 32038 1
+ 12393 1
= 32040 32026
spec 11171 127 11172
spec 32041 1 32042
subst 32039 20428 32013 32024 32043
= 32005 13
refl 695
law 32046
subst 32045 313 12391 12439 32047
subst 32006 32037 32013 32044 32048
subst 32006 32013 32014 32036 32049
subst 32012 208 5 23723 32050
subst 32006 150 17 32011 32051
mp 2066 32004 32052
intro 32053
mp 2492 3331 32054
intro 32055
gen 32056
mp 211 3430 32057
intro 32058
dne 32059
mp 2069 3331 32060
intro 32061
= 127 128
subst 32063 0 1 3727 20143
subst 7251 25 5 3331 32064
mp 37 3331 32065
intro 32066
dne 32067
mp 2069 3331 32068
intro 32069
mp 207 32062 32070
intro 32071
dne 32072
mp 2069 3331 32073
intro 32074
gen 32075
mp 122 3331 32076
intro 32077
dne 32078
intro 32079
intro 32080
gen 32081
gen 32082
mp 226 32003 32083
intro 32084
= 8 183
imp 32086 89
all 32087
imp 32088 89
imp 2150 32089
all 32090
imp 221 32091
all 32092
imp 112 89
imp 32094 1155
all 32095
ind 221
mp 112 3331 10921
intro 32098
dne 32099
intro 32100
gen 32101
mp 32096 32097 32102
spec 190 1 3331
spec 189 17 32104
spec 11712 1 3331
imp 665 16436
spec 190 17 3331
spec 32107 1 32108
mp 136 32109 3331
subst 4078 208 5 23723 32110
mp 2069 3331 32111
intro 32112
mp 302 32106 32113
mp 294 32105 32114
subst 31322 208 5 23723 32115
mp 8567 3331 32116
intro 32117
gen 32118
mp 211 3430 32119
intro 32120
dne 32121
mp 32089 3331 32122
intro 32123
spec 112 6 3331
subst 12650 0 1 3727 32125
mp 32089 3331 32126
intro 32127
mp 207 32124 32128
intro 32129
dne 32130
intro 32131
gen 32132
intro 32133
gen 32134
mp 32093 32103 32135
mp 222 32085 32136
intro 32137
imp 31957 89
= 6 208
imp 32140 89
all 32141
imp 32142 89
imp 32139 32143
imp 213 32144
all 32145
imp 22224 89
= 0 208
imp 32148 89
all 32149
imp 32150 89
imp 32147 32151
ind 213
mp 22224 3331 6508
intro 32154
dne 32155
intro 32156
mp 32152 32153 32157
= 208 208
spec 32141 1 3331
refl 208
law 32161
mp 32159 32160 32162
intro 32163
intro 32164
intro 32165
gen 32166
mp 32146 32158 32167
mp 214 32138 32168
intro 32169
mp 201 31989 3331
spec 125 1 3331
spec 124 5 32172
subst 1125 5 1 3331 6496
mp 1698 32173 32174
mp 219 32171 32175
mp 11992 11993 32176
intro 32177
intro 32178
gen 32179
gen 32180
mp 205 32170 32181
intro 32182
nz 1
law 32184
= 31955 9866
+ 1 6
= 32187 10671
= 6 0
imp 32188 32189
+ 1 183
= 32191 13
= 183 5
imp 32192 32193
all 32194
spec 46 208 3331
spec 32195 0 32196
spec 32190 5 32197
= 31970 1
subst 29577 5 9866 9872 3331
+ 17 11167
= 32201 1
+ 17 246
= 32203 29586
spec 27486 51 27487
spec 32204 1 32205
subst 32202 11169 29574 29584 32206
= 31970 25
subst 32208 208 246 12113 31975
subst 32199 28594 29574 32207 32209
subst 32199 29574 7 29611 32210
subst 32199 7 9866 32200 32211
mp 32186 32198 32212
mp 31957 32185 32213
mp 89 3331 32214
intro 32215
gen 32216
mp 194 3331 32217
intro 32218
dne 32219
intro 32220
gen 32221
mp 197 32183 32222
intro 32223
spec 11532 1 3331
+ 313 5
= 32226 208
subst 1125 5 25 9752 6496
= 32226 1
+ 51 42
s 25
s 150
= 1 32232
= 32232 1
+ 42 51
+ 22807 51
= 32236 1
+ 1 20376
spec 28595 17 28597
+ 1 20400
+ 5 12420
= 32241 8
refl 32240
law 32243
subst 32242 20400 20376 20403 32244
+ 22807 1
= 32246 27484
spec 22 17 27219
spec 32247 51 32248
subst 32237 32240 32238 32245 32249
subst 32237 32238 32230 32239 32250
s 42
= 1 32236
+ 42 0
s 32254
+ 22807 0
s 32256
= 32257 208
add0 42
law 32259
refl 32255
law 32261
subst 32258 32254 42 32260 32262
addS 42 0
law 32264
subst 32237 32255 32252 32263 32265
refl 32235
law 32267
subst 32253 32235 32252 32266 32268
= 32232 208
refl 32231
law 32271
subst 32270 25 42 22842 32272
subst 32234 32252 32235 32269 32273
subst 32234 32235 32230 32251 32274
subst 32233 32231 32230 32275 32272
+ 12391 5
= 32277 1
+ 51 150
= 32279 246
refl 29586
law 32281
subst 32280 25 42 22842 32282
= 32037 20428
spec 11171 17 11172
spec 32284 1 32285
subst 32278 29586 32230 32283 32286
= 32226 13
refl 184
law 32289
subst 32288 183 20376 20417 32290
subst 32229 29585 32230 32287 32291
subst 32229 32230 32231 32276 32292
subst 32227 25 5 32228 32293
mp 185 32225 32294
intro 32295
mp 11534 3331 32296
intro 32297
gen 32298
mp 122 3331 32299
intro 32300
dne 32301
intro 32302
gen 32303
gen 32304
mp 191 32224 32305
intro 32306
spec 145 1 3331
+ 128 5
= 32309 18
= 10024 128
= 6491 127
imp 32311 32312
= 25058 8
= 6492 5
imp 32314 32315
all 32316
spec 40 128 3331
spec 32317 17 32318
spec 32313 5 32319
+ 6491 17
= 32321 1
+ 1 22807
+ 148 5
= 1 32324
= 32324 1
+ 2658 5
= 32327 1
+ 5 9459
spec 32 127 27502
+ 17 6491
= 32331 25
refl 27484
law 32333
subst 32332 128 9459 9484 32334
+ 2658 1
+ 17 143
= 32336 32337
spec 27178 127 27179
spec 32338 1 32339
subst 32328 27484 32329 32335 32340
subst 32328 32329 32323 32330 32341
= 32324 13
refl 174
law 32344
subst 32343 150 22807 23124 32345
subst 32326 32246 32323 32342 32346
subst 32325 174 32323 32347 32345
+ 9459 5
+ 6549 17
= 32350 1
+ 1 150
+ 5 148
= 32353 8
refl 32352
law 32355
subst 32354 150 22807 23124 32356
+ 6549 1
= 32358 10006
spec 22 127 27219
spec 32359 5 32360
subst 32351 32352 32323 32357 32361
= 32321 42
refl 32309
law 32364
subst 32363 128 9459 9484 32365
subst 32322 32349 32323 32362 32366
subst 32322 32323 174 32348 32367
subst 32322 174 18 3331 32368
mp 32310 32320 32369
mp 129 32308 32370
intro 32371
mp 147 3331 32372
intro 32373
gen 32374
mp 177 3331 32375
intro 32376
dne 32377
intro 32378
gen 32379
gen 32380
gen 32381
mp 182 32307 32382
intro 32383
= 12332 161
imp 32385 89
all 32386
imp 32387 89
= 12344 1541
imp 32389 89
all 32390
imp 32391 89
+ 8059 1227
+ 1541 32393
= 32394 161
spec 32390 32393 3331
+ 2289 64
+ 6962 32397
= 32398 1461
subst 7308 505 142 3331 7314
subst 1751 142 505 32400 4141
* 7307 5
+ 2289 32402
+ 6962 32403
* 7307 1
= 32404 32405
= 1 6491
refl 128
law 32408
subst 32407 128 17 3331 32409
subst 1105 17 128 32410 7272
= 32404 1
+ 8059 1050
+ 8332 32413
+ 64 32414
* 505 128
* 7307 6491
= 1 32417
= 32417 1
* 7332 9459
* 7335 6549
= 32421 1
+ 64 8059
+ 8332 1050
+ 32423 32424
+ 7820 2289
+ 1361 8027
+ 32426 32427
= 32428 1
+ 8059 32424
+ 64 32430
+ 2289 32427
+ 7820 32432
= 32433 27864
+ 2289 10001
+ 1361 12249
= 32435 32436
spec 30003 8332 30004
spec 32437 1050 32438
refl 32431
law 32440
subst 32434 32430 32414 32439 32441
+ 32426 1
= 32443 31876
spec 27969 8059 27970
spec 32444 32424 32445
subst 32429 32431 32415 32442 32446
* 5 9459
* 394 9459
+ 32448 32449
* 17 6549
* 542 6549
+ 32451 32452
= 32453 1
+ 32423 32449
+ 32426 32452
= 32456 32443
= 32452 1
+ 1194 1541
+ 2169 6962
= 32460 1
+ 8332 1541
+ 1361 6962
= 32463 10001
spec 10034 127 10035
refl 32462
law 32466
subst 32464 1541 1050 32465 32467
+ 1 6962
= 32460 32469
refl 32459
law 32471
subst 32470 1194 8332 10036 32472
subst 32461 32462 32424 32468 32473
* 542 8
+ 2169 2171
= 32475 32476
spec 23569 1 23570
spec 32477 127 32478
subst 32458 32459 32424 32474 32479
refl 32455
law 32481
subst 32457 32449 32424 32480 32482
+ 1 32452
= 32453 32484
= 32451 1
+ 59 8059
+ 69 2289
= 32488 12250
refl 32487
law 32490
subst 32489 59 64 7850 32491
spec 13514 1 13515
spec 72 127 32493
subst 32486 32487 32423 32492 32494
refl 32450
law 32496
subst 32485 32448 32423 32495 32497
subst 32454 32455 32425 32483 32498
* 7335 1
+ 70 2171
= 32500 32501
* 150 1
+ 268 59
= 32503 32504
all 32505
spec 80 5 3331
spec 32506 394 32507
spec 32502 9459 32508
subst 32422 32450 32425 32499 32509
subst 32422 32425 32415 32447 32510
* 7332 128
* 7335 6491
= 32513 32500
refl 32512
law 32515
subst 32514 128 9459 9484 32516
* 1 6491
= 32417 32518
refl 32416
law 32520
subst 32519 505 7332 7340 32521
subst 32419 32512 32420 32517 32522
subst 32419 32420 32415 32511 32523
subst 32418 32416 32415 32524 32521
+ 8332 8059
+ 64 32526
+ 1050 32527
+ 1361 2289
+ 7820 32529
+ 8027 32530
= 32531 1
+ 1050 32526
+ 64 32533
+ 8027 32529
+ 7820 32535
= 32536 27864
= 32535 1
+ 1050 8059
+ 8332 32539
+ 8027 2289
+ 1361 32541
= 32542 10001
+ 1 8027
= 9612 32544
spec 15 1050 3331
spec 32545 8059 32546
refl 32540
law 32548
subst 32543 32539 32413 32547 32549
+ 8027 10001
+ 1361 9612
= 32551 32552
+ 8131 8
+ 8131 1
+ 5 32555
= 32554 32556
all 32557
spec 34 1050 3331
spec 32558 8332 32559
spec 32553 8059 32560
subst 32538 32540 32414 32550 32561
refl 32534
law 32563
subst 32537 32533 32414 32562 32564
+ 8027 27864
+ 7820 9612
= 32566 32567
spec 32558 64 32559
spec 32568 32526 32569
subst 32532 32534 32415 32565 32570
* 505 1
+ 8059 32572
+ 1050 32573
+ 8027 32403
= 32575 9612
= 32403 1
+ 64 8332
+ 8059 32578
+ 7820 1361
+ 2289 32580
= 32581 1
+ 8059 8332
+ 64 32583
+ 2289 1361
+ 7820 32585
= 32586 27864
spec 12251 8332 12252
refl 32584
law 32589
subst 32587 32583 32526 32588 32590
spec 31877 8332 31878
subst 32582 32584 32527 32591 32592
= 32403 12249
= 32402 1
* 7332 1
* 7335 5
= 32597 1
+ 59 1194
+ 69 2169
= 32600 1
+ 64 1194
+ 7820 2169
= 32603 27864
refl 32602
law 32605
subst 32604 1194 8332 10036 32606
= 32600 23538
refl 32599
law 32609
subst 32608 59 64 7850 32610
subst 32601 32602 32578 32607 32611
spec 32502 1 32508
subst 32598 32599 32578 32612 32613
= 32402 64
refl 32572
law 32616
subst 32615 505 7332 7340 32617
subst 32595 32596 32578 32614 32618
refl 32573
law 32620
subst 32594 32572 32578 32619 32621
subst 32577 32579 32527 32593 32622
refl 32574
law 32624
subst 32576 32573 32527 32623 32625
+ 1 32403
= 32404 32627
+ 1541 32573
refl 32629
law 32630
subst 32628 1541 1050 32465 32631
subst 32412 32574 32528 32626 32632
subst 32412 32528 32415 32571 32633
subst 32412 32415 32416 32525 32634
subst 32406 128 17 32411 32635
subst 32399 505 142 32401 32636
mp 32395 32396 32637
intro 32638
mp 32392 3331 32639
intro 32640
gen 32641
mp 131 3331 32642
intro 32643
dne 32644
mp 32388 3331 32645
intro 32646
gen 32647
mp 146 3331 32648
intro 32649
dne 32650
intro 32651
intro 32652
gen 32653
gen 32654
gen 32655
gen 32656
mp 173 32384 32657
intro 32658
+ 20369 1
= 32660 148
imp 32661 89
all 32662
imp 32663 89
+ 1544 1
= 32665 20369
imp 32666 89
all 32667
imp 32668 89
+ 20369 8
= 32670 148
spec 32667 8 3331
+ 1544 18
= 32673 9459
+ 7307 1
= 32673 32675
= 32673 1
+ 5 9955
+ 1 32678
+ 505 128
+ 7307 6491
= 1 32681
= 32681 1
+ 7332 9459
+ 7335 6549
= 32685 1
+ 1 9955
+ 5 32687
spec 32 9955 27502
+ 394 9459
+ 5 32690
+ 542 6549
+ 17 32692
= 32693 25
= 32692 1
+ 1 20369
+ 5 1544
= 32697 8
spec 7338 127 7339
refl 32696
law 32700
subst 32698 20369 9955 32699 32701
+ 549 8
+ 5 6814
= 32703 32704
all 32705
spec 34 394 3331
spec 32706 1 32707
spec 20392 127 32708
subst 32695 32696 32687 32702 32709
refl 32691
law 32711
subst 32694 32690 32687 32710 32712
+ 7335 1
+ 17 6683
= 32714 32715
spec 27178 394 27179
spec 32716 9459 32717
subst 32686 32691 32688 32713 32718
subst 32686 32688 32679 32689 32719
+ 7332 128
+ 7335 6491
= 32722 32714
refl 32721
law 32724
subst 32723 128 9459 9484 32725
+ 1 6491
= 32681 32727
refl 32680
law 32729
subst 32728 505 7332 7340 32730
subst 32683 32721 32684 32726 32731
subst 32683 32684 32679 32720 32732
subst 32682 32680 32679 32733 32730
+ 9955 13
+ 9966 23250
= 32736 1
+ 1 7332
+ 127 32738
+ 5 7335
+ 142 32740
= 32741 1
+ 127 7332
+ 1 32743
+ 142 7335
+ 5 32745
= 32746 8
+ 142 25
= 32748 32337
spec 27637 5 27638
spec 32749 394 32750
refl 32744
law 32752
subst 32747 32743 32678 32751 32753
spec 10007 7332 27645
subst 32742 32744 32679 32754 32755
+ 394 13
+ 127 32757
+ 542 23250
+ 142 32759
= 32760 143
= 32759 1
+ 1 505
+ 5 7307
= 32764 8
refl 32763
law 32766
subst 32765 505 7332 7340 32767
spec 20392 5 32708
subst 32762 32763 32738 32768 32769
refl 32758
law 32771
subst 32761 32757 32738 32770 32772
+ 9966 1
+ 142 6683
= 32774 32775
= 23305 27634
all 32777
spec 23 127 3331
spec 32778 394 32779
spec 32776 13 32780
subst 32737 32758 32739 32773 32781
subst 32737 32739 32679 32756 32782
+ 9955 8
+ 9966 18
= 32785 32774
refl 32784
law 32787
subst 32786 8 13 23272 32788
+ 1 18
= 32673 32790
refl 32670
law 32792
subst 32791 20369 9955 32699 32793
subst 32677 32784 32735 32789 32794
subst 32677 32735 32679 32783 32795
subst 32677 32679 32680 32734 32796
subst 32676 128 17 32411 32797
subst 32674 505 142 32401 32798
mp 32671 32672 32799
intro 32800
mp 32669 3331 32801
intro 32802
gen 32803
mp 131 3331 32804
intro 32805
dne 32806
mp 32664 3331 32807
intro 32808
gen 32809
mp 146 3331 32810
intro 32811
dne 32812
intro 32813
intro 32814
gen 32815
gen 32816
gen 32817
gen 32818
mp 160 32659 32819
intro 32820
= 10005 17
spec 11695 8 3331
+ 394 18
= 32824 1
= 32824 13
subst 6493 6491 127 3331 6502
subst 1936 127 6491 32827 6042
+ 1 6549
+ 6492 5
= 1 32830
= 32830 1
+ 6552 5
= 32833 1
+ 5 9481
spec 32 142 27502
+ 17 505
= 32837 25
refl 10006
law 32839
subst 32838 143 9481 9656 32840
+ 6552 1
+ 17 4081
= 32842 32843
spec 27178 142 27179
spec 32844 1 32845
subst 32834 10006 32835 32841 32846
subst 32834 32835 32829 32836 32847
= 32830 13
refl 10024
law 32850
subst 32849 6491 6549 6557 32851
subst 32832 32358 32829 32848 32852
subst 32831 10024 32829 32853 32851
+ 142 13
+ 394 23250
= 32856 1
+ 5 6492
= 32858 8
refl 32727
law 32860
subst 32859 6491 6549 6557 32861
spec 20393 1 20394
spec 27636 5 32863
subst 32857 32727 32829 32862 32864
= 32824 4081
refl 10005
law 32867
subst 32866 8 13 23272 32868
subst 32825 32855 32829 32865 32869
subst 32825 32829 10024 32854 32870
subst 32826 6491 127 32828 32871
subst 32825 128 17 32411 32872
mp 32822 32823 32873
intro 32874
mp 11697 3331 32875
intro 32876
gen 32877
mp 131 3331 32878
intro 32879
dne 32880
mp 15267 3331 32881
intro 32882
gen 32883
mp 131 3331 32884
intro 32885
dne 32886
intro 32887
intro 32888
gen 32889
gen 32890
gen 32891
mp 141 32821 32892
intro 32893
= 9866 1
spec 121 0 3331
= 9805 1
subst 32897 5 1 3331 9869
mp 32895 32896 32898
intro 32899
intro 32900
gen 32901
gen 32902
mp 126 32894 32903
intro 32904
= 11255 208
spec 115 51 3331
= 1 6
subst 32908 208 246 12113 32162
subst 12090 246 208 32909 12087
mp 32906 32907 32910
intro 32911
gen 32912
mp 118 32905 32913
intro 32914
spec 110 1 3331
mp 3 32916 21707
intro 32917
gen 32918
mp 113 32915 32919
intro 32920
= 10671 1
spec 105 0 3331
mp 32922 32923 12095
intro 32924
gen 32925
mp 108 32921 32926
intro 32927
= 13418 0
spec 100 0 3331
mp 32929 32930 13422
intro 32931
gen 32932
mp 103 32928 32933
intro 32934
spec 95 1 3331
mp 56 32936 12106
intro 32937
gen 32938
mp 98 32935 32939
intro 32940
spec 90 51 3331
mp 53 32942 12745
intro 32943
gen 32944
mp 93 32941 32945
intro 32946
* 69 208
* 17 236
= 32948 32949
imp 84 32950
all 32951
* 59 0
* 5 13418
= 32953 32954
ind 84
* 69 0
= 32957 1
= 14504 70
refl 13419
law 32960
subst 32959 0 13418 13425 32961
= 1 14504
mul0 5
law 32964
subst 32963 13419 0 32965 32961
subst 4148 13419 32954 32962 32966
mul0 59
law 32968
subst 32958 0 32954 32967 32969
mp 32955 32956 32970
* 378 6
= 32972 1
+ 82 69
* 378 5
+ 32975 378
= 32976 1
+ 83 69
+ 30218 378
= 32979 1
* 17 13484
* 127 13485
= 32982 268
mulS 5 1
law 32984
subst 13489 236 13484 32985 13522
refl 32981
law 32987
subst 32983 13484 236 32986 32988
= 1 32982
* 127 1090
+ 30218 268
= 32991 32992
spec 9476 59 9477
spec 32993 5 32994
subst 32990 32981 32978 32995 32988
subst 32980 32981 32949 32989 32996
= 32976 29391
refl 32974
law 32999
subst 32998 82 83 3331 33000
subst 32977 32978 32949 32997 33001
mulS 69 1
law 33003
subst 32973 32974 32949 33002 33004
intro 33005
gen 33006
mp 32952 32971 33007
gen 33008
gen 33009
mp 87 32947 33010
intro 33011
* 2679 5
= 33013 1
* 1 18
* 5 2679
= 33016 1
+ 7847 64
+ 8059 7820
= 33019 1
+ 70 64
+ 163 7820
= 33022 12960
spec 66 1 3331
spec 65 5 33024
refl 33021
law 33026
subst 33023 64 59 33025 33027
= 33019 31831
spec 65 17 33024
refl 33018
law 33031
subst 33029 7847 70 33030 33032
subst 33020 33021 77 33028 33033
* 5 128
+ 8059 59
= 33035 33036
spec 73 17 12752
spec 33037 5 33038
subst 33017 33018 77 33034 33039
* 2679 1
* 1 2679
= 33041 33042
spec 66 18 3331
spec 33043 1 33044
subst 33014 33015 77 33040 33045
gen 33046
gen 33047
gen 33048
mp 81 33012 33049
intro 33050
* 17 31955
+ 69 235
= 33052 33053
imp 72 33054
all 33055
* 5 10671
+ 59 13419
= 33057 33058
ind 72
* 17 9866
= 33061 1
= 69 1
+ 59 0
+ 69 0
= 33065 1090
refl 33064
law 33067
subst 33066 0 13419 32966 33068
= 1 33065
add0 59
law 33071
subst 33070 33064 59 33072 33068
subst 33063 33064 33058 33069 33073
= 33061 70
refl 33057
law 33076
subst 33075 10671 1 12095 33077
subst 33062 59 33058 33074 33078
mp 33059 33060 33079
* 127 31970
= 33081 1
* 17 9
* 127 31968
= 33084 1
+ 68 17
* 127 18
+ 33087 127
= 33088 1
+ 71 17
+ 378 163
+ 33091 127
= 33092 1
+ 70 17
+ 69 33094
+ 163 127
+ 378 33096
= 33097 1277
mulS 17 1
law 33099
subst 31676 235 33094 33100 31678
refl 33095
law 33102
subst 33098 33094 235 33101 33103
+ 33091 1
+ 378 12960
= 33105 33106
+ 21759 1
+ 1308 8
= 33108 33109
all 33110
spec 23 69 3331
spec 33111 70 33112
spec 33107 17 33113
subst 33093 33095 33053 33104 33114
= 33088 9459
refl 33086
law 33117
subst 33116 68 71 3331 33118
subst 33089 33090 33053 33115 33119
mulS 17 8
law 33121
subst 33085 33086 33053 33120 33122
= 33081 268
refl 33052
law 33125
subst 33124 31955 9 31973 33126
subst 33082 33083 33053 33123 33127
intro 33128
gen 33129
mp 33056 33080 33130
gen 33131
gen 33132
mp 75 33051 33133
intro 33134
= 236 30977
imp 65 33136
all 33137
= 13418 48
ind 65
= 13419 1
subst 19874 48 0 19872 19876
subst 33141 0 48 33142 13422
mp 33139 33140 33143
* 6 17
= 1 33145
spec 62 1 3331
spec 61 5 33147
refl 30977
law 33149
subst 33146 30977 13487 33148 33150
subst 13526 59 64 3331 13528
subst 13486 13487 30977 33151 33152
subst 13490 13484 30977 33153 32985
intro 33154
gen 33155
mp 33138 33144 33156
gen 33157
mp 67 33135 33158
intro 33159
* 6 208
+ 236 208
= 33161 33162
imp 61 33163
all 33164
+ 13418 0
= 31095 33166
ind 61
= 31099 1
+ 13419 0
= 1 33170
add0 13418
law 33172
refl 33166
law 33174
subst 33171 33166 13418 33173 33175
subst 4148 13418 33166 33176 13425
subst 33169 0 33166 33177 31103
mp 33167 33168 33178
* 183 6
= 33180 1
+ 21991 183
= 33182 1
+ 60 6
+ 69 5
+ 33185 183
= 33186 1
+ 60 5
s 33188
+ 33185 17
s 33190
= 33191 1
+ 13484 1
s 33193
+ 13485 5
s 33195
= 33196 1
+ 13484 208
+ 13485 6
= 33199 32187
refl 33198
law 33201
subst 33200 13484 236 32986 33202
= 1 33199
addS 13484 1
law 33205
subst 33204 33198 33194 33206 33202
subst 33197 33198 33162 33203 33207
= 33191 208
+ 33185 1
+ 1090 5
= 33210 33211
+ 475 1
+ 1277 5
= 33213 33214
all 33215
spec 29 59 3331
spec 33216 1 33217
spec 33212 5 33218
refl 33189
law 33220
subst 33209 33188 33193 33219 33221
subst 33192 33194 33162 33208 33222
addS 60 5
law 33224
subst 33187 33189 33162 33223 33225
= 33182 32191
subst 33227 58 60 3331 31218
subst 33183 33184 33162 33226 33228
mulS 6 1
law 33230
subst 33181 31216 33162 33229 33231
intro 33232
gen 33233
mp 33165 33179 33234
gen 33235
mp 63 33160 33236
intro 33237
* 51 208
= 33239 208
imp 56 33240
all 33241
* 51 0
= 33243 0
ind 56
mul0 51
law 33246
mp 33244 33245 33247
* 51 6
= 33249 1
+ 55 51
+ 790 51
= 33252 1
+ 55 0
s 33254
+ 790 0
s 33256
= 33257 1
subst 12105 55 1 3331 12108
= 33257 208
add0 55
law 33261
refl 33255
law 33263
subst 33260 33254 55 33262 33264
subst 33258 12076 208 33259 33265
addS 55 0
law 33267
subst 33253 33255 208 33266 33268
mulS 51 1
law 33270
subst 33250 33251 208 33269 33271
intro 33272
gen 33273
mp 33242 33248 33274
mp 57 33238 33275
intro 33276
= 12741 1
+ 13418 1
+ 13419 5
= 33280 1
= 33280 13
refl 33279
law 33283
subst 33282 13418 0 13422 33284
subst 33281 2 1 21707 33285
mulS 1 0
law 33287
subst 33278 33279 1 33286 33288
gen 33289
mp 54 33277 33290
intro 33291
* 0 208
= 33293 0
imp 49 33294
all 33295
= 2408 0
ind 49
mp 33297 33298 12886
* 0 6
= 33300 1
+ 48 0
+ 19873 0
= 33303 1
add0 48
law 33305
subst 33304 48 0 3331 33306
mulS 0 1
law 33308
subst 33301 33302 0 33307 33309
intro 33310
gen 33311
mp 33296 33299 33312
mp 50 33292 33313
intro 33314
= 128 25
imp 33316 3096
= 143 8
imp 33318 16125
all 33319
spec 40 17 3331
spec 33320 5 33321
spec 33317 1 33322
= 150 1
= 22807 1
spec 14 5 12086
subst 33325 13 8 33326 3331
subst 33324 42 8 33327 22842
mp 36 33323 33328
intro 33329
gen 33330
gen 33331
gen 33332
mp 47 33315 33333
intro 33334
+ 17 208
= 33336 31955
imp 33337 37
imp 38 33338
all 33339
= 9866 10671
imp 33341 119
ind 38
subst 32897 10671 1 12095 3331
subst 1324 9866 1 33344 9872
intro 33345
mp 33342 33343 33346
= 32231 9
inj 25 8
law 33349
+ 127 6
= 33351 1
subst 33352 31955 9 31973 3331
= 1 33351
addS 17 1
law 33355
refl 33336
law 33357
subst 33354 33336 32231 33356 33358
subst 32234 33336 9 33353 33359
mp 33348 33350 33360
mp 36 3331 33361
intro 33362
intro 33363
gen 33364
mp 33340 33347 33365
gen 33366
gen 33367
mp 41 33335 33368
intro 33369
+ 127 18
= 33371 1
+ 2679 5
= 33373 1
+ 23250 1
+ 2660 1
= 33376 27891
spec 27178 17 27179
spec 33377 1 33378
= 33373 13
spec 20401 5 20402
refl 19
law 33382
subst 33380 18 23250 33381 33383
subst 33374 33375 31 33379 33384
= 1 33373
+ 2679 1
= 33387 27890
spec 10026 5 10027
spec 33388 1 33389
subst 33386 19 20 33390 33383
subst 33372 19 31 33385 33391
gen 33392
gen 33393
gen 33394
mp 35 33370 33395
intro 33396
+ 17 13
+ 150 17
= 1 33399
spec 10026 1 10027
spec 27177 5 33401
refl 26
law 33403
subst 33400 26 33398 33402 33404
= 33371 128
refl 20
law 33407
subst 33406 8 13 23272 33408
subst 33372 33398 26 33405 33409
subst 33374 20 26 33410 33390
gen 33411
gen 33412
gen 33413
mp 30 33397 33414
intro 33415
+ 18 208
+ 17 31955
= 33417 33418
imp 21 33419
all 33420
+ 8 0
+ 5 10671
= 33422 33423
ind 21
+ 18 0
= 33426 1
= 18 25
= 1 9866
refl 10671
law 33430
subst 33429 10671 1 12095 33431
subst 33428 1 10671 33432 9881
add0 8
law 33434
subst 33427 8 33423 33433 33435
mp 33424 33425 33436
+ 2679 6
= 33438 1
s 19
s 33373
= 33441 1
s 20
s 33371
= 33444 1
+ 17 9
+ 127 31968
= 33447 128
refl 33446
law 33449
subst 33448 9 31955 31976 33450
= 1 33447
addS 17 8
law 33453
subst 33452 33446 33443 33454 33450
subst 33445 33446 33418 33451 33455
= 33441 208
refl 33440
law 33458
subst 33457 19 20 3331 33459
subst 33442 33443 33418 33456 33460
addS 18 1
law 33462
subst 33439 33440 33418 33461 33463
intro 33464
gen 33465
mp 33421 33437 33466
gen 33467
gen 33468
mp 24 33416 33469
intro 33470
= 31955 29569
imp 14 33472
all 33473
= 10671 2
ind 14
= 1 23299
refl 2
law 33478
subst 33477 2 1 21707 33479
subst 32895 1 2 33480 12095
mp 33475 33476 33481
s 13
= 1 29572
spec 11 1 3331
spec 10 5 33485
subst 33484 29569 33483 33486 29616
= 31968 208
refl 9
law 33489
subst 33488 8 13 3331 33490
subst 31969 33483 29569 33487 33491
subst 32199 9 29569 33492 31973
intro 33493
gen 33494
mp 33474 33482 33495
gen 33496
mp 16 33471 33497
intro 33498
+ 6 208
s 31955
= 33500 33501
imp 10 33502
all 33503
+ 208 0
= 33505 12091
ind 10
+ 6 0
= 33508 1
subst 32140 1 10671 33432 32162
add0 208
law 33511
subst 33509 208 12091 33510 33512
mp 33506 33507 33513
+ 183 6
= 33515 1
s 7
s 29575
= 33518 1
s 9
s 31968
= 33521 208
refl 33520
law 33523
subst 33522 9 31955 31976 33524
= 33518 208
refl 33517
law 33527
subst 33526 7 9 3331 33528
subst 33519 33520 33501 33525 33529
addS 6 1
law 33531
subst 33516 33517 33501 33530 33532
intro 33533
gen 33534
mp 33504 33514 33535
gen 33536
mp 12 33499 33537
intro 33538
+ 0 208
= 33540 208
imp 3 33541
all 33542
= 12881 0
ind 3
mp 33544 33545 12883
+ 0 6
= 33547 1
s 2
s 23299
= 33550 208
refl 33549
law 33552
subst 33551 2 1 3331 33553
addS 0 1
law 33555
subst 33548 33549 208 33554 33556
intro 33557
gen 33558
mp 33543 33546 33559
mp 4 33539 33560"
run_cmd PeanisMeta.Checked.install ``target ``certificate `LucasPA.Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = (Nat.succ n2)) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n3) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n3)))) → False)) → False) → (((∀ n6 : Nat, (((n3 * n6) = n2) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n3) → False)) → False) → ((((n3 * n4) + n6) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)))))))) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = (Nat.succ n2)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → ((∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))))))) → ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n3)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n3)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n3))))) → ((∃ n6 : Nat, ((n3 * n6) = n2)) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n3)) ∧ (((n3 * n4) + n6) = n2))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))) → False)))))))) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))))))))))) :=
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

end LucasPA
