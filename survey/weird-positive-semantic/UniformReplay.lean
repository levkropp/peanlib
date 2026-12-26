-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact UniformReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace UniformKernel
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

end UniformKernel



namespace UniformKernel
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

end UniformKernel



namespace UniformKernel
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

end UniformKernel



namespace UniformKernel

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

end UniformKernel



namespace UniformKernel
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

end UniformKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace UniformKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``UniformKernel.Term.var
  | "z" => some ``UniformKernel.Term.zero
  | "s" => some ``UniformKernel.Term.succ
  | "+" => some ``UniformKernel.Term.add
  | "*" => some ``UniformKernel.Term.mul
  | "bot" => some ``UniformKernel.Form.bot
  | "=" => some ``UniformKernel.Form.eq
  | "in" => some ``UniformKernel.Form.mem
  | "imp" => some ``UniformKernel.Form.imp
  | "all" => some ``UniformKernel.Form.allN
  | "allS" => some ``UniformKernel.Form.allS
  | "refl" => some ``UniformKernel.Law.refl
  | "inj" => some ``UniformKernel.Law.injective
  | "nz" => some ``UniformKernel.Law.nonzero
  | "add0" => some ``UniformKernel.Law.addZero
  | "addS" => some ``UniformKernel.Law.addSucc
  | "mul0" => some ``UniformKernel.Law.mulZero
  | "mulS" => some ``UniformKernel.Law.mulSucc
  | "?" => some ``UniformKernel.Proof.hole
  | "hyp" => some ``UniformKernel.Proof.hyp
  | "law" => some ``UniformKernel.Proof.law
  | "intro" => some ``UniformKernel.Proof.intro
  | "mp" => some ``UniformKernel.Proof.app
  | "dne" => some ``UniformKernel.Proof.dne
  | "gen" => some ``UniformKernel.Proof.genN
  | "genS" => some ``UniformKernel.Proof.genS
  | "spec" => some ``UniformKernel.Proof.specN
  | "specS" => some ``UniformKernel.Proof.specS
  | "subst" => some ``UniformKernel.Proof.subst
  | "ind" => some ``UniformKernel.Proof.ind
  | "comp" => some ``UniformKernel.Proof.comp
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

end UniformKernel.Export



namespace UniformMeta.Direct
open UniformKernel Lean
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
  | term (t : UniformKernel.Term)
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

def termM : UniformKernel.Term → M Expr
  | .var n => do aM ``UniformKernel.Term.var #[← natM n]
  | .zero => cM ``UniformKernel.Term.zero
  | .succ x => do aM ``UniformKernel.Term.succ #[← termM x]
  | .add x y => do aM ``UniformKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``UniformKernel.Term.mul #[← termM x,← termM y]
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

end UniformMeta.Direct

open UniformKernel Lean
namespace UniformMeta.Checked
open UniformMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (UniformKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : UniformKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : UniformKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end UniformMeta.Checked

namespace UniformMeta.Checked
open UniformKernel Lean Direct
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
end UniformMeta.Checked



namespace UniformReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : UniformKernel.Form :=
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
v n3
s 22
+ 23 2
v n7
= 24 25
imp 26 8
all 27
imp 28 8
s 12
+ 30 2
v n4
* 23 32
s 33
= 31 34
imp 35 8
all 36
imp 37 8
v n5
* 2 34
+ 40 12
= 39 41
imp 42 8
all 43
imp 44 8
imp 45 8
imp 38 46
imp 47 8
s 4
+ 49 2
s 23
* 51 32
s 52
= 50 53
imp 54 8
all 55
imp 56 8
* 2 53
+ 58 4
= 39 59
imp 60 8
all 61
imp 62 8
imp 63 8
imp 57 64
imp 65 8
= 3 22
imp 67 8
all 68
imp 69 8
* 22 2
= 71 25
imp 72 8
all 73
imp 74 8
imp 75 8
imp 70 76
imp 77 8
+ 4 12
= 2 79
imp 78 80
imp 78 8
= 2 4
imp 82 83
imp 84 8
imp 81 85
imp 86 8
imp 66 87
imp 48 88
imp 29 89
all 90
all 91
all 92
s 32
* 94 4
s 95
= 24 96
imp 97 8
all 98
imp 99 8
* 2 96
+ 101 22
= 12 102
imp 103 8
all 104
imp 105 8
imp 106 8
imp 100 107
imp 108 8
imp 109 8
imp 93 110
imp 111 8
imp 112 8
imp 21 113
imp 114 8
imp 115 8
all 116
imp 117 8
imp 118 8
all 119
imp 120 8
= 31 4
imp 122 8
all 123
imp 124 8
imp 125 8
imp 121 126
imp 127 8
imp 128 8
all 129
imp 130 8
= 3 4
imp 132 8
all 133
imp 134 8
v n6
= 24 136
imp 137 8
all 138
imp 139 8
imp 83 8
= 71 136
imp 142 8
all 143
imp 144 8
imp 80 8
imp 145 146
imp 147 8
imp 148 8
imp 70 149
imp 150 8
imp 141 151
imp 66 152
imp 48 153
imp 140 154
all 155
all 156
all 157
* 23 4
s 159
= 24 160
imp 161 8
all 162
imp 163 8
* 2 160
+ 165 22
= 12 166
imp 167 8
all 168
imp 169 8
imp 170 8
imp 164 171
imp 172 8
imp 173 8
imp 158 174
imp 175 8
imp 176 8
imp 21 177
imp 178 8
imp 179 8
all 180
imp 181 8
imp 182 8
all 183
imp 184 8
imp 185 8
imp 135 186
imp 187 8
imp 188 8
imp 189 8
imp 131 190
imp 191 8
imp 192 135
all 193
= 24 0
imp 195 8
all 196
imp 197 8
= 71 0
imp 199 8
all 200
imp 201 8
imp 202 8
imp 70 203
imp 204 8
imp 205 80
imp 205 8
imp 207 83
imp 208 8
imp 206 209
imp 210 8
imp 66 211
imp 48 212
imp 198 213
all 214
all 215
all 216
= 24 6
imp 218 8
all 219
imp 220 8
+ 13 22
= 12 222
imp 223 8
all 224
imp 225 8
imp 226 8
imp 221 227
imp 228 8
imp 229 8
imp 217 230
imp 231 8
imp 232 8
imp 21 233
imp 234 8
imp 235 8
all 236
imp 237 8
imp 238 8
all 239
imp 240 8
imp 135 8
imp 241 242
imp 243 8
imp 244 8
all 245
imp 246 8
= 3 0
imp 248 8
all 249
imp 250 8
imp 202 146
imp 252 8
imp 253 8
imp 70 254
imp 255 8
imp 141 256
imp 66 257
imp 48 258
imp 198 259
all 260
all 261
all 262
imp 21 8
imp 263 264
imp 265 8
imp 266 8
imp 21 267
imp 268 8
imp 269 8
all 270
imp 271 8
imp 272 8
all 273
imp 274 8
imp 275 8
imp 251 276
imp 277 8
imp 278 8
imp 279 8
imp 247 280
imp 281 8
imp 282 8
= 31 136
imp 284 8
all 285
imp 286 8
* 30 25
s 288
= 50 289
imp 290 8
all 291
imp 292 8
v n8
* 2 289
+ 295 4
= 294 296
imp 297 8
all 298
imp 299 8
imp 300 8
imp 293 301
imp 302 8
* 30 22
s 304
= 50 305
imp 306 8
all 307
imp 308 8
* 2 305
+ 310 4
= 32 311
imp 312 8
all 313
imp 314 8
imp 315 8
imp 309 316
imp 317 8
imp 303 318
imp 287 319
all 320
all 321
imp 322 8
imp 109 323
imp 324 8
imp 325 8
all 326
imp 327 8
imp 328 8
all 329
imp 330 8
all 331
all 332
all 333
all 334
imp 335 8
imp 283 336
imp 337 8
imp 338 8
imp 194 339
imp 340 8"
noncomputable def certificate : UniformKernel.Proof :=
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
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
+ 51 1
* 51 5
s 342
= 341 343
imp 344 89
all 345
imp 346 89
* 1 343
+ 348 0
= 17 349
imp 350 89
all 351
imp 352 89
imp 353 89
imp 347 354
imp 355 89
+ 246 1
= 357 0
imp 358 89
all 359
imp 360 89
s 246
* 362 127
s 363
= 7 364
imp 365 89
all 366
imp 367 89
* 1 364
+ 369 5
= 225 370
imp 371 89
all 372
imp 373 89
imp 374 89
imp 368 375
imp 376 89
= 341 112
imp 378 89
all 379
imp 380 89
* 112 1
= 382 0
imp 383 89
all 384
imp 385 89
imp 386 89
imp 381 387
imp 388 89
+ 5 17
= 1 390
imp 389 391
imp 389 89
= 1 5
imp 393 394
imp 395 89
imp 392 396
imp 397 89
imp 377 398
imp 321 399
imp 361 400
all 401
all 402
all 403
= 357 343
imp 405 89
all 406
imp 407 89
+ 348 112
= 17 409
imp 410 89
all 411
imp 412 89
imp 413 89
imp 408 414
imp 415 89
imp 416 89
imp 404 417
imp 418 89
imp 419 89
imp 356 420
imp 421 89
imp 422 89
all 423
imp 424 89
imp 425 89
all 426
imp 427 89
= 341 5
imp 429 89
all 430
imp 431 89
imp 432 89
imp 428 433
imp 434 89
imp 435 89
all 436
imp 437 89
= 341 0
imp 439 89
all 440
imp 441 89
imp 394 89
imp 391 89
imp 386 444
imp 445 89
imp 446 89
imp 381 447
imp 448 89
imp 443 449
imp 377 450
imp 321 451
imp 361 452
all 453
all 454
all 455
imp 356 89
imp 456 457
imp 458 89
imp 459 89
imp 356 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 465 89
all 466
imp 467 89
imp 468 89
imp 442 469
imp 470 89
imp 471 89
imp 472 89
imp 438 473
imp 474 89
imp 475 89
v n7
= 357 477
imp 478 89
all 479
imp 480 89
= 382 477
imp 482 89
all 483
imp 484 89
imp 485 89
imp 381 486
imp 487 89
imp 488 391
imp 488 89
imp 490 394
imp 491 89
imp 489 492
imp 493 89
imp 377 494
imp 321 495
imp 481 496
all 497
all 498
all 499
s 231
= 357 501
imp 502 89
all 503
imp 504 89
* 1 501
+ 506 112
= 17 507
imp 508 89
all 509
imp 510 89
imp 511 89
imp 505 512
imp 513 89
imp 514 89
imp 500 515
imp 516 89
imp 517 89
imp 356 518
imp 519 89
imp 520 89
all 521
imp 522 89
imp 523 89
all 524
imp 525 89
imp 186 89
imp 526 527
imp 528 89
imp 529 89
all 530
imp 531 89
v n6
= 357 533
imp 534 89
all 535
imp 536 89
= 382 533
imp 538 89
all 539
imp 540 89
imp 541 444
imp 542 89
imp 543 89
imp 381 544
imp 545 89
imp 443 546
imp 377 547
imp 321 548
imp 537 549
all 550
all 551
all 552
* 246 5
s 554
= 357 555
imp 556 89
all 557
imp 558 89
* 1 555
+ 560 112
= 17 561
imp 562 89
all 563
imp 564 89
imp 565 89
imp 559 566
imp 567 89
imp 568 89
imp 553 569
imp 570 89
imp 571 89
imp 356 572
imp 573 89
imp 574 89
all 575
imp 576 89
imp 577 89
all 578
imp 579 89
imp 580 89
imp 432 581
imp 582 89
imp 583 89
imp 584 89
imp 532 585
imp 586 89
imp 587 432
all 588
= 341 6
imp 590 89
all 591
imp 592 89
all 593
= 341 17
imp 595 89
all 596
imp 597 89
= 341 69
imp 599 89
all 600
imp 601 89
imp 432 602
imp 598 603
all 604
all 605
= 382 17
imp 607 89
all 608
imp 609 89
= 382 69
imp 611 89
all 612
imp 613 89
imp 610 614
all 615
all 616
all 617
imp 173 108
all 619
all 620
= 25 69
imp 622 89
all 623
imp 624 89
imp 432 625
all 626
all 627
= 8 112
imp 629 89
all 630
imp 631 89
= 59 17
imp 633 89
all 634
imp 635 89
imp 632 636
imp 432 637
all 638
imp 121 89
imp 639 640
imp 641 89
imp 642 89
imp 432 643
imp 644 89
imp 645 89
all 646
imp 647 89
all 648
all 649
= 264 17
imp 651 89
all 652
imp 653 89
imp 654 89
imp 263 655
imp 656 89
imp 657 89
all 658
imp 659 89
all 660
all 661
imp 301 292
all 663
all 664
all 665
all 666
imp 292 89
all 668
imp 669 89
all 670
all 671
all 672
imp 432 197
all 674
* 5 5
* 5 676
s 677
= 58 678
imp 679 89
all 680
imp 681 89
imp 432 682
all 683
* 112 17
* 685 59
* 148 70
= 686 687
all 688
all 689
all 690
all 691
= 341 127
imp 693 89
all 694
imp 695 89
= 8 127
imp 697 89
all 698
imp 699 89
= 59 225
imp 701 89
all 702
imp 703 89
imp 700 704
imp 432 705
all 706
= 25 112
imp 708 89
all 709
imp 710 89
* 168 225
s 712
* 713 5
* 246 225
s 715
* 716 1
s 717
= 714 718
imp 719 89
all 720
imp 721 89
imp 722 89
all 723
imp 724 89
imp 219 725
imp 711 726
imp 707 727
imp 696 728
all 729
all 730
all 731
all 732
s 70
* 5 734
+ 735 1
* 17 736
s 737
s 69
* 739 734
= 738 740
all 741
all 742
all 743
= 59 112
imp 745 89
all 746
imp 747 89
imp 204 748
imp 432 749
all 750
= 7 112
imp 752 89
all 753
imp 754 89
* 6 127
s 756
* 757 1
* 308 17
s 759
= 758 760
imp 761 89
all 762
imp 763 89
imp 755 764
all 765
imp 766 89
all 767
imp 768 89
imp 751 769
imp 598 770
all 771
all 772
s 251
+ 685 5
* 774 775
+ 17 776
* 1 775
+ 778 17
* 779 246
+ 780 5
= 777 781
all 782
all 783
all 784
all 785
* 308 1
= 787 5
imp 788 89
all 789
imp 790 89
+ 225 5
= 792 314
imp 793 89
all 794
imp 795 89
imp 796 89
imp 312 797
imp 798 89
imp 791 799
imp 321 800
all 801
all 802
all 803
all 804
all 805
= 59 127
imp 807 89
all 808
imp 809 89
imp 632 810
imp 432 811
all 812
= 5 314
imp 814 89
all 815
imp 816 89
imp 817 89
imp 312 818
imp 819 89
= 169 225
imp 821 89
all 822
imp 823 89
* 168 533
s 825
= 7 826
imp 827 89
all 828
imp 829 89
* 1 826
+ 831 5
= 477 832
imp 833 89
all 834
imp 835 89
imp 836 89
imp 830 837
imp 838 89
= 112 832
imp 840 89
all 841
imp 842 89
imp 843 89
imp 830 844
imp 845 89
imp 839 846
imp 824 847
all 848
all 849
imp 850 89
imp 820 851
imp 852 89
imp 853 89
all 854
imp 855 89
imp 632 856
imp 813 857
imp 381 858
all 859
all 860
all 861
all 862
imp 292 700
all 864
all 865
all 866
all 867
= 128 5
imp 869 89
all 870
imp 871 89
* 168 127
s 873
= 7 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 5
= 112 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
imp 839 887
imp 824 888
all 889
all 890
imp 891 89
all 892
imp 893 89
imp 872 894
imp 639 895
imp 432 896
all 897
all 898
all 899
all 900
= 169 533
imp 902 89
all 903
imp 904 89
* 168 477
s 906
= 7 907
imp 908 89
all 909
imp 910 89
v n8
* 1 907
+ 913 5
= 912 914
imp 915 89
all 916
imp 917 89
imp 918 89
imp 911 919
imp 920 89
imp 921 292
imp 905 922
all 923
all 924
imp 925 89
imp 514 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 931 89
all 932
imp 933 89
all 934
all 935
all 936
all 937
imp 938 89
imp 476 939
imp 940 89
hyp
mp 589 942 942
mp 476 942 942
mp 938 944 942
intro 945
mp 941 943 946
intro 947
intro 948
imp 700 636
imp 432 950
all 951
+ 225 17
+ 953 1
= 954 5
imp 955 89
all 956
imp 957 89
imp 958 89
imp 952 959
imp 960 89
imp 961 89
imp 432 962
imp 963 89
imp 964 89
all 965
+ 533 112
+ 967 1
= 968 5
imp 969 89
all 970
imp 971 89
imp 972 89
imp 639 973
imp 974 89
imp 975 89
imp 432 976
imp 977 89
imp 978 89
all 979
imp 980 89
spec 649 113 942
spec 981 5 982
* 226 5
s 984
= 224 985
imp 986 89
all 987
imp 988 89
* 1 985
+ 990 127
= 17 991
imp 992 89
all 993
imp 994 89
imp 995 89
imp 989 996
imp 997 89
= 169 477
imp 999 89
all 1000
imp 1001 89
* 168 912
s 1003
= 7 1004
imp 1005 89
all 1006
imp 1007 89
v n9
* 1 1004
+ 1010 5
= 1009 1011
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
imp 1008 1016
imp 1017 89
imp 1018 292
imp 1002 1019
all 1020
all 1021
imp 1022 89
imp 998 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
imp 921 887
imp 905 1032
all 1033
all 1034
imp 1035 89
all 1036
+ 225 1
= 1038 5
imp 1039 89
all 1040
imp 1041 89
= 8 225
imp 1043 89
all 1044
imp 1045 89
imp 1046 636
imp 432 1047
all 1048
+ 533 1
= 1050 5
imp 1051 89
all 1052
imp 1053 89
imp 1018 887
imp 1002 1055
all 1056
all 1057
imp 1058 89
all 1059
imp 1060 89
imp 1054 1061
imp 1049 1062
imp 432 1063
+ 477 1
= 1065 5
imp 1066 89
all 1067
imp 1068 89
* 168 1009
s 1070
= 7 1071
imp 1072 89
all 1073
imp 1074 89
v n10
* 1 1071
+ 1077 5
= 1076 1078
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
imp 1075 1083
imp 1084 89
imp 1085 887
imp 824 1086
all 1087
all 1088
imp 1089 89
all 1090
imp 1091 89
imp 1069 1092
imp 639 1093
imp 432 1094
all 1095
+ 912 1
= 1097 5
imp 1098 89
all 1099
imp 1100 89
v n11
= 1102 832
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 830 1107
imp 1108 89
imp 1109 887
imp 824 1110
all 1111
all 1112
imp 1113 89
all 1114
imp 1115 89
imp 1101 1116
imp 639 1117
imp 432 1118
all 1119
all 1120
spec 900 127 942
spec 1121 112 1122
spec 1096 17 1123
spec 1064 1 1124
mp 432 1125 942
mp 952 1126 942
= 1038 953
imp 1128 89
all 1129
imp 1130 89
= 1050 967
imp 1132 89
all 1133
imp 1134 89
imp 972 1054
imp 1135 1136
= 1065 17
imp 1138 89
all 1139
imp 1140 89
imp 108 1069
imp 1141 1142
all 1143
+ 127 5
spec 125 127 942
spec 1144 1145 1146
spec 1137 1 1147
= 1145 1145
spec 1129 5 942
refl 1145
law 1151
mp 1149 1150 1152
intro 1153
mp 1131 1148 1154
mp 958 1155 942
mp 1042 1127 1156
+ 226 1
s 533
* 1159 5
s 1160
= 1158 1161
imp 1162 89
all 1163
imp 1164 89
* 1 1161
+ 1166 225
= 17 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
imp 1165 1172
imp 1173 89
= 169 912
imp 1175 89
all 1176
imp 1177 89
imp 1085 292
imp 1178 1179
all 1180
all 1181
imp 1182 89
imp 1174 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
* 226 112
s 1192
= 224 1193
imp 1194 89
all 1195
imp 1196 89
* 1 1193
+ 1198 127
= 5 1199
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
imp 1197 1204
imp 1205 89
= 7 713
imp 1207 89
all 1208
imp 1209 89
* 1 713
+ 1211 5
= 127 1212
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
imp 1210 1217
imp 1218 89
= 112 1212
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1210 1224
imp 1225 89
imp 1219 1226
imp 1002 1227
all 1228
all 1229
imp 1230 89
imp 1206 1231
imp 1232 89
imp 1233 89
all 1234
imp 1046 748
imp 432 1236
all 1237
= 8 533
imp 1239 89
all 1240
imp 1241 89
imp 1242 810
imp 432 1243
all 1244
* 1159 127
s 1246
= 169 1247
imp 1248 89
all 1249
imp 1250 89
* 1 1247
+ 1252 17
= 5 1253
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
imp 1251 1258
imp 1259 89
= 225 832
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
imp 830 1265
imp 1266 89
imp 1267 846
imp 1178 1268
all 1269
all 1270
imp 1271 89
imp 1260 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
imp 632 1277
imp 1245 1278
imp 381 1279
imp 632 704
imp 432 1281
all 1282
= 169 716
imp 1284 89
all 1285
imp 1286 89
* 1 716
+ 1288 17
= 5 1289
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
imp 1287 1294
imp 1295 89
= 533 914
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
imp 911 1301
imp 1302 89
= 112 914
imp 1304 89
all 1305
imp 1306 89
imp 1307 89
imp 911 1308
imp 1309 89
imp 1303 1310
imp 824 1311
all 1312
all 1313
imp 1314 89
imp 1296 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 700 1320
imp 1283 1321
imp 696 1322
all 1323
spec 862 1 942
spec 861 5 1325
spec 1324 112 1326
spec 1280 17 1327
mp 598 1328 942
mp 1238 1329 942
= 968 17
imp 1331 89
all 1332
imp 1333 89
= 113 967
imp 1335 89
all 1336
imp 1337 89
+ 477 127
= 128 1339
imp 1340 89
all 1341
imp 1342 89
+ 1339 1
= 1344 5
imp 1345 89
all 1346
imp 1347 89
imp 1348 872
imp 1343 1349
= 1038 17
imp 1351 89
all 1352
imp 1353 89
imp 108 1042
imp 1354 1355
all 1356
spec 125 17 942
spec 1357 953 1358
spec 1350 5 1359
+ 17 225
= 1361 953
spec 1336 225 942
+ 1 112
= 113 1364
spec 15 17 942
spec 1365 225 1366
mp 1362 1363 1367
intro 1368
mp 1338 1360 1369
mp 1334 1370 942
mp 117 1330 1371
+ 1159 1
s 477
* 1374 5
s 1375
= 1373 1376
imp 1377 89
all 1378
imp 1379 89
* 1 1376
+ 1381 533
= 17 1382
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
imp 1380 1387
imp 1388 89
= 169 1009
imp 1390 89
all 1391
imp 1392 89
* 168 1076
s 1394
= 7 1395
imp 1396 89
all 1397
imp 1398 89
* 1 1395
+ 1400 5
= 1102 1401
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
imp 1399 1406
imp 1407 89
imp 1408 292
imp 1393 1409
all 1410
all 1411
imp 1412 89
imp 1389 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
spec 1419 1 942
imp 1018 1226
imp 1002 1423
all 1424
all 1425
imp 1426 89
imp 1206 1427
imp 1428 89
spec 1186 17 942
mp 1206 942 942
= 357 912
imp 1432 89
all 1433
imp 1434 89
* 246 533
s 1436
= 7 1437
imp 1438 89
all 1439
imp 1440 89
* 1 1437
+ 1442 5
= 225 1443
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
imp 1441 1448
imp 1449 89
= 127 1443
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
imp 1441 1455
imp 1456 89
imp 1450 1457
imp 1435 1458
= 225 914
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
imp 911 1464
imp 1465 89
imp 1303 1466
imp 1393 1467
all 1468
spec 1469 5 942
spec 1459 1 1470
mp 1002 1471 942
* 246 1009
s 1473
= 7 1474
imp 1475 89
all 1476
imp 1477 89
* 1 1474
+ 1479 5
= 1076 1480
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
imp 1478 1485
imp 1486 89
imp 1487 1450
imp 1435 1488
imp 1408 1303
imp 1393 1490
all 1491
spec 1492 5 942
spec 1489 1 1493
mp 1002 1494 942
mp 1018 1495 942
mp 1219 1472 1496
intro 1497
intro 1498
gen 1499
gen 1500
mp 1426 1431 1501
intro 1502
mp 1429 1430 1503
intro 1504
mp 1188 1422 1505
intro 1506
intro 1507
mp 1230 942 942
intro 1509
intro 1510
mp 1232 942 1511
intro 1512
dne 1513
mp 1230 1508 1514
intro 1515
intro 1431
intro 1517
mp 1232 942 1518
intro 1519
dne 1520
mp 1206 1516 1521
intro 1522
mp 1233 1523 942
mp 1421 942 1524
intro 1525
gen 1526
mp 1235 1372 1527
intro 1528
dne 1529
mp 1191 942 1530
intro 1531
gen 1532
mp 1037 1157 1533
intro 1534
dne 1535
intro 1536
mp 958 942 942
intro 1538
intro 1539
mp 960 942 1540
intro 1541
dne 1542
mp 958 1537 1543
intro 1544
mp 952 942 942
intro 1546
intro 1547
mp 960 942 1548
intro 1549
dne 1550
mp 952 1545 1551
intro 1552
mp 961 942 942
intro 1554
intro 1555
mp 963 942 1556
intro 1557
dne 1558
mp 961 1553 1559
intro 1560
mp 432 942 942
intro 1562
intro 1563
mp 963 942 1564
intro 1565
dne 1566
mp 432 1561 1567
intro 1568
mp 964 1569 942
mp 1031 942 1570
intro 1571
gen 1572
mp 966 983 1573
intro 1574
dne 1575
gen 1576
gen 1577
gen 1578
gen 1579
mp 938 949 1580
intro 1581
= 169 127
imp 1583 89
all 1584
imp 1585 89
imp 921 1226
imp 1586 1587
all 1588
all 1589
imp 1590 89
all 1591
imp 1592 89
imp 632 1593
all 1594
= 25 17
imp 1596 89
all 1597
imp 1598 89
spec 1594 5 942
spec 92 5 942
mp 1599 1600 1601
intro 1602
= 169 223
imp 1604 89
all 1605
imp 1606 89
imp 1607 1587
all 1608
all 1609
imp 1610 89
all 1611
imp 1612 89
imp 755 1613
imp 1594 1614
all 1615
= 2 17
imp 1617 89
all 1618
imp 1619 89
= 169 0
imp 1621 89
all 1622
imp 1623 89
imp 1624 888
all 1625
all 1626
imp 1627 89
all 1628
imp 1629 89
imp 1620 1630
ind 1594
= 533 1212
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
imp 1210 1637
imp 1638 89
= 0 285
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 283 1644
imp 1645 89
imp 1639 1646
imp 1624 1647
all 1648
all 1649
spec 1628 0 942
= 169 17
imp 1652 89
all 1653
imp 1654 89
spec 181 5 942
= 357 5
imp 1657 89
all 1658
imp 1659 89
imp 97 1660
imp 361 1661
= 224 17
imp 1663 89
all 1664
imp 1665 89
= 224 5
imp 1667 89
all 1668
imp 1669 89
imp 108 1670
imp 1666 1671
all 1672
spec 125 6 942
spec 1673 0 1674
spec 1662 5 1675
mp 1624 1676 942
spec 97 5 942
mp 1620 1677 1678
mp 1655 1656 1679
intro 1680
dne 1681
intro 1682
intro 1683
gen 1684
gen 1685
mp 1650 1651 1686
intro 1687
intro 1688
mp 1631 1632 1689
mp 632 942 942
= 169 226
imp 1692 89
all 1693
imp 1694 89
imp 1018 846
imp 1695 1696
all 1697
all 1698
imp 1699 89
all 1700
imp 1701 89
= 477 1443
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
imp 1441 1707
imp 1708 89
imp 1709 89
all 1710
imp 921 89
all 1712
imp 1713 89
= 1009 285
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
imp 283 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
all 1724
spec 672 225 942
spec 1725 127 1726
spec 1714 5 1727
= 169 1159
imp 1729 89
all 1730
imp 1731 89
imp 1085 1310
imp 1732 1733
all 1734
all 1735
imp 1736 89
all 1737
imp 1738 89
* 223 225
s 1740
= 169 1741
imp 1742 89
all 1743
imp 1744 89
* 1 1741
+ 1746 17
= 5 1747
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
imp 1745 1752
imp 1753 89
imp 1466 1310
imp 905 1755
all 1756
all 1757
imp 1758 89
imp 1754 1759
imp 1760 89
imp 1761 89
all 1762
= 341 225
imp 1764 89
all 1765
imp 1766 89
= 59 533
imp 1768 89
all 1769
imp 1770 89
imp 1046 1771
imp 432 1772
all 1773
* 226 533
s 1775
= 169 1776
imp 1777 89
all 1778
imp 1779 89
* 1 1776
+ 1781 17
= 5 1782
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
imp 1780 1787
imp 1788 89
= 533 1011
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
imp 1008 1794
imp 1795 89
= 112 1011
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
imp 1008 1801
imp 1802 89
imp 1796 1803
imp 1002 1804
all 1805
all 1806
imp 1807 89
imp 1789 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1046 1813
imp 1774 1814
imp 1767 1815
= 341 533
imp 1817 89
all 1818
imp 1819 89
= 59 477
imp 1821 89
all 1822
imp 1823 89
imp 632 1824
imp 432 1825
all 1826
* 246 477
s 1828
= 169 1829
imp 1830 89
all 1831
imp 1832 89
* 1 1829
+ 1834 17
= 5 1835
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
imp 1833 1840
imp 1841 89
= 477 1078
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 1075 1847
imp 1848 89
= 112 1078
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
imp 1075 1854
imp 1855 89
imp 1849 1856
imp 824 1857
all 1858
all 1859
imp 1860 89
imp 1842 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1242 1866
imp 1827 1867
imp 1820 1868
all 1869
= 912 832
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
imp 830 1875
imp 1876 89
imp 1877 846
imp 824 1878
all 1879
all 1880
imp 1881 89
imp 820 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
imp 632 1887
imp 813 1888
imp 381 1889
all 1890
all 1891
spec 862 5 942
spec 1892 112 1893
spec 1870 17 1894
spec 1816 1 1895
mp 696 1896 942
= 8 477
imp 1898 89
all 1899
imp 1900 89
imp 1901 1771
imp 432 1902
spec 1903 1 942
mp 432 1904 942
= 128 533
imp 1906 89
all 1907
imp 1908 89
= 25 225
imp 1910 89
all 1911
imp 1912 89
imp 1042 108
imp 1913 1914
spec 125 1 942
spec 124 112 1916
spec 1915 225 1917
mp 700 1918 942
mp 1909 1919 942
mp 1242 1905 1920
intro 1921
intro 1922
gen 1923
mp 707 1897 1924
= 1065 127
imp 1926 89
all 1927
imp 1928 89
= 25 912
imp 1930 89
all 1931
imp 1932 89
imp 1101 108
imp 1933 1934
spec 124 533 1916
spec 1935 112 1936
* 223 477
s 1938
= 7 1939
imp 1940 89
all 1941
imp 1942 89
* 1 1939
+ 1944 5
= 912 1945
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
imp 1943 1950
imp 1951 89
= 8 912
imp 1953 89
all 1954
imp 1955 89
imp 1952 1956
= 8 1009
imp 1958 89
all 1959
imp 1960 89
imp 1018 1961
all 1962
= 1076 285
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
imp 283 1968
imp 1969 89
= 8 1076
imp 1971 89
all 1972
imp 1973 89
imp 1970 1974
all 1975
all 1976
spec 867 533 942
spec 1977 225 1978
spec 1963 17 1979
spec 1957 1 1980
mp 1709 1981 942
mp 1901 1937 1982
mp 1929 1983 942
mp 700 1925 1984
= 169 1374
imp 1986 89
all 1987
imp 1988 89
imp 1408 1803
imp 1989 1990
all 1991
all 1992
imp 1993 89
all 1994
imp 1995 89
spec 1994 1 942
= 5 225
imp 1998 89
* 246 912
s 2000
= 7 2001
imp 2002 89
all 2003
imp 2004 89
* 1 2001
+ 2006 5
= 533 2007
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
imp 2005 2012
imp 2013 89
= 127 2007
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
imp 2005 2019
imp 2020 89
imp 2014 2021
imp 481 2022
= 225 1078
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
imp 1075 2028
imp 2029 89
imp 1849 2030
imp 1178 2031
all 2032
spec 2033 5 942
spec 2023 1 2034
mp 905 2035 942
* 246 1076
s 2037
= 7 2038
imp 2039 89
all 2040
imp 2041 89
* 1 2038
+ 2043 5
= 1102 2044
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
imp 2042 2049
imp 2050 89
imp 2051 2014
imp 481 2052
* 168 1102
s 2054
= 7 2055
imp 2056 89
all 2057
imp 2058 89
v n12
* 1 2055
+ 2061 5
= 2060 2062
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
imp 2059 2067
imp 2068 89
imp 2069 1849
imp 1178 2070
all 2071
spec 2072 5 942
spec 2053 1 2073
mp 905 2074 942
mp 1085 2075 942
mp 1466 2036 2076
intro 2077
= 25 533
imp 2079 89
all 2080
imp 2081 89
= 17 1
imp 2083 89
imp 2084 1660
imp 121 2085
spec 210 5 942
spec 2086 225 2087
= 357 6
imp 2089 89
all 2090
imp 2091 89
imp 2092 121
spec 620 5 942
spec 2093 225 2094
mp 1732 2095 942
mp 2082 2088 2096
mp 1999 2097 942
mp 905 2078 2098
mp 1310 942 2099
intro 2100
* 6 912
s 2102
= 169 2103
imp 2104 89
all 2105
imp 2106 89
* 1 2103
+ 2108 17
= 127 2109
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
imp 2107 2114
imp 2115 89
= 1 17
refl 5
law 2118
subst 2117 5 225 942 2119
* 1159 1009
s 2121
= 7 2122
imp 2123 89
all 2124
imp 2125 89
* 1 2122
+ 2127 5
= 1076 2128
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
imp 2126 2133
imp 2134 89
* 1374 912
s 2136
= 7 2137
imp 2138 89
all 2139
imp 2140 89
* 1 2137
+ 2142 5
= 127 2143
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
imp 2141 2148
imp 2149 89
= 224 2122
imp 2151 89
all 2152
imp 2153 89
+ 2127 127
= 1076 2155
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 2154 2160
imp 2161 89
* 1374 1076
s 2163
= 1158 2164
imp 2165 89
all 2166
imp 2167 89
* 1 2164
+ 2169 225
= 1102 2170
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
imp 2168 2175
imp 2176 89
= 7 2164
imp 2178 89
all 2179
imp 2180 89
+ 2169 5
= 1102 2182
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
imp 2181 2187
imp 2188 89
= 127 1
imp 2189 2190
imp 2177 2191
s 912
* 2193 1102
s 2194
= 169 2195
imp 2196 89
all 2197
imp 2198 89
* 1 2195
+ 2200 17
= 2060 2201
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
imp 2199 2206
imp 2207 89
= 7 2195
imp 2209 89
all 2210
imp 2211 89
+ 2200 5
= 2060 2213
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
imp 2212 2218
imp 2219 89
imp 2220 104
imp 2208 2221
all 2222
* 246 2060
s 2224
= 169 2225
imp 2226 89
all 2227
imp 2228 89
v n13
* 1 2225
+ 2231 17
= 2230 2232
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
imp 2229 2237
imp 2238 89
= 7 2225
imp 2240 89
all 2241
imp 2242 89
+ 2231 5
= 2230 2244
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
imp 2243 2249
imp 2250 89
imp 2251 104
imp 2239 2252
all 2253
all 2254
v n14
= 2256 314
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
imp 312 2261
imp 2262 89
= 2256 326
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
imp 325 2268
imp 2269 89
imp 2270 104
imp 2263 2271
all 2272
all 2273
all 2274
spec 339 1009 942
spec 2275 912 2276
spec 2255 225 2277
spec 2223 112 2278
spec 2192 1 2279
mp 2162 2280 942
mp 2135 2281 942
subst 2150 112 1 2282 942
intro 2283
* 6 1076
s 2285
= 169 2286
imp 2287 89
all 2288
imp 2289 89
* 1 2286
+ 2291 17
= 1102 2292
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
imp 2290 2297
imp 2298 89
= 1 533
refl 225
law 2301
subst 2300 225 5 2120 2302
subst 2299 5 225 2303 942
mp 2135 2284 2304
subst 2116 225 5 2120 2305
mp 1310 942 2306
intro 2307
mp 1999 2101 2308
intro 2309
dne 2310
intro 2311
intro 2312
gen 2313
gen 2314
mp 1736 1997 2315
intro 2316
intro 2317
mp 1758 942 942
intro 2319
intro 2320
mp 1760 942 2321
intro 2322
dne 2323
mp 1758 2318 2324
intro 2325
mp 1754 942 942
intro 2327
intro 2328
mp 1760 942 2329
intro 2330
dne 2331
mp 1754 2326 2332
intro 2333
mp 1761 2334 942
mp 1996 942 2335
intro 2336
gen 2337
mp 1763 1985 2338
intro 2339
dne 2340
mp 1739 942 2341
intro 2342
gen 2343
mp 1711 1728 2344
intro 2345
dne 2346
mp 1702 942 2347
intro 2348
gen 2349
mp 1592 1691 2350
intro 2351
dne 2352
intro 2353
= 25 168
imp 2355 89
all 2356
imp 2357 89
imp 186 108
imp 2358 2359
spec 124 193 1916
spec 2360 17 2361
spec 102 1 942
mp 102 2362 2363
mp 755 2364 942
mp 632 2354 2365
intro 2366
intro 2367
gen 2368
mp 1616 1690 2369
mp 1595 1603 2370
intro 2371
intro 2372
intro 2373
gen 2374
gen 2375
gen 2376
gen 2377
mp 901 1582 2378
intro 2379
mp 289 942 942
intro 2381
intro 2382
mp 291 942 2383
intro 2384
dne 2385
+ 5 284
= 2387 127
spec 1911 284 942
* 5 308
+ 17 2390
= 2391 1
= 1 225
refl 127
law 2394
subst 2393 127 285 942 2395
= 25 42
spec 15 5 942
spec 2397 284 2398
subst 2392 285 127 2396 2399
mp 2388 2389 2400
intro 2401
mp 1913 942 2402
intro 2403
gen 2404
mp 288 2386 2405
intro 2406
dne 2407
intro 2408
gen 2409
gen 2410
gen 2411
gen 2412
mp 868 2380 2413
intro 2414
= 7 127
imp 2416 89
all 2417
imp 2418 89
* 6 225
s 2420
* 2421 1
* 1741 17
s 2423
= 2422 2424
imp 2425 89
all 2426
imp 2427 89
imp 2419 2428
all 2429
imp 2430 89
all 2431
imp 204 704
imp 432 2433
all 2434
* 6 533
s 2436
* 2437 1
* 1437 17
s 2439
= 2438 2440
imp 2441 89
all 2442
imp 2443 89
imp 755 2444
all 2445
imp 2446 89
all 2447
imp 2448 89
imp 2435 2449
imp 696 2450
spec 772 17 942
spec 2451 5 2452
mp 381 2453 942
mp 813 2454 942
= 357 1741
imp 2456 89
all 2457
imp 2458 89
+ 1746 112
= 5 2460
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
imp 2459 2465
imp 2466 89
imp 921 1310
imp 905 2468
all 2469
all 2470
imp 2471 89
imp 2467 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
* 308 5
s 2478
* 307 225
+ 2480 17
* 2479 2481
+ 225 2482
= 2483 314
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
imp 312 2488
imp 2489 89
* 1776 112
s 2491
* 1775 477
+ 2493 127
* 2492 2494
+ 477 2495
= 2496 832
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
imp 830 2501
imp 2502 89
imp 839 2503
imp 824 2504
all 2505
all 2506
imp 2507 89
imp 2490 2508
imp 2509 89
s 293
* 278 127
+ 2512 5
* 2511 2513
+ 127 2514
spec 2475 2515 942
= 25 307
imp 2517 89
all 2518
imp 2519 89
imp 121 2092
spec 175 5 942
spec 2521 278 2522
= 128 307
imp 2524 89
all 2525
imp 2526 89
= 25 127
imp 2528 89
all 2529
imp 2530 89
= 113 225
imp 2532 89
all 2533
imp 2534 89
imp 1042 121
imp 2535 2536
= 128 17
imp 2538 89
all 2539
imp 2540 89
imp 108 872
imp 2541 2542
all 2543
spec 125 5 942
spec 2544 112 2545
spec 2537 278 2546
mp 2531 2547 942
* 51 127
+ 2549 1
= 2550 307
imp 2551 89
all 2552
imp 2553 89
= 128 2549
imp 2555 89
all 2556
imp 2557 89
* 51 225
= 1038 2559
imp 2560 89
all 2561
imp 2562 89
+ 2559 1
= 2564 5
imp 2565 89
all 2566
imp 2567 89
imp 2568 1042
imp 2563 2569
= 1050 17
imp 2571 89
all 2572
imp 2573 89
imp 108 1054
imp 2574 2575
all 2576
* 51 112
spec 125 112 942
spec 2577 2578 2579
spec 2570 278 2580
= 112 2578
imp 2190 1042
spec 110 112 942
spec 2583 2578 2584
= 1 2549
spec 56 112 942
refl 2578
law 2588
subst 2586 2578 112 2587 2589
mp 2582 2585 2590
mp 2558 2581 2591
= 128 127
imp 2593 89
all 2594
imp 2595 89
= 341 246
imp 2597 89
all 2598
imp 2599 89
= 341 223
imp 2601 89
all 2602
imp 2603 89
= 2564 231
imp 2605 89
all 2606
imp 2607 89
imp 1042 2608
imp 2604 2609
= 341 226
imp 2611 89
all 2612
imp 2613 89
* 51 17
+ 2615 1
= 2616 984
imp 2617 89
all 2618
imp 2619 89
imp 108 2620
imp 2614 2621
all 2622
= 2616 148
imp 2624 89
all 2625
imp 2626 89
imp 108 2627
imp 381 2628
all 2629
all 2630
spec 157 51 942
spec 2631 168 2632
spec 2623 112 2633
spec 2610 112 2634
spec 593 17 942
mp 2600 2635 2636
spec 92 112 942
mp 2596 2637 2638
mp 2554 2592 2639
mp 2527 2548 2640
mp 2520 2523 2641
mp 312 942 2642
* 1 2513
+ 2644 127
* 2645 279
+ 2646 5
= 2515 2647
spec 2485 2645 942
s 787
* 2650 2481
+ 225 2651
* 1 2481
+ 2653 225
* 2654 308
+ 2655 17
= 2652 2656
* 1741 1
s 2658
* 1740 533
+ 2660 5
* 2659 2661
+ 533 2662
* 1 2661
+ 2664 533
* 2665 1741
+ 2666 5
= 2663 2667
all 2668
* 1776 1
s 2670
* 1775 17
+ 2672 5
* 2671 2673
+ 17 2674
* 1 2673
+ 2676 17
* 2677 1776
+ 2678 5
= 2675 2679
all 2680
all 2681
spec 785 278 942
spec 2682 127 2683
spec 2669 5 2684
spec 2657 1 2685
mp 2648 2649 2686
intro 2687
mp 2487 2643 2688
intro 2689
mp 2490 942 2690
* 826 1
= 2692 2495
imp 2693 89
all 2694
imp 2695 89
= 912 1835
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
imp 1833 2701
imp 2702 89
* 1829 1
= 2704 5
imp 2705 89
all 2706
imp 2707 89
+ 912 5
= 2709 1835
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 1833 2714
imp 2715 89
imp 2708 2716
imp 2703 2717
+ 2660 112
* 2424 2719
* 223 912
s 2721
= 169 2722
imp 2723 89
all 2724
imp 2725 89
* 1 2722
+ 2727 17
= 1009 2728
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
imp 2726 2733
imp 2734 89
* 2722 1
= 2736 5
imp 2737 89
all 2738
imp 2739 89
+ 1009 5
= 2741 2728
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
imp 2726 2746
imp 2747 89
imp 2740 2748
imp 2735 2749
all 2750
= 169 1474
imp 2752 89
all 2753
imp 2754 89
+ 1479 17
= 1076 2756
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
imp 2755 2761
imp 2762 89
* 1474 1
= 2764 5
imp 2765 89
all 2766
imp 2767 89
+ 1076 5
= 2769 2756
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
imp 2755 2774
imp 2775 89
imp 2768 2776
imp 2763 2777
all 2778
all 2779
= 1102 314
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
imp 312 2785
imp 2786 89
+ 1102 5
= 2788 314
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
imp 312 2793
imp 2794 89
imp 791 2795
imp 2787 2796
all 2797
all 2798
all 2799
spec 805 533 942
spec 2800 225 2801
spec 2780 5 2802
spec 2751 1 2803
spec 2718 2720 2804
mp 839 2805 942
= 2692 2492
imp 2807 89
all 2808
imp 2809 89
* 1159 477
s 2811
* 2812 127
s 2813
= 2704 2814
imp 2815 89
all 2816
imp 2817 89
* 2814 5
= 2704 2819
imp 2820 89
all 2821
imp 2822 89
imp 2818 2823
= 2736 17
imp 2825 89
all 2826
imp 2827 89
= 2736 69
imp 2829 89
all 2830
imp 2831 89
imp 2828 2832
all 2833
spec 617 2421 942
spec 2834 2424 2835
spec 2824 2719 2836
= 7 533
imp 2838 89
all 2839
imp 2840 89
* 6 477
s 2842
* 2843 1
= 2844 2814
imp 2845 89
all 2846
imp 2847 89
imp 2841 2848
spec 2849 5 942
mp 824 2850 942
mp 2810 2837 2851
mp 2696 2806 2852
intro 2853
intro 2854
gen 2855
gen 2856
mp 2507 2691 2857
intro 2858
mp 2510 2516 2859
intro 2860
mp 2477 942 2861
intro 2862
gen 2863
mp 2432 2455 2864
intro 2865
dne 2866
intro 2867
intro 2868
intro 2869
gen 2870
gen 2871
gen 2872
gen 2873
mp 863 2415 2874
intro 2875
mp 312 942 942
intro 2877
intro 2878
mp 320 942 2879
intro 2880
dne 2881
mp 312 942 2882
mp 318 942 942
intro 2884
intro 2885
mp 320 942 2886
intro 2887
dne 2888
+ 533 17
= 2890 2460
imp 2891 89
all 2892
imp 2893 89
= 2658 17
imp 2895 89
all 2896
+ 477 112
+ 1781 127
= 2898 2899
imp 2900 89
all 2901
imp 2902 89
* 8 1741
+ 2904 112
= 2890 2905
spec 2901 8 942
* 18 1776
+ 2908 127
= 1364 2909
* 5 1741
+ 2911 112
= 1 477
refl 533
law 2914
subst 2913 533 2912 942 2915
* 17 1776
+ 2917 127
+ 2918 1
= 2919 2909
= 1 112
* 1776 5
= 1 2922
refl 2658
law 2924
subst 2923 2658 17 942 2925
refl 17
law 2927
subst 2921 17 2658 2926 2928
+ 2918 2922
= 2930 1
* 127 225
* 1 2932
* 1 225
* 5 2932
* 5 225
+ 2936 112
+ 2935 2937
+ 5 2938
+ 2934 2939
+ 2933 2940
+ 1 2941
= 1 2909
= 2909 1
+ 2935 2936
+ 5 2945
+ 2934 2946
+ 2933 2947
+ 1 2948
+ 2949 112
* 225 533
* 5 2951
* 5 533
* 17 2951
* 17 533
+ 2954 2955
+ 17 2956
+ 2953 2957
+ 2952 2958
+ 5 2959
+ 2960 127
= 2961 1
+ 2948 112
+ 1 2963
+ 2959 127
+ 5 2965
= 2966 8
= 2965 1
+ 2947 112
+ 2933 2969
+ 2958 127
+ 2952 2971
+ 2952 1
= 2972 2973
= 2971 1
+ 2946 112
+ 2934 2976
+ 2957 127
+ 2953 2978
+ 2953 1
= 2979 2980
= 2978 1
+ 2945 112
+ 5 2983
+ 2956 127
+ 17 2985
= 2986 25
+ 2956 1
+ 2955 1
+ 2954 2989
= 2988 2990
* 533 477
* 112 2992
+ 2993 5
+ 2994 1
+ 2993 8
= 2995 2996
all 2997
spec 23 2935 942
spec 2998 2936 2999
spec 2991 112 3000
refl 2984
law 3002
subst 2987 2983 2938 3001 3003
+ 2957 1
+ 17 2988
= 3005 3006
+ 112 8
= 159 3008
all 3009
spec 23 5 942
spec 3010 2945 3011
spec 3007 112 3012
subst 2982 2984 2939 3004 3013
refl 2977
law 3015
subst 2981 2976 2939 3014 3016
+ 2958 1
+ 2953 3005
= 3018 3019
* 17 477
+ 3021 5
+ 3022 1
+ 3021 8
= 3023 3024
all 3025
spec 23 2934 942
spec 3026 2946 3027
spec 3020 112 3028
subst 2975 2977 2940 3017 3029
refl 2970
law 3031
subst 2974 2969 2940 3030 3032
+ 2959 1
+ 2952 3018
= 3034 3035
* 17 2992
+ 3037 5
+ 3038 1
+ 3037 8
= 3039 3040
all 3041
spec 23 2933 942
spec 3042 2947 3043
spec 3036 112 3044
subst 2968 2970 2941 3033 3045
refl 2964
law 3047
subst 2967 2963 2941 3046 3048
+ 2960 1
+ 5 3034
= 3050 3051
spec 23 1 942
spec 22 2948 3053
spec 3052 112 3054
subst 2962 2964 2942 3049 3055
+ 1 127
= 2909 3057
= 2908 1
+ 2932 225
+ 51 3060
* 13 3061
+ 2951 533
+ 51 3063
* 390 3064
= 3065 1
+ 2933 2934
+ 1 3067
+ 3068 2946
+ 2952 2953
+ 5 3070
+ 3071 2957
= 3072 1
+ 3067 2946
+ 1 3074
+ 3070 2957
+ 5 3076
= 3077 8
+ 3070 1
+ 2952 2980
= 3079 3080
spec 3042 2934 3043
spec 3081 2946 3082
refl 3075
law 3084
subst 3078 3074 2948 3083 3085
+ 3071 1
+ 5 3079
= 3087 3088
spec 22 3067 3053
spec 3089 2946 3090
subst 3073 3075 2949 3086 3091
* 1 3061
* 5 3061
+ 3093 3094
* 5 3064
* 17 3064
+ 3096 3097
= 3098 1
+ 3068 3094
+ 3071 3097
= 3101 3087
= 3097 1
* 5 51
* 5 3060
+ 3104 3105
* 17 51
* 17 3063
+ 3107 3108
= 3109 1
+ 5 3105
+ 17 3108
= 3112 25
+ 2951 1
* 17 3114
+ 2954 70
= 3115 3116
* 112 8
+ 148 382
= 3118 3119
all 3120
spec 74 5 942
spec 3121 2932 3122
spec 3117 225 3123
refl 3111
law 3125
subst 3113 3105 2945 3124 3126
+ 1 3108
= 3109 3128
spec 53 5 942
refl 3106
law 3131
subst 3129 3104 5 3130 3132
subst 3110 3111 2946 3127 3133
* 17 341
+ 3107 70
= 3135 3136
spec 3121 51 3122
spec 3137 3060 3138
subst 3103 3106 2946 3134 3139
refl 3100
law 3141
subst 3102 3094 2946 3140 3142
+ 1 3097
= 3098 3144
= 3096 1
* 1 3060
+ 52 3147
* 5 3063
+ 3104 3149
= 3150 1
+ 1 3147
+ 5 3149
= 3153 8
* 5 3114
+ 2952 59
= 3155 3156
spec 74 1 942
spec 73 2932 3158
spec 3157 225 3159
refl 3152
law 3161
subst 3154 3147 3067 3160 3162
+ 1 3149
= 3150 3164
spec 53 1 942
refl 3148
law 3167
subst 3165 52 1 3166 3168
subst 3151 3152 3068 3163 3169
* 5 341
+ 3104 59
= 3171 3172
spec 73 51 3158
spec 3173 3060 3174
subst 3146 3148 3068 3170 3175
refl 3095
law 3177
subst 3145 3093 3068 3176 3178
subst 3099 3100 3069 3143 3179
* 390 1
+ 59 70
= 3181 3182
spec 80 1 942
spec 79 5 3184
spec 3183 3061 3185
subst 3066 3095 3069 3180 3186
subst 3066 3069 2949 3092 3187
* 13 1741
* 390 1776
= 3190 3181
= 1776 1
+ 3060 51
+ 3063 51
= 3194 1
+ 51 225
+ 2932 3196
+ 2951 341
+ 51 3114
= 3198 3199
+ 2992 8
+ 2992 1
+ 5 3202
= 3201 3203
all 3204
spec 34 2932 942
spec 3205 51 3206
spec 3200 225 3207
+ 225 51
+ 2932 3209
+ 533 51
+ 2951 3211
= 3212 3114
+ 1 533
= 1050 3214
spec 15 225 942
spec 3215 51 3216
refl 3210
law 3218
subst 3213 3209 3196 3217 3219
+ 3063 1
+ 2951 1050
= 3221 3222
+ 2992 5
+ 3224 1
= 3225 3201
all 3226
spec 23 2932 942
spec 3227 225 3228
spec 3223 51 3229
subst 3195 3210 3197 3220 3230
subst 3195 3197 3061 3208 3231
s 3060
= 1 3194
+ 3060 0
s 3235
+ 3063 0
s 3237
= 3238 193
add0 3060
law 3240
refl 3236
law 3242
subst 3239 3235 3060 3241 3243
addS 3060 0
law 3245
subst 3195 3236 3233 3244 3246
refl 3193
law 3248
subst 3234 3193 3233 3247 3249
= 1776 193
= 1775 1
+ 51 127
* 3253 225
* 3196 533
= 3255 1
+ 225 2932
spec 3215 2932 3216
+ 2559 2932
* 51 533
+ 3260 2951
+ 1 2951
= 3261 3262
spec 56 225 942
refl 3259
law 3265
subst 3263 2559 225 3264 3266
* 3196 1
* 225 1
+ 55 3269
= 3268 3270
+ 51 5
* 3272 1
+ 55 59
= 3273 3274
all 3275
spec 80 51 942
spec 3276 127 3277
spec 3271 225 3278
subst 3256 3259 3257 3267 3279
subst 3256 3257 3060 3258 3280
* 1 533
= 1775 3282
= 226 1
+ 127 51
+ 1 225
= 1038 3286
spec 15 127 942
spec 3287 51 3288
= 1 3209
= 3209 1
+ 127 0
s 3292
+ 225 0
s 3294
= 3295 193
add0 127
law 3297
refl 3293
law 3299
subst 3296 3292 127 3298 3300
addS 127 0
law 3302
subst 3291 3293 223 3301 3303
refl 3285
law 3305
subst 3290 3285 223 3304 3306
subst 3284 3285 3253 3289 3307
refl 1740
law 3309
subst 3283 223 3253 3308 3310
subst 3252 3254 3060 3281 3311
refl 1741
law 3313
subst 3251 1740 3060 3312 3314
subst 3192 3233 3193 3250 3315
subst 3192 3193 3061 3232 3316
refl 3189
law 3318
subst 3191 1741 3061 3317 3319
= 2908 1781
spec 2397 1 2398
refl 2904
law 3323
subst 3321 8 13 3322 3324
subst 3059 3189 3062 3320 3325
subst 3059 3062 2949 3188 3326
refl 2905
law 3328
subst 3058 2904 2949 3327 3329
subst 2944 2950 2942 3056 3330
subst 2943 2905 2942 3331 3329
+ 2939 3068
+ 2955 127
+ 2954 3334
+ 17 3335
+ 3336 3071
= 3337 1
+ 2934 2938
+ 2933 3339
+ 1 3340
+ 5 3341
+ 2953 3335
+ 2952 3343
+ 5 3344
+ 17 3345
= 3346 1
+ 5 3340
+ 1 3348
+ 17 3344
+ 5 3350
= 3351 8
= 3350 1
+ 5 3339
+ 2933 3354
+ 17 3343
+ 2952 3356
= 3357 2973
+ 17 2980
+ 2953 25
= 3359 3360
+ 5 113
= 3008 3362
all 3363
spec 34 5 942
spec 3364 2934 3365
spec 3361 2938 3366
refl 3355
law 3368
subst 3358 3354 2940 3367 3369
+ 17 2973
+ 2952 25
= 3371 3372
spec 3364 2933 3365
spec 3373 3339 3374
subst 3353 3355 2941 3370 3375
refl 3349
law 3377
subst 3352 3348 2941 3376 3378
spec 3364 1 3365
spec 32 3340 3380
subst 3347 3349 2942 3379 3381
+ 2938 3068
+ 5 3383
+ 3335 3071
+ 17 3385
= 3386 25
= 3385 1
+ 2934 2937
+ 2933 3389
+ 1 3390
+ 2935 3391
+ 2953 3334
+ 2952 3393
+ 5 3394
+ 2954 3395
= 3396 1
+ 2935 3390
+ 1 3398
+ 2954 3394
+ 5 3400
= 3401 8
= 3400 1
+ 2935 3389
+ 2933 3404
+ 2954 3393
+ 2952 3406
= 3407 2973
+ 2954 2980
+ 2954 1
+ 2953 3410
= 3409 3411
+ 2993 1
+ 5 3413
= 2996 3414
all 3415
spec 34 2935 942
spec 3416 2934 3417
spec 3412 2937 3418
refl 3405
law 3420
subst 3408 3404 3339 3419 3421
+ 2954 2973
+ 2952 3410
= 3423 3424
spec 3416 2933 3417
spec 3425 3389 3426
subst 3403 3405 3340 3422 3427
refl 3399
law 3429
subst 3402 3398 3340 3428 3430
+ 2954 8
+ 5 3410
= 3432 3433
spec 3416 1 3417
spec 3434 3390 3435
subst 3397 3399 3341 3431 3436
+ 2937 3068
+ 2935 3438
+ 3334 3071
+ 2954 3440
= 3441 3410
= 3440 1
+ 2934 112
+ 2933 3444
+ 1 3445
+ 2936 3446
+ 2953 127
+ 2952 3448
+ 5 3449
+ 2955 3450
= 3451 1
+ 2936 3445
+ 1 3453
+ 2955 3449
+ 5 3455
= 3456 8
= 3455 1
+ 2936 3444
+ 2933 3459
+ 2955 3448
+ 2952 3461
= 3462 2973
+ 2955 2980
+ 2953 2989
= 3464 3465
* 112 477
+ 3467 8
+ 3467 1
+ 5 3469
= 3468 3470
all 3471
spec 34 2936 942
spec 3472 2934 3473
spec 3466 112 3474
refl 3460
law 3476
subst 3463 3459 3389 3475 3477
+ 2955 2973
+ 2952 2989
= 3479 3480
spec 3472 2933 3473
spec 3481 3444 3482
subst 3458 3460 3390 3478 3483
refl 3454
law 3485
subst 3457 3453 3390 3484 3486
+ 2955 8
+ 5 2989
= 3488 3489
spec 3472 1 3473
spec 3490 3445 3491
subst 3452 3454 3391 3487 3492
+ 112 3068
+ 2936 3494
+ 127 3071
+ 2955 3496
= 3497 2989
= 3496 1
+ 112 3067
+ 1 3500
+ 127 3070
+ 5 3502
= 3503 8
= 3502 1
+ 112 2934
+ 2933 3506
+ 127 2953
+ 2952 3508
= 3509 2973
= 128 3057
spec 15 112 942
spec 3511 2934 3512
refl 3507
law 3514
subst 3510 3506 3444 3513 3515
+ 127 2973
+ 2952 128
= 3517 3518
+ 225 8
+ 5 1038
= 3520 3521
all 3522
spec 34 112 942
spec 3523 2933 3524
spec 3519 2934 3525
subst 3505 3507 3445 3516 3526
refl 3501
law 3528
subst 3504 3500 3445 3527 3529
+ 127 8
+ 5 128
= 3531 3532
spec 3523 1 3524
spec 3533 3067 3534
subst 3499 3501 3446 3530 3535
refl 3495
law 3537
subst 3498 3494 3446 3536 3538
+ 3334 1
+ 2955 128
= 3540 3541
+ 3467 5
+ 3543 1
= 3544 3468
all 3545
spec 23 2936 942
spec 3546 112 3547
spec 3542 3068 3548
subst 3443 3495 3447 3539 3549
subst 3443 3447 3391 3493 3550
refl 3439
law 3552
subst 3442 3438 3391 3551 3553
+ 3335 1
+ 2954 3540
= 3555 3556
spec 2998 2937 2999
spec 3557 3068 3558
subst 3388 3439 3392 3554 3559
subst 3388 3392 3341 3437 3560
refl 3384
law 3562
subst 3387 3383 3341 3561 3563
+ 3336 1
+ 17 3555
= 3565 3566
spec 3010 2938 3011
spec 3567 3068 3568
subst 3338 3384 3342 3564 3569
subst 3338 3342 2942 3382 3570
+ 2939 2658
+ 3336 2922
= 3573 3565
= 2922 1
* 3061 1
* 3064 5
= 3577 1
* 3060 1
+ 55 3579
* 3063 5
+ 342 3581
= 3582 1
+ 1 3579
+ 5 3581
= 3585 8
= 3581 1
* 2932 1
+ 3588 3269
* 2951 5
* 533 5
+ 3590 3591
= 3592 1
+ 2933 3269
+ 2952 3591
= 3595 2973
* 533 1
= 3597 3282
spec 66 225 942
spec 3598 1 3599
refl 3594
law 3601
subst 3596 3269 2934 3600 3602
+ 1 3591
= 3592 3604
= 3590 1
* 127 2934
* 225 2953
= 3608 1
* 1 127
* 3610 225
* 2936 1
* 5 3269
= 3612 3613
spec 86 1 942
spec 85 127 3615
spec 3614 225 3616
* 127 1
* 3618 225
* 225 5
* 3620 533
= 3621 3282
= 3269 2934
spec 66 127 942
spec 3623 1 3624
refl 3619
law 3626
subst 3622 3618 3610 3625 3627
= 1 3621
* 3620 1
* 225 59
= 3630 3631
* 3591 1
* 533 59
= 3633 3634
all 3635
spec 86 127 942
spec 3636 1 3637
spec 3632 225 3638
subst 3629 3619 3607 3639 3627
subst 3609 3619 3611 3628 3640
subst 3609 3611 2933 3617 3641
* 127 3269
* 225 3591
= 3644 3269
refl 3643
law 3646
subst 3645 3269 2934 3600 3647
* 2951 1
* 225 3597
= 3649 3650
spec 3636 225 3637
spec 3651 1 3652
subst 3606 3643 3607 3648 3653
subst 3606 3607 2933 3642 3654
refl 3589
law 3656
subst 3605 3588 2933 3655 3657
subst 3593 3594 3067 3603 3658
* 3063 1
+ 3649 3597
= 3660 3661
* 3224 1
* 2992 1
+ 3664 59
= 3663 3665
all 3666
spec 80 2932 942
spec 3667 225 3668
spec 3662 1 3669
subst 3587 3589 3067 3659 3670
refl 3584
law 3672
subst 3586 3579 3067 3671 3673
+ 1 3581
= 3582 3675
spec 56 1 942
refl 3580
law 3678
subst 3676 55 1 3677 3679
subst 3583 3584 3068 3674 3680
* 3064 1
+ 55 3660
= 3682 3683
spec 3276 3060 3277
spec 3684 1 3685
subst 3578 3580 3068 3681 3686
= 2922 64
subst 3688 1741 3061 3317 2925
subst 3575 3576 3068 3687 3689
refl 3572
law 3691
subst 3574 2658 3068 3690 3692
+ 1 2922
= 2930 3694
= 2918 1
= 2918 3057
= 2917 1
= 2917 70
refl 2911
law 3700
subst 3699 1741 3061 3317 3701
subst 3698 3094 2946 3140 3702
refl 2912
law 3704
subst 3697 2911 2946 3703 3705
subst 3696 2976 2939 3014 3706
+ 2912 2658
refl 3708
law 3709
subst 3695 2912 2939 3707 3710
subst 2931 3572 3333 3693 3711
subst 2931 3333 2942 3571 3712
subst 2931 2942 2905 3332 3713
subst 2920 2658 17 2929 3714
subst 2910 2912 533 2916 3715
mp 2906 2907 3716
intro 3717
mp 2903 942 3718
intro 3719
gen 3720
mp 2897 942 3721
intro 3722
dne 3723
mp 2894 942 3724
intro 3725
gen 3726
mp 317 2889 3727
intro 3728
dne 3729
mp 796 2883 3730
intro 3731
intro 3732
intro 3733
gen 3734
gen 3735
gen 3736
gen 3737
gen 3738
mp 806 2876 3739
intro 3740
* 127 112
+ 3742 17
* 501 3743
+ 112 3744
= 3745 1
* 5 112
* 1 3747
* 17 112
* 1 3749
* 112 112
* 17 3751
* 1 3752
+ 17 3749
+ 5 3754
+ 3753 3755
+ 3750 3756
+ 3748 3757
+ 64 3758
* 5 3743
+ 3760 112
* 3761 223
+ 3762 17
= 1 3763
= 3763 1
+ 3753 3754
+ 3750 3766
+ 3748 3767
+ 64 3768
+ 3769 5
* 5 17
* 17 127
* 5 3772
* 112 127
* 5 3774
* 127 127
* 112 3776
* 5 3777
+ 112 3774
+ 3778 3779
+ 3775 3780
+ 3773 3781
+ 3771 3782
+ 3783 17
= 3784 1
+ 3768 5
+ 64 3786
+ 3782 17
+ 3771 3788
+ 3771 1
= 3789 3790
= 3788 1
+ 3767 5
+ 3748 3793
+ 3781 17
+ 3773 3795
+ 3773 1
= 3796 3797
= 3795 1
+ 3766 5
+ 3750 3800
+ 3780 17
+ 3775 3802
+ 3775 1
= 3803 3804
= 3802 1
+ 3754 5
+ 3753 3807
+ 3779 17
+ 3778 3809
+ 3778 1
= 3810 3811
= 3809 1
+ 5 3749
+ 17 3814
+ 112 25
+ 17 113
= 3816 3817
all 3533
spec 34 17 942
spec 3819 5 3820
spec 3818 3749 3821
+ 3749 5
+ 17 3823
+ 3774 17
+ 112 3825
= 3826 113
+ 3774 1
+ 1 3774
= 3828 3829
spec 15 3749 942
spec 3830 5 3831
refl 3824
law 3833
subst 3827 3823 3814 3832 3834
+ 3779 1
+ 112 3828
= 3836 3837
+ 1145 1
= 3839 3531
all 3840
spec 23 17 942
spec 3841 3749 3842
spec 3838 5 3843
subst 3813 3824 3815 3835 3844
subst 3813 3815 3755 3822 3845
refl 3808
law 3847
subst 3812 3807 3755 3846 3848
+ 3780 1
+ 3778 3836
= 3850 3851
* 225 225
* 127 3853
* 17 3854
+ 3855 5
+ 3856 1
+ 3855 8
= 3857 3858
all 3859
spec 23 3753 942
spec 3860 3754 3861
spec 3852 5 3862
subst 3806 3808 3756 3849 3863
refl 3801
law 3865
subst 3805 3800 3756 3864 3866
+ 3781 1
+ 3775 3850
= 3868 3869
* 17 2932
+ 3871 5
+ 3872 1
+ 3871 8
= 3873 3874
all 3875
spec 23 3750 942
spec 3876 3766 3877
spec 3870 5 3878
subst 3799 3801 3757 3867 3879
refl 3794
law 3881
subst 3798 3793 3757 3880 3882
+ 3782 1
+ 3773 3868
= 3884 3885
* 112 225
* 17 3887
+ 3888 5
+ 3889 1
+ 3888 8
= 3890 3891
all 3892
spec 23 3748 942
spec 3893 3767 3894
spec 3886 5 3895
subst 3792 3794 3758 3883 3896
refl 3787
law 3898
subst 3791 3786 3758 3897 3899
+ 3783 1
+ 3771 3884
= 3901 3902
+ 3823 1
+ 3749 8
= 3904 3905
all 3906
spec 23 64 942
spec 3907 3768 3908
spec 3903 5 3909
subst 3785 3787 3759 3900 3910
= 3763 42
= 3762 1
+ 3750 17
+ 64 3914
+ 51 112
* 3915 3916
+ 3775 112
+ 3771 3918
* 3919 3253
= 3920 1
+ 64 3748
+ 3922 3767
+ 3771 3773
+ 3924 1
+ 3771 3797
= 3925 3926
spec 3907 3748 3908
spec 3927 3767 3928
* 64 3916
* 3914 3916
+ 3930 3931
* 3771 3253
* 3918 3253
+ 3933 3934
= 3935 1
+ 3922 3931
+ 3924 3934
= 3938 3925
= 3934 1
+ 3750 3753
+ 3941 3754
+ 3775 3778
+ 3943 1
+ 3775 3811
= 3944 3945
spec 3876 3753 3877
spec 3946 3754 3947
* 3750 3916
* 17 3916
+ 3949 3950
* 3775 3253
* 112 3253
+ 3952 3953
= 3954 1
+ 3941 3950
+ 3943 3953
= 3957 3944
= 3953 1
+ 3107 3749
* 112 51
+ 3961 3774
= 3962 3829
spec 53 17 942
refl 3960
law 3965
subst 3963 3107 17 3964 3966
* 112 341
+ 3961 382
= 3968 3969
* 127 8
* 127 5
+ 3972 3618
= 3971 3973
all 3974
spec 74 17 942
spec 3975 51 3976
spec 3970 112 3977
subst 3959 3960 3754 3967 3978
refl 3956
law 3980
subst 3958 3950 3754 3979 3981
+ 1 3953
= 3954 3983
= 3952 1
* 3750 51
* 3750 112
+ 3986 3987
* 3775 51
* 3775 127
+ 3989 3990
= 3991 1
+ 3750 3987
+ 3775 3990
= 3994 3804
= 3990 1
* 3749 112
* 1 3997
* 3774 127
* 5 3999
= 4000 59
* 3774 1
* 112 3618
= 4002 4003
* 3972 1
* 127 59
= 4005 4006
all 4007
spec 86 17 942
spec 4008 112 4009
spec 4004 112 4010
refl 3998
law 4012
subst 4001 3997 3752 4011 4013
* 3775 1
* 5 4002
= 4015 4016
spec 85 3749 3615
spec 4017 112 4018
subst 3996 3998 3753 4014 4019
refl 3993
law 4021
subst 3995 3987 3753 4020 4022
+ 1 3990
= 3991 4024
spec 53 3750 942
refl 3988
law 4027
subst 4025 3986 3750 4026 4028
subst 3992 3993 3941 4023 4029
* 3775 341
+ 3989 4015
= 4031 4032
* 3871 8
* 3871 5
* 3871 1
+ 4035 4036
= 4034 4037
all 4038
spec 74 3750 942
spec 4039 51 4040
spec 4033 112 4041
subst 3985 3988 3941 4030 4042
refl 3951
law 4044
subst 3984 3949 3941 4043 4045
subst 3955 3956 3942 3982 4046
* 3918 1
+ 4015 382
= 4048 4049
* 3872 1
+ 4036 59
= 4051 4052
all 4053
spec 80 3750 942
spec 4054 17 4055
spec 4050 3916 4056
subst 3940 3951 3942 4047 4057
subst 3940 3942 3767 3948 4058
refl 3937
law 4060
subst 3939 3931 3767 4059 4061
+ 1 3934
= 3935 4063
= 3933 1
* 64 51
* 64 112
+ 4066 4067
* 3771 51
* 3771 127
+ 4069 4070
= 4071 1
+ 64 4067
+ 3771 4070
= 4074 3790
* 3771 1
* 5 70
= 4076 4077
spec 85 5 3615
spec 4078 112 4079
refl 4073
law 4081
subst 4075 4067 3748 4080 4082
+ 1 4070
= 4071 4084
spec 53 64 942
refl 4068
law 4087
subst 4085 4066 64 4086 4088
subst 4072 4073 3922 4083 4089
* 3771 341
+ 4069 4076
= 4091 4092
* 3749 8
* 3749 5
* 3749 1
+ 4095 4096
= 4094 4097
all 4098
spec 74 64 942
spec 4099 51 4100
spec 4093 112 4101
subst 4065 4068 3922 4090 4102
refl 3932
law 4104
subst 4064 3930 3922 4103 4105
subst 3936 3937 3923 4062 4106
* 3919 1
+ 4076 4048
= 4108 4109
* 3823 1
+ 4096 59
= 4111 4112
all 4113
spec 80 64 942
spec 4114 3914 4115
spec 4110 3916 4116
subst 3921 3932 3923 4107 4117
subst 3921 3923 3769 3929 4118
* 3915 246
* 3919 223
= 4121 4108
= 223 1
+ 112 51
spec 3511 51 3512
= 1 3285
= 3285 1
+ 112 0
s 4128
= 3293 193
add0 112
law 4131
refl 4129
law 4133
subst 4130 4128 112 4132 4134
addS 112 0
law 4136
subst 4127 4129 246 4135 4137
refl 4124
law 4139
subst 4126 4124 246 4138 4140
subst 4123 4124 3916 4125 4141
refl 4120
law 4143
subst 4122 246 3916 4142 4144
* 1 223
= 3762 4146
= 3761 1
+ 64 3750
+ 4149 17
+ 3771 3775
+ 4151 1
+ 3771 3804
= 4152 4153
spec 3907 3750 3908
spec 4154 17 4155
= 3761 1364
= 3760 1
* 1 3814
* 5 25
+ 3771 59
= 4160 4161
spec 73 5 3158
spec 4162 3749 4163
= 3760 59
= 3743 1
= 3743 42
= 3618 3610
spec 66 112 942
spec 4168 17 4169
refl 775
law 4171
subst 4167 685 3749 4170 4172
subst 4166 3823 3814 3832 4173
refl 778
law 4175
subst 4165 775 3814 4174 4176
subst 4158 4159 4149 4164 4177
refl 779
law 4179
subst 4157 778 4149 4178 4180
subst 4148 4150 3915 4156 4181
refl 780
law 4183
subst 4147 779 3915 4182 4184
subst 3913 4120 3917 4145 4185
subst 3913 3917 3769 4119 4186
refl 781
law 4188
subst 3912 780 3769 4187 4189
subst 3765 3770 3759 3911 4190
subst 3764 781 3759 4191 4189
+ 3753 3814
+ 3750 4193
+ 3748 4194
+ 64 4195
+ 17 4196
+ 17 3774
+ 3778 4198
+ 3775 4199
+ 3773 4200
+ 3771 4201
+ 112 4202
= 4203 1
+ 17 4195
+ 64 4205
+ 112 4201
+ 3771 4207
= 4208 3790
= 4207 1
+ 17 4194
+ 3748 4211
+ 112 4200
+ 3773 4213
= 4214 3797
= 4213 1
+ 17 4193
+ 3750 4217
+ 112 4199
+ 3775 4219
= 4220 3804
= 4219 1
+ 3753 3815
+ 112 4198
+ 3778 4224
= 4225 3811
refl 4223
law 4227
subst 4226 3815 3755 3822 4228
+ 112 3811
+ 3778 113
= 4230 4231
spec 3819 3753 3820
spec 4232 3814 4233
subst 4222 4223 3756 4229 4234
refl 4218
law 4236
subst 4221 4217 3756 4235 4237
+ 112 3804
+ 3775 113
= 4239 4240
spec 3819 3750 3820
spec 4241 4193 4242
subst 4216 4218 3757 4238 4243
refl 4212
law 4245
subst 4215 4211 3757 4244 4246
+ 112 3797
+ 3773 113
= 4248 4249
spec 3819 3748 3820
spec 4250 4194 4251
subst 4210 4212 3758 4247 4252
refl 4206
law 4254
subst 4209 4205 3758 4253 4255
+ 112 3790
+ 3771 113
= 4257 4258
spec 3819 64 3820
spec 4259 4195 4260
subst 4204 4206 3759 4256 4261
= 3745 113
= 3744 1
* 1 112
+ 1 4265
+ 51 4266
* 4267 3814
* 5 127
+ 5 4269
+ 51 4270
* 4271 4198
= 4272 1
+ 3748 3941
+ 64 4274
+ 3814 4275
+ 3773 3943
+ 3771 4277
+ 4198 4278
= 4279 1
+ 3753 3749
+ 3750 4281
+ 3748 4282
+ 64 4283
+ 5 4284
+ 3778 3774
+ 3775 4286
+ 3773 4287
+ 3771 4288
+ 17 4289
= 4290 1
+ 5 4283
+ 64 4292
+ 17 4288
+ 3771 4294
= 4295 3790
= 4294 1
+ 5 4282
+ 3748 4298
+ 17 4287
+ 3773 4300
= 4301 3797
= 4300 1
+ 5 4281
+ 3750 4304
+ 17 4286
+ 3775 4306
= 4307 3804
+ 17 3811
+ 3778 25
= 4309 4310
spec 3364 3753 3365
spec 4311 3749 4312
refl 4305
law 4314
subst 4308 4304 4193 4313 4315
+ 17 3804
+ 3775 25
= 4317 4318
spec 3364 3750 3365
spec 4319 4281 4320
subst 4303 4305 4194 4316 4321
refl 4299
law 4323
subst 4302 4298 4194 4322 4324
+ 17 3797
+ 3773 25
= 4326 4327
spec 3364 3748 3365
spec 4328 4282 4329
subst 4297 4299 4195 4325 4330
refl 4293
law 4332
subst 4296 4292 4195 4331 4333
+ 17 3790
+ 3771 25
= 4335 4336
spec 3364 64 3365
spec 4337 4283 4338
subst 4291 4293 4196 4334 4339
+ 3749 4275
+ 5 4341
+ 3774 4278
+ 17 4343
= 4344 25
= 4343 1
+ 3749 4274
+ 64 4347
+ 3774 4277
+ 3771 4349
= 4350 3790
= 4349 1
+ 3749 3941
+ 3748 4353
+ 3774 3943
+ 3773 4355
= 4356 3797
= 4355 1
+ 3749 3753
+ 3750 4359
+ 3774 3778
+ 3775 4361
= 4362 3804
spec 3830 3753 3831
refl 4360
law 4365
subst 4363 4359 4281 4364 4366
+ 3774 3804
+ 3775 3828
= 4368 4369
+ 2932 8
+ 2932 1
+ 5 4372
= 4371 4373
all 4374
spec 34 3749 942
spec 4375 3750 4376
spec 4370 3753 4377
subst 4358 4360 4282 4367 4378
refl 4354
law 4380
subst 4357 4353 4282 4379 4381
+ 3774 3797
+ 3773 3828
= 4383 4384
spec 4375 3748 4376
spec 4385 3941 4386
subst 4352 4354 4283 4382 4387
refl 4348
law 4389
subst 4351 4347 4283 4388 4390
+ 3774 3790
+ 3771 3828
= 4392 4393
spec 4375 64 4376
spec 4394 4274 4395
subst 4346 4348 4284 4391 4396
refl 4342
law 4398
subst 4345 4341 4284 4397 4399
+ 4198 1
+ 17 3828
= 4401 4402
spec 3010 3749 3011
spec 4403 4275 4404
subst 4280 4342 4285 4400 4405
subst 4280 4285 4196 4340 4406
* 51 3814
* 4266 3814
+ 4408 4409
* 51 4198
* 4270 4198
+ 4411 4412
= 4413 1
+ 3814 4409
+ 4198 4412
= 4416 4401
= 4412 1
+ 3748 3753
+ 4149 4419
+ 3773 3778
+ 4151 4421
= 4422 1
+ 3750 4419
+ 64 4424
+ 3775 4421
+ 3771 4426
= 4427 3790
+ 3775 3797
+ 3773 3804
= 4429 4430
+ 3871 1
+ 5 4432
= 3874 4433
all 4434
spec 34 3750 942
spec 4435 3748 4436
spec 4431 3753 4437
refl 4425
law 4439
subst 4428 4424 4274 4438 4440
spec 4154 4419 4155
subst 4423 4425 4275 4441 4442
* 4265 3814
+ 4159 4444
* 5 4198
* 4269 4198
+ 4446 4447
= 4448 1
+ 4149 4444
+ 4151 4447
= 4451 4152
= 4447 1
* 4265 5
* 4265 3749
+ 4454 4455
* 4269 17
* 4269 3774
+ 4457 4458
= 4459 1
+ 3748 4455
+ 3773 4458
= 4462 3797
= 4458 1
* 112 3749
* 1 4465
* 127 3774
* 5 4467
= 4468 59
= 4467 1
* 685 112
* 3742 127
= 4472 3610
refl 4471
law 4474
subst 4473 685 3749 4170 4475
= 1 4472
* 3742 1
* 127 382
= 4478 4479
all 3632
spec 86 112 942
spec 4481 17 4482
spec 4480 112 4483
subst 4477 4471 4465 4484 4475
subst 4470 4471 3997 4476 4485
subst 4470 3997 3752 4011 4486
refl 4466
law 4488
subst 4469 4465 3752 4487 4489
* 4269 1
* 5 3618
= 4491 4492
spec 85 112 3615
spec 4493 3749 4494
subst 4464 4466 3753 4490 4495
refl 4461
law 4497
subst 4463 4455 3753 4496 4498
+ 1 4458
= 4459 4500
= 4457 1
* 1 148
* 5 146
= 4504 59
spec 4168 5 4169
refl 4503
law 4507
subst 4505 148 3747 4506 4508
spec 4493 5 4494
subst 4502 4503 3748 4509 4510
refl 4456
law 4512
subst 4501 4454 3748 4511 4513
subst 4460 4461 4419 4499 4514
* 4269 25
+ 4457 4491
= 4516 4517
* 17 225
* 4519 8
* 4519 5
* 4519 1
+ 4521 4522
= 4520 4523
all 4524
spec 74 4265 942
spec 4525 5 4526
spec 4518 3749 4527
subst 4453 4456 4419 4515 4528
refl 4450
law 4530
subst 4452 4444 4419 4529 4531
+ 1 4447
= 4448 4533
refl 4445
law 4535
subst 4534 4159 4149 4164 4536
subst 4449 4450 4420 4532 4537
* 4270 1
+ 59 4491
= 4539 4540
spec 79 4265 3184
spec 4541 3814 4542
subst 4418 4445 4420 4538 4543
subst 4418 4420 4275 4443 4544
refl 4415
law 4546
subst 4417 4409 4275 4545 4547
+ 1 4412
= 4413 4549
= 4411 1
* 51 3749
+ 342 4552
* 51 3774
+ 2615 4554
= 4555 1
+ 5 4552
+ 17 4554
= 4558 25
spec 56 3749 942
refl 4557
law 4561
subst 4559 4552 3749 4560 4562
+ 1 4554
= 4555 4564
spec 56 5 942
refl 4553
law 4567
subst 4565 342 5 4566 4568
subst 4556 4557 3814 4563 4569
* 51 25
+ 2615 55
= 4571 4572
* 51 8
+ 342 55
= 4574 4575
all 4576
spec 74 51 942
spec 4577 5 4578
spec 4573 3749 4579
subst 4551 4553 3814 4570 4580
refl 4410
law 4582
subst 4550 4408 3814 4581 4583
subst 4414 4415 4276 4548 4584
* 4271 1
+ 55 4539
= 4586 4587
spec 3276 4266 3277
spec 4588 3814 4589
subst 4273 4410 4276 4585 4590
subst 4273 4276 4196 4407 4591
* 4267 775
* 4271 3743
= 4594 4586
refl 4593
law 4596
subst 4595 775 3814 4174 4597
* 1 3743
= 3744 4599
= 501 1
+ 4266 51
+ 4270 51
= 4603 1
+ 51 4265
+ 1 4605
+ 5 341
+ 51 8
= 4607 4608
spec 34 1 942
spec 33 51 4610
spec 4609 4265 4611
+ 4265 51
+ 1 4613
+ 4269 51
+ 5 4615
= 4616 8
+ 4269 1
+ 1 4269
= 4618 4619
spec 15 4265 942
spec 4620 51 4621
refl 4614
law 4623
subst 4617 4613 4605 4622 4624
+ 4270 1
+ 5 4618
= 4626 4627
spec 22 4265 3053
spec 4628 51 4629
subst 4604 4614 4606 4625 4630
subst 4604 4606 4267 4612 4631
s 4266
= 1 4603
+ 4266 0
s 4635
+ 4270 0
s 4637
= 4638 193
add0 4266
law 4640
refl 4636
law 4642
subst 4639 4635 4266 4641 4643
addS 4266 0
law 4645
subst 4604 4636 4633 4644 4646
refl 4602
law 4648
subst 4634 4602 4633 4647 4649
= 501 193
= 231 1
* 3916 1
* 3253 5
= 4654 1
+ 55 382
+ 342 3972
= 4657 1
+ 1 382
+ 5 3972
= 4660 8
spec 4168 1 4169
refl 4659
law 4663
subst 4661 382 4265 4662 4664
+ 1 3972
= 4657 4666
refl 4656
law 4668
subst 4667 55 1 3677 4669
subst 4658 4659 4266 4665 4670
* 3253 1
+ 55 3618
= 4672 4673
spec 3276 112 3277
spec 4674 1 4675
subst 4655 4656 4266 4671 4676
= 231 64
refl 251
law 4679
subst 4678 246 3916 4142 4680
subst 4652 4653 4266 4677 4681
refl 774
law 4683
subst 4651 251 4266 4682 4684
subst 4601 4633 4602 4650 4685
subst 4601 4602 4267 4632 4686
refl 776
law 4688
subst 4600 774 4267 4687 4689
subst 4264 4593 4268 4598 4690
subst 4264 4268 4196 4592 4691
refl 777
law 4693
subst 4263 776 4196 4692 4694
subst 3746 4197 3759 4262 4695
subst 3746 3759 781 4192 4696
gen 4697
gen 4698
gen 4699
gen 4700
mp 786 3741 4701
intro 4702
imp 755 2428
all 4704
imp 4705 89
all 4706
imp 4707 89
imp 204 4708
all 4709
spec 4709 1 942
spec 92 1 942
mp 92 4711 4712
intro 4713
imp 263 2428
all 4715
imp 4716 89
all 4717
imp 4718 89
imp 219 4719
imp 4709 4720
all 4721
= 7 0
imp 4723 89
all 4724
imp 4725 89
imp 4726 764
all 4727
imp 4728 89
all 4729
imp 4730 89
imp 97 4731
ind 4709
* 6 112
s 4734
* 4735 1
* 279 0
s 4737
= 4736 4738
imp 4739 89
all 4740
imp 4741 89
imp 4726 4742
all 4743
spec 4729 0 942
spec 181 1 942
imp 97 186
imp 1624 4747
= 357 17
imp 4749 89
all 4750
imp 4751 89
imp 108 1660
imp 4752 4753
all 4754
spec 125 193 942
spec 4755 0 4756
spec 4748 1 4757
mp 4726 4758 942
spec 97 1 942
mp 97 4759 4760
mp 180 4746 4761
intro 4762
dne 4763
intro 4764
gen 4765
mp 4744 4745 4766
intro 4767
intro 4768
mp 4732 4733 4769
spec 2360 5 2361
mp 102 4771 2363
mp 219 4772 942
mp 204 942 4773
= 7 223
imp 4775 89
all 4776
imp 4777 89
* 1776 17
s 4779
= 2438 4780
imp 4781 89
all 4782
imp 4783 89
imp 4778 4784
all 4785
imp 4786 89
all 4787
imp 4788 89
* 716 5
= 4790 2659
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
all 4795
= 169 112
imp 4797 89
all 4798
imp 4799 89
= 113 112
imp 4801 89
all 4802
imp 4803 89
* 826 5
= 4805 2671
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 2419 4812
imp 2596 4813
imp 1774 4814
imp 1767 4815
imp 1242 1824
imp 432 4817
all 4818
* 907 5
s 2704
= 4820 4821
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
imp 219 4828
imp 1913 4829
imp 4819 4830
imp 1820 4831
all 4832
= 341 477
imp 4834 89
all 4835
imp 4836 89
= 59 912
imp 4838 89
all 4839
imp 4840 89
imp 700 4841
imp 432 4842
all 4843
* 1004 5
* 2001 1
s 4846
= 4845 4847
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 219 4854
imp 711 4855
imp 4844 4856
imp 4837 4857
all 4858
all 4859
spec 732 112 942
spec 4860 17 4861
spec 4833 17 4862
spec 4816 5 4863
mp 696 4864 942
mp 707 4865 942
spec 92 17 942
mp 4804 4866 4867
mp 4800 4868 942
= 7 226
imp 4870 89
all 4871
imp 4872 89
* 2812 17
s 4874
= 2844 4875
imp 4876 89
all 4877
imp 4878 89
imp 4873 4879
all 4880
imp 4881 89
all 4882
imp 4883 89
= 7 1159
imp 4885 89
all 4886
imp 4887 89
* 2103 1
* 2137 17
s 4890
= 4889 4891
imp 4892 89
all 4893
imp 4894 89
imp 4888 4895
all 4896
imp 4897 89
all 4898
imp 4899 89
* 127 4875
+ 4901 17
* 2812 4902
s 4903
= 2844 4904
imp 4905 89
all 4906
imp 4907 89
imp 4873 4908
all 4909
* 17 2659
+ 4911 1
spec 4898 4912 942
* 1004 1
= 4914 5
imp 4915 89
all 4916
imp 4917 89
s 2922
* 2492 4919
* 112 4919
+ 4921 5
* 1776 4922
s 4923
= 1 4904
* 2812 1
s 4926
* 127 4927
+ 4928 1
* 2812 4929
s 4930
* 2814 4927
= 4931 4932
* 2137 1
s 4934
* 5 4935
+ 4936 1
* 2137 4937
s 4938
* 2137 5
s 4940
* 4941 4935
= 4939 4942
all 4943
spec 743 1776 942
spec 4944 112 4945
spec 4933 5 4946
refl 4924
law 4948
subst 4925 4924 4920 4947 4949
= 1 127
imp 4951 89
* 2814 4875
= 2844 4953
imp 4954 89
all 4955
imp 4956 89
* 2137 225
s 4958
= 4914 4959
imp 4960 89
all 4961
imp 4962 89
* 4959 5
= 4914 4964
imp 4965 89
all 4966
imp 4967 89
imp 4963 4968
= 2764 17
imp 4970 89
all 4971
imp 4972 89
= 2764 69
imp 4974 89
all 4975
imp 4976 89
imp 4973 4977
all 4978
* 193 533
s 4980
spec 617 4981 942
spec 4979 2492 4982
spec 4969 4919 4983
= 7 225
imp 4985 89
all 4986
imp 4987 89
= 4889 4959
imp 4989 89
all 4990
imp 4991 89
imp 2841 4992
spec 4993 1 942
spec 210 1 942
spec 209 127 4995
spec 620 1 942
spec 619 127 4997
mp 4873 4998 942
mp 1046 4996 4999
mp 4952 5000 942
mp 4988 4994 5001
mp 2848 4984 5002
mp 4957 942 5003
intro 5004
* 2137 112
s 5006
* 4959 5007
= 4889 5008
imp 5009 89
all 5010
imp 5011 89
refl 1
law 5013
subst 394 1 127 942 5014
* 1159 912
s 5016
* 5017 1
= 5018 5
imp 5019 89
all 5020
imp 5021 89
* 4919 2492
= 1 4953
* 2814 1
* 1 2814
= 5025 5026
spec 66 2492 942
spec 5027 4919 5028
refl 4920
law 5030
subst 5024 4920 5023 5029 5031
* 226 477
s 5033
* 5034 1
= 5035 4875
imp 5036 89
all 5037
imp 5038 89
= 5018 5007
imp 5040 89
all 5041
imp 5042 89
* 5007 5
= 5018 5044
imp 5045 89
all 5046
imp 5047 89
imp 5043 5048
* 1374 1009
s 5050
* 5051 1
= 5052 17
imp 5053 89
all 5054
imp 5055 89
= 5052 69
imp 5057 89
all 5058
imp 5059 89
imp 5056 5060
all 5061
* 223 533
s 5063
spec 617 5064 942
spec 5062 4919 5065
spec 5049 2492 5066
* 5064 17
= 5068 4919
spec 5037 17 942
mp 5069 5070 942
intro 5071
mp 5039 5067 5072
subst 5022 5023 4920 5032 5073
subst 5012 127 1 5015 5074
mp 4957 942 5075
intro 5076
mp 4952 5005 5077
intro 5078
dne 5079
subst 4918 4920 4924 4950 5080
intro 5081
gen 5082
mp 4910 4913 5083
intro 5084
mp 4900 942 5085
intro 5086
gen 5087
mp 4793 942 5088
intro 5089
dne 5090
mp 4884 942 5091
intro 5092
gen 5093
mp 4796 4869 5094
intro 5095
dne 5096
mp 4789 942 5097
intro 5098
gen 5099
mp 4707 4774 5100
intro 5101
dne 5102
intro 5103
intro 5104
gen 5105
mp 4722 4770 5106
mp 4710 4714 5107
intro 5108
intro 5109
gen 5110
gen 5111
mp 773 4703 5112
intro 5113
s 148
* 17 5115
+ 5116 5
* 112 5117
s 5118
= 5119 1
* 17 17
* 5 5121
* 1 5122
* 1 17
+ 5124 3771
+ 5123 5125
+ 51 5126
s 685
* 5128 5115
= 1 5129
= 5129 1
+ 51 3771
+ 51 5124
* 5132 5133
+ 51 3749
+ 51 3747
* 5135 5136
= 5137 1
+ 5123 3771
+ 5133 5139
* 5 3752
+ 5141 3749
+ 5136 5142
= 5143 1
+ 5124 5139
+ 51 5145
+ 3747 5142
+ 51 5147
= 5148 341
+ 5141 1
+ 3747 5150
+ 3747 1
+ 5141 5152
= 5151 5153
+ 3772 8
+ 3772 1
+ 5 5156
= 5155 5157
all 5158
spec 34 5124 942
spec 5159 5123 5160
spec 5154 3771 5161
refl 5146
law 5163
subst 5149 5145 5126 5162 5164
+ 5136 1
+ 51 5152
= 5166 5167
+ 3272 1
= 5169 4608
all 5170
spec 23 51 942
spec 5171 5124 5172
spec 5168 5139 5173
subst 5144 5146 5127 5165 5174
* 51 5133
* 3771 5133
+ 5176 5177
* 51 5136
* 3749 5136
+ 5179 5180
= 5181 1
+ 5133 5177
+ 5136 5180
= 5184 5166
= 5180 1
+ 3771 5123
+ 3749 1
+ 1 3749
= 5188 5189
spec 15 3771 942
spec 5190 5123 5191
* 3771 5124
+ 4069 5193
* 3749 51
* 3749 3747
+ 5195 5196
= 5197 1
+ 3771 5193
+ 3749 5196
= 5200 5188
= 5196 1
* 1 5121
* 5 5203
* 5 3751
* 17 5205
= 5206 1
* 64 5121
spec 4078 5121 4079
* 59 5121
* 69 3751
* 1 3751
= 5211 5212
= 70 5124
spec 66 5 942
spec 5214 1 5215
refl 5210
law 5217
subst 5213 59 64 5216 5218
= 1 5211
* 148 1
* 112 59
= 5221 5222
all 5223
spec 86 5 942
spec 5224 1 5225
spec 84 5121 5226
subst 5220 5210 5204 5227 5218
subst 5207 5210 5208 5219 5228
subst 5207 5208 5123 5209 5229
* 17 5124
* 5 5231
* 112 3747
* 17 5233
= 5234 70
= 5233 1
* 5124 17
* 3747 1
* 5 382
= 5238 5239
spec 85 17 3615
spec 5240 17 5241
* 70 17
* 148 112
= 5244 4265
= 382 4265
spec 66 17 942
spec 5246 1 5247
refl 5243
law 5249
subst 5245 70 5124 5248 5250
= 1 5244
spec 4008 1 4009
spec 5223 17 5253
subst 5252 5243 5231 5254 5250
subst 5236 5243 5237 5251 5255
subst 5236 5237 5203 5242 5256
refl 5232
law 5258
subst 5235 5231 5203 5257 5259
* 17 382
= 4096 5261
spec 5224 17 5225
spec 5262 5124 5263
subst 5202 5232 5204 5260 5264
subst 5202 5204 5123 5230 5265
refl 5199
law 5267
subst 5201 5193 5123 5266 5268
+ 1 5196
= 5197 5270
spec 53 3771 942
refl 5194
law 5273
subst 5271 4069 3771 5272 5274
subst 5198 5199 5187 5269 5275
* 3749 341
+ 5195 4096
= 5277 5278
* 3774 8
* 3774 5
+ 5281 4002
= 5280 5282
all 5283
spec 74 3771 942
spec 5284 51 5285
spec 5279 5124 5286
subst 5186 5194 5187 5276 5287
subst 5186 5187 5139 5192 5288
refl 5183
law 5290
subst 5185 5177 5139 5289 5291
+ 1 5180
= 5181 5293
= 5179 1
* 51 51
* 51 5124
+ 5296 5297
* 51 3747
+ 5296 5299
= 5300 1
+ 51 5297
+ 51 5299
= 5303 341
spec 56 5124 942
refl 5302
law 5306
subst 5304 5297 5124 5305 5307
+ 1 5299
= 5300 5309
spec 56 51 942
refl 5298
law 5312
subst 5310 5296 51 5311 5313
subst 5301 5302 5133 5308 5314
* 51 341
+ 5296 55
= 5316 5317
spec 4577 51 4578
spec 5318 5124 5319
subst 5295 5298 5133 5315 5320
refl 5178
law 5322
subst 5294 5176 5133 5321 5323
subst 5182 5183 5140 5292 5324
* 5135 1
+ 55 4096
= 5326 5327
spec 3276 3771 3277
spec 5328 5133 5329
subst 5138 5178 5140 5325 5330
subst 5138 5140 5127 5175 5331
* 5132 734
* 5135 5115
= 5334 5326
= 5115 1
+ 5124 51
+ 1 3747
= 5152 5338
spec 15 5124 942
spec 5339 51 5340
s 5124
+ 3747 51
= 1 5343
= 5343 1
+ 5124 0
s 5346
+ 3747 0
s 5348
= 5349 193
add0 5124
law 5351
refl 5347
law 5353
subst 5350 5346 5124 5352 5354
addS 5124 0
law 5356
subst 5345 5347 5342 5355 5357
refl 5337
law 5359
subst 5344 5337 5342 5358 5360
= 5115 193
refl 734
law 5363
subst 5362 70 5124 5248 5364
subst 5336 5342 5337 5361 5365
subst 5336 5337 5133 5341 5366
refl 5333
law 5368
subst 5335 734 5133 5367 5369
* 1 5115
= 5129 5371
= 5128 1
+ 3771 51
spec 5190 51 5191
s 3771
+ 3749 51
= 1 5377
= 5377 1
+ 3771 0
s 5380
+ 3749 0
s 5382
= 5383 193
add0 3771
law 5385
refl 5381
law 5387
subst 5384 5380 3771 5386 5388
addS 3771 0
law 5390
subst 5379 5381 5376 5389 5391
refl 5374
law 5393
subst 5378 5374 5376 5392 5394
= 5128 193
spec 5246 5 5247
refl 739
law 5398
subst 5396 69 3771 5397 5399
subst 5373 5376 5374 5395 5400
subst 5373 5374 5132 5375 5401
refl 740
law 5403
subst 5372 739 5132 5402 5404
subst 5131 5333 5134 5370 5405
subst 5131 5134 5127 5332 5406
subst 5130 740 5127 5407 5404
+ 5126 51
+ 3747 3749
+ 5141 5410
+ 5411 51
= 5412 1
+ 51 5125
+ 5123 5414
+ 5141 341
+ 51 5150
= 5416 5417
* 17 3777
+ 5419 8
+ 5419 1
+ 5 5421
= 5420 5422
all 5423
spec 34 5123 942
spec 5424 51 5425
spec 5418 5125 5426
+ 5125 51
+ 5123 5428
+ 5410 51
+ 5141 5430
= 5431 5150
= 5430 1
+ 5124 5132
+ 3747 341
= 5435 5167
spec 5159 51 5160
spec 5436 3771 5437
+ 5124 5374
+ 3747 5377
= 5440 5152
refl 5439
law 5442
subst 5441 5374 5132 5375 5443
+ 5410 1
+ 3747 5188
= 5445 5446
+ 3772 5
+ 5448 1
= 5449 5155
all 5450
spec 23 5124 942
spec 5451 3771 5452
spec 5447 51 5453
subst 5433 5439 5434 5444 5454
subst 5433 5434 5414 5438 5455
refl 5429
law 5457
subst 5432 5428 5414 5456 5458
+ 5411 1
+ 5141 5445
= 5460 5461
+ 5419 5
+ 5463 1
= 5464 5420
all 5465
spec 23 5123 942
spec 5466 5125 5467
spec 5462 51 5468
subst 5413 5429 5415 5459 5469
subst 5413 5415 5127 5427 5470
s 5126
= 1 5412
+ 5126 0
s 5474
+ 5411 0
s 5476
= 5477 193
add0 5126
law 5479
refl 5475
law 5481
subst 5478 5474 5126 5480 5482
addS 5126 0
law 5484
subst 5413 5475 5472 5483 5485
refl 5409
law 5487
subst 5473 5409 5472 5486 5488
= 5119 193
= 5118 1
* 1 3771
+ 5492 5
+ 1 5493
* 17 5494
* 5 3749
+ 5496 17
+ 5 5497
* 112 5498
= 5499 1
* 17 5493
+ 70 5501
* 112 5497
+ 148 5503
= 5504 1
+ 5124 5501
+ 3747 5503
= 5507 5152
= 5503 1
* 17 5492
+ 5510 69
* 112 5496
+ 5512 685
= 5513 1
+ 5123 69
+ 5141 685
= 5516 5150
refl 5515
law 5518
subst 5517 69 3771 5397 5519
+ 1 685
= 5513 5521
= 5512 1
* 17 3771
* 1 5524
* 5 4465
= 5526 59
= 4465 1
* 3771 17
spec 5262 17 5263
* 69 17
= 4471 4265
refl 5531
law 5533
subst 5532 69 3771 5397 5534
= 1 4471
* 685 1
* 112 70
= 5537 5538
spec 4008 5 4009
spec 5539 17 5540
subst 5536 5531 5524 5541 5534
subst 5528 5531 5529 5535 5542
subst 5528 5529 5122 5530 5543
refl 5525
law 5545
subst 5527 5524 5122 5544 5546
* 5124 3771
spec 5240 3771 5241
* 70 3771
* 148 3749
= 5551 3750
refl 5550
law 5553
subst 5552 70 5124 5248 5554
= 1 5551
spec 5223 3771 5253
subst 5556 5550 5510 5557 5554
subst 5523 5550 5548 5555 5558
subst 5523 5548 5525 5549 5559
subst 5523 5525 5123 5547 5560
refl 5511
law 5562
subst 5522 5510 5123 5561 5563
subst 5514 5515 5139 5520 5564
+ 5496 1
* 112 5566
+ 5512 382
= 5567 5568
spec 3975 5492 3976
spec 5569 5 5570
subst 5509 5511 5139 5565 5571
refl 5506
law 5573
subst 5508 5501 5139 5572 5574
+ 1 5503
= 5504 5576
refl 5502
law 5578
subst 5577 70 5124 5248 5579
subst 5505 5506 5145 5575 5580
spec 3975 1 3976
spec 3120 5493 5582
subst 5500 5502 5145 5581 5583
subst 5500 5145 5126 5162 5584
= 5118 382
= 5117 1
+ 5493 1
+ 5497 5
= 5589 1
+ 5492 13
+ 5496 8
+ 5 5566
= 5592 5593
* 17 3774
+ 5595 8
+ 5595 1
+ 5 5597
= 5596 5598
all 5599
spec 34 5492 942
spec 5600 1 5601
spec 5594 5 5602
+ 5492 8
+ 5496 18
= 5605 5566
refl 5604
law 5607
subst 5606 8 13 3322 5608
+ 5497 1
+ 5496 25
= 5610 5611
+ 5595 5
+ 5613 1
= 5614 5596
all 5615
spec 23 5492 942
spec 5616 5 5617
spec 5612 1 5618
subst 5590 5604 5591 5609 5619
subst 5590 5591 5494 5603 5620
= 5117 13
= 5116 1
* 5 5133
* 17 5136
= 5625 1
+ 5 5492
spec 2397 5492 2398
* 5 5124
+ 3104 5629
* 17 3747
+ 3107 5631
= 5632 1
+ 5 5629
+ 17 5631
= 5635 25
= 5631 1
* 64 17
spec 4078 17 4079
* 59 17
* 69 112
= 5641 4265
refl 5640
law 5643
subst 5642 59 64 5216 5644
= 1 5641
spec 84 17 5226
subst 5646 5640 5629 5647 5644
subst 5637 5640 5638 5645 5648
subst 5637 5638 5492 5639 5649
refl 5634
law 5651
subst 5636 5629 5492 5650 5652
+ 1 5631
= 5632 5654
refl 5630
law 5656
subst 5655 3104 5 3130 5657
subst 5633 5634 5627 5653 5658
spec 3137 5124 3138
subst 5626 5630 5627 5659 5660
subst 5626 5627 5493 5628 5661
= 5116 70
refl 735
law 5664
subst 5663 734 5133 5367 5665
subst 5623 5624 5493 5662 5666
refl 736
law 5668
subst 5622 735 5493 5667 5669
subst 5587 5588 5494 5621 5670
refl 737
law 5672
subst 5586 736 5494 5671 5673
subst 5491 5495 5126 5585 5674
refl 738
law 5676
subst 5490 737 5126 5675 5677
subst 5120 5472 5409 5489 5678
subst 5120 5409 5127 5471 5679
subst 5120 5127 740 5408 5680
gen 5681
gen 5682
gen 5683
mp 744 5114 5684
intro 5685
* 1437 5
* 5064 1
s 5688
= 5687 5689
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
all 5694
imp 5695 89
= 58 225
imp 5697 89
all 5698
spec 1773 193 942
spec 593 1 942
mp 593 5700 5701
= 113 127
imp 5703 89
all 5704
imp 5705 89
imp 872 186
imp 1586 5707
spec 4755 17 4756
spec 5708 112 5709
+ 193 5
= 5711 17
spec 753 5 942
+ 6 17
= 5714 1
+ 51 13
+ 168 5
= 1 5717
= 5717 1
+ 51 17
+ 5720 5
= 5721 1
+ 51 18
= 5723 341
refl 4608
law 5725
subst 5724 8 13 3322 5726
+ 5720 1
+ 51 25
= 5728 5729
spec 5171 5 5172
spec 5730 1 5731
subst 5722 4608 5716 5727 5732
= 5717 13
= 168 1
+ 5 51
spec 2397 51 2398
+ 17 51
= 1 5738
= 5738 1
+ 5 0
s 5741
+ 17 0
s 5743
= 5744 193
add0 5
law 5746
refl 5742
law 5748
subst 5745 5741 5 5747 5749
addS 5 0
law 5751
subst 5740 5742 6 5750 5752
refl 5736
law 5754
subst 5739 5736 6 5753 5755
subst 5735 5736 3272 5737 5756
refl 7
law 5758
subst 5734 6 3272 5757 5759
subst 5719 5169 5716 5733 5760
subst 5718 7 5716 5761 5759
+ 341 5
spec 5171 1 5172
spec 5170 5 5764
= 5714 42
= 6 1
+ 1 51
spec 15 1 942
spec 14 51 5769
= 1 5736
= 5736 1
+ 1 0
s 5773
= 5742 193
add0 1
law 5776
refl 5774
law 5778
subst 5775 5773 1 5777 5779
addS 1 0
law 5781
subst 5772 5774 193 5780 5782
refl 5768
law 5784
subst 5771 5768 193 5783 5785
subst 5767 5768 341 5770 5786
refl 5711
law 5788
subst 5766 193 341 5787 5789
subst 5715 5763 5716 5765 5790
subst 5715 5716 7 5762 5791
subst 5715 7 17 942 5792
mp 5712 5713 5793
intro 5794
mp 755 5710 5795
mp 5706 5796 942
mp 2419 5702 5797
* 1939 5
s 5035
= 5799 5800
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
* 1437 1
* 1436 1436
* 1436 5809
s 5810
= 5808 5811
imp 5812 89
all 5813
= 341 1436
imp 5815 89
all 5816
imp 5817 89
spec 683 712 942
= 341 231
imp 5820 89
all 5821
imp 5822 89
imp 432 5823
imp 2604 5824
spec 605 168 942
spec 5825 225 5826
mp 2600 5827 2636
mp 1820 5828 942
mp 5818 5819 5829
* 226 912
s 5831
* 5832 5
s 5018
= 5833 5834
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
* 223 17
* 223 1938
* 5842 5843
+ 5844 5
* 1939 5845
= 5846 5800
imp 5847 89
all 5848
imp 5849 89
* 246 1436
* 554 5851
+ 5852 1
spec 5839 5853 942
* 1437 5853
* 5064 5852
s 5856
= 5855 5857
spec 5848 5852 942
= 5846 1
* 1437 5852
+ 5861 5808
* 1939 5844
+ 5863 5799
= 5864 1
+ 5861 5811
* 1938 1938
* 1938 5867
s 5868
+ 5863 5869
= 5870 1
* 825 5852
s 5872
+ 5861 5873
* 1828 5844
s 5875
+ 5863 5876
= 5877 1
+ 1437 825
* 5879 5852
s 5880
+ 1939 1828
* 5882 5844
s 5883
* 1 5844
s 5885
= 5884 5886
= 1 5034
= 5034 1
+ 246 168
* 5890 533
s 5891
+ 223 246
* 5893 477
s 5894
= 5895 1
+ 1436 825
s 5897
= 1 5882
+ 1939 1
+ 1938 1
s 5901
= 5900 5902
spec 11 1436 942
spec 5903 825 5904
refl 5879
law 5906
subst 5899 5879 5898 5905 5907
= 5895 193
* 5893 1
+ 234 251
= 5910 5911
+ 226 5
* 5913 1
* 226 1
+ 5915 59
= 5914 5916
all 5917
spec 80 246 942
spec 5918 168 5919
spec 5912 533 5920
refl 5892
law 5922
subst 5909 5891 5897 5921 5923
subst 5896 5898 5879 5908 5924
* 1 477
s 5926
= 5034 5927
+ 246 17
s 5929
= 1 5893
addS 246 17
law 5932
refl 5890
law 5934
subst 5931 5890 5930 5933 5935
= 226 193
+ 223 112
= 1 5938
refl 5929
law 5940
subst 5939 5929 127 942 5941
refl 223
law 5943
subst 5937 127 5929 5942 5944
subst 3284 5930 5890 5936 5945
refl 5064
law 5947
subst 5928 223 5890 5946 5948
subst 5889 5892 5879 5925 5949
subst 5888 5064 5879 5950 5948
refl 5881
law 5952
subst 5887 5879 5064 5951 5953
+ 5861 5872
s 5955
+ 5863 5875
s 5957
= 5958 193
= 1 5883
* 5882 1
* 1939 1
* 1828 1
+ 5962 5963
= 5961 5964
+ 5832 5
* 5966 1
* 5832 1
+ 5968 59
= 5967 5969
all 5970
spec 80 1437 942
spec 5971 825 5972
spec 5965 5852 5973
refl 5880
law 5975
subst 5960 5880 5955 5974 5976
refl 5956
law 5978
subst 5959 5955 5880 5977 5979
addS 5861 5872
law 5981
subst 5878 5956 5881 5980 5982
subst 5878 5881 5857 5954 5983
+ 5863 193
= 5870 5985
= 1 5875
= 5875 1
* 168 554
* 533 5851
* 5989 5990
* 477 5843
* 1 5992
= 5993 5868
* 246 5842
= 1 5995
= 5995 1
* 168 5
* 246 5998
* 246 17
* 223 6000
= 6001 234
refl 5999
law 6003
subst 6002 5998 533 942 6004
+ 5496 3747
+ 3771 6006
+ 5 6007
= 1 6001
= 6001 1
+ 5 3771
* 3916 6011
* 3253 3754
= 6013 1
+ 6011 6006
+ 3754 1
+ 17 5188
= 6016 6017
spec 3010 3771 3011
spec 6018 6006 6019
* 51 6011
* 112 6011
+ 6021 6022
* 51 3754
* 127 3754
+ 6024 6025
= 6026 1
+ 6011 6022
+ 3754 6025
= 6029 6016
= 6025 1
+ 3747 5496
+ 1 3772
= 5156 6033
spec 15 3747 942
spec 6034 5496 6035
* 112 3771
+ 148 6037
* 127 3749
+ 146 6039
= 6040 1
+ 3747 6037
+ 3772 6039
= 6043 5156
= 6039 1
* 5 685
* 17 3742
= 6047 70
refl 6046
law 6049
subst 6048 685 3749 4170 6050
* 3747 17
* 3772 1
* 17 3618
= 6053 6054
spec 5224 112 5225
spec 6055 17 6056
* 148 17
* 146 112
= 6059 4265
refl 6058
law 6061
subst 6060 148 3747 4506 6062
= 1 6059
* 146 1
* 127 70
= 6065 6066
spec 4481 5 4482
spec 6067 17 6068
subst 6064 6058 6037 6069 6062
subst 6045 6058 6052 6063 6070
subst 6045 6052 6046 6057 6071
subst 6045 6046 5496 6051 6072
refl 6042
law 6074
subst 6044 6037 5496 6073 6075
+ 1 6039
= 6040 6077
refl 6038
law 6079
subst 6078 148 3747 4506 6080
subst 6041 6042 6032 6076 6081
* 127 25
+ 146 3618
= 6083 6084
* 225 8
+ 3620 3269
= 6086 6087
all 6088
spec 74 112 942
spec 6089 5 6090
spec 6085 3771 6091
subst 6031 6038 6032 6082 6092
subst 6031 6032 6006 6036 6093
refl 6028
law 6095
subst 6030 6022 6006 6094 6096
+ 1 6025
= 6026 6098
= 6024 1
* 51 3771
+ 342 6101
+ 2615 4552
= 6103 1
+ 5 6101
+ 17 4552
= 6106 25
spec 56 3771 942
refl 6105
law 6109
subst 6107 6101 3771 6108 6110
+ 1 4552
= 6103 6112
refl 6102
law 6114
subst 6113 342 5 4566 6115
subst 6104 6105 6011 6111 6116
spec 4573 3771 4579
subst 6100 6102 6011 6117 6118
refl 6023
law 6120
subst 6099 6021 6011 6119 6121
subst 6027 6028 6015 6097 6122
spec 4674 6011 4675
subst 6014 6023 6015 6123 6124
subst 6014 6015 6008 6020 6125
* 3916 5998
* 3253 6000
= 6128 4672
= 6000 1
* 5720 5
* 3916 17
= 6132 1
+ 342 69
+ 2615 685
= 6135 1
+ 5 69
+ 17 685
= 6138 25
refl 6137
law 6140
subst 6139 69 3771 5397 6141
= 6135 5521
refl 6134
law 6144
subst 6143 342 5 4566 6145
subst 6136 6137 6011 6142 6146
= 4653 4656
spec 3276 17 3277
spec 6148 5 6149
subst 6133 6134 6011 6147 6150
= 6000 5124
= 246 1
spec 1365 51 1366
= 1 4124
= 4124 1
= 4129 193
add0 17
law 6158
refl 5744
law 6160
subst 6157 5743 17 6159 6161
addS 17 0
law 6163
subst 6156 5744 168 6162 6164
refl 5738
law 6166
subst 6155 5738 168 6165 6167
subst 6153 5738 5720 6154 6168
refl 5998
law 6170
subst 6152 168 5720 6169 6171
subst 6130 6131 6011 6151 6172
refl 6127
law 6174
subst 6129 5998 6011 6173 6175
* 1 6000
= 6001 6177
subst 6178 246 3916 4142 6004
subst 6010 6127 6012 6176 6179
subst 6010 6012 6008 6126 6180
subst 6009 5999 6008 6181 6004
+ 5 3747
* 5720 6183
+ 17 3772
* 3916 6185
= 6186 1
+ 3771 5496
+ 6183 6188
+ 3749 5595
+ 6185 6190
= 6191 1
+ 3747 6188
+ 5 6193
+ 3772 6190
+ 17 6195
= 6196 25
= 6195 1
+ 3771 6032
+ 3772 5595
+ 3749 6200
= 6201 5188
refl 6199
law 6203
subst 6202 6032 6006 6036 6204
+ 3772 5188
+ 3749 5156
= 6206 6207
+ 3887 8
+ 3887 1
+ 5 6210
= 6209 6211
all 6212
spec 34 3747 942
spec 6213 3771 6214
spec 6208 5496 6215
subst 6198 6199 6007 6205 6216
refl 6194
law 6218
subst 6197 6193 6007 6217 6219
+ 6185 1
+ 17 5156
= 6221 6222
spec 3010 3747 3011
spec 6223 6188 6224
subst 6192 6194 6008 6220 6225
* 51 6183
* 17 6183
+ 6227 6228
* 51 6185
* 112 6185
+ 6230 6231
= 6232 1
+ 6183 6228
+ 6185 6231
= 6235 6221
= 6231 1
+ 69 5631
* 112 3772
+ 685 6239
= 6240 1
+ 3771 5631
+ 3749 6239
= 6243 5188
= 6239 1
* 3771 112
spec 5262 112 5263
* 685 127
= 6248 3610
refl 5641
law 6250
subst 6249 69 3771 5397 6251
= 1 6248
spec 5539 112 5540
subst 6253 5641 5631 6254 6251
subst 6245 5641 6246 6252 6255
subst 6245 6246 5496 6247 6256
refl 6242
law 6258
subst 6244 5631 5496 6257 6259
+ 1 6239
= 6240 6261
refl 6238
law 6263
subst 6262 69 3771 5397 6264
subst 6241 6242 6188 6260 6265
* 112 25
+ 685 382
= 6267 6268
spec 3975 5 3976
spec 6269 3747 6270
subst 6237 6238 6188 6266 6271
refl 6234
law 6273
subst 6236 6228 6188 6272 6274
+ 1 6231
= 6232 6276
= 6230 1
+ 342 5299
* 51 3772
+ 2615 6280
= 6281 1
+ 5 5299
+ 17 6280
= 6284 25
spec 56 3747 942
refl 6283
law 6287
subst 6285 5299 3747 6286 6288
+ 1 6280
= 6281 6290
refl 6279
law 6292
subst 6291 342 5 4566 6293
subst 6282 6283 6183 6289 6294
spec 4573 3747 4579
subst 6278 6279 6183 6295 6296
refl 6229
law 6298
subst 6277 6227 6183 6297 6299
subst 6233 6234 6189 6275 6300
spec 6148 6183 6149
subst 6187 6229 6189 6301 6302
subst 6187 6189 6008 6226 6303
* 5720 554
* 3916 5842
= 6306 4653
= 5842 1
* 3916 5
* 3253 17
= 6310 1
+ 342 148
+ 2615 146
= 6313 1
+ 5 148
+ 17 146
= 6316 25
refl 6315
law 6318
subst 6317 148 3747 4506 6319
+ 1 146
= 6313 6321
refl 6312
law 6323
subst 6322 342 5 4566 6324
subst 6314 6315 6183 6320 6325
spec 4674 5 4675
subst 6311 6312 6183 6326 6327
= 5842 5124
refl 554
law 6330
subst 6329 246 3916 4142 6331
subst 6308 6309 6183 6328 6332
refl 6305
law 6334
subst 6307 554 6183 6333 6335
* 1 5842
= 5995 6337
refl 5989
law 6339
subst 6338 168 5720 6169 6340
subst 5997 6305 6184 6336 6341
subst 5997 6184 6008 6304 6342
subst 5997 6008 5999 6182 6343
subst 5997 5999 1436 6005 6344
subst 5996 5989 1436 6345 6340
* 1938 1
= 6347 5868
= 1 5992
= 5992 1
* 533 246
* 6351 1436
* 477 223
* 6353 1938
* 1 1938
= 6354 6355
* 477 1
= 6357 5926
spec 66 533 942
spec 6358 246 6359
refl 6352
law 6361
subst 6356 6351 1436 6360 6362
= 1 6354
* 6353 1
* 477 234
= 6365 6366
* 912 5
* 6368 1
* 912 59
= 6369 6370
all 6371
spec 86 533 942
spec 6372 246 6373
spec 6367 1436 6374
subst 6364 6352 5990 6375 6362
subst 6350 6352 5809 6363 6376
refl 5990
law 6378
subst 6349 5990 5809 6377 6379
refl 5810
law 6381
subst 6348 5809 5990 6380 6382
subst 5994 1436 5989 6346 6383
* 5842 1
* 1828 6385
* 5995 6357
= 6386 6387
* 2721 59
* 912 1
* 231 6390
= 6389 6391
all 6392
* 226 17
* 6394 59
* 984 70
= 6395 6396
all 6397
all 6398
spec 691 168 942
spec 6399 533 6400
spec 6393 554 6401
spec 6388 5851 6402
subst 5988 5991 5810 6384 6403
refl 5872
law 6405
subst 5987 5872 5810 6404 6406
refl 5866
law 6408
subst 5986 5810 5872 6407 6409
subst 5871 5874 5857 5984 6410
+ 5863 1
= 5864 6412
refl 5862
law 6414
subst 6413 5808 5811 942 6415
subst 5865 5866 5857 6411 6416
+ 5844 1
* 1939 6418
+ 5863 5962
= 6419 6420
* 5832 8
+ 5833 5968
= 6422 6423
all 6424
spec 74 1437 942
spec 6425 5852 6426
spec 6421 1 6427
subst 5860 5862 5857 6417 6428
mp 5858 5859 6429
intro 6430
mp 5850 5854 6431
intro 6432
mp 5841 942 6433
intro 6434
gen 6435
mp 5814 5830 6436
intro 6437
dne 6438
mp 5807 942 6439
intro 6440
gen 6441
mp 5699 5798 6442
intro 6443
dne 6444
mp 5696 942 6445
intro 6446
gen 6447
mp 218 942 6448
intro 6449
dne 6450
intro 6451
intro 6452
intro 6453
intro 6454
gen 6455
gen 6456
gen 6457
gen 6458
mp 733 5686 6459
intro 6460
* 3742 69
= 6462 1
* 112 83
* 112 69
* 127 6465
= 6466 1
* 112 4077
* 146 148
= 1 6469
spec 6067 70 6068
refl 687
law 6472
subst 6470 687 6468 6471 6473
= 6466 3618
= 6465 1
* 17 148
= 1 6477
= 6477 1
= 6477 70
refl 4077
law 6481
subst 6480 70 5124 5248 6482
subst 6479 5629 5492 5650 6483
subst 6478 4077 5492 6484 6482
* 17 64
= 6037 1
* 1 69
= 6046 59
refl 6488
law 6490
subst 6489 69 3771 5397 6491
* 5124 5
spec 5240 5 5241
* 70 5
= 6058 5124
refl 6495
law 6497
subst 6496 70 5124 5248 6498
= 1 6058
spec 5223 5 5253
subst 6500 6495 6486 6501 6498
subst 6487 6495 6493 6499 6502
subst 6487 6493 6488 6494 6503
subst 6487 6488 5492 6492 6504
= 6465 382
refl 83
law 6507
subst 6506 59 64 5216 6508
subst 6476 6486 5492 6505 6509
subst 6476 5492 4077 6485 6510
refl 6464
law 6512
subst 6475 83 4077 6511 6513
subst 6467 6468 687 6474 6514
spec 4480 59 4483
subst 6463 6464 687 6515 6516
gen 6517
gen 6518
gen 6519
gen 6520
mp 692 6461 6521
intro 6522
spec 674 1 942
mp 432 6524 942
* 168 1
* 17 5121
s 6527
= 6526 6528
imp 6529 89
all 6530
imp 6531 89
s 59
* 6 6533
= 6534 678
spec 6530 6533 942
s 64
* 193 6537
* 1 1
* 1 6539
s 6540
= 6538 6541
subst 2117 5 193 942 2119
s 6
* 6 5
s 6545
* 6544 6546
= 6547 1
+ 6539 6540
+ 6539 6549
+ 6539 6550
+ 1 6551
+ 1 6552
+ 1 6553
+ 51 6554
+ 51 6555
* 193 193
* 193 6557
s 6558
* 6 6
* 6 6560
s 6561
= 1 6562
= 6562 1
+ 6555 51
+ 676 677
+ 676 6566
+ 676 6567
+ 5 6568
+ 5 6569
+ 5 6570
+ 51 6571
+ 6572 51
= 6573 1
+ 6554 51
+ 51 6575
+ 6571 51
+ 51 6577
= 6578 341
= 6577 1
+ 51 6553
+ 1 6581
spec 4609 6553 4611
+ 6553 51
+ 1 6584
+ 6570 51
+ 5 6586
= 6587 8
= 6586 1
+ 51 6552
+ 1 6590
spec 4609 6552 4611
+ 6552 51
+ 1 6593
+ 6569 51
+ 5 6595
= 6596 8
= 6595 1
+ 51 6551
+ 1 6599
spec 4609 6551 4611
+ 6551 51
+ 1 6602
+ 6568 51
+ 5 6604
= 6605 8
= 6604 1
+ 51 6550
+ 6539 6608
+ 676 341
+ 676 1
+ 51 6611
= 6610 6612
+ 5121 8
+ 5121 1
+ 5 6615
= 6614 6616
all 6617
spec 34 6539 942
spec 6618 51 6619
spec 6613 6550 6620
+ 6550 51
+ 6539 6622
+ 6567 51
+ 676 6624
= 6625 6611
= 6624 1
+ 51 6549
+ 6539 6628
spec 6613 6549 6620
+ 6549 51
+ 6539 6631
+ 6566 51
+ 676 6633
= 6634 6611
= 6633 1
+ 51 6540
+ 6539 6637
spec 6613 6540 6620
+ 6540 51
+ 6539 6640
+ 677 51
+ 676 6642
= 6643 6611
+ 677 1
+ 1 677
= 6645 6646
spec 15 6540 942
spec 6647 51 6648
refl 6641
law 6650
subst 6644 6640 6637 6649 6651
+ 6566 1
+ 676 6645
= 6653 6654
+ 5121 5
+ 6656 1
= 6657 6614
all 6658
spec 23 6539 942
spec 6659 6540 6660
spec 6655 51 6661
subst 6636 6641 6638 6652 6662
subst 6636 6638 6628 6639 6663
refl 6632
law 6665
subst 6635 6631 6628 6664 6666
+ 6567 1
+ 676 6653
= 6668 6669
spec 6659 6549 6660
spec 6670 51 6671
subst 6627 6632 6629 6667 6672
subst 6627 6629 6608 6630 6673
refl 6623
law 6675
subst 6626 6622 6608 6674 6676
+ 6568 1
+ 676 6668
= 6678 6679
spec 6659 6550 6660
spec 6680 51 6681
subst 6607 6623 6609 6677 6682
subst 6607 6609 6599 6621 6683
refl 6603
law 6685
subst 6606 6602 6599 6684 6686
+ 6569 1
+ 5 6678
= 6688 6689
spec 22 6551 3053
spec 6690 51 6691
subst 6598 6603 6600 6687 6692
subst 6598 6600 6590 6601 6693
refl 6594
law 6695
subst 6597 6593 6590 6694 6696
+ 6570 1
+ 5 6688
= 6698 6699
spec 22 6552 3053
spec 6700 51 6701
subst 6589 6594 6591 6697 6702
subst 6589 6591 6581 6592 6703
refl 6585
law 6705
subst 6588 6584 6581 6704 6706
+ 6571 1
+ 5 6698
= 6708 6709
spec 22 6553 3053
spec 6710 51 6711
subst 6580 6585 6582 6707 6712
subst 6580 6582 6555 6583 6713
refl 6576
law 6715
subst 6579 6575 6555 6714 6716
+ 6572 1
+ 51 6708
= 6718 6719
spec 5171 6554 5172
spec 6720 51 6721
subst 6574 6576 6556 6717 6722
s 6555
= 1 6573
+ 6555 0
s 6726
+ 6572 0
s 6728
= 6729 193
add0 6555
law 6731
refl 6727
law 6733
subst 6730 6726 6555 6732 6734
addS 6555 0
law 6736
subst 6574 6727 6724 6735 6737
refl 6565
law 6739
subst 6725 6565 6724 6738 6740
= 6562 193
= 6561 1
+ 1 6539
+ 1 6744
+ 51 6745
* 341 6746
+ 5 676
+ 5 6748
+ 51 6749
* 3272 6750
= 6751 1
+ 1 6550
+ 6746 6753
+ 5 6567
+ 6750 6755
= 6756 1
+ 6745 6753
+ 51 6758
+ 6749 6755
+ 51 6760
= 6761 341
= 6760 1
+ 6744 6753
+ 1 6764
+ 6748 6755
+ 5 6766
= 6767 8
= 6766 1
+ 6539 6753
+ 1 6770
+ 676 6755
+ 5 6772
= 6773 8
+ 676 8
+ 5 6611
= 6775 6776
spec 6618 1 6619
spec 6777 6550 6778
refl 6771
law 6780
subst 6774 6770 6552 6779 6781
+ 6748 1
= 6783 6776
spec 22 6539 3053
spec 6784 6753 6785
subst 6769 6771 6553 6782 6786
refl 6765
law 6788
subst 6768 6764 6553 6787 6789
+ 6749 1
+ 5 6783
= 6791 6792
spec 22 6744 3053
spec 6793 6753 6794
subst 6763 6765 6554 6790 6795
refl 6759
law 6797
subst 6762 6758 6554 6796 6798
+ 6750 1
+ 51 6791
= 6800 6801
spec 5171 6745 5172
spec 6802 6753 6803
subst 6757 6759 6555 6799 6804
* 51 6746
* 1 6746
+ 6806 6807
* 51 6750
* 5 6750
+ 6809 6810
= 6811 1
+ 6746 6807
+ 6750 6810
= 6814 6800
= 6810 1
* 1 6745
+ 52 6817
* 5 6749
+ 3104 6819
= 6820 1
+ 1 6817
+ 5 6819
= 6823 8
= 6819 1
* 1 6744
+ 6539 6826
* 5 6748
+ 676 6828
= 6829 6611
* 5 8
+ 676 59
= 6831 6832
spec 73 1 3158
spec 6833 6539 6834
refl 6827
law 6836
subst 6830 6826 6549 6835 6837
spec 6833 6744 6834
subst 6825 6827 6550 6838 6839
refl 6822
law 6841
subst 6824 6817 6550 6840 6842
+ 1 6819
= 6820 6844
refl 6818
law 6846
subst 6845 52 1 3166 6847
subst 6821 6822 6753 6843 6848
spec 3173 6745 3174
subst 6816 6818 6753 6849 6850
refl 6813
law 6852
subst 6815 6807 6753 6851 6853
+ 1 6810
= 6811 6855
= 6809 1
* 51 6745
+ 5296 6858
* 51 6749
+ 5296 6860
= 6861 1
+ 51 6858
+ 51 6860
= 6864 341
= 6860 1
* 51 6744
+ 55 6867
* 51 6748
+ 342 6869
= 6870 1
+ 1 6867
+ 5 6869
= 6873 8
= 6869 1
* 51 6539
+ 55 6876
* 51 676
+ 342 6878
= 6879 1
+ 1 6876
+ 5 6878
= 6882 8
spec 56 6539 942
refl 6881
law 6885
subst 6883 6876 6539 6884 6886
+ 1 6878
= 6879 6888
refl 6877
law 6890
subst 6889 55 1 3677 6891
subst 6880 6881 6744 6887 6892
spec 4577 1 4578
spec 4576 6539 6894
subst 6875 6877 6744 6893 6895
refl 6872
law 6897
subst 6874 6867 6744 6896 6898
+ 1 6869
= 6870 6900
refl 6868
law 6902
subst 6901 55 1 3677 6903
subst 6871 6872 6745 6899 6904
spec 4576 6744 6894
subst 6866 6868 6745 6905 6906
refl 6863
law 6908
subst 6865 6858 6745 6907 6909
+ 1 6860
= 6861 6911
refl 6859
law 6913
subst 6912 5296 51 5311 6914
subst 6862 6863 6746 6910 6915
spec 5318 6745 5319
subst 6857 6859 6746 6916 6917
refl 6808
law 6919
subst 6856 6806 6746 6918 6920
subst 6812 6813 6754 6854 6921
spec 3276 1 3277
spec 3275 6746 6923
subst 6752 6808 6754 6922 6924
subst 6752 6754 6555 6805 6925
* 341 6557
* 3272 6560
= 6928 3273
= 6560 1
* 341 341
* 3272 3272
= 6932 1
+ 341 6744
spec 5170 6744 5764
* 1 341
+ 5316 6936
* 51 3272
* 5 3272
+ 6938 6939
= 6940 1
+ 341 6936
+ 3272 6939
= 6943 5169
= 6939 1
+ 52 6539
+ 3104 676
+ 1 676
= 6947 6948
refl 6946
law 6950
subst 6949 52 1 3166 6951
spec 3173 1 3174
subst 6945 6946 6744 6952 6953
refl 6942
law 6955
subst 6944 6936 6744 6954 6956
+ 1 6939
= 6940 6958
= 6938 1
+ 5296 342
= 6961 1
+ 51 55
+ 51 342
= 6964 341
refl 6963
law 6966
subst 6965 55 1 3677 6967
+ 1 342
= 6961 6969
refl 5317
law 6971
subst 6970 5296 51 5311 6972
subst 6962 6963 341 6968 6973
spec 5318 1 5319
subst 6960 5317 341 6974 6975
refl 6937
law 6977
subst 6959 5316 341 6976 6978
subst 6941 6942 6934 6957 6979
spec 3275 341 6923
subst 6933 6937 6934 6980 6981
subst 6933 6934 6746 6935 6982
* 341 193
* 3272 6
= 6985 3273
refl 6984
law 6987
subst 6986 193 341 5787 6988
* 1 6
= 6560 6990
refl 6557
law 6992
subst 6991 193 341 5787 6993
subst 6930 6984 6931 6989 6994
subst 6930 6931 6746 6983 6995
refl 6927
law 6997
subst 6929 6557 6746 6996 6998
* 1 6560
= 6561 7000
refl 6558
law 7002
subst 7001 193 341 5787 7003
subst 6743 6927 6747 6999 7004
subst 6743 6747 6555 6926 7005
refl 6559
law 7007
subst 6742 6558 6555 7006 7008
subst 6564 6724 6565 6741 7009
subst 6564 6565 6556 6723 7010
subst 6563 6559 6556 7011 7008
+ 51 341
+ 51 6744
* 7013 7014
+ 51 3272
+ 51 6748
* 7016 7017
= 7018 1
+ 1 6753
+ 51 7020
+ 7014 7021
+ 5 6755
+ 51 7023
+ 7017 7024
= 7025 1
+ 6744 7021
+ 51 7027
+ 6748 7024
+ 51 7029
= 7030 341
= 7029 1
+ 6539 7021
+ 1 7033
+ 676 7024
+ 5 7035
= 7036 8
= 7035 1
+ 6539 7020
+ 51 7039
+ 676 7023
+ 51 7041
= 7042 341
= 7041 1
spec 6777 6753 6778
subst 7044 6771 6553 6782 7045
refl 7040
law 7047
subst 7043 7039 6553 7046 7048
spec 6613 7020 6620
subst 7038 7040 6581 7049 7050
refl 7034
law 7052
subst 7037 7033 6581 7051 7053
spec 6784 7021 6785
subst 7032 7034 6582 7054 7055
subst 7032 6582 6555 6583 7056
refl 7028
law 7058
subst 7031 7027 6555 7057 7059
+ 7017 1
+ 51 6783
= 7061 7062
spec 5171 6744 5172
spec 7063 7021 7064
subst 7026 7028 6556 7060 7065
* 51 7014
* 341 7014
+ 7067 7068
* 51 7017
* 3272 7017
+ 7070 7071
= 7072 1
+ 7014 7068
+ 7017 7071
= 7075 7061
= 7071 1
+ 1 6549
+ 7014 7078
+ 5 6566
+ 7017 7080
= 7081 1
+ 6744 7078
+ 51 7083
+ 6748 7080
+ 51 7085
= 7086 341
= 7085 1
+ 6539 7078
+ 1 7089
+ 676 7080
+ 5 7091
= 7092 8
spec 6777 6549 6778
refl 7090
law 7095
subst 7093 7089 6753 7094 7096
spec 6784 7078 6785
subst 7088 7090 7020 7097 7098
refl 7084
law 7100
subst 7087 7083 7020 7099 7101
spec 7063 7078 7064
subst 7082 7084 7021 7102 7103
* 1 7014
+ 7067 7105
* 5 7017
+ 7070 7107
= 7108 1
+ 7014 7105
+ 7017 7107
= 7111 7061
= 7107 1
+ 52 6826
+ 3104 6828
= 7115 1
+ 1 6826
+ 5 6828
= 7118 8
refl 7117
law 7120
subst 7119 6826 6549 6835 7121
+ 1 6828
= 7115 7123
refl 7114
law 7125
subst 7124 52 1 3166 7126
subst 7116 7117 7078 7122 7127
spec 3173 6744 3174
subst 7113 7114 7078 7128 7129
refl 7110
law 7131
subst 7112 7105 7078 7130 7132
+ 1 7107
= 7108 7134
= 7070 1
+ 5296 6867
+ 5296 6869
= 7138 1
+ 51 6867
+ 51 6869
= 7141 341
refl 7140
law 7143
subst 7142 6867 6744 6896 7144
= 7138 6900
refl 7137
law 7147
subst 7146 5296 51 5311 7148
subst 7139 7140 7014 7145 7149
spec 5318 6744 5319
subst 7136 7137 7014 7150 7151
refl 7106
law 7153
subst 7135 7067 7014 7152 7154
subst 7109 7110 7079 7133 7155
spec 3275 7014 6923
subst 7077 7106 7079 7156 7157
subst 7077 7079 7021 7104 7158
refl 7074
law 7160
subst 7076 7068 7021 7159 7161
+ 1 7071
= 7072 7163
refl 7069
law 7165
subst 7164 7067 7014 7152 7166
subst 7073 7074 7022 7162 7167
* 7016 1
+ 55 3273
= 7169 7170
spec 3276 341 3277
spec 7171 7014 7172
subst 7019 7069 7022 7168 7173
subst 7019 7022 6556 7066 7174
* 193 1
s 7176
* 7013 7177
* 7016 6546
= 7179 7169
= 6546 1
+ 6744 51
+ 6748 51
= 7183 1
+ 51 6539
+ 1 7185
spec 4609 6539 4611
+ 6539 51
+ 1 7188
+ 676 51
+ 5 7190
= 7191 8
= 6611 6948
spec 15 6539 942
spec 7193 51 7194
refl 7189
law 7196
subst 7192 7188 7185 7195 7197
spec 6784 51 6785
subst 7184 7189 7186 7198 7199
subst 7184 7186 7014 7187 7200
s 6744
= 1 7183
+ 6744 0
s 7204
+ 6748 0
s 7206
= 7207 193
add0 6744
law 7209
refl 7205
law 7211
subst 7208 7204 6744 7210 7212
addS 6744 0
law 7214
subst 7184 7205 7202 7213 7215
refl 7182
law 7217
subst 7203 7182 7202 7216 7218
= 6546 193
= 6545 1
* 341 1
* 3272 5
= 7223 1
+ 55 6539
+ 342 676
= 7226 6948
refl 7225
law 7228
subst 7227 55 1 3677 7229
spec 3275 1 6923
subst 7224 7225 6744 7230 7231
= 6545 64
refl 7176
law 7234
subst 7233 193 341 5787 7235
subst 7221 7222 6744 7232 7236
refl 7177
law 7238
subst 7220 7176 6744 7237 7239
subst 7181 7202 7182 7219 7240
subst 7181 7182 7014 7201 7241
refl 7178
law 7243
subst 7180 7177 7014 7242 7244
* 1 6546
= 6547 7246
s 193
= 6544 1
+ 341 51
+ 3272 51
= 7251 1
+ 51 5768
+ 51 5736
= 7254 341
refl 7253
law 7256
subst 7255 5768 341 5770 7257
spec 5170 51 5764
subst 7252 7253 7013 7258 7259
s 341
= 1 7251
+ 341 0
s 7263
+ 3272 0
s 7265
= 7266 193
add0 341
law 7268
refl 7264
law 7270
subst 7267 7263 341 7269 7271
addS 341 0
law 7273
subst 7252 7264 7261 7272 7274
refl 7250
law 7276
subst 7262 7250 7261 7275 7277
= 6544 193
refl 7248
law 7280
subst 7279 193 341 5787 7281
subst 7249 7261 7250 7278 7282
subst 7249 7250 7013 7260 7283
* 7248 7177
refl 7285
law 7286
subst 7247 7248 7013 7284 7287
subst 6548 7178 7015 7245 7288
subst 6548 7015 6556 7175 7289
subst 6548 6556 6559 7012 7290
subst 6542 193 5 6543 7291
mp 6535 6536 7292
intro 7293
mp 6532 942 7294
intro 7295
gen 7296
mp 196 6525 7297
intro 7298
dne 7299
intro 7300
gen 7301
mp 684 6523 7302
intro 7303
spec 198 1 942
= 0 1
imp 7306 89
imp 432 7307
spec 189 0 942
spec 7308 1 7309
mp 432 7310 942
subst 394 1 0 942 5014
mp 7306 7311 7312
intro 7313
mp 192 7305 7314
intro 7315
gen 7316
mp 675 7304 7317
intro 7318
imp 301 89
all 7320
+ 787 5
= 7322 17
imp 7323 89
all 7324
imp 7325 89
imp 7326 89
imp 325 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
* 193 5
spec 661 7333 942
spec 7332 17 7334
imp 333 89
all 7336
imp 7337 89
spec 7336 1 942
= 7322 225
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
imp 325 7344
imp 7345 89
imp 7346 333
* 713 1
+ 7348 5
= 7349 533
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
imp 1210 7354
imp 7355 89
imp 7356 1639
all 7357
= 294 477
imp 7359 89
all 7360
imp 7361 89
imp 7362 89
imp 283 7363
imp 7364 89
= 477 285
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
imp 283 7370
imp 7371 89
imp 7365 7372
all 7373
all 7374
spec 666 112 942
spec 7375 17 7376
spec 7358 5 7377
spec 7347 1 7378
mp 301 7379 942
mp 292 7339 7380
intro 7381
mp 7338 942 7382
intro 7383
gen 7384
mp 7321 7335 7385
intro 7386
dne 7387
gen 7388
gen 7389
gen 7390
mp 673 7319 7391
intro 7392
mp 283 942 942
intro 7394
intro 7395
mp 300 942 7396
intro 7397
dne 7398
mp 283 942 7399
mp 298 942 942
intro 7401
intro 7402
mp 300 942 7403
intro 7404
dne 7405
spec 316 1 942
= 225 1
+ 2478 17
= 7409 42
= 787 313
spec 66 279 942
spec 7411 1 7412
refl 294
law 7414
subst 7410 293 284 7413 7415
= 1 7409
subst 7417 294 127 942 7415
subst 7408 294 285 7416 7418
mp 286 7407 7419
intro 7420
mp 318 942 7421
intro 7422
gen 7423
mp 297 7406 7424
intro 7425
dne 7426
mp 289 7400 7427
intro 7428
intro 7429
gen 7430
gen 7431
gen 7432
gen 7433
mp 667 7393 7434
intro 7435
= 264 168
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
imp 263 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
imp 660 7446
all 7447
= 7 168
imp 7449 89
all 7450
imp 7451 89
+ 6526 5
= 7453 0
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
imp 7452 7458
imp 7459 89
imp 7460 89
all 7461
imp 7462 89
ind 660
+ 58 0
= 7465 0
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
imp 593 7470
imp 7471 89
spec 7461 0 942
mp 593 942 5701
* 193 0
+ 7475 0
= 7476 0
spec 7467 0 942
* 6 0
+ 7479 0
= 7480 1
mul0 193
law 7482
add0 7475
law 7484
subst 7481 7475 0 7483 7485
mp 7477 7478 7486
intro 7487
mp 7469 7474 7488
intro 7489
mp 7472 7473 7490
intro 7491
mp 7463 7464 7492
+ 234 5
= 7494 246
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
imp 4778 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
mp 654 942 942
intro 7505
intro 7506
mp 656 942 7507
intro 7508
dne 7509
+ 5915 5
= 7511 223
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
imp 4873 7516
imp 7517 89
imp 7518 89
all 7519
imp 7520 89
= 6 246
imp 7522 89
s 168
+ 7524 1
= 7525 223
imp 7526 89
all 7527
imp 7528 89
+ 234 168
= 7530 246
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 7529 7535
imp 7536 89
spec 7519 6 942
imp 5735 89
+ 362 1
= 7540 5
imp 7541 89
all 7542
imp 7543 89
imp 7539 7544
imp 1660 7545
spec 210 6 942
spec 7546 246 7547
mp 1607 7548 942
mp 7523 7549 942
mp 7529 942 7550
+ 251 6
= 7552 168
spec 7532 1 942
+ 231 168
= 7555 1
s 264
+ 231 17
s 7558
= 7559 193
refl 7557
law 7561
subst 7560 264 17 942 7562
addS 251 5
law 7564
subst 7556 7557 168 7563 7565
mp 7553 7554 7566
intro 7567
mp 7534 7551 7568
intro 7569
mp 7537 7538 7570
intro 7571
mp 7521 942 7572
intro 7573
+ 234 0
= 7575 246
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
imp 2604 7580
imp 7581 89
spec 7519 0 942
spec 593 112 942
mp 2604 942 7584
* 246 193
+ 7586 0
= 7587 168
spec 7577 193 942
* 223 6
+ 7590 0
= 7591 1
+ 251 246
+ 231 223
= 7594 1
+ 64 1
+ 64 168
= 7596 7597
= 1 223
= 1 168
refl 6
law 7601
subst 7600 6 246 942 7602
refl 246
law 7604
subst 7599 246 6 7603 7605
+ 58 6
refl 7607
law 7608
subst 7598 6 246 7606 7609
subst 7595 7552 168 7566 7610
mulS 246 1
law 7612
add0 7586
law 7614
subst 7592 7586 7593 7613 7615
subst 7592 7593 168 7611 7616
mp 7588 7589 7617
intro 7618
mp 7579 7585 7619
intro 7620
mp 7582 7583 7621
intro 7622
mp 7521 942 7623
intro 7624
mp 7523 7574 7625
intro 7626
dne 7627
mp 7521 942 7628
intro 7629
gen 7630
mp 653 7510 7631
intro 7632
dne 7633
intro 7634
mp 263 942 942
intro 7636
intro 7637
mp 656 942 7638
intro 7639
dne 7640
mp 263 7635 7641
mp 7504 942 7642
intro 7643
gen 7644
mp 659 942 7645
intro 7646
dne 7647
intro 7648
gen 7649
mp 7448 7493 7650
gen 7651
mp 662 7436 7652
intro 7653
= 8 246
imp 7655 89
all 7656
imp 7657 89
imp 7658 636
imp 432 7659
all 7660
imp 7661 640
imp 7662 89
imp 7663 89
imp 432 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
imp 648 7669
all 7670
= 8 0
imp 7672 89
all 7673
imp 7674 89
imp 7675 636
imp 432 7676
all 7677
imp 7678 200
imp 7679 89
imp 7680 89
imp 432 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
ind 648
= 59 168
imp 7688 89
all 7689
imp 7690 89
imp 7675 7691
imp 432 7692
all 7693
imp 102 89
imp 7694 7695
imp 7696 89
imp 7697 89
imp 593 7698
imp 7699 89
spec 7684 193 942
spec 181 0 942
imp 108 432
imp 598 7703
all 7704
spec 125 51 942
spec 7705 1 7706
spec 7704 0 7707
mp 432 7708 942
mp 7675 7709 942
mp 442 7702 7710
intro 7711
dne 7712
intro 7713
intro 7714
gen 7715
mp 7694 942 7716
mp 102 7717 2363
intro 7718
mp 7697 7474 7719
intro 7720
mp 7700 7701 7721
intro 7722
mp 7686 7687 7723
= 8 223
imp 7725 89
all 7726
imp 7727 89
imp 7728 636
imp 432 7729
all 7730
imp 872 89
imp 7731 7732
imp 7733 89
imp 7734 89
imp 432 7735
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
* 5 168
= 341 7741
imp 7742 89
all 7743
imp 7744 89
* 17 246
= 59 7746
imp 7747 89
all 7748
imp 7749 89
imp 7658 7750
imp 432 7751
all 7752
= 113 7741
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
imp 7753 7758
imp 7759 89
imp 7760 89
imp 7745 7761
imp 7762 89
spec 7738 6990 942
= 341 168
imp 7765 89
all 7766
imp 7767 89
spec 605 1 942
spec 604 6 7769
mp 432 7770 942
spec 593 5 942
mp 7768 7771 7772
mp 7745 942 7773
imp 7600 89
= 70 112
imp 7776 89
all 7777
imp 7778 89
= 70 148
imp 7780 89
all 7781
imp 7782 89
imp 7779 7783
spec 617 1 942
spec 616 5 7785
spec 7784 168 7786
imp 700 748
imp 432 7788
spec 7789 1 942
mp 432 7790 942
spec 619 17 4997
spec 209 168 4995
mp 7658 7793 942
mp 7775 7794 942
mp 263 7792 7795
mp 632 7791 7796
mp 636 7787 7797
mp 7750 942 7798
intro 7799
= 64 7741
spec 7748 5 942
= 5124 7746
subst 394 1 168 942 5014
* 1 246
= 251 7805
spec 66 168 942
spec 7806 5 7807
subst 7803 168 1 7804 7808
mp 7801 7802 7809
intro 7810
mp 7750 942 7811
intro 7812
mp 7775 7800 7813
intro 7814
dne 7815
intro 7816
intro 7817
gen 7818
mp 7753 942 7819
= 8 7741
imp 7821 89
all 7822
imp 7823 89
spec 1357 1 1358
spec 2543 6990 7825
mp 121 7826 942
spec 627 1 942
spec 626 6 7828
mp 7768 7829 7772
mp 7824 7827 7830
mp 7757 7820 7831
intro 7832
mp 7760 7774 7833
intro 7834
mp 7763 7764 7835
intro 7836
intro 7837
mp 121 942 942
intro 7839
intro 7840
mp 641 942 7841
intro 7842
dne 7843
mp 121 7838 7844
intro 7845
mp 639 942 942
intro 7847
intro 7848
mp 641 942 7849
intro 7850
dne 7851
mp 639 7846 7852
intro 7853
mp 642 942 942
intro 7855
intro 7856
mp 644 942 7857
intro 7858
dne 7859
mp 642 7854 7860
intro 7861
mp 644 942 1564
intro 7863
dne 7864
mp 432 7862 7865
intro 7866
mp 645 7867 942
mp 7740 942 7868
intro 7869
gen 7870
mp 647 942 7871
intro 7872
dne 7873
intro 7874
gen 7875
mp 7671 7724 7876
gen 7877
mp 650 7654 7878
intro 7879
+ 3107 1
= 7881 69
imp 7882 89
all 7883
imp 7884 89
= 25 3107
imp 7886 89
all 7887
imp 7888 89
= 113 3961
imp 7890 89
all 7891
imp 7892 89
+ 3961 1
= 7894 5
imp 7895 89
all 7896
imp 7897 89
imp 7898 121
imp 7893 7899
spec 2544 3104 2545
spec 7900 59 7901
= 5 3104
imp 2083 121
spec 110 5 942
spec 7904 3104 7905
= 1 3107
refl 3104
law 7908
subst 7907 3104 5 3130 7909
mp 7903 7906 7910
mp 7889 7902 7911
= 7894 148
imp 7913 89
all 7914
imp 7915 89
imp 432 7916
imp 4804 7917
= 147 3972
imp 7919 89
all 7920
imp 7921 89
imp 108 7922
imp 2596 7923
all 7924
= 1038 112
imp 7926 89
all 7927
imp 7928 89
* 225 17
+ 7930 1
= 7931 148
imp 7932 89
all 7933
imp 7934 89
imp 108 7935
imp 7929 7936
all 7937
all 7938
spec 157 5 942
spec 7939 5 7940
spec 7925 51 7941
spec 7918 1 7942
mp 1599 7943 1601
mp 432 7944 942
mp 7885 7912 7945
intro 7946
gen 7947
gen 7948
mp 628 7880 7949
intro 7950
+ 5738 1
= 7952 5736
imp 7953 89
all 7954
imp 7955 89
= 3839 18
imp 7957 89
all 7958
imp 7959 89
imp 7960 2541
all 7961
spec 166 5 942
spec 7962 1 7963
spec 164 51 7964
= 169 5736
imp 7966 89
all 7967
imp 7968 89
= 7952 168
imp 7970 89
all 7971
imp 7972 89
+ 4124 1
= 7974 246
imp 7975 89
all 7976
imp 7977 89
= 7974 5
imp 7979 89
all 7980
imp 7981 89
imp 1660 7982
imp 7978 7983
+ 3285 1
= 7985 17
imp 7986 89
all 7987
imp 7988 89
= 7985 5
imp 7990 89
all 7991
imp 7992 89
imp 108 7993
imp 7989 7994
all 7995
spec 125 5736 942
spec 7996 6 7997
spec 7984 5768 7998
= 5736 6
imp 5740 7982
spec 110 5736 942
spec 8001 6 8002
subst 7600 6 3272 5757 7602
subst 5740 3272 6 8004 5737
mp 8000 8003 8005
mp 7973 7999 8006
= 7 5736
imp 8008 89
all 8009
imp 8010 89
= 357 168
imp 8012 89
all 8013
imp 8014 89
imp 186 1660
imp 8015 8016
spec 1673 193 1674
spec 8017 5768 8018
mp 173 8019 942
= 193 5768
imp 5767 186
spec 110 193 942
spec 8022 5768 8023
subst 5771 5768 341 5770 5785
subst 5767 341 5768 8025 5787
mp 8021 8024 8026
mp 8011 8020 8027
mp 7969 8007 8028
mp 7956 7965 8029
intro 8030
gen 8031
gen 8032
mp 621 7951 8033
intro 8034
= 3618 685
imp 8036 89
all 8037
imp 8038 89
* 112 64
= 8040 69
spec 8037 64 942
* 127 3771
= 8043 1
* 382 5
* 3972 17
= 8046 5124
refl 8045
law 8048
subst 8047 382 17 942 8049
= 1 8046
spec 4481 1 4482
spec 4007 5 8052
subst 8051 8045 8040 8053 8049
subst 8044 8045 69 8050 8054
mp 8041 8042 8055
intro 8056
mp 8039 942 8057
intro 8058
gen 8059
mp 609 942 8060
intro 8061
dne 8062
intro 8063
gen 8064
gen 8065
gen 8066
mp 618 8035 8067
intro 8068
+ 5296 1
= 8070 69
imp 8071 89
all 8072
imp 8073 89
= 341 5296
imp 8075 89
all 8076
imp 8077 89
= 8070 5
imp 8079 89
all 8080
imp 8081 89
imp 8082 432
imp 8078 8083
spec 7705 5296 7706
spec 8084 59 8085
= 51 5296
= 51 1
imp 8088 432
spec 110 51 942
spec 8089 5296 8090
= 1 5296
refl 5296
law 8093
subst 8092 5296 51 5311 8094
mp 8087 8091 8095
mp 8078 8086 8096
= 8070 148
imp 8098 89
all 8099
imp 8100 89
imp 432 8101
imp 381 8102
= 2616 3972
imp 8104 89
all 8105
imp 8106 89
imp 108 8107
imp 696 8108
all 8109
spec 2631 5 2632
spec 8110 51 8111
spec 8103 1 8112
mp 598 8113 942
mp 432 8114 942
mp 8074 8097 8115
intro 8116
intro 8117
gen 8118
gen 8119
mp 606 8069 8120
intro 8121
imp 97 593
spec 175 0 942
spec 8123 1 8124
mp 97 8125 4760
gen 8126
mp 594 8122 8127
intro 8128
imp 7307 432
imp 97 8130
spec 210 0 942
spec 8131 1 8132
mp 97 8133 4760
refl 0
law 8135
subst 191 0 1 942 8136
mp 191 942 8137
intro 8138
mp 7307 8134 8139
mp 432 942 8140
intro 8141
subst 587 1 0 942 942
mp 475 942 8143
intro 8144
dne 8145
mp 432 942 8146
intro 8147
mp 192 8142 8148
intro 8149
dne 8150
intro 8151
gen 8152
mp 589 8129 8153
intro 8154
mp 438 942 942
intro 8156
intro 8157
mp 474 942 8158
intro 8159
dne 8160
= 0 17
spec 7308 17 7309
mp 381 8163 942
s 2615
= 341 8165
imp 8166 89
all 8167
imp 8168 89
* 1 8165
+ 8170 0
= 112 8171
imp 8172 89
all 8173
imp 8174 89
imp 8175 89
imp 8169 8176
imp 8177 89
= 7 8165
imp 8179 89
all 8180
imp 8181 89
+ 8170 5
= 112 8183
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
imp 8182 8188
imp 8189 89
imp 8190 7306
imp 8178 8191
s 2578
= 169 8193
imp 8194 89
all 8195
imp 8196 89
* 1 8193
+ 8198 17
= 127 8199
imp 8200 89
all 8201
imp 8202 89
imp 8203 89
imp 8197 8204
imp 8205 89
= 7 8193
imp 8207 89
all 8208
imp 8209 89
+ 8198 5
= 127 8211
imp 8212 89
all 8213
imp 8214 89
imp 8215 89
imp 8210 8216
imp 8217 89
imp 8218 104
imp 8206 8219
all 8220
= 533 314
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
imp 312 8226
imp 8227 89
= 533 326
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
imp 325 8233
imp 8234 89
imp 8235 104
imp 8228 8236
all 8237
all 8238
all 8239
spec 339 5 942
spec 8240 1 8241
spec 337 0 8242
spec 8221 0 8243
spec 8192 17 8244
mp 356 8245 942
mp 416 8246 942
mp 8162 8164 8247
intro 8248
mp 416 942 942
intro 8250
intro 8251
mp 418 942 8252
intro 8253
dne 8254
mp 416 8249 8255
intro 8256
mp 404 942 942
intro 8258
intro 8259
mp 418 942 8260
intro 8261
dne 8262
mp 404 8257 8263
intro 8264
mp 419 942 942
intro 8266
intro 8267
mp 421 942 8268
intro 8269
dne 8270
mp 419 8265 8271
intro 8272
mp 356 942 942
intro 8274
intro 8275
mp 421 942 8276
intro 8277
dne 8278
mp 356 8273 8279
intro 8280
mp 422 8281 942
mp 89 942 8282
intro 8283
gen 8284
mp 424 942 8285
intro 8286
dne 8287
mp 89 942 8288
intro 8289
gen 8290
mp 427 942 8291
intro 8292
dne 8293
intro 8294
mp 434 942 1564
intro 8296
dne 8297
mp 432 8295 8298
intro 8299
mp 428 942 942
intro 8301
intro 8302
mp 434 942 8303
intro 8304
dne 8305
mp 428 8300 8306
intro 8307
mp 435 8308 942
mp 89 942 8309
intro 8310
gen 8311
mp 437 8161 8312
intro 8313
dne 8314
intro 8315
mp 476 8155 8316
intro 8317
+ 787 17
= 8319 225
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
imp 312 8324
imp 8325 89
+ 2658 112
= 8327 533
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
imp 2459 8332
imp 8333 89
= 7 1741
imp 8335 89
all 8336
imp 8337 89
+ 2658 5
= 8339 533
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
imp 8338 8344
imp 8345 89
imp 8346 2083
imp 8334 8347
+ 2670 17
= 8349 477
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
imp 1780 8354
imp 8355 89
= 7 1776
imp 8357 89
all 8358
imp 8359 89
+ 2670 5
= 8361 477
imp 8362 89
all 8363
imp 8364 89
imp 8365 89
imp 8360 8366
imp 8367 89
imp 8368 104
imp 8356 8369
all 8370
= 252 912
imp 8372 89
all 8373
imp 8374 89
imp 8375 89
imp 250 8376
imp 8377 89
= 264 912
imp 8379 89
all 8380
imp 8381 89
imp 8382 89
imp 263 8383
imp 8384 89
imp 8385 104
imp 8378 8386
all 8387
all 8388
spec 276 127 942
spec 8389 278 8390
spec 8371 5 8391
spec 8348 1 8392
+ 1746 5
= 533 8394
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
imp 8338 8399
imp 8400 89
imp 8401 8346
+ 2692 5
= 8403 477
imp 8404 89
all 8405
imp 8406 89
imp 8407 89
imp 830 8408
imp 8409 89
imp 839 8410
all 8411
= 912 285
imp 8413 89
all 8414
imp 8415 89
imp 8416 89
imp 283 8417
imp 8418 89
= 294 912
imp 8420 89
all 8421
imp 8422 89
imp 8423 89
imp 283 8424
imp 8425 89
imp 8419 8426
all 8427
all 8428
spec 305 127 942
spec 8429 112 8430
spec 8412 17 8431
spec 8402 5 8432
mp 321 8433 942
mp 8326 8393 8434
spec 8402 1 8432
mp 333 8436 942
mp 7346 8435 8437
intro 8438
intro 8439
gen 8440
gen 8441
gen 8442
gen 8443
gen 8444
mp 340 8318 8445
intro 8446
mp 291 942 7396
intro 8448
dne 8449
mp 283 942 8450
spec 8321 1 942
= 7409 1
subst 8453 285 127 2396 7416
mp 295 8452 8454
intro 8455
mp 8323 942 8456
intro 8457
gen 8458
mp 288 2386 8459
intro 8460
dne 8461
mp 298 8451 8462
intro 8463
intro 8464
gen 8465
gen 8466
gen 8467
gen 8468
mp 306 8447 8469
intro 8470
imp 236 89
all 8472
= 112 17
= 232 7558
= 3057 1364
= 127 112
imp 8476 8477
= 3286 13
= 225 5
imp 8479 8480
all 8481
spec 46 112 942
spec 8482 17 8483
spec 8478 231 8484
+ 6394 127
= 8486 1
= 533 1
+ 5915 112
+ 6394 112
= 8489 8490
imp 632 2083
imp 121 8492
spec 214 5 942
spec 8493 1 8494
= 357 226
imp 8496 89
all 8497
imp 8498 89
= 224 1159
imp 8500 89
all 8501
imp 8502 89
+ 984 112
= 8504 533
+ 5915 127
= 8506 533
imp 8507 204
imp 8505 8508
imp 8503 8509
= 1158 1374
imp 8511 89
all 8512
imp 8513 89
+ 1160 127
= 8515 477
* 1159 1
+ 8517 225
= 8518 477
imp 8519 204
imp 8516 8520
imp 8514 8521
all 8522
= 1373 2193
imp 8524 89
all 8525
imp 8526 89
+ 1375 225
= 8528 912
* 1374 1
+ 8530 17
= 8531 912
imp 8532 204
imp 8529 8533
imp 8527 8534
all 8535
all 8536
s 1009
= 224 8538
imp 8539 89
all 8540
imp 8541 89
* 2193 5
+ 8543 112
= 8544 1009
* 2193 1
+ 8546 17
= 8547 1009
imp 8548 204
imp 8545 8549
imp 8542 8550
all 8551
all 8552
all 8553
= 232 1076
= 235 1076
imp 8556 204
imp 8555 8557
imp 230 8558
all 8559
all 8560
all 8561
all 8562
spec 244 225 942
spec 8563 127 8564
spec 8554 17 8565
spec 8537 112 8566
spec 8523 1 8567
spec 8510 5 8568
mp 8499 8569 942
mp 236 8570 942
mp 233 8571 942
mp 108 8495 8572
= 1158 1159
imp 8574 89
all 8575
imp 8576 89
= 8486 533
= 8489 533
imp 8579 632
imp 8578 8580
imp 8577 8581
= 1373 1374
imp 8583 89
all 8584
imp 8585 89
+ 1160 225
= 8587 477
+ 8517 127
= 8589 477
imp 8590 204
imp 8588 8591
imp 8586 8592
all 8593
+ 1374 1
= 8595 2193
imp 8596 89
all 8597
imp 8598 89
+ 1375 533
= 8600 912
imp 8601 8533
imp 8599 8602
all 8603
all 8604
spec 8554 112 8565
spec 8605 17 8606
spec 8594 5 8607
spec 8582 1 8608
mp 230 8609 942
mp 233 8610 942
mp 236 8611 942
mp 204 8573 8612
subst 2117 5 1 8613 2119
subst 394 1 5 8614 5014
refl 7558
law 8616
subst 8491 5 1 8615 8617
= 1 8504
refl 235
law 8620
subst 8619 235 225 942 8621
subst 8488 235 7558 8618 8622
subst 8487 225 7558 8623 942
mp 8475 8485 8624
mp 8474 942 8625
intro 8626
gen 8627
mp 8473 942 8628
intro 8629
dne 8630
mp 37 942 8631
intro 8632
gen 8633
mp 255 942 8634
intro 8635
dne 8636
intro 8637
mp 268 942 942
intro 8639
intro 8640
mp 270 942 8641
intro 8642
dne 8643
mp 268 8638 8644
intro 8645
mp 270 942 7638
intro 8647
dne 8648
mp 263 8646 8649
intro 8650
mp 271 8651 942
intro 8652
mp 256 942 942
intro 8654
intro 8655
mp 258 942 8656
intro 8657
dne 8658
mp 256 8653 8659
intro 8660
mp 250 942 942
intro 8662
intro 8663
mp 258 942 8664
intro 8665
dne 8666
mp 250 8661 8667
intro 8668
mp 259 8669 942
intro 8670
intro 8671
gen 8672
gen 8673
gen 8674
gen 8675
mp 277 8471 8676
intro 8677
s 8486
+ 8679 1
= 8680 8486
imp 8681 89
all 8682
imp 8683 89
spec 181 232 942
+ 8504 1
= 8686 8486
imp 8687 89
all 8688
imp 8689 89
= 8680 8504
imp 8691 89
all 8692
imp 8693 89
* 1159 112
+ 8695 225
s 8696
+ 8697 1
* 1159 17
+ 8699 127
= 8698 8700
imp 8701 89
all 8702
imp 8703 89
+ 8700 1
= 8705 5
imp 8706 89
all 8707
imp 8708 89
= 8698 5
imp 8710 89
all 8711
imp 8712 89
imp 8709 8713
imp 8704 8714
* 1374 127
+ 8716 533
s 8717
+ 8718 1
= 8719 17
imp 8720 89
all 8721
imp 8722 89
= 8719 5
imp 8724 89
all 8725
imp 8726 89
imp 108 8727
imp 8723 8728
all 8729
s 232
spec 125 8731 942
spec 8730 235 8732
spec 8715 232 8733
+ 6394 226
+ 8735 1
= 8736 8504
imp 8737 89
all 8738
imp 8739 89
= 8680 8735
imp 8741 89
all 8742
imp 8743 89
+ 8695 1159
= 8698 8745
imp 8746 89
all 8747
imp 8748 89
+ 8745 1
= 8750 5
imp 8751 89
all 8752
imp 8753 89
imp 8754 8713
imp 8749 8755
spec 8730 7594 8732
spec 8756 235 8757
+ 6394 223
+ 8759 1
= 8760 8735
imp 8761 89
all 8762
imp 8763 89
= 8680 8759
imp 8765 89
all 8766
imp 8767 89
+ 8695 226
= 8698 8769
imp 8770 89
all 8771
imp 8772 89
+ 8769 1
= 8774 5
imp 8775 89
all 8776
imp 8777 89
imp 8778 8713
imp 8773 8779
+ 231 246
spec 8730 8781 8732
spec 8780 7594 8782
= 8731 8781
= 8679 1
imp 8785 8713
spec 110 8731 942
spec 8786 8781 8787
= 1 8759
addS 231 112
law 8790
refl 8781
law 8792
subst 8789 8781 8731 8791 8793
mp 8784 8788 8794
mp 8768 8783 8795
+ 6394 1
= 8797 6394
imp 8798 89
all 8799
imp 8800 89
+ 8695 1
= 8802 8695
imp 8803 89
all 8804
imp 8805 89
= 1158 5
imp 8807 89
all 8808
imp 8809 89
+ 8695 5
= 8774 8811
imp 8812 89
all 8813
imp 8814 89
imp 8810 8815
imp 8806 8816
+ 8716 1
= 8818 8716
imp 8819 89
all 8820
imp 8821 89
+ 8716 17
+ 8823 1
+ 8716 5
= 8824 8825
imp 8826 89
all 8827
imp 8828 89
imp 108 8829
imp 8822 8830
all 8831
* 2193 225
+ 8833 1
= 8834 112
imp 8835 89
all 8836
imp 8837 89
+ 8833 17
+ 8839 1
= 8840 135
imp 8841 89
all 8842
imp 8843 89
imp 108 8844
imp 8838 8845
all 8846
all 8847
spec 144 231 942
spec 8848 231 8849
spec 8832 246 8850
spec 8817 223 8851
spec 92 231 942
mp 8801 8852 8853
mp 230 8854 942
mp 8764 8796 8855
mp 8744 8758 8856
+ 984 1
= 8858 8504
imp 8859 89
all 8860
imp 8861 89
= 8736 984
imp 8863 89
all 8864
imp 8865 89
= 8750 8699
imp 8867 89
all 8868
imp 8869 89
+ 8699 1
= 8871 5
imp 8872 89
all 8873
imp 8874 89
imp 8875 8754
imp 8870 8876
+ 8716 1374
+ 8878 1
= 8879 17
imp 8880 89
all 8881
imp 8882 89
= 8879 5
imp 8884 89
all 8885
imp 8886 89
imp 108 8887
imp 8883 8888
all 8889
spec 125 7594 942
spec 8890 234 8891
spec 8877 235 8892
* 226 168
+ 8894 1
= 8895 984
imp 8896 89
all 8897
imp 8898 89
= 8736 8894
imp 8900 89
all 8901
imp 8902 89
* 1159 246
= 8750 8904
imp 8905 89
all 8906
imp 8907 89
+ 8904 1
= 8909 5
imp 8910 89
all 8911
imp 8912 89
imp 8913 8754
imp 8908 8914
spec 8890 7590 8891
spec 8915 234 8916
= 7594 7590
= 8735 1
imp 8919 8754
spec 110 7594 942
spec 8920 7590 8921
= 1 8894
mulS 223 5
law 8924
refl 7590
law 8926
subst 8923 7590 7594 8925 8927
mp 8918 8922 8928
mp 8903 8917 8929
= 1158 226
imp 8931 89
all 8932
imp 8933 89
= 1373 1159
imp 8935 89
all 8936
imp 8937 89
= 8909 1160
imp 8939 89
all 8940
imp 8941 89
imp 1660 8942
imp 8938 8943
= 8595 1374
imp 8945 89
all 8946
imp 8947 89
* 1374 17
+ 8949 1
= 8950 1375
imp 8951 89
all 8952
imp 8953 89
imp 108 8954
imp 8948 8955
all 8956
+ 2193 1
= 8958 112
imp 8959 89
all 8960
imp 8961 89
* 2193 17
+ 8963 1
= 8964 148
imp 8965 89
all 8966
imp 8967 89
imp 108 8968
imp 8962 8969
all 8970
all 8971
spec 157 223 942
spec 8972 223 8973
spec 8957 6 8974
spec 8944 1 8975
spec 92 223 942
mp 8934 8976 8977
mp 186 8978 942
mp 8899 8930 8979
mp 8866 8893 8980
= 235 235
spec 8860 17 942
mp 8982 8983 8621
intro 8984
mp 8862 8981 8985
mp 8740 8857 8986
mp 8694 8734 8987
= 235 232
= 8504 1
imp 8990 8709
spec 110 235 942
spec 8991 232 8992
= 1 8486
refl 232
law 8995
subst 8994 232 225 942 8996
subst 8990 225 232 8997 942
mp 8989 8993 8998
mp 8690 8988 8999
mp 8684 8685 9000
intro 9001
imp 204 89
spec 221 1 942
spec 220 5 9004
mp 9003 9005 942
mp 186 9002 9006
intro 9007
dne 9008
intro 9009
intro 9010
intro 9011
gen 9012
gen 9013
gen 9014
gen 9015
gen 9016
gen 9017
mp 245 8678 9018
intro 9019
spec 209 5 4995
imp 640 632
spec 206 5 942
spec 9022 1 9023
mp 200 9024 942
mp 204 9021 9025
spec 7904 1 7905
subst 394 1 5 942 5014
mp 104 9027 9028
mp 108 942 9029
intro 9030
mp 443 9026 9031
intro 9032
gen 9033
gen 9034
mp 222 9020 9035
intro 9036
spec 1673 1 1674
spec 4754 5 9038
spec 2086 1 2087
mp 108 9040 942
mp 187 9041 942
mp 186 9039 9042
mp 204 9043 942
mp 1655 1656 9044
intro 9045
dne 9046
intro 9047
intro 9048
gen 9049
gen 9050
mp 215 9037 9051
intro 9052
mp 192 7305 942
= 224 112
imp 9055 89
all 9056
imp 9057 89
spec 9056 1 942
+ 223 5
= 9060 1
= 1 133
refl 135
law 9063
subst 9062 135 17 942 9064
subst 2921 17 135 9065 2928
= 9060 128
+ 51 1364
+ 112 193
+ 127 6
= 1 9070
= 9070 1
+ 112 341
+ 127 3272
= 9074 1
+ 51 113
+ 51 1145
= 9077 341
spec 3511 1 3512
refl 9076
law 9080
subst 9078 113 1364 9079 9081
+ 127 341
+ 51 128
= 9083 9084
spec 3523 51 3524
spec 9085 1 9086
subst 9075 9076 9068 9082 9087
= 9070 128
refl 9069
law 9090
subst 9089 193 341 5787 9091
subst 9072 9073 9068 9088 9092
subst 9071 9069 9068 9093 9091
+ 3916 1
+ 3253 5
= 9096 1
+ 3253 1
= 9098 9084
spec 5171 112 5172
spec 9099 1 9100
subst 9097 9076 9068 9082 9101
= 9060 13
refl 357
law 9104
subst 9103 246 3916 4142 9105
subst 9061 9095 9068 9102 9106
subst 9061 9068 9069 9094 9107
subst 9067 193 5 6543 9108
subst 9061 135 17 9066 9109
mp 4749 9059 9110
intro 9111
mp 9058 942 9112
intro 9113
gen 9114
mp 196 9054 9115
intro 9116
dne 9117
mp 4752 942 9118
intro 9119
= 112 1
= 112 113
= 1 4128
refl 5743
law 9124
subst 9123 5743 17 6159 9125
subst 9122 0 1 7312 9126
subst 9121 25 5 942 9127
mp 37 942 9128
intro 9129
dne 9130
mp 4752 942 9131
intro 9132
mp 192 9120 9133
intro 9134
dne 9135
mp 4752 942 9136
intro 9137
gen 9138
mp 107 942 9139
intro 9140
dne 9141
intro 9142
intro 9143
gen 9144
gen 9145
mp 211 9053 9146
intro 9147
= 8 168
imp 9149 89
all 9150
imp 9151 89
imp 527 9152
all 9153
imp 206 9154
all 9155
imp 97 89
imp 9157 7675
all 9158
ind 206
mp 97 942 4760
intro 9161
dne 9162
intro 9163
gen 9164
mp 9159 9160 9165
= 25 246
imp 9167 89
all 9168
imp 9169 89
spec 175 1 942
spec 174 17 9171
imp 7732 700
spec 9173 1 942
= 224 6
imp 9175 89
all 9176
imp 9177 89
imp 872 9178
spec 175 17 942
spec 9179 1 9180
mp 121 9181 942
subst 1670 193 5 6543 9182
mp 4752 942 9183
intro 9184
mp 640 9174 9185
mp 632 9172 9186
subst 7728 193 5 6543 9187
mp 9170 942 9188
intro 9189
gen 9190
mp 196 9054 9191
intro 9192
dne 9193
mp 9152 942 9194
intro 9195
spec 97 6 942
subst 7658 0 1 7312 9197
mp 9152 942 9198
intro 9199
mp 192 9196 9200
intro 9201
dne 9202
intro 9203
gen 9204
intro 9205
gen 9206
mp 9156 9166 9207
mp 207 9148 9208
intro 9209
= 193 0
imp 9211 89
= 6 193
imp 9213 89
all 9214
imp 9215 89
imp 9212 9216
imp 198 9217
all 9218
= 0 0
imp 9220 89
= 0 193
imp 9222 89
all 9223
imp 9224 89
imp 9221 9225
ind 198
mp 9220 942 8136
intro 9228
dne 9229
intro 9230
mp 9226 9227 9231
= 193 193
spec 9214 1 942
refl 193
law 9235
mp 9233 9234 9236
intro 9237
intro 9238
intro 9239
gen 9240
mp 9219 9232 9241
mp 199 9210 9242
intro 9243
mp 186 9039 942
spec 110 1 942
spec 109 5 9246
subst 2117 5 1 942 2119
mp 394 9247 9248
mp 204 9245 9249
mp 1655 1656 9250
intro 9251
intro 9252
gen 9253
gen 9254
mp 190 9244 9255
intro 9256
nz 1
law 9258
+ 5 193
= 9260 5741
+ 1 6
= 9262 5773
= 6 0
imp 9263 9264
+ 1 168
= 9266 13
= 168 5
imp 9267 9268
all 9269
spec 46 193 942
spec 9270 0 9271
spec 9265 5 9272
+ 17 6
= 9274 1
= 1 5743
refl 5741
law 9277
subst 9276 5741 5 5747 9278
subst 5719 5 5741 9279 942
+ 17 3272
= 9281 1
+ 17 341
= 9283 5729
spec 3364 51 3365
spec 9284 1 9285
subst 9282 4608 5716 5727 9286
= 9274 25
refl 9260
law 9289
subst 9288 193 341 5787 9290
subst 9275 4607 5716 9287 9291
subst 9275 5716 7 5762 9292
subst 9275 7 5741 9280 9293
mp 9261 9273 9294
mp 9211 9259 9295
mp 89 942 9296
intro 9297
gen 9298
mp 179 942 9299
intro 9300
dne 9301
intro 9302
gen 9303
mp 182 9257 9304
intro 9305
spec 8013 1 942
+ 246 5
= 9308 193
= 1 135
refl 25
law 9311
subst 9310 25 5 942 9312
subst 2117 5 25 9313 2119
= 9308 1
+ 51 42
s 25
s 135
= 1 9318
= 9318 1
+ 42 51
+ 5 112
+ 9322 51
= 9323 1
+ 1 5720
spec 4609 17 4611
+ 1 5738
+ 5 4124
= 9328 8
refl 9327
law 9330
subst 9329 5738 5720 6154 9331
+ 9322 1
= 9333 3362
spec 22 17 3053
spec 9334 51 9335
subst 9324 9327 9325 9332 9336
subst 9324 9325 9316 9326 9337
s 42
= 1 9323
+ 42 0
s 9341
+ 9322 0
s 9343
= 9344 193
add0 42
law 9346
refl 9342
law 9348
subst 9345 9341 42 9347 9349
addS 42 0
law 9351
subst 9324 9342 9339 9350 9352
refl 9321
law 9354
subst 9340 9321 9339 9353 9355
= 9318 193
spec 1365 1 1366
refl 9317
law 9359
subst 9357 25 42 9358 9360
subst 9320 9339 9321 9356 9361
subst 9320 9321 9316 9338 9362
subst 9319 9317 9316 9363 9360
+ 3916 5
= 9365 1
+ 51 135
= 9367 341
refl 5729
law 9369
subst 9368 25 42 9358 9370
= 9095 9076
spec 5171 17 5172
spec 9372 1 9373
subst 9366 5729 9316 9371 9374
= 9308 13
refl 169
law 9377
subst 9376 168 5720 6169 9378
subst 9315 5728 9316 9375 9379
subst 9315 9316 9317 9364 9380
subst 9309 25 5 9314 9381
mp 170 9307 9382
intro 9383
mp 8015 942 9384
intro 9385
gen 9386
mp 107 942 9387
intro 9388
dne 9389
intro 9390
gen 9391
gen 9392
mp 176 9306 9393
intro 9394
spec 130 1 942
+ 113 5
= 9397 18
= 3839 113
= 1145 112
imp 9399 9400
= 954 8
= 953 5
imp 9402 9403
all 9404
spec 40 113 942
spec 9405 17 9406
spec 9401 5 9407
+ 1145 17
= 9409 1
+ 1 9322
+ 133 5
= 1 9412
= 9412 1
+ 17 127
+ 9415 5
= 9416 1
+ 5 1364
spec 32 112 3380
+ 17 1145
= 9420 25
refl 3362
law 9422
subst 9421 113 1364 9079 9423
+ 9415 1
+ 17 128
= 9425 9426
spec 3010 112 3011
spec 9427 1 9428
subst 9417 3362 9418 9424 9429
subst 9417 9418 9411 9419 9430
= 9412 13
spec 3511 5 3512
refl 159
law 9434
subst 9432 135 9322 9433 9435
subst 9414 9333 9411 9431 9436
subst 9413 159 9411 9437 9435
+ 1364 5
+ 5 127
+ 9440 17
= 9441 1
+ 1 135
+ 5 133
= 9444 8
refl 9443
law 9446
subst 9445 135 9322 9433 9447
+ 9440 1
= 9449 3532
spec 22 112 3053
spec 9450 5 9451
subst 9442 9443 9411 9448 9452
= 9409 42
refl 9397
law 9455
subst 9454 113 1364 9079 9456
subst 9410 9439 9411 9453 9457
subst 9410 9411 159 9438 9458
subst 9410 159 18 942 9459
mp 9398 9408 9460
mp 114 9396 9461
intro 9462
mp 132 942 9463
intro 9464
gen 9465
mp 162 942 9466
intro 9467
dne 9468
intro 9469
gen 9470
gen 9471
gen 9472
mp 167 9395 9473
intro 9474
* 225 112
+ 9476 1
= 9477 146
imp 9478 89
all 9479
imp 9480 89
* 533 127
+ 9482 1
= 9483 9476
imp 9484 89
all 9485
imp 9486 89
+ 3747 3618
+ 9476 9488
= 9489 146
spec 9485 9488 942
+ 3772 64
+ 9482 9492
= 9493 4265
= 1 2890
refl 792
law 9496
subst 9495 792 127 942 9497
subst 2393 127 792 9498 2395
* 2890 5
+ 3772 9500
+ 9482 9501
* 2890 1
= 9502 9503
= 1 1145
refl 113
law 9506
subst 9505 113 17 942 9507
subst 2921 17 113 9508 2928
= 9502 1
+ 3747 3887
+ 2934 9511
+ 64 9512
* 792 113
* 2890 1145
= 1 9515
= 9515 1
+ 5 225
* 9518 1364
+ 17 533
* 9520 9440
= 9521 1
+ 64 3747
+ 2934 3887
+ 9523 9524
+ 3771 3772
* 127 533
+ 2953 9527
+ 9526 9528
= 9529 1
+ 3747 9524
+ 64 9531
+ 3772 9528
+ 3771 9533
= 9534 3790
+ 3772 2980
+ 2953 5156
= 9536 9537
spec 6213 2934 6214
spec 9538 3887 9539
refl 9532
law 9541
subst 9535 9531 9512 9540 9542
+ 9526 1
+ 3771 5156
= 9544 9545
spec 3907 3747 3908
spec 9546 9524 9547
subst 9530 9532 9513 9543 9548
* 5 1364
* 225 1364
+ 9550 9551
* 17 9440
* 533 9440
+ 9553 9554
= 9555 1
+ 9523 9551
+ 9526 9554
= 9558 9544
= 9554 1
+ 3269 9476
+ 3591 9482
= 9562 1
+ 2934 9476
+ 2953 9482
= 9565 2980
spec 3598 112 3599
refl 9564
law 9568
subst 9566 9476 3887 9567 9569
+ 1 9482
= 9562 9571
refl 9561
law 9573
subst 9572 3269 2934 3600 9574
subst 9563 9564 9524 9570 9575
* 533 8
+ 3591 3597
= 9577 9578
* 477 8
* 477 5
+ 9581 6357
= 9580 9582
all 9583
spec 74 225 942
spec 9584 1 9585
spec 9579 112 9586
subst 9560 9561 9524 9576 9587
refl 9557
law 9589
subst 9559 9551 9524 9588 9590
+ 1 9554
= 9555 9592
= 9553 1
+ 59 3747
+ 69 3772
= 9596 6033
refl 9595
law 9598
subst 9597 59 64 5216 9599
spec 3121 1 3122
spec 72 112 9601
subst 9594 9595 9523 9600 9602
refl 9552
law 9604
subst 9593 9550 9523 9603 9605
subst 9556 9557 9525 9591 9606
* 9520 1
+ 70 3597
= 9608 9609
* 135 1
+ 382 59
= 9611 9612
all 9613
spec 80 5 942
spec 9614 225 9615
spec 9610 1364 9616
subst 9522 9552 9525 9607 9617
subst 9522 9525 9513 9549 9618
* 9518 113
* 9520 1145
= 9621 9608
refl 9620
law 9623
subst 9622 113 1364 9079 9624
* 1 1145
= 9515 9626
spec 3215 5 3216
refl 9514
law 9629
subst 9627 792 9518 9628 9630
subst 9517 9620 9519 9625 9631
subst 9517 9519 9513 9619 9632
subst 9516 9514 9513 9633 9630
+ 2934 3747
+ 64 9635
+ 3887 9636
+ 2953 3772
+ 3771 9638
+ 9527 9639
= 9640 1
+ 3887 9635
+ 64 9642
+ 9527 9638
+ 3771 9644
= 9645 3790
= 9644 1
+ 3887 3747
+ 2934 9648
+ 9527 3772
+ 2953 9650
= 9651 2980
+ 9527 1
+ 1 9527
= 9653 9654
spec 15 3887 942
spec 9655 3747 9656
refl 9649
law 9658
subst 9652 9648 9511 9657 9659
+ 9527 2980
+ 2953 9653
= 9661 9662
* 225 477
+ 9664 8
+ 9664 1
+ 5 9666
= 9665 9667
all 9668
spec 34 3887 942
spec 9669 2934 9670
spec 9663 3747 9671
subst 9647 9649 9512 9660 9672
refl 9643
law 9674
subst 9646 9642 9512 9673 9675
+ 9527 3790
+ 3771 9653
= 9677 9678
spec 9669 64 9670
spec 9679 9635 9680
subst 9641 9643 9513 9676 9681
* 792 1
+ 3747 9683
+ 3887 9684
+ 9527 9501
= 9686 9653
= 9501 1
+ 64 2934
+ 3747 9689
+ 3771 2953
+ 3772 9691
= 9692 1
+ 3747 2934
+ 64 9694
+ 3772 2953
+ 3771 9696
= 9697 3790
spec 6034 2934 6035
refl 9695
law 9700
subst 9698 9694 9635 9699 9701
+ 3772 3790
= 9703 9545
spec 6213 64 6214
spec 9704 2934 9705
subst 9693 9695 9636 9702 9706
= 9501 5156
= 9500 1
* 9518 1
* 9520 5
= 9711 1
+ 59 3269
+ 69 3591
= 9714 1
+ 64 3269
+ 3771 3591
= 9717 3790
refl 9716
law 9719
subst 9718 3269 2934 3600 9720
= 9714 3604
refl 9713
law 9723
subst 9722 59 64 5216 9724
subst 9715 9716 9689 9721 9725
spec 9610 1 9616
subst 9712 9713 9689 9726 9727
= 9500 64
refl 9683
law 9730
subst 9729 792 9518 9628 9731
subst 9709 9710 9689 9728 9732
refl 9684
law 9734
subst 9708 9683 9689 9733 9735
subst 9688 9690 9636 9707 9736
refl 9685
law 9738
subst 9687 9684 9636 9737 9739
+ 1 9501
= 9502 9741
+ 9476 9684
refl 9743
law 9744
subst 9742 9476 3887 9567 9745
subst 9510 9685 9637 9740 9746
subst 9510 9637 9513 9682 9747
subst 9510 9513 9514 9634 9748
subst 9504 113 17 9509 9749
subst 9494 792 127 9499 9750
mp 9490 9491 9751
intro 9752
mp 9487 942 9753
intro 9754
gen 9755
mp 116 942 9756
intro 9757
dne 9758
mp 9481 942 9759
intro 9760
gen 9761
mp 131 942 9762
intro 9763
dne 9764
intro 9765
intro 9766
gen 9767
gen 9768
gen 9769
gen 9770
mp 158 9475 9771
intro 9772
+ 225 112
+ 9774 1
= 9775 133
imp 9776 89
all 9777
imp 9778 89
+ 533 127
+ 9780 1
= 9781 9774
imp 9782 89
all 9783
imp 9784 89
+ 9774 8
= 9786 133
spec 9783 8 942
+ 9780 18
= 9789 1364
+ 2890 1
= 9789 9791
= 9789 1
+ 112 225
+ 5 9794
+ 1 9795
+ 792 113
+ 2890 1145
= 1 9798
= 9798 1
+ 9518 1364
+ 9520 9440
= 9802 1
+ 1 9794
+ 5 9804
spec 32 9794 3380
+ 225 1364
+ 5 9807
+ 533 9440
+ 17 9809
= 9810 25
= 9809 1
+ 1 9774
+ 5 9780
= 9814 8
spec 3215 112 3216
refl 9813
law 9817
subst 9815 9774 9794 9816 9818
+ 533 8
+ 5 1050
= 9820 9821
+ 477 8
+ 5 1065
= 9823 9824
all 9825
spec 34 225 942
spec 9826 1 9827
spec 9822 112 9828
subst 9812 9813 9804 9819 9829
refl 9808
law 9831
subst 9811 9807 9804 9830 9832
+ 9520 1
+ 17 1050
= 9834 9835
spec 3010 225 3011
spec 9836 1364 9837
subst 9803 9808 9805 9833 9838
subst 9803 9805 9796 9806 9839
+ 9518 113
+ 9520 1145
= 9842 9834
refl 9841
law 9844
subst 9843 113 1364 9079 9845
+ 1 1145
= 9798 9847
refl 9797
law 9849
subst 9848 792 9518 9628 9850
subst 9800 9841 9801 9846 9851
subst 9800 9801 9796 9840 9852
subst 9799 9797 9796 9853 9850
+ 9794 13
+ 127 533
+ 9856 390
= 9857 1
+ 1 9518
+ 112 9859
+ 5 9520
+ 127 9861
= 9862 1
+ 112 9518
+ 1 9864
+ 127 9520
+ 5 9866
= 9867 8
+ 127 25
= 9869 9426
spec 3523 5 3524
spec 9870 225 9871
refl 9865
law 9873
subst 9868 9864 9795 9872 9874
spec 3533 9518 3534
subst 9863 9865 9796 9875 9876
+ 225 13
+ 112 9878
+ 533 390
+ 127 9880
= 9881 128
= 9880 1
+ 1 792
+ 5 2890
= 9885 8
refl 9884
law 9887
subst 9886 792 9518 9628 9888
spec 9822 5 9828
subst 9883 9884 9859 9889 9890
refl 9879
law 9892
subst 9882 9878 9859 9891 9893
+ 9856 1
+ 127 1050
= 9895 9896
+ 792 1
= 9898 3520
all 9899
spec 23 112 942
spec 9900 225 9901
spec 9897 13 9902
subst 9858 9879 9860 9894 9903
subst 9858 9860 9796 9877 9904
+ 9794 8
+ 9856 18
= 9907 9895
refl 9906
law 9909
subst 9908 8 13 3322 9910
+ 1 18
= 9789 9912
refl 9786
law 9914
subst 9913 9774 9794 9816 9915
subst 9793 9906 9855 9911 9916
subst 9793 9855 9796 9905 9917
subst 9793 9796 9797 9854 9918
subst 9792 113 17 9509 9919
subst 9790 792 127 9499 9920
mp 9787 9788 9921
intro 9922
mp 9785 942 9923
intro 9924
gen 9925
mp 116 942 9926
intro 9927
dne 9928
mp 9779 942 9929
intro 9930
gen 9931
mp 131 942 9932
intro 9933
dne 9934
intro 9935
intro 9936
gen 9937
gen 9938
gen 9939
gen 9940
mp 145 9773 9941
intro 9942
= 3531 17
spec 7927 8 942
+ 225 18
= 9946 1
= 9946 13
= 1 953
subst 9949 1145 112 942 1152
refl 112
law 9951
subst 4951 112 1145 9950 9952
+ 1 9440
+ 953 5
= 1 9955
= 9955 1
+ 1361 5
= 9958 1
+ 5 3057
spec 32 127 3380
+ 17 792
= 9962 25
spec 3287 1 3288
refl 3532
law 9965
subst 9963 128 3057 9964 9966
+ 1361 1
+ 17 1038
= 9968 9969
spec 3010 127 3011
spec 9970 1 9971
subst 9959 3532 9960 9967 9972
subst 9959 9960 9954 9961 9973
= 9955 13
spec 3287 5 3288
refl 3839
law 9977
subst 9975 1145 9440 9976 9978
subst 9957 9449 9954 9974 9979
subst 9956 3839 9954 9980 9978
+ 127 13
+ 225 390
= 9983 1
+ 5 953
= 9985 8
refl 9847
law 9987
subst 9986 1145 9440 9976 9988
all 9822
spec 34 127 942
spec 9990 1 9991
spec 3522 5 9992
subst 9984 9847 9954 9989 9993
= 9946 1038
refl 3531
law 9996
subst 9995 8 13 3322 9997
subst 9947 9982 9954 9994 9998
subst 9947 9954 3839 9981 9999
subst 9948 1145 112 9953 10000
subst 9947 113 17 9509 10001
mp 9944 9945 10002
intro 10003
mp 7929 942 10004
intro 10005
gen 10006
mp 116 942 10007
intro 10008
dne 10009
mp 2541 942 10010
intro 10011
gen 10012
mp 116 942 10013
intro 10014
dne 10015
intro 10016
intro 10017
gen 10018
gen 10019
gen 10020
mp 126 9943 10021
intro 10022
= 5741 1
spec 106 0 942
= 5743 1
subst 10026 5 1 942 5747
mp 10024 10025 10027
intro 10028
intro 10029
gen 10030
gen 10031
mp 111 10023 10032
intro 10033
= 5768 193
spec 100 51 942
= 1 6
subst 10037 193 341 5787 9236
subst 5772 341 193 10038 5770
mp 10035 10036 10039
intro 10040
gen 10041
mp 103 10034 10042
intro 10043
spec 95 1 942
spec 3 1 942
mp 3 10045 10046
intro 10047
gen 10048
mp 98 10044 10049
intro 10050
= 5773 1
spec 90 0 942
mp 10052 10053 5777
intro 10054
gen 10055
mp 93 10051 10056
intro 10057
* 69 193
* 5 193
* 17 10060
= 10059 10061
imp 84 10062
all 10063
* 59 0
* 1 0
* 5 10066
= 10065 10067
ind 84
* 69 0
= 10070 1
* 5 0
* 17 0
= 10073 70
= 1 10072
mul0 1
law 10076
refl 10066
law 10078
subst 10075 10066 0 10077 10079
refl 10072
law 10081
subst 10074 0 10066 10080 10082
= 1 10073
mul0 5
law 10085
subst 10084 10072 0 10086 10082
subst 7306 10072 10067 10083 10087
mul0 59
law 10089
subst 10071 0 10067 10088 10090
mp 10068 10069 10091
* 685 6
= 10093 1
+ 82 69
* 685 5
+ 10096 685
= 10097 1
+ 83 69
+ 6465 685
= 10100 1
+ 59 5
* 17 10102
+ 69 17
* 112 10104
= 10105 382
* 17 6
= 1 10107
mulS 5 1
law 10109
refl 10060
law 10111
subst 10108 10060 10102 10110 10112
refl 10103
law 10114
subst 10106 10102 10060 10113 10115
= 1 10105
+ 69 1
* 112 10118
+ 6465 382
= 10119 10120
spec 3975 59 3976
spec 10121 5 10122
subst 10117 10103 10099 10123 10115
subst 10101 10103 10061 10116 10124
= 10097 5521
refl 10095
law 10127
subst 10126 82 83 942 10128
subst 10098 10099 10061 10125 10129
mulS 69 1
law 10131
subst 10094 10095 10061 10130 10132
intro 10133
gen 10134
mp 10064 10092 10135
gen 10136
gen 10137
mp 87 10058 10138
intro 10139
+ 112 17
* 10141 5
= 10142 1
* 1 18
* 5 10141
= 10145 1
+ 5124 64
+ 3747 3771
= 10148 1
+ 70 64
+ 148 3771
+ 148 1
= 10151 10152
spec 66 1 942
spec 65 5 10154
refl 10150
law 10156
subst 10153 64 59 10155 10157
+ 1 3771
= 10148 10159
spec 65 17 10154
refl 10147
law 10162
subst 10160 5124 70 10161 10163
subst 10149 10150 77 10158 10164
* 5 113
+ 3747 59
= 10166 10167
spec 73 17 3158
spec 10168 5 10169
subst 10146 10147 77 10165 10170
* 10141 1
* 1 10141
= 10172 10173
spec 66 18 942
spec 10174 1 10175
subst 10143 10144 77 10171 10176
gen 10177
gen 10178
gen 10179
mp 81 10140 10180
intro 10181
* 17 9260
* 17 193
+ 69 10184
= 10183 10185
imp 72 10186
all 10187
* 5 5773
+ 59 10072
= 10189 10190
ind 72
* 17 5741
= 10193 1
= 69 1
+ 59 0
+ 69 0
= 10197 10118
refl 10196
law 10199
subst 10198 0 10072 10087 10200
= 1 10197
add0 59
law 10203
subst 10202 10196 59 10204 10200
subst 10195 10196 10190 10201 10205
= 10193 70
refl 10189
law 10208
subst 10207 5773 1 5777 10209
subst 10194 59 10190 10206 10210
mp 10191 10192 10211
* 112 9274
= 10213 1
* 17 9
s 18
* 112 10216
= 10217 1
+ 68 17
* 112 18
+ 10220 112
= 10221 1
+ 71 17
+ 685 148
+ 10224 112
= 10225 1
+ 70 17
+ 69 10227
+ 148 112
+ 685 10229
+ 685 1
= 10230 10231
* 112 6
= 1 10233
mulS 17 1
law 10235
refl 10184
law 10237
subst 10234 10184 10227 10236 10238
refl 10228
law 10240
subst 10232 10227 10184 10239 10241
+ 10224 1
+ 685 10152
= 10243 10244
+ 3742 5
+ 10246 1
+ 3742 8
= 10247 10248
all 10249
spec 23 69 942
spec 10250 70 10251
spec 10245 17 10252
subst 10226 10228 10185 10242 10253
= 10221 1364
refl 10219
law 10256
subst 10255 68 71 942 10257
subst 10222 10223 10185 10254 10258
mulS 17 8
law 10260
subst 10218 10219 10185 10259 10261
= 10213 382
addS 5 1
law 10264
refl 10183
law 10266
subst 10263 9260 9 10265 10267
subst 10214 10215 10185 10262 10268
intro 10269
gen 10270
mp 10188 10212 10271
gen 10272
gen 10273
mp 75 10182 10274
intro 10275
= 10060 7333
imp 65 10277
all 10278
= 10066 48
ind 65
= 10072 1
* 0 5
= 1 10283
spec 49 1 942
refl 48
law 10286
subst 10284 48 0 10285 10287
subst 10282 0 48 10288 10077
mp 10280 10281 10289
= 10107 1
= 10104 1
+ 64 5
* 6 17
= 1 10294
spec 62 1 942
spec 61 5 10296
refl 7333
law 10298
subst 10295 7333 10293 10297 10299
= 10104 42
refl 10102
law 10302
subst 10301 59 64 942 10303
subst 10292 10293 7333 10300 10304
subst 10291 10102 7333 10305 10110
intro 10306
gen 10307
mp 10279 10290 10308
gen 10309
mp 67 10276 10310
intro 10311
* 6 193
+ 10060 193
= 10313 10314
imp 61 10315
all 10316
+ 10066 0
= 7475 10318
ind 61
= 7479 1
+ 10072 0
= 1 10322
add0 10066
law 10324
refl 10318
law 10326
subst 10323 10318 10066 10325 10327
subst 7306 10066 10318 10328 10080
subst 10321 0 10318 10329 7483
mp 10319 10320 10330
* 168 6
= 10332 1
+ 5998 168
= 10334 1
+ 60 6
+ 69 5
+ 10337 168
= 10338 1
+ 60 5
s 10340
+ 10337 17
s 10342
= 10343 1
+ 10102 1
s 10345
+ 10104 5
s 10347
= 10348 1
+ 10102 193
+ 10104 6
= 10351 9262
refl 10350
law 10353
subst 10352 10102 10060 10113 10354
= 1 10351
addS 10102 1
law 10357
subst 10356 10350 10346 10358 10354
subst 10349 10350 10314 10355 10359
= 10343 193
+ 10337 1
+ 10118 5
= 10362 10363
+ 775 1
+ 10231 5
= 10365 10366
all 10367
spec 29 59 942
spec 10368 1 10369
spec 10364 5 10370
refl 10341
law 10372
subst 10361 10340 10345 10371 10373
subst 10344 10346 10314 10360 10374
addS 60 5
law 10376
subst 10339 10341 10314 10375 10377
= 10334 9266
subst 10379 58 60 942 7609
subst 10335 10336 10314 10378 10380
mulS 6 1
law 10382
subst 10333 7607 10314 10381 10383
intro 10384
gen 10385
mp 10317 10331 10386
gen 10387
mp 63 10312 10388
intro 10389
* 51 193
= 10391 193
imp 56 10392
all 10393
* 51 0
= 10395 0
ind 56
mul0 51
law 10398
mp 10396 10397 10399
* 51 6
= 10401 1
+ 55 51
+ 342 51
= 10404 1
+ 55 0
s 10406
+ 342 0
s 10408
= 10409 1
s 55
= 343 193
refl 10411
law 10413
subst 10412 55 1 942 10414
= 10409 193
add0 55
law 10417
refl 10407
law 10419
subst 10416 10406 55 10418 10420
subst 10410 10411 193 10415 10421
addS 55 0
law 10423
subst 10405 10407 193 10422 10424
mulS 51 1
law 10426
subst 10402 10403 193 10425 10427
intro 10428
gen 10429
mp 10394 10400 10430
mp 57 10390 10431
intro 10432
= 3104 1
+ 10066 1
+ 10072 5
= 10436 1
= 10436 13
refl 10435
law 10439
subst 10438 10066 0 10077 10440
subst 10437 2 1 10046 10441
mulS 1 0
law 10443
subst 10434 10435 1 10442 10444
gen 10445
mp 54 10433 10446
intro 10447
* 0 193
= 10449 0
imp 49 10450
all 10451
* 0 0
= 10453 0
ind 49
mul0 0
law 10456
mp 10454 10455 10457
* 0 6
= 10459 1
+ 48 0
+ 10283 0
= 10462 1
add0 48
law 10464
subst 10463 48 0 942 10465
mulS 0 1
law 10467
subst 10460 10461 0 10466 10468
intro 10469
gen 10470
mp 10452 10458 10471
mp 50 10448 10472
intro 10473
= 113 25
imp 10475 8474
= 128 8
= 127 5
imp 10477 10478
all 10479
spec 40 17 942
spec 10480 5 10481
spec 10476 1 10482
= 135 1
= 9322 1
spec 14 5 5769
subst 10485 13 8 10486 942
subst 10484 42 8 10487 9358
mp 36 10483 10488
intro 10489
gen 10490
gen 10491
gen 10492
mp 47 10474 10493
intro 10494
+ 17 193
= 10496 9260
imp 10497 37
imp 38 10498
all 10499
= 5741 5773
imp 10501 104
ind 38
subst 10026 5773 1 5777 942
subst 2083 5741 1 10504 9279
intro 10505
mp 10502 10503 10506
= 9317 9
inj 25 8
law 10509
+ 112 6
= 10511 1
subst 10512 9260 9 10265 942
= 1 10511
addS 17 1
law 10515
refl 10496
law 10517
subst 10514 10496 9317 10516 10518
subst 9320 10496 9 10513 10519
mp 10508 10510 10520
mp 36 942 10521
intro 10522
intro 10523
gen 10524
mp 10500 10507 10525
gen 10526
gen 10527
mp 41 10495 10528
intro 10529
+ 112 18
= 10531 1
+ 10141 5
= 10533 1
+ 390 1
+ 17 112
+ 10536 1
= 10537 3817
spec 3010 17 3011
spec 10538 1 10539
= 10533 13
spec 1365 5 1366
refl 19
law 10543
subst 10541 18 390 10542 10544
subst 10534 10535 31 10540 10545
= 1 10533
+ 10141 1
= 10548 3816
spec 3841 5 3842
spec 10549 1 10550
subst 10547 19 20 10551 10544
subst 10532 19 31 10546 10552
gen 10553
gen 10554
gen 10555
mp 35 10530 10556
intro 10557
+ 17 13
+ 135 17
= 1 10560
spec 3841 1 3842
spec 3009 5 10562
refl 26
law 10564
subst 10561 26 10559 10563 10565
= 10531 113
refl 20
law 10568
subst 10567 8 13 3322 10569
subst 10532 10559 26 10566 10570
subst 10534 20 26 10571 10551
gen 10572
gen 10573
gen 10574
mp 30 10558 10575
intro 10576
+ 18 193
+ 17 9260
= 10578 10579
imp 21 10580
all 10581
+ 8 0
+ 5 5773
= 10583 10584
ind 21
+ 18 0
= 10587 1
= 18 25
= 1 5741
refl 5773
law 10591
subst 10590 5773 1 5777 10592
refl 8
law 10594
subst 10589 1 5773 10593 10595
add0 8
law 10597
subst 10588 8 10584 10596 10598
mp 10585 10586 10599
+ 10141 6
= 10601 1
s 19
s 10533
= 10604 1
s 20
s 10531
= 10607 1
+ 17 9
+ 112 10216
= 10610 113
= 1 9274
subst 10612 9260 9 10265 9290
refl 10609
law 10614
subst 10611 9 9260 10613 10615
= 1 10610
addS 17 8
law 10618
subst 10617 10609 10606 10619 10615
subst 10608 10609 10579 10616 10620
= 10604 193
refl 10603
law 10623
subst 10622 19 20 942 10624
subst 10605 10606 10579 10621 10625
addS 18 1
law 10627
subst 10602 10603 10579 10626 10628
intro 10629
gen 10630
mp 10582 10600 10631
gen 10632
gen 10633
mp 24 10577 10634
intro 10635
= 9260 5711
imp 14 10637
all 10638
= 5773 2
ind 14
+ 0 5
= 1 10642
refl 2
law 10644
subst 10643 2 1 10046 10645
subst 10024 1 2 10646 5777
mp 10640 10641 10647
= 10216 1
s 13
= 1 5714
spec 11 1 942
spec 10 5 10652
subst 10651 5711 10650 10653 5789
= 10216 193
refl 9
law 10656
subst 10655 8 13 942 10657
subst 10649 10650 5711 10654 10658
subst 9275 9 5711 10659 10265
intro 10660
gen 10661
mp 10639 10648 10662
gen 10663
mp 16 10636 10664
intro 10665
+ 6 193
s 9260
= 10667 10668
imp 10 10669
all 10670
+ 193 0
= 10672 5774
ind 10
+ 6 0
= 10675 1
subst 9213 1 5773 10593 9236
add0 193
law 10678
subst 10676 193 5774 10677 10679
mp 10673 10674 10680
+ 168 6
= 10682 1
s 7
s 5717
= 10685 1
s 9
s 10216
= 10688 193
refl 10687
law 10690
subst 10689 9 9260 10613 10691
= 10685 193
refl 10684
law 10694
subst 10693 7 9 942 10695
subst 10686 10687 10668 10692 10696
addS 6 1
law 10698
subst 10683 10684 10668 10697 10699
intro 10700
gen 10701
mp 10671 10681 10702
gen 10703
mp 12 10666 10704
intro 10705
+ 0 193
= 10707 193
imp 3 10708
all 10709
+ 0 0
= 10711 0
ind 3
add0 0
law 10714
mp 10712 10713 10715
+ 0 6
= 10717 1
s 2
s 10642
= 10720 193
refl 10719
law 10722
subst 10721 2 1 942 10723
addS 0 1
law 10725
subst 10718 10719 193 10724 10726
intro 10727
gen 10728
mp 10710 10716 10729
mp 4 10706 10730"
run_cmd UniformMeta.Checked.install ``target ``certificate `UniformReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ UniformKernel.Derives .pa [] target :=
  (UniformKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : UniformKernel.Env) : UniformKernel.Holds ρ target :=
  UniformKernel.accept_sound verified ρ
theorem paConsistent : ¬ UniformKernel.Derives .pa [] .bot := UniformKernel.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (((((∀ n1 : Nat, (((((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n4) → False)) → False) → (((∀ n7 : Nat, (((n4 * n7) = n0) → False)) → False) → False)) → False) → (n6 = (n5 + n4))) → (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n4) → False)) → False) → (((∀ n7 : Nat, (((n4 * n7) = n0) → False)) → False) → False)) → False) → False) → (n6 = n5)) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n5)) → False)) → False) → False)) → False) → (((n5 = n4) → False) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → (((((∀ n6 : Nat, (((n3 * n6) = n0) → False)) → False) → ((n5 = (n4 + n3)) → False)) → False) → False)) → False)))))))) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ n0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ n0) * n2))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → False)) → False) → ((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False))) → ((((((((∀ n0 : Nat, (((((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = 0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n5)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((n3 * n6) = 0) → False)) → False) → False)) → False) → (n5 = (n4 + n3))) → (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((n3 * n6) = 0) → False)) → False) → False)) → False) → False) → (n5 = n4)) → False)) → False))))))) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n0 : Nat, ((((Nat.succ 0) + n0) = 0) → False)) → False) → (((∀ n0 : Nat, (((∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = 0) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + n4)) → False)) → False) → False)) → False) → (((n4 = n3) → False) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → (((((∀ n5 : Nat, (((n2 * n5) = 0) → False)) → False) → ((n4 = (n3 + n2)) → False)) → False) → False)) → False)))))))) → (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → False)) → False) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) :=
  UniformKernel.export_negative verified UniformKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (((∃ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = n4)) ∧ (∃ n7 : Nat, ((n4 * n7) = n0))) → (n6 = (n5 + n4))) ∧ ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = n4)) ∧ (∃ n7 : Nat, ((n4 * n7) = n0))) → False) → (n6 = n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) ∧ (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)))) ∧ (((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) ∧ (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n5)))) → (((n5 = n4) → False) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) ∧ ((∃ n6 : Nat, ((n3 * n6) = n0)) ∧ (n5 = (n4 + n3))))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ n0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ n0) * n2))) + n0))))))))) → False)) → (∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)))) ∧ ((((∃ n0 : Nat, ((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n3) + n6) = 0)) → (((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n5)))) → ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) ∧ (∃ n6 : Nat, ((n3 * n6) = 0))) → (n5 = (n4 + n3))) ∧ ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) ∧ (∃ n6 : Nat, ((n3 * n6) = 0))) → False) → (n5 = n4))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + n0)))))))) ∧ (∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)))) ∧ (((∃ n0 : Nat, (((Nat.succ 0) + n0) = 0)) ∧ (∃ n0 : Nat, (∃ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) ∧ ((∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n2) + n5) = 0)) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + n4)))) → (((n4 = n3) → False) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) ∧ ((∃ n5 : Nat, ((n2 * n5) = 0)) ∧ (n4 = (n3 + n2))))))))))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + 0))))))))) → False)) → False) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))))) :=
  UniformKernel.export_correct verified UniformKernel.emptyEnv em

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
end UniformReplay
