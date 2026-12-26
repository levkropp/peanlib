-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact CRTArithReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace CRTArithKernel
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

end CRTArithKernel



namespace CRTArithKernel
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

end CRTArithKernel



namespace CRTArithKernel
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

end CRTArithKernel



namespace CRTArithKernel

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

end CRTArithKernel



namespace CRTArithKernel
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

end CRTArithKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace CRTArithKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``CRTArithKernel.Term.var
  | "z" => some ``CRTArithKernel.Term.zero
  | "s" => some ``CRTArithKernel.Term.succ
  | "+" => some ``CRTArithKernel.Term.add
  | "*" => some ``CRTArithKernel.Term.mul
  | "bot" => some ``CRTArithKernel.Form.bot
  | "=" => some ``CRTArithKernel.Form.eq
  | "in" => some ``CRTArithKernel.Form.mem
  | "imp" => some ``CRTArithKernel.Form.imp
  | "all" => some ``CRTArithKernel.Form.allN
  | "allS" => some ``CRTArithKernel.Form.allS
  | "refl" => some ``CRTArithKernel.Law.refl
  | "inj" => some ``CRTArithKernel.Law.injective
  | "nz" => some ``CRTArithKernel.Law.nonzero
  | "add0" => some ``CRTArithKernel.Law.addZero
  | "addS" => some ``CRTArithKernel.Law.addSucc
  | "mul0" => some ``CRTArithKernel.Law.mulZero
  | "mulS" => some ``CRTArithKernel.Law.mulSucc
  | "?" => some ``CRTArithKernel.Proof.hole
  | "hyp" => some ``CRTArithKernel.Proof.hyp
  | "law" => some ``CRTArithKernel.Proof.law
  | "intro" => some ``CRTArithKernel.Proof.intro
  | "mp" => some ``CRTArithKernel.Proof.app
  | "dne" => some ``CRTArithKernel.Proof.dne
  | "gen" => some ``CRTArithKernel.Proof.genN
  | "genS" => some ``CRTArithKernel.Proof.genS
  | "spec" => some ``CRTArithKernel.Proof.specN
  | "specS" => some ``CRTArithKernel.Proof.specS
  | "subst" => some ``CRTArithKernel.Proof.subst
  | "ind" => some ``CRTArithKernel.Proof.ind
  | "comp" => some ``CRTArithKernel.Proof.comp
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

end CRTArithKernel.Export



namespace CRTArithMeta.Direct
open CRTArithKernel Lean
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
  | term (t : CRTArithKernel.Term)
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

def termM : CRTArithKernel.Term → M Expr
  | .var n => do aM ``CRTArithKernel.Term.var #[← natM n]
  | .zero => cM ``CRTArithKernel.Term.zero
  | .succ x => do aM ``CRTArithKernel.Term.succ #[← termM x]
  | .add x y => do aM ``CRTArithKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``CRTArithKernel.Term.mul #[← termM x,← termM y]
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

end CRTArithMeta.Direct

open CRTArithKernel Lean
namespace CRTArithMeta.Checked
open CRTArithMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (CRTArithKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : CRTArithKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : CRTArithKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end CRTArithMeta.Checked

namespace CRTArithMeta.Checked
open CRTArithKernel Lean Direct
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
end CRTArithMeta.Checked



namespace CRTArithReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : CRTArithKernel.Form :=
  peanis_table% "v n1
v n0
* 0 1
v n4
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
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
v n2
= 2 20
imp 21 5
all 22
imp 23 5
imp 24 16
imp 8 25
all 26
* 9 20
= 2 28
imp 29 5
all 30
imp 31 5
imp 32 16
imp 8 33
all 34
imp 27 35
imp 19 36
all 37
all 38
all 39
= 2 15
imp 41 5
all 42
imp 43 5
imp 44 16
imp 24 45
all 46
all 47
imp 13 25
all 49
imp 24 17
all 51
imp 50 52
all 53
all 54
* 3 0
+ 9 56
* 3 1
+ 20 58
= 57 59
imp 60 5
all 61
imp 62 5
imp 63 5
all 64
imp 65 5
s 20
+ 67 1
= 68 9
imp 69 5
all 70
imp 71 5
s 0
+ 73 1
= 74 9
imp 75 5
all 76
imp 77 5
= 0 1
imp 78 79
imp 72 80
imp 66 81
all 82
all 83
all 84
imp 85 5
imp 55 86
imp 87 5
imp 88 5
imp 48 89
imp 90 5
imp 91 5
imp 40 92
imp 93 5"
noncomputable def certificate : CRTArithKernel.Proof :=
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
= 59 127
imp 246 89
all 247
imp 248 89
= 59 17
imp 250 89
all 251
imp 252 89
= 1 51
imp 253 254
imp 249 255
all 256
imp 249 254
imp 253 258
all 259
imp 257 260
all 261
all 262
imp 231 89
all 264
imp 265 89
imp 266 206
all 267
imp 253 253
imp 102 269
all 270
imp 271 89
imp 92 272
imp 273 89
imp 274 89
imp 102 275
imp 276 89
all 277
+ 51 1
= 279 5
imp 280 89
all 281
imp 282 89
imp 283 212
all 284
= 279 6
imp 286 89
all 287
imp 288 89
all 289
s 127
= 7 291
imp 292 89
all 293
imp 294 89
* 291 1
+ 296 5
= 297 17
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
imp 304 89
all 305
imp 306 89
all 307
all 308
= 7 127
imp 310 89
all 311
imp 312 89
+ 69 1
= 314 127
imp 315 89
imp 313 316
imp 317 89
imp 318 89
all 319
imp 320 89
imp 321 89
all 322
imp 323 89
imp 283 324
all 325
all 326
= 17 0
= 1 127
imp 328 329
= 279 127
imp 331 89
all 332
imp 333 89
* 127 1
+ 335 5
= 336 142
imp 337 89
all 338
imp 339 89
imp 340 89
imp 313 341
imp 342 89
imp 334 343
imp 344 89
imp 330 345
imp 346 89
imp 318 347
all 348
all 349
all 350
all 351
= 5 0
= 1 17
imp 353 354
= 279 17
imp 356 89
all 357
imp 358 89
= 7 17
imp 360 89
all 361
imp 362 89
+ 70 5
= 364 127
imp 365 89
all 366
imp 367 89
imp 368 89
imp 363 369
imp 370 89
imp 359 371
imp 372 89
imp 355 373
imp 374 89
imp 375 89
all 376
imp 377 89
all 378
all 379
imp 188 123
all 381
all 382
= 59 142
imp 384 89
all 385
imp 386 89
imp 249 253
imp 387 388
all 389
imp 390 89
imp 253 391
imp 392 89
imp 393 89
imp 249 394
imp 395 89
imp 387 253
imp 249 397
all 398
imp 399 89
imp 249 400
imp 401 89
imp 402 89
imp 253 403
imp 404 89
imp 396 405
all 406
all 407
all 408
= 335 17
imp 410 89
all 411
imp 412 89
= 335 18
imp 414 89
all 415
imp 416 89
= 335 5
imp 418 89
all 419
imp 420 89
imp 417 421
imp 413 422
all 423
all 424
all 425
imp 417 413
imp 421 427
all 428
all 429
all 430
+ 17 163
+ 0 335
= 432 433
imp 434 89
all 435
imp 436 89
imp 437 89
all 438
imp 439 89
= 70 5
imp 441 89
all 442
imp 443 89
imp 440 444
all 445
all 446
v n5
* 448 5
+ 142 449
* 448 1
+ 127 451
= 450 452
imp 453 89
all 454
imp 455 89
imp 456 89
all 457
imp 458 89
+ 127 449
+ 17 451
= 460 461
imp 462 89
all 463
imp 464 89
imp 465 89
all 466
imp 467 89
= 450 461
imp 469 89
all 470
imp 471 89
imp 472 89
all 473
imp 474 89
imp 468 475
imp 459 476
all 477
all 478
all 479
all 480
* 142 5
+ 127 482
* 142 1
+ 17 484
= 483 485
imp 486 89
all 487
imp 488 89
imp 489 89
all 490
imp 491 89
+ 17 482
+ 127 484
= 493 494
imp 495 89
all 496
imp 497 89
imp 498 89
all 499
imp 500 89
imp 492 501
all 502
all 503
all 504
= 484 127
imp 506 89
all 507
imp 508 89
imp 492 468
imp 509 510
all 511
all 512
all 513
all 514
imp 444 440
all 516
all 517
= 59 448
imp 519 89
all 520
imp 521 89
imp 522 253
imp 387 523
all 524
imp 525 89
imp 387 526
imp 527 89
imp 528 89
imp 249 529
imp 530 89
imp 249 523
all 532
imp 533 89
imp 387 534
imp 535 89
imp 536 89
imp 253 537
imp 538 89
imp 531 539
imp 459 540
all 541
all 542
all 543
all 544
imp 328 353
= 7 142
imp 547 89
all 548
imp 549 89
* 127 17
+ 551 1
= 552 142
imp 553 89
imp 550 554
imp 555 89
imp 556 89
all 557
imp 558 89
imp 334 559
imp 560 89
imp 546 561
imp 562 89
imp 318 563
all 564
all 565
all 566
all 567
imp 353 206
imp 359 321
imp 570 89
imp 569 571
imp 572 89
imp 573 89
all 574
imp 575 89
all 576
all 577
imp 215 363
all 579
all 580
s 142
+ 582 1
s 448
= 583 584
imp 585 89
all 586
imp 587 89
* 582 5
+ 589 127
= 590 448
* 582 1
+ 592 17
= 593 448
imp 594 219
imp 591 595
imp 588 596
all 597
all 598
all 599
all 600
all 601
all 602
+ 291 1
= 604 448
imp 605 89
all 606
imp 607 89
* 142 127
+ 609 17
= 610 448
imp 611 89
imp 608 612
imp 613 89
= 7 448
imp 615 89
all 616
imp 617 89
+ 482 1
= 619 448
imp 620 89
imp 618 621
imp 622 89
= 127 5
= 17 1
imp 625 89
imp 624 626
imp 627 89
imp 623 628
imp 614 629
all 630
all 631
all 632
all 633
all 634
all 635
imp 347 318
imp 563 637
imp 334 638
all 639
all 640
all 641
all 642
imp 347 315
imp 563 644
all 645
all 646
all 647
all 648
+ 142 335
= 432 650
imp 651 89
all 652
imp 653 89
imp 654 89
all 655
imp 656 89
imp 375 657
all 658
all 659
all 660
= 127 0
= 5 17
imp 662 663
= 279 142
imp 665 89
all 666
imp 667 89
= 184 142
imp 669 89
all 670
imp 671 89
+ 484 17
= 673 127
imp 674 89
all 675
imp 676 89
imp 677 89
imp 672 678
imp 679 89
imp 668 680
imp 681 89
imp 664 682
imp 683 89
imp 522 397
all 685
imp 686 89
imp 249 687
imp 688 89
imp 689 89
imp 387 690
imp 691 89
imp 539 692
imp 684 693
all 694
all 695
all 696
all 697
= 25 127
imp 699 89
all 700
imp 701 89
imp 396 89
all 703
imp 704 89
imp 702 705
all 706
all 707
all 708
all 705
all 710
imp 444 421
imp 413 712
all 713
all 714
all 715
* 551 1
= 717 163
imp 718 89
all 719
imp 720 89
imp 444 721
all 722
all 723
all 724
imp 328 89
imp 721 444
imp 726 727
all 728
all 729
all 730
= 335 448
imp 732 89
all 733
imp 734 89
= 335 142
imp 736 89
all 737
imp 738 89
v n6
= 59 740
imp 741 89
all 742
imp 743 89
imp 522 387
imp 744 745
all 746
imp 747 89
imp 739 748
imp 749 89
imp 750 89
imp 735 751
imp 752 89
* 17 448
= 59 754
imp 755 89
all 756
imp 757 89
* 17 142
= 59 759
imp 760 89
all 761
imp 762 89
* 17 127
= 59 764
imp 765 89
all 766
imp 767 89
imp 763 768
imp 758 769
imp 753 770
all 771
all 772
all 773
all 774
all 775
imp 119 444
all 777
all 778
= 55 17
imp 780 89
all 781
imp 782 89
= 59 51
imp 784 89
all 785
imp 786 89
imp 253 787
imp 249 788
all 789
imp 790 89
imp 97 791
imp 792 89
imp 793 89
imp 783 794
imp 795 89
imp 257 796
all 797
all 798
= 335 69
imp 800 89
all 801
imp 802 89
imp 413 803
all 804
all 805
all 806
= 59 551
imp 808 89
all 809
imp 810 89
imp 811 249
imp 249 811
imp 813 89
imp 812 814
imp 815 89
imp 260 816
all 817
all 818
all 819
imp 387 254
imp 253 821
all 822
imp 811 253
imp 253 811
imp 825 89
imp 824 826
imp 827 89
imp 823 828
all 829
all 830
all 831
imp 387 255
all 833
imp 257 834
imp 413 835
all 836
all 837
all 838
= 59 609
imp 840 89
all 841
imp 842 89
imp 843 255
all 844
imp 257 845
imp 834 846
all 847
all 848
all 849
imp 387 258
all 851
imp 811 254
imp 387 853
all 854
imp 834 855
imp 852 856
all 857
all 858
all 859
= 25 69
imp 861 89
all 862
imp 863 89
imp 283 864
all 865
all 866
imp 207 123
imp 444 868
all 869
all 870
= 48 5
imp 872 89
all 873
imp 874 89
imp 875 206
all 876
imp 253 119
imp 444 878
all 879
all 880
imp 787 254
all 882
imp 253 882
all 884
all 885
+ 17 142
+ 887 449
+ 17 127
+ 889 451
= 888 890
imp 891 89
all 892
imp 893 89
imp 894 89
all 895
imp 896 89
imp 897 459
all 898
all 899
all 900
all 901
imp 459 897
all 903
all 904
all 905
all 906
+ 127 17
+ 908 484
= 483 909
imp 910 89
all 911
imp 912 89
imp 913 89
all 914
imp 915 89
imp 916 421
imp 421 916
imp 918 89
imp 917 919
imp 920 89
all 921
all 922
all 923
+ 889 1
= 925 5
imp 926 89
all 927
imp 928 89
imp 201 929
imp 492 930
all 931
all 932
all 933
+ 5 127
= 184 935
imp 936 89
all 937
imp 938 89
imp 939 123
imp 492 940
all 941
all 942
all 943
= 184 127
imp 945 89
all 946
imp 947 89
imp 313 119
imp 948 949
imp 492 950
all 951
all 952
all 953
imp 954 89
imp 263 955
imp 956 89
imp 957 89
imp 886 958
imp 959 89
hyp
mp 860 961 961
mp 886 961 961
mp 263 961 961
mp 954 964 961
intro 965
mp 957 963 966
intro 967
mp 960 962 968
intro 969
intro 970
= 8 127
imp 972 89
all 973
imp 974 89
imp 975 625
imp 136 976
spec 229 5 961
spec 977 1 978
+ 5 142
= 604 980
imp 981 89
all 982
imp 983 89
imp 984 136
imp 475 985
* 740 5
+ 127 987
* 740 1
+ 17 989
= 988 990
imp 991 89
all 992
imp 993 89
imp 994 89
all 995
imp 996 89
+ 5 448
= 184 998
imp 999 89
all 1000
imp 1001 89
imp 1002 123
imp 997 1003
all 1004
spec 943 17 961
spec 1005 5 1006
spec 986 1 1007
mp 492 1008 961
= 128 935
imp 1010 89
all 1011
imp 1012 89
= 604 142
imp 1014 89
all 1015
imp 1016 89
= 143 5
imp 1018 89
all 1019
imp 1020 89
= 604 5
imp 1022 89
all 1023
imp 1024 89
imp 1021 1025
imp 1017 1026
= 583 17
imp 1028 89
all 1029
imp 1030 89
= 583 5
imp 1032 89
all 1033
imp 1034 89
imp 123 1035
imp 1031 1036
all 1037
spec 140 6 961
spec 1038 17 1039
spec 1027 42 1040
mp 948 1041 961
= 25 42
spec 1011 1 961
+ 1 127
= 128 1045
spec 15 17 961
spec 1046 1 1047
mp 1043 1044 1048
intro 1049
mp 1013 1042 1050
mp 939 1009 1051
mp 123 979 1052
= 7 889
imp 1054 89
all 1055
imp 1056 89
= 184 980
imp 1058 89
all 1059
imp 1060 89
imp 1061 123
imp 468 1062
spec 1005 1 1006
spec 1063 5 1064
+ 17 449
+ 142 451
= 1066 1067
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
imp 475 1074
+ 17 987
+ 127 989
= 1076 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
imp 997 1084
all 1085
spec 504 17 961
spec 1086 5 1087
spec 1075 1 1088
mp 492 1089 961
mp 501 1065 1090
= 128 889
imp 1092 89
all 1093
imp 1094 89
imp 1021 201
imp 672 1096
+ 5 17
= 604 17
imp 1099 89
all 1100
imp 1101 89
imp 123 1025
imp 1102 1103
all 1104
spec 140 208 961
spec 1105 17 1106
spec 1097 1098 1107
mp 313 1108 961
= 18 1098
spec 1093 5 961
spec 1046 5 1047
mp 1110 1111 1112
intro 1113
mp 1095 1109 1114
mp 1057 1091 1115
mp 219 1053 1116
intro 1117
intro 1118
intro 1119
gen 1120
gen 1121
gen 1122
mp 954 971 1123
intro 1124
= 184 17
imp 1126 89
all 1127
imp 1128 89
spec 196 5 961
+ 935 1
= 1131 17
imp 1132 89
all 1133
imp 1134 89
= 604 887
imp 1136 89
all 1137
imp 1138 89
+ 887 1
= 1140 5
imp 1141 89
all 1142
imp 1143 89
imp 1144 1025
imp 1139 1145
spec 1038 42 1039
spec 1146 5 1147
mp 939 1148 961
imp 201 1144
imp 468 1150
+ 17 448
+ 1152 1
= 1153 5
imp 1154 89
all 1155
imp 1156 89
imp 201 1157
imp 997 1158
all 1159
spec 933 17 961
spec 1160 1 1161
spec 1151 5 1162
mp 501 1163 1090
imp 136 89
imp 1165 313
spec 580 5 961
spec 1166 1 1167
mp 215 1168 961
mp 363 1164 1169
mp 1135 1149 1170
mp 1129 1130 1171
intro 1172
dne 1173
intro 1174
intro 1175
gen 1176
gen 1177
gen 1178
mp 944 1125 1179
intro 1180
= 25 183
imp 1182 89
all 1183
imp 1184 89
= 128 291
imp 1186 89
all 1187
imp 1188 89
imp 1025 136
imp 1189 1190
= 143 17
imp 1192 89
all 1193
imp 1194 89
imp 123 1021
imp 1195 1196
all 1197
spec 140 5 961
spec 1198 6 1199
spec 1191 1 1200
spec 117 5 961
mp 1185 1201 1202
mp 201 1203 961
+ 127 142
+ 1205 1
= 1206 17
imp 1207 89
all 1208
imp 1209 89
= 174 17
imp 1211 89
all 1212
imp 1213 89
= 1206 150
imp 1215 89
all 1216
imp 1217 89
+ 142 448
+ 1219 1
= 1220 148
imp 1221 89
all 1222
imp 1223 89
= 149 5
imp 1225 89
all 1226
imp 1227 89
= 1220 5
imp 1229 89
all 1230
imp 1231 89
imp 1228 1232
imp 1224 1233
+ 448 740
+ 1235 1
= 1236 17
imp 1237 89
all 1238
imp 1239 89
= 1236 5
imp 1241 89
all 1242
imp 1243 89
imp 123 1244
imp 1240 1245
all 1246
spec 140 889 961
spec 1247 25 1248
spec 1234 5 1249
= 128 127
imp 1251 89
all 1252
imp 1253 89
= 143 142
imp 1255 89
all 1256
imp 1257 89
+ 448 1
= 1259 5
imp 1260 89
all 1261
imp 1262 89
+ 142 5
= 1220 1264
imp 1265 89
all 1266
imp 1267 89
imp 1263 1268
imp 1258 1269
= 1259 448
imp 1271 89
all 1272
imp 1273 89
+ 448 17
+ 1275 1
+ 448 5
= 1276 1277
imp 1278 89
all 1279
imp 1280 89
imp 123 1281
imp 1274 1282
all 1283
+ 740 1
= 1285 127
imp 1286 89
all 1287
imp 1288 89
+ 740 17
+ 1290 1
= 1291 150
imp 1292 89
all 1293
imp 1294 89
imp 123 1295
imp 1289 1296
all 1297
all 1298
spec 159 17 961
spec 1299 17 1300
spec 1284 127 1301
spec 1270 1 1302
spec 107 17 961
mp 1254 1303 1304
= 484 5
imp 1306 89
all 1307
imp 1308 89
= 451 5
imp 1310 89
all 1311
imp 1312 89
imp 207 1263
imp 1313 1314
spec 870 127 961
spec 1315 1 1316
+ 148 451
= 450 1318
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
imp 1325 1309
imp 1309 1325
imp 1327 89
imp 1326 1328
+ 448 987
+ 1275 989
= 1330 1331
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 1313
imp 1313 1338
imp 1340 89
imp 1339 1341
imp 1342 89
v n7
* 1344 5
+ 127 1345
* 1344 1
+ 908 1347
= 1346 1348
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
= 989 5
imp 1356 89
all 1357
imp 1358 89
imp 1355 1359
imp 1359 1355
imp 1361 89
imp 1360 1362
imp 1363 89
all 1364
spec 923 127 961
spec 1365 17 1366
spec 1343 1 1367
mp 1326 961 961
intro 1369
intro 1370
mp 1329 1368 1371
intro 1372
dne 1373
= 1330 990
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
= 1 150
refl 25
law 1383
subst 1382 25 5 961 1384
subst 1381 5 25 1385 961
mp 1325 1374 1386
mp 1309 1317 1387
mp 207 1388 961
mp 1021 1305 1389
mp 1218 1250 1390
= 150 1
imp 1392 1228
spec 125 25 961
spec 1393 5 1394
mp 120 1395 961
mp 1214 1391 1396
intro 1397
= 127 1
imp 1399 89
imp 1035 1400
spec 204 17 961
spec 1401 5 1402
mp 1102 1403 961
+ 17 0
+ 127 0
= 1406 1
= 1406 128
= 1 5
refl 1
law 1410
subst 1409 1 0 961 1411
refl 1405
law 1413
subst 1408 0 1 1412 1414
subst 1407 25 5 961 1415
= 1 1406
add0 17
law 1418
subst 1417 1405 17 1419 1414
subst 1399 1405 5 1416 1420
mp 37 1404 1421
intro 1422
mp 207 1398 1423
mp 1210 961 1424
intro 1425
gen 1426
mp 122 1204 1427
intro 1428
dne 1429
intro 1430
intro 1431
gen 1432
gen 1433
gen 1434
mp 934 1181 1435
intro 1436
+ 0 484
= 493 1438
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
+ 0 451
= 1066 1446
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1453 1309
spec 446 17 961
spec 1454 1 1455
+ 908 482
+ 1406 484
= 1457 1458
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
+ 889 449
+ 1405 451
= 1466 1467
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
= 460 1446
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1474 1481
+ 887 987
+ 889 989
= 1483 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
+ 142 987
= 1492 1077
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
imp 1491 1499
all 1500
+ 887 1345
+ 889 1347
= 1502 1503
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
+ 142 1345
+ 127 1347
= 1511 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 1510 1519
all 1520
all 1521
spec 901 17 961
spec 1522 1 1523
spec 1501 0 1524
spec 1482 5 1525
+ 142 127
+ 1527 449
= 1528 461
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
+ 5 0
= 1 1405
add0 5
law 1538
refl 1536
law 1540
subst 1537 1536 5 1539 1541
refl 8
law 1543
spec 1075 8 1088
mp 916 1545 961
subst 1074 8 8 1544 1546
subst 1535 5 1536 1542 1547
mp 1465 1526 1548
mp 1445 1456 1549
intro 1550
mp 917 961 1551
= 1457 494
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
+ 1527 451
= 1066 1560
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
imp 1535 1567
spec 1086 8 1087
spec 1568 5 1569
+ 142 0
+ 1571 451
= 1066 1572
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
imp 1481 1474
imp 1499 1491
all 1581
imp 1519 1510
all 1583
all 1584
spec 906 17 961
spec 1585 1 1586
spec 1582 0 1587
spec 1580 5 1588
imp 1309 1453
spec 517 17 961
spec 1590 1 1591
mp 421 1592 961
mp 1445 1589 1593
subst 1579 8 8 1544 1594
subst 1535 1536 5 1539 1595
mp 1559 1570 1596
intro 1597
mp 918 1552 1598
intro 1599
gen 1600
gen 1601
gen 1602
mp 924 1437 1603
intro 1604
+ 127 448
+ 1606 987
+ 1205 989
= 1607 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
+ 142 740
+ 1616 1345
+ 1219 1347
= 1617 1618
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
all 1623
imp 1624 89
* 740 17
+ 1606 1626
= 1627 1608
imp 1628 89
all 1629
imp 1630 89
spec 1623 5 961
spec 1629 1 961
= 1627 1
+ 17 450
+ 448 1626
+ 127 1636
= 1637 1
+ 17 452
+ 127 1492
= 1640 1
* 1 448
+ 1642 889
+ 1205 987
= 1 1644
= 1644 1
+ 889 1642
* 5 740
+ 1205 1648
= 1649 1
+ 1642 127
+ 17 1651
+ 1648 1
+ 127 1653
+ 1648 128
= 1654 1655
+ 142 8
+ 5 143
= 1657 1658
all 1659
spec 34 17 961
spec 1660 1642 1661
spec 1656 127 1662
+ 127 1642
+ 17 1664
+ 142 1648
+ 127 1666
= 1667 128
+ 1 142
= 143 1669
spec 15 127 961
spec 1670 1642 1671
refl 1665
law 1673
subst 1668 1664 1651 1672 1674
+ 127 143
= 1206 1676
+ 1264 1
= 1678 1657
all 1679
spec 23 17 961
spec 1680 127 1681
spec 1677 1642 1682
subst 1650 1665 1652 1675 1683
subst 1650 1652 1643 1663 1684
= 1644 1206
* 1 740
= 989 1687
spec 66 448 961
spec 1688 1 1689
refl 890
law 1691
subst 1686 451 1642 1690 1692
subst 1646 1647 1643 1685 1693
subst 1645 890 1643 1694 1692
= 1640 128
= 1492 1
= 1492 143
refl 452
law 1699
subst 1698 451 1642 1690 1700
subst 1697 1664 1651 1672 1701
refl 1639
law 1703
subst 1696 452 1651 1702 1704
subst 1641 1652 1643 1663 1705
subst 1641 1643 890 1695 1706
= 1637 128
refl 1635
law 1709
subst 1708 450 452 961 1710
subst 1638 1639 890 1707 1711
* 5 448
+ 1713 887
= 1 1637
+ 1713 142
+ 17 1716
* 17 740
+ 1718 1
+ 127 1719
+ 1718 128
= 1720 1721
spec 1660 1713 1661
spec 1722 142 1723
= 1636 1
+ 142 1713
+ 1 448
= 1259 1727
spec 15 142 961
spec 1728 1713 1729
= 1636 1259
spec 1688 5 1689
refl 450
law 1733
subst 1731 449 1713 1732 1734
subst 1725 1726 1716 1730 1735
subst 1708 450 1716 1736 1710
subst 1638 1717 1714 1724 1737
subst 1715 1635 1714 1738 1710
+ 887 1713
+ 1606 1718
= 1741 1
+ 17 1726
+ 448 1718
+ 127 1744
= 1745 128
refl 1743
law 1747
subst 1746 1726 1716 1730 1748
+ 1606 1
+ 127 1259
= 1750 1751
spec 1680 142 1681
spec 1752 1713 1753
subst 1742 1743 1717 1749 1754
subst 1742 1717 1714 1724 1755
= 1627 1750
refl 888
law 1758
subst 1757 449 1713 1732 1759
subst 1634 1740 1714 1756 1760
subst 1634 1714 1635 1739 1761
subst 1634 1635 890 1712 1762
mp 891 1633 1763
intro 1764
mp 1631 1632 1765
intro 1766
mp 1625 961 1767
intro 1768
gen 1769
mp 455 961 1770
intro 1771
dne 1772
mp 1615 961 1773
intro 1774
gen 1775
mp 458 961 1776
intro 1777
dne 1778
intro 1779
gen 1780
gen 1781
gen 1782
gen 1783
mp 907 1605 1784
intro 1785
+ 142 989
= 1330 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
+ 740 1345
+ 448 1347
= 1795 1796
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
= 1636 1787
imp 1804 89
all 1805
imp 1806 89
spec 1801 5 961
spec 1805 1 961
= 1635 1639
+ 1 1636
+ 1 1492
= 1811 1812
= 1636 1492
imp 1813 1814
* 1344 127
+ 740 1816
+ 1 1817
= 1818 13
= 1817 5
imp 1819 1820
all 1821
spec 46 450 961
spec 1822 452 1823
spec 1815 17 1824
= 1 1640
subst 1826 1639 1643 1706 1704
subst 1646 1643 1639 1827 1694
subst 1634 890 1639 1828 961
= 1 1627
subst 1830 888 1714 1761 1759
subst 1638 1714 888 1831 1738
subst 1638 888 1639 1829 1832
mp 1810 1825 1833
mp 453 1809 1834
intro 1835
mp 1807 1808 1836
intro 1837
mp 1803 961 1838
intro 1839
gen 1840
mp 893 961 1841
intro 1842
dne 1843
mp 1794 961 1844
intro 1845
gen 1846
mp 896 961 1847
intro 1848
dne 1849
intro 1850
gen 1851
gen 1852
gen 1853
gen 1854
mp 902 1786 1855
intro 1856
spec 882 1 961
mp 787 1858 961
intro 1859
intro 1860
gen 1861
gen 1862
mp 886 1857 1863
intro 1864
spec 880 1 961
spec 879 51 1866
mp 787 1867 961
spec 97 1 961
mp 97 1868 1869
intro 1870
gen 1871
mp 883 1865 1872
intro 1873
imp 353 89
imp 207 136
imp 421 1876
spec 870 5 961
spec 1877 1 1878
mp 444 1879 961
mp 207 1880 961
mp 123 979 1881
spec 870 1 961
spec 869 5 1883
mp 253 1884 961
mp 1875 1885 961
mp 219 1882 1886
mp 119 961 1887
intro 1888
refl 5
law 1890
subst 354 5 0 961 1891
subst 119 0 5 1892 961
intro 1893
= 48 17
imp 1895 89
all 1896
imp 1897 89
spec 876 5 961
subst 249 1 0 961 961
mp 1898 1899 1900
mp 353 1894 1901
subst 1409 1 5 1902 1411
mp 119 961 1903
intro 1904
mp 207 1889 1905
intro 1906
dne 1907
mp 119 961 1908
intro 1909
subst 625 0 1 1412 961
intro 1911
spec 876 1 961
subst 253 5 0 961 961
mp 875 1913 1914
mp 206 1912 1915
mp 119 961 1916
intro 1917
mp 1875 1910 1918
intro 1919
dne 1920
intro 1921
intro 1922
gen 1923
gen 1924
mp 881 1874 1925
intro 1926
spec 49 1 961
* 0 5
= 1 1929
refl 48
law 1931
subst 1930 48 5 961 1932
subst 625 48 0 1928 1933
mp 353 961 1934
intro 1935
gen 1936
mp 874 961 1937
intro 1938
dne 1939
intro 1940
gen 1941
mp 877 1927 1942
intro 1943
+ 163 1
= 1945 17
imp 1946 89
all 1947
imp 1948 89
= 128 163
imp 1950 89
all 1951
imp 1952 89
= 143 161
imp 1954 89
all 1955
imp 1956 89
= 162 5
imp 1958 89
all 1959
imp 1960 89
imp 1961 1021
imp 1957 1962
= 1259 17
imp 1964 89
all 1965
imp 1966 89
imp 123 1263
imp 1967 1968
all 1969
spec 140 17 961
spec 1970 70 1971
spec 1963 5 1972
= 143 482
imp 1974 89
all 1975
imp 1976 89
imp 283 1977
spec 866 17 961
spec 1978 1 1979
= 0 1
imp 1981 89
imp 1982 283
imp 112 1983
spec 225 0 961
spec 1984 1 1985
spec 112 1 961
mp 112 1986 1987
refl 0
law 1989
subst 206 0 1 961 1990
mp 206 961 1991
intro 1992
mp 1982 1988 1993
mp 283 1980 1994
mp 1953 1973 1995
= 163 1
imp 1997 1961
spec 125 70 961
spec 1998 5 1999
mp 441 2000 961
mp 1949 1996 2001
intro 2002
* 17 0
mul0 17
law 2005
= 163 335
refl 70
law 2008
subst 2007 1 0 961 2009
subst 1997 2004 0 2006 2010
= 1 163
subst 2012 70 5 961 2009
subst 625 70 0 2011 2013
mp 353 961 2014
intro 2015
mp 207 2003 2016
mp 132 961 2017
intro 2018
gen 2019
mp 443 961 2020
intro 2021
dne 2022
intro 2023
intro 2024
gen 2025
gen 2026
mp 871 1944 2027
intro 2028
* 17 51
+ 2030 1
= 2031 69
imp 2032 89
all 2033
imp 2034 89
= 25 2030
imp 2036 89
all 2037
imp 2038 89
* 127 51
= 128 2040
imp 2041 89
all 2042
imp 2043 89
+ 2040 1
= 2045 5
imp 2046 89
all 2047
imp 2048 89
imp 2049 136
imp 2044 2050
* 5 51
spec 1198 2052 1199
spec 2051 59 2053
= 5 2052
imp 625 136
spec 125 5 961
spec 2056 2052 2057
= 1 2030
spec 53 5 961
refl 2052
law 2061
subst 2059 2052 5 2060 2062
mp 2055 2058 2063
mp 2039 2054 2064
= 25 17
imp 2066 89
all 2067
imp 2068 89
= 2045 163
imp 2070 89
all 2071
imp 2072 89
imp 283 2073
imp 1254 2074
= 162 482
imp 2076 89
all 2077
imp 2078 89
imp 123 2079
imp 1258 2080
all 2081
= 1259 127
imp 2083 89
all 2084
imp 2085 89
* 448 17
+ 2087 1
= 2088 163
imp 2089 89
all 2090
imp 2091 89
imp 123 2092
imp 2086 2093
all 2094
all 2095
spec 172 5 961
spec 2096 5 2097
spec 2082 51 2098
spec 2075 1 2099
spec 107 5 961
mp 2069 2100 2101
mp 283 2102 961
mp 2035 2065 2103
intro 2104
gen 2105
gen 2106
mp 867 2029 2107
intro 2108
imp 811 821
all 2110
imp 843 254
imp 253 2112
all 2113
imp 845 2114
spec 262 59 961
spec 2115 17 2116
imp 249 821
all 2118
imp 522 255
all 2120
* 448 127
= 59 2122
imp 2123 89
all 2124
imp 2125 89
imp 2126 255
all 2127
imp 257 2128
imp 2121 2129
all 2130
spec 849 5 961
spec 2131 1 2132
spec 847 17 2133
imp 522 254
imp 253 2135
all 2136
imp 2121 2137
spec 262 17 961
spec 2138 5 2139
mp 852 2140 961
mp 2119 2134 2141
spec 2138 1 2139
mp 834 2143 961
mp 823 2142 2144
mp 2111 2117 2145
intro 2146
intro 2147
gen 2148
gen 2149
gen 2150
mp 860 2109 2151
intro 2152
spec 851 1 961
imp 843 249
imp 249 843
imp 2156 89
imp 2155 2157
imp 744 254
imp 253 2159
all 2160
* 448 142
= 59 2162
imp 2163 89
all 2164
imp 2165 89
imp 2166 387
imp 387 2166
imp 2168 89
imp 2167 2169
imp 2170 89
imp 2161 2171
= 59 1344
imp 2173 89
all 2174
imp 2175 89
imp 2176 254
imp 253 2177
all 2178
= 59 1626
imp 2180 89
all 2181
imp 2182 89
imp 2183 253
imp 253 2183
imp 2185 89
imp 2184 2186
imp 2187 89
imp 2179 2188
all 2189
spec 831 127 961
spec 2190 17 2191
spec 2172 1 2192
imp 249 2135
all 2194
= 70 127
imp 2196 89
all 2197
imp 2198 89
imp 834 257
imp 2199 2200
spec 838 1 961
spec 837 5 2202
spec 2201 127 2203
mp 253 2204 961
imp 522 258
all 2206
imp 744 255
all 2208
imp 2209 2161
spec 262 127 961
spec 2210 5 2211
mp 2207 2212 961
mp 2195 2205 2213
mp 2137 2193 2214
mp 2155 961 961
intro 2216
intro 2217
mp 2158 2215 2218
intro 2219
dne 2220
mp 843 2221 961
mp 249 2154 2222
mp 253 2223 961
intro 2224
intro 2225
gen 2226
intro 2227
intro 2228
gen 2229
gen 2230
gen 2231
mp 850 2153 2232
intro 2233
= 70 448
imp 2235 89
all 2236
imp 2237 89
imp 1313 444
imp 2238 2239
spec 715 1 961
spec 714 127 2241
spec 2240 17 2242
mp 387 2243 961
mp 509 2244 961
mp 249 2154 2245
mp 253 2246 961
intro 2247
intro 2248
gen 2249
intro 2250
intro 2251
gen 2252
gen 2253
gen 2254
mp 839 2234 2255
intro 2256
imp 768 253
imp 253 768
imp 2259 89
imp 2258 2260
* 127 142
= 59 2262
imp 2263 89
all 2264
imp 2265 89
imp 2266 249
imp 249 2266
imp 2268 89
imp 2267 2269
imp 2270 89
imp 2137 2271
= 59 161
imp 2273 89
all 2274
imp 2275 89
imp 2276 387
imp 387 2276
imp 2278 89
imp 2277 2279
imp 2280 89
imp 260 2281
all 2282
spec 819 5 961
spec 2283 17 2284
spec 2272 1 2285
mp 823 2286 961
mp 2258 961 961
intro 2288
intro 2289
mp 2261 2287 2290
intro 2291
dne 2292
* 5 17
* 1 127
= 335 2295
spec 66 17 961
spec 2296 5 2297
subst 444 69 2294 2298 961
mp 768 2293 2299
intro 2300
mp 824 961 2301
= 1 551
refl 69
law 2304
subst 2303 69 2294 2298 2305
= 70 163
imp 2307 89
all 2308
imp 2309 89
imp 2199 2310
spec 806 1 961
spec 805 5 2312
spec 2311 17 2313
mp 253 2314 961
subst 444 2294 69 2306 2315
intro 2316
mp 825 2302 2317
intro 2318
intro 2319
gen 2320
gen 2321
gen 2322
mp 832 2257 2323
intro 2324
spec 53 17 961
= 59 163
imp 2327 89
all 2328
imp 2329 89
imp 249 787
imp 253 2331
all 2332
imp 2333 89
imp 783 2334
imp 2335 89
imp 2336 89
imp 97 2337
imp 2338 89
= 55 127
imp 2340 89
all 2341
imp 2342 89
imp 387 787
imp 249 2344
all 2345
imp 2346 89
imp 2343 2347
imp 2348 89
imp 2349 89
imp 783 2350
imp 2351 89
* 142 51
= 59 2353
imp 2354 89
all 2355
imp 2356 89
imp 843 2357
imp 2276 2358
imp 2352 2359
= 55 142
imp 2361 89
all 2362
imp 2363 89
imp 522 787
imp 387 2365
all 2366
imp 2367 89
imp 2364 2368
imp 2369 89
imp 2370 89
imp 2343 2371
imp 2372 89
= 59 2030
imp 2374 89
all 2375
imp 2376 89
imp 763 2377
imp 768 2378
imp 2373 2379
all 2380
imp 744 387
imp 522 2382
all 2383
imp 2384 89
imp 735 2385
imp 2386 89
imp 2387 89
imp 739 2388
imp 2389 89
imp 758 768
imp 763 2391
imp 2390 2392
all 2393
all 2394
spec 775 1 961
spec 774 5 2396
spec 2395 51 2397
spec 2381 17 2398
spec 2360 1 2399
spec 798 1 961
spec 797 5 2401
mp 260 2402 961
mp 2339 2400 2403
* 1 17
= 2405 70
spec 2328 17 961
spec 2296 1 2297
subst 2012 70 2405 2408 2009
mp 2406 2407 2409
intro 2410
mp 2330 2404 2411
mp 811 2412 961
subst 444 2030 17 2326 2413
intro 2414
mp 812 961 2415
= 70 142
imp 2417 89
all 2418
imp 2419 89
= 70 482
imp 2421 89
all 2422
imp 2423 89
imp 2420 2424
spec 805 17 2312
spec 2425 5 2426
mp 249 2427 961
intro 2428
mp 813 2416 2429
intro 2430
intro 2431
gen 2432
gen 2433
gen 2434
mp 820 2325 2435
intro 2436
= 484 551
imp 2438 89
all 2439
imp 2440 89
* 127 64
= 2442 69
spec 2439 64 961
* 142 2294
= 2445 1
* 335 5
* 482 17
= 2448 2405
refl 2447
law 2450
subst 2449 335 17 961 2451
= 1 2448
* 482 1
* 142 59
= 2454 2455
* 449 1
* 448 59
= 2457 2458
all 2459
spec 86 127 961
spec 2460 1 2461
spec 2456 5 2462
subst 2453 2447 2442 2463 2451
subst 2446 2447 69 2452 2464
mp 2443 2444 2465
intro 2466
mp 2441 961 2467
intro 2468
gen 2469
mp 412 961 2470
intro 2471
dne 2472
intro 2473
gen 2474
gen 2475
gen 2476
mp 807 2437 2477
intro 2478
spec 97 5 961
mp 783 961 2480
mp 97 961 1869
spec 778 1 961
spec 777 51 2483
mp 249 2154 961
mp 253 2485 961
mp 254 2484 2486
intro 2487
intro 2488
gen 2489
mp 790 2482 2490
intro 2491
mp 793 2481 2492
intro 2493
intro 2494
gen 2495
gen 2496
mp 799 2479 2497
intro 2498
spec 92 5 961
subst 421 5 1 961 2500
intro 2501
gen 2502
gen 2503
mp 779 2499 2504
intro 2505
* 127 740
= 59 2507
imp 2508 89
all 2509
imp 2510 89
* 127 448
= 59 2512
imp 2513 89
all 2514
imp 2515 89
* 142 1344
= 59 2517
imp 2518 89
all 2519
imp 2520 89
* 142 740
= 59 2522
imp 2523 89
all 2524
imp 2525 89
imp 2526 253
imp 2521 2527
all 2528
imp 2529 89
imp 2516 2530
imp 2531 89
imp 2532 89
imp 2511 2533
imp 2534 89
imp 2535 89
all 2536
v n8
* 448 2538
= 59 2539
imp 2540 89
all 2541
imp 2542 89
imp 2543 388
all 2544
imp 2545 89
imp 253 2546
imp 2547 89
imp 2548 89
imp 2521 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
* 5 127
* 5 142
spec 710 2556 961
spec 2554 2555 2557
= 70 2262
imp 2559 89
all 2560
imp 2561 89
= 335 2512
imp 2563 89
all 2564
imp 2565 89
= 335 2507
imp 2567 89
all 2568
imp 2569 89
mp 2532 961 961
intro 2571
intro 2572
mp 2534 961 2573
intro 2574
dne 2575
mp 2529 961 961
intro 2577
intro 2578
mp 2531 2576 2579
intro 2580
dne 2581
spec 2528 17 2582
= 754 754
spec 2568 448 961
refl 754
law 2586
mp 2584 2585 2587
intro 2588
mp 2570 2583 2589
= 759 759
spec 2564 142 961
refl 759
law 2593
mp 2591 2592 2594
intro 2595
mp 2566 2590 2596
* 142 448
= 335 2598
imp 2599 89
all 2600
imp 2601 89
= 70 2598
imp 2603 89
all 2604
imp 2605 89
imp 421 1309
imp 509 2607
= 451 17
imp 2609 89
all 2610
imp 2611 89
imp 444 1313
imp 2612 2613
all 2614
spec 715 17 961
spec 2615 5 2616
spec 2608 2262 2617
= 335 2522
imp 2619 89
all 2620
imp 2621 89
= 335 2517
imp 2623 89
all 2624
imp 2625 89
* 448 1344
= 59 2627
imp 2628 89
all 2629
imp 2630 89
imp 2631 249
imp 2543 2632
= 70 2522
imp 2634 89
all 2635
imp 2636 89
all 2633
imp 2638 89
imp 2637 2639
= 70 2517
imp 2641 89
all 2642
imp 2643 89
imp 2640 89
imp 2645 89
imp 2644 2646
mp 2645 961 961
intro 2648
intro 2649
mp 2647 961 2650
intro 2651
dne 2652
mp 2638 961 961
intro 2654
intro 2655
mp 2640 2653 2656
intro 2657
dne 2658
spec 2633 17 2659
mp 2626 2660 961
mp 2622 2661 961
mp 413 2618 2662
* 448 740
= 59 2664
imp 2665 89
all 2666
imp 2667 89
* 2087 1
= 2669 449
imp 2670 89
all 2671
imp 2672 89
imp 444 2673
* 1626 1
= 2675 987
imp 2676 89
all 2677
imp 2678 89
imp 444 2679
all 2680
spec 724 127 961
spec 2681 1 2682
spec 2674 142 2683
= 59 2538
imp 2685 89
all 2686
imp 2687 89
imp 2176 744
imp 2688 2689
= 451 740
imp 2691 89
all 2692
imp 2693 89
all 2690
imp 2695 89
imp 2694 2696
= 451 1344
imp 2698 89
all 2699
imp 2700 89
imp 2697 89
imp 2702 89
imp 2701 2703
mp 2702 961 961
intro 2705
intro 2706
mp 2704 961 2707
intro 2708
dne 2709
mp 2695 961 961
intro 2711
intro 2712
mp 2697 2710 2713
intro 2714
dne 2715
spec 2690 1 2716
= 2454 2517
imp 2718 89
all 2719
imp 2720 89
imp 662 89
= 142 0
imp 2723 89
imp 2673 444
imp 2724 2725
= 448 0
imp 2727 89
imp 2679 444
imp 2728 2729
all 2730
spec 730 127 961
spec 2731 1 2732
spec 2726 740 2733
mp 2722 2734 961
= 1 482
refl 335
law 2737
subst 2736 335 5 961 2738
mp 2644 961 961
intro 2740
intro 2741
mp 2647 961 2742
intro 2743
dne 2744
subst 2543 5 335 2739 2745
mp 2721 2735 2746
mp 2176 2717 2747
= 2454 2522
imp 2749 89
all 2750
imp 2751 89
spec 2726 448 2733
mp 2722 2753 961
mp 2637 961 961
intro 2755
intro 2756
mp 2640 2653 2757
intro 2758
dne 2759
subst 2631 5 335 2739 2760
mp 2752 2754 2761
mp 744 2748 2762
mp 522 2684 2763
subst 2668 335 5 961 2764
mp 2606 2663 2765
mp 2602 961 2766
intro 2767
gen 2768
mp 420 2597 2769
intro 2770
dne 2771
mp 2562 961 2772
intro 2773
gen 2774
mp 2537 2558 2775
intro 2776
dne 2777
mp 768 961 2778
intro 2779
= 1 764
= 2295 0
spec 49 17 961
subst 2782 0 5 1892 2783
refl 2294
law 2785
subst 2781 2294 0 2784 2786
spec 102 1 961
subst 444 0 2294 2787 2788
mp 768 961 2789
intro 2790
mp 1875 2780 2791
intro 2792
dne 2793
intro 2794
intro 2795
intro 2796
gen 2797
gen 2798
gen 2799
gen 2800
gen 2801
mp 776 2506 2802
intro 2803
spec 411 1 961
= 142 208
imp 2806 89
all 2807
spec 213 127 961
mp 2722 2809 961
= 163 17
* 163 208
= 2812 235
* 161 208
* 127 208
= 2814 2815
= 161 127
imp 2816 2817
* 2122 208
= 2819 236
= 2122 5
imp 2820 2821
all 2822
spec 244 163 961
spec 2823 17 2824
spec 2818 1 2825
* 161 1
= 2827 335
* 161 448
= 2829 1
* 609 5
* 2162 17
= 2832 1
= 451 1642
spec 66 142 961
spec 2834 17 2835
subst 2833 161 759 2836 961
* 5 2262
= 1 2832
* 2262 5
* 2598 17
= 2841 1
* 127 2556
* 142 754
= 2844 1
* 2555 142
* 759 1
* 17 484
= 2847 2848
* 163 1
* 127 59
= 2850 2851
all 2852
spec 86 5 961
spec 2853 127 2854
spec 2849 142 2855
* 163 142
= 2829 1642
* 1 142
= 484 2859
spec 66 127 961
spec 2860 5 2861
refl 2857
law 2863
subst 2858 163 2555 2862 2864
= 1 2829
* 142 70
= 2827 2867
spec 2460 5 2461
spec 2868 142 2869
subst 2866 2857 2843 2870 2864
subst 2845 2857 2846 2865 2871
subst 2845 2846 2838 2856 2872
* 127 482
* 142 2087
= 2875 484
spec 2834 5 2835
refl 2874
law 2878
subst 2876 482 2556 2877 2879
* 2598 1
* 142 451
= 2881 2882
spec 2460 142 2461
spec 2883 5 2884
subst 2842 2874 2843 2880 2885
subst 2842 2843 2838 2873 2886
= 2832 2405
spec 2834 127 2835
refl 2831
law 2890
subst 2888 609 2262 2889 2891
subst 2833 2840 2838 2887 2892
subst 2839 2831 2838 2893 2891
subst 2830 2846 2838 2856 2865
subst 2830 2838 2831 2894 2895
subst 2830 2831 759 2837 2896
subst 2828 142 208 961 2897
mp 2813 2826 2898
mp 2811 961 2899
intro 2900
gen 2901
mp 2808 2810 2902
intro 2903
dne 2904
mp 441 2805 2905
intro 2906
mp 413 961 2907
intro 2908
gen 2909
mp 720 961 2910
intro 2911
dne 2912
intro 2913
intro 2914
gen 2915
gen 2916
gen 2917
mp 731 2804 2918
intro 2919
* 609 1
= 2921 161
imp 2922 89
all 2923
imp 2924 89
spec 2923 1 961
= 2831 1
* 127 70
* 142 163
= 2929 484
refl 2928
law 2931
subst 2930 70 5 961 2932
* 1 764
= 1 2929
= 2929 1
* 127 2405
* 142 2555
= 2938 1
* 1 551
* 5 609
= 2941 59
spec 2860 17 2861
refl 2940
law 2944
subst 2942 551 764 2943 2945
* 2295 17
* 2556 1
* 5 484
= 2948 2949
spec 86 1 961
spec 85 127 2951
spec 2950 17 2952
* 335 17
* 482 127
= 2955 2295
spec 2860 1 2861
refl 2954
law 2958
subst 2956 335 2295 2957 2959
= 1 2955
spec 2456 17 2462
subst 2961 2954 2937 2962 2959
subst 2939 2954 2947 2960 2963
subst 2939 2947 2940 2953 2964
subst 2939 2940 2934 2946 2965
subst 2930 70 2405 2408 2932
subst 2936 2937 2934 2966 2967
subst 2935 2928 2934 2968 2932
* 764 1
= 2840 1
* 17 2295
= 2843 1
* 2405 127
* 2555 1
* 5 335
= 2975 2976
spec 85 17 2951
spec 2977 127 2978
* 70 127
= 2857 2859
refl 2980
law 2982
subst 2981 70 2405 2408 2983
= 1 2857
all 2456
spec 86 17 961
spec 2986 1 2987
spec 2852 127 2988
subst 2985 2980 2972 2989 2983
subst 2973 2980 2974 2984 2990
subst 2973 2974 2934 2979 2991
* 17 335
= 2874 335
refl 2993
law 2995
subst 2994 335 2295 2957 2996
* 2262 1
* 127 484
= 2998 2999
spec 2986 127 2987
spec 3000 1 3001
subst 2971 2993 2972 2997 3002
subst 2971 2972 2934 2992 3003
= 2831 64
refl 717
law 3006
subst 3005 551 764 2943 3007
subst 2927 2970 2934 3004 3008
subst 2927 2934 2928 2969 3009
subst 2927 2928 163 2933 3010
mp 718 2926 3011
intro 3012
mp 2925 961 3013
intro 3014
gen 3015
mp 443 961 3016
intro 3017
dne 3018
intro 3019
gen 3020
gen 3021
gen 3022
mp 725 2920 3023
intro 3024
= 484 17
imp 3026 89
all 3027
imp 3028 89
= 451 127
imp 3030 89
all 3031
imp 3032 89
= 2455 17
spec 3031 59 961
* 448 69
= 3036 1
* 2087 5
= 3038 1
= 3038 64
refl 2454
law 3041
subst 3040 482 127 961 3042
subst 3039 335 17 961 3043
= 1 3038
* 448 70
= 2669 3046
* 987 1
* 740 59
= 3048 3049
all 3050
spec 86 142 961
spec 3051 5 3052
spec 3047 1 3053
subst 3045 2454 2455 3054 3042
subst 3037 2454 17 3044 3055
mp 3034 3035 3056
intro 3057
mp 3033 961 3058
intro 3059
gen 3060
mp 412 961 3061
intro 3062
dne 3063
mp 3029 961 3064
intro 3065
gen 3066
mp 412 961 3067
intro 3068
dne 3069
intro 3070
intro 3071
gen 3072
gen 3073
gen 3074
mp 716 3025 3075
intro 3076
imp 522 388
all 3078
imp 3079 89
imp 253 3080
imp 3081 89
imp 3082 89
imp 387 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 1254 3088
= 25 142
imp 3090 89
all 3091
imp 3092 89
imp 3093 705
all 3094
spec 708 5 961
spec 3095 5 3096
spec 3089 1 3097
mp 2069 3098 2101
gen 3099
gen 3100
mp 711 3077 3101
intro 3102
= 25 291
imp 3104 89
all 3105
imp 3106 89
imp 3107 705
all 3108
all 3109
imp 708 3110
all 3111
= 25 0
imp 3113 89
all 3114
imp 3115 89
imp 3116 705
all 3117
all 3118
ind 708
imp 249 269
all 3121
imp 3122 89
imp 92 3123
imp 3124 89
imp 3125 89
imp 253 3126
imp 3127 89
spec 703 1 961
= 70 17
imp 3130 89
all 3131
imp 3132 89
imp 249 249
imp 253 3134
all 3135
imp 3136 89
imp 3133 3137
imp 3138 89
imp 3139 89
imp 444 3140
imp 3141 89
spec 267 5 961
mp 3116 3143 961
subst 354 5 0 3144 1891
spec 277 1 961
subst 3142 0 5 3145 3146
mp 3128 3129 3147
intro 3148
intro 3149
gen 3150
gen 3151
mp 3119 3120 3152
imp 328 1409
= 336 17
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
imp 313 3159
imp 3160 89
imp 334 3161
imp 3162 89
imp 3154 3163
imp 3164 89
imp 3165 89
all 3166
spec 379 1 961
spec 378 5 3168
imp 692 89
all 3170
imp 3171 89
imp 539 89
all 3173
= 8 142
imp 3175 89
all 3176
imp 3177 89
= 25 448
imp 3179 89
all 3180
imp 3181 89
imp 3182 705
= 25 740
imp 3184 89
all 3185
imp 3186 89
imp 3187 705
all 3188
spec 3189 1 961
spec 3183 17 3190
= 7 582
imp 3192 89
all 3193
imp 3194 89
spec 382 1 961
spec 381 127 3196
= 128 582
imp 3198 89
all 3199
imp 3200 89
spec 1097 291 1107
mp 3162 961 961
intro 3203
intro 3204
mp 3164 961 3205
intro 3206
dne 3207
= 0 17
imp 3209 89
= 2 127
imp 3211 89
all 3212
imp 3213 89
spec 1984 17 1985
spec 112 17 961
mp 3214 3215 3216
subst 206 0 17 961 1990
mp 328 961 3218
intro 3219
mp 3210 3217 3220
mp 334 3208 3221
mp 313 961 961
intro 3223
intro 3224
mp 3160 3222 3225
intro 3226
dne 3227
mp 313 3202 3228
mp 3201 3229 961
mp 3195 3197 3230
mp 3178 3191 3231
imp 744 523
all 3233
imp 3234 89
imp 387 3235
imp 3236 89
imp 3237 89
imp 522 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
spec 3241 1 961
= 17 127
imp 2723 3245
= 279 448
imp 3247 89
all 3248
imp 3249 89
+ 451 127
= 3251 142
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
imp 608 3256
imp 3257 89
imp 3250 3258
imp 3259 89
imp 3246 3260
imp 3261 89
imp 744 253
imp 387 3263
all 3264
imp 3265 89
imp 522 3266
imp 3267 89
imp 3268 89
imp 249 3269
imp 3270 89
imp 3271 3240
imp 3262 3272
= 5 142
imp 2727 3274
= 279 740
imp 3276 89
all 3277
imp 3278 89
= 184 740
imp 3280 89
all 3281
imp 3282 89
+ 989 17
= 3284 448
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
imp 3283 3289
imp 3290 89
imp 3279 3291
imp 3292 89
imp 3275 3293
imp 3294 89
imp 2176 253
imp 249 3296
all 3297
imp 3298 89
imp 744 3299
imp 3300 89
imp 3301 89
imp 253 3302
imp 3303 89
imp 2176 3263
all 3305
imp 3306 89
imp 522 3307
imp 3308 89
imp 3309 89
imp 744 3310
imp 3311 89
imp 3304 3312
imp 3295 3313
all 3314
= 740 0
imp 3316 663
= 279 1344
imp 3318 89
all 3319
imp 3320 89
= 184 1344
imp 3322 89
all 3323
imp 3324 89
+ 1347 17
= 3326 127
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
imp 3325 3331
imp 3332 89
imp 3321 3333
imp 3334 89
imp 3317 3335
imp 3336 89
imp 2688 253
imp 249 3338
all 3339
imp 3340 89
imp 2176 3341
imp 3342 89
imp 3343 89
imp 253 3344
imp 3345 89
imp 2688 397
all 3347
imp 3348 89
imp 249 3349
imp 3350 89
imp 3351 89
imp 2176 3352
imp 3353 89
imp 3346 3354
imp 3337 3355
all 3356
all 3357
spec 697 127 961
spec 3358 17 3359
spec 3315 5 3360
spec 3273 1 3361
mp 684 3362 961
mp 539 3363 961
mp 692 3244 3364
intro 3365
mp 3243 961 3366
intro 3367
gen 3368
mp 3174 3232 3369
intro 3370
dne 3371
mp 3172 961 3372
intro 3373
gen 3374
mp 3167 3169 3375
intro 3376
dne 3377
mp 705 961 3378
intro 3379
subst 3142 0 5 1892 3146
mp 3128 3129 3381
intro 3382
mp 705 961 3383
intro 3384
mp 1875 3380 3385
intro 3386
dne 3387
intro 3388
gen 3389
gen 3390
intro 3391
gen 3392
mp 3112 3153 3393
mp 709 3103 3394
intro 3395
imp 522 3263
all 3397
imp 3398 89
imp 522 3399
imp 3400 89
imp 3401 89
imp 387 3402
imp 3403 89
imp 3404 3240
imp 744 388
all 3406
imp 3407 89
imp 253 3408
imp 3409 89
imp 3410 89
imp 522 3411
imp 3412 89
imp 249 3263
all 3414
imp 3415 89
imp 522 3416
imp 3417 89
imp 3418 89
imp 253 3419
imp 3420 89
imp 3413 3421
all 3422
spec 408 17 961
spec 3423 127 3424
spec 3405 1 3425
= 460 1067
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
+ 448 989
= 1492 3434
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3271 3404
imp 3441 3442
+ 448 1345
= 3444 1512
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 522 3296
all 3452
imp 3453 89
imp 744 3454
imp 3455 89
imp 3456 89
imp 387 3457
imp 3458 89
imp 3459 3304
imp 3451 3460
all 3461
* 2538 5
+ 142 3463
* 2538 1
+ 127 3465
= 3464 3466
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 387 3338
all 3474
imp 3475 89
imp 2176 3476
imp 3477 89
imp 3478 89
imp 249 3479
imp 3480 89
imp 3481 3346
imp 3473 3482
all 3483
all 3484
spec 544 127 961
spec 3485 5 3486
spec 3462 17 3487
spec 3443 1 3488
imp 2723 329
+ 451 5
= 3491 142
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
imp 618 3496
imp 3497 89
imp 3250 3498
imp 3499 89
imp 3490 3500
imp 3501 89
= 1076 3434
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 3502 3509
= 1 142
imp 353 3511
= 364 448
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
imp 363 3517
imp 3518 89
imp 359 3519
imp 3520 89
imp 3512 3521
imp 3522 89
+ 740 335
= 432 3524
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3523 3531
all 3532
spec 660 17 961
spec 3533 127 3534
spec 3510 5 3535
mp 684 3536 961
mp 3433 3489 3537
mp 539 3538 961
mp 531 3426 3539
intro 3540
intro 3541
gen 3542
gen 3543
gen 3544
gen 3545
mp 698 3396 3546
intro 3547
imp 328 206
= 1945 142
imp 3550 89
imp 550 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 334 3556
imp 3557 89
imp 3549 3558
imp 3559 89
imp 3560 89
all 3561
= 314 448
imp 3563 89
imp 313 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 359 3569
imp 3570 89
imp 569 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
spec 577 17 961
spec 3576 5 3577
+ 448 484
= 483 3579
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
spec 3584 1 961
+ 5 70
+ 127 2004
= 3588 3589
spec 652 0 961
= 432 1
+ 163 17
= 3593 1
* 127 0
+ 142 3595
= 1 3596
= 3596 1
add0 127
law 3599
= 3596 143
refl 3589
law 3602
subst 3601 2004 0 2006 3603
subst 3598 1406 127 3600 3604
subst 3597 3589 127 3605 3603
= 5 127
imp 328 3607
+ 335 17
= 3609 142
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
imp 948 3614
imp 3615 89
imp 334 3616
imp 3617 89
imp 3608 3618
imp 3619 89
imp 662 353
= 162 448
imp 3622 89
imp 618 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 668 3628
imp 3629 89
imp 3621 3630
imp 3631 89
imp 662 3511
+ 484 5
= 3634 448
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
imp 550 3639
imp 3640 89
imp 668 3641
imp 3642 89
imp 3633 3643
imp 3644 89
imp 3645 3550
imp 3632 3646
imp 2723 353
= 7 740
imp 3649 89
all 3650
imp 3651 89
= 2088 740
imp 3653 89
imp 3652 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3250 3659
imp 3660 89
imp 3648 3661
imp 3662 89
= 1 448
imp 2723 3664
= 3491 740
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
imp 618 3670
imp 3671 89
imp 3250 3672
imp 3673 89
imp 3665 3674
imp 3675 89
imp 3676 620
imp 3663 3677
all 3678
= 552 1344
imp 3680 89
imp 550 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 334 3686
imp 3687 89
imp 546 3688
imp 3689 89
= 1 740
imp 328 3691
= 336 1344
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 313 3697
imp 3698 89
imp 334 3699
imp 3700 89
imp 3692 3701
imp 3702 89
= 314 740
imp 3703 3704
imp 3690 3705
all 3706
all 3707
spec 648 127 961
spec 3708 17 3709
spec 3679 1 3710
spec 3647 5 3711
mp 3560 3712 961
mp 3620 3713 961
subst 3594 127 3589 3606 3714
+ 2405 5
= 1 3593
= 3593 42
refl 364
law 3719
subst 3718 70 2405 2408 3720
subst 3717 364 3716 3721 3720
+ 5 2405
spec 15 5 961
spec 1043 2405 3724
= 432 25
refl 3588
law 3727
subst 3726 70 2405 2408 3728
subst 3592 3723 3716 3725 3729
subst 3592 3716 364 3722 3730
subst 3592 364 3589 3715 3731
mp 3590 3591 3732
intro 3733
mp 654 3587 3734
intro 3735
mp 3586 961 3736
intro 3737
gen 3738
mp 3562 3578 3739
intro 3740
dne 3741
intro 3742
gen 3743
gen 3744
gen 3745
mp 661 3548 3746
intro 3747
imp 662 328
+ 609 1
= 3750 448
imp 3751 89
imp 618 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 668 3757
imp 3758 89
imp 3749 3759
imp 3760 89
imp 3645 556
imp 3761 3762
imp 668 3763
imp 3676 623
imp 3663 3765
imp 3250 3766
all 3767
imp 3704 89
imp 313 3769
imp 3770 89
imp 3703 3771
imp 3690 3772
imp 334 3773
all 3774
all 3775
spec 642 127 961
spec 3776 17 3777
spec 3768 5 3778
spec 3764 1 3779
mp 334 3780 3221
mp 563 3781 961
mp 347 3782 961
mp 315 961 961
intro 3784
intro 3785
mp 317 3783 3786
intro 3787
dne 3788
mp 315 961 3789
intro 3790
+ 551 5
= 3792 1
mp 330 961 961
intro 3794
intro 3795
mp 346 961 3796
intro 3797
dne 3798
mp 328 3799 961
spec 3 1 961
= 3792 13
= 551 1
spec 49 5 961
= 551 2405
subst 3805 17 0 961 2305
subst 3803 1929 0 3804 3806
refl 314
law 3808
subst 3802 69 0 3807 3809
subst 3793 2 1 3801 3810
subst 3793 1 127 3800 3811
mp 315 961 3812
intro 3813
mp 726 3791 3814
intro 3815
dne 3816
intro 3817
intro 3818
gen 3819
gen 3820
gen 3821
gen 3822
mp 649 3748 3823
intro 3824
mp 560 961 961
intro 3826
intro 3827
mp 562 961 3828
intro 3829
dne 3830
mp 334 3831 961
= 3792 142
imp 3833 89
imp 672 3834
imp 3835 89
= 673 448
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
imp 672 3841
imp 3842 89
imp 608 3838
imp 3844 89
+ 2162 1
= 3846 740
imp 3847 89
imp 3652 3848
imp 3849 89
imp 663 89
imp 1399 3851
= 184 448
imp 3853 89
all 3854
imp 3855 89
+ 609 5
= 3857 448
imp 3858 89
imp 3856 3859
imp 3860 89
= 604 740
imp 3862 89
all 3863
imp 3864 89
+ 2162 17
= 3866 740
imp 3867 89
imp 3865 3868
imp 3869 89
+ 449 1
= 3871 740
imp 3872 89
imp 3652 3873
imp 3874 89
= 142 5
imp 3876 626
imp 3877 89
imp 3875 3878
imp 3870 3879
= 583 1344
imp 3881 89
all 3882
imp 3883 89
* 740 448
+ 3885 127
= 3886 1344
imp 3887 89
imp 3884 3888
imp 3889 89
= 7 1344
imp 3891 89
all 3892
imp 3893 89
+ 987 1
= 3895 1344
imp 3896 89
imp 3894 3897
imp 3898 89
= 448 5
imp 3900 1400
imp 3901 89
imp 3899 3902
imp 3890 3903
all 3904
= 604 2538
imp 3906 89
all 3907
imp 3908 89
* 1344 740
+ 3910 17
= 3911 2538
imp 3912 89
imp 3909 3913
imp 3914 89
= 7 2538
imp 3916 89
all 3917
imp 3918 89
+ 1345 1
= 3920 2538
imp 3921 89
imp 3919 3922
imp 3923 89
= 740 5
imp 3925 626
imp 3926 89
imp 3924 3927
imp 3915 3928
all 3929
all 3930
v n9
= 604 3932
imp 3933 89
all 3934
imp 3935 89
* 2538 127
+ 3937 17
= 3938 3932
imp 3939 89
imp 3936 3940
imp 3941 89
= 7 3932
imp 3943 89
all 3944
imp 3945 89
+ 3463 1
= 3947 3932
imp 3948 89
imp 3946 3949
imp 3950 89
imp 3951 628
imp 3942 3952
all 3953
all 3954
all 3955
v n10
= 610 3957
imp 3958 89
imp 608 3959
imp 3960 89
= 619 3957
imp 3962 89
imp 618 3963
imp 3964 89
imp 3965 628
imp 3961 3966
all 3967
all 3968
all 3969
all 3970
spec 635 448 961
spec 3971 142 3972
spec 3956 127 3973
spec 3931 5 3974
spec 3905 1 3975
spec 3880 17 3976
mp 3861 3977 961
mp 3845 3978 961
mp 663 961 961
intro 3980
intro 3981
mp 3852 3979 3982
intro 3983
dne 3984
subst 3850 5 17 3985 961
intro 3986
mp 608 961 961
mp 3837 3988 961
intro 3989
mp 3845 3987 3990
mp 614 961 3991
intro 3992
gen 3993
mp 3839 961 3994
intro 3995
dne 3996
intro 3997
mp 3840 961 961
intro 3999
intro 4000
mp 3842 961 4001
intro 4002
dne 4003
mp 3840 3998 4004
intro 4005
mp 672 961 961
intro 4007
intro 4008
mp 3842 961 4009
intro 4010
dne 4011
mp 672 4006 4012
intro 4013
imp 662 3274
imp 668 3843
imp 4016 89
imp 4015 4017
mp 4016 961 961
intro 4019
intro 4020
mp 4018 961 4021
intro 4022
dne 4023
mp 668 4024 961
mp 3843 4014 4025
intro 4026
mp 553 961 961
intro 4028
intro 4029
mp 555 961 4030
intro 4031
dne 4032
mp 553 4027 4033
intro 4034
mp 550 961 961
intro 4036
intro 4037
mp 555 961 4038
intro 4039
dne 4040
mp 550 4035 4041
intro 4042
mp 556 4043 961
mp 3836 961 4044
intro 4045
gen 4046
mp 558 3832 4047
intro 4048
dne 4049
intro 4050
intro 4051
intro 4052
gen 4053
gen 4054
gen 4055
gen 4056
mp 643 3825 4057
intro 4058
= 448 208
imp 4060 89
all 4061
spec 284 142 961
= 279 291
imp 4064 89
all 4065
imp 4066 89
= 279 582
imp 4068 89
all 4069
imp 4070 89
imp 1035 283
imp 4071 4072
imp 123 283
imp 359 4074
all 4075
spec 140 51 961
spec 4076 183 4077
spec 4073 142 4078
imp 112 289
spec 190 0 961
spec 4080 17 4081
mp 3214 4082 3216
mp 4067 4079 4083
intro 3988
intro 4085
mp 613 961 4086
intro 4087
dne 4088
mp 608 4084 4089
mp 3250 4063 4090
= 142 17
imp 624 89
imp 4092 4093
imp 4094 89
= 583 6
imp 4096 89
all 4097
imp 4098 89
* 208 142
+ 4100 127
= 4101 740
imp 4102 89
imp 4099 4103
imp 4104 89
* 208 17
+ 4106 5
= 4107 740
imp 4108 89
imp 188 4109
imp 4110 89
= 128 448
imp 4112 89
all 4113
imp 4114 89
= 1285 5
imp 4116 89
all 4117
imp 4118 89
= 8 740
imp 4120 89
all 4121
imp 4122 89
= 448 1
imp 4123 4124
imp 4119 4125
spec 229 142 961
spec 4126 17 4127
= 604 183
imp 4129 89
all 4130
imp 4131 89
* 6 127
+ 4133 17
= 4134 1344
+ 58 142
= 4136 1344
imp 4137 3178
imp 4135 4138
imp 4132 4139
= 583 291
imp 4141 89
all 4142
imp 4143 89
* 183 5
+ 4145 127
= 4146 2538
* 183 1
+ 4148 448
= 4149 2538
imp 4150 219
imp 4147 4151
imp 4144 4152
all 4153
+ 584 1
= 4155 582
imp 4156 89
all 4157
imp 4158 89
* 291 5
+ 4160 142
= 4161 3932
+ 296 17
= 4163 3932
imp 4164 219
imp 4162 4165
imp 4159 4166
all 4167
all 4168
= 590 3957
= 593 3957
imp 4171 219
imp 4170 4172
imp 588 4173
all 4174
all 4175
all 4176
v n11
= 590 4178
= 593 4178
imp 4180 219
imp 4179 4181
imp 588 4182
all 4183
all 4184
all 4185
all 4186
spec 602 740 961
spec 4187 1 4188
spec 4177 5 4189
spec 4169 127 4190
spec 4154 17 4191
spec 4140 142 4192
mp 188 4193 961
mp 4108 4194 961
mp 4102 4195 961
mp 2086 4128 4196
= 4155 183
imp 4198 89
all 4199
imp 4200 89
* 6 448
+ 4202 142
= 4203 1344
+ 58 17
= 4205 1344
imp 4206 4123
imp 4204 4207
imp 4201 4208
s 740
+ 4210 1
= 4211 291
imp 4212 89
all 4213
imp 4214 89
+ 4145 448
= 4216 2538
+ 4148 127
= 4218 2538
imp 4219 219
imp 4217 4220
imp 4215 4221
all 4222
s 1344
+ 4224 1
= 4225 582
imp 4226 89
all 4227
imp 4228 89
+ 4160 740
= 4230 3932
imp 4231 4165
imp 4229 4232
all 4233
all 4234
spec 4177 127 4189
spec 4235 5 4236
spec 4223 142 4237
spec 4209 17 4238
mp 4099 4239 961
mp 4102 4240 961
mp 4108 4241 961
mp 4115 4197 4242
mp 4092 961 4243
+ 4100 5
= 4101 4245
= 1669 42
imp 4247 4092
= 1727 13
imp 4249 3900
all 4250
spec 46 127 961
spec 4251 5 4252
spec 4248 4100 4253
= 4203 1
= 1344 1
= 4134 4205
refl 142
law 4258
subst 3664 142 17 4243 4259
refl 4107
law 4261
subst 4257 17 142 4260 4262
= 1 4134
subst 4264 4107 740 961 4262
subst 4256 4107 4245 4263 4265
subst 4255 740 4245 4266 961
mp 4246 4254 4267
mp 624 4244 4268
intro 4269
intro 4270
mp 4108 961 961
intro 4272
intro 4273
mp 4110 961 4274
intro 4275
dne 4276
mp 4108 4271 4277
intro 4278
mp 188 961 961
intro 4280
intro 4281
mp 4110 961 4282
intro 4283
dne 4284
mp 188 4279 4285
intro 4286
+ 2295 17
= 4288 1344
imp 4289 89
imp 1025 4290
imp 4291 89
subst 4292 448 208 961 961
mp 4111 4287 4293
intro 4294
mp 4102 961 961
intro 4296
intro 4297
mp 4104 961 4298
intro 4299
dne 4300
mp 4102 4295 4301
intro 4302
mp 4099 961 961
intro 4304
intro 4305
mp 4104 961 4306
intro 4307
dne 4308
mp 4099 4303 4309
intro 4310
= 4155 5
imp 4312 89
all 4313
imp 4314 89
+ 1642 142
= 4316 1344
imp 4317 89
imp 4315 4318
imp 4319 89
subst 4320 448 208 961 961
mp 4105 4311 4321
mp 4095 961 4322
intro 4323
gen 4324
mp 4062 4091 4325
intro 4326
dne 4327
intro 4328
intro 4329
gen 4330
gen 4331
gen 4332
gen 4333
gen 4334
gen 4335
mp 636 4059 4336
intro 4337
* 584 17
+ 4339 142
s 4340
+ 4341 1
= 4342 4340
imp 4343 89
all 4344
imp 4345 89
spec 196 590 961
* 584 5
+ 4348 127
+ 4349 1
= 4350 4340
imp 4351 89
all 4352
imp 4353 89
= 4342 4349
imp 4355 89
all 4356
imp 4357 89
* 4210 127
+ 4359 448
s 4360
+ 4361 1
* 4210 17
+ 4363 142
= 4362 4364
imp 4365 89
all 4366
imp 4367 89
+ 4364 1
= 4369 5
imp 4370 89
all 4371
imp 4372 89
= 4362 5
imp 4374 89
all 4375
imp 4376 89
imp 4373 4377
imp 4368 4378
* 4224 142
+ 4380 740
s 4381
+ 4382 1
= 4383 17
imp 4384 89
all 4385
imp 4386 89
= 4383 5
imp 4388 89
all 4389
imp 4390 89
imp 123 4391
imp 4387 4392
all 4393
s 590
spec 140 4395 961
spec 4394 593 4396
spec 4379 590 4397
+ 4339 584
+ 4399 1
= 4400 4349
imp 4401 89
all 4402
imp 4403 89
= 4342 4399
imp 4405 89
all 4406
imp 4407 89
+ 4359 4210
= 4362 4409
imp 4410 89
all 4411
imp 4412 89
+ 4409 1
= 4414 5
imp 4415 89
all 4416
imp 4417 89
imp 4418 4377
imp 4413 4419
+ 589 582
spec 4394 4421 4396
spec 4420 593 4422
+ 4339 582
+ 4424 1
= 4425 4399
imp 4426 89
all 4427
imp 4428 89
= 4342 4424
imp 4430 89
all 4431
imp 4432 89
+ 4359 584
= 4362 4434
imp 4435 89
all 4436
imp 4437 89
+ 4434 1
= 4439 5
imp 4440 89
all 4441
imp 4442 89
imp 4443 4377
imp 4438 4444
+ 589 291
spec 4394 4446 4396
spec 4445 4421 4447
= 4395 4446
= 4341 1
imp 4450 4377
spec 125 4395 961
spec 4451 4446 4452
= 1 4424
addS 589 127
law 4455
refl 4446
law 4457
subst 4454 4446 4395 4456 4458
mp 4449 4453 4459
mp 4433 4448 4460
+ 4339 1
= 4462 4339
imp 4463 89
all 4464
imp 4465 89
+ 4359 1
= 4467 4359
imp 4468 89
all 4469
imp 4470 89
+ 4359 5
= 4439 4472
imp 4473 89
all 4474
imp 4475 89
imp 4315 4476
imp 4471 4477
+ 4380 1
= 4479 4380
imp 4480 89
all 4481
imp 4482 89
+ 4380 17
+ 4484 1
+ 4380 5
= 4485 4486
imp 4487 89
all 4488
imp 4489 89
imp 123 4490
imp 4483 4491
all 4492
s 2538
* 4494 448
+ 4495 1
= 4496 127
imp 4497 89
all 4498
imp 4499 89
+ 4495 17
+ 4501 1
= 4502 150
imp 4503 89
all 4504
imp 4505 89
imp 123 4506
imp 4500 4507
all 4508
all 4509
spec 159 589 961
spec 4510 589 4511
spec 4493 291 4512
spec 4478 582 4513
spec 107 589 961
mp 4466 4514 4515
mp 588 4516 961
mp 4429 4461 4517
mp 4408 4423 4518
+ 4348 1
= 4520 4349
imp 4521 89
all 4522
imp 4523 89
= 4400 4348
imp 4525 89
all 4526
imp 4527 89
= 4414 4363
imp 4529 89
all 4530
imp 4531 89
+ 4363 1
= 4533 5
imp 4534 89
all 4535
imp 4536 89
imp 4537 4418
imp 4532 4538
+ 4380 4224
+ 4540 1
= 4541 17
imp 4542 89
all 4543
imp 4544 89
= 4541 5
imp 4546 89
all 4547
imp 4548 89
imp 123 4549
imp 4545 4550
all 4551
spec 140 4421 961
spec 4552 592 4553
spec 4539 593 4554
* 584 183
+ 4556 1
= 4557 4348
imp 4558 89
all 4559
imp 4560 89
= 4400 4556
imp 4562 89
all 4563
imp 4564 89
* 4210 291
= 4414 4566
imp 4567 89
all 4568
imp 4569 89
+ 4566 1
= 4571 5
imp 4572 89
all 4573
imp 4574 89
imp 4575 4418
imp 4570 4576
* 582 6
spec 4552 4578 4553
spec 4577 592 4579
= 4421 4578
= 4399 1
imp 4582 4418
spec 125 4421 961
spec 4583 4578 4584
= 1 4556
mulS 582 5
law 4587
refl 4578
law 4589
subst 4586 4578 4421 4588 4590
mp 4581 4585 4591
mp 4565 4580 4592
= 4155 584
imp 4594 89
all 4595
imp 4596 89
= 4211 4210
imp 4598 89
all 4599
imp 4600 89
* 4210 5
= 4571 4602
imp 4603 89
all 4604
imp 4605 89
imp 1025 4606
imp 4601 4607
= 4225 4224
imp 4609 89
all 4610
imp 4611 89
* 4224 17
+ 4613 1
* 4224 5
= 4614 4615
imp 4616 89
all 4617
imp 4618 89
imp 123 4619
imp 4612 4620
all 4621
+ 4494 1
= 4623 127
imp 4624 89
all 4625
imp 4626 89
* 4494 17
+ 4628 1
= 4629 163
imp 4630 89
all 4631
imp 4632 89
imp 123 4633
imp 4627 4634
all 4635
all 4636
spec 172 582 961
spec 4637 582 4638
spec 4622 6 4639
spec 4608 1 4640
spec 107 582 961
mp 4597 4641 4642
mp 201 4643 961
mp 4561 4593 4644
mp 4528 4555 4645
= 593 593
spec 4522 17 961
refl 593
law 4649
mp 4647 4648 4650
intro 4651
mp 4524 4646 4652
mp 4404 4519 4653
mp 4358 4398 4654
= 593 590
= 4349 1
imp 4657 4373
spec 125 593 961
spec 4658 590 4659
= 1 4340
refl 590
law 4662
subst 4661 590 448 961 4663
subst 4657 448 590 4664 961
mp 4656 4660 4665
mp 4354 4655 4666
mp 4346 4347 4667
intro 4668
imp 219 89
spec 580 1 961
spec 579 5 4671
mp 4670 4672 961
mp 201 4669 4673
intro 4674
dne 4675
intro 4676
intro 4677
intro 4678
gen 4679
gen 4680
gen 4681
gen 4682
gen 4683
gen 4684
mp 603 4338 4685
intro 4686
imp 1409 89
spec 225 1 961
spec 224 5 4689
imp 1165 975
spec 221 5 961
spec 4691 1 4692
mp 215 4693 961
mp 219 4690 4694
spec 2056 1 2057
subst 1409 1 5 961 1411
mp 119 4696 4697
mp 123 961 4698
intro 4699
mp 4688 4695 4700
intro 4701
gen 4702
gen 4703
mp 581 4687 4704
intro 4705
= 314 142
imp 4707 89
imp 313 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 283 4716
spec 326 5 961
spec 4717 1 4718
mp 283 4719 1994
imp 3562 89
imp 662 206
imp 623 89
all 4723
imp 4724 89
imp 668 4725
imp 4726 89
imp 4722 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
spec 4730 5 961
imp 556 3761
imp 623 3663
all 4735
imp 3771 3690
all 4737
all 4738
spec 567 127 961
spec 4739 17 4740
spec 4736 5 4741
spec 4734 1 4742
mp 318 4743 961
mp 563 4733 4744
intro 4745
mp 4732 961 4746
intro 4747
gen 4748
mp 320 961 4749
intro 4750
dne 4751
mp 4721 961 4752
intro 4753
gen 4754
mp 323 4720 4755
intro 4756
dne 4757
mp 576 961 4758
intro 4759
= 0 0
imp 206 4761
* 5 0
+ 4763 1
= 4764 17
imp 4765 89
imp 363 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
imp 283 4771
imp 4772 89
imp 4762 4773
imp 4774 89
spec 574 0 961
intro 1990
mp 4762 961 4777
imp 283 1982
spec 204 0 961
spec 4779 1 4780
mp 283 4781 961
mp 1981 4782 1412
intro 4783
dne 4784
intro 4785
mp 4772 4778 4786
intro 4787
mp 4775 4776 4788
intro 4789
mp 576 961 4790
intro 4791
mp 207 4760 4792
intro 4793
dne 4794
gen 4795
gen 4796
mp 578 4706 4797
intro 4798
spec 4779 17 4780
= 279 183
imp 4801 89
all 4802
imp 4803 89
imp 201 283
imp 4804 4805
spec 4076 208 4077
spec 4806 17 4807
spec 4080 1 4081
mp 112 4809 1987
mp 289 4808 4810
mp 317 961 3225
intro 4812
dne 4813
mp 313 4811 4814
mp 334 4800 4815
refl 17
law 4817
subst 329 17 0 961 4818
mp 3209 4816 4819
intro 4820
dne 4821
intro 4822
mp 546 961 4823
spec 557 1 961
mp 318 4825 961
intro 4826
intro 4827
mp 560 4824 4828
intro 4829
intro 4830
gen 4831
gen 4832
gen 4833
gen 4834
mp 568 4799 4835
intro 4836
+ 127 69
+ 0 70
= 4838 4839
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
spec 446 1 961
spec 445 5 4847
+ 142 69
= 4849 4839
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
+ 142 70
= 4838 4857
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
+ 142 163
+ 448 335
= 4865 4866
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
+ 448 163
+ 17 335
= 4874 4875
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
= 4865 4875
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4882 4889
imp 4873 4890
+ 448 482
= 4892 494
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
= 4892 485
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 492 4906
imp 4899 4907
all 4908
spec 480 1 961
spec 479 5 4910
spec 4909 17 4911
spec 4891 0 4912
+ 127 70
= 4849 4914
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
= 432 4866
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4882 4928
spec 504 1 961
spec 503 17 4930
spec 4929 5 4931
imp 1381 4882
imp 2238 4933
= 335 740
imp 4935 89
all 4936
imp 4937 89
+ 17 1347
= 1346 4939
imp 4940 89
all 4941
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
imp 4946 492
imp 4938 4947
all 4948
spec 514 1 961
spec 513 127 4950
spec 4949 17 4951
spec 4934 5 4952
mp 528 961 961
intro 4954
intro 4955
mp 530 961 4956
intro 4957
dne 4958
mp 387 961 961
intro 4960
intro 4961
mp 527 4959 4962
intro 4963
dne 4964
mp 387 4953 4965
mp 459 4966 961
mp 4921 4932 4967
mp 4864 4913 4968
spec 517 1 961
spec 516 17 4970
mp 249 961 961
intro 4972
intro 4973
mp 530 961 4974
intro 4975
dne 4976
mp 249 4971 4977
mp 4856 4969 4978
mp 4846 4848 4979
mp 253 961 4980
mp 387 961 4965
imp 744 249
imp 522 4983
all 4984
imp 4985 89
imp 2238 4986
imp 4987 89
imp 4988 89
imp 2420 4989
mp 4988 961 961
intro 4991
intro 4992
mp 4990 961 4993
intro 4994
dne 4995
mp 4985 961 961
intro 4997
intro 4998
mp 4987 4996 4999
intro 5000
dne 5001
spec 4984 1 5002
+ 448 69
= 5004 4839
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
spec 445 127 4847
= 5004 4857
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
+ 740 163
= 5020 4866
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
= 5020 4875
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 4882 5034
imp 5027 5035
+ 1344 482
= 5037 494
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
= 5037 485
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 492 5051
imp 5044 5052
all 5053
spec 479 127 4910
spec 5054 17 5055
spec 5036 0 5056
+ 448 70
= 4849 5058
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
spec 4929 127 4931
= 70 740
imp 5067 89
all 5068
imp 5069 89
= 3444 4939
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 5077 4882
imp 5070 5078
= 335 1344
imp 5080 89
all 5081
imp 5082 89
+ 127 3463
+ 17 3465
= 5084 5085
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
imp 5092 492
imp 5083 5093
all 5094
spec 513 142 4950
spec 5095 17 5096
spec 5079 127 5097
mp 522 5098 961
= 1795 4939
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
+ 17 1345
+ 740 1347
= 5107 5108
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 5106 5115
+ 17 3463
= 5117 3466
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 5092 5124
all 5125
spec 504 142 961
spec 5126 127 5127
spec 5116 17 5128
mp 1794 5129 961
mp 3441 5099 5130
mp 5065 5066 5131
mp 5019 5057 5132
mp 249 4971 961
mp 4856 5133 5134
mp 5011 5012 5135
mp 387 5003 5136
mp 522 5137 961
intro 5138
intro 5139
gen 5140
mp 533 4982 5141
intro 5142
mp 536 4981 5143
intro 5144
intro 5145
intro 5146
gen 5147
gen 5148
gen 5149
gen 5150
mp 545 4837 5151
intro 5152
= 483 1438
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
+ 17 3595
= 5161 433
imp 5162 89
all 5163
imp 5164 89
spec 5158 0 961
+ 5 2004
= 5167 4839
spec 5163 1 961
= 5161 1
+ 0 163
= 1 5171
= 5171 1
+ 0 2405
spec 3 2405 961
= 5171 2
refl 4839
law 5177
subst 5176 70 2405 2408 5178
subst 5173 5174 2405 5175 5179
subst 5172 4839 2405 5180 5178
subst 1997 2405 4839 5181 2408
subst 625 70 4839 5182 2013
= 5161 25
refl 5167
law 5185
subst 5184 2004 0 2006 5186
subst 5170 1536 5 1539 5187
subst 5170 5 4839 5183 5188
mp 5168 5169 5189
intro 5190
mp 5165 5166 5191
intro 5192
mp 5160 961 5193
intro 5194
gen 5195
mp 443 961 5196
intro 5197
dne 5198
intro 5199
gen 5200
gen 5201
mp 518 5153 5202
intro 5203
+ 142 1347
= 3444 5205
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
+ 740 3463
+ 448 3465
= 5213 5214
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
* 1344 551
+ 448 5222
= 5223 5205
imp 5224 89
all 5225
imp 5226 89
spec 5219 69 961
* 740 69
+ 142 5229
* 740 70
+ 127 5231
= 5230 5232
spec 5225 70 961
= 5223 1
* 1626 5
+ 142 5236
* 1816 17
+ 448 5238
= 5239 1
+ 127 2675
* 1816 5
+ 142 5242
= 5243 1
* 1 1718
+ 5245 127
* 1344 163
+ 142 5247
= 1 5248
= 5248 1
+ 127 5245
spec 1670 5245 1671
= 5248 143
= 5247 1
* 740 2405
* 1344 2555
= 5256 1
* 1 1626
* 5 1816
= 5259 59
* 1 1344
= 1347 5261
spec 66 740 961
spec 5262 17 5263
refl 5258
law 5265
subst 5260 1626 1718 5264 5266
* 1687 17
* 5 1344
* 5269 1
* 5 1347
= 5270 5271
spec 85 740 2951
spec 5272 17 5273
* 989 17
* 1345 127
= 5276 2295
spec 5262 1 5263
refl 5275
law 5279
subst 5277 989 1687 5278 5280
= 1 5276
* 1345 1
* 1344 59
= 5283 5284
* 3463 1
* 2538 59
= 5286 5287
all 5288
spec 86 740 961
spec 5289 1 5290
spec 5285 17 5291
subst 5282 5275 5255 5292 5280
subst 5257 5275 5268 5281 5293
subst 5257 5268 5258 5274 5294
subst 5257 5258 5245 5267 5295
= 5247 1347
refl 5231
law 5298
subst 5297 70 2405 2408 5299
subst 5254 5255 5245 5296 5300
refl 5232
law 5302
subst 5253 5231 5245 5301 5303
subst 5250 5251 5246 5252 5304
subst 5249 5232 5246 5305 5303
= 5243 143
= 5242 1
* 1718 1
* 127 1344
* 5310 5
= 5311 1
* 17 1687
* 127 5269
= 5314 1
* 2405 740
spec 2977 740 2978
* 70 740
* 163 1344
= 5319 5261
refl 5318
law 5321
subst 5320 70 2405 2408 5322
= 1 5319
spec 2852 740 2988
subst 5324 5318 5313 5325 5322
subst 5315 5318 5316 5323 5326
subst 5315 5316 5245 5317 5327
* 17 989
* 127 1345
= 5330 335
refl 5329
law 5332
subst 5331 989 1687 5278 5333
* 5310 1
* 127 1347
= 5335 5336
spec 2986 740 2987
spec 5337 1 5338
subst 5312 5329 5313 5334 5339
subst 5312 5313 5245 5328 5340
= 5242 64
refl 2675
law 5343
subst 5342 1626 1718 5264 5344
subst 5308 5309 5245 5341 5345
refl 5241
law 5347
subst 5307 2675 5245 5346 5348
subst 5244 5251 5246 5252 5349
subst 5244 5246 5232 5306 5350
+ 142 64
= 1492 5352
= 1 1816
refl 1626
law 5355
subst 5354 1626 448 961 5356
subst 5353 448 1626 5357 1700
subst 1697 5241 5232 5351 5358
subst 1725 452 5232 5359 961
+ 448 2405
= 5239 5361
refl 5237
law 5363
subst 5362 1626 448 961 5364
subst 5240 450 5232 5360 5365
* 5 1718
+ 5367 142
= 1 5239
+ 142 5367
spec 1728 5367 1729
= 5239 1259
= 5238 1
* 1718 5
* 5310 17
= 5375 1
* 17 1648
* 17 1344
* 127 5378
= 5379 1
* 2294 740
= 2970 2993
spec 2853 17 2854
spec 5382 740 5383
* 69 740
* 551 1344
= 5386 5261
refl 5385
law 5388
subst 5387 69 2294 2298 5389
= 1 5386
= 717 2928
spec 2986 5 2987
spec 5392 740 5393
subst 5391 5385 5377 5394 5389
subst 5380 5385 5381 5390 5395
subst 5380 5381 5367 5384 5396
* 17 987
* 1344 17
* 127 5399
= 5400 335
spec 5262 5 5263
refl 5398
law 5403
subst 5401 987 1648 5402 5404
spec 5337 5 5338
subst 5376 5398 5377 5405 5406
subst 5376 5377 5367 5397 5407
= 5238 2405
refl 5236
law 5410
subst 5409 1626 1718 5264 5411
subst 5373 5374 5367 5408 5412
subst 5372 5236 5367 5413 5364
subst 5240 5370 5368 5371 5414
subst 5369 5237 5368 5415 5364
= 5223 1259
= 5222 1
* 740 2294
* 1344 764
= 5420 1
* 5 1626
* 17 1816
= 5423 70
refl 5422
law 5425
subst 5424 1626 1718 5264 5426
* 1648 17
* 5378 1
* 17 1347
= 5429 5430
spec 2853 740 2854
spec 5431 17 5432
* 987 17
* 5399 127
= 5435 2295
refl 5434
law 5437
subst 5436 987 1648 5402 5438
= 1 5435
* 5399 1
* 1344 70
= 5441 5442
spec 5289 5 5290
spec 5443 17 5444
subst 5440 5434 5419 5445 5438
subst 5421 5434 5428 5439 5446
subst 5421 5428 5422 5433 5447
subst 5421 5422 5367 5427 5448
= 5222 1347
refl 5229
law 5451
subst 5450 69 2294 2298 5452
subst 5418 5419 5367 5449 5453
refl 5230
law 5455
subst 5417 5229 5367 5454 5456
subst 5235 5370 5368 5371 5457
subst 5235 5368 5237 5416 5458
subst 5235 5237 5232 5366 5459
mp 5233 5234 5460
intro 5461
mp 5227 5228 5462
intro 5463
mp 5221 961 5464
intro 5465
gen 5466
mp 455 961 5467
intro 5468
dne 5469
mp 5212 961 5470
intro 5471
gen 5472
mp 458 961 5473
intro 5474
dne 5475
mp 1499 961 5476
intro 5477
gen 5478
mp 508 961 5479
intro 5480
dne 5481
intro 5482
intro 5483
gen 5484
gen 5485
gen 5486
gen 5487
mp 515 5204 5488
intro 5489
spec 3439 1 961
= 485 483
spec 3428 5 961
+ 142 2087
= 1 5494
refl 483
law 5496
subst 5495 483 485 961 5497
mp 5492 5493 5498
intro 5499
mp 3430 5491 5500
intro 5501
mp 3441 961 5502
intro 5503
gen 5504
mp 488 961 5505
intro 5506
dne 5507
mp 3433 961 5508
intro 5509
gen 5510
mp 491 961 5511
intro 5512
dne 5513
intro 5514
gen 5515
gen 5516
gen 5517
mp 505 5490 5518
intro 5519
= 1330 1077
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
= 1795 5205
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
+ 1344 3463
= 5535 5214
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
* 3932 5
+ 2538 5543
* 3932 1
+ 740 5545
= 5544 5546
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
* 2538 148
+ 1344 5554
= 5555 5214
imp 5556 89
all 5557
imp 5558 89
spec 5551 150 961
* 1344 150
+ 740 5561
* 1344 25
+ 142 5563
= 5562 5564
spec 5557 25 961
= 5555 1
+ 1817 1345
* 2538 142
+ 1344 5569
* 2538 17
+ 5570 5571
= 5572 1
+ 448 5399
+ 5574 1345
+ 740 3937
+ 5576 5571
= 5577 1
+ 3444 5399
+ 740 5571
+ 5580 3937
= 5581 1
+ 5205 5399
+ 448 3463
+ 5584 3937
= 5585 1
+ 5378 142
+ 5261 5587
* 2538 150
+ 448 5589
= 1 5590
= 5590 1
+ 5261 5378
+ 142 5593
* 5 2538
* 127 2538
+ 5595 5596
+ 448 5597
= 5598 1
+ 142 5378
+ 5261 5600
+ 448 5596
+ 5595 5602
+ 5595 1
= 5603 5604
spec 1728 5378 1729
refl 5601
law 5607
subst 5605 5600 5587 5606 5608
+ 448 5604
+ 5595 1259
= 5610 5611
+ 740 8
+ 5 1285
= 5613 5614
all 5615
spec 34 142 961
spec 5616 5261 5617
spec 5612 5378 5618
subst 5599 5601 5588 5609 5619
= 5590 1259
= 5589 1
* 1344 42
* 2538 935
= 5624 1
+ 1347 5399
+ 3463 3937
= 5627 1
+ 5261 5399
+ 5595 3937
= 5630 5604
* 1 2538
= 3465 5632
spec 66 1344 961
spec 5633 17 5634
refl 5629
law 5636
subst 5631 5399 5378 5635 5637
+ 1 3937
= 5627 5639
spec 5633 1 5634
refl 5626
law 5642
subst 5640 1347 5261 5641 5643
subst 5628 5629 5593 5638 5644
* 2538 8
+ 3463 3465
= 5646 5647
* 3932 8
+ 5543 5545
= 5649 5650
all 5651
spec 74 1344 961
spec 5652 1 5653
spec 5648 17 5654
subst 5625 5626 5593 5645 5655
= 5589 3465
refl 5563
law 5658
subst 5657 25 42 1048 5659
subst 5622 5623 5593 5656 5660
refl 5564
law 5662
subst 5621 5563 5593 5661 5663
subst 5592 5594 5588 5620 5664
subst 5591 5564 5588 5665 5663
+ 5261 142
+ 5667 5378
+ 5595 448
+ 5669 5596
= 5670 1
+ 5669 1
= 5672 5611
* 17 3932
+ 5674 5
+ 5675 1
+ 5674 8
= 5676 5677
all 5678
spec 23 5261 961
spec 5679 142 5680
spec 5673 5378 5681
subst 5671 5601 5588 5609 5682
+ 5667 5399
+ 5669 3937
= 5685 5672
refl 5684
law 5687
subst 5686 5399 5378 5635 5688
= 5585 5639
= 5584 1
+ 142 5261
spec 1728 5261 1729
= 5584 1259
refl 5205
law 5695
subst 5694 1347 5261 5641 5696
subst 5691 5692 5667 5693 5697
refl 5583
law 5699
subst 5690 5205 5667 5698 5700
subst 5586 5684 5668 5689 5701
subst 5586 5668 5588 5683 5702
subst 5586 5588 5564 5666 5703
= 5581 5639
refl 5579
law 5706
subst 5705 3444 5205 961 5707
subst 5582 5583 5564 5704 5708
+ 5378 448
+ 5269 5710
= 1 5581
+ 5269 448
+ 5713 5378
* 17 2538
+ 5715 740
+ 5716 5596
= 5717 1
+ 448 5378
+ 5269 5719
+ 740 5596
+ 5715 5721
+ 5715 1
= 5722 5723
+ 1 740
= 1285 5725
spec 15 448 961
spec 5726 5378 5727
refl 5720
law 5729
subst 5724 5719 5710 5728 5730
+ 5716 1
+ 5715 1285
= 5732 5733
* 127 3932
+ 5735 5
+ 5736 1
+ 5735 8
= 5737 5738
all 5739
spec 23 5269 961
spec 5740 448 5741
spec 5734 5378 5742
subst 5718 5720 5711 5731 5743
+ 5713 5399
+ 5716 3937
= 5746 5732
refl 5745
law 5748
subst 5747 5399 5378 5635 5749
= 5580 1
+ 448 5269
spec 5726 5269 5727
= 5580 1285
spec 5633 5 5634
refl 3444
law 5756
subst 5754 1345 5269 5755 5757
subst 5751 5752 5713 5753 5758
subst 5705 3444 5713 5759 5707
subst 5582 5745 5714 5750 5760
subst 5582 5714 5711 5744 5761
subst 5712 5579 5711 5762 5707
+ 5710 5269
+ 5596 740
+ 5765 5715
= 5766 1
+ 5378 5713
+ 5596 5723
+ 5596 1
+ 5715 5770
= 5769 5771
* 142 3932
+ 5773 8
+ 5773 1
+ 5 5775
= 5774 5776
all 5777
spec 34 5378 961
spec 5778 5269 5779
spec 5772 448 5780
+ 5378 5752
+ 740 5715
+ 5596 5783
= 5784 5770
refl 5782
law 5786
subst 5785 5752 5713 5753 5787
+ 5765 1
+ 5596 1285
= 5789 5790
+ 5773 5
+ 5792 1
= 5793 5774
all 5794
spec 23 5378 961
spec 5795 448 5796
spec 5791 5269 5797
subst 5767 5782 5768 5788 5798
subst 5767 5768 5711 5781 5799
+ 5710 1345
+ 5765 5571
= 5802 5789
refl 5801
law 5804
subst 5803 1345 5269 5755 5805
+ 1 5571
= 5577 5807
= 5576 1
= 5576 1285
refl 5574
law 5811
subst 5810 5399 5378 5635 5812
subst 5809 5719 5710 5728 5813
refl 5575
law 5815
subst 5808 5574 5710 5814 5816
subst 5578 5801 5764 5806 5817
subst 5578 5764 5711 5800 5818
subst 5578 5711 5579 5763 5819
subst 5578 5579 5564 5709 5820
= 5572 5807
refl 5568
law 5823
subst 5822 1817 5574 961 5824
subst 5573 5575 5564 5821 5825
+ 5310 740
+ 5269 5827
= 1 5572
+ 5827 5269
* 142 2538
+ 5831 1344
+ 5832 5715
= 5833 1
+ 5269 740
+ 5310 5835
+ 5831 5723
+ 5831 1
+ 5715 5838
= 5837 5839
* 448 3932
+ 5841 8
+ 5841 1
+ 5 5843
= 5842 5844
all 5845
spec 34 5310 961
spec 5846 5269 5847
spec 5840 740 5848
+ 740 5269
+ 5310 5850
+ 1344 5715
+ 5831 5852
= 5853 5838
+ 1344 1
+ 1 1344
= 5855 5856
spec 15 740 961
spec 5857 5269 5858
refl 5851
law 5860
subst 5854 5850 5835 5859 5861
+ 5832 1
+ 5831 5855
= 5863 5864
+ 5841 5
+ 5866 1
= 5867 5842
all 5868
spec 23 5310 961
spec 5869 740 5870
spec 5865 5269 5871
subst 5834 5851 5836 5862 5872
subst 5834 5836 5828 5849 5873
+ 5827 1345
+ 5832 5571
= 5876 5863
refl 5875
law 5878
subst 5877 1345 5269 5755 5879
= 5570 1
+ 740 5310
spec 5857 5310 5858
= 5570 5855
spec 5633 127 5634
refl 1817
law 5886
subst 5884 1816 5310 5885 5887
subst 5881 5882 5827 5883 5888
subst 5822 1817 5827 5889 5824
subst 5573 5875 5830 5880 5890
subst 5573 5830 5828 5874 5891
subst 5829 5568 5828 5892 5824
+ 5269 5310
+ 740 5894
+ 5715 5831
+ 1344 5896
= 5897 1
+ 5269 5882
+ 1344 5831
+ 5715 5900
= 5901 5723
refl 5899
law 5903
subst 5902 5882 5827 5883 5904
+ 1344 5723
+ 5715 5855
= 5906 5907
+ 2538 8
+ 2538 1
+ 5 5910
= 5909 5911
all 5912
spec 34 740 961
spec 5913 5269 5914
spec 5908 5310 5915
subst 5898 5899 5828 5905 5916
= 5555 5855
= 5554 1
* 1344 935
* 2538 887
= 5921 1
+ 1345 1816
+ 5571 5569
= 5924 1
+ 5269 1816
+ 5715 5569
= 5927 5723
refl 5926
law 5929
subst 5928 1816 5310 5885 5930
+ 1 5569
= 5924 5932
refl 5923
law 5934
subst 5933 1345 5269 5755 5935
subst 5925 5926 5894 5931 5936
* 2538 25
+ 5571 3465
= 5938 5939
spec 5652 5 5653
spec 5940 127 5941
subst 5922 5923 5894 5937 5942
= 5554 3465
spec 1670 5 1671
refl 5561
law 5946
subst 5944 150 935 5945 5947
subst 5919 5920 5894 5943 5948
refl 5562
law 5950
subst 5918 5561 5894 5949 5951
subst 5567 5895 5828 5917 5952
subst 5567 5828 5568 5893 5953
subst 5567 5568 5564 5826 5954
mp 5565 5566 5955
intro 5956
mp 5559 5560 5957
intro 5958
mp 5553 961 5959
intro 5960
gen 5961
mp 5208 961 5962
intro 5963
dne 5964
mp 5542 961 5965
intro 5966
gen 5967
mp 5211 961 5968
intro 5969
dne 5970
mp 5534 961 5971
intro 5972
gen 5973
mp 455 961 5974
intro 5975
dne 5976
mp 5527 961 5977
intro 5978
gen 5979
mp 458 961 5980
intro 5981
dne 5982
intro 5983
intro 5984
gen 5985
gen 5986
gen 5987
gen 5988
mp 481 5520 5989
intro 5990
+ 127 161
= 484 5992
imp 5993 89
all 5994
imp 5995 89
= 484 161
imp 5997 89
all 5998
imp 5999 89
= 451 1264
imp 6001 89
all 6002
imp 6003 89
= 451 142
imp 6005 89
all 6006
imp 6007 89
imp 6004 6008
imp 1313 6009
= 989 18
imp 6011 89
all 6012
imp 6013 89
= 989 17
imp 6015 89
all 6016
imp 6017 89
imp 6014 6018
imp 1359 6019
all 6020
spec 430 127 961
spec 6021 17 6022
spec 6010 163 6023
= 163 163
spec 5998 5 961
refl 163
law 6027
mp 6025 6026 6028
intro 6029
mp 6000 6024 6030
= 335 432
spec 5994 1 961
= 482 1
= 1 5992
refl 432
law 6036
subst 6035 432 433 961 6037
+ 0 482
= 1 6039
= 6039 1
+ 0 2295
spec 3 2295 961
= 6039 2
refl 433
law 6045
subst 6044 335 2295 2957 6046
subst 6041 6042 2295 6043 6047
subst 6040 433 2295 6048 6046
subst 6034 2295 433 6049 2957
subst 6034 433 432 6038 6050
mp 6032 6033 6051
intro 6052
mp 5996 6031 6053
mp 509 961 6054
intro 6055
gen 6056
mp 436 961 6057
intro 6058
dne 6059
mp 413 961 6060
intro 6061
gen 6062
mp 439 961 6063
intro 6064
dne 6065
intro 6066
gen 6067
gen 6068
mp 447 5991 6069
intro 6070
= 335 1098
imp 6072 89
all 6073
imp 6074 89
= 484 18
imp 6076 89
all 6077
imp 6078 89
imp 6079 1309
imp 3029 6080
= 451 18
imp 6082 89
all 6083
imp 6084 89
imp 6085 1313
imp 2612 6086
all 6087
spec 425 17 961
spec 6088 1 6089
spec 6081 5 6090
mp 421 6091 961
spec 1043 1 3724
subst 1309 8 13 6093 961
mp 6075 6092 6094
intro 6095
intro 6096
gen 6097
gen 6098
gen 6099
mp 431 6071 6100
intro 6101
= 484 908
imp 6103 89
all 6104
+ 1527 1
= 6106 142
imp 6107 89
all 6108
imp 6109 89
spec 102 142 961
subst 1359 0 17 4819 6111
intro 6112
= 128 0
imp 6114 89
all 6115
imp 6116 89
spec 267 17 961
+ 0 142
= 1206 6119
imp 6120 89
all 6121
imp 6122 89
+ 0 5
= 1678 6124
imp 6125 89
all 6126
imp 6127 89
= 143 0
imp 6129 89
all 6130
imp 6131 89
imp 6128 6132
+ 1277 1
= 6134 18
imp 6135 89
all 6136
imp 6137 89
imp 6138 1967
all 6139
spec 181 17 961
spec 6140 0 6141
spec 6133 127 6142
= 6106 6119
imp 6144 89
all 6145
imp 6146 89
= 1206 1527
imp 6148 89
all 6149
imp 6150 89
+ 448 142
= 1220 6152
imp 6153 89
all 6154
imp 6155 89
+ 6152 1
= 6157 5
imp 6158 89
all 6159
imp 6160 89
imp 6161 1232
imp 6156 6162
+ 0 127
spec 1247 908 1248
spec 6163 6164 6165
= 889 908
= 1205 1
imp 6168 1232
spec 125 889 961
spec 6169 908 6170
= 1 1527
spec 1670 17 1671
refl 908
law 6174
subst 6172 908 889 6173 6175
mp 6167 6171 6176
mp 6151 6166 6177
= 143 6119
imp 6179 89
all 6180
imp 6181 89
= 6157 448
imp 6183 89
all 6184
imp 6185 89
imp 1263 6161
imp 6186 6187
+ 740 448
+ 6189 1
= 6190 17
imp 6191 89
all 6192
imp 6193 89
= 6190 5
imp 6195 89
all 6196
imp 6197 89
imp 123 6198
imp 6194 6199
all 6200
spec 140 908 961
spec 6201 127 6202
spec 6188 6164 6203
mp 6110 6204 961
= 127 6164
= 142 1
imp 6207 1263
spec 125 127 961
spec 6208 6164 6209
= 1 6119
spec 3 127 961
refl 6164
law 6213
subst 6211 6164 127 6212 6214
mp 6206 6210 6215
mp 6182 6205 6216
mp 6147 6178 6217
mp 6123 6143 6218
mp 6117 6118 6219
mp 328 6113 6220
intro 6221
= 3871 142
imp 6223 89
all 6224
imp 6225 89
= 6106 449
imp 6227 89
all 6228
imp 6229 89
= 6157 1626
imp 6231 89
all 6232
imp 6233 89
+ 1626 1
= 6235 5
imp 6236 89
all 6237
imp 6238 89
imp 6239 6161
imp 6234 6240
spec 6201 484 6202
spec 6241 127 6242
= 908 484
= 1527 1
imp 6245 6161
spec 125 908 961
spec 6246 484 6247
= 1 449
refl 484
law 6250
subst 6249 484 908 961 6251
mp 6244 6248 6252
mp 6230 6243 6253
= 2088 142
imp 6255 89
all 6256
imp 6257 89
= 3871 2087
imp 6259 89
all 6260
imp 6261 89
* 740 127
= 6235 6263
imp 6264 89
all 6265
imp 6266 89
+ 6263 1
= 6268 5
imp 6269 89
all 6270
imp 6271 89
imp 6272 6239
imp 6267 6273
+ 1816 1
= 6275 17
imp 6276 89
all 6277
imp 6278 89
= 6275 5
imp 6280 89
all 6281
imp 6282 89
imp 123 6283
imp 6279 6284
all 6285
spec 140 484 961
spec 6286 482 6287
spec 6274 127 6288
= 1285 740
imp 6290 89
all 6291
imp 6292 89
= 6235 987
imp 6294 89
all 6295
imp 6296 89
imp 123 6297
imp 6293 6298
= 5855 1344
imp 6300 89
all 6301
imp 6302 89
+ 5399 1
= 6304 1345
imp 6305 89
all 6306
imp 6307 89
imp 123 6308
imp 6303 6309
all 6310
= 5910 127
imp 6312 89
all 6313
imp 6314 89
+ 5571 1
= 6316 163
imp 6317 89
all 6318
imp 6319 89
imp 123 6320
imp 6315 6321
all 6322
all 6323
spec 172 142 961
spec 6324 142 6325
spec 6311 1 6326
spec 6299 5 6327
spec 107 142 961
mp 1274 6328 6329
mp 219 6330 4694
mp 6262 6289 6331
= 482 127
= 2087 1
imp 6334 6272
spec 125 482 961
spec 6335 127 6336
mp 6333 6337 961
mp 6258 6332 6338
mp 6226 6254 6339
mp 6110 6222 6340
mp 3033 961 6341
intro 6342
= 989 142
imp 6344 89
all 6345
imp 6346 89
spec 6345 1 961
= 1067 1527
+ 1 987
= 6350 1669
= 987 142
imp 6351 6352
+ 1 5399
= 6354 13
= 5399 5
imp 6355 6356
all 6357
spec 46 451 961
spec 6358 127 6359
spec 6353 142 6360
= 1330 1
+ 2087 451
+ 6263 987
= 6364 1
* 448 25
* 740 150
= 6367 1
= 6367 989
refl 6366
law 6370
subst 6369 25 5 961 6371
subst 6368 449 1527 961 6372
= 1 6367
* 740 128
+ 6263 989
= 6375 6376
* 1344 8
+ 1345 1347
= 6378 6379
all 6380
spec 74 448 961
spec 6381 17 6382
spec 6377 1 6383
subst 6374 6366 6363 6384 6371
subst 6365 6366 1527 6373 6385
= 1330 6350
= 1 6263
refl 2087
law 6389
subst 6388 2087 142 961 6390
refl 1067
law 6392
subst 6387 142 2087 6391 6393
subst 6362 6363 1527 6386 6394
mp 6349 6361 6395
mp 3030 6348 6396
intro 6397
mp 6347 961 6398
intro 6399
gen 6400
mp 122 961 6401
intro 6402
dne 6403
mp 3033 961 6404
intro 6405
mp 215 6343 6406
intro 6407
dne 6408
mp 3033 961 6409
intro 6410
gen 6411
mp 6105 961 6412
intro 6413
dne 6414
mp 3029 961 6415
intro 6416
gen 6417
mp 412 961 6418
intro 6419
dne 6420
intro 6421
intro 6422
gen 6423
gen 6424
gen 6425
mp 426 6102 6426
intro 6427
mp 393 961 961
intro 6429
intro 6430
mp 395 961 6431
intro 6432
dne 6433
mp 253 961 961
intro 6435
intro 6436
mp 392 6434 6437
intro 6438
dne 6439
mp 253 961 6440
mp 395 961 4974
intro 6442
dne 6443
mp 249 961 6444
imp 387 249
imp 522 6446
all 6447
imp 6448 89
imp 2199 6449
imp 6450 89
imp 6451 89
imp 2420 6452
mp 6451 961 961
intro 6454
intro 6455
mp 6453 961 6456
intro 6457
dne 6458
mp 6448 961 961
intro 6460
intro 6461
mp 6450 6459 6462
intro 6463
dne 6464
spec 6447 1 6465
mp 387 6466 961
mp 249 6467 961
intro 6468
intro 6469
gen 6470
mp 399 6445 6471
intro 6472
mp 402 6441 6473
intro 6474
intro 6475
gen 6476
gen 6477
gen 6478
mp 409 6428 6479
intro 6480
+ 17 51
+ 6482 1
+ 5 51
= 6483 6484
imp 6485 89
all 6486
imp 6487 89
= 1678 18
imp 6489 89
all 6490
imp 6491 89
imp 6492 1195
all 6493
spec 181 5 961
spec 6494 1 6495
spec 179 51 6496
= 184 6484
imp 6498 89
all 6499
imp 6500 89
= 6483 183
imp 6502 89
all 6503
imp 6504 89
+ 127 51
+ 6506 1
= 6507 291
imp 6508 89
all 6509
imp 6510 89
= 6507 5
imp 6512 89
all 6513
imp 6514 89
imp 1025 6515
imp 6511 6516
+ 1 51
+ 142 51
+ 6519 1
= 6520 17
imp 6521 89
all 6522
imp 6523 89
= 6520 5
imp 6525 89
all 6526
imp 6527 89
imp 123 6528
imp 6524 6529
all 6530
spec 140 6484 961
spec 6531 6 6532
spec 6517 6518 6533
= 6484 6
= 6482 1
imp 6536 6515
spec 125 6484 961
spec 6537 6 6538
+ 51 5
= 1 183
= 183 1
spec 1043 51 3724
= 1 6482
s 1536
s 1405
= 6546 208
refl 6545
law 6548
subst 6547 1536 5 1539 6549
addS 5 0
law 6551
subst 6536 6545 6 6550 6552
refl 6484
law 6554
subst 6544 6484 6 6553 6555
subst 6542 6484 6540 6543 6556
refl 6
law 6558
subst 6541 6 6540 6557 6559
subst 6536 6540 6 6560 6543
mp 6535 6539 6561
mp 6505 6534 6562
= 7 6484
imp 6564 89
all 6565
imp 6566 89
imp 201 1025
imp 4132 6568
spec 1038 208 1039
spec 6569 6518 6570
mp 188 6571 961
= 208 6518
= 6 1
imp 6574 201
spec 125 208 961
spec 6575 6518 6576
= 1 6484
spec 15 1 961
spec 14 51 6579
refl 6518
law 6581
subst 6578 6518 279 6580 6582
= 6484 1
+ 1 0
s 6585
= 6545 208
add0 1
law 6588
refl 6586
law 6590
subst 6587 6585 1 6589 6591
addS 1 0
law 6593
subst 6584 6586 208 6592 6594
subst 6578 6518 208 6595 6582
subst 6574 6518 279 6580 6596
subst 6574 279 6518 6583 6597
mp 6573 6577 6598
mp 6567 6572 6599
mp 6501 6563 6600
mp 6488 6497 6601
intro 6602
gen 6603
gen 6604
mp 383 6481 6605
intro 6606
imp 347 89
all 6608
imp 6609 89
imp 3645 89
all 6611
imp 6612 89
spec 6611 1 961
imp 556 3645
imp 623 3676
all 6616
imp 3771 3703
all 6618
all 6619
spec 351 127 961
spec 6620 17 6621
spec 6617 5 6622
spec 6615 1 6623
mp 318 6624 961
mp 347 6614 6625
intro 6626
mp 6613 961 6627
intro 6628
gen 6629
mp 320 961 6630
intro 6631
dne 6632
mp 6610 961 6633
intro 6634
gen 6635
mp 323 4720 6636
intro 6637
dne 6638
mp 378 961 6639
intro 6640
= 5 5
imp 206 6642
+ 59 17
= 6644 17
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
imp 201 6649
imp 6650 89
imp 283 6651
imp 6652 89
imp 6643 6653
imp 6654 89
spec 376 5 961
intro 1891
mp 6643 961 6657
mp 6652 6658 4786
intro 6659
mp 6655 6656 6660
intro 6661
mp 378 961 6662
intro 6663
mp 207 6641 6664
intro 6665
dne 6666
gen 6667
gen 6668
mp 380 6607 6669
intro 6670
mp 330 961 4823
mp 313 961 4814
spec 338 5 961
mp 317 961 3786
intro 6675
dne 6676
mp 315 6674 6677
intro 6678
mp 340 6673 6679
intro 6680
intro 6681
mp 344 6672 6682
intro 6683
intro 6684
gen 6685
gen 6686
gen 6687
gen 6688
mp 352 6671 6689
intro 6690
spec 284 1 961
mp 283 6692 961
imp 3556 89
all 6694
imp 6695 89
imp 3569 89
all 6697
imp 6698 89
subst 354 5 208 961 1891
= 7 183
imp 6701 89
all 6702
imp 6703 89
+ 4148 5
= 6705 142
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
imp 6704 6710
imp 6711 89
imp 6712 89
all 6713
spec 308 1 961
spec 307 17 6715
+ 4160 1
= 6717 448
imp 6718 89
imp 3195 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
= 7 584
imp 6728 89
all 6729
imp 6730 89
+ 589 1
= 6732 740
imp 6733 89
imp 6731 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
spec 6740 1 961
= 184 291
imp 6744 89
all 6745
imp 6746 89
imp 6747 6707
imp 6748 89
spec 6722 5 961
mp 6747 961 961
mp 6706 6751 961
intro 6752
mp 6749 6750 6753
intro 6754
mp 6724 6743 6755
intro 6756
mp 6742 961 6757
intro 6758
gen 6759
mp 6708 961 6760
intro 6761
dne 6762
intro 6763
mp 6709 961 961
intro 6765
intro 6766
mp 6711 961 6767
intro 6768
dne 6769
mp 6709 6764 6770
intro 6771
mp 6704 961 961
intro 6773
intro 6774
mp 6711 961 6775
intro 6776
dne 6777
mp 6704 6772 6778
intro 6779
mp 6712 6780 961
mp 6727 961 6781
intro 6782
gen 6783
mp 6714 6716 6784
intro 6785
dne 6786
subst 6699 208 5 6700 6787
mp 6696 961 6788
intro 6789
gen 6790
mp 211 6693 6791
intro 6792
dne 6793
intro 6794
gen 6795
gen 6796
mp 327 6691 6797
intro 6798
= 297 183
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
imp 295 6804
imp 6805 89
imp 6806 89
all 6807
imp 6808 89
imp 307 6809
all 6810
= 6705 0
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
imp 6704 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
ind 307
+ 58 0
= 6823 0
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
imp 289 6828
imp 6829 89
spec 6819 0 961
spec 289 1 961
mp 289 961 6832
* 208 0
+ 6834 0
= 6835 0
spec 6825 0 961
* 6 0
+ 6838 0
= 6839 1
mul0 208
law 6841
add0 6834
law 6843
subst 6840 6834 0 6842 6844
mp 6836 6837 6845
intro 6846
mp 6827 6833 6847
intro 6848
mp 6830 6831 6849
intro 6850
mp 6821 6822 6851
+ 592 5
= 6853 291
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
imp 3195 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
mp 301 961 961
intro 6864
intro 6865
mp 303 961 6866
intro 6867
dne 6868
* 584 1
+ 6870 5
= 6871 582
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
imp 6731 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
= 6 291
imp 6882 89
s 183
+ 6884 1
= 6885 582
imp 6886 89
all 6887
imp 6888 89
+ 592 183
= 6890 291
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
imp 6889 6895
imp 6896 89
spec 6879 6 961
= 184 582
imp 6899 89
all 6900
imp 6901 89
imp 6542 89
s 291
+ 6904 1
= 6905 5
imp 6906 89
all 6907
imp 6908 89
imp 6903 6909
imp 1025 6910
spec 225 6 961
spec 6911 291 6912
mp 6902 6913 961
mp 6883 6914 961
mp 6889 961 6915
+ 296 6
= 6917 183
spec 6892 1 961
+ 589 183
= 6920 1
s 297
+ 589 17
s 6923
= 6924 208
refl 6922
law 6926
subst 6925 297 17 961 6927
addS 296 5
law 6929
subst 6921 6922 183 6928 6930
mp 6918 6919 6931
intro 6932
mp 6894 6916 6933
intro 6934
mp 6897 6898 6935
intro 6936
mp 6881 961 6937
intro 6938
+ 592 0
= 6940 291
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
imp 4071 6945
imp 6946 89
spec 6879 0 961
spec 289 127 961
mp 4071 961 6949
* 291 208
+ 6951 0
= 6952 183
spec 6942 208 961
+ 4578 0
= 6955 1
+ 296 291
= 4421 1
+ 64 1
+ 64 183
= 6959 6960
= 1 582
subst 6541 6 291 961 6559
refl 291
law 6964
subst 6962 291 6 6963 6965
+ 58 6
refl 6967
law 6968
subst 6961 6 291 6966 6969
subst 6958 6917 183 6931 6970
mulS 291 1
law 6972
add0 6951
law 6974
subst 6956 6951 6957 6973 6975
subst 6956 6957 183 6971 6976
mp 6953 6954 6977
intro 6978
mp 6944 6950 6979
intro 6980
mp 6947 6948 6981
intro 6982
mp 6881 961 6983
intro 6984
mp 6883 6939 6985
intro 6986
dne 6987
mp 6881 961 6988
intro 6989
gen 6990
mp 300 6869 6991
intro 6992
dne 6993
intro 6994
mp 295 961 961
intro 6996
intro 6997
mp 303 961 6998
intro 6999
dne 7000
mp 295 6995 7001
mp 6863 961 7002
intro 7003
gen 7004
mp 306 961 7005
intro 7006
dne 7007
intro 7008
gen 7009
mp 6811 6852 7010
gen 7011
mp 309 6799 7012
intro 7013
gen 4810
mp 290 7014 7015
intro 7016
spec 213 1 961
mp 207 7018 4784
intro 7019
gen 7020
mp 285 7017 7021
intro 7022
mp 102 961 2788
spec 92 1 961
mp 92 961 7025
intro 961
intro 7027
gen 7028
mp 271 7026 7029
intro 7030
mp 274 7024 7031
intro 7032
gen 7033
mp 278 7023 7034
intro 7035
spec 229 1 961
spec 228 0 7037
mp 266 7038 961
mp 112 7039 1987
intro 7040
gen 7041
mp 268 7036 7042
intro 7043
intro 2486
intro 7045
gen 7046
intro 7047
gen 7048
gen 7049
mp 263 7044 7050
intro 7051
imp 132 89
= 236 235
= 128 142
imp 7055 89
all 7056
imp 7057 89
= 235 2815
imp 7059 3245
imp 7058 7060
= 2815 236
imp 7062 624
imp 1195 7063
all 7064
spec 241 5 961
spec 7065 17 7066
spec 7061 1 7067
imp 1021 89
imp 7069 3178
spec 221 17 961
spec 7070 5 7071
mp 7053 7072 961
mp 702 7068 7073
* 127 6
= 1 7075
refl 235
law 7077
subst 7076 235 236 961 7078
mp 7054 7074 7079
subst 354 5 17 7080 1891
mp 37 961 7081
intro 7082
= 2815 235
= 127 17
imp 7084 7085
imp 147 7086
* 142 208
= 7088 236
imp 7089 3876
imp 1967 7090
all 7091
spec 241 17 961
spec 7092 5 7093
spec 7087 1 7094
mp 132 7095 961
mp 237 7096 961
mp 37 961 7097
intro 7098
mp 7053 7083 7099
intro 7100
dne 7101
intro 7102
gen 7103
gen 7104
gen 7105
mp 245 7052 7106
intro 7107
* 1 6
= 7109 0
= 142 143
= 1 1571
refl 1406
law 7113
subst 7112 1406 127 3600 7114
subst 7111 0 1 1412 7115
subst 6207 128 17 961 7116
intro 7117
= 6959 0
+ 2294 1
= 7120 0
imp 7121 206
spec 233 64 961
spec 7122 1 7123
+ 2294 5
= 7125 1
* 5 183
= 1 7127
mulS 1 5
law 7129
refl 7109
law 7131
subst 7128 7109 6959 7130 7132
subst 7126 7109 0 961 7133
mp 7119 7124 7134
mp 206 7118 7135
intro 7136
+ 7075 7109
+ 7075 0
= 7138 7139
+ 1 7127
= 7141 6585
= 7127 0
imp 7142 7143
* 17 291
+ 1 7145
= 7146 13
= 7145 5
imp 7147 7148
all 7149
spec 46 7109 961
spec 7150 0 7151
spec 7144 7075 7152
* 142 183
+ 7154 7127
= 7155 1
* 128 6
* 1264 183
= 7158 1
* 17 6
* 127 183
= 7161 1
+ 7154 0
= 1 7163
add0 7075
law 7165
refl 7139
law 7167
subst 7164 7139 7075 7166 7168
= 1 7154
refl 7075
law 7171
subst 7170 7075 7160 961 7172
subst 7162 7075 7139 7169 7173
* 1 183
= 7158 7175
refl 7157
law 7177
subst 7176 128 17 961 7178
subst 7159 7160 7139 7174 7179
+ 2555 127
+ 64 7181
+ 1 7182
= 1 7158
* 1045 6540
+ 51 17
* 980 7186
= 7187 1
+ 1 64
+ 7189 7181
+ 5 2294
+ 7191 1
+ 5 7120
= 7192 7193
spec 23 1 961
spec 22 64 7195
spec 7194 7181 7196
* 1 6540
* 127 6540
+ 7198 7199
* 5 7186
* 142 7186
+ 7201 7202
= 7203 1
+ 7189 7199
+ 7191 7202
= 7206 7192
= 7202 1
+ 127 2555
spec 1670 2555 1671
+ 2040 163
+ 2353 161
= 7212 1
+ 127 163
+ 142 161
= 7215 143
refl 7214
law 7217
subst 7216 163 2555 2862 7218
+ 1 161
= 7212 7220
spec 53 127 961
refl 7211
law 7223
subst 7221 2040 127 7222 7224
subst 7213 7214 7209 7219 7225
* 142 279
+ 2353 484
= 7227 7228
* 448 8
+ 449 451
= 7230 7231
all 7232
spec 74 127 961
spec 7233 51 7234
spec 7229 5 7235
subst 7208 7211 7209 7226 7236
subst 7208 7209 7181 7210 7237
refl 7205
law 7239
subst 7207 7199 7181 7238 7240
+ 1 7202
= 7203 7242
= 7201 1
+ 52 64
+ 2052 2294
+ 1 2294
= 7246 7247
spec 53 1 961
refl 7245
law 7250
subst 7248 52 1 7249 7251
* 5 279
+ 2052 59
= 7253 7254
spec 74 1 961
spec 73 51 7256
spec 7255 5 7257
subst 7244 7245 7189 7252 7258
refl 7200
law 7260
subst 7243 7198 7189 7259 7261
subst 7204 7205 7190 7241 7262
* 980 1
+ 59 484
= 7264 7265
spec 80 1 961
spec 79 127 7267
spec 7266 6540 7268
subst 7188 7200 7190 7263 7269
subst 7188 7190 7183 7197 7270
* 1045 6
* 980 183
= 7273 7264
refl 7272
law 7275
subst 7274 6 6540 6557 7276
spec 1670 1 1671
subst 7176 128 1045 7278 7178
subst 7159 7272 7185 7277 7279
subst 7159 7185 7183 7271 7280
subst 7184 7157 7183 7281 7178
+ 7181 7189
+ 759 142
+ 7284 7191
= 7285 1
+ 64 127
+ 1 7287
+ 2555 7288
+ 2294 142
+ 5 7290
+ 759 7291
= 7292 1
+ 2555 7287
+ 1 7294
+ 759 7290
+ 5 7296
= 7297 8
+ 759 7120
+ 759 1
+ 2294 7300
= 7299 7301
+ 2512 8
+ 2512 1
+ 5 7304
= 7303 7305
all 7306
spec 34 2555 961
spec 7307 64 7308
spec 7302 127 7309
refl 7295
law 7311
subst 7298 7294 7182 7310 7312
+ 759 8
+ 5 7300
= 7314 7315
spec 7307 1 7308
spec 7316 7287 7317
subst 7293 7295 7183 7313 7318
+ 127 7189
+ 2555 7320
+ 142 7191
+ 759 7322
= 7323 7300
= 7322 1
+ 127 64
+ 1 7326
+ 142 2294
+ 5 7328
= 7329 8
spec 1670 64 1671
refl 7327
law 7332
subst 7330 7326 7287 7331 7333
+ 448 8
+ 5 1259
= 7335 7336
all 7337
spec 34 127 961
spec 7338 1 7339
spec 1659 64 7340
subst 7325 7327 7288 7334 7341
refl 7321
law 7343
subst 7324 7320 7288 7342 7344
+ 7284 1
+ 759 143
= 7346 7347
+ 2512 5
+ 7349 1
= 7350 7303
all 7351
spec 23 2555 961
spec 7352 127 7353
spec 7348 7189 7354
subst 7286 7321 7289 7345 7355
subst 7286 7289 7183 7319 7356
+ 7181 7109
+ 7284 7127
= 7359 7346
= 7127 1
= 7127 59
subst 7362 6 6540 6557 7132
subst 7361 7198 7189 7259 7363
refl 7358
law 7365
subst 7360 7109 7189 7364 7366
= 7155 7141
= 7154 1
= 7154 484
subst 7370 6 6540 6557 7172
subst 7369 7199 7181 7238 7371
refl 7138
law 7373
subst 7368 7075 7181 7372 7374
subst 7156 7358 7283 7367 7375
subst 7156 7283 7183 7357 7376
subst 7156 7183 7157 7282 7377
subst 7156 7157 7139 7180 7378
mp 7140 7153 7379
mp 7110 7137 7380
mp 7085 961 7381
intro 7382
gen 7383
mp 131 961 7384
intro 7385
dne 7386
intro 7387
intro 7388
gen 7389
gen 7390
gen 7391
mp 242 7108 7392
intro 7393
+ 5 208
= 7395 0
= 208 0
imp 7396 7397
imp 232 7398
all 7399
= 6585 0
imp 7401 4761
ind 232
mp 7402 7403 4777
= 9 0
nz 8
law 7406
s 18
= 7408 1
+ 17 6
= 1 7410
addS 5 1
law 7412
refl 7395
law 7414
subst 7411 7395 9 7413 7415
subst 7409 7395 0 961 7416
mp 7405 7407 7417
intro 7418
dne 7419
intro 7420
intro 7421
gen 7422
mp 7400 7404 7423
gen 7424
mp 234 7394 7425
intro 7426
spec 1038 1 1039
spec 1104 5 7428
imp 626 1025
imp 136 7430
spec 225 5 961
spec 7431 1 7432
mp 123 7433 961
mp 202 7434 961
mp 201 7429 7435
mp 219 7436 961
mp 1129 1130 7437
intro 7438
dne 7439
intro 7440
intro 7441
gen 7442
gen 7443
mp 230 7427 7444
intro 7445
mp 207 7018 961
= 583 127
imp 7448 89
all 7449
imp 7450 89
spec 7449 1 961
+ 582 5
= 7453 1
= 1 148
refl 150
law 7456
subst 7455 150 17 961 7457
subst 329 17 150 7458 4818
= 7453 143
+ 51 1045
+ 127 208
+ 142 6
= 1 7463
= 7463 1
+ 127 279
+ 142 6540
= 7467 1
+ 51 128
+ 51 1264
= 7470 279
refl 7469
law 7472
subst 7471 128 1045 7278 7473
+ 142 279
+ 51 143
= 7475 7476
spec 7338 51 7339
spec 7477 1 7478
subst 7468 7469 7461 7474 7479
= 7463 143
refl 7462
law 7482
subst 7481 208 279 6597 7483
subst 7465 7466 7461 7480 7484
subst 7464 7462 7461 7485 7483
+ 51 127
+ 7487 1
+ 51 142
+ 7489 5
= 7490 1
+ 7489 1
= 7492 7476
+ 6540 1
+ 51 8
= 7494 7495
all 7496
spec 23 51 961
spec 7497 127 7498
spec 7493 1 7499
subst 7491 7469 7461 7474 7500
= 7453 13
= 582 1
spec 1670 51 1671
= 1 6519
= 6519 1
s 1406
s 1571
= 7508 208
refl 7507
law 7510
subst 7509 1406 127 3600 7511
addS 127 0
law 7513
subst 7506 7507 291 7512 7514
refl 6506
law 7516
subst 7505 6506 291 7515 7517
subst 7503 6506 7487 7504 7518
refl 604
law 7520
subst 7502 291 7487 7519 7521
subst 7454 7488 7461 7501 7522
subst 7454 7461 7462 7486 7523
subst 7460 208 5 6700 7524
subst 7454 150 17 7459 7525
mp 1099 7452 7526
intro 7527
mp 7451 961 7528
intro 7529
gen 7530
mp 211 7447 7531
intro 7532
dne 7533
mp 1102 961 7534
intro 7535
= 127 128
subst 7537 0 1 1412 1420
subst 1399 25 5 961 7538
mp 37 961 7539
intro 7540
dne 7541
mp 1102 961 7542
intro 7543
mp 207 7536 7544
intro 7545
dne 7546
mp 1102 961 7547
intro 7548
gen 7549
mp 122 961 7550
intro 7551
dne 7552
intro 7553
intro 7554
gen 7555
gen 7556
mp 226 7446 7557
intro 7558
imp 201 89
= 8 183
imp 7561 89
all 7562
imp 7563 89
imp 7560 7564
all 7565
imp 221 7566
all 7567
imp 112 89
imp 7569 266
all 7570
ind 221
mp 112 961 1987
intro 7573
dne 7574
intro 7575
gen 7576
mp 7571 7572 7577
= 8 582
imp 7579 89
all 7580
imp 7581 89
spec 190 1 961
spec 189 17 7583
spec 7070 1 961
imp 1021 4099
spec 190 17 961
spec 7586 1 7587
mp 136 7588 961
subst 1035 208 5 6700 7589
mp 1102 961 7590
intro 7591
mp 1165 7585 7592
mp 975 7584 7593
subst 7582 208 5 6700 7594
mp 3107 961 7595
intro 7596
gen 7597
mp 211 7447 7598
intro 7599
dne 7600
mp 7564 961 7601
intro 7602
= 8 291
imp 7604 89
all 7605
imp 7606 89
spec 112 6 961
subst 7607 0 1 1412 7608
mp 7564 961 7609
intro 7610
mp 207 7603 7611
intro 7612
dne 7613
intro 7614
gen 7615
intro 7616
gen 7617
mp 7568 7578 7618
mp 222 7559 7619
intro 7620
imp 7397 89
= 6 208
imp 7623 89
all 7624
imp 7625 89
imp 7622 7626
imp 213 7627
all 7628
imp 4761 89
= 0 208
imp 7631 89
all 7632
imp 7633 89
imp 7630 7634
ind 213
mp 4761 961 1990
intro 7637
dne 7638
intro 7639
mp 7635 7636 7640
= 208 208
spec 7624 1 961
refl 208
law 7644
mp 7642 7643 7645
intro 7646
intro 7647
intro 7648
gen 7649
mp 7629 7641 7650
mp 214 7621 7651
intro 7652
mp 201 7429 961
spec 125 1 961
spec 124 5 7655
subst 354 5 1 961 1891
mp 1409 7656 7657
mp 219 7654 7658
mp 1129 1130 7659
intro 7660
intro 7661
gen 7662
gen 7663
mp 205 7653 7664
intro 7665
nz 1
law 7667
= 7395 1536
+ 1 6
= 7670 6585
= 6 0
imp 7671 7672
+ 1 183
= 7674 13
= 183 5
imp 7675 7676
all 7677
spec 46 208 961
spec 7678 0 7679
spec 7673 5 7680
= 7410 1
+ 183 5
= 7683 1
subst 7684 5 1536 1542 961
+ 51 13
= 1 7683
+ 7186 5
= 7688 1
+ 51 18
= 7690 279
refl 7495
law 7692
subst 7691 8 13 6093 7693
+ 7186 1
+ 51 25
= 7695 7696
spec 7497 5 7498
spec 7697 1 7698
subst 7689 7495 7686 7694 7699
= 7683 13
refl 7
law 7702
subst 7701 6 6540 6557 7703
subst 7684 7494 7686 7700 7704
subst 7687 7 7686 7705 7703
+ 5 279
+ 17 6540
= 7708 1
+ 17 279
= 7710 7696
+ 127 8
+ 5 128
= 7712 7713
all 7714
spec 34 5 961
spec 7715 51 7716
spec 7711 1 7717
subst 7709 7495 7686 7694 7718
= 7410 25
subst 7720 208 279 6597 7415
subst 7682 7707 7686 7719 7721
subst 7682 7686 7 7706 7722
subst 7682 7 1536 7685 7723
mp 7669 7681 7724
mp 7397 7668 7725
mp 89 961 7726
intro 7727
gen 7728
mp 194 961 7729
intro 7730
dne 7731
intro 7732
gen 7733
mp 197 7666 7734
intro 7735
spec 4130 1 961
+ 291 5
= 7738 208
subst 354 5 25 1385 1891
= 7738 1
+ 51 42
s 25
s 150
= 1 7744
= 7744 1
+ 42 51
+ 935 51
= 7748 1
+ 1 7186
= 7707 7495
spec 34 1 961
spec 33 51 7752
spec 7751 17 7753
+ 1 6482
+ 5 6506
= 7756 8
spec 1046 51 1047
refl 7755
law 7759
subst 7757 6482 7186 7758 7760
= 1131 7713
spec 22 17 7195
spec 7762 51 7763
subst 7749 7755 7750 7761 7764
subst 7749 7750 7742 7754 7765
s 42
= 1 7748
+ 42 0
s 7769
+ 935 0
s 7771
= 7772 208
add0 42
law 7774
refl 7770
law 7776
subst 7773 7769 42 7775 7777
addS 42 0
law 7779
subst 7749 7770 7767 7778 7780
refl 7747
law 7782
subst 7768 7747 7767 7781 7783
= 7744 208
refl 7743
law 7786
subst 7785 25 42 1048 7787
subst 7746 7767 7747 7784 7788
subst 7746 7747 7742 7766 7789
subst 7745 7743 7742 7790 7787
+ 7487 5
= 7792 1
+ 51 150
= 7794 279
refl 7696
law 7796
subst 7795 25 42 1048 7797
= 7488 7469
spec 7497 17 7498
spec 7799 1 7800
subst 7793 7696 7742 7798 7801
= 7738 13
= 291 1
= 1 6506
= 6506 1
= 7507 208
refl 6546
law 7808
subst 7807 1405 17 1419 7809
addS 17 0
law 7811
subst 7806 6546 183 7810 7812
refl 6482
law 7814
subst 7805 6482 183 7813 7815
subst 7804 6482 7186 7758 7816
refl 184
law 7818
subst 7803 183 7186 7817 7819
subst 7741 7695 7742 7802 7820
subst 7741 7742 7743 7791 7821
subst 7739 25 5 7740 7822
mp 185 7737 7823
intro 7824
mp 4132 961 7825
intro 7826
gen 7827
mp 122 961 7828
intro 7829
dne 7830
intro 7831
gen 7832
gen 7833
mp 191 7736 7834
intro 7835
spec 145 1 961
+ 128 5
= 7838 18
= 1678 128
= 1264 127
imp 7840 7841
= 1276 8
= 1275 5
imp 7843 7844
all 7845
spec 40 128 961
spec 7846 17 7847
spec 7842 5 7848
+ 1264 17
= 7850 1
+ 1 935
+ 148 5
= 1 7853
= 7853 1
+ 887 5
= 7856 1
+ 5 1045
spec 7715 1 7716
spec 32 127 7859
+ 17 1264
= 7861 25
refl 7713
law 7863
subst 7862 128 1045 7278 7864
+ 17 143
= 1140 7866
= 174 7712
all 7868
spec 23 5 961
spec 7869 127 7870
spec 7867 1 7871
subst 7857 7713 7858 7865 7872
subst 7857 7858 7852 7860 7873
= 7853 13
refl 174
law 7876
subst 7875 150 935 5945 7877
subst 7855 1131 7852 7874 7878
subst 7854 174 7852 7879 7877
+ 1045 5
+ 980 17
= 7882 1
+ 1 150
+ 5 148
= 7885 8
refl 7884
law 7887
subst 7886 150 935 5945 7888
+ 980 1
= 7890 1658
spec 22 127 7195
spec 7891 5 7892
subst 7883 7884 7852 7889 7893
= 7850 42
refl 7838
law 7896
subst 7895 128 1045 7278 7897
subst 7851 7881 7852 7894 7898
subst 7851 7852 174 7880 7899
subst 7851 174 18 961 7900
mp 7839 7849 7901
mp 129 7837 7902
intro 7903
mp 147 961 7904
intro 7905
gen 7906
mp 177 961 7907
intro 7908
dne 7909
intro 7910
gen 7911
gen 7912
gen 7913
mp 182 7836 7914
intro 7915
+ 2122 1
= 7917 161
imp 7918 89
all 7919
imp 7920 89
* 740 142
+ 7922 1
= 7923 2122
imp 7924 89
all 7925
imp 7926 89
+ 2555 484
+ 2122 7928
= 7929 161
spec 7925 7928 961
+ 759 64
+ 7922 7932
= 7933 2295
= 1 1290
refl 1277
law 7936
subst 7935 1277 142 961 7937
subst 3664 142 1277 7938 4259
* 1290 5
+ 759 7940
+ 7922 7941
* 1290 1
= 7942 7943
= 1 1264
refl 128
law 7946
subst 7945 128 17 961 7947
subst 329 17 128 7948 4818
= 7942 1
+ 2555 2512
+ 1642 7951
+ 64 7952
* 1277 128
* 1290 1264
= 1 7955
= 7955 1
* 998 1045
+ 17 740
* 7959 980
= 7960 1
+ 64 2555
+ 1642 2512
+ 7962 7963
+ 2294 759
+ 1648 2522
+ 7965 7966
= 7967 1
+ 2555 7963
+ 64 7969
+ 759 7966
+ 2294 7971
= 7972 7120
+ 759 1653
+ 1648 7300
= 7974 7975
spec 7307 1642 7308
spec 7976 2512 7977
refl 7970
law 7979
subst 7973 7969 7952 7978 7980
+ 7965 1
= 7982 7301
+ 764 5
+ 7984 1
+ 764 8
= 7985 7986
all 7987
spec 23 64 961
spec 7988 2555 7989
spec 7983 7963 7990
subst 7968 7970 7953 7981 7991
* 5 1045
* 448 1045
+ 7993 7994
* 17 980
* 740 980
+ 7996 7997
= 7998 1
+ 7962 7994
+ 7965 7997
= 8001 7982
= 7997 1
+ 451 2122
+ 987 7922
= 8005 1
+ 1642 2122
+ 1648 7922
= 8008 1653
spec 1688 127 1689
refl 8007
law 8011
subst 8009 2122 2512 8010 8012
+ 1 7922
= 8005 8014
refl 8004
law 8016
subst 8015 451 1642 1690 8017
subst 8006 8007 7963 8013 8018
* 740 8
+ 987 989
= 8020 8021
spec 6381 1 6382
spec 8022 127 8023
subst 8003 8004 7963 8019 8024
refl 8000
law 8026
subst 8002 7994 7963 8025 8027
+ 1 7997
= 7998 8029
= 7996 1
+ 59 2555
+ 69 759
+ 1 759
= 8033 8034
= 70 2405
spec 66 5 961
spec 8036 1 8037
refl 8032
law 8039
subst 8035 59 64 8038 8040
* 127 8
+ 163 335
= 8042 8043
all 8044
spec 74 5 961
spec 8045 1 8046
spec 72 127 8047
subst 8031 8032 7962 8041 8048
refl 7995
law 8050
subst 8030 7993 7962 8049 8051
subst 7999 8000 7964 8028 8052
* 7959 1
+ 70 989
= 8054 8055
* 150 1
+ 335 59
= 8057 8058
all 8059
spec 80 5 961
spec 8060 448 8061
spec 8056 1045 8062
subst 7961 7995 7964 8053 8063
subst 7961 7964 7953 7992 8064
* 998 128
* 7959 1264
= 8067 8054
refl 8066
law 8069
subst 8068 128 1045 7278 8070
* 1 1264
= 7955 8072
spec 5726 5 5727
refl 7954
law 8075
subst 8073 1277 998 8074 8076
subst 7957 8066 7958 8071 8077
subst 7957 7958 7953 8065 8078
subst 7956 7954 7953 8079 8076
+ 1642 2555
+ 64 8081
+ 2512 8082
+ 1648 759
+ 2294 8084
+ 2522 8085
= 8086 1
+ 2512 8081
+ 64 8088
+ 2522 8084
+ 2294 8090
= 8091 7120
= 8090 1
+ 2512 2555
+ 1642 8094
+ 2522 759
+ 1648 8096
= 8097 1653
+ 2522 1
+ 1 2522
= 8099 8100
spec 15 2512 961
spec 8101 2555 8102
refl 8095
law 8104
subst 8098 8094 7951 8103 8105
+ 2522 1653
+ 1648 8099
= 8107 8108
+ 2627 8
+ 2627 1
+ 5 8111
= 8110 8112
all 8113
spec 34 2512 961
spec 8114 1642 8115
spec 8109 2555 8116
subst 8093 8095 7952 8106 8117
refl 8089
law 8119
subst 8092 8088 7952 8118 8120
+ 2522 7120
+ 2294 8099
= 8122 8123
spec 8114 64 8115
spec 8124 8081 8125
subst 8087 8089 7953 8121 8126
* 1277 1
+ 2555 8128
+ 2512 8129
+ 2522 7941
= 8131 8099
= 7941 1
+ 64 1642
+ 2555 8134
+ 2294 1648
+ 759 8136
= 8137 1
+ 2555 1642
+ 64 8139
+ 759 1648
+ 2294 8141
= 8142 7120
= 7300 8034
spec 15 2555 961
spec 8144 1642 8145
refl 8140
law 8147
subst 8143 8139 8081 8146 8148
spec 7302 1642 7309
subst 8138 8140 8082 8149 8150
= 7941 7300
= 7940 1
* 998 1
* 7959 5
= 8155 1
+ 59 451
+ 69 987
= 8158 1
+ 64 451
+ 2294 987
= 8161 7120
refl 8160
law 8163
subst 8162 451 1642 1690 8164
= 8158 6350
refl 8157
law 8167
subst 8166 59 64 8038 8168
subst 8159 8160 8134 8165 8169
spec 8056 1 8062
subst 8156 8157 8134 8170 8171
= 7940 64
refl 8128
law 8174
subst 8173 1277 998 8074 8175
subst 8153 8154 8134 8172 8176
refl 8129
law 8178
subst 8152 8128 8134 8177 8179
subst 8133 8135 8082 8151 8180
refl 8130
law 8182
subst 8132 8129 8082 8181 8183
+ 1 7941
= 7942 8185
+ 2122 8129
refl 8187
law 8188
subst 8186 2122 2512 8010 8189
subst 7950 8130 8083 8184 8190
subst 7950 8083 7953 8127 8191
subst 7950 7953 7954 8080 8192
subst 7944 128 17 7949 8193
subst 7934 1277 142 7939 8194
mp 7930 7931 8195
intro 8196
mp 7927 961 8197
intro 8198
gen 8199
mp 131 961 8200
intro 8201
dne 8202
mp 7921 961 8203
intro 8204
gen 8205
mp 146 961 8206
intro 8207
dne 8208
intro 8209
intro 8210
gen 8211
gen 8212
gen 8213
gen 8214
mp 173 7916 8215
intro 8216
+ 448 127
+ 8218 1
= 8219 148
imp 8220 89
all 8221
imp 8222 89
+ 740 142
+ 8224 1
= 8225 8218
imp 8226 89
all 8227
imp 8228 89
+ 8218 8
= 8230 148
spec 8227 8 961
+ 8224 18
= 8233 1045
= 8233 1291
= 8233 1
+ 5 1606
+ 1 8237
+ 1277 128
+ 1290 1264
= 1 8240
= 8240 1
+ 998 1045
+ 7959 980
= 8244 1
+ 1 1606
+ 5 8246
spec 32 1606 7859
+ 448 1045
+ 5 8249
+ 740 980
+ 17 8251
= 8252 25
= 8251 1
+ 1 8218
+ 5 8224
= 8256 8
spec 5726 127 5727
refl 8255
law 8259
subst 8257 8218 1606 8258 8260
+ 1344 8
+ 5 5855
= 8262 8263
all 8264
spec 34 448 961
spec 8265 1 8266
spec 5615 127 8267
subst 8254 8255 8246 8261 8268
refl 8250
law 8270
subst 8253 8249 8246 8269 8271
+ 7959 1
+ 17 1285
= 8273 8274
spec 7869 448 7870
spec 8275 1045 8276
subst 8245 8250 8247 8272 8277
subst 8245 8247 8238 8248 8278
+ 998 128
+ 7959 1264
= 8281 8273
refl 8280
law 8283
subst 8282 128 1045 7278 8284
+ 1 1264
= 8240 8286
refl 8239
law 8288
subst 8287 1277 998 8074 8289
subst 8242 8280 8243 8285 8290
subst 8242 8243 8238 8279 8291
subst 8241 8239 8238 8292 8289
+ 1606 13
+ 1616 1098
= 8295 1
+ 1 998
+ 127 8297
+ 5 7959
+ 142 8299
= 8300 1
+ 127 998
+ 1 8302
+ 142 7959
+ 5 8304
= 8305 8
+ 142 25
= 8307 7866
spec 7338 5 7339
spec 8308 448 8309
refl 8303
law 8311
subst 8306 8302 8237 8310 8312
spec 1659 998 7340
subst 8301 8303 8238 8313 8314
+ 448 13
+ 127 8316
+ 740 1098
+ 142 8318
= 8319 143
= 8318 1
+ 1 1277
+ 5 1290
= 8323 8
refl 8322
law 8325
subst 8324 1277 998 8074 8326
spec 5615 5 8267
subst 8321 8322 8297 8327 8328
refl 8317
law 8330
subst 8320 8316 8297 8329 8331
+ 1616 1
+ 142 1285
= 8333 8334
= 6134 7335
all 8336
spec 23 127 961
spec 8337 448 8338
spec 8335 13 8339
subst 8296 8317 8298 8332 8340
subst 8296 8298 8238 8315 8341
+ 1606 8
+ 1616 18
= 8344 8333
refl 8343
law 8346
subst 8345 8 13 6093 8347
+ 1 18
= 8233 8349
refl 8230
law 8351
subst 8350 8218 1606 8258 8352
subst 8236 8343 8294 8348 8353
subst 8236 8294 8238 8342 8354
subst 8236 8238 8239 8293 8355
subst 8235 128 17 7949 8356
subst 8234 1277 142 7939 8357
mp 8231 8232 8358
intro 8359
mp 8229 961 8360
intro 8361
gen 8362
mp 131 961 8363
intro 8364
dne 8365
mp 8223 961 8366
intro 8367
gen 8368
mp 146 961 8369
intro 8370
dne 8371
intro 8372
intro 8373
gen 8374
gen 8375
gen 8376
gen 8377
mp 160 8217 8378
intro 8379
= 1657 17
spec 2084 8 961
+ 448 18
= 8383 1
= 8383 13
= 1 1275
refl 1264
law 8387
subst 8386 1264 127 961 8388
refl 127
law 8390
subst 3511 127 1264 8389 8391
+ 1 980
+ 1275 5
= 1 8394
= 8394 1
+ 1152 5
= 8397 1
+ 5 1669
spec 32 142 7859
+ 17 1277
= 8401 25
spec 1728 1 1729
refl 1658
law 8404
subst 8402 143 1669 8403 8405
+ 17 1259
= 1153 8407
spec 7869 142 7870
spec 8408 1 8409
subst 8398 1658 8399 8406 8410
subst 8398 8399 8393 8400 8411
= 8394 13
spec 1728 5 1729
refl 1678
law 8415
subst 8413 1264 980 8414 8416
subst 8396 7890 8393 8412 8417
subst 8395 1678 8393 8418 8416
+ 142 13
+ 448 1098
= 8421 1
+ 5 1275
= 8423 8
refl 8286
law 8425
subst 8424 1264 980 8414 8426
spec 5616 1 5617
spec 7337 5 8428
subst 8422 8286 8393 8427 8429
= 8383 1259
refl 1657
law 8432
subst 8431 8 13 6093 8433
subst 8384 8420 8393 8430 8434
subst 8384 8393 1678 8419 8435
subst 8385 1264 127 8392 8436
subst 8384 128 17 7949 8437
mp 8381 8382 8438
intro 8439
mp 2086 961 8440
intro 8441
gen 8442
mp 131 961 8443
intro 8444
dne 8445
mp 1195 961 8446
intro 8447
gen 8448
mp 131 961 8449
intro 8450
dne 8451
intro 8452
intro 8453
gen 8454
gen 8455
gen 8456
mp 141 8380 8457
intro 8458
= 1536 1
spec 121 0 961
= 1405 1
subst 8462 5 1 961 1539
mp 8460 8461 8463
intro 8464
intro 8465
gen 8466
gen 8467
mp 126 8459 8468
intro 8469
= 6518 208
spec 115 51 961
= 1 6
subst 8473 208 279 6597 7645
subst 6584 279 208 8474 6580
mp 8471 8472 8475
intro 8476
gen 8477
mp 118 8470 8478
intro 8479
spec 110 1 961
mp 3 8481 3801
intro 8482
gen 8483
mp 113 8480 8484
intro 8485
= 6585 1
spec 105 0 961
mp 8487 8488 6589
intro 8489
gen 8490
mp 108 8486 8491
intro 8492
* 1 0
= 8494 0
spec 100 0 961
mul0 1
law 8497
mp 8495 8496 8498
intro 8499
gen 8500
mp 103 8493 8501
intro 8502
spec 95 1 961
spec 56 1 961
mp 56 8504 8505
intro 8506
gen 8507
mp 98 8503 8508
intro 8509
spec 90 51 961
mp 53 8511 7249
intro 8512
gen 8513
mp 93 8510 8514
intro 8515
* 69 208
* 17 236
= 8517 8518
imp 84 8519
all 8520
* 59 0
* 5 8494
= 8522 8523
ind 84
* 69 0
= 8526 1
= 2004 70
= 1 4763
refl 8494
law 8530
subst 8529 8494 0 8498 8531
refl 4763
law 8533
subst 8528 0 8494 8532 8534
= 1 2004
mul0 5
law 8537
subst 8536 4763 0 8538 8534
subst 1981 4763 8523 8535 8539
mul0 59
law 8541
subst 8527 0 8523 8540 8542
mp 8524 8525 8543
* 551 6
= 8545 1
+ 82 69
* 551 5
+ 8548 551
= 8549 1
+ 83 69
* 127 69
+ 8552 551
= 8553 1
+ 59 5
* 17 8555
+ 69 17
* 127 8557
= 8558 335
= 1 7160
mulS 5 1
law 8561
refl 236
law 8563
subst 8560 236 8555 8562 8564
refl 8556
law 8566
subst 8559 8555 236 8565 8567
= 1 8558
* 127 314
+ 8552 335
= 8570 8571
* 142 8
+ 482 484
= 8573 8574
all 8575
spec 74 17 961
spec 8576 59 8577
spec 8572 5 8578
subst 8569 8556 8551 8579 8567
subst 8554 8556 8518 8568 8580
+ 1 551
= 8549 8582
refl 8547
law 8584
subst 8583 82 83 961 8585
subst 8550 8551 8518 8581 8586
mulS 69 1
law 8588
subst 8546 8547 8518 8587 8589
intro 8590
gen 8591
mp 8521 8544 8592
gen 8593
gen 8594
mp 87 8516 8595
intro 8596
* 908 5
= 8598 1
* 1 18
* 5 908
= 8601 1
+ 2405 64
+ 2555 2294
= 8604 1
+ 70 64
+ 163 2294
= 8607 1945
spec 66 1 961
spec 65 5 8609
refl 8606
law 8611
subst 8608 64 59 8610 8612
= 8604 7247
spec 65 17 8609
refl 8603
law 8616
subst 8614 2405 70 8615 8617
subst 8605 8606 77 8613 8618
* 5 128
+ 2555 59
= 8620 8621
spec 73 17 7256
spec 8622 5 8623
subst 8602 8603 77 8619 8624
* 908 1
* 1 908
= 8626 8627
spec 66 18 961
spec 8628 1 8629
subst 8599 8600 77 8625 8630
gen 8631
gen 8632
gen 8633
mp 81 8597 8634
intro 8635
* 17 7395
+ 69 235
= 8637 8638
imp 72 8639
all 8640
* 5 6585
+ 59 4763
= 8642 8643
ind 72
* 17 1536
= 8646 1
= 69 1
+ 59 0
+ 69 0
= 8650 314
refl 8649
law 8652
subst 8651 0 4763 8539 8653
= 1 8650
add0 59
law 8656
subst 8655 8649 59 8657 8653
subst 8648 8649 8643 8654 8658
= 8646 70
refl 8642
law 8661
subst 8660 6585 1 6589 8662
subst 8647 59 8643 8659 8663
mp 8644 8645 8664
* 127 7410
= 8666 1
* 17 9
* 127 7408
= 8669 1
+ 68 17
* 127 18
+ 8672 127
= 8673 1
+ 71 17
+ 551 163
+ 8676 127
= 8677 1
+ 70 17
+ 69 8679
+ 163 127
+ 551 8681
= 8682 552
mulS 17 1
law 8684
subst 7076 235 8679 8685 7078
refl 8680
law 8687
subst 8683 8679 235 8686 8688
+ 8676 1
+ 551 1945
= 8690 8691
+ 3857 1
+ 609 8
= 8693 8694
all 8695
spec 23 69 961
spec 8696 70 8697
spec 8692 17 8698
subst 8678 8680 8638 8689 8699
= 8673 1045
refl 8671
law 8702
subst 8701 68 71 961 8703
subst 8674 8675 8638 8700 8704
mulS 17 8
law 8706
subst 8670 8671 8638 8705 8707
= 8666 335
refl 8637
law 8710
subst 8709 7395 9 7413 8711
subst 8667 8668 8638 8708 8712
intro 8713
gen 8714
mp 8641 8665 8715
gen 8716
gen 8717
mp 75 8636 8718
intro 8719
* 208 5
= 236 8721
imp 65 8722
all 8723
= 8494 48
ind 65
= 4763 1
subst 1930 48 0 1928 1932
subst 8727 0 48 8728 8498
mp 8725 8726 8729
= 7160 1
= 8557 1
+ 64 5
* 6 17
= 1 8734
spec 62 1 961
spec 61 5 8736
refl 8721
law 8738
subst 8735 8721 8733 8737 8739
= 8557 42
refl 8555
law 8742
subst 8741 59 64 961 8743
subst 8732 8733 8721 8740 8744
subst 8731 8555 8721 8745 8562
intro 8746
gen 8747
mp 8724 8730 8748
gen 8749
mp 67 8720 8750
intro 8751
* 6 208
+ 236 208
= 8753 8754
imp 61 8755
all 8756
+ 8494 0
= 6834 8758
ind 61
= 6838 1
+ 4763 0
= 1 8762
add0 8494
law 8764
refl 8758
law 8766
subst 8763 8758 8494 8765 8767
subst 1981 8494 8758 8768 8532
subst 8761 0 8758 8769 6842
mp 8759 8760 8770
* 183 6
= 8772 1
+ 4145 183
= 8774 1
+ 60 6
+ 69 5
+ 8777 183
= 8778 1
+ 60 5
s 8780
+ 8777 17
s 8782
= 8783 1
+ 8555 1
s 8785
+ 8557 5
s 8787
= 8788 1
+ 8555 208
+ 8557 6
= 8791 7670
refl 8790
law 8793
subst 8792 8555 236 8565 8794
= 1 8791
addS 8555 1
law 8797
subst 8796 8790 8786 8798 8794
subst 8789 8790 8754 8795 8799
= 8783 208
+ 8777 1
+ 314 5
= 8802 8803
+ 3792 1
+ 552 5
= 8805 8806
all 8807
spec 29 59 961
spec 8808 1 8809
spec 8804 5 8810
refl 8781
law 8812
subst 8801 8780 8785 8811 8813
subst 8784 8786 8754 8800 8814
addS 60 5
law 8816
subst 8779 8781 8754 8815 8817
= 8774 7674
subst 8819 58 60 961 6969
subst 8775 8776 8754 8818 8820
mulS 6 1
law 8822
subst 8773 6967 8754 8821 8823
intro 8824
gen 8825
mp 8757 8771 8826
gen 8827
mp 63 8752 8828
intro 8829
* 51 208
= 8831 208
imp 56 8832
all 8833
* 51 0
= 8835 0
ind 56
mul0 51
law 8838
mp 8836 8837 8839
* 51 6
= 8841 1
+ 55 51
* 51 5
+ 8844 51
= 8845 1
+ 55 0
s 8847
+ 8844 0
s 8849
= 8850 1
s 55
s 8844
= 8853 208
refl 8852
law 8855
subst 8854 55 1 961 8856
= 8850 208
add0 55
law 8859
refl 8848
law 8861
subst 8858 8847 55 8860 8862
subst 8851 8852 208 8857 8863
addS 55 0
law 8865
subst 8846 8848 208 8864 8866
mulS 51 1
law 8868
subst 8842 8843 208 8867 8869
intro 8870
gen 8871
mp 8834 8840 8872
mp 57 8830 8873
intro 8874
= 2052 1
+ 8494 1
+ 4763 5
= 8878 1
= 8878 13
refl 8877
law 8881
subst 8880 8494 0 8498 8882
subst 8879 2 1 3801 8883
mulS 1 0
law 8885
subst 8876 8877 1 8884 8886
gen 8887
mp 54 8875 8888
intro 8889
* 0 208
= 8891 0
imp 49 8892
all 8893
* 0 0
= 8895 0
ind 49
mul0 0
law 8898
mp 8896 8897 8899
* 0 6
= 8901 1
+ 48 0
+ 1929 0
= 8904 1
add0 48
law 8906
subst 8905 48 0 961 8907
mulS 0 1
law 8909
subst 8902 8903 0 8908 8910
intro 8911
gen 8912
mp 8894 8900 8913
mp 50 8890 8914
intro 8915
= 128 25
imp 8917 7085
= 143 8
imp 8919 3876
all 8920
spec 40 17 961
spec 8921 5 8922
spec 8918 1 8923
= 935 1
spec 14 5 6579
subst 8925 13 8 8926 961
subst 1392 42 8 8927 1048
mp 36 8924 8928
intro 8929
gen 8930
gen 8931
gen 8932
mp 47 8916 8933
intro 8934
+ 17 208
= 8936 7395
imp 8937 37
imp 38 8938
all 8939
= 1536 6585
imp 8941 119
ind 38
subst 8462 6585 1 6589 961
subst 625 1536 1 8944 1542
intro 8945
mp 8942 8943 8946
= 7743 9
inj 25 8
law 8949
+ 127 6
= 8951 1
subst 8952 7395 9 7413 961
= 1 8951
addS 17 1
law 8955
refl 8936
law 8957
subst 8954 8936 7743 8956 8958
subst 7746 8936 9 8953 8959
mp 8948 8950 8960
mp 36 961 8961
intro 8962
intro 8963
gen 8964
mp 8940 8947 8965
gen 8966
gen 8967
mp 41 8935 8968
intro 8969
+ 127 18
= 8971 1
+ 908 5
= 8973 1
+ 1098 1
+ 17 128
= 925 8976
spec 7869 17 7870
spec 8977 1 8978
= 8973 13
refl 19
law 8981
subst 8980 18 1098 1112 8982
subst 8974 8975 31 8979 8983
= 1 8973
+ 908 1
+ 127 25
= 8986 8987
spec 1680 5 1681
spec 8988 1 8989
subst 8985 19 20 8990 8982
subst 8972 19 31 8984 8991
gen 8992
gen 8993
gen 8994
mp 35 8970 8995
intro 8996
+ 17 13
+ 150 17
= 1 8999
spec 1680 1 1681
spec 7868 5 9001
refl 26
law 9003
subst 9000 26 8998 9002 9004
= 8971 128
refl 20
law 9007
subst 9006 8 13 6093 9008
subst 8972 8998 26 9005 9009
subst 8974 20 26 9010 8990
gen 9011
gen 9012
gen 9013
mp 30 8997 9014
intro 9015
+ 18 208
+ 17 7395
= 9017 9018
imp 21 9019
all 9020
+ 8 0
+ 5 6585
= 9022 9023
ind 21
+ 18 0
= 9026 1
= 18 25
= 1 1536
refl 6585
law 9030
subst 9029 6585 1 6589 9031
subst 9028 1 6585 9032 1544
add0 8
law 9034
subst 9027 8 9023 9033 9035
mp 9024 9025 9036
+ 908 6
= 9038 1
s 19
s 8973
= 9041 1
s 20
s 8971
= 9044 1
+ 17 9
+ 127 7408
= 9047 128
refl 9046
law 9049
subst 9048 9 7395 7416 9050
= 1 9047
addS 17 8
law 9053
subst 9052 9046 9043 9054 9050
subst 9045 9046 9018 9051 9055
= 9041 208
refl 9040
law 9058
subst 9057 19 20 961 9059
subst 9042 9043 9018 9056 9060
addS 18 1
law 9062
subst 9039 9040 9018 9061 9063
intro 9064
gen 9065
mp 9021 9037 9066
gen 9067
gen 9068
mp 24 9016 9069
intro 9070
+ 208 5
= 7395 9072
imp 14 9073
all 9074
= 6585 2
ind 14
= 1 6124
refl 2
law 9079
subst 9078 2 1 3801 9080
subst 8460 1 2 9081 6589
mp 9076 9077 9082
s 13
+ 6 17
= 1 9085
spec 11 1 961
spec 10 5 9087
refl 9072
law 9089
subst 9086 9072 9084 9088 9090
= 7408 208
refl 9
law 9093
subst 9092 8 13 961 9094
subst 7409 9084 9072 9091 9095
subst 7682 9 9072 9096 7413
intro 9097
gen 9098
mp 9075 9083 9099
gen 9100
mp 16 9071 9101
intro 9102
+ 6 208
s 7395
= 9104 9105
imp 10 9106
all 9107
+ 208 0
= 9109 6586
ind 10
+ 6 0
= 9112 1
subst 7623 1 6585 9032 7645
add0 208
law 9115
subst 9113 208 6586 9114 9116
mp 9110 9111 9117
+ 183 6
= 9119 1
s 7
s 7683
= 9122 1
s 9
s 7408
= 9125 208
refl 9124
law 9127
subst 9126 9 7395 7416 9128
= 9122 208
refl 9121
law 9131
subst 9130 7 9 961 9132
subst 9123 9124 9105 9129 9133
addS 6 1
law 9135
subst 9120 9121 9105 9134 9136
intro 9137
gen 9138
mp 9108 9118 9139
gen 9140
mp 12 9103 9141
intro 9142
+ 0 208
= 9144 208
imp 3 9145
all 9146
+ 0 0
= 9148 0
ind 3
add0 0
law 9151
mp 9149 9150 9152
+ 0 6
= 9154 1
s 2
s 6124
= 9157 208
refl 9156
law 9159
subst 9158 2 1 961 9160
addS 0 1
law 9162
subst 9155 9156 208 9161 9163
intro 9164
gen 9165
mp 9147 9153 9166
mp 4 9143 9167"
run_cmd CRTArithMeta.Checked.install ``target ``certificate `CRTArithReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ CRTArithKernel.Derives .pa [] target :=
  (CRTArithKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : CRTArithKernel.Env) : CRTArithKernel.Holds ρ target :=
  CRTArithKernel.accept_sound verified ρ
theorem paConsistent : ¬ CRTArithKernel.Derives .pa [] .bot := CRTArithKernel.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = (n1 * n2)) → False)) → False) → (n3 = (Nat.succ 0)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = (Nat.succ 0)) → False)) → False) → (n1 = (Nat.succ 0)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (n2 = (Nat.succ 0)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (n1 = n2))))))) → False)) → False) → False)) → False) → False)) → False) :=
  CRTArithKernel.export_negative verified CRTArithKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = (n1 * n2))) → (n3 = (Nat.succ 0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = n0)) → ((∃ n2 : Nat, ((n1 * n2) = (Nat.succ 0))) → (n1 = (Nat.succ 0)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → (n2 = (Nat.succ 0)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4))))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → (n1 = n2)))))))))) :=
  CRTArithKernel.export_correct verified CRTArithKernel.emptyEnv em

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
end CRTArithReplay
