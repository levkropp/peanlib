-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact WeakMulReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace WeakMulKernel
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

end WeakMulKernel



namespace WeakMulKernel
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

end WeakMulKernel



namespace WeakMulKernel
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

end WeakMulKernel



namespace WeakMulKernel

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

end WeakMulKernel



namespace WeakMulKernel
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

end WeakMulKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace WeakMulKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``WeakMulKernel.Term.var
  | "z" => some ``WeakMulKernel.Term.zero
  | "s" => some ``WeakMulKernel.Term.succ
  | "+" => some ``WeakMulKernel.Term.add
  | "*" => some ``WeakMulKernel.Term.mul
  | "bot" => some ``WeakMulKernel.Form.bot
  | "=" => some ``WeakMulKernel.Form.eq
  | "in" => some ``WeakMulKernel.Form.mem
  | "imp" => some ``WeakMulKernel.Form.imp
  | "all" => some ``WeakMulKernel.Form.allN
  | "allS" => some ``WeakMulKernel.Form.allS
  | "refl" => some ``WeakMulKernel.Law.refl
  | "inj" => some ``WeakMulKernel.Law.injective
  | "nz" => some ``WeakMulKernel.Law.nonzero
  | "add0" => some ``WeakMulKernel.Law.addZero
  | "addS" => some ``WeakMulKernel.Law.addSucc
  | "mul0" => some ``WeakMulKernel.Law.mulZero
  | "mulS" => some ``WeakMulKernel.Law.mulSucc
  | "?" => some ``WeakMulKernel.Proof.hole
  | "hyp" => some ``WeakMulKernel.Proof.hyp
  | "law" => some ``WeakMulKernel.Proof.law
  | "intro" => some ``WeakMulKernel.Proof.intro
  | "mp" => some ``WeakMulKernel.Proof.app
  | "dne" => some ``WeakMulKernel.Proof.dne
  | "gen" => some ``WeakMulKernel.Proof.genN
  | "genS" => some ``WeakMulKernel.Proof.genS
  | "spec" => some ``WeakMulKernel.Proof.specN
  | "specS" => some ``WeakMulKernel.Proof.specS
  | "subst" => some ``WeakMulKernel.Proof.subst
  | "ind" => some ``WeakMulKernel.Proof.ind
  | "comp" => some ``WeakMulKernel.Proof.comp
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

end WeakMulKernel.Export



namespace PeanisMeta.Direct
open WeakMulKernel Lean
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
  | term (t : WeakMulKernel.Term)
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

def termM : WeakMulKernel.Term → M Expr
  | .var n => do aM ``WeakMulKernel.Term.var #[← natM n]
  | .zero => cM ``WeakMulKernel.Term.zero
  | .succ x => do aM ``WeakMulKernel.Term.succ #[← termM x]
  | .add x y => do aM ``WeakMulKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``WeakMulKernel.Term.mul #[← termM x,← termM y]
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

open WeakMulKernel Lean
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
  exact @decide_eq_true _ (WeakMulKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : WeakMulKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : WeakMulKernel.Term) (e d : Proof)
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
open WeakMulKernel Lean Direct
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



namespace WeakMulReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : WeakMulKernel.Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n4
= 3 10
imp 11 6
all 12
imp 13 6
v n3
= 3 15
imp 16 6
all 17
imp 18 6
v n2
= 3 20
imp 21 6
all 22
imp 23 6
v n1
= 3 25
imp 26 6
all 27
imp 28 6
v n14
* 30 10
v n11
* 32 4
+ 31 33
+ 34 2
v n13
* 36 10
v n12
* 38 4
+ 37 39
= 35 40
imp 41 6
all 42
imp 43 6
v n8
* 10 20
* 45 46
v n9
* 38 48
* 49 25
+ 47 50
v n7
* 52 46
* 36 48
* 54 25
+ 53 55
= 51 56
v n6
* 15 20
* 58 59
v n10
* 61 48
* 62 2
+ 60 63
* 4 59
* 32 48
* 66 2
+ 65 67
= 64 68
* 48 25
* 58 20
+ 70 71
+ 72 2
* 45 25
* 52 20
+ 74 75
= 73 76
imp 77 6
all 78
imp 79 6
imp 69 80
imp 57 81
imp 44 82
imp 29 83
imp 24 84
imp 19 85
imp 14 86
imp 9 87
all 88
all 89
all 90
all 91
all 92
all 93
all 94
all 95
all 96
all 97
all 98
all 99
all 100
all 101
* 48 20
* 58 15
+ 103 104
+ 105 2
* 45 20
* 52 15
+ 107 108
= 106 109
imp 110 6
all 111
imp 112 6
* 52 25
+ 114 46
+ 115 2
* 58 25
* 4 20
+ 117 118
= 116 119
imp 120 6
all 121
imp 122 6
* 10 15
+ 70 124
+ 125 2
* 4 15
+ 74 127
= 126 128
imp 129 6
all 130
imp 131 6
imp 123 132
imp 113 133
imp 29 134
imp 24 135
imp 19 136
all 137
all 138
all 139
all 140
all 141
all 142
all 143
all 144
all 145
+ 25 0
+ 0 2
= 147 148
= 25 2
imp 149 150
all 151
all 152
imp 153 6
imp 146 154
imp 155 6
imp 156 6
imp 102 157
imp 158 6"
noncomputable def certificate : WeakMulKernel.Proof :=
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
* 51 1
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
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 8 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 2 5
imp 91 86
all 92
imp 93 86
all 94
= 5 1
= 25 5
imp 97 86
all 98
imp 99 86
imp 96 100
all 101
all 102
v n3
+ 104 1
= 105 17
imp 106 86
all 107
imp 108 86
= 105 5
imp 110 86
all 111
imp 112 86
imp 100 113
imp 109 114
all 115
all 116
all 117
v n4
+ 119 1
= 120 104
imp 121 86
all 122
imp 123 86
+ 119 17
+ 125 1
+ 104 5
= 126 127
imp 128 86
all 129
imp 130 86
imp 100 131
imp 124 132
all 133
all 134
all 135
all 136
* 119 17
+ 138 1
* 104 5
= 139 140
imp 141 86
all 142
imp 143 86
imp 100 144
imp 124 145
all 146
all 147
all 148
all 149
+ 127 1
= 151 18
imp 152 86
all 153
imp 154 86
imp 155 109
all 156
all 157
all 158
s 17
+ 160 1
= 161 6
imp 162 86
all 163
imp 164 86
imp 100 165
all 166
all 167
= 7 5
imp 169 86
all 170
imp 171 86
imp 172 86
all 173
= 1 0
imp 175 86
s 1
= 5 177
imp 178 86
all 179
imp 180 86
imp 176 181
all 182
imp 100 86
= 8 17
imp 185 86
all 186
imp 187 86
imp 184 188
all 189
all 190
imp 96 86
= 161 5
imp 193 86
all 194
imp 195 86
imp 192 196
imp 100 197
all 198
all 199
= 7 17
imp 201 86
all 202
imp 203 86
imp 184 204
all 205
all 206
imp 196 86
imp 208 188
all 209
all 210
s 119
+ 212 1
= 213 104
imp 214 86
all 215
imp 216 86
+ 51 1
= 218 17
imp 219 86
all 220
imp 221 86
s 138
+ 223 1
= 224 140
imp 225 86
all 226
imp 227 86
imp 100 228
imp 222 229
imp 217 230
all 231
all 232
all 233
all 234
= 218 5
imp 236 86
all 237
imp 238 86
v n5
* 240 5
+ 241 66
+ 242 1
* 119 5
+ 244 140
= 243 245
imp 246 86
all 247
imp 248 86
+ 240 17
+ 250 1
+ 119 104
= 251 252
imp 253 86
all 254
imp 255 86
imp 249 256
imp 239 257
all 258
all 259
all 260
all 261
all 262
= 218 66
imp 264 86
all 265
imp 266 86
imp 239 267
imp 222 268
all 269
all 270
= 105 18
v n6
+ 273 104
+ 274 1
+ 240 119
= 275 276
imp 277 86
all 278
imp 279 86
+ 273 5
+ 281 1
= 282 250
imp 283 86
all 284
imp 285 86
imp 280 286
imp 272 287
all 288
all 289
all 290
all 291
all 292
all 293
= 250 252
+ 240 1
+ 119 5
= 296 297
imp 272 298
imp 295 299
all 300
all 301
all 302
all 303
all 304
all 305
+ 5 17
+ 1 104
= 307 308
imp 272 309
all 310
all 311
all 312
all 313
+ 104 17
= 297 315
* 119 1
+ 317 56
* 104 1
+ 319 67
= 318 320
imp 316 321
all 322
all 323
all 324
all 325
all 326
+ 119 240
+ 328 1
+ 104 273
= 329 330
imp 331 86
all 332
imp 333 86
+ 17 240
+ 335 1
+ 5 273
= 336 337
imp 338 86
all 339
imp 340 86
imp 334 341
imp 272 342
all 343
all 344
all 345
all 346
all 347
all 348
imp 256 249
all 350
all 351
all 352
all 353
all 354
v n7
* 356 5
+ 357 138
+ 358 1
* 273 5
* 240 17
+ 360 361
= 359 362
imp 363 86
all 364
imp 365 86
* 356 104
* 367 5
* 119 104
* 369 17
+ 368 370
+ 371 1
* 273 104
* 373 5
* 240 104
* 375 17
+ 374 376
= 372 377
imp 378 86
all 379
imp 380 86
imp 366 381
all 382
all 383
all 384
all 385
all 386
all 387
all 388
= 218 240
imp 390 86
all 391
imp 392 86
= 218 119
imp 394 86
all 395
imp 396 86
= 218 104
imp 398 86
all 399
imp 400 86
v n14
* 402 119
v n11
* 404 240
+ 403 405
+ 406 1
v n13
* 408 119
v n12
* 410 240
+ 409 411
= 407 412
imp 413 86
all 414
imp 415 86
v n8
* 417 138
v n9
* 410 419
* 420 5
+ 418 421
* 356 138
* 408 419
* 424 5
+ 423 425
= 422 426
* 104 17
* 273 428
v n10
* 430 419
* 431 1
+ 429 432
* 240 428
* 404 419
* 435 1
+ 434 436
= 433 437
* 419 5
* 273 17
+ 439 440
+ 441 1
* 417 5
* 356 17
+ 443 444
= 442 445
imp 446 86
all 447
imp 448 86
imp 438 449
imp 427 450
imp 416 451
imp 239 452
imp 222 453
imp 401 454
imp 397 455
imp 393 456
all 457
all 458
all 459
all 460
all 461
all 462
all 463
all 464
all 465
all 466
all 467
all 468
all 469
all 470
* 419 17
+ 472 373
+ 473 1
* 417 17
+ 475 367
= 474 476
imp 477 86
all 478
imp 479 86
+ 439 369
+ 481 1
+ 443 375
= 482 483
imp 484 86
all 485
imp 486 86
imp 366 487
imp 480 488
imp 239 489
imp 222 490
imp 401 491
all 492
all 493
all 494
all 495
all 496
all 497
all 498
all 499
all 500
+ 5 0
= 502 2
imp 503 96
all 504
all 505
imp 506 86
imp 501 507
imp 508 86
hyp
= 218 273
imp 511 86
all 512
imp 513 86
v n15
* 515 240
* 410 273
+ 516 517
+ 518 1
* 402 240
* 408 273
+ 520 521
= 519 522
imp 523 86
all 524
imp 525 86
* 419 375
* 408 430
* 528 17
+ 527 529
* 417 375
* 402 430
* 532 17
+ 531 533
= 530 534
* 356 369
* 404 430
* 537 1
+ 536 538
* 273 369
* 410 430
* 541 1
+ 540 542
= 539 543
* 430 5
+ 545 367
+ 546 1
* 417 104
+ 439 548
= 547 549
imp 550 86
all 551
imp 552 86
imp 544 553
imp 535 554
imp 526 555
imp 239 556
imp 401 557
imp 397 558
imp 393 559
imp 514 560
= 218 356
imp 562 86
all 563
imp 564 86
v n16
* 566 273
* 408 356
+ 567 568
+ 569 1
* 515 273
* 402 356
+ 571 572
= 570 573
imp 574 86
all 575
imp 576 86
* 273 119
* 430 578
* 402 404
* 580 5
+ 579 581
* 419 578
* 515 404
* 584 5
+ 583 585
= 582 586
* 240 119
* 417 588
* 410 404
* 590 1
+ 589 591
* 356 588
* 408 404
* 594 1
+ 593 595
= 592 596
* 404 5
+ 598 475
+ 599 1
+ 545 472
= 600 601
imp 602 86
all 603
imp 604 86
imp 597 605
imp 587 606
imp 577 607
imp 239 608
imp 222 609
imp 393 610
imp 514 611
imp 565 612
all 613
= 218 417
imp 615 86
all 616
imp 617 86
v n17
* 619 356
* 402 417
+ 620 621
+ 622 1
* 566 356
* 515 417
+ 624 625
= 623 626
imp 627 86
all 628
imp 629 86
* 404 444
* 515 410
* 632 5
+ 631 633
* 430 444
* 566 410
* 636 5
+ 635 637
= 634 638
* 419 440
* 408 410
* 641 1
+ 640 642
* 417 440
* 402 410
* 645 1
+ 644 646
= 643 647
* 410 5
+ 649 472
+ 650 1
* 430 17
+ 598 652
= 651 653
imp 654 86
all 655
imp 656 86
imp 648 657
imp 639 658
imp 630 659
imp 239 660
imp 222 661
imp 401 662
imp 565 663
imp 618 664
all 665
all 666
= 218 419
imp 668 86
all 669
imp 670 86
v n18
* 672 119
* 515 419
+ 673 674
+ 675 1
* 619 119
* 566 419
+ 677 678
= 676 679
imp 680 86
all 681
imp 682 86
* 410 475
* 566 408
* 685 5
+ 684 686
* 404 475
* 619 408
* 689 5
+ 688 690
= 687 691
* 430 428
* 402 408
* 694 1
+ 693 695
* 419 428
* 515 408
* 698 1
+ 697 699
= 696 700
* 408 5
+ 702 652
+ 703 1
* 404 17
+ 649 705
= 704 706
imp 707 86
all 708
imp 709 86
imp 701 710
imp 692 711
imp 683 712
imp 239 713
imp 222 714
imp 401 715
imp 397 716
imp 671 717
all 718
all 719
all 720
v n19
* 722 119
* 566 240
+ 723 724
+ 725 1
* 619 240
+ 673 727
= 726 728
imp 729 86
all 730
imp 731 86
* 408 138
* 619 402
* 734 5
+ 733 735
* 410 138
* 672 402
* 738 5
+ 737 739
= 736 740
* 404 428
* 515 402
* 743 1
+ 742 744
* 566 402
* 746 1
+ 693 747
= 745 748
* 402 5
+ 750 705
+ 751 1
* 410 17
+ 702 753
= 752 754
imp 755 86
all 756
imp 757 86
imp 749 758
imp 741 759
imp 732 760
imp 239 761
imp 222 762
imp 401 763
imp 397 764
imp 393 765
all 766
all 767
all 768
all 769
v n20
* 771 119
+ 772 727
+ 773 1
* 672 240
+ 723 775
= 774 776
imp 777 86
all 778
imp 779 86
* 402 138
* 672 515
* 782 5
+ 781 783
* 722 515
* 785 5
+ 733 786
= 784 787
* 410 428
* 566 515
* 790 1
+ 789 791
* 619 515
* 793 1
+ 434 794
= 792 795
* 515 5
+ 797 440
+ 798 1
* 408 17
+ 750 800
= 799 801
imp 802 86
all 803
imp 804 86
imp 796 805
imp 788 806
imp 780 807
imp 239 808
imp 222 809
imp 401 810
imp 397 811
imp 393 812
all 813
all 814
all 815
all 816
all 817
v n21
* 819 119
+ 820 775
+ 821 1
* 722 240
+ 772 823
= 822 824
imp 825 86
all 826
imp 827 86
* 515 138
* 722 566
* 830 5
+ 829 831
* 771 566
* 833 5
+ 781 834
= 832 835
* 619 566
* 837 1
+ 429 838
* 672 566
* 840 1
+ 434 841
= 839 842
* 566 5
+ 844 440
+ 845 1
+ 797 444
= 846 847
imp 848 86
all 849
imp 850 86
imp 843 851
imp 836 852
imp 828 853
imp 239 854
imp 222 855
imp 401 856
imp 397 857
imp 393 858
all 859
all 860
all 861
all 862
all 863
all 864
v n22
* 866 119
+ 867 823
+ 868 1
* 771 240
+ 820 870
= 869 871
imp 872 86
all 873
imp 874 86
* 566 138
* 771 619
* 877 5
+ 876 878
* 819 619
* 880 5
+ 423 881
= 879 882
* 672 619
* 884 1
+ 429 885
* 722 619
* 887 1
+ 434 888
= 886 889
* 619 5
+ 891 440
+ 892 1
= 893 445
imp 894 86
all 895
imp 896 86
imp 890 897
imp 883 898
imp 875 899
imp 239 900
imp 222 901
imp 401 902
imp 397 903
imp 393 904
all 905
all 906
all 907
all 908
all 909
all 910
all 911
v n23
* 913 119
+ 914 870
+ 915 1
* 819 240
+ 867 917
= 916 918
imp 919 86
all 920
imp 921 86
* 819 672
* 923 5
+ 418 924
* 866 672
* 926 5
+ 423 927
= 925 928
* 722 672
* 930 1
+ 429 931
* 771 672
* 933 1
+ 434 934
= 932 935
imp 936 449
imp 929 937
imp 922 938
imp 239 939
imp 222 940
imp 401 941
imp 397 942
imp 393 943
all 944
all 945
all 946
all 947
all 948
all 949
all 950
all 951
v n24
* 953 119
+ 954 917
+ 955 1
* 866 240
+ 914 957
= 956 958
imp 959 86
all 960
imp 961 86
* 866 419
* 963 5
+ 418 964
* 913 419
* 966 5
+ 423 967
= 965 968
* 771 419
* 970 1
+ 429 971
* 819 419
* 973 1
+ 434 974
= 972 975
imp 976 449
imp 969 977
imp 962 978
imp 239 979
imp 222 980
imp 401 981
imp 397 982
imp 393 983
all 984
all 985
all 986
all 987
all 988
all 989
all 990
all 991
all 992
v n25
* 994 119
+ 995 405
+ 996 1
* 913 240
+ 954 998
= 997 999
imp 1000 86
all 1001
imp 1002 86
+ 418 967
* 953 419
* 1005 5
+ 423 1006
= 1004 1007
* 963 1
+ 434 1009
= 433 1010
imp 1011 449
imp 1008 1012
imp 1003 1013
imp 239 1014
imp 222 1015
imp 401 1016
imp 397 1017
imp 393 1018
all 1019
all 1020
all 1021
all 1022
all 1023
all 1024
all 1025
all 1026
all 1027
all 1028
v n26
* 1030 119
+ 1031 405
+ 1032 1
+ 995 411
= 1033 1034
imp 1035 86
all 1036
imp 1037 86
+ 418 1006
* 994 419
* 1040 5
+ 423 1041
= 1039 1042
imp 1043 450
imp 1038 1044
imp 239 1045
imp 222 1046
imp 401 1047
imp 397 1048
imp 393 1049
all 1050
all 1051
all 1052
all 1053
all 1054
all 1055
all 1056
all 1057
all 1058
all 1059
all 1060
v n27
* 1062 119
+ 1063 405
+ 1064 1
= 1065 412
imp 1066 86
all 1067
imp 1068 86
* 1030 419
* 1070 5
+ 423 1071
= 422 1072
imp 1073 450
imp 1069 1074
imp 239 1075
imp 222 1076
imp 401 1077
imp 397 1078
imp 393 1079
all 1080
all 1081
all 1082
all 1083
all 1084
all 1085
all 1086
all 1087
all 1088
all 1089
all 1090
all 1091
spec 470 408 510
spec 1092 410 1093
spec 1061 404 1094
spec 1029 430 1095
spec 993 419 1096
spec 952 417 1097
spec 912 356 1098
spec 865 273 1099
spec 818 240 1100
spec 770 119 1101
spec 721 104 1102
spec 667 17 1103
spec 614 5 1104
spec 561 1 1105
mp 393 1106 510
mp 397 1107 510
mp 401 1108 510
mp 222 1109 510
mp 239 1110 510
mp 416 1111 510
mp 427 1112 510
mp 438 1113 510
intro 1114
intro 1115
intro 1116
intro 1117
intro 1118
intro 1119
intro 1120
intro 1121
gen 1122
gen 1123
gen 1124
gen 1125
gen 1126
gen 1127
gen 1128
gen 1129
gen 1130
gen 1131
gen 1132
gen 1133
gen 1134
gen 1135
mp 471 510 1136
* 430 104
* 356 119
+ 1138 1139
+ 1140 1
* 419 104
* 417 119
+ 1142 1143
= 1141 1144
imp 1145 86
all 1146
imp 1147 86
+ 483 1
+ 357 373
= 1149 1150
imp 1151 86
all 1152
imp 1153 86
+ 545 588
+ 1155 1
+ 439 578
= 1156 1157
imp 1158 86
all 1159
imp 1160 86
imp 1154 1161
imp 1148 1162
imp 239 1163
imp 401 1164
imp 397 1165
* 417 240
+ 705 1167
+ 1168 1
* 419 240
+ 652 1170
= 1169 1171
imp 1172 86
all 1173
imp 1174 86
* 273 240
+ 598 1176
+ 1177 1
* 356 240
+ 545 1179
= 1178 1180
imp 1181 86
all 1182
imp 1183 86
imp 449 1184
imp 1175 1185
imp 239 1186
imp 222 1187
imp 393 1188
all 1189
+ 753 1142
+ 1191 1
+ 705 1138
= 1192 1193
imp 1194 86
all 1195
imp 1196 86
+ 545 444
+ 1198 1
+ 439 475
= 1199 1200
imp 1201 86
all 1202
imp 1203 86
+ 649 367
+ 1205 1
+ 598 548
= 1206 1207
imp 1208 86
all 1209
imp 1210 86
imp 1204 1211
imp 1197 1212
imp 239 1213
imp 222 1214
imp 401 1215
all 1216
all 1217
+ 800 1138
+ 1219 1
* 404 104
+ 753 1221
= 1220 1222
imp 1223 86
all 1224
imp 1225 86
+ 598 138
+ 1227 1
= 1228 601
imp 1229 86
all 1230
imp 1231 86
+ 702 369
+ 1233 1
+ 649 1142
= 1234 1235
imp 1236 86
all 1237
imp 1238 86
imp 1232 1239
imp 1226 1240
imp 239 1241
imp 222 1242
imp 401 1243
all 1244
all 1245
all 1246
* 402 17
+ 1248 1221
+ 1249 1
* 410 104
+ 800 1251
= 1250 1252
imp 1253 86
all 1254
imp 1255 86
+ 649 138
+ 1257 1
+ 598 361
= 1258 1259
imp 1260 86
all 1261
imp 1262 86
+ 750 369
+ 1264 1
+ 702 375
= 1265 1266
imp 1267 86
all 1268
imp 1269 86
imp 1263 1270
imp 1256 1271
imp 239 1272
imp 222 1273
imp 401 1274
all 1275
all 1276
all 1277
all 1278
* 515 17
+ 1280 373
+ 1281 1
* 408 104
+ 1248 1283
= 1282 1284
imp 1285 86
all 1286
imp 1287 86
+ 702 138
+ 1289 1
= 1290 362
imp 1291 86
all 1292
imp 1293 86
+ 797 369
+ 1295 1
+ 750 375
= 1296 1297
imp 1298 86
all 1299
imp 1300 86
imp 1294 1301
imp 1288 1302
imp 239 1303
imp 222 1304
imp 401 1305
all 1306
all 1307
all 1308
all 1309
all 1310
* 566 17
+ 1312 373
+ 1313 1
+ 1280 367
= 1314 1315
imp 1316 86
all 1317
imp 1318 86
+ 844 369
+ 1320 1
+ 797 375
= 1321 1322
imp 1323 86
all 1324
imp 1325 86
imp 366 1326
imp 1319 1327
imp 239 1328
imp 222 1329
imp 401 1330
all 1331
all 1332
all 1333
all 1334
all 1335
all 1336
* 619 17
+ 1338 373
+ 1339 1
= 1340 476
imp 1341 86
all 1342
imp 1343 86
+ 891 369
+ 1345 1
= 1346 483
imp 1347 86
all 1348
imp 1349 86
imp 366 1350
imp 1344 1351
imp 239 1352
imp 222 1353
imp 401 1354
all 1355
all 1356
all 1357
all 1358
all 1359
all 1360
all 1361
spec 500 417 510
spec 1362 356 1363
spec 1337 273 1364
spec 1311 240 1365
spec 1279 119 1366
spec 1247 104 1367
spec 1218 17 1368
spec 1190 5 1369
spec 1166 1 1370
mp 401 1371 510
mp 222 1372 510
mp 239 1373 510
mp 480 1374 510
mp 366 1375 510
intro 1376
intro 1377
intro 1378
intro 1379
intro 1380
gen 1381
gen 1382
gen 1383
gen 1384
gen 1385
gen 1386
gen 1387
gen 1388
gen 1389
mp 501 510 1390
+ 17 0
= 1392 2
= 17 1
imp 1393 1394
spec 505 5 510
spec 1395 1 1396
mp 503 1397 510
intro 1398
gen 1399
gen 1400
mp 506 1391 1401
intro 1402
mp 509 1137 1403
intro 1404
intro 1405
= 1392 1
spec 3 1 510
subst 1407 2 1 1408 510
= 1 1392
add0 5
law 1411
refl 502
law 1413
subst 1410 502 5 1412 1414
subst 1394 502 1 1409 1415
intro 1416
gen 1417
gen 1418
mp 506 1406 1419
intro 1420
* 439 17
+ 1422 370
+ 1423 1
* 443 17
+ 1425 376
= 1424 1426
imp 1427 86
all 1428
imp 1429 86
* 652 5
* 588 5
+ 1431 1432
+ 1433 1
* 472 5
* 578 5
+ 1435 1436
= 1434 1437
imp 1438 86
all 1439
imp 1440 86
+ 652 588
+ 1442 1
+ 472 578
= 1443 1444
imp 1445 86
all 1446
imp 1447 86
imp 1441 1448
imp 239 1449
* 1221 5
+ 1451 66
+ 1452 1
* 1138 5
* 1179 5
+ 1454 1455
= 1453 1456
imp 1457 86
all 1458
imp 1459 86
+ 1221 17
+ 1461 1
+ 1138 1179
= 1462 1463
imp 1464 86
all 1465
imp 1466 86
imp 1460 1467
imp 239 1468
all 1469
* 410 119
* 1471 5
+ 1472 66
+ 1473 1
* 404 119
* 1475 5
+ 1476 140
= 1474 1477
imp 1478 86
all 1479
imp 1480 86
+ 1471 17
+ 1482 1
+ 1475 104
= 1483 1484
imp 1485 86
all 1486
imp 1487 86
imp 1481 1488
imp 239 1489
all 1490
all 1491
* 408 240
* 1493 5
+ 1494 66
+ 1495 1
= 1496 245
imp 1497 86
all 1498
imp 1499 86
+ 1493 17
+ 1501 1
= 1502 252
imp 1503 86
all 1504
imp 1505 86
imp 1500 1506
imp 239 1507
all 1508
all 1509
all 1510
* 356 1
* 417 1
spec 262 1513 510
spec 1511 1512 1514
spec 1492 138 1515
spec 1470 428 1516
spec 1450 5 1517
mp 222 1518 510
* 481 17
+ 1520 1
= 1521 1426
imp 1522 86
all 1523
imp 1524 86
= 1424 1520
imp 1526 86
all 1527
imp 1528 86
* 652 104
* 588 104
+ 1530 1531
+ 1532 1
* 1442 104
= 1533 1534
imp 1535 86
all 1536
imp 1537 86
+ 1534 1
= 1539 5
imp 1540 86
all 1541
imp 1542 86
= 1533 5
imp 1544 86
all 1545
imp 1546 86
imp 1543 1547
imp 1538 1548
* 1512 5
* 138 5
+ 1550 1551
* 1221 119
* 1176 119
+ 1553 1554
+ 1555 1
= 1556 17
imp 1557 86
all 1558
imp 1559 86
= 1556 5
imp 1561 86
all 1562
imp 1563 86
imp 100 1564
imp 1560 1565
all 1566
+ 1513 428
* 1568 5
* 1513 5
* 428 5
+ 1570 1571
spec 117 1572 510
spec 1567 1569 1573
spec 1549 1552 1574
= 1572 1569
= 1423 1
imp 1577 1547
spec 102 1572 510
spec 1578 1569 1579
* 5 417
* 1 1581
* 17 104
* 5 1583
+ 1582 1584
= 1 1520
= 1520 1
* 1 417
+ 1588 1583
* 1589 5
* 5 419
* 104 119
+ 1591 1592
* 1593 17
= 1594 1
* 1588 5
* 1583 5
+ 1596 1597
* 1591 17
* 1592 17
+ 1599 1600
= 1601 1
+ 1582 1597
* 17 419
* 5 1604
+ 1605 1600
+ 1605 1
= 1606 1607
= 1600 1
* 5 104
* 17 1610
* 17 119
* 104 1612
= 1613 1
* 5 17
* 1615 104
* 1583 1
* 17 319
= 1617 1618
* 140 1
* 104 56
= 1620 1621
all 1622
spec 83 5 510
spec 1623 17 1624
spec 1619 104 1625
* 66 104
* 428 119
* 1 119
= 1628 1629
* 1 104
= 319 1631
spec 63 17 510
spec 1632 5 1633
refl 1627
law 1635
subst 1630 66 1615 1634 1636
= 1 1628
* 428 1
* 104 67
= 1639 1640
* 244 1
* 119 56
= 1642 1643
all 1644
spec 83 17 510
spec 1645 5 1646
spec 1641 104 1647
subst 1638 1627 1611 1648 1636
subst 1614 1627 1616 1637 1649
subst 1614 1616 1584 1626 1650
* 17 140
* 104 138
= 1653 319
= 317 1629
spec 63 104 510
spec 1655 5 1656
refl 1652
law 1658
subst 1654 140 1610 1657 1659
* 1592 1
* 104 317
= 1661 1662
spec 1645 104 1646
spec 1663 5 1664
subst 1609 1652 1611 1660 1665
subst 1609 1611 1584 1651 1666
refl 1603
law 1668
subst 1608 1597 1584 1667 1669
+ 1 1600
= 1601 1671
= 1599 1
* 1 443
* 5 472
= 1675 56
* 419 1
* 1 419
= 1677 1678
spec 63 417 510
spec 1679 5 1680
refl 1674
law 1682
subst 1676 443 1581 1681 1683
* 1591 1
* 5 1677
= 1685 1686
spec 83 1 510
spec 82 417 1688
spec 1687 5 1689
subst 1673 1674 1582 1684 1690
refl 1598
law 1692
subst 1672 1596 1582 1691 1693
subst 1602 1603 1585 1670 1694
* 1593 1
+ 1685 1661
= 1696 1697
* 17 430
+ 1699 5
* 1700 1
* 1699 1
+ 1702 56
= 1701 1703
all 1704
spec 77 1588 510
spec 1705 1583 1706
spec 1698 5 1707
subst 1595 1598 1585 1695 1708
* 1 17
= 1520 1710
= 481 1
+ 1588 428
+ 1591 369
+ 1591 1
= 1714 1715
spec 1655 17 1656
refl 1713
law 1718
subst 1716 428 1583 1717 1719
+ 1 369
= 481 1721
spec 1679 1 1680
refl 1568
law 1724
subst 1722 1513 1588 1723 1725
subst 1712 1713 1589 1720 1726
refl 1569
law 1728
subst 1711 1568 1589 1727 1729
subst 1587 1590 1585 1709 1730
subst 1586 1569 1585 1731 1729
+ 1582 1571
+ 1605 370
= 1734 1607
= 370 1
= 370 1710
refl 1571
law 1738
subst 1737 428 1583 1717 1739
subst 1736 1597 1584 1667 1740
refl 1733
law 1742
subst 1735 1571 1584 1741 1743
+ 1 370
= 1423 1745
= 1422 1
= 1422 1710
refl 1570
law 1749
subst 1748 1513 1588 1723 1750
subst 1747 1596 1582 1691 1751
refl 1572
law 1753
subst 1746 1570 1582 1752 1754
subst 1577 1733 1585 1744 1755
subst 1577 1585 1569 1732 1756
mp 1576 1580 1757
mp 1529 1575 1758
* 483 17
+ 1760 1
= 1761 1426
imp 1762 86
all 1763
imp 1764 86
= 1521 1760
imp 1766 86
all 1767
imp 1768 86
* 1444 104
= 1539 1770
imp 1771 86
all 1772
imp 1773 86
+ 1770 1
= 1775 5
imp 1776 86
all 1777
imp 1778 86
imp 1779 1543
imp 1774 1780
+ 1221 1176
* 1782 119
+ 1783 1
= 1784 17
imp 1785 86
all 1786
imp 1787 86
= 1784 5
imp 1789 86
all 1790
imp 1791 86
imp 100 1792
imp 1788 1793
all 1794
+ 1512 138
* 1796 5
spec 117 1569 510
spec 1795 1797 1798
spec 1781 1552 1799
+ 356 273
* 1801 104
* 1802 5
+ 1520 1803
+ 1804 1
+ 1760 1803
= 1805 1806
imp 1807 86
all 1808
imp 1809 86
+ 1534 5
+ 1811 1
+ 1770 5
= 1812 1813
imp 1814 86
all 1815
imp 1816 86
imp 1817 1774
+ 273 240
* 1819 17
* 1820 1
+ 1783 5
+ 1822 1
= 1823 18
imp 1824 86
all 1825
imp 1826 86
imp 1827 1788
all 1828
spec 158 1569 510
spec 1829 1797 1830
spec 1818 1821 1831
* 473 5
* 358 104
+ 1833 1834
+ 1835 1
= 1836 1806
imp 1837 86
all 1838
imp 1839 86
= 1805 1835
imp 1841 86
all 1842
imp 1843 86
+ 417 356
* 1845 119
* 1846 17
+ 1534 1847
+ 1848 1
* 1140 17
+ 475 375
* 1851 119
+ 1850 1852
= 1849 1853
imp 1854 86
all 1855
imp 1856 86
+ 1853 1
= 1858 5
imp 1859 86
all 1860
imp 1861 86
= 1849 5
imp 1863 86
all 1864
imp 1865 86
imp 1862 1866
imp 1857 1867
+ 1797 1821
+ 419 417
* 1870 240
* 1871 104
+ 1783 1872
+ 1873 1
= 1874 17
imp 1875 86
all 1876
imp 1877 86
= 1874 5
imp 1879 86
all 1880
imp 1881 86
imp 100 1882
imp 1878 1883
all 1884
+ 443 361
* 1886 1
* 273 1
+ 1888 140
* 1889 17
+ 1887 1890
+ 1569 1821
spec 117 1892 510
spec 1885 1891 1893
spec 1868 1869 1894
= 1892 1891
= 1804 1
imp 1897 1866
spec 102 1892 510
spec 1898 1891 1899
* 17 240
* 1 1901
* 17 273
* 1 1903
+ 1904 1584
+ 1902 1905
+ 1582 1906
= 1 1835
= 1835 1
+ 1582 1902
+ 1910 1905
* 104 273
* 5 1912
+ 1605 1913
+ 1914 1
+ 1913 1
+ 1605 1916
= 1915 1917
* 104 430
* 17 1919
+ 1920 5
+ 1921 1
+ 1920 8
= 1922 1923
all 1924
spec 23 1582 510
spec 1925 1902 1926
spec 1918 1905 1927
+ 1910 1890
+ 1914 1834
= 1930 1915
= 1834 1
* 1 273
+ 1933 1610
* 1934 17
* 5 356
+ 1936 1612
* 1937 104
= 1938 1
* 1933 17
* 1610 17
+ 1940 1941
* 1936 104
* 1612 104
+ 1943 1944
= 1945 1
+ 1904 1941
* 104 356
* 5 1948
+ 1949 1944
+ 1949 1
= 1950 1951
= 1944 1
* 5 428
* 17 369
= 1955 67
refl 1954
law 1957
subst 1956 428 1583 1717 1958
* 1612 1
* 17 317
= 1960 1961
spec 1623 104 1624
spec 1962 17 1963
subst 1953 1954 1584 1959 1964
refl 1947
law 1966
subst 1952 1941 1584 1965 1967
+ 1 1944
= 1945 1969
= 1943 1
* 1 440
* 5 367
= 1973 56
* 1 356
= 1512 1975
spec 63 273 510
spec 1976 17 1977
refl 1972
law 1979
subst 1974 440 1903 1978 1980
* 1936 1
* 5 1512
= 1982 1983
spec 82 273 1688
spec 1984 17 1985
subst 1971 1972 1904 1981 1986
refl 1942
law 1988
subst 1970 1940 1904 1987 1989
subst 1946 1947 1905 1968 1990
* 1937 1
+ 1982 1960
= 1992 1993
* 17 417
+ 1995 5
* 1996 1
* 1995 1
+ 1998 56
= 1997 1999
all 2000
spec 77 1933 510
spec 2001 1610 2002
spec 1994 17 2003
subst 1939 1942 1905 1991 2004
= 1834 1631
= 358 1
+ 1933 140
+ 1936 138
+ 1936 1
= 2009 2010
refl 2008
law 2012
subst 2011 140 1610 1657 2013
+ 1 138
= 358 2015
spec 1976 1 1977
refl 1889
law 2018
subst 2016 1888 1933 2017 2019
subst 2007 2008 1934 2014 2020
refl 1890
law 2022
subst 2006 1889 1934 2021 2023
subst 1932 1935 1905 2005 2024
refl 1929
law 2026
subst 1931 1890 1905 2025 2027
+ 1 1834
= 1835 2029
= 1833 1
+ 1581 1901
* 2032 1
+ 1604 1912
* 2034 5
= 2035 1
* 1581 1
* 1901 1
+ 2037 2038
* 1604 5
* 1912 5
+ 2040 2041
= 2042 1
+ 1582 2038
+ 1605 2041
= 2045 1607
= 2041 1
* 1 240
* 17 2048
* 5 273
* 104 2050
= 2051 1
* 1710 240
* 1610 1
* 5 319
= 2054 2055
spec 82 17 1688
spec 2056 240 2057
* 67 240
* 140 273
= 2060 1933
spec 1632 1 1633
refl 2059
law 2063
subst 2061 67 1710 2062 2064
= 1 2060
spec 1645 1 1646
spec 1622 240 2067
subst 2066 2059 2049 2068 2064
subst 2052 2059 2053 2065 2069
subst 2052 2053 1902 2058 2070
* 240 1
* 17 2072
* 104 360
= 2074 319
= 1888 1933
spec 63 240 510
spec 2076 1 2077
refl 2073
law 2079
subst 2075 2072 2048 2078 2080
* 1912 1
* 104 1888
= 2082 2083
spec 1645 240 1646
spec 2084 1 2085
subst 2047 2073 2049 2081 2086
subst 2047 2049 1902 2071 2087
refl 2044
law 2089
subst 2046 2038 1902 2088 2090
+ 1 2041
= 2042 2092
= 2040 1
* 5 1588
* 17 1591
= 2096 1
* 61 417
* 1615 1
* 5 67
= 2099 2100
spec 82 5 1688
spec 2101 417 2102
* 56 417
* 66 419
= 2105 1678
= 67 1710
spec 63 5 510
spec 2107 1 2108
refl 2104
law 2110
subst 2106 56 61 2109 2111
= 1 2105
spec 1623 1 1624
spec 81 417 2114
subst 2113 2104 2095 2115 2111
subst 2097 2104 2098 2112 2116
subst 2097 2098 1582 2103 2117
* 5 1513
* 17 439
= 2120 67
refl 2119
law 2122
subst 2121 1513 1588 1723 2123
* 1604 1
* 17 1677
= 2125 2126
spec 1623 417 1624
spec 2127 1 2128
subst 2094 2119 2095 2124 2129
subst 2094 2095 1582 2118 2130
refl 2039
law 2132
subst 2093 2037 1582 2131 2133
subst 2043 2044 1910 2091 2134
* 2034 1
+ 2125 2082
= 2136 2137
+ 1919 5
* 2139 1
* 1919 1
+ 2141 56
= 2140 2142
all 2143
spec 77 1581 510
spec 2144 1901 2145
spec 2138 1 2146
subst 2036 2039 1910 2135 2147
= 1833 61
= 473 1
+ 1581 361
+ 1604 373
+ 1604 1
= 2152 2153
spec 2076 17 2077
refl 2151
law 2156
subst 2154 361 1901 2155 2157
+ 1 373
= 473 2159
refl 1886
law 2161
subst 2160 443 1581 1681 2162
subst 2150 2151 2032 2158 2163
refl 1887
law 2165
subst 2149 1886 2032 2164 2166
subst 2031 2033 1910 2148 2167
refl 1891
law 2169
subst 2030 1887 1910 2168 2170
subst 1909 1929 1911 2028 2171
subst 1909 1911 1907 1928 2172
subst 1908 1891 1907 2173 2170
+ 1902 1904
+ 1585 2175
* 17 1592
+ 1605 2177
+ 1913 1949
+ 2178 2179
= 2180 1
+ 1584 2175
+ 1582 2182
+ 2177 2179
+ 1605 2184
= 2185 1607
= 2184 1
+ 1584 1904
+ 1902 2188
+ 2177 1949
+ 1913 2190
= 2191 1916
+ 2177 1
+ 1 2177
= 2193 2194
spec 15 1584 510
spec 2195 1904 2196
refl 2189
law 2198
subst 2192 2188 1905 2197 2199
+ 2177 1916
+ 1913 2193
= 2201 2202
* 119 240
* 104 2204
+ 2205 8
+ 2205 1
+ 5 2207
= 2206 2208
all 2209
spec 34 1584 510
spec 2210 1902 2211
spec 2203 1904 2212
subst 2187 2189 1906 2200 2213
refl 2183
law 2215
subst 2186 2182 1906 2214 2216
+ 2178 1
+ 1605 2193
= 2218 2219
spec 1925 1584 1926
spec 2220 2175 2221
subst 2181 2183 1907 2217 2222
+ 1585 1821
+ 2178 1803
= 2225 2218
= 1803 1
+ 1901 1903
* 2228 1
+ 1912 1948
* 2230 5
= 2231 1
* 1903 1
+ 2038 2233
* 1948 5
+ 2041 2235
= 2236 1
+ 1902 2233
+ 1913 2235
= 2239 1916
= 2235 1
* 17 1933
* 104 1936
= 2243 1
* 1710 273
spec 2056 273 2057
* 67 273
* 140 356
= 2248 1975
refl 2247
law 2250
subst 2249 67 1710 2062 2251
= 1 2248
spec 1622 273 2067
subst 2253 2247 2242 2254 2251
subst 2244 2247 2245 2252 2255
subst 2244 2245 1904 2246 2256
* 17 1888
* 104 357
= 2259 319
refl 2258
law 2261
subst 2260 1888 1933 2017 2262
* 1948 1
* 104 1512
= 2264 2265
spec 1645 273 1646
spec 2266 1 2267
subst 2241 2258 2242 2263 2268
subst 2241 2242 1904 2257 2269
refl 2238
law 2271
subst 2240 2233 1904 2270 2272
+ 1 2235
= 2236 2274
refl 2234
law 2276
subst 2275 2038 1902 2088 2277
subst 2237 2238 2175 2273 2278
* 2230 1
+ 2082 2264
= 2280 2281
* 119 356
+ 2283 5
* 2284 1
* 2283 1
+ 2286 56
= 2285 2287
all 2288
spec 77 1901 510
spec 2289 1903 2290
spec 2282 1 2291
subst 2232 2234 2175 2279 2292
= 1803 61
= 1802 1
+ 240 273
* 2296 17
+ 273 356
* 2298 104
= 2299 1
+ 361 440
+ 373 367
= 2302 1
+ 1901 440
+ 1912 367
+ 1912 1
= 2305 2306
refl 2304
law 2308
subst 2307 440 1903 1978 2309
+ 1 367
= 2302 2311
refl 2301
law 2313
subst 2312 361 1901 2155 2314
subst 2303 2304 2228 2310 2315
* 2298 1
+ 1888 1512
= 2317 2318
+ 356 5
* 2320 1
+ 1512 56
= 2321 2322
all 2323
spec 77 240 510
spec 2324 273 2325
spec 2319 17 2326
subst 2300 2301 2228 2316 2327
= 1802 1631
+ 356 1
+ 1 356
= 2330 2331
spec 15 273 510
spec 2332 240 2333
refl 1820
law 2335
subst 2329 1819 2296 2334 2336
subst 2295 2297 2228 2328 2337
refl 1821
law 2339
subst 2294 1820 2228 2338 2340
subst 2227 2229 2175 2293 2341
refl 2224
law 2343
subst 2226 1821 2175 2342 2344
+ 1 1803
= 1804 2346
refl 1892
law 2348
subst 2347 1569 1585 1731 2349
subst 1897 2224 2176 2345 2350
subst 1897 2176 1907 2223 2351
subst 1897 1907 1891 2174 2352
mp 1896 1900 2353
mp 1844 1895 2354
* 476 5
* 362 104
+ 2356 2357
+ 2358 1
= 2359 1806
imp 2360 86
all 2361
imp 2362 86
= 1836 2358
imp 2364 86
all 2365
imp 2366 86
* 1144 17
+ 444 373
* 2369 119
+ 2368 2370
= 1858 2371
imp 2372 86
all 2373
imp 2374 86
+ 2371 1
= 2376 5
imp 2377 86
all 2378
imp 2379 86
imp 2380 1862
imp 2375 2381
+ 1475 1167
* 2383 104
+ 1142 578
* 2385 240
+ 2384 2386
+ 2387 1
= 2388 17
imp 2389 86
all 2390
imp 2391 86
= 2388 5
imp 2393 86
all 2394
imp 2395 86
imp 100 2396
imp 2392 2397
all 2398
+ 357 440
* 2400 1
+ 2072 244
* 2402 17
+ 2401 2403
spec 117 1891 510
spec 2399 2404 2405
spec 2382 1869 2406
+ 1834 1
= 2408 2357
imp 2409 86
all 2410
imp 2411 86
+ 1833 1
= 2413 2356
imp 2414 86
all 2415
imp 2416 86
+ 1850 1
= 2418 2368
imp 2419 86
all 2420
imp 2421 86
+ 1852 1
= 2423 5
imp 2424 86
all 2425
imp 2426 86
+ 2368 5
= 1858 2428
imp 2429 86
all 2430
imp 2431 86
imp 2427 2432
imp 2422 2433
+ 2384 1
* 430 119
+ 2436 1170
* 2437 104
= 2435 2438
imp 2439 86
all 2440
imp 2441 86
+ 2384 17
+ 2443 1
+ 2438 5
= 2444 2445
imp 2446 86
all 2447
imp 2448 86
imp 100 2449
imp 2442 2450
all 2451
* 419 273
+ 411 2453
* 2454 119
+ 2455 1
= 2456 104
imp 2457 86
all 2458
imp 2459 86
+ 2455 17
+ 2461 1
= 2462 127
imp 2463 86
all 2464
imp 2465 86
imp 100 2466
imp 2460 2467
all 2468
all 2469
spec 136 1887 510
spec 2470 2401 2471
spec 2452 1890 2472
spec 2434 2403 2473
* 1144 5
= 2418 2475
imp 2476 86
all 2477
imp 2478 86
imp 100 2479
imp 1148 2480
+ 2383 1
= 2482 2437
imp 2483 86
all 2484
imp 2485 86
* 2383 17
+ 2487 1
* 2437 5
= 2488 2489
imp 2490 86
all 2491
imp 2492 86
imp 100 2493
imp 2486 2494
all 2495
+ 2454 1
= 2497 104
imp 2498 86
all 2499
imp 2500 86
* 2454 17
+ 2502 1
= 2503 140
imp 2504 86
all 2505
imp 2506 86
imp 100 2507
imp 2501 2508
all 2509
all 2510
spec 149 1886 510
spec 2511 2400 2512
spec 2496 1 2513
spec 2481 1 2514
mp 480 2515 510
spec 89 1 510
mp 89 2516 2517
mp 2417 2474 2518
= 105 104
imp 2520 86
all 2521
imp 2522 86
+ 1851 1
= 2524 2369
imp 2525 86
all 2526
imp 2527 86
= 120 5
imp 2529 86
all 2530
imp 2531 86
* 2369 5
= 2423 2533
imp 2534 86
all 2535
imp 2536 86
imp 2532 2537
imp 2528 2538
+ 2385 1
+ 548 1139
= 2540 2541
imp 2542 86
all 2543
imp 2544 86
* 2385 17
+ 2546 1
* 2541 5
= 2547 2548
imp 2549 86
all 2550
imp 2551 86
imp 100 2552
imp 2545 2553
all 2554
+ 2436 1179
+ 2556 1
= 2557 104
imp 2558 86
all 2559
imp 2560 86
* 2556 17
+ 2562 1
= 2563 140
imp 2564 86
all 2565
imp 2566 86
imp 100 2567
imp 2561 2568
all 2569
all 2570
spec 149 1889 510
spec 2571 2402 2572
spec 2555 17 2573
spec 2539 17 2574
mp 366 2575 510
spec 89 17 510
mp 2523 2576 2577
mp 2412 2519 2578
mp 2367 2407 2579
= 2404 1869
= 2358 1
imp 2582 2380
spec 102 2404 510
spec 2583 1869 2584
* 1 1936
* 5 1612
+ 1904 2587
+ 1902 2588
+ 2586 2589
= 1 1806
= 1806 1
+ 2586 2587
+ 2593 2175
* 5 1995
* 104 240
* 17 2596
+ 2595 2597
+ 2598 2179
= 2599 1
+ 2587 2175
+ 2586 2601
+ 2597 2179
+ 2595 2603
+ 2595 1
= 2604 2605
= 2603 1
+ 2587 1904
+ 1902 2608
+ 2597 1949
+ 1913 2610
= 2611 1916
+ 2597 1
+ 1 2597
= 2613 2614
spec 15 2587 510
spec 2615 1904 2616
refl 2609
law 2618
subst 2612 2608 2588 2617 2619
+ 2597 1916
+ 1913 2613
= 2621 2622
* 119 273
* 104 2624
+ 2625 8
+ 2625 1
+ 5 2627
= 2626 2628
all 2629
spec 34 2587 510
spec 2630 1902 2631
spec 2623 1904 2632
subst 2607 2609 2589 2620 2633
refl 2602
law 2635
subst 2606 2601 2589 2634 2636
+ 2598 1
+ 2595 2613
= 2638 2639
* 104 419
* 17 2641
+ 2642 5
+ 2643 1
+ 2642 8
= 2644 2645
all 2646
spec 23 2586 510
spec 2647 2587 2648
spec 2640 2175 2649
subst 2600 2602 2590 2637 2650
+ 2593 1821
+ 2598 1803
= 2653 2638
refl 2652
law 2655
subst 2654 1821 2175 2342 2656
= 1806 2346
= 1760 1
+ 1975 1612
* 2660 5
+ 1581 2596
* 2662 17
= 2663 1
* 1975 5
* 1612 5
+ 2665 2666
* 1581 17
* 2596 17
+ 2668 2669
= 2670 1
+ 2586 2666
+ 2595 2669
= 2673 2605
= 2669 1
* 5 119
* 17 2676
* 104 1901
= 2678 1
* 1615 119
spec 1619 119 1625
* 66 119
* 428 240
= 2683 2048
refl 2682
law 2685
subst 2684 66 1615 1634 2686
= 1 2683
spec 1641 119 1647
subst 2688 2682 2677 2689 2686
subst 2679 2682 2680 2687 2690
subst 2679 2680 2587 2681 2691
* 17 244
* 104 361
= 2694 319
= 2072 2048
spec 63 119 510
spec 2696 5 2697
refl 2693
law 2699
subst 2695 244 2676 2698 2700
* 2596 1
* 104 2072
= 2702 2703
spec 1645 119 1646
spec 2704 5 2705
subst 2675 2693 2677 2701 2706
subst 2675 2677 2587 2692 2707
refl 2672
law 2709
subst 2674 2666 2587 2708 2710
+ 1 2669
= 2670 2712
= 2668 1
* 1 357
* 5 475
= 2716 56
= 1513 1588
spec 63 356 510
spec 2718 5 2719
refl 2715
law 2721
subst 2717 357 1936 2720 2722
= 2037 2119
spec 82 356 1688
spec 2724 5 2725
subst 2714 2715 2586 2723 2726
refl 2667
law 2728
subst 2713 2665 2586 2727 2729
subst 2671 2672 2593 2711 2730
* 2662 1
+ 2037 2702
= 2732 2733
+ 1604 5
* 2735 1
+ 2125 56
= 2736 2737
all 2738
spec 77 1975 510
spec 2739 1612 2740
spec 2734 5 2741
subst 2664 2667 2593 2731 2742
= 1760 1710
= 483 1
+ 1975 138
+ 1581 375
+ 1581 1
= 2747 2748
spec 2696 17 2697
refl 2746
law 2751
subst 2749 138 1612 2750 2752
+ 1 375
= 483 2754
spec 2718 1 2719
refl 1796
law 2757
subst 2755 1512 1975 2756 2758
subst 2745 2746 2660 2753 2759
refl 1797
law 2761
subst 2744 1796 2660 2760 2762
subst 2659 2661 2593 2743 2763
refl 1869
law 2765
subst 2658 1797 2593 2764 2766
subst 2592 2652 2594 2657 2767
subst 2592 2594 2590 2651 2768
subst 2591 1869 2590 2769 2766
+ 2586 1904
+ 1902 2587
+ 2771 2772
+ 2595 1949
+ 1913 2597
+ 2774 2775
= 2776 1
+ 1904 2772
+ 2586 2778
+ 1949 2775
+ 2595 2780
= 2781 2605
+ 1949 1916
+ 1913 1951
= 2783 2784
* 119 417
* 17 2786
+ 2787 8
+ 2787 1
+ 5 2789
= 2788 2790
all 2791
spec 34 1904 510
spec 2792 1902 2793
spec 2785 2587 2794
refl 2779
law 2796
subst 2782 2778 2589 2795 2797
+ 2774 1
+ 2595 1951
= 2799 2800
spec 2647 1904 2648
spec 2801 2772 2802
subst 2777 2779 2590 2798 2803
+ 2771 2403
+ 2774 2357
= 2806 2799
= 2357 1
+ 2048 2676
* 2809 17
+ 2050 1901
* 2811 104
= 2812 1
* 2048 17
* 2676 17
+ 2814 2815
* 2050 104
* 1901 104
+ 2817 2818
= 2819 1
+ 1902 2815
+ 1913 2818
= 2822 1916
= 2818 1
* 5 138
* 17 375
= 2826 67
refl 2825
law 2828
subst 2827 138 1612 2750 2829
= 2038 2073
spec 1623 119 1624
spec 2831 17 2832
subst 2824 2825 2587 2830 2833
refl 2821
law 2835
subst 2823 2815 2587 2834 2836
+ 1 2818
= 2819 2838
= 2817 1
* 1 361
* 5 373
= 2842 56
refl 2841
law 2844
subst 2843 361 1901 2155 2845
* 2050 1
* 5 1888
= 2847 2848
spec 82 240 1688
spec 2849 17 2850
subst 2840 2841 1902 2846 2851
refl 2816
law 2853
subst 2839 2814 1902 2852 2854
subst 2820 2821 2772 2837 2855
* 2811 1
+ 2847 2038
= 2857 2858
* 17 356
+ 2860 5
* 2861 1
* 2860 1
+ 2863 56
= 2862 2864
all 2865
spec 77 2048 510
spec 2866 2676 2867
spec 2859 17 2868
subst 2813 2816 2772 2856 2869
= 2357 1631
= 362 1
+ 2048 244
+ 2050 361
+ 2050 1
= 2874 2875
refl 2873
law 2877
subst 2876 244 2676 2698 2878
+ 1 361
= 362 2880
refl 2402
law 2882
subst 2881 2072 2048 2078 2883
subst 2872 2873 2809 2879 2884
refl 2403
law 2886
subst 2871 2402 2809 2885 2887
subst 2808 2810 2772 2870 2888
refl 2805
law 2890
subst 2807 2403 2772 2889 2891
+ 1 2357
= 2358 2893
= 2356 1
+ 1936 1903
* 2896 1
+ 1995 1948
* 2898 5
= 2899 1
+ 1982 2233
* 1995 5
+ 2902 2235
= 2903 1
+ 2586 2233
+ 2595 2235
= 2906 2605
refl 2905
law 2908
subst 2907 2233 1904 2270 2909
= 2903 2274
= 2902 1
* 5 1975
* 17 1581
= 2914 1
* 61 356
spec 2101 356 2102
* 56 356
* 66 417
= 2919 1588
refl 2918
law 2921
subst 2920 56 61 2109 2922
= 1 2919
spec 81 356 2114
subst 2924 2918 2913 2925 2922
subst 2915 2918 2916 2923 2926
subst 2915 2916 2586 2917 2927
* 17 443
= 2929 67
refl 1983
law 2931
subst 2930 1512 1975 2756 2932
* 17 1513
= 1998 2934
spec 1623 356 1624
spec 2935 1 2936
subst 2912 1983 2913 2933 2937
subst 2912 2913 2586 2928 2938
refl 2901
law 2940
subst 2911 1982 2586 2939 2941
subst 2904 2905 2771 2910 2942
* 2898 1
+ 1998 2264
= 2944 2945
+ 2641 5
* 2947 1
* 2641 1
+ 2949 56
= 2948 2950
all 2951
spec 77 1936 510
spec 2952 1903 2953
spec 2946 1 2954
subst 2900 2901 2771 2943 2955
= 2356 61
= 476 1
+ 1936 440
+ 1995 367
+ 1995 1
= 2960 2961
refl 2959
law 2963
subst 2962 440 1903 1978 2964
= 476 2311
refl 2400
law 2967
subst 2966 357 1936 2720 2968
subst 2958 2959 2896 2965 2969
refl 2401
law 2971
subst 2957 2400 2896 2970 2972
subst 2895 2897 2771 2956 2973
refl 2404
law 2975
subst 2894 2401 2771 2974 2976
subst 2582 2805 2773 2892 2977
subst 2582 2773 2590 2804 2978
subst 2582 2590 1869 2770 2979
mp 2581 2585 2980
mp 2363 2580 2981
mp 1840 2355 2982
mp 1810 1832 2983
mp 1769 1800 2984
= 1797 1552
imp 2659 1779
spec 102 1797 510
spec 2987 1552 2988
= 1 1426
= 1426 1
+ 2586 1551
+ 2595 376
= 2993 2605
= 376 1
= 376 1710
refl 1551
law 2997
subst 2996 138 1612 2750 2998
subst 2995 2666 2587 2708 2999
refl 2992
law 3001
subst 2994 1551 2587 3000 3002
+ 1 376
= 1426 3004
= 1425 1
= 1425 1710
refl 1550
law 3008
subst 3007 1512 1975 2756 3009
subst 3006 2665 2586 2727 3010
refl 1552
law 3012
subst 3005 1550 2586 3011 3013
subst 2991 2992 2593 3003 3014
subst 2990 1552 2593 3015 3013
subst 2659 2593 1552 3016 2764
mp 2986 2989 3017
mp 1765 2985 3018
mp 1525 1759 3019
mp 1430 1519 3020
intro 3021
intro 3022
intro 3023
intro 3024
intro 3025
gen 3026
gen 3027
gen 3028
gen 3029
gen 3030
gen 3031
gen 3032
gen 3033
gen 3034
mp 501 1421 3035
intro 3036
* 439 1531
* 440 1531
+ 3038 3039
+ 3040 1
* 443 1531
* 444 1531
+ 3042 3043
= 3041 3044
imp 3045 86
all 3046
imp 3047 86
= 218 1531
imp 3049 86
all 3050
imp 3051 86
+ 1431 368
+ 3053 1
* 548 5
+ 1435 3055
= 3054 3056
imp 3057 86
all 3058
imp 3059 86
+ 652 367
+ 3061 1
+ 472 548
= 3062 3063
imp 3064 86
all 3065
imp 3066 86
imp 3060 3067
imp 239 3068
* 419 119
* 3070 5
+ 1454 3071
= 1453 3072
imp 3073 86
all 3074
imp 3075 86
+ 1138 3070
= 1462 3077
imp 3078 86
all 3079
imp 3080 86
imp 3076 3081
imp 239 3082
all 3083
spec 1492 360 1515
spec 3084 241 3085
spec 3069 370 3086
= 218 588
imp 3088 86
all 3089
imp 3090 86
= 218 1176
imp 3092 86
all 3093
imp 3094 86
* 1176 5
= 218 3096
imp 3097 86
all 3098
imp 3099 86
imp 239 3100
imp 3095 3101
spec 270 369 510
spec 3102 17 3103
= 218 360
imp 3105 86
all 3106
imp 3107 86
imp 239 3108
imp 514 3109
spec 270 119 510
spec 3110 104 3111
mp 393 3112 510
mp 397 3113 510
mp 3091 3104 3114
mp 401 3115 510
mp 3052 3087 3116
* 537 240
* 3118 66
+ 3038 3119
+ 3120 1
* 541 240
* 3122 66
+ 3042 3123
= 3121 3124
imp 3125 86
all 3126
imp 3127 86
* 435 119
* 3129 56
* 241 370
+ 3130 3131
* 431 119
* 3133 56
* 360 370
+ 3134 3135
= 3132 3136
+ 3123 1
+ 3119 3043
= 3138 3139
* 652 1554
* 590 273
* 3142 428
+ 3141 3143
+ 3144 1
* 472 1554
* 594 273
* 3147 428
+ 3146 3148
= 3145 3149
imp 3150 86
all 3151
imp 3152 86
+ 3141 5
+ 3154 1
* 548 1554
+ 3146 3156
= 3155 3157
imp 3158 86
all 3159
imp 3160 86
imp 3153 3161
imp 3140 3162
+ 3148 1
+ 3143 5
= 3164 3165
* 356 273
* 3167 240
* 1221 3168
* 641 356
* 3170 369
+ 3169 3171
+ 3172 1
* 1138 3168
* 645 356
* 3175 369
+ 3174 3176
= 3173 3177
imp 3178 86
all 3179
imp 3180 86
+ 3169 5
+ 3182 1
+ 3174 17
= 3183 3184
imp 3185 86
all 3186
imp 3187 86
imp 3181 3188
imp 3166 3189
all 3190
+ 3176 1
= 3192 18
* 417 356
* 3194 273
* 1471 3195
+ 3196 104
+ 3197 1
* 1475 3195
* 698 417
* 3200 588
+ 3199 3201
= 3198 3202
imp 3203 86
all 3204
imp 3205 86
+ 3196 5
+ 3207 1
+ 3199 17
= 3208 3209
imp 3210 86
all 3211
imp 3212 86
imp 3206 3213
imp 3193 3214
all 3215
all 3216
* 419 417
* 3218 356
* 1493 3219
+ 3220 104
+ 3221 1
* 411 3219
+ 3223 119
= 3222 3224
imp 3225 86
all 3226
imp 3227 86
+ 3220 5
+ 3229 1
+ 3223 17
= 3230 3231
imp 3232 86
all 3233
imp 3234 86
imp 3228 3235
imp 272 3236
all 3237
all 3238
all 3239
* 402 273
* 431 417
* 3241 3242
+ 3243 104
+ 3244 1
= 3245 276
imp 3246 86
all 3247
imp 3248 86
+ 3243 5
+ 3250 1
= 3251 250
imp 3252 86
all 3253
imp 3254 86
imp 3249 3255
imp 272 3256
all 3257
all 3258
all 3259
all 3260
* 1512 370
* 1513 370
spec 293 3263 510
spec 3261 3262 3264
spec 3240 3130 3265
spec 3217 3134 3266
spec 3191 3135 3267
spec 3163 3131 3268
* 436 244
+ 3270 3131
* 432 244
+ 3272 3135
= 3271 3273
+ 3130 3272
+ 3134 3270
= 3275 3276
* 537 5
* 3278 361
+ 3123 3279
* 541 5
* 3281 361
+ 3119 3282
= 3280 3283
+ 3282 1
+ 3279 3043
= 3285 3286
imp 3287 3140
imp 3284 3288
* 590 17
* 3290 373
+ 3148 3291
* 594 17
* 3293 373
+ 3143 3294
= 3292 3295
+ 3294 1
+ 3291 5
= 3297 3298
imp 3299 3166
imp 3296 3300
all 3301
+ 3176 17
* 645 104
* 3304 1139
+ 3171 3305
= 3303 3306
+ 3305 1
= 3308 18
+ 3171 5
= 3192 3310
imp 3309 3311
imp 3307 3312
all 3313
all 3314
+ 3201 17
* 694 417
* 3317 588
+ 3318 104
= 3316 3319
+ 3201 1
+ 3318 5
= 3321 3322
imp 272 3323
imp 3320 3324
all 3325
all 3326
all 3327
* 746 419
* 3329 1176
+ 3330 17
= 3331 252
+ 3330 1
= 3333 297
imp 272 3334
imp 3332 3335
all 3336
all 3337
all 3338
all 3339
spec 305 3130 510
spec 3340 3134 3341
spec 3328 3270 3342
spec 3315 3272 3343
spec 3302 3135 3344
spec 3289 3131 3345
= 3280 1
* 419 430
* 119 3348
* 5 3349
* 1 3350
* 419 404
* 119 3352
* 5 3353
* 1 3354
+ 3351 3355
= 1 3283
= 3283 1
+ 3351 3270
* 430 404
* 240 3360
* 17 3361
* 5 3362
+ 3363 3282
+ 3363 1
= 3364 3365
= 3282 1
* 1 3352
* 3368 2676
* 430 410
* 5 3370
* 3371 1901
= 3372 1
* 3352 2676
* 1 3374
* 3370 1901
* 5 3376
= 3377 56
= 3376 1
* 119 404
* 5 3380
* 419 3381
* 240 410
* 17 3383
* 430 3384
= 3385 1
* 419 3380
* 5 3387
* 430 3383
* 17 3389
= 3390 67
= 3389 1
* 119 419
* 3393 404
* 240 430
* 3395 1
* 430 1
* 240 3397
= 3396 3398
* 360 1
* 273 56
= 3400 3401
all 3402
spec 83 119 510
spec 3403 419 3404
spec 3399 404 3405
* 3070 404
* 430 240
* 3408 410
* 1 410
= 3409 3410
* 1 430
= 3397 3412
spec 63 419 510
spec 3413 119 3414
refl 3407
law 3416
subst 3411 3070 3393 3415 3417
= 1 3409
* 3408 1
* 430 2072
= 3420 3421
* 598 1
* 404 56
= 3423 3424
all 3425
spec 83 419 510
spec 3426 119 3427
spec 3422 404 3428
subst 3419 3407 3387 3429 3417
subst 3392 3407 3394 3418 3430
subst 3392 3394 3353 3406 3431
refl 3388
law 3433
subst 3391 3387 3353 3432 3434
* 1591 3380
* 17 3397
= 1702 3437
spec 1623 419 1624
spec 3438 3380 3439
* 439 3380
* 652 3383
* 1 3383
= 3442 3443
spec 3413 5 3414
refl 3441
law 3446
subst 3444 439 1591 3445 3447
= 1 3442
* 652 1
* 430 67
= 3450 3451
spec 3426 5 3427
spec 3452 3380 3453
subst 3449 3441 3382 3454 3447
subst 3386 3441 3436 3448 3455
subst 3386 3436 3388 3440 3456
subst 3386 3388 3354 3435 3457
* 404 2676
* 419 3459
* 410 1901
* 430 3461
= 3462 3397
= 3461 1
* 5 1475
* 17 411
= 3466 67
* 410 1
= 3468 3410
spec 63 404 510
spec 3469 119 3470
refl 3465
law 3472
subst 3467 1475 3380 3471 3473
* 5 404
* 3475 119
* 17 410
* 3477 1
* 17 3468
= 3478 3479
spec 1623 404 1624
spec 3480 119 3481
* 598 119
* 753 240
= 3484 2048
spec 3469 5 3470
refl 3483
law 3487
subst 3485 598 3475 3486 3488
= 1 3484
* 753 1
* 410 67
= 3491 3492
* 702 1
* 408 56
= 3494 3495
all 3496
spec 83 404 510
spec 3497 5 3498
spec 3493 119 3499
subst 3490 3483 3459 3500 3488
subst 3464 3483 3476 3489 3501
subst 3464 3476 3465 3482 3502
subst 3464 3465 3381 3474 3503
refl 3460
law 3505
subst 3463 3459 3381 3504 3506
* 3370 1
* 430 3468
= 3508 3509
spec 3426 404 3427
spec 3510 2676 3511
subst 3379 3460 3382 3507 3512
subst 3379 3382 3354 3458 3513
refl 3375
law 3515
subst 3378 3374 3354 3514 3516
* 3371 1
* 5 3508
= 3518 3519
spec 82 3352 1688
spec 3520 2676 3521
subst 3373 3375 3355 3517 3522
* 3368 244
* 3371 361
= 3525 3518
refl 3524
law 3527
subst 3526 244 2676 2698 3528
= 3282 2841
= 3281 1
* 3352 1
* 3370 5
= 3533 1
* 1 404
* 419 3535
* 5 410
* 430 3537
= 3538 1
* 1678 404
* 5 430
* 3541 1
* 5 3397
= 3542 3543
spec 82 419 1688
spec 3544 404 3545
* 1677 404
* 545 410
= 3548 3410
spec 3413 1 3414
refl 3547
law 3551
subst 3549 1677 1678 3550 3552
= 1 3548
* 545 1
* 430 56
= 3555 3556
spec 3426 1 3427
spec 3557 404 3558
subst 3554 3547 3536 3559 3552
subst 3539 3547 3540 3553 3560
subst 3539 3540 3368 3546 3561
* 404 1
* 419 3563
* 430 649
= 3565 3397
spec 3469 1 3470
refl 3564
law 3568
subst 3566 3563 3535 3567 3569
spec 3510 1 3511
subst 3534 3564 3536 3570 3571
subst 3534 3536 3368 3562 3572
= 3281 61
spec 3469 419 3470
refl 436
law 3576
subst 3574 435 3352 3575 3577
subst 3531 3532 3368 3573 3578
refl 3270
law 3580
subst 3530 436 3368 3579 3581
subst 3367 3524 3369 3529 3582
subst 3367 3369 3355 3523 3583
refl 3359
law 3585
subst 3366 3270 3355 3584 3586
+ 1 3282
= 3283 3588
= 3119 1
* 3349 61
* 3361 1615
= 3592 1
* 5 3348
* 1 3594
* 119 3595
* 17 3360
* 5 3597
* 240 3598
= 3599 1
* 119 3594
* 1 3601
* 240 3597
* 5 3603
= 3604 56
= 3603 1
* 2676 3348
spec 2831 3348 2832
* 244 3348
* 361 3360
* 1 3360
= 3610 3611
refl 3609
law 3613
subst 3612 244 2676 2698 3614
= 1 3610
* 361 1
* 240 67
= 3617 3618
spec 3403 5 3404
spec 3619 3348 3620
subst 3616 3609 3601 3621 3614
subst 3606 3609 3607 3615 3622
subst 3606 3607 3350 3608 3623
refl 3602
law 3625
subst 3605 3601 3350 3624 3626
* 1629 3594
* 5 240
* 3629 1
* 5 2072
= 3630 3631
spec 82 119 1688
spec 3632 3594 3633
* 317 3594
* 241 3597
* 1 3597
= 3636 3637
spec 2696 1 2697
refl 3635
law 3640
subst 3638 317 1629 3639 3641
= 1 3636
* 241 1
* 240 56
= 3644 3645
spec 3403 1 3404
spec 3646 3594 3647
subst 3643 3635 3596 3648 3641
subst 3600 3635 3628 3642 3649
subst 3600 3628 3602 3634 3650
subst 3600 3602 3351 3627 3651
* 3348 61
* 119 3653
* 3360 1615
* 240 3655
= 3656 2072
= 3655 1
* 1 3541
* 419 3659
* 17 404
* 5 3661
* 430 3662
= 3663 1
* 419 3541
* 1 3665
* 430 3661
* 5 3667
= 3668 56
= 3667 1
* 1591 430
spec 3438 430 3439
* 439 430
* 652 404
= 3674 3535
refl 3673
law 3676
subst 3675 439 1591 3445 3677
= 1 3674
spec 3452 430 3453
subst 3679 3673 3665 3680 3677
subst 3670 3673 3671 3678 3681
subst 3670 3671 3594 3672 3682
refl 3666
law 3684
subst 3669 3665 3594 3683 3685
* 1678 3541
spec 3544 3541 3545
* 1677 3541
* 545 3661
* 1 3661
= 3690 3691
refl 3689
law 3693
subst 3692 1677 1678 3550 3694
= 1 3690
spec 3557 3541 3558
subst 3696 3689 3660 3697 3694
subst 3664 3689 3687 3695 3698
subst 3664 3687 3666 3688 3699
subst 3664 3666 3595 3686 3700
* 430 61
* 419 3702
* 404 1615
* 430 3704
= 3705 3397
= 3704 1
* 1 545
* 5 705
= 3709 56
= 3563 3535
spec 63 430 510
spec 3711 5 3712
refl 3708
law 3714
subst 3710 545 3541 3713 3715
* 3412 5
* 3475 1
* 5 3563
= 3718 3719
spec 82 430 1688
spec 3720 5 3721
* 3397 5
* 598 17
= 3724 1710
spec 3711 1 3712
refl 3723
law 3727
subst 3725 3397 3412 3726 3728
= 1 3724
* 649 1
* 410 56
= 3731 3732
all 3733
spec 83 430 510
spec 3734 1 3735
spec 3425 5 3736
subst 3730 3723 3702 3737 3728
subst 3707 3723 3717 3729 3738
subst 3707 3717 3708 3722 3739
subst 3707 3708 3659 3716 3740
refl 3703
law 3742
subst 3706 3702 3659 3741 3743
* 3360 1
* 430 3563
= 3745 3746
spec 3426 430 3427
spec 3747 61 3748
subst 3658 3703 3660 3744 3749
subst 3658 3660 3595 3701 3750
refl 3654
law 3752
subst 3657 3653 3595 3751 3753
* 3361 1
* 240 3745
= 3755 3756
spec 3403 3348 3404
spec 3757 61 3758
subst 3593 3654 3596 3754 3759
subst 3593 3596 3351 3652 3760
* 3349 56
* 3361 66
= 3763 3755
refl 3762
law 3765
subst 3764 56 61 2109 3766
* 1 66
= 3119 3768
= 3118 1
* 3348 119
* 3360 240
= 3772 1
* 119 430
* 419 3774
* 240 404
* 430 3776
= 3777 1
* 3393 430
spec 3399 430 3405
* 3070 430
* 3408 404
= 3782 3535
refl 3781
law 3784
subst 3783 3070 3393 3415 3785
= 1 3782
spec 3422 430 3428
subst 3787 3781 3775 3788 3785
subst 3778 3781 3779 3786 3789
subst 3778 3779 3349 3780 3790
* 419 2436
* 430 405
= 3793 3397
spec 3711 119 3712
refl 3792
law 3796
subst 3794 2436 3774 3795 3797
spec 3747 119 3748
subst 3773 3792 3775 3798 3799
subst 3773 3775 3349 3791 3800
= 3118 2048
spec 3711 419 3712
refl 3133
law 3804
subst 3802 431 3348 3803 3805
subst 3770 3771 3349 3801 3806
refl 3134
law 3808
subst 3769 3133 3349 3807 3809
subst 3590 3762 3591 3767 3810
subst 3590 3591 3351 3761 3811
refl 3276
law 3813
subst 3589 3134 3351 3812 3814
subst 3358 3359 3356 3587 3815
subst 3357 3276 3356 3816 3814
+ 3355 3351
* 240 3370
* 17 3819
* 5 3820
+ 3821 1
+ 1 3821
= 3822 3823
spec 15 3355 510
spec 3824 3351 3825
+ 3355 3272
+ 3821 3279
= 3828 3822
= 3279 1
* 1 3348
* 3831 2676
* 5 3360
* 3833 1901
= 3834 1
* 3348 2676
* 1 3836
* 3360 1901
* 5 3838
= 3839 56
= 3838 1
* 5 3774
* 419 3842
* 17 3776
* 430 3844
= 3845 1
* 5 3775
* 17 3777
= 3848 67
refl 3847
law 3850
subst 3849 3775 3349 3791 3851
* 1591 3774
spec 3438 3774 3439
* 439 3774
* 652 3776
* 1 3776
= 3856 3857
refl 3855
law 3859
subst 3858 439 1591 3445 3860
= 1 3856
spec 3452 3774 3453
subst 3862 3855 3843 3863 3860
subst 3846 3855 3853 3861 3864
subst 3846 3853 3847 3854 3865
subst 3846 3847 3350 3852 3866
* 430 2676
* 419 3868
* 404 1901
* 430 3870
= 3871 3397
= 3870 1
* 5 2436
* 17 405
= 3875 67
refl 3874
law 3877
subst 3876 2436 3774 3795 3878
* 3541 119
* 3661 1
* 17 3563
= 3881 3882
spec 1623 430 1624
spec 3883 119 3884
* 545 119
* 705 240
= 3887 2048
refl 3886
law 3889
subst 3888 545 3541 3713 3890
= 1 3887
* 705 1
* 404 67
= 3893 3894
spec 3734 5 3735
spec 3895 119 3896
subst 3892 3886 3868 3897 3890
subst 3873 3886 3880 3891 3898
subst 3873 3880 3874 3885 3899
subst 3873 3874 3842 3879 3900
refl 3869
law 3902
subst 3872 3868 3842 3901 3903
spec 3747 2676 3748
subst 3841 3869 3843 3904 3905
subst 3841 3843 3350 3867 3906
refl 3837
law 3908
subst 3840 3836 3350 3907 3909
* 3833 1
* 5 3745
= 3911 3912
spec 82 3348 1688
spec 3913 2676 3914
subst 3835 3837 3351 3910 3915
* 3831 244
* 3833 361
= 3918 3911
refl 3917
law 3920
subst 3919 244 2676 2698 3921
= 3279 2841
= 3278 1
* 3348 1
* 3360 5
= 3926 1
* 419 3412
* 430 3475
= 3929 1
* 1678 430
spec 3544 430 3545
* 1677 430
* 545 404
= 3934 3535
refl 3933
law 3936
subst 3935 1677 1678 3550 3937
= 1 3934
spec 3557 430 3558
subst 3939 3933 3928 3940 3937
subst 3930 3933 3931 3938 3941
subst 3930 3931 3831 3932 3942
* 419 3397
* 430 598
= 3945 3397
refl 3944
law 3947
subst 3946 3397 3412 3726 3948
spec 3747 1 3748
subst 3927 3944 3928 3949 3950
subst 3927 3928 3831 3943 3951
= 3278 61
refl 432
law 3954
subst 3953 431 3348 3803 3955
subst 3924 3925 3831 3952 3956
refl 3272
law 3958
subst 3923 432 3831 3957 3959
subst 3830 3917 3832 3922 3960
subst 3830 3832 3351 3916 3961
refl 3827
law 3963
subst 3829 3272 3351 3962 3964
+ 1 3279
= 3280 3966
= 3123 1
* 3353 61
* 3819 1615
= 3970 1
* 5 3352
* 1 3972
* 119 3973
* 17 3370
* 5 3975
* 240 3976
= 3977 1
* 119 3972
* 1 3979
* 240 3975
* 5 3981
= 3982 56
= 3981 1
* 2676 3352
spec 2831 3352 2832
* 244 3352
* 361 3370
* 1 3370
= 3988 3989
refl 3987
law 3991
subst 3990 244 2676 2698 3992
= 1 3988
spec 3619 3352 3620
subst 3994 3987 3979 3995 3992
subst 3984 3987 3985 3993 3996
subst 3984 3985 3354 3986 3997
refl 3980
law 3999
subst 3983 3979 3354 3998 4000
* 1629 3972
spec 3632 3972 3633
* 317 3972
* 241 3975
* 1 3975
= 4005 4006
refl 4004
law 4008
subst 4007 317 1629 3639 4009
= 1 4005
spec 3646 3972 3647
subst 4011 4004 3974 4012 4009
subst 3978 4004 4002 4010 4013
subst 3978 4002 3980 4003 4014
subst 3978 3980 3355 4001 4015
* 3352 61
* 119 4017
* 3370 1615
* 240 4019
= 4020 2072
= 4019 1
* 1 3475
* 419 4023
* 5 3477
* 430 4025
= 4026 1
* 419 3475
* 1 4028
* 430 3477
* 5 4030
= 4031 56
= 4030 1
* 1591 404
spec 3438 404 3439
* 439 404
* 652 410
= 4037 3410
refl 4036
law 4039
subst 4038 439 1591 3445 4040
= 1 4037
spec 3452 404 3453
subst 4042 4036 4028 4043 4040
subst 4033 4036 4034 4041 4044
subst 4033 4034 3972 4035 4045
refl 4029
law 4047
subst 4032 4028 3972 4046 4048
* 1678 3475
spec 3544 3475 3545
* 1677 3475
* 545 3477
* 1 3477
= 4053 4054
refl 4052
law 4056
subst 4055 1677 1678 3550 4057
= 1 4053
spec 3557 3475 3558
subst 4059 4052 4024 4060 4057
subst 4027 4052 4050 4058 4061
subst 4027 4050 4029 4051 4062
subst 4027 4029 3973 4049 4063
* 404 61
* 419 4065
* 410 1615
* 430 4067
= 4068 3397
= 4067 1
* 1 598
* 5 753
= 4072 56
refl 4071
law 4074
subst 4073 598 3475 3486 4075
* 3535 5
* 3537 1
* 5 3468
= 4078 4079
spec 82 404 1688
spec 4080 5 4081
* 3563 5
* 649 17
= 4084 1710
refl 4083
law 4086
subst 4085 3563 3535 3567 4087
= 1 4084
spec 3497 1 3498
spec 3733 5 4090
subst 4089 4083 4065 4091 4087
subst 4070 4083 4077 4088 4092
subst 4070 4077 4071 4082 4093
subst 4070 4071 4023 4076 4094
refl 4066
law 4096
subst 4069 4065 4023 4095 4097
spec 3510 61 3511
subst 4022 4066 4024 4098 4099
subst 4022 4024 3973 4064 4100
refl 4018
law 4102
subst 4021 4017 3973 4101 4103
* 3819 1
* 240 3508
= 4105 4106
spec 3403 3352 3404
spec 4107 61 4108
subst 3971 4018 3974 4104 4109
subst 3971 3974 3355 4016 4110
* 3353 56
* 3819 66
= 4113 4105
refl 4112
law 4115
subst 4114 56 61 2109 4116
= 3123 3768
= 3122 1
* 3352 119
* 3370 240
= 4121 1
* 419 1475
* 430 411
= 4124 3397
refl 4123
law 4126
subst 4125 1475 3380 3471 4127
spec 3510 119 3511
subst 4122 4123 3387 4128 4129
subst 4122 3387 3353 3432 4130
= 3122 2048
refl 3129
law 4133
subst 4132 435 3352 3575 4134
subst 4119 4120 3353 4131 4135
refl 3130
law 4137
subst 4118 3129 3353 4136 4138
subst 3968 4112 3969 4117 4139
subst 3968 3969 3355 4111 4140
refl 3275
law 4142
subst 3967 3130 3355 4141 4143
subst 3347 3827 3818 3965 4144
subst 3347 3818 3356 3826 4145
subst 3347 3356 3276 3817 4146
mp 3277 3346 4147
* 429 244
+ 4149 3131
* 434 244
+ 4151 3135
= 4150 4152
+ 3270 4151
+ 3272 4149
= 4154 4155
* 540 361
+ 3282 4157
* 536 361
+ 3279 4159
= 4158 4160
+ 4159 1
+ 4157 3043
= 4162 4163
imp 4164 3287
imp 4161 4165
* 593 373
+ 3294 4167
* 589 373
+ 3291 4169
= 4168 4170
+ 4169 1
+ 4167 5
= 4172 4173
imp 4174 3299
imp 4171 4175
all 4176
+ 3305 17
* 641 104
* 4179 1139
* 419 1176
* 4181 1139
+ 4180 4182
= 4178 4183
+ 4182 1
= 4185 18
+ 4180 5
= 3308 4187
imp 4186 4188
imp 4184 4189
all 4190
all 4191
* 698 119
* 4193 1167
+ 4194 17
* 694 119
* 4196 1167
+ 4197 104
= 4195 4198
+ 4194 1
+ 4197 5
= 4200 4201
imp 272 4202
imp 4199 4203
all 4204
all 4205
all 4206
* 746 240
* 4208 2453
+ 4209 17
= 4210 252
+ 4209 1
= 4212 297
imp 272 4213
imp 4211 4214
all 4215
all 4216
all 4217
all 4218
spec 305 3270 510
spec 4219 3272 4220
spec 4207 4149 4221
spec 4192 4151 4222
spec 4177 3135 4223
spec 4166 3131 4224
+ 4149 3272
+ 4151 3270
= 4226 4227
+ 4157 3282
= 4162 4229
+ 1 4159
= 4158 4231
imp 4230 4232
+ 5 4167
+ 1 4169
= 4234 4235
imp 4174 4236
all 4237
+ 1 4182
= 307 4239
imp 4186 4240
all 4241
all 4242
spec 313 4149 510
spec 4243 4151 4244
spec 4238 3270 4245
spec 4233 3272 4246
+ 536 3278
+ 540 3281
= 4248 4249
* 536 1
* 3278 1
+ 4251 4252
* 540 1
* 3281 1
+ 4254 4255
= 4253 4256
imp 4250 4257
+ 589 5
+ 593 3293
= 4259 4260
* 589 1
+ 4262 56
* 593 1
* 3293 1
+ 4264 4265
= 4263 4266
imp 4261 4267
all 4268
+ 4181 5
* 417 1176
+ 4271 17
= 4270 4272
* 4181 1
+ 4274 56
* 4271 1
+ 4276 67
= 4275 4277
imp 4273 4278
all 4279
all 4280
* 430 3167
+ 4282 5
= 4283 315
* 4282 1
+ 4285 56
= 4286 320
imp 4284 4287
all 4288
all 4289
all 4290
spec 326 429 510
spec 4291 434 4292
spec 4281 436 4293
spec 4269 432 4294
spec 4258 244 4295
mp 438 4296 510
mp 4228 4247 4297
mp 4156 4225 4298
+ 4159 3039
= 4300 1
* 17 2205
* 5 4302
* 17 2625
* 5 4304
+ 4303 4305
= 1 4163
= 4163 1
+ 4303 3135
* 240 273
* 119 4310
* 104 4311
* 17 4312
+ 4313 3043
+ 4313 1
= 4314 4315
= 3043 1
* 2050 2177
* 2860 2205
= 4319 1
* 273 2177
* 5 4321
* 356 2205
* 17 4323
= 4324 67
= 4323 1
* 273 1592
* 17 4327
* 356 2204
* 104 4329
= 4330 319
= 4329 1
* 104 578
* 119 1179
= 4334 317
spec 1976 119 1977
refl 4333
law 4337
subst 4335 578 2624 4336 4338
* 1912 119
* 119 1512
= 2286 4341
all 3646
spec 83 104 510
spec 4343 273 4344
spec 4342 119 4345
* 373 119
* 1139 240
= 4348 2048
spec 1976 104 1977
refl 4347
law 4351
subst 4349 373 1912 4350 4352
= 1 4348
* 1139 1
* 356 317
= 4355 4356
* 443 1
* 417 56
= 4358 4359
all 4360
spec 83 273 510
spec 4361 104 4362
spec 4357 119 4363
subst 4354 4347 4327 4364 4352
subst 4332 4347 4340 4353 4365
subst 4332 4340 4333 4346 4366
subst 4332 4333 2625 4339 4367
refl 4328
law 4369
subst 4331 4327 2625 4368 4370
* 1903 1592
spec 2266 1592 2267
* 440 1592
* 367 2204
* 1 2204
= 4375 4376
refl 4374
law 4378
subst 4377 440 1903 1978 4379
= 1 4375
* 367 1
* 356 319
= 4382 4383
spec 4361 17 4362
spec 4384 1592 4385
subst 4381 4374 4321 4386 4379
subst 4326 4374 4372 4380 4387
subst 4326 4372 4328 4373 4388
subst 4326 4328 4304 4371 4389
refl 4322
law 4391
subst 4325 4321 4304 4390 4392
* 17 1512
= 2863 4394
spec 1623 273 1624
spec 4395 2177 4396
subst 4320 4322 4305 4393 4397
* 2050 370
* 2860 1531
= 4400 2863
= 1531 1
* 2204 104
= 4403 1
* 119 2596
= 4405 1
* 1583 119
spec 1663 119 1664
* 369 240
= 4409 2048
refl 1628
law 4411
subst 4410 428 1583 1717 4412
= 1 4409
* 369 1
* 119 319
= 4415 4416
spec 4343 17 4344
spec 4417 119 4418
subst 4414 1628 1613 4419 4412
subst 4406 1628 4407 4413 4420
subst 4406 4407 2177 4408 4421
* 119 375
= 4423 317
refl 1653
law 4425
subst 4424 138 1612 2750 4426
* 2204 1
* 119 2072
= 4428 4429
spec 4343 119 4344
spec 4430 17 4431
subst 4404 1653 1613 4427 4432
subst 4404 1613 2177 4422 4433
= 1531 1631
spec 2696 104 2697
refl 370
law 4437
subst 4435 369 1592 4436 4438
subst 4402 1600 2177 4434 4439
refl 4399
law 4441
subst 4401 370 2177 4440 4442
* 1 1531
= 3043 4444
spec 1976 5 1977
refl 3135
law 4447
subst 4445 360 2050 4446 4448
subst 4317 4399 4318 4443 4449
subst 4317 4318 4305 4398 4450
refl 4309
law 4452
subst 4316 3135 4305 4451 4453
+ 1 3043
= 4163 4455
= 4157 1
* 2597 2676
* 2625 1901
= 4459 1
* 5 2205
* 17 4461
* 17 4311
* 104 4463
= 4464 1
* 1615 2205
spec 1619 2205 1625
* 66 2205
* 428 4311
* 1 4311
= 4469 4470
refl 4468
law 4472
subst 4471 66 1615 1634 4473
= 1 4469
spec 1641 2205 1647
subst 4475 4468 4462 4476 4473
subst 4465 4468 4466 4474 4477
subst 4465 4466 4303 4467 4478
* 2596 2676
* 17 4480
* 2624 1901
* 104 4482
= 4483 319
= 4482 1
* 5 2204
* 104 4486
* 17 4310
* 119 4488
= 4489 1
* 1610 2204
spec 1962 2204 1963
* 140 2204
* 138 4310
* 1 4310
= 4494 4495
refl 4493
law 4497
subst 4496 140 1610 1657 4498
= 1 4494
* 138 1
* 119 67
= 4501 4502
spec 4343 5 4344
spec 4503 2204 4504
subst 4500 4493 4487 4505 4498
subst 4490 4493 4491 4499 4506
subst 4490 4491 4461 4492 4507
* 240 2676
* 104 4509
* 273 1901
* 119 4511
= 4512 317
= 4511 1
* 5 588
* 17 1176
= 4516 67
spec 2076 119 2077
refl 4515
law 4519
subst 4517 588 2204 4518 4520
* 3629 119
= 2233 2258
spec 1623 240 1624
spec 4523 119 4524
* 241 119
* 440 240
= 4527 2048
spec 2076 5 2077
refl 4526
law 4530
subst 4528 241 3629 4529 4531
= 1 4527
* 440 1
* 273 67
= 4534 4535
* 357 1
* 356 56
= 4537 4538
all 4539
spec 83 240 510
spec 4540 5 4541
spec 4536 119 4542
subst 4533 4526 4509 4543 4531
subst 4514 4526 4522 4532 4544
subst 4514 4522 4515 4525 4545
subst 4514 4515 4486 4521 4546
refl 4510
law 4548
subst 4513 4509 4486 4547 4549
* 2624 1
* 119 1888
= 4551 4552
spec 4343 240 4344
spec 4553 2676 4554
subst 4485 4510 4487 4550 4555
subst 4485 4487 4461 4508 4556
refl 4481
law 4558
subst 4484 4480 4461 4557 4559
* 2625 1
* 104 4551
= 4561 4562
spec 1645 2596 1646
spec 4563 2676 4564
subst 4460 4481 4462 4560 4565
subst 4460 4462 4303 4479 4566
* 2597 244
* 2625 361
= 4569 4561
refl 4568
law 4571
subst 4570 244 2676 2698 4572
= 4157 2841
= 540 1
* 240 1583
= 4327 1
= 4333 319
spec 2076 104 2077
refl 2826
law 4580
subst 4578 375 2596 4579 4581
spec 2084 104 2085
* 361 104
= 4347 1629
refl 4584
law 4586
subst 4585 361 1901 2155 4587
= 1 4347
* 373 1
* 273 319
= 4590 4591
spec 4540 17 4541
spec 4592 104 4593
subst 4589 4584 4576 4594 4587
subst 4577 4584 2818 4588 4595
subst 4577 2818 2826 4583 4596
subst 4577 2826 2597 4582 4597
= 540 1888
refl 434
law 4600
subst 4599 428 1583 1717 4601
subst 4575 4576 2597 4598 4602
refl 4151
law 4604
subst 4574 434 2597 4603 4605
subst 4457 4568 4458 4573 4606
subst 4457 4458 4303 4567 4607
refl 4152
law 4609
subst 4456 4151 4303 4608 4610
subst 4308 4309 4306 4454 4611
subst 4307 4152 4306 4612 4610
+ 4305 4303
* 240 356
* 119 4615
* 104 4616
* 17 4617
+ 4618 1
+ 1 4618
= 4619 4620
spec 15 4305 510
spec 4621 4303 4622
+ 4305 3131
+ 4618 3039
= 4625 4619
= 3039 1
* 3629 2177
* 1903 2205
= 4629 1
* 240 2177
* 5 4631
* 273 2205
* 17 4633
= 4634 67
= 4633 1
* 240 1592
* 17 4637
* 273 2204
* 104 4639
= 4640 319
= 4639 1
* 104 588
* 119 1176
= 4644 317
refl 4643
law 4646
subst 4645 588 2204 4518 4647
* 2596 119
spec 4553 119 4554
* 375 119
* 578 240
= 4652 2048
refl 4651
law 4654
subst 4653 375 2596 4579 4655
= 1 4652
* 578 1
* 273 317
= 4658 4659
spec 4540 104 4541
spec 4660 119 4661
subst 4657 4651 4637 4662 4655
subst 4642 4651 4649 4656 4663
subst 4642 4649 4643 4650 4664
subst 4642 4643 2205 4648 4665
refl 4638
law 4667
subst 4641 4637 2205 4666 4668
* 1901 1592
spec 2084 1592 2085
* 361 1592
* 373 2204
= 4673 4376
refl 4672
law 4675
subst 4674 361 1901 2155 4676
= 1 4673
spec 4592 1592 4593
subst 4678 4672 4631 4679 4676
subst 4636 4672 4670 4677 4680
subst 4636 4670 4638 4671 4681
subst 4636 4638 4302 4669 4682
refl 4632
law 4684
subst 4635 4631 4302 4683 4685
spec 4523 2177 4524
subst 4630 4632 4303 4686 4687
* 3629 370
* 1903 1531
= 4690 2233
refl 4689
law 4692
subst 4691 370 2177 4440 4693
= 3039 4444
refl 3131
law 4696
subst 4695 241 3629 4529 4697
subst 4627 4689 4628 4694 4698
subst 4627 4628 4303 4688 4699
refl 4624
law 4701
subst 4626 3131 4303 4700 4702
+ 1 3039
= 4300 4704
= 4159 1
* 17 1912
* 4707 2676
* 104 2283
* 4709 1901
= 4710 1
* 5 2625
* 17 4712
* 17 4616
* 104 4714
= 4715 1
* 1615 2625
spec 1619 2625 1625
* 66 2625
* 428 4616
* 1 4616
= 4720 4721
refl 4719
law 4723
subst 4722 66 1615 1634 4724
= 1 4720
spec 1641 2625 1647
subst 4726 4719 4713 4727 4724
subst 4716 4719 4717 4725 4728
subst 4716 4717 4305 4718 4729
* 1912 2676
* 17 4731
* 2283 1901
* 104 4733
= 4734 319
= 4733 1
* 5 2624
* 104 4737
* 17 4615
* 119 4739
= 4740 1
* 1610 2624
spec 1962 2624 1963
* 140 2624
* 138 4615
* 1 4615
= 4745 4746
refl 4744
law 4748
subst 4747 140 1610 1657 4749
= 1 4745
spec 4503 2624 4504
subst 4751 4744 4738 4752 4749
subst 4741 4744 4742 4750 4753
subst 4741 4742 4712 4743 4754
* 273 2676
* 104 4756
* 356 1901
* 119 4758
= 4759 317
= 4758 1
* 5 578
* 17 1179
= 4763 67
refl 4762
law 4765
subst 4764 578 2624 4336 4766
* 2050 119
spec 4395 119 4396
* 360 119
* 444 240
= 4771 2048
refl 4770
law 4773
subst 4772 360 2050 4446 4774
= 1 4771
* 444 1
* 356 67
= 4777 4778
spec 4361 5 4362
spec 4779 119 4780
subst 4776 4770 4756 4781 4774
subst 4761 4770 4768 4775 4782
subst 4761 4768 4762 4769 4783
subst 4761 4762 4737 4767 4784
refl 4757
law 4786
subst 4760 4756 4737 4785 4787
spec 4342 2676 4345
subst 4736 4757 4738 4788 4789
subst 4736 4738 4712 4755 4790
refl 4732
law 4792
subst 4735 4731 4712 4791 4793
* 4709 1
* 104 2286
= 4795 4796
spec 1645 1912 1646
spec 4797 2676 4798
subst 4711 4732 4713 4794 4799
subst 4711 4713 4305 4730 4800
* 4707 244
* 4709 361
= 4803 4795
refl 4802
law 4805
subst 4804 244 2676 2698 4806
= 4159 2841
= 536 1
* 273 1583
* 356 1592
= 4811 1
* 17 373
* 104 1139
= 4814 319
refl 4813
law 4816
subst 4815 373 1912 4350 4817
* 1903 104
spec 2266 104 2267
* 440 104
* 367 119
= 4822 1629
refl 4821
law 4824
subst 4823 440 1903 1978 4825
= 1 4822
spec 4384 104 4385
subst 4827 4821 4810 4828 4825
subst 4812 4821 4819 4826 4829
subst 4812 4819 4813 4820 4830
subst 4812 4813 4707 4818 4831
= 536 1512
refl 429
law 4834
subst 4833 428 1583 1717 4835
subst 4809 4810 4707 4832 4836
refl 4149
law 4838
subst 4808 429 4707 4837 4839
subst 4706 4802 4708 4807 4840
subst 4706 4708 4305 4801 4841
refl 4150
law 4843
subst 4705 4149 4305 4842 4844
subst 4301 4624 4614 4703 4845
subst 4301 4614 4306 4623 4846
subst 4301 4306 4152 4613 4847
mp 4153 4299 4848
mp 3274 4148 4849
mp 3137 3269 4850
* 532 119
* 4852 66
+ 4853 3119
+ 4854 1
* 528 119
* 4856 66
+ 4857 3123
= 4855 4858
imp 4859 86
all 4860
imp 4861 86
* 424 104
* 4863 56
+ 4864 3262
* 420 104
* 4866 56
+ 4867 3263
= 4865 4868
+ 4853 1
+ 4857 3038
= 4870 4871
* 584 240
* 4873 428
+ 4874 3143
+ 4875 1
* 580 240
* 4877 428
+ 4878 3148
= 4876 4879
imp 4880 86
all 4881
imp 4882 86
+ 5 3148
= 3145 4884
imp 4885 86
all 4886
imp 4887 86
imp 4883 4888
imp 4872 4889
+ 4874 1
+ 4878 5
= 4891 4892
* 636 273
* 4894 369
+ 4895 3171
+ 4896 1
* 632 273
* 4898 369
+ 4899 3176
= 4897 4900
imp 4901 86
all 4902
imp 4903 86
+ 17 3171
+ 4905 1
+ 5 3176
= 4906 4907
imp 4908 86
all 4909
imp 4910 86
imp 4904 4911
imp 4893 4912
all 4913
+ 4895 1
= 4915 18
* 689 356
* 4917 588
+ 4918 3318
+ 4919 1
+ 104 3201
= 4920 4921
imp 4922 86
all 4923
imp 4924 86
+ 17 3318
+ 4926 1
+ 5 3201
= 4927 4928
imp 4929 86
all 4930
imp 4931 86
imp 4925 4932
imp 4916 4933
all 4934
all 4935
* 743 419
* 4937 1176
+ 119 4938
+ 4939 1
+ 104 3330
= 4940 4941
imp 4942 86
all 4943
imp 4944 86
+ 17 4938
+ 4946 1
+ 5 3330
= 4947 4948
imp 4949 86
all 4950
imp 4951 86
imp 4945 4952
imp 272 4953
all 4954
all 4955
all 4956
* 793 430
* 4958 3167
+ 104 4959
= 329 4960
imp 4961 86
all 4962
imp 4963 86
+ 5 4959
= 336 4965
imp 4966 86
all 4967
imp 4968 86
imp 4964 4969
imp 272 4970
all 4971
all 4972
all 4973
all 4974
spec 348 3130 510
spec 4975 3134 4976
spec 4957 4864 4977
spec 4936 4867 4978
spec 4914 3263 4979
spec 4890 3262 4980
* 425 319
+ 4982 3262
* 421 319
+ 4984 3263
= 4983 4985
+ 4864 4984
+ 4867 4982
= 4987 4988
* 529 244
+ 4853 4990
* 533 244
+ 4857 4992
= 4991 4993
+ 4992 1
+ 4990 3038
= 4995 4996
imp 4997 4872
imp 4994 4998
* 580 104
* 5000 361
+ 4874 5001
* 584 104
* 5003 361
+ 4878 5004
= 5002 5005
+ 5004 1
+ 5001 5
= 5007 5008
imp 5009 4893
imp 5006 5010
all 5011
+ 4895 17
* 636 119
* 5014 373
+ 4899 5015
= 5013 5016
+ 5015 1
= 5018 18
+ 4899 5
= 4915 5020
imp 5019 5021
imp 5017 5022
all 5023
all 5024
+ 4918 17
* 685 356
* 5027 588
+ 5028 104
= 5026 5029
+ 4918 1
+ 5028 5
= 5031 5032
imp 272 5033
imp 5030 5034
all 5035
all 5036
all 5037
* 738 417
* 5039 1176
+ 5040 17
= 5041 252
+ 5040 1
= 5043 297
imp 272 5044
imp 5042 5045
all 5046
all 5047
all 5048
all 5049
spec 305 4864 510
spec 5050 4867 5051
spec 5038 4982 5052
spec 5025 4984 5053
spec 5012 3263 5054
spec 4999 3262 5055
= 4991 1
* 419 410
* 104 5058
* 5 5059
* 1 5060
* 419 408
* 104 5062
* 5 5063
* 1 5064
+ 5061 5065
= 1 4993
= 4993 1
+ 5061 4982
* 430 408
* 119 5070
* 17 5071
* 5 5072
+ 5073 4992
+ 5073 1
= 5074 5075
= 4992 1
* 5 5062
* 5078 1631
* 430 402
* 17 5080
* 5081 2676
= 5082 1
* 1 5063
* 5 5084
* 119 5080
* 5 5086
* 17 5087
= 5088 1
* 61 5063
spec 2101 5063 2102
* 56 5063
* 66 5086
* 1 5086
= 5093 5094
refl 5092
law 5096
subst 5095 56 61 2109 5097
= 1 5093
spec 81 5063 2114
subst 5099 5092 5085 5100 5097
subst 5089 5092 5090 5098 5101
subst 5089 5090 5065 5091 5102
* 5062 1631
* 5 5104
* 5080 2676
* 17 5106
= 5107 67
= 5106 1
* 104 408
* 1 5110
* 419 5111
* 119 402
* 5 5113
* 430 5114
= 5115 1
* 419 5110
* 1 5117
* 430 5113
* 5 5119
= 5120 56
= 5119 1
* 2641 408
* 3774 1
* 119 3397
= 5124 5125
spec 4343 419 4344
spec 5126 408 5127
* 1142 408
* 2436 402
* 1 402
= 5130 5131
spec 3413 104 3414
refl 5129
law 5134
subst 5132 1142 2641 5133 5135
= 1 5130
* 2436 1
* 430 317
= 5138 5139
spec 3426 104 3427
spec 5140 408 5141
subst 5137 5129 5117 5142 5135
subst 5122 5129 5123 5136 5143
subst 5122 5123 5063 5128 5144
refl 5118
law 5146
subst 5121 5117 5063 5145 5147
* 1678 5110
spec 3544 5110 3545
* 1677 5110
* 545 5113
* 1 5113
= 5152 5153
refl 5151
law 5155
subst 5154 1677 1678 3550 5156
= 1 5152
spec 3557 5110 3558
subst 5158 5151 5112 5159 5156
subst 5116 5151 5149 5157 5160
subst 5116 5149 5118 5150 5161
subst 5116 5118 5084 5148 5162
* 408 1631
* 419 5164
* 402 2676
* 430 5166
= 5167 3397
= 5166 1
* 1 1283
* 5 403
= 5171 56
* 402 1
= 5173 5131
spec 63 408 510
spec 5174 104 5175
refl 5170
law 5177
subst 5172 1283 5110 5176 5178
* 1 408
* 5180 104
* 5 402
* 5182 1
* 5 5173
= 5183 5184
spec 82 408 1688
spec 5185 104 5186
* 408 1
* 5188 104
* 750 119
= 5190 1629
spec 5174 1 5175
refl 5189
law 5193
subst 5191 5188 5180 5192 5194
= 1 5190
* 750 1
* 402 56
= 5197 5198
* 797 1
* 515 56
= 5200 5201
all 5202
spec 83 408 510
spec 5203 1 5204
spec 5199 104 5205
subst 5196 5189 5164 5206 5194
subst 5169 5189 5181 5195 5207
subst 5169 5181 5170 5187 5208
subst 5169 5170 5111 5179 5209
refl 5165
law 5211
subst 5168 5164 5111 5210 5212
* 5080 1
* 430 5173
= 5214 5215
spec 3426 408 3427
spec 5216 1631 5217
subst 5109 5165 5112 5213 5218
subst 5109 5112 5084 5163 5219
refl 5105
law 5221
subst 5108 5104 5084 5220 5222
* 5081 1
* 17 5214
= 5224 5225
spec 1623 5062 1624
spec 5226 1631 5227
subst 5083 5105 5085 5223 5228
subst 5083 5085 5065 5103 5229
* 5078 319
* 5081 244
= 5232 5224
spec 1655 1 1656
refl 5231
law 5235
subst 5233 319 1631 5234 5236
* 1 244
= 4992 5238
= 533 1
* 5062 5
* 5080 17
= 5242 1
* 5 408
* 419 5244
* 17 402
* 430 5246
= 5247 1
* 1591 408
spec 3438 408 3439
* 439 408
* 652 402
= 5252 5131
refl 5251
law 5254
subst 5253 439 1591 3445 5255
= 1 5252
spec 3452 408 3453
subst 5257 5251 5245 5258 5255
subst 5248 5251 5249 5256 5259
subst 5248 5249 5078 5250 5260
* 419 702
* 430 1248
= 5263 3397
spec 5174 5 5175
refl 5262
law 5266
subst 5264 702 5244 5265 5267
spec 5216 5 5217
subst 5243 5262 5245 5268 5269
subst 5243 5245 5078 5261 5270
= 533 1710
spec 5174 419 5175
refl 425
law 5274
subst 5272 424 5062 5273 5275
subst 5240 5241 5078 5271 5276
refl 4982
law 5278
subst 5239 425 5078 5277 5279
subst 5077 5231 5079 5237 5280
subst 5077 5079 5065 5230 5281
refl 5069
law 5283
subst 5076 4982 5065 5282 5284
+ 1 4992
= 4993 5286
= 4857 1
* 5059 61
* 5071 1615
= 5290 1
* 5 5058
* 1 5292
* 104 5293
* 17 5070
* 5 5295
* 119 5296
= 5297 1
* 104 5292
* 1 5299
* 119 5295
* 5 5301
= 5302 56
= 5301 1
* 1610 5058
spec 1962 5058 1963
* 140 5058
* 138 5070
* 1 5070
= 5308 5309
refl 5307
law 5311
subst 5310 140 1610 1657 5312
= 1 5308
spec 4503 5058 4504
subst 5314 5307 5299 5315 5312
subst 5304 5307 5305 5313 5316
subst 5304 5305 5060 5306 5317
refl 5300
law 5319
subst 5303 5299 5060 5318 5320
* 1631 5292
* 2676 1
* 5 317
= 5323 5324
spec 82 104 1688
spec 5325 5292 5326
* 319 5292
* 244 5295
* 1 5295
= 5329 5330
refl 5328
law 5332
subst 5331 319 1631 5234 5333
= 1 5329
spec 4343 1 4344
spec 1644 5292 5336
subst 5335 5328 5294 5337 5333
subst 5298 5328 5322 5334 5338
subst 5298 5322 5300 5327 5339
subst 5298 5300 5061 5321 5340
* 5058 61
* 104 5342
* 5070 1615
* 119 5344
= 5345 317
= 5344 1
* 1 3537
* 419 5348
* 17 408
* 5 5350
* 430 5351
= 5352 1
* 419 3537
* 1 5354
* 430 5350
* 5 5356
= 5357 56
= 5356 1
* 1591 410
spec 3438 410 3439
* 439 410
* 652 408
= 5363 5180
refl 5362
law 5365
subst 5364 439 1591 3445 5366
= 1 5363
spec 3452 410 3453
subst 5368 5362 5354 5369 5366
subst 5359 5362 5360 5367 5370
subst 5359 5360 5292 5361 5371
refl 5355
law 5373
subst 5358 5354 5292 5372 5374
* 1678 3537
spec 3544 3537 3545
* 1677 3537
* 545 5350
* 1 5350
= 5379 5380
refl 5378
law 5382
subst 5381 1677 1678 3550 5383
= 1 5379
spec 3557 3537 3558
subst 5385 5378 5349 5386 5383
subst 5353 5378 5376 5384 5387
subst 5353 5376 5355 5377 5388
subst 5353 5355 5293 5375 5389
* 410 61
* 419 5391
* 408 1615
* 430 5393
= 5394 3397
= 5393 1
* 1 649
* 5 800
= 5398 56
= 5188 5180
spec 63 410 510
spec 5400 5 5401
refl 5397
law 5403
subst 5399 649 3537 5402 5404
* 3410 5
* 5244 1
* 5 5188
= 5407 5408
spec 82 410 1688
spec 5409 5 5410
* 3468 5
* 702 17
= 5413 1710
spec 5400 1 5401
refl 5412
law 5416
subst 5414 3468 3410 5415 5417
= 1 5413
all 5199
spec 83 410 510
spec 5420 1 5421
spec 3496 5 5422
subst 5419 5412 5391 5423 5417
subst 5396 5412 5406 5418 5424
subst 5396 5406 5397 5411 5425
subst 5396 5397 5348 5405 5426
refl 5392
law 5428
subst 5395 5391 5348 5427 5429
* 5070 1
* 430 5188
= 5431 5432
spec 3426 410 3427
spec 5433 61 5434
subst 5347 5392 5349 5430 5435
subst 5347 5349 5293 5390 5436
refl 5343
law 5438
subst 5346 5342 5293 5437 5439
* 5071 1
* 119 5431
= 5441 5442
spec 4343 5058 4344
spec 5443 61 5444
subst 5291 5343 5294 5440 5445
subst 5291 5294 5061 5341 5446
* 5059 56
* 5071 66
= 5449 5441
refl 5448
law 5451
subst 5450 56 61 2109 5452
= 4857 3768
= 4856 1
* 5058 104
* 5070 119
= 5457 1
* 104 410
* 419 5459
* 119 408
* 430 5461
= 5462 1
* 2641 410
spec 5126 410 5127
* 1142 410
* 2436 408
= 5467 5180
refl 5466
law 5469
subst 5468 1142 2641 5133 5470
= 1 5467
spec 5140 410 5141
subst 5472 5466 5460 5473 5470
subst 5463 5466 5464 5471 5474
subst 5463 5464 5059 5465 5475
* 419 1251
* 430 409
= 5478 3397
spec 5400 104 5401
refl 5477
law 5481
subst 5479 1251 5459 5480 5482
spec 5433 104 5434
subst 5458 5477 5460 5483 5484
subst 5458 5460 5059 5476 5485
= 4856 1629
spec 5400 419 5401
refl 4866
law 5489
subst 5487 420 5058 5488 5490
subst 5455 5456 5059 5486 5491
refl 4867
law 5493
subst 5454 4866 5059 5492 5494
subst 5288 5448 5289 5453 5495
subst 5288 5289 5061 5447 5496
refl 4988
law 5498
subst 5287 4867 5061 5497 5499
subst 5068 5069 5066 5285 5500
subst 5067 4988 5066 5501 5499
+ 5065 5061
* 17 5086
* 5 5504
+ 5505 1
+ 1 5505
= 5506 5507
spec 15 5065 510
spec 5508 5061 5509
+ 5065 4984
+ 5505 4990
= 5512 5506
= 4990 1
* 5292 1631
* 5295 2676
= 5516 1
* 1 5059
* 5 5518
* 5 5071
* 17 5520
= 5521 1
* 61 5059
spec 2101 5059 2102
* 56 5059
* 66 5071
* 1 5071
= 5526 5527
refl 5525
law 5529
subst 5528 56 61 2109 5530
= 1 5526
spec 81 5059 2114
subst 5532 5525 5519 5533 5530
subst 5522 5525 5523 5531 5534
subst 5522 5523 5061 5524 5535
* 5058 1631
* 5 5537
* 5070 2676
* 17 5539
= 5540 67
= 5539 1
* 1 5459
* 419 5543
* 5 5461
* 430 5545
= 5546 1
* 1 5460
* 5 5462
= 5549 56
refl 5548
law 5551
subst 5550 5460 5059 5476 5552
* 1678 5459
spec 3544 5459 3545
* 1677 5459
* 545 5461
* 1 5461
= 5557 5558
refl 5556
law 5560
subst 5559 1677 1678 3550 5561
= 1 5557
spec 3557 5459 3558
subst 5563 5556 5544 5564 5561
subst 5547 5556 5554 5562 5565
subst 5547 5554 5548 5555 5566
subst 5547 5548 5518 5553 5567
* 410 1631
* 419 5569
* 408 2676
* 430 5571
= 5572 3397
= 5571 1
* 1 1251
* 5 409
= 5576 56
refl 5575
law 5578
subst 5577 1251 5459 5480 5579
* 3410 104
spec 5409 104 5410
* 3468 104
* 702 119
= 5584 1629
refl 5583
law 5586
subst 5585 3468 3410 5415 5587
= 1 5584
spec 3496 104 5422
subst 5589 5583 5569 5590 5587
subst 5574 5583 5581 5588 5591
subst 5574 5581 5575 5582 5592
subst 5574 5575 5543 5580 5593
refl 5570
law 5595
subst 5573 5569 5543 5594 5596
spec 5433 1631 5434
subst 5542 5570 5544 5597 5598
subst 5542 5544 5518 5568 5599
refl 5538
law 5601
subst 5541 5537 5518 5600 5602
* 5295 1
* 17 5431
= 5604 5605
spec 1623 5058 1624
spec 5606 1631 5607
subst 5517 5538 5519 5603 5608
subst 5517 5519 5061 5536 5609
* 5292 319
* 5295 244
= 5612 5604
refl 5611
law 5614
subst 5613 319 1631 5234 5615
= 4990 5238
= 529 1
* 5058 5
* 5070 17
= 5620 1
* 419 649
* 430 800
= 5623 3397
refl 5622
law 5625
subst 5624 649 3537 5402 5626
spec 5433 5 5434
subst 5621 5622 5354 5627 5628
subst 5621 5354 5292 5372 5629
= 529 1710
refl 421
law 5632
subst 5631 420 5058 5488 5633
subst 5618 5619 5292 5630 5634
refl 4984
law 5636
subst 5617 421 5292 5635 5637
subst 5514 5611 5515 5616 5638
subst 5514 5515 5061 5610 5639
refl 5511
law 5641
subst 5513 4984 5061 5640 5642
+ 1 4990
= 4991 5644
= 4853 1
* 5063 61
* 5086 1615
= 5648 1
* 1 5078
* 104 5650
* 5 5081
* 119 5652
= 5653 1
* 104 5078
* 1 5655
* 119 5081
* 5 5657
= 5658 56
= 5657 1
* 1610 5062
spec 1962 5062 1963
* 140 5062
* 138 5080
* 1 5080
= 5664 5665
refl 5663
law 5667
subst 5666 140 1610 1657 5668
= 1 5664
spec 4503 5062 4504
subst 5670 5663 5655 5671 5668
subst 5660 5663 5661 5669 5672
subst 5660 5661 5064 5662 5673
refl 5656
law 5675
subst 5659 5655 5064 5674 5676
* 1631 5078
spec 5325 5078 5326
* 319 5078
* 244 5081
* 1 5081
= 5681 5682
refl 5680
law 5684
subst 5683 319 1631 5234 5685
= 1 5681
spec 1644 5078 5336
subst 5687 5680 5651 5688 5685
subst 5654 5680 5678 5686 5689
subst 5654 5678 5656 5679 5690
subst 5654 5656 5065 5677 5691
* 5062 61
* 104 5693
* 5080 1615
* 119 5695
= 5696 317
= 5695 1
* 1 5244
* 419 5699
* 5 5246
* 430 5701
= 5702 1
* 1 5245
* 5 5247
= 5705 56
refl 5704
law 5707
subst 5706 5245 5078 5261 5708
* 1678 5244
spec 3544 5244 3545
* 1677 5244
* 545 5246
* 1 5246
= 5713 5714
refl 5712
law 5716
subst 5715 1677 1678 3550 5717
= 1 5713
spec 3557 5244 3558
subst 5719 5712 5700 5720 5717
subst 5703 5712 5710 5718 5721
subst 5703 5710 5704 5711 5722
subst 5703 5704 5650 5709 5723
* 408 61
* 419 5725
* 402 1615
* 430 5727
= 5728 3397
= 5727 1
* 1 702
* 5 1248
= 5732 56
refl 5731
law 5734
subst 5733 702 5244 5265 5735
* 5180 5
spec 5185 5 5186
* 5188 5
* 750 17
= 5740 1710
refl 5739
law 5742
subst 5741 5188 5180 5192 5743
= 1 5740
spec 5199 5 5205
subst 5745 5739 5725 5746 5743
subst 5730 5739 5737 5744 5747
subst 5730 5737 5731 5738 5748
subst 5730 5731 5699 5736 5749
refl 5726
law 5751
subst 5729 5725 5699 5750 5752
spec 5216 61 5217
subst 5698 5726 5700 5753 5754
subst 5698 5700 5650 5724 5755
refl 5694
law 5757
subst 5697 5693 5650 5756 5758
* 5086 1
* 119 5214
= 5760 5761
spec 4343 5062 4344
spec 5762 61 5763
subst 5649 5694 5651 5759 5764
subst 5649 5651 5065 5692 5765
* 5063 56
* 5086 66
= 5768 5760
refl 5767
law 5770
subst 5769 56 61 2109 5771
= 4853 3768
= 4852 1
* 5062 104
* 5080 119
= 5776 1
* 419 1283
* 430 403
= 5779 3397
refl 5778
law 5781
subst 5780 1283 5110 5176 5782
spec 5216 104 5217
subst 5777 5778 5117 5783 5784
subst 5777 5117 5063 5145 5785
= 4852 1629
refl 4863
law 5788
subst 5787 424 5062 5273 5789
subst 5774 5775 5063 5786 5790
refl 4864
law 5792
subst 5773 4863 5063 5791 5793
subst 5646 5767 5647 5772 5794
subst 5646 5647 5065 5766 5795
refl 4987
law 5797
subst 5645 4864 5065 5796 5798
subst 5057 5511 5503 5643 5799
subst 5057 5503 5066 5510 5800
subst 5057 5066 4988 5502 5801
mp 4989 5056 5802
* 418 319
+ 5804 3262
* 423 319
+ 5806 3263
= 5805 5807
+ 4982 5806
+ 4984 5804
= 5809 5810
* 531 244
+ 4992 5812
* 527 244
+ 4990 5814
= 5813 5815
+ 5814 1
+ 5812 3038
= 5817 5818
imp 5819 4997
imp 5816 5820
* 583 361
+ 5004 5822
* 579 361
+ 5001 5824
= 5823 5825
+ 5824 1
+ 5822 5
= 5827 5828
imp 5829 5009
imp 5826 5830
all 5831
+ 5015 17
* 632 119
* 5834 373
* 404 1179
* 5836 373
+ 5835 5837
= 5833 5838
+ 5837 1
= 5840 18
+ 5835 5
= 5018 5842
imp 5841 5843
imp 5839 5844
all 5845
all 5846
* 689 240
* 5848 1139
+ 5849 17
* 685 240
* 5851 1139
+ 5852 104
= 5850 5853
+ 5849 1
+ 5852 5
= 5855 5856
imp 272 5857
imp 5854 5858
all 5859
all 5860
all 5861
* 738 273
* 5863 1167
+ 5864 17
= 5865 252
+ 5864 1
= 5867 297
imp 272 5868
imp 5866 5869
all 5870
all 5871
all 5872
all 5873
spec 305 4982 510
spec 5874 4984 5875
spec 5862 5804 5876
spec 5847 5806 5877
spec 5832 3263 5878
spec 5821 3262 5879
+ 5804 4984
+ 5806 4982
= 5881 5882
+ 5812 4992
= 5817 5884
+ 1 5814
= 5813 5886
imp 5885 5887
+ 5 5822
+ 1 5824
= 5889 5890
imp 5829 5891
all 5892
+ 1 5837
= 307 5894
imp 5841 5895
all 5896
all 5897
spec 313 5804 510
spec 5898 5806 5899
spec 5893 4982 5900
spec 5888 4984 5901
* 527 1
* 529 1
+ 5903 5904
* 531 1
* 533 1
+ 5906 5907
= 5905 5908
imp 535 5909
+ 579 5
+ 583 5003
= 5911 5912
* 579 1
+ 5914 56
* 583 1
* 5003 1
+ 5916 5917
= 5915 5918
imp 5913 5919
all 5920
+ 5836 5
* 430 1179
+ 5923 17
= 5922 5924
* 5836 1
+ 5926 56
* 5923 1
+ 5928 67
= 5927 5929
imp 5925 5930
all 5931
all 5932
* 417 273
* 410 5934
+ 5935 5
= 5936 315
* 5935 1
+ 5938 56
= 5939 320
imp 5937 5940
all 5941
all 5942
all 5943
spec 326 418 510
spec 5944 423 5945
spec 5933 425 5946
spec 5921 421 5947
spec 5910 319 5948
mp 427 5949 510
mp 5883 5902 5950
mp 5811 5880 5951
+ 5814 3042
= 5953 1
* 17 4709
* 1 5955
* 104 2786
* 17 5957
* 1 5958
+ 5956 5959
= 1 5818
= 5818 1
+ 5956 3263
* 240 417
* 119 5964
* 104 5965
* 5 5966
+ 5967 3038
+ 5967 1
= 5968 5969
= 3038 1
* 1588 2177
* 1591 2205
= 5973 1
* 417 2177
* 1 5975
* 419 2205
* 5 5977
= 5978 56
= 5977 1
* 417 1592
* 17 5981
* 419 2204
* 104 5983
= 5984 319
= 5983 1
* 104 1143
* 119 1170
= 5988 317
spec 1679 119 1680
refl 5987
law 5991
subst 5989 1143 2786 5990 5992
* 104 417
* 5994 119
* 3393 1
* 119 1677
= 5996 5997
spec 4343 417 4344
spec 5998 119 5999
* 548 119
* 3070 240
= 6002 2048
spec 1679 104 1680
refl 6001
law 6005
subst 6003 548 5994 6004 6006
= 1 6002
* 3070 1
* 419 317
= 6009 6010
all 3557
spec 83 417 510
spec 6012 104 6013
spec 6011 119 6014
subst 6008 6001 5981 6015 6006
subst 5986 6001 5995 6007 6016
subst 5986 5995 5987 6000 6017
subst 5986 5987 5957 5993 6018
refl 5982
law 6020
subst 5985 5981 5957 6019 6021
* 1995 1592
* 104 1677
= 2949 6024
spec 1645 417 1646
spec 6025 1592 6026
* 475 1592
* 1142 2204
= 6029 4376
spec 1679 17 1680
refl 6028
law 6032
subst 6030 475 1995 6031 6033
= 1 6029
* 1142 1
* 419 319
= 6036 6037
spec 6012 17 6013
spec 6038 1592 6039
subst 6035 6028 5975 6040 6033
subst 5980 6028 6023 6034 6041
subst 5980 6023 5982 6027 6042
subst 5980 5982 5958 6022 6043
refl 5976
law 6045
subst 5979 5975 5958 6044 6046
spec 1687 2177 1689
subst 5974 5976 5959 6047 6048
* 1588 370
* 1591 1531
= 6051 1685
refl 6050
law 6053
subst 6052 370 2177 4440 6054
= 3038 4444
refl 3263
law 6057
subst 6056 1513 1588 1723 6058
subst 5971 6050 5972 6055 6059
subst 5971 5972 5959 6049 6060
refl 5963
law 6062
subst 5970 3263 5959 6061 6063
+ 1 3038
= 5818 6065
= 5812 1
* 17 2283
* 6068 1631
* 104 5964
* 6070 2676
= 6071 1
* 1 4709
* 17 6073
* 5 5965
* 104 6075
= 6076 1
* 1710 4709
spec 2056 4709 2057
* 67 4709
* 140 5965
* 1 5965
= 6081 6082
refl 6080
law 6084
subst 6083 67 1710 2062 6085
= 1 6081
spec 1622 4709 2067
subst 6087 6080 6074 6088 6085
subst 6077 6080 6078 6086 6089
subst 6077 6078 5956 6079 6090
* 2283 1631
* 17 6092
* 5964 2676
* 104 6094
= 6095 319
= 6094 1
* 1 1948
* 119 6098
* 5 2786
* 240 6100
= 6101 1
* 119 1948
* 1 6103
* 240 2786
* 5 6105
= 6106 56
= 6105 1
* 1592 356
spec 4430 356 4431
* 369 356
* 588 417
= 6112 1588
refl 6111
law 6114
subst 6113 369 1592 4436 6115
= 1 6112
* 588 1
* 240 317
= 6118 6119
spec 3403 104 3404
spec 6120 356 6121
subst 6117 6111 6103 6122 6115
subst 6108 6111 6109 6116 6123
subst 6108 6109 4709 6110 6124
refl 6104
law 6126
subst 6107 6103 4709 6125 6127
* 1629 1948
spec 3632 1948 3633
* 317 1948
* 241 2786
* 1 2786
= 6132 6133
refl 6131
law 6135
subst 6134 317 1629 3639 6136
= 1 6132
spec 3646 1948 3647
subst 6138 6131 6099 6139 6136
subst 6102 6131 6129 6137 6140
subst 6102 6129 6104 6130 6141
subst 6102 6104 6073 6128 6142
* 356 1631
* 119 6144
* 417 2676
* 240 6146
= 6147 2072
= 6146 1
* 1 367
* 5 1143
= 6151 56
spec 2718 104 2719
refl 6150
law 6154
subst 6152 367 1948 6153 6155
* 1975 104
spec 2724 104 2725
* 1512 104
* 443 119
= 6160 1629
refl 6159
law 6162
subst 6161 1512 1975 2756 6163
= 1 6160
* 439 1
* 419 56
= 6166 6167
all 6168
spec 83 356 510
spec 6169 1 6170
spec 4360 104 6171
subst 6165 6159 6144 6172 6163
subst 6149 6159 6157 6164 6173
subst 6149 6157 6150 6158 6174
subst 6149 6150 6098 6156 6175
refl 6145
law 6177
subst 6148 6144 6098 6176 6178
* 5964 1
* 240 1513
= 6180 6181
spec 3403 356 3404
spec 6182 1631 6183
subst 6097 6145 6099 6179 6184
subst 6097 6099 6073 6143 6185
refl 6093
law 6187
subst 6096 6092 6073 6186 6188
* 6070 1
* 104 6180
= 6190 6191
spec 1645 2283 1646
spec 6192 1631 6193
subst 6072 6093 6074 6189 6194
subst 6072 6074 5956 6091 6195
* 6068 319
* 6070 244
= 6198 6190
refl 6197
law 6200
subst 6199 319 1631 5234 6201
= 5812 5238
= 531 1
* 356 1612
* 417 2596
= 6206 1
* 17 1139
* 104 1167
= 6209 319
spec 2718 119 2719
refl 6208
law 6212
subst 6210 1139 2283 6211 6213
* 2860 119
* 5994 1
* 104 1513
= 6216 6217
spec 1645 356 1646
spec 6218 119 6219
* 444 119
* 548 240
= 6222 2048
spec 2718 17 2719
refl 6221
law 6225
subst 6223 444 2860 6224 6226
= 1 6222
* 548 1
* 417 319
= 6229 6230
spec 6169 17 6170
spec 6231 119 6232
subst 6228 6221 6205 6233 6226
subst 6207 6221 6215 6227 6234
subst 6207 6215 6208 6220 6235
subst 6207 6208 6068 6214 6236
= 531 1513
refl 423
law 6239
subst 6238 138 1612 2750 6240
subst 6204 6205 6068 6237 6241
refl 5806
law 6243
subst 6203 423 6068 6242 6244
subst 6067 6197 6069 6202 6245
subst 6067 6069 5956 6196 6246
refl 5807
law 6248
subst 6066 5806 5956 6247 6249
subst 5962 5963 5960 6064 6250
subst 5961 5807 5960 6251 6249
+ 5959 5956
* 240 419
* 119 6254
* 104 6255
* 5 6256
+ 6257 1
+ 1 6257
= 6258 6259
spec 15 5959 510
spec 6260 5956 6261
+ 5959 3262
+ 6257 3042
= 6264 6258
= 3042 1
* 1975 2177
* 1581 2205
= 6268 1
* 356 2177
* 1 6270
* 417 2205
* 5 6272
= 6273 56
= 6272 1
* 17 4811
* 417 2204
* 104 6277
= 6278 319
= 6277 1
* 119 1167
= 6281 317
refl 4814
law 6283
subst 6282 1139 2283 6211 6284
* 1948 119
* 2786 1
* 119 1513
= 6287 6288
spec 4343 356 4344
spec 6289 119 6290
* 1143 240
= 6292 2048
refl 4822
law 6294
subst 6293 367 1948 6153 6295
= 1 6292
* 1143 1
* 417 317
= 6298 6299
spec 6169 104 6170
spec 6300 119 6301
subst 6297 4822 4811 6302 6295
subst 6280 4822 6286 6296 6303
subst 6280 6286 4814 6291 6304
subst 6280 4814 4709 6285 6305
refl 6276
law 6307
subst 6279 4811 4709 6306 6308
* 2860 1592
spec 6218 1592 6219
* 444 1592
* 548 2204
= 6313 4376
refl 6312
law 6315
subst 6314 444 2860 6224 6316
= 1 6313
spec 6231 1592 6232
subst 6318 6312 6270 6319 6316
subst 6275 6312 6310 6317 6320
subst 6275 6310 6276 6311 6321
subst 6275 6276 5955 6309 6322
refl 6271
law 6324
subst 6274 6270 5955 6323 6325
spec 2724 2177 2725
subst 6269 6271 5956 6326 6327
* 1975 370
* 1581 1531
= 6330 2037
refl 6329
law 6332
subst 6331 370 2177 4440 6333
= 3042 4444
refl 3262
law 6336
subst 6335 1512 1975 2756 6337
subst 6266 6329 6267 6334 6338
subst 6266 6267 5956 6328 6339
refl 6263
law 6341
subst 6265 3262 5956 6340 6342
+ 1 3042
= 5953 6344
= 5814 1
* 2787 1631
* 104 6254
* 6348 2676
= 6349 1
* 1 5957
* 17 6351
* 5 6255
* 104 6353
= 6354 1
* 1710 5957
spec 2056 5957 2057
* 67 5957
* 140 6255
* 1 6255
= 6359 6360
refl 6358
law 6362
subst 6361 67 1710 2062 6363
= 1 6359
spec 1622 5957 2067
subst 6365 6358 6352 6366 6363
subst 6355 6358 6356 6364 6367
subst 6355 6356 5959 6357 6368
* 2786 1631
* 17 6370
* 6254 2676
* 104 6372
= 6373 319
= 6372 1
* 1 5994
* 119 6376
* 5 3393
* 240 6378
= 6379 1
* 119 5994
* 1 6381
* 240 3393
* 5 6383
= 6384 56
= 6383 1
* 1592 417
spec 4430 417 4431
* 369 417
* 588 419
= 6390 1678
refl 6389
law 6392
subst 6391 369 1592 4436 6393
= 1 6390
spec 6120 417 6121
subst 6395 6389 6381 6396 6393
subst 6386 6389 6387 6394 6397
subst 6386 6387 5957 6388 6398
refl 6382
law 6400
subst 6385 6381 5957 6399 6401
* 1629 5994
spec 3632 5994 3633
* 317 5994
* 241 3393
* 1 3393
= 6406 6407
refl 6405
law 6409
subst 6408 317 1629 3639 6410
= 1 6406
spec 3646 5994 3647
subst 6412 6405 6377 6413 6410
subst 6380 6405 6403 6411 6414
subst 6380 6403 6382 6404 6415
subst 6380 6382 6351 6402 6416
* 417 1631
* 119 6418
* 419 2676
* 240 6420
= 6421 2072
= 6420 1
* 1 548
* 5 3070
= 6425 56
refl 6424
law 6427
subst 6426 548 5994 6004 6428
* 1588 104
spec 1687 104 1689
* 1513 104
* 439 119
= 6433 1629
refl 6432
law 6435
subst 6434 1513 1588 1723 6436
= 1 6433
spec 6012 1 6013
spec 6168 104 6439
subst 6438 6432 6418 6440 6436
subst 6423 6432 6430 6437 6441
subst 6423 6430 6424 6431 6442
subst 6423 6424 6376 6429 6443
refl 6419
law 6445
subst 6422 6418 6376 6444 6446
* 6254 1
* 240 1677
= 6448 6449
spec 3403 417 3404
spec 6450 1631 6451
subst 6375 6419 6377 6447 6452
subst 6375 6377 6351 6417 6453
refl 6371
law 6455
subst 6374 6370 6351 6454 6456
* 6348 1
* 104 6448
= 6458 6459
spec 1645 2786 1646
spec 6460 1631 6461
subst 6350 6371 6352 6457 6462
subst 6350 6352 5959 6369 6463
* 2787 319
* 6348 244
= 6466 6458
refl 6465
law 6468
subst 6467 319 1631 5234 6469
= 5814 5238
= 527 1
* 417 1612
* 419 2596
= 6474 1
* 17 1143
* 104 1170
= 6477 319
refl 6476
law 6479
subst 6478 1143 2786 5990 6480
* 1995 119
spec 6025 119 6026
* 475 119
* 1142 240
= 6485 2048
refl 6484
law 6487
subst 6486 475 1995 6031 6488
= 1 6485
spec 6038 119 6039
subst 6490 6484 6473 6491 6488
subst 6475 6484 6482 6489 6492
subst 6475 6482 6476 6483 6493
subst 6475 6476 2787 6481 6494
= 527 1677
refl 418
law 6497
subst 6496 138 1612 2750 6498
subst 6472 6473 2787 6495 6499
refl 5804
law 6501
subst 6471 418 2787 6500 6502
subst 6346 6465 6347 6470 6503
subst 6346 6347 5959 6464 6504
refl 5805
law 6506
subst 6345 5804 5959 6505 6507
subst 5954 6263 6253 6343 6508
subst 5954 6253 5960 6262 6509
subst 5954 5960 5807 6252 6510
mp 5808 5952 6511
mp 4986 5803 6512
mp 4869 4981 6513
+ 4852 3118
+ 6515 1
+ 4856 3122
= 6516 6517
imp 6518 86
all 6519
imp 6520 86
+ 4873 3142
+ 6522 1
+ 4877 3147
= 6523 6524
imp 6525 86
all 6526
imp 6527 86
* 4873 5
* 3142 5
+ 6529 6530
+ 6531 1
* 4877 5
* 3147 5
+ 6533 6534
= 6532 6535
imp 6536 86
all 6537
imp 6538 86
imp 6528 6539
+ 4894 17
+ 6541 1
+ 4898 3175
= 6542 6543
imp 6544 86
all 6545
imp 6546 86
* 4894 5
+ 6548 66
+ 6549 1
* 4898 5
* 3175 5
+ 6551 6552
= 6550 6553
imp 6554 86
all 6555
imp 6556 86
imp 6547 6557
all 6558
+ 4917 17
+ 6560 1
+ 5027 104
= 6561 6562
imp 6563 86
all 6564
imp 6565 86
* 4917 5
+ 6567 66
+ 6568 1
* 5027 5
+ 6570 140
= 6569 6571
imp 6572 86
all 6573
imp 6574 86
imp 6566 6575
all 6576
all 6577
+ 5039 17
+ 6579 1
= 6580 252
imp 6581 86
all 6582
imp 6583 86
* 5039 5
+ 6585 66
+ 6586 1
= 6587 245
imp 6588 86
all 6589
imp 6590 86
imp 6584 6591
all 6592
all 6593
all 6594
spec 354 4863 510
spec 6595 4866 6596
spec 6578 3129 6597
spec 6559 3133 6598
spec 6540 56 6599
+ 797 517
+ 6601 1
+ 750 521
= 6602 6603
imp 6604 86
all 6605
imp 6606 86
+ 585 3142
+ 6608 1
+ 581 3147
= 6609 6610
imp 6611 86
all 6612
imp 6613 86
imp 6607 6614
+ 844 800
+ 6616 1
+ 797 1248
= 6617 6618
imp 6619 86
all 6620
imp 6621 86
* 641 17
+ 637 6623
+ 6624 1
* 645 17
+ 633 6626
= 6625 6627
imp 6628 86
all 6629
imp 6630 86
imp 6622 6631
all 6632
+ 891 1248
+ 6634 1
+ 844 1280
= 6635 6636
imp 6637 86
all 6638
imp 6639 86
* 619 104
* 6641 5
* 402 104
* 6643 17
+ 6642 6644
+ 6645 1
* 566 104
* 6647 5
* 515 104
* 6649 17
+ 6648 6650
= 6646 6651
imp 6652 86
all 6653
imp 6654 86
imp 6640 6655
all 6656
all 6657
* 672 5
+ 6659 138
+ 6660 1
+ 891 1312
= 6661 6662
imp 6663 86
all 6664
imp 6665 86
* 672 104
* 6667 5
+ 6668 370
+ 6669 1
* 6647 17
+ 6642 6671
= 6670 6672
imp 6673 86
all 6674
imp 6675 86
imp 6666 6676
all 6677
all 6678
all 6679
* 722 5
+ 6681 138
+ 6682 1
+ 6659 361
= 6683 6684
imp 6685 86
all 6686
imp 6687 86
* 722 104
* 6689 5
+ 6690 370
+ 6691 1
+ 6668 376
= 6692 6693
imp 6694 86
all 6695
imp 6696 86
imp 6688 6697
all 6698
all 6699
all 6700
all 6701
* 771 5
+ 6703 138
+ 6704 1
= 6705 362
imp 6706 86
all 6707
imp 6708 86
* 771 104
* 6710 5
+ 6711 370
+ 6712 1
= 6713 377
imp 6714 86
all 6715
imp 6716 86
imp 6709 6717
all 6718
all 6719
all 6720
all 6721
all 6722
spec 388 408 510
spec 6723 410 6724
spec 6702 404 6725
spec 6680 430 6726
spec 6658 419 6727
spec 6633 119 6728
spec 6615 104 6729
mp 416 6730 510
mp 6521 6600 6731
mp 4862 6514 6732
mp 3128 4851 6733
mp 3048 3117 6734
intro 6735
intro 6736
intro 6737
intro 6738
intro 6739
intro 6740
intro 6741
intro 6742
gen 6743
gen 6744
gen 6745
gen 6746
gen 6747
gen 6748
gen 6749
gen 6750
gen 6751
gen 6752
gen 6753
gen 6754
gen 6755
gen 6756
mp 471 3037 6757
intro 6758
= 2408 377
imp 6760 86
all 6761
imp 6762 86
= 372 1834
imp 6764 86
all 6765
imp 6766 86
* 1143 17
+ 6768 1531
+ 6769 1
= 6770 1852
imp 6771 86
all 6772
imp 6773 86
= 6770 5
imp 6775 86
all 6776
imp 6777 86
imp 2427 6778
imp 6774 6779
+ 3617 1551
* 1170 104
+ 6782 1554
+ 6783 1
= 6784 17
imp 6785 86
all 6786
imp 6787 86
= 6784 5
imp 6789 86
all 6790
imp 6791 86
imp 100 6792
imp 6788 6793
all 6794
+ 4534 1571
spec 117 6796 510
spec 6795 1890 6797
spec 6780 6781 6798
= 6796 1890
= 371 1
imp 6801 6778
spec 102 6796 510
spec 6802 1890 6803
= 1 1834
subst 6805 1890 1905 2025 2023
+ 1904 1571
+ 1949 370
= 6808 1951
refl 6807
law 6810
subst 6809 1571 1584 1741 6811
= 371 1745
= 368 1
= 368 61
refl 4534
law 6816
subst 6815 440 1903 1978 6817
subst 6814 2233 1904 2270 6818
refl 6796
law 6820
subst 6813 4534 1904 6819 6821
subst 6801 6807 1905 6812 6822
subst 6801 1905 1890 6806 6823
mp 6800 6804 6824
mp 6767 6799 6825
+ 2357 1
= 6827 377
imp 6828 86
all 6829
imp 6830 86
= 2423 2370
imp 6832 86
all 6833
imp 6834 86
+ 2370 1
= 6836 5
imp 6837 86
all 6838
imp 6839 86
imp 6840 2427
imp 6835 6841
+ 2386 1
= 6843 17
imp 6844 86
all 6845
imp 6846 86
= 6843 5
imp 6848 86
all 6849
imp 6850 86
imp 100 6851
imp 6847 6852
all 6853
spec 117 1890 510
spec 6854 2403 6855
spec 6842 6781 6856
mp 2412 6857 2578
= 2403 6781
imp 2808 6840
spec 102 2403 510
spec 6860 6781 6861
= 1 377
= 377 1
+ 1902 1551
+ 1913 376
= 6866 1916
refl 6865
law 6868
subst 6867 1551 2587 3000 6869
= 377 3004
= 374 1
= 374 61
refl 3617
law 6874
subst 6873 361 1901 2155 6875
subst 6872 2038 1902 2088 6876
refl 6781
law 6878
subst 6871 3617 1902 6877 6879
subst 6864 6865 2772 6870 6880
subst 6863 6781 2772 6881 6879
subst 2808 2772 6781 6882 2889
mp 6859 6862 6883
mp 6831 6858 6884
mp 6763 6826 6885
intro 6886
gen 6887
gen 6888
gen 6889
gen 6890
gen 6891
gen 6892
gen 6893
mp 389 6759 6894
intro 6895
* 250 5
+ 6897 1
= 6898 245
imp 6899 86
all 6900
imp 6901 86
= 243 6897
imp 6903 86
all 6904
imp 6905 86
+ 440 428
+ 6907 1
* 274 17
= 6908 6909
imp 6910 86
all 6911
imp 6912 86
+ 6909 1
= 6914 5
imp 6915 86
all 6916
imp 6917 86
= 6908 5
imp 6919 86
all 6920
imp 6921 86
imp 6918 6922
imp 6913 6923
+ 367 369
+ 6925 1
= 6926 17
imp 6927 86
all 6928
imp 6929 86
= 6926 5
imp 6931 86
all 6932
imp 6933 86
imp 100 6934
imp 6930 6935
all 6936
* 297 1
spec 117 318 510
spec 6937 6938 6939
spec 6924 320 6940
= 318 6938
= 242 1
imp 6943 6922
spec 102 318 510
spec 6944 6938 6945
+ 61 1629
= 1 6897
= 6897 1
+ 5 119
* 6950 1
* 335 5
= 6952 1
+ 56 317
+ 66 241
= 6955 1
+ 61 317
+ 1615 241
+ 1615 1
= 6958 6959
refl 6957
law 6961
subst 6960 317 1629 3639 6962
+ 1 241
= 6955 6964
refl 6954
law 6966
subst 6965 56 61 2109 6967
subst 6956 6957 6947 6963 6968
* 335 1
+ 67 2072
= 6970 6971
* 127 1
+ 319 56
= 6973 6974
all 6975
spec 77 5 510
spec 6976 119 6977
spec 6972 1 6978
subst 6953 6954 6947 6969 6979
= 6897 61
+ 1 240
= 296 6982
spec 15 119 510
spec 6983 5 6984
refl 6938
law 6986
subst 6981 297 6950 6985 6987
subst 6949 6951 6947 6980 6988
subst 6948 6938 6947 6989 6987
+ 1629 61
+ 3629 1
+ 1 3629
= 6992 6993
spec 15 1629 510
spec 6994 61 6995
+ 1629 56
+ 3629 66
= 6998 6992
refl 6997
law 7000
subst 6999 56 61 2109 7001
+ 1 66
= 242 7003
refl 318
law 7005
subst 7004 317 1629 3639 7006
subst 6943 6997 6991 7002 7007
subst 6943 6991 6947 6996 7008
subst 6943 6947 6938 6990 7009
mp 6942 6946 7010
mp 6906 6941 7011
* 252 5
+ 7013 1
= 7014 245
imp 7015 86
all 7016
imp 7017 86
= 6898 7013
imp 7019 86
all 7020
imp 7021 86
* 276 17
= 6914 7023
imp 7024 86
all 7025
imp 7026 86
+ 7023 1
= 7028 5
imp 7029 86
all 7030
imp 7031 86
imp 7032 6918
imp 7027 7033
+ 356 119
* 7035 104
+ 7036 1
= 7037 17
imp 7038 86
all 7039
imp 7040 86
= 7037 5
imp 7042 86
all 7043
imp 7044 86
imp 100 7045
imp 7041 7046
all 7047
* 315 1
spec 117 6938 510
spec 7048 7049 7050
spec 7034 320 7051
* 276 5
= 6914 7053
imp 7054 86
all 7055
imp 7056 86
imp 100 7057
imp 280 7058
+ 7035 1
= 7060 1819
imp 7061 86
all 7062
imp 7063 86
* 7035 17
+ 7065 1
* 1819 5
= 7066 7067
imp 7068 86
all 7069
imp 7070 86
imp 100 7071
imp 7064 7072
all 7073
+ 417 240
+ 7075 1
= 7076 104
imp 7077 86
all 7078
imp 7079 86
* 7075 17
+ 7081 1
= 7082 140
imp 7083 86
all 7084
imp 7085 86
imp 100 7086
imp 7080 7087
all 7088
all 7089
spec 149 297 510
spec 7090 315 7091
spec 7074 1 7092
spec 7059 1 7093
mp 256 7094 510
mp 89 7095 2517
mp 7022 7052 7096
= 7049 320
= 7013 1
imp 7099 7032
spec 102 7049 510
spec 7100 320 7101
+ 1710 1631
= 1 245
= 245 1
+ 1631 1710
+ 2676 1
+ 1 2676
= 7107 7108
spec 15 1631 510
spec 7109 1710 7110
+ 1631 67
+ 2676 140
= 7113 7107
refl 7112
law 7115
subst 7114 67 1710 2062 7116
+ 1 140
= 245 7118
refl 320
law 7120
subst 7119 319 1631 5234 7121
subst 7105 7112 7106 7117 7122
subst 7105 7106 7103 7111 7123
subst 7104 320 7103 7124 7121
+ 17 104
* 7126 1
+ 104 119
* 7128 5
= 7129 1
+ 67 319
+ 140 244
= 7132 1
+ 1710 319
+ 1610 244
+ 1610 1
= 7135 7136
refl 7134
law 7138
subst 7137 319 1631 5234 7139
+ 1 244
= 7132 7141
refl 7131
law 7143
subst 7142 67 1710 2062 7144
subst 7133 7134 7103 7140 7145
* 7128 1
+ 319 317
= 7147 7148
= 6938 318
all 7150
spec 77 17 510
spec 7151 104 7152
spec 7149 1 7153
subst 7130 7131 7103 7146 7154
= 7013 61
+ 1 119
= 120 7157
spec 15 104 510
spec 7158 17 7159
refl 7049
law 7161
subst 7156 315 7126 7160 7162
subst 7099 7127 7103 7155 7163
subst 7099 7103 320 7125 7164
mp 7098 7102 7165
mp 7018 7097 7166
mp 6902 7012 7167
intro 7168
gen 7169
gen 7170
gen 7171
gen 7172
gen 7173
mp 355 6896 7174
intro 7175
+ 335 104
+ 7177 1
+ 337 104
= 7178 7179
imp 7180 86
all 7181
imp 7182 86
+ 330 5
+ 7184 1
+ 17 356
+ 7186 5
= 7185 7187
imp 7188 86
all 7189
imp 7190 86
+ 330 1
= 7192 7186
imp 7193 86
all 7194
imp 7195 86
imp 7191 7196
+ 119 356
+ 7198 5
+ 7199 1
= 7200 18
imp 7201 86
all 7202
imp 7203 86
+ 7198 1
= 7205 17
imp 7206 86
all 7207
imp 7208 86
imp 7204 7209
all 7210
spec 158 6950 510
spec 7211 6982 7212
spec 7197 17 7213
+ 328 5
+ 7215 1
= 7216 7179
imp 7217 86
all 7218
imp 7219 86
= 7178 7215
imp 7221 86
all 7222
imp 7223 86
+ 330 119
+ 7225 1
+ 2296 17
= 7226 7227
imp 7228 86
all 7229
imp 7230 86
+ 7227 1
= 7232 5
imp 7233 86
all 7234
imp 7235 86
= 7226 5
imp 7237 86
all 7238
imp 7239 86
imp 7236 7240
imp 7231 7241
+ 6982 17
+ 7198 240
+ 7244 1
= 7245 17
imp 7246 86
all 7247
imp 7248 86
= 7245 5
imp 7250 86
all 7251
imp 7252 86
imp 100 7253
imp 7249 7254
all 7255
+ 7128 1
+ 6950 17
spec 117 7258 510
spec 7256 7257 7259
spec 7242 7243 7260
= 7258 7257
= 7177 1
imp 7263 7240
spec 102 7258 510
spec 7264 7257 7265
+ 119 18
+ 240 315
= 7268 1
+ 119 105
+ 240 297
= 7271 1
+ 1 7128
= 1 7215
= 7215 1
+ 104 7157
+ 119 8
+ 5 120
= 7277 7278
+ 240 8
+ 5 296
= 7280 7281
all 7282
spec 34 104 510
spec 7283 1 7284
spec 7279 119 7285
+ 104 120
+ 240 5
+ 119 7288
= 7289 120
spec 6983 1 6984
refl 7287
law 7292
subst 7290 120 7157 7291 7293
+ 119 296
= 329 7295
+ 7288 1
= 7297 7280
all 7298
spec 23 104 510
spec 7299 119 7300
spec 7296 1 7301
subst 7275 7287 7276 7294 7302
subst 7275 7276 7273 7286 7303
refl 7257
law 7305
subst 7274 7257 7273 7304 7306
+ 119 308
+ 240 6950
= 7309 1
+ 1 252
+ 5 276
= 7312 8
spec 6983 104 6984
refl 7311
law 7315
subst 7313 252 7128 7314 7316
+ 273 8
+ 273 1
+ 5 7319
= 7318 7320
all 7321
spec 34 119 510
spec 7322 1 7323
spec 7282 104 7324
subst 7310 7311 7273 7317 7325
= 7271 296
spec 7158 1 7159
refl 7270
law 7329
subst 7327 105 308 7328 7330
subst 7272 7308 7273 7326 7331
subst 7272 7273 7257 7307 7332
= 7268 296
= 1 297
refl 105
law 7336
subst 7335 105 18 510 7337
refl 7267
law 7339
subst 7334 18 105 7338 7340
subst 7269 7270 7257 7333 7341
+ 17 119
+ 5 7343
= 1 7268
+ 119 307
+ 240 7126
= 7347 1
+ 5 125
+ 240 104
+ 17 7350
= 7351 25
spec 6983 17 6984
refl 7349
law 7354
subst 7352 125 7343 7353 7355
+ 240 25
+ 17 296
= 7357 7358
spec 7322 5 7323
spec 7359 17 7360
subst 7348 7349 7344 7356 7361
= 105 308
spec 15 17 510
spec 7363 5 7364
subst 7334 18 307 7365 7340
subst 7269 7346 7344 7362 7366
subst 7345 7267 7344 7367 7340
= 336 7358
+ 104 8
= 151 7370
all 7371
spec 23 5 510
spec 7372 119 7373
spec 7369 17 7374
subst 7263 7349 7344 7356 7375
subst 7263 7344 7267 7368 7376
subst 7263 7267 7257 7342 7377
mp 7262 7266 7378
mp 7224 7261 7379
= 7185 7179
imp 7381 86
all 7382
imp 7383 86
= 7216 7184
imp 7385 86
all 7386
imp 7387 86
+ 7198 17
= 7232 7389
imp 7390 86
all 7391
imp 7392 86
+ 7389 1
= 7394 5
imp 7395 86
all 7396
imp 7397 86
imp 7398 7236
imp 7393 7399
+ 2298 104
+ 7401 1
= 7402 17
imp 7403 86
all 7404
imp 7405 86
= 7402 5
imp 7407 86
all 7408
imp 7409 86
imp 100 7410
imp 7406 7411
all 7412
spec 117 7257 510
spec 7413 336 7414
spec 7400 7243 7415
+ 2296 1
= 7417 7198
imp 7418 86
all 7419
imp 7420 86
= 7232 7199
imp 7422 86
all 7423
imp 7424 86
imp 100 7425
imp 7421 7426
+ 2298 1
+ 240 417
= 7428 7429
imp 7430 86
all 7431
imp 7432 86
+ 2298 17
+ 7434 1
+ 7429 5
= 7435 7436
imp 7437 86
all 7438
imp 7439 86
imp 100 7440
imp 7433 7441
all 7442
+ 356 417
+ 7444 1
= 7445 104
imp 7446 86
all 7447
imp 7448 86
+ 7444 17
+ 7450 1
= 7451 127
imp 7452 86
all 7453
imp 7454 86
imp 100 7455
imp 7449 7456
all 7457
all 7458
spec 136 7128 510
spec 7459 335 7460
spec 7443 1 7461
spec 7427 1 7462
mp 334 7463 510
mp 89 7464 2517
mp 7388 7416 7465
= 336 7243
= 7184 1
imp 7468 7398
spec 102 336 510
spec 7469 7243 7470
+ 1 335
= 1 7179
= 7179 1
+ 1 250
+ 5 274
= 7476 8
+ 1 273
= 7319 7478
spec 15 240 510
spec 7479 17 7480
refl 7475
law 7482
subst 7477 250 335 7481 7483
+ 337 1
= 7485 7320
spec 23 1 510
spec 22 240 7487
spec 7486 17 7488
subst 7474 7475 7472 7484 7489
refl 7243
law 7491
subst 7473 7243 7472 7490 7492
+ 17 6982
+ 5 105
= 7370 7495
all 7279
spec 34 17 510
spec 7497 1 7498
spec 7496 240 7499
+ 104 281
= 7501 105
spec 7479 1 7480
refl 7358
law 7504
subst 7502 296 6982 7503 7505
+ 104 7319
= 7192 7507
+ 297 1
= 7509 7277
all 7510
spec 23 17 510
spec 7511 240 7512
spec 7508 1 7513
subst 7468 7358 7494 7506 7514
subst 7468 7494 7472 7500 7515
subst 7468 7472 7243 7493 7516
mp 7467 7471 7517
mp 7384 7466 7518
mp 7220 7380 7519
mp 7183 7214 7520
intro 7521
intro 7522
gen 7523
gen 7524
gen 7525
gen 7526
gen 7527
gen 7528
mp 349 7176 7529
intro 7530
subst 6981 297 315 510 6987
subst 6949 7049 320 7165 7532
subst 6943 6938 320 7533 7010
intro 7534
gen 7535
gen 7536
gen 7537
gen 7538
gen 7539
mp 327 7531 7540
intro 7541
= 7126 1
= 315 1
subst 7544 105 308 7328 7338
= 1 315
refl 18
law 7547
subst 7546 18 307 7365 7548
subst 7543 18 308 7545 7549
intro 7550
gen 7551
gen 7552
gen 7553
gen 7554
mp 314 7542 7555
intro 7556
+ 296 315
+ 297 315
= 7558 7559
= 282 251
= 281 250
imp 7561 7562
+ 356 17
+ 7564 1
= 7565 8
= 7564 5
imp 7566 7567
all 7568
spec 40 296 510
spec 7569 297 7570
spec 7563 315 7571
mp 7560 7572 510
intro 7573
+ 281 252
= 7575 1
+ 250 105
+ 274 297
= 7578 1
+ 252 18
+ 276 315
= 7581 1
+ 17 7128
+ 5 7583
+ 250 252
= 1 7585
= 7585 1
+ 6950 7126
+ 335 7128
= 7589 1
+ 119 7126
+ 5 7591
+ 240 7128
+ 17 7593
= 7594 25
= 7593 1
+ 17 252
+ 104 276
= 7598 105
refl 7597
law 7600
subst 7599 252 7128 7314 7601
+ 240 105
+ 104 296
= 7603 7604
spec 7322 17 7323
spec 7605 104 7606
subst 7596 7597 7583 7602 7607
refl 7592
law 7609
subst 7595 7591 7583 7608 7610
spec 7369 7126 7374
subst 7590 7592 7584 7611 7612
+ 6950 315
+ 335 252
= 7615 336
refl 7614
law 7617
subst 7616 315 7126 7160 7618
= 7585 7311
refl 7559
law 7621
subst 7620 297 6950 6985 7622
subst 7587 7614 7588 7619 7623
subst 7587 7588 7584 7613 7624
subst 7586 7559 7584 7625 7622
+ 7128 307
+ 328 7126
= 7628 1
+ 104 7344
+ 104 240
+ 17 7631
+ 119 7632
= 7633 1
+ 104 7343
+ 5 7635
+ 119 7631
+ 17 7637
= 7638 25
= 7270 7287
spec 7283 17 7284
spec 7640 119 7641
refl 7636
law 7643
subst 7639 7635 7583 7642 7644
+ 119 25
+ 17 120
= 7646 7647
spec 7283 5 7284
spec 7648 7343 7649
subst 7634 7636 7584 7645 7650
+ 104 7346
+ 119 7347
= 7653 120
refl 7652
law 7655
subst 7654 7346 7344 7362 7656
spec 7296 307 7301
subst 7629 7652 7630 7657 7658
subst 7629 7630 7584 7651 7659
+ 7128 18
+ 328 315
= 7662 329
refl 7661
law 7664
subst 7663 18 307 7365 7665
+ 1 315
= 7581 7667
refl 7580
law 7669
subst 7668 252 7128 7314 7670
subst 7582 7661 7627 7666 7671
subst 7582 7627 7584 7660 7672
subst 7582 7584 7559 7626 7673
+ 1 297
= 7675 7581
= 1 274
refl 250
law 7678
subst 7677 250 252 510 7679
+ 276 1
= 7681 7581
subst 7682 18 105 7338 7670
subst 7676 252 250 7680 7683
subst 7579 7580 7559 7674 7684
+ 1 7632
= 1 7578
+ 335 308
+ 330 6950
= 7689 1
+ 1 7631
+ 17 7691
spec 7496 7631 7499
+ 240 308
+ 17 7694
+ 273 6950
+ 104 7696
= 7697 105
= 7696 1
+ 1 7350
+ 273 119
+ 5 7701
= 7702 8
spec 7479 104 7480
refl 7700
law 7705
subst 7703 7350 7631 7704 7706
+ 356 8
+ 5 2330
= 7708 7709
all 7710
spec 34 240 510
spec 7711 1 7712
spec 7321 104 7713
subst 7699 7700 7691 7707 7714
refl 7695
law 7716
subst 7698 7694 7691 7715 7717
spec 7508 308 7513
subst 7690 7695 7692 7718 7719
subst 7690 7692 7686 7693 7720
+ 335 105
+ 330 297
= 7723 7192
refl 7722
law 7725
subst 7724 105 308 7328 7726
= 7578 7675
refl 7577
law 7729
subst 7728 250 335 7481 7730
subst 7579 7722 7688 7727 7731
subst 7579 7688 7686 7721 7732
subst 7687 7577 7686 7733 7730
+ 6982 7126
+ 337 7128
= 7736 1
+ 1 7347
+ 273 7128
+ 5 7739
= 7740 8
= 7739 1
+ 104 7701
= 7743 105
refl 7351
law 7745
subst 7744 7350 7631 7704 7746
+ 273 105
= 7748 7507
spec 7711 17 7712
spec 7749 104 7750
subst 7742 7351 7632 7747 7751
refl 7738
law 7753
subst 7741 7347 7632 7752 7754
spec 7486 7126 7488
subst 7737 7738 7686 7755 7756
+ 6982 315
+ 337 252
= 7759 7485
refl 7758
law 7761
subst 7760 315 7126 7160 7762
= 7575 7311
refl 7558
law 7765
subst 7764 296 6982 7503 7766
subst 7576 7758 7735 7763 7767
subst 7576 7735 7686 7757 7768
subst 7576 7686 7577 7734 7769
subst 7576 7577 7559 7685 7770
mp 7560 7574 7771
intro 7772
intro 7773
gen 7774
gen 7775
gen 7776
gen 7777
gen 7778
gen 7779
mp 306 7557 7780
intro 7781
+ 281 104
+ 7783 1
+ 250 104
= 7784 7785
imp 7786 86
all 7787
imp 7788 86
+ 7564 5
+ 7790 1
+ 274 5
= 7791 7792
imp 7793 86
all 7794
imp 7795 86
= 7565 274
imp 7797 86
all 7798
imp 7799 86
imp 7796 7800
+ 417 104
+ 7802 5
+ 7803 1
= 7804 18
imp 7805 86
all 7806
imp 7807 86
+ 7802 1
= 7809 17
imp 7810 86
all 7811
imp 7812 86
imp 7808 7813
all 7814
spec 158 296 510
spec 7815 297 7816
spec 7801 17 7817
+ 7792 1
= 7819 7785
imp 7820 86
all 7821
imp 7822 86
= 7784 7792
imp 7824 86
all 7825
imp 7826 86
+ 7564 119
+ 7828 1
+ 7035 17
= 7829 7830
imp 7831 86
all 7832
imp 7833 86
+ 7830 1
= 7835 5
imp 7836 86
all 7837
imp 7838 86
= 7829 5
imp 7840 86
all 7841
imp 7842 86
imp 7839 7843
imp 7834 7844
+ 297 17
+ 7802 240
+ 7847 1
= 7848 17
imp 7849 86
all 7850
imp 7851 86
= 7848 5
imp 7853 86
all 7854
imp 7855 86
imp 100 7856
imp 7852 7857
all 7858
+ 296 17
spec 117 7860 510
spec 7859 251 7861
spec 7845 7846 7862
= 7860 251
= 7783 1
imp 7865 7843
spec 102 7860 510
spec 7866 251 7867
= 1 7792
= 7792 1
= 7792 13
refl 251
law 7872
subst 7871 250 335 7481 7873
subst 7870 336 7472 7516 7874
subst 7869 251 7472 7875 7873
= 7783 308
refl 7860
law 7878
subst 7877 296 6982 7503 7879
subst 7865 7243 7472 7490 7880
subst 7865 7472 251 7876 7881
mp 7864 7868 7882
mp 7827 7863 7883
+ 276 5
+ 7885 1
= 7886 7785
imp 7887 86
all 7888
imp 7889 86
= 7819 7885
imp 7891 86
all 7892
imp 7893 86
+ 1819 17
= 7835 7895
imp 7896 86
all 7897
imp 7898 86
+ 7895 1
= 7900 5
imp 7901 86
all 7902
imp 7903 86
imp 7904 7839
imp 7899 7905
+ 7075 104
+ 7907 1
= 7908 17
imp 7909 86
all 7910
imp 7911 86
= 7908 5
imp 7913 86
all 7914
imp 7915 86
imp 100 7916
imp 7912 7917
all 7918
+ 252 1
spec 117 251 510
spec 7919 7920 7921
spec 7906 7846 7922
+ 1819 5
= 7835 7924
imp 7925 86
all 7926
imp 7927 86
imp 100 7928
imp 7064 7929
= 7076 1801
imp 7931 86
all 7932
imp 7933 86
+ 7075 17
+ 7935 1
+ 1801 5
= 7936 7937
imp 7938 86
all 7939
imp 7940 86
imp 100 7941
imp 7934 7942
all 7943
+ 419 273
+ 7945 1
= 7946 104
imp 7947 86
all 7948
imp 7949 86
+ 7945 17
+ 7951 1
= 7952 127
imp 7953 86
all 7954
imp 7955 86
imp 100 7956
imp 7950 7957
all 7958
all 7959
spec 136 250 510
spec 7960 252 7961
spec 7944 1 7962
spec 7930 1 7963
mp 280 7964 510
mp 89 7965 2517
mp 7894 7923 7966
= 7920 7846
= 7885 1
imp 7969 7904
spec 102 7920 510
spec 7970 7846 7971
= 1 7785
= 7785 1
= 7785 308
refl 7846
law 7976
subst 7975 297 6950 6985 7977
subst 7974 7258 7344 7376 7978
subst 7973 7846 7344 7979 7977
subst 7269 7344 7846 7980 7367
subst 7327 105 18 510 7330
subst 7272 7267 7846 7981 7982
= 1 7271
subst 7984 7270 7273 7332 7330
= 7885 13
refl 7920
law 7987
subst 7986 252 7128 7314 7988
subst 7969 7257 7273 7304 7989
subst 7969 7273 7270 7985 7990
subst 7969 7270 7846 7983 7991
mp 7968 7972 7992
mp 7890 7967 7993
mp 7823 7884 7994
mp 7789 7818 7995
intro 7996
intro 7997
gen 7998
gen 7999
gen 8000
gen 8001
gen 8002
gen 8003
mp 294 7782 8004
intro 8005
* 51 51
+ 8007 1
= 8008 66
imp 8009 86
all 8010
imp 8011 86
= 218 8007
imp 8013 86
all 8014
imp 8015 86
= 8008 5
imp 8017 86
all 8018
imp 8019 86
imp 8020 239
imp 8016 8021
imp 100 239
imp 222 8023
all 8024
spec 117 51 510
spec 8025 8007 8026
spec 8022 56 8027
= 51 8007
= 51 1
imp 8030 239
spec 102 51 510
spec 8031 8007 8032
= 1 8007
spec 53 51 510
refl 8007
law 8036
subst 8034 8007 51 8035 8037
mp 8029 8033 8038
mp 8016 8028 8039
= 8008 140
imp 8041 86
all 8042
imp 8043 86
imp 239 8044
imp 401 8045
* 51 17
+ 8047 1
= 8048 244
imp 8049 86
all 8050
imp 8051 86
imp 100 8052
imp 397 8053
all 8054
= 8048 140
imp 8056 86
all 8057
imp 8058 86
imp 100 8059
imp 401 8060
all 8061
all 8062
spec 149 51 510
spec 8063 5 8064
spec 8055 51 8065
spec 8046 1 8066
mp 222 8067 510
mp 239 8068 510
mp 8012 8040 8069
intro 8070
intro 8071
gen 8072
gen 8073
mp 271 8006 8074
intro 8075
s 252
+ 8077 1
= 8078 250
imp 8079 86
all 8080
imp 8081 86
imp 8082 86
s 276
+ 8084 1
= 8085 5
imp 8086 86
all 8087
imp 8088 86
imp 8089 86
= 8 276
imp 8091 86
all 8092
imp 8093 86
imp 8090 8094
spec 210 315 510
spec 8095 297 8096
s 7013
+ 8098 1
= 8099 7013
imp 8100 86
all 8101
imp 8102 86
spec 173 7049 510
= 8099 6897
imp 8105 86
all 8106
imp 8107 86
s 7023
+ 8109 1
= 8110 6909
imp 8111 86
all 8112
imp 8113 86
= 8110 5
imp 8115 86
all 8116
imp 8117 86
imp 6918 8118
imp 8114 8119
* 1819 104
s 8121
+ 8122 1
= 8123 17
imp 8124 86
all 8125
imp 8126 86
= 8123 5
imp 8128 86
all 8129
imp 8130 86
imp 100 8131
imp 8127 8132
all 8133
s 7049
spec 117 8135 510
spec 8134 6938 8136
spec 8120 7049 8137
= 8085 274
imp 8139 86
all 8140
imp 8141 86
* 274 5
= 8110 8143
imp 8144 86
all 8145
imp 8146 86
imp 100 8147
imp 222 8148
imp 8142 8149
s 1819
+ 8151 1
= 8152 7035
imp 8153 86
all 8154
imp 8155 86
s 1820
+ 8157 1
* 7035 5
= 8158 8159
imp 8160 86
all 8161
imp 8162 86
imp 100 8163
imp 222 8164
imp 8156 8165
all 8166
s 1801
+ 8168 1
= 8169 104
imp 8170 86
all 8171
imp 8172 86
* 1801 17
s 8174
+ 8175 1
= 8176 140
imp 8177 86
all 8178
imp 8179 86
imp 100 8180
imp 222 8181
imp 8173 8182
all 8183
all 8184
spec 234 315 510
spec 8185 297 8186
spec 8167 1 8187
spec 8150 1 8188
mp 8082 8189 510
mp 239 8190 510
mp 89 8191 2517
mp 8108 8138 8192
= 243 7013
imp 8194 86
all 8195
imp 8196 86
= 6898 242
imp 8198 86
all 8199
imp 8200 86
= 6914 6907
imp 8202 86
all 8203
imp 8204 86
imp 6922 6918
imp 8205 8206
spec 7048 318 7050
spec 8207 7049 8208
imp 6949 6918
spec 102 6938 510
spec 8210 318 8211
= 1 242
subst 8213 318 6947 7009 7006
subst 6949 6947 318 8214 6989
mp 7150 8212 8215
mp 8201 8209 8216
+ 245 1
= 8218 7013
imp 8219 86
all 8220
imp 8221 86
+ 361 138
= 6908 8223
imp 8224 86
all 8225
imp 8226 86
+ 8223 1
= 8228 5
imp 8229 86
all 8230
imp 8231 86
imp 8232 6922
imp 8227 8233
spec 6937 320 6939
spec 8234 7049 8235
mp 249 8236 510
= 320 7049
imp 7105 8232
spec 102 320 510
spec 8239 7049 8240
= 1 7013
subst 8242 7049 7103 7164 7162
subst 7105 7103 7049 8243 7124
mp 8238 8241 8244
mp 8222 8237 8245
mp 8197 8217 8246
mp 7022 8193 8247
mp 8103 8104 8248
intro 8249
mp 8083 8097 8250
intro 8251
intro 8252
gen 8253
gen 8254
gen 8255
gen 8256
gen 8257
mp 263 8076 8258
intro 8259
* 212 17
+ 8261 1
= 8262 140
imp 8263 86
all 8264
imp 8265 86
= 224 8261
imp 8267 86
all 8268
imp 8269 86
s 375
+ 8271 1
s 240
* 8273 104
= 8272 8274
imp 8275 86
all 8276
imp 8277 86
+ 8274 1
= 8279 5
imp 8280 86
all 8281
imp 8282 86
= 8272 5
imp 8284 86
all 8285
imp 8286 86
imp 8283 8287
imp 8278 8288
s 578
+ 8290 1
= 8291 17
imp 8292 86
all 8293
imp 8294 86
= 8291 5
imp 8296 86
all 8297
imp 8298 86
imp 100 8299
imp 8295 8300
all 8301
s 104
* 8303 5
s 140
spec 117 8305 510
spec 8302 8304 8306
spec 8289 67 8307
+ 138 51
+ 8309 1
= 8310 8261
imp 8311 86
all 8312
imp 8313 86
= 224 8309
imp 8315 86
all 8316
imp 8317 86
+ 375 51
= 8272 8319
imp 8320 86
all 8321
imp 8322 86
+ 8319 1
= 8324 5
imp 8325 86
all 8326
imp 8327 86
imp 8328 8287
imp 8323 8329
+ 140 51
spec 8302 8331 8306
spec 8330 8304 8332
= 8305 8331
= 223 1
imp 8335 8287
spec 102 8305 510
spec 8336 8331 8337
+ 51 1610
= 1 8309
= 8309 1
+ 1610 51
+ 1612 1
+ 1 1612
= 8343 8344
spec 15 1610 510
spec 8345 51 8346
+ 1 51
= 8309 8348
refl 8331
law 8350
subst 8349 140 1610 1657 8351
subst 8341 8342 8339 8347 8352
subst 8340 8331 8339 8353 8351
s 1610
+ 1612 51
= 1 8356
= 8356 1
+ 1610 0
s 8359
+ 1612 0
s 8361
= 8362 177
add0 1610
law 8364
refl 8360
law 8366
subst 8363 8359 1610 8365 8367
addS 1610 0
law 8369
subst 8358 8360 8355 8368 8370
refl 8342
law 8372
subst 8357 8342 8355 8371 8373
= 223 177
refl 8305
law 8376
subst 8375 140 1610 1657 8377
subst 8335 8355 8342 8374 8378
subst 8335 8342 8339 8347 8379
subst 8335 8339 8331 8354 8380
mp 8334 8338 8381
mp 8318 8333 8382
+ 138 17
+ 8384 1
= 8385 8261
imp 8386 86
all 8387
imp 8388 86
= 8310 8384
imp 8390 86
all 8391
imp 8392 86
+ 375 104
= 8324 8394
imp 8395 86
all 8396
imp 8397 86
+ 8394 1
= 8399 5
imp 8400 86
all 8401
imp 8402 86
imp 8403 8328
imp 8398 8404
+ 578 51
+ 8406 1
= 8407 17
imp 8408 86
all 8409
imp 8410 86
= 8407 5
imp 8412 86
all 8413
imp 8414 86
imp 100 8415
imp 8411 8416
all 8417
+ 140 5
spec 117 8331 510
spec 8418 8419 8420
spec 8405 8304 8421
= 139 138
imp 8423 86
all 8424
imp 8425 86
+ 375 1
= 8427 375
imp 8428 86
all 8429
imp 8430 86
+ 375 5
= 8324 8432
imp 8433 86
all 8434
imp 8435 86
imp 239 8436
imp 8431 8437
+ 578 1
= 8439 578
imp 8440 86
all 8441
imp 8442 86
+ 578 17
+ 8444 1
+ 578 5
= 8445 8446
imp 8447 86
all 8448
imp 8449 86
imp 100 8450
imp 8443 8451
all 8452
+ 1179 1
= 8454 104
imp 8455 86
all 8456
imp 8457 86
+ 1179 17
+ 8459 1
= 8460 127
imp 8461 86
all 8462
imp 8463 86
imp 100 8464
imp 8458 8465
all 8466
all 8467
spec 136 140 510
spec 8468 140 8469
spec 8453 51 8470
spec 8438 5 8471
spec 89 140 510
mp 8426 8472 8473
mp 222 8474 510
mp 8393 8422 8475
= 8419 8304
= 8384 1
imp 8478 8403
spec 102 8419 510
spec 8479 8304 8480
+ 5 1610
= 1 8261
= 8261 1
+ 51 104
* 8485 5
+ 51 119
* 8487 17
= 8488 1
* 51 5
+ 8490 140
+ 8047 138
= 8492 1
+ 5 140
+ 17 138
= 8495 25
refl 8494
law 8497
subst 8496 140 1610 1657 8498
= 8492 2015
spec 53 5 510
refl 8491
law 8502
subst 8500 8490 5 8501 8503
subst 8493 8494 8482 8499 8504
* 8487 1
+ 52 317
= 8506 8507
+ 51 5
* 8509 1
+ 52 56
= 8510 8511
all 8512
spec 77 51 510
spec 8513 104 8514
spec 8508 5 8515
subst 8489 8491 8482 8505 8516
= 8261 1710
= 212 1
+ 104 51
spec 7158 51 7159
+ 119 51
= 1 8522
= 8522 1
+ 104 0
s 8525
+ 119 0
s 8527
= 8528 177
add0 104
law 8530
refl 8526
law 8532
subst 8529 8525 104 8531 8533
addS 104 0
law 8535
subst 8524 8526 8303 8534 8536
refl 8520
law 8538
subst 8523 8520 8303 8537 8539
subst 8519 8520 8485 8521 8540
refl 8304
law 8542
subst 8518 8303 8485 8541 8543
subst 8484 8486 8482 8517 8544
subst 8483 8304 8482 8545 8543
+ 1610 5
spec 8345 5 8346
= 8384 42
refl 8419
law 8550
subst 8549 140 1610 1657 8551
subst 8478 8547 8482 8548 8552
subst 8478 8482 8304 8546 8553
mp 8477 8481 8554
mp 8389 8476 8555
mp 8314 8383 8556
mp 8270 8308 8557
+ 8273 1
= 8559 119
imp 8560 86
all 8561
imp 8562 86
= 8279 244
imp 8564 86
all 8565
imp 8566 86
imp 113 8567
imp 8563 8568
s 273
+ 8570 1
= 8571 240
imp 8572 86
all 8573
imp 8574 86
* 8570 17
+ 8576 1
= 8577 241
imp 8578 86
all 8579
imp 8580 86
imp 100 8581
imp 8575 8582
all 8583
s 356
+ 8585 1
= 8586 104
imp 8587 86
all 8588
imp 8589 86
* 8585 17
+ 8591 1
= 8592 140
imp 8593 86
all 8594
imp 8595 86
imp 100 8596
imp 8590 8597
all 8598
all 8599
spec 149 8303 510
spec 8600 17 8601
spec 8584 5 8602
spec 8569 1 8603
mp 217 8604 510
mp 100 8605 510
mp 8266 8558 8606
intro 8607
intro 8608
intro 8609
gen 8610
gen 8611
gen 8612
gen 8613
mp 235 8260 8614
intro 8615
imp 188 86
spec 206 1 510
spec 205 5 8618
mp 8617 8619 510
mp 196 510 8620
intro 8621
dne 8622
intro 8623
gen 8624
gen 8625
mp 211 8616 8626
intro 8627
= 1 5
imp 8629 86
spec 199 1 510
spec 198 5 8631
imp 113 86
= 8 104
imp 8634 86
all 8635
imp 8636 86
imp 8633 8637
spec 190 5 510
spec 8638 1 8639
mp 184 8640 510
mp 188 8632 8641
imp 1394 113
spec 102 5 510
spec 8643 1 8644
refl 1
law 8646
subst 8629 1 5 510 8647
mp 96 8645 8648
mp 100 510 8649
intro 8650
mp 8630 8642 8651
intro 8652
gen 8653
gen 8654
mp 207 8628 8655
intro 8656
+ 8303 1
= 8658 17
imp 8659 86
all 8660
imp 8661 86
spec 182 1 510
mp 176 8663 510
spec 215 1 510
+ 212 5
= 8666 1
= 1 104
= 1 125
refl 127
law 8670
subst 8669 127 17 510 8671
refl 17
law 8673
subst 8668 17 127 8672 8674
= 8666 120
= 1 17
refl 5
law 8678
subst 8677 5 177 510 8679
+ 51 308
+ 104 177
+ 119 6
= 1 8683
= 8683 1
+ 104 218
+ 119 8509
= 8687 1
+ 51 105
+ 51 297
= 8690 218
refl 8689
law 8692
subst 8691 105 308 7328 8693
+ 119 218
+ 51 120
= 8695 8696
spec 7283 51 7284
spec 8697 1 8698
subst 8688 8689 8681 8694 8699
= 8683 120
= 6 1
spec 15 1 510
spec 14 51 8703
+ 5 51
= 1 8705
= 8705 1
+ 1 0
s 8708
s 502
= 8710 177
add0 1
law 8712
refl 8709
law 8714
subst 8711 8708 1 8713 8715
addS 1 0
law 8717
subst 8707 8709 177 8716 8718
refl 8348
law 8720
subst 8706 8348 177 8719 8721
subst 8702 8348 218 8704 8722
refl 8682
law 8724
subst 8701 177 218 8723 8725
subst 8685 8686 8681 8700 8726
subst 8684 8682 8681 8727 8725
+ 8485 1
+ 8487 5
= 8730 1
+ 8487 1
= 8732 8696
+ 8509 1
+ 51 8
= 8734 8735
all 8736
spec 23 51 510
spec 8737 104 8738
spec 8733 1 8739
subst 8731 8689 8681 8694 8740
= 8666 13
refl 8658
law 8743
subst 8742 8303 8485 8541 8744
subst 8667 8729 8681 8741 8745
subst 8667 8681 8682 8728 8746
subst 8676 177 5 8680 8747
subst 8667 127 17 8675 8748
mp 8659 8665 8749
intro 8750
mp 217 510 8751
intro 8752
gen 8753
mp 180 8664 8754
intro 8755
dne 8756
mp 8662 510 8757
intro 8758
= 104 1
= 104 105
subst 8629 1 0 510 8647
= 1 8525
add0 17
law 8764
refl 1392
law 8766
subst 8763 1392 17 8765 8767
subst 8761 0 1 8762 8768
subst 8760 25 5 510 8769
mp 37 510 8770
intro 8771
dne 8772
mp 8662 510 8773
intro 8774
mp 176 8759 8775
intro 8776
dne 8777
mp 8662 510 8778
intro 8779
gen 8780
mp 99 510 8781
intro 8782
dne 8783
intro 8784
intro 8785
gen 8786
gen 8787
mp 200 8657 8788
intro 8789
= 8 160
imp 8791 86
all 8792
imp 8793 86
imp 208 8794
all 8795
imp 190 8796
all 8797
imp 94 86
= 8 0
imp 8800 86
all 8801
imp 8802 86
imp 8799 8803
all 8804
ind 190
spec 94 1 510
mp 94 510 8807
intro 8808
dne 8809
intro 8810
gen 8811
mp 8805 8806 8812
= 25 8303
imp 8814 86
all 8815
imp 8816 86
= 8 212
imp 8818 86
all 8819
imp 8820 86
spec 167 1 510
spec 166 17 8822
imp 2532 86
= 8 119
imp 8825 86
all 8826
imp 8827 86
imp 8824 8828
spec 8829 1 510
= 213 5
imp 8831 86
all 8832
imp 8833 86
= 213 6
imp 8835 86
all 8836
imp 8837 86
imp 2532 8838
spec 167 17 510
spec 8839 1 8840
mp 113 8841 510
subst 8834 177 5 8680 8842
mp 8662 510 8843
intro 8844
mp 8633 8830 8845
mp 8637 8823 8846
subst 8821 177 5 8680 8847
mp 8817 510 8848
intro 8849
gen 8850
mp 180 8664 8851
intro 8852
dne 8853
mp 8794 510 8854
intro 8855
= 8 8303
imp 8857 86
all 8858
imp 8859 86
spec 94 6 510
subst 8860 0 1 8762 8861
mp 8794 510 8862
intro 8863
mp 176 8856 8864
intro 8865
dne 8866
intro 8867
gen 8868
intro 8869
gen 8870
mp 8798 8813 8871
mp 191 8790 8872
intro 8873
= 177 0
imp 8875 86
= 6 177
imp 8877 86
all 8878
imp 8879 86
imp 8876 8880
imp 182 8881
all 8882
= 0 0
imp 8884 86
= 0 177
imp 8886 86
all 8887
imp 8888 86
imp 8885 8889
ind 182
refl 0
law 8892
mp 8884 510 8893
intro 8894
dne 8895
intro 8896
mp 8890 8891 8897
= 177 177
spec 8878 1 510
refl 177
law 8901
mp 8899 8900 8902
intro 8903
intro 8904
intro 8905
gen 8906
mp 8883 8898 8907
mp 183 8874 8908
intro 8909
nz 1
law 8911
+ 5 177
= 8913 502
+ 1 6
= 8915 8708
= 6 0
imp 8916 8917
+ 1 160
= 8919 13
= 160 5
imp 8920 8921
all 8922
spec 46 177 510
spec 8923 0 8924
spec 8918 5 8925
+ 17 6
= 8927 1
+ 160 5
= 8929 1
subst 8930 5 502 1415 510
+ 51 13
= 1 8929
+ 51 17
+ 8934 5
= 8935 1
+ 51 18
= 8937 218
= 25 42
spec 15 5 510
spec 8939 1 8940
refl 8735
law 8942
subst 8938 8 13 8941 8943
+ 8934 1
+ 51 25
= 8945 8946
spec 8737 5 8738
spec 8947 1 8948
subst 8936 8735 8932 8944 8949
= 8929 13
= 160 1
spec 8939 51 8940
+ 17 51
= 1 8954
= 8954 1
s 1392
= 8957 177
refl 8710
law 8959
subst 8958 502 5 1412 8960
addS 5 0
law 8962
subst 8956 8710 6 8961 8963
refl 8705
law 8965
subst 8955 8705 6 8964 8966
subst 8952 8705 8509 8953 8967
refl 7
law 8969
subst 8951 6 8509 8968 8970
subst 8930 8734 8932 8950 8971
subst 8933 7 8932 8972 8970
+ 5 218
+ 17 8509
= 8975 1
+ 17 218
= 8977 8946
all 7496
spec 34 5 510
spec 8979 51 8980
spec 8978 1 8981
subst 8976 8735 8932 8944 8982
= 8927 25
refl 8913
law 8985
subst 8984 177 218 8723 8986
subst 8928 8974 8932 8983 8987
subst 8928 8932 7 8973 8988
subst 8928 7 502 8931 8989
mp 8914 8926 8990
mp 8875 8912 8991
mp 86 510 8992
intro 8993
gen 8994
mp 171 510 8995
intro 8996
dne 8997
intro 8998
gen 8999
mp 174 8910 9000
intro 9001
= 8658 160
imp 9003 86
all 9004
imp 9005 86
spec 9004 1 510
+ 8303 5
= 9008 177
= 1 127
refl 25
law 9011
subst 9010 25 5 510 9012
subst 8677 5 25 9013 8679
= 9008 1
+ 51 42
s 25
s 127
= 1 9018
= 9018 1
+ 42 51
+ 5 104
+ 9022 51
= 9023 1
+ 1 8934
= 8974 8735
spec 34 1 510
spec 33 51 9027
spec 9026 17 9028
+ 1 8954
+ 5 8520
= 9031 8
spec 7363 51 7364
refl 9030
law 9034
subst 9032 8954 8934 9033 9035
+ 9022 1
= 9037 7495
spec 22 17 7487
spec 9038 51 9039
subst 9024 9030 9025 9036 9040
subst 9024 9025 9016 9029 9041
s 42
= 1 9023
+ 42 0
s 9045
+ 9022 0
s 9047
= 9048 177
add0 42
law 9050
refl 9046
law 9052
subst 9049 9045 42 9051 9053
addS 42 0
law 9055
subst 9024 9046 9043 9054 9056
refl 9021
law 9058
subst 9044 9021 9043 9057 9059
= 9018 177
spec 7363 1 7364
refl 9017
law 9063
subst 9061 25 42 9062 9064
subst 9020 9043 9021 9060 9065
subst 9020 9021 9016 9042 9066
subst 9019 9017 9016 9067 9064
+ 8485 5
= 9069 1
+ 51 127
= 9071 218
refl 8946
law 9073
subst 9072 25 42 9062 9074
= 8729 8689
spec 8737 17 8738
spec 9076 1 9077
subst 9070 8946 9016 9075 9078
= 9008 13
= 8303 1
= 1 8520
= 8520 1
= 8526 177
refl 8957
law 9085
subst 9084 1392 17 8765 9086
addS 17 0
law 9088
subst 9083 8957 160 9087 9089
refl 8954
law 9091
subst 9082 8954 160 9090 9092
subst 9081 8954 8934 9033 9093
refl 161
law 9095
subst 9080 160 8934 9094 9096
subst 9015 8945 9016 9079 9097
subst 9015 9016 9017 9068 9098
subst 9009 25 5 9014 9099
mp 162 9007 9100
intro 9101
mp 9006 510 9102
intro 9103
gen 9104
mp 99 510 9105
intro 9106
dne 9107
intro 9108
gen 9109
gen 9110
mp 168 9002 9111
intro 9112
spec 122 1 510
+ 105 5
= 9115 18
= 7509 105
= 297 104
imp 9117 9118
= 251 8
= 250 5
imp 9120 9121
all 9122
spec 40 105 510
spec 9123 17 9124
spec 9119 5 9125
= 7846 1
+ 1 9022
+ 125 5
= 1 9129
= 9129 1
+ 7343 5
= 9132 1
+ 5 308
spec 8979 1 8980
spec 32 104 9135
+ 17 297
= 9137 25
refl 7495
law 9139
subst 9138 105 308 7328 9140
+ 7343 1
= 9142 7647
spec 7372 104 7373
spec 9143 1 9144
subst 9133 7495 9134 9141 9145
subst 9133 9134 9128 9136 9146
= 9129 13
spec 7158 5 7159
refl 151
law 9150
subst 9148 127 9022 9149 9151
subst 9131 9037 9128 9147 9152
subst 9130 151 9128 9153 9151
+ 308 5
= 7258 1
+ 1 127
= 7349 8
refl 9157
law 9159
subst 9158 127 9022 9149 9160
+ 6950 1
= 9162 7278
spec 22 104 7487
spec 9163 5 9164
subst 9156 9157 9128 9161 9165
= 7846 42
refl 9115
law 9168
subst 9167 105 308 7328 9169
subst 9127 9155 9128 9166 9170
subst 9127 9128 151 9154 9171
subst 9127 151 18 510 9172
mp 9116 9126 9173
mp 106 9114 9174
intro 9175
mp 124 510 9176
intro 9177
gen 9178
mp 154 510 9179
intro 9180
dne 9181
intro 9182
gen 9183
gen 9184
gen 9185
mp 159 9113 9186
intro 9187
= 8427 138
imp 9189 86
all 9190
imp 9191 86
= 8439 375
imp 9193 86
all 9194
imp 9195 86
+ 1610 317
+ 375 9197
= 9198 138
spec 9194 9197 510
+ 1612 61
+ 578 9201
= 9202 1631
= 1 240
+ 273 17
= 1 9205
refl 7288
law 9207
subst 9206 7288 119 510 9208
refl 119
law 9210
subst 9204 119 7288 9209 9211
* 9205 5
+ 1612 9213
+ 578 9214
* 9205 1
= 9215 9216
subst 7335 105 17 510 7337
subst 8668 17 105 9218 8674
= 9215 1
+ 1610 2596
+ 2048 9221
+ 61 9222
* 7288 105
* 9205 297
= 1 9225
= 9225 1
+ 5 240
* 9228 308
+ 17 273
* 9230 6950
= 9231 1
+ 61 1610
+ 2048 2596
+ 9233 9234
+ 1615 1612
+ 2050 2624
+ 9236 9237
= 9238 1
+ 1610 9234
+ 61 9240
+ 1612 9237
+ 1615 9242
= 9243 6959
+ 1612 2875
+ 2050 8343
= 9245 9246
+ 2596 8
+ 2596 1
+ 5 9249
= 9248 9250
all 9251
spec 34 1610 510
spec 9252 2048 9253
spec 9247 2596 9254
refl 9241
law 9256
subst 9244 9240 9222 9255 9257
+ 9236 1
+ 1615 8343
= 9259 9260
+ 1583 5
+ 9262 1
+ 1583 8
= 9263 9264
all 9265
spec 23 61 510
spec 9266 1610 9267
spec 9261 9234 9268
subst 9239 9241 9223 9258 9269
* 5 308
* 240 308
+ 9271 9272
* 17 6950
* 273 6950
+ 9274 9275
= 9276 1
+ 9233 9272
+ 9236 9275
= 9279 9259
= 9275 1
+ 2072 375
+ 360 578
= 9283 1
+ 2048 375
+ 2050 578
= 9286 2875
refl 9285
law 9288
subst 9287 375 2596 4579 9289
+ 1 578
= 9283 9291
refl 9282
law 9293
subst 9292 2072 2048 2078 9294
subst 9284 9285 9234 9290 9295
* 273 8
+ 360 1888
= 9297 9298
* 356 8
+ 357 1512
= 9300 9301
all 9302
spec 71 240 510
spec 9303 1 9304
spec 9299 104 9305
subst 9281 9282 9234 9296 9306
refl 9278
law 9308
subst 9280 9272 9234 9307 9309
+ 1 9275
= 9276 9311
= 9274 1
+ 56 1610
+ 66 1612
= 9315 8344
refl 9314
law 9317
subst 9316 56 61 2109 9318
* 104 8
+ 140 319
= 9320 9321
all 9322
spec 71 5 510
spec 9323 1 9324
spec 69 104 9325
subst 9313 9314 9233 9319 9326
refl 9273
law 9328
subst 9312 9271 9233 9327 9329
subst 9277 9278 9235 9310 9330
* 9230 1
+ 67 1888
= 9332 9333
spec 6976 240 6977
spec 9334 308 9335
subst 9232 9273 9235 9331 9336
subst 9232 9235 9223 9270 9337
* 9228 105
* 9230 297
= 9340 9332
refl 9339
law 9342
subst 9341 105 308 7328 9343
* 1 297
= 9225 9345
spec 7479 5 7480
refl 9224
law 9348
subst 9346 7288 9228 9347 9349
subst 9227 9339 9229 9344 9350
subst 9227 9229 9223 9338 9351
subst 9226 9224 9223 9352 9349
+ 2048 1610
+ 61 9354
+ 2596 9355
+ 2050 1612
+ 1615 9357
+ 2624 9358
= 9359 1
+ 2596 9354
+ 61 9361
+ 2624 9357
+ 1615 9363
= 9364 6959
= 9363 1
+ 2596 1610
+ 2048 9367
+ 2624 1612
+ 2050 9369
= 9370 2875
+ 2624 1
+ 1 2624
= 9372 9373
spec 15 2596 510
spec 9374 1610 9375
refl 9368
law 9377
subst 9371 9367 9221 9376 9378
+ 2624 2875
+ 2050 9372
= 9380 9381
+ 4615 8
+ 4615 1
+ 5 9384
= 9383 9385
all 9386
spec 34 2596 510
spec 9387 2048 9388
spec 9382 1610 9389
subst 9366 9368 9222 9379 9390
refl 9362
law 9392
subst 9365 9361 9222 9391 9393
+ 2624 6959
+ 1615 9372
= 9395 9396
spec 9387 61 9388
spec 9397 9354 9398
subst 9360 9362 9223 9394 9399
* 7288 1
+ 1610 9401
+ 2596 9402
+ 2624 9214
= 9404 9372
= 9214 1
+ 61 2048
+ 1610 9407
+ 1615 2050
+ 1612 9409
= 9410 1
+ 1610 2048
+ 61 9412
+ 1612 2050
+ 1615 9414
= 9415 6959
spec 8345 2048 8346
refl 9413
law 9418
subst 9416 9412 9354 9417 9419
+ 1612 6959
= 9421 9260
spec 9252 61 9253
spec 9422 2048 9423
subst 9411 9413 9355 9420 9424
= 9214 8343
= 9213 1
* 9228 1
* 9230 5
= 9429 1
+ 56 2072
+ 66 360
= 9432 1
+ 61 2072
+ 1615 360
= 9435 6959
refl 9434
law 9437
subst 9436 2072 2048 2078 9438
+ 1 360
= 9432 9440
refl 9431
law 9442
subst 9441 56 61 2109 9443
subst 9433 9434 9407 9439 9444
spec 9334 1 9335
subst 9430 9431 9407 9445 9446
= 9213 61
refl 9401
law 9449
subst 9448 7288 9228 9347 9450
subst 9427 9428 9407 9447 9451
refl 9402
law 9453
subst 9426 9401 9407 9452 9454
subst 9406 9408 9355 9425 9455
refl 9403
law 9457
subst 9405 9402 9355 9456 9458
+ 1 9214
= 9215 9460
+ 375 9402
refl 9462
law 9463
subst 9461 375 2596 4579 9464
subst 9220 9403 9356 9459 9465
subst 9220 9356 9223 9400 9466
subst 9220 9223 9224 9353 9467
subst 9217 105 17 9219 9468
subst 9203 7288 119 9212 9469
mp 9199 9200 9470
intro 9471
mp 9196 510 9472
intro 9473
gen 9474
mp 108 510 9475
intro 9476
dne 9477
mp 9192 510 9478
intro 9479
gen 9480
mp 123 510 9481
intro 9482
dne 9483
intro 9484
intro 9485
gen 9486
gen 9487
gen 9488
gen 9489
mp 150 9188 9490
intro 9491
+ 7350 1
= 9493 125
imp 9494 86
all 9495
imp 9496 86
+ 7701 1
= 9498 7350
imp 9499 86
all 9500
imp 9501 86
+ 7350 8
= 9503 125
spec 9500 8 510
+ 7701 18
= 9506 308
+ 9205 1
= 9506 9508
= 9506 1
+ 5 7631
+ 1 9511
+ 7288 105
+ 9205 297
= 1 9514
= 9514 1
+ 9228 308
+ 9230 6950
= 9518 1
+ 5 7691
spec 32 7631 9135
+ 5 7694
+ 17 7696
= 9523 25
refl 9522
law 9525
subst 9524 7694 7691 7715 9526
+ 9230 1
+ 17 7319
= 9528 9529
spec 7372 240 7373
spec 9530 308 9531
subst 9519 9522 9520 9527 9532
subst 9519 9520 9512 9521 9533
+ 9228 105
+ 9230 297
= 9536 9528
refl 9535
law 9538
subst 9537 105 308 7328 9539
= 9514 7675
refl 9513
law 9542
subst 9541 7288 9228 9347 9543
subst 9516 9535 9517 9540 9544
subst 9516 9517 9512 9534 9545
subst 9515 9513 9512 9546 9543
+ 7631 13
+ 119 273
+ 9549 307
= 9550 1
+ 1 9228
+ 104 9552
+ 5 9230
+ 119 9554
= 9555 1
+ 104 9228
+ 1 9557
+ 119 9230
+ 5 9559
= 9560 8
spec 7648 240 7649
refl 9558
law 9563
subst 9561 9557 9511 9562 9564
spec 7279 9228 7285
subst 9556 9558 9512 9565 9566
+ 240 13
+ 104 9568
+ 273 307
+ 119 9570
= 9571 120
= 9570 1
+ 1 7288
+ 5 9205
= 9575 8
refl 9574
law 9577
subst 9576 7288 9228 9347 9578
spec 7321 5 7713
subst 9573 9574 9552 9579 9580
refl 9569
law 9582
subst 9572 9568 9552 9581 9583
+ 9549 1
+ 119 7319
= 9585 9586
spec 7299 240 7300
spec 9587 13 9588
subst 9551 9569 9553 9584 9589
subst 9551 9553 9512 9567 9590
+ 7631 8
+ 9549 18
= 9593 9585
refl 9592
law 9595
subst 9594 8 13 8941 9596
+ 1 18
= 9506 9598
refl 9503
law 9600
subst 9599 7350 7631 7704 9601
subst 9510 9592 9548 9597 9602
subst 9510 9548 9512 9591 9603
subst 9510 9512 9513 9547 9604
subst 9509 105 17 9219 9605
subst 9507 7288 119 9212 9606
mp 9504 9505 9607
intro 9608
mp 9502 510 9609
intro 9610
gen 9611
mp 108 510 9612
intro 9613
dne 9614
mp 9497 510 9615
intro 9616
gen 9617
mp 123 510 9618
intro 9619
dne 9620
intro 9621
intro 9622
gen 9623
gen 9624
gen 9625
gen 9626
mp 137 9492 9627
intro 9628
= 120 17
imp 9630 86
all 9631
imp 9632 86
= 296 104
imp 9634 86
all 9635
imp 9636 86
= 7277 17
spec 9635 8 510
+ 240 18
= 9640 1
= 9640 13
= 1 119
= 1 250
refl 297
law 9645
subst 9644 297 104 510 9646
refl 104
law 9648
subst 9643 104 297 9647 9649
+ 1 6950
+ 250 5
= 1 9652
= 9652 1
+ 335 5
= 9655 1
+ 5 7157
spec 32 119 9135
+ 17 7288
= 9659 25
refl 7278
law 9661
subst 9660 120 7157 7291 9662
spec 7369 1 7374
subst 9656 7278 9657 9663 9664
subst 9656 9657 9651 9658 9665
= 9652 13
refl 7509
law 9668
subst 9667 297 6950 6985 9669
subst 9654 9162 9651 9666 9670
subst 9653 7509 9651 9671 9669
+ 119 13
+ 240 307
= 9674 1
+ 5 250
= 9676 8
refl 7675
law 9678
subst 9677 297 6950 6985 9679
spec 7282 5 7324
subst 9675 7675 9651 9680 9681
= 9640 296
refl 7277
law 9684
subst 9683 8 13 8941 9685
subst 9641 9673 9651 9682 9686
subst 9641 9651 7509 9672 9687
subst 9642 297 104 9650 9688
subst 9641 105 17 9219 9689
mp 9638 9639 9690
intro 9691
mp 9637 510 9692
intro 9693
gen 9694
mp 108 510 9695
intro 9696
dne 9697
mp 9633 510 9698
intro 9699
gen 9700
mp 108 510 9701
intro 9702
dne 9703
intro 9704
intro 9705
gen 9706
gen 9707
gen 9708
mp 118 9629 9709
intro 9710
= 502 1
spec 98 0 510
subst 1407 5 1 510 1412
mp 9712 9713 9714
intro 9715
intro 9716
gen 9717
gen 9718
mp 103 9711 9719
intro 9720
spec 92 1 510
mp 3 9722 1408
intro 9723
gen 9724
mp 95 9721 9725
intro 9726
= 8708 1
spec 87 0 510
mp 9728 9729 8713
intro 9730
gen 9731
mp 90 9727 9732
intro 9733
* 66 177
* 5 177
* 17 9736
= 9735 9737
imp 81 9738
all 9739
* 56 0
* 1 0
* 5 9742
= 9741 9743
ind 81
* 66 0
= 9746 1
= 0 1
* 5 0
* 17 0
= 9750 67
= 1 9749
mul0 1
law 9753
refl 9742
law 9755
subst 9752 9742 0 9754 9756
refl 9749
law 9758
subst 9751 0 9742 9757 9759
= 1 9750
mul0 5
law 9762
subst 9761 9749 0 9763 9759
subst 9748 9749 9743 9760 9764
mul0 56
law 9766
subst 9747 0 9743 9765 9767
mp 9744 9745 9768
* 428 6
= 9770 1
+ 79 66
+ 1571 428
= 9773 1
+ 80 66
* 104 66
+ 9776 428
= 9777 1
+ 56 5
* 17 9779
+ 66 17
* 104 9781
= 9782 319
* 17 6
= 1 9784
mulS 5 1
law 9786
refl 9736
law 9788
subst 9785 9736 9779 9787 9789
refl 9780
law 9791
subst 9783 9779 9736 9790 9792
= 1 9782
+ 66 1
* 104 9795
+ 9776 319
= 9796 9797
* 119 8
+ 244 317
= 9799 9800
all 9801
spec 71 17 510
spec 9802 56 9803
spec 9798 5 9804
subst 9794 9780 9775 9805 9792
subst 9778 9780 9737 9793 9806
+ 1 428
= 9773 9808
refl 9772
law 9810
subst 9809 79 80 510 9811
subst 9774 9775 9737 9807 9812
mulS 66 1
law 9814
subst 9771 9772 9737 9813 9815
intro 9816
gen 9817
mp 9740 9769 9818
gen 9819
gen 9820
mp 84 9734 9821
intro 9822
* 315 5
= 9824 1
* 1 18
* 5 315
= 9827 1
+ 1710 61
+ 1610 1615
= 9830 1
+ 67 61
+ 140 1615
+ 140 1
= 9833 9834
spec 63 1 510
spec 62 5 9836
refl 9832
law 9838
subst 9835 61 56 9837 9839
+ 1 1615
= 9830 9841
spec 62 17 9836
refl 9829
law 9844
subst 9842 1710 67 9843 9845
subst 9831 9832 74 9840 9846
* 5 105
+ 1610 56
= 9848 9849
spec 71 1 510
spec 70 17 9851
spec 9850 5 9852
subst 9828 9829 74 9847 9853
* 1 315
= 7049 9855
spec 63 18 510
spec 9856 1 9857
subst 9825 9826 74 9854 9858
gen 9859
gen 9860
gen 9861
mp 78 9823 9862
intro 9863
* 17 8913
* 17 177
+ 66 9866
= 9865 9867
imp 69 9868
all 9869
* 5 8708
+ 56 9749
= 9871 9872
ind 69
* 17 502
= 9875 1
= 66 1
+ 56 0
+ 66 0
= 9879 9795
refl 9878
law 9881
subst 9880 0 9749 9764 9882
= 1 9879
add0 56
law 9885
subst 9884 9878 56 9886 9882
subst 9877 9878 9872 9883 9887
= 9875 67
refl 9871
law 9890
subst 9889 8708 1 8713 9891
subst 9876 56 9872 9888 9892
mp 9873 9874 9893
* 104 8927
= 9895 1
* 17 9
s 18
* 104 9898
= 9899 1
+ 65 17
* 104 18
+ 9902 104
= 9903 1
+ 68 17
+ 428 140
+ 9906 104
= 9907 1
+ 67 17
+ 66 9909
+ 140 104
+ 428 9911
+ 428 1
= 9912 9913
* 104 6
= 1 9915
mulS 17 1
law 9917
refl 9866
law 9919
subst 9916 9866 9909 9918 9920
refl 9910
law 9922
subst 9914 9909 9866 9921 9923
+ 9906 1
+ 428 9834
= 9925 9926
+ 369 5
+ 9928 1
+ 369 8
= 9929 9930
all 9931
spec 23 66 510
spec 9932 67 9933
spec 9927 17 9934
subst 9908 9910 9867 9924 9935
= 9903 308
refl 9901
law 9938
subst 9937 65 68 510 9939
subst 9904 9905 9867 9936 9940
mulS 17 8
law 9942
subst 9900 9901 9867 9941 9943
= 9895 319
addS 5 1
law 9946
refl 9865
law 9948
subst 9945 8913 9 9947 9949
subst 9896 9897 9867 9944 9950
intro 9951
gen 9952
mp 9870 9894 9953
gen 9954
gen 9955
mp 72 9864 9956
intro 9957
* 177 5
= 9736 9959
imp 62 9960
all 9961
= 9742 48
ind 62
= 9749 1
* 0 5
= 1 9966
spec 49 1 510
refl 48
law 9969
subst 9967 48 0 9968 9970
subst 9965 0 48 9971 9754
mp 9963 9964 9972
= 9784 1
= 9781 1
+ 61 5
* 6 17
= 1 9977
spec 59 1 510
spec 58 5 9979
refl 9959
law 9981
subst 9978 9959 9976 9980 9982
= 9781 42
refl 9779
law 9985
subst 9984 56 61 510 9986
subst 9975 9976 9959 9983 9987
subst 9974 9779 9959 9988 9787
intro 9989
gen 9990
mp 9962 9973 9991
gen 9992
mp 64 9958 9993
intro 9994
* 6 177
+ 9736 177
= 9996 9997
imp 58 9998
all 9999
* 177 0
+ 9742 0
= 10001 10002
ind 58
* 6 0
= 10005 1
+ 9749 0
= 1 10007
add0 9742
law 10009
refl 10002
law 10011
subst 10008 10002 9742 10010 10012
subst 9748 9742 10002 10013 9757
mul0 177
law 10015
subst 10006 0 10002 10014 10016
mp 10003 10004 10017
* 160 6
= 10019 1
+ 55 6
* 160 5
+ 10022 160
= 10023 1
+ 57 6
+ 66 5
+ 10026 160
= 10027 1
+ 57 5
s 10029
+ 10026 17
s 10031
= 10032 1
+ 9779 1
s 10034
+ 9781 5
s 10036
= 10037 1
+ 9779 177
+ 9781 6
= 10040 8915
refl 10039
law 10042
subst 10041 9779 9736 9790 10043
= 1 10040
addS 9779 1
law 10046
subst 10045 10039 10035 10047 10043
subst 10038 10039 9997 10044 10048
= 10032 177
+ 10026 1
+ 9795 5
= 10051 10052
+ 428 5
+ 10054 1
+ 9913 5
= 10055 10056
all 10057
spec 29 56 510
spec 10058 1 10059
spec 10053 5 10060
refl 10030
law 10062
subst 10050 10029 10034 10061 10063
subst 10033 10035 9997 10049 10064
addS 57 5
law 10066
subst 10028 10030 9997 10065 10067
= 10023 8919
refl 10021
law 10070
subst 10069 55 57 510 10071
subst 10024 10025 9997 10068 10072
mulS 6 1
law 10074
subst 10020 10021 9997 10073 10075
intro 10076
gen 10077
mp 10000 10018 10078
gen 10079
mp 60 9995 10080
intro 10081
* 51 177
= 10083 177
imp 53 10084
all 10085
* 51 0
= 10087 0
ind 53
mul0 51
law 10090
mp 10088 10089 10091
* 51 6
= 10093 1
+ 52 51
+ 8490 51
= 10096 1
+ 52 0
s 10098
+ 8490 0
s 10100
= 10101 1
s 52
s 8490
= 10104 177
refl 10103
law 10106
subst 10105 52 1 510 10107
= 10101 177
add0 52
law 10110
refl 10099
law 10112
subst 10109 10098 52 10111 10113
subst 10102 10103 177 10108 10114
addS 52 0
law 10116
subst 10097 10099 177 10115 10117
mulS 51 1
law 10119
subst 10094 10095 177 10118 10120
intro 10121
gen 10122
mp 10086 10092 10123
mp 54 10082 10124
intro 10125
* 0 177
= 10127 0
imp 49 10128
all 10129
* 0 0
= 10131 0
ind 49
mul0 0
law 10134
mp 10132 10133 10135
* 0 6
= 10137 1
+ 48 0
+ 9966 0
= 10140 1
add0 48
law 10142
subst 10141 48 0 510 10143
mulS 0 1
law 10145
subst 10138 10139 0 10144 10146
intro 10147
gen 10148
mp 10130 10136 10149
mp 50 10126 10150
intro 10151
= 105 25
= 104 17
imp 10153 10154
= 120 8
= 119 5
imp 10156 10157
all 10158
spec 40 17 510
spec 10159 5 10160
spec 10155 1 10161
= 127 1
= 9022 1
spec 14 5 8703
subst 10164 13 8 10165 510
subst 10163 42 8 10166 9062
mp 36 10162 10167
intro 10168
gen 10169
gen 10170
gen 10171
mp 47 10152 10172
intro 10173
+ 17 177
= 10175 8913
imp 10176 37
imp 38 10177
all 10178
= 502 8708
imp 10180 96
ind 38
subst 1407 8708 1 8713 510
subst 1394 502 1 10183 1415
intro 10184
mp 10181 10182 10185
= 9017 9
inj 25 8
law 10188
+ 104 6
= 10190 1
subst 10191 8913 9 9947 510
= 1 10190
addS 17 1
law 10194
refl 10175
law 10196
subst 10193 10175 9017 10195 10197
subst 9020 10175 9 10192 10198
mp 10187 10189 10199
mp 36 510 10200
intro 10201
intro 10202
gen 10203
mp 10179 10186 10204
gen 10205
gen 10206
mp 41 10174 10207
intro 10208
+ 104 18
= 10210 1
+ 315 5
= 10212 1
+ 307 1
+ 7126 1
+ 17 105
= 10215 10216
spec 7372 17 7373
spec 10217 1 10218
= 10212 13
refl 19
law 10221
subst 10220 18 307 7365 10222
subst 10213 10214 31 10219 10223
= 1 10212
+ 315 1
+ 104 25
= 10226 10227
spec 7511 5 7512
spec 10228 1 10229
subst 10225 19 20 10230 10222
subst 10211 19 31 10224 10231
gen 10232
gen 10233
gen 10234
mp 35 10209 10235
intro 10236
+ 17 13
+ 127 17
= 1 10239
spec 7511 1 7512
spec 7371 5 10241
refl 26
law 10243
subst 10240 26 10238 10242 10244
= 10210 105
refl 20
law 10247
subst 10246 8 13 8941 10248
subst 10211 10238 26 10245 10249
subst 10213 20 26 10250 10230
gen 10251
gen 10252
gen 10253
mp 30 10237 10254
intro 10255
+ 18 177
+ 17 8913
= 10257 10258
imp 21 10259
all 10260
+ 8 0
+ 5 8708
= 10262 10263
ind 21
+ 18 0
= 10266 1
= 18 25
= 1 502
refl 8708
law 10270
subst 10269 8708 1 8713 10271
refl 8
law 10273
subst 10268 1 8708 10272 10274
add0 8
law 10276
subst 10267 8 10263 10275 10277
mp 10264 10265 10278
+ 315 6
= 10280 1
s 19
s 10212
= 10283 1
s 20
s 10210
= 10286 1
+ 17 9
+ 104 9898
= 10289 105
= 1 8927
subst 10291 8913 9 9947 8986
refl 10288
law 10293
subst 10290 9 8913 10292 10294
= 1 10289
addS 17 8
law 10297
subst 10296 10288 10285 10298 10294
subst 10287 10288 10258 10295 10299
= 10283 177
refl 10282
law 10302
subst 10301 19 20 510 10303
subst 10284 10285 10258 10300 10304
addS 18 1
law 10306
subst 10281 10282 10258 10305 10307
intro 10308
gen 10309
mp 10261 10279 10310
gen 10311
gen 10312
mp 24 10256 10313
intro 10314
+ 177 5
= 8913 10316
imp 14 10317
all 10318
= 8708 2
ind 14
+ 0 5
= 1 10322
refl 2
law 10324
subst 10323 2 1 1408 10325
subst 9712 1 2 10326 8713
mp 10320 10321 10327
= 9898 1
s 13
+ 6 17
= 1 10331
spec 11 1 510
spec 10 5 10333
refl 10316
law 10335
subst 10332 10316 10330 10334 10336
= 9898 177
refl 9
law 10339
subst 10338 8 13 510 10340
subst 10329 10330 10316 10337 10341
subst 8928 9 10316 10342 9947
intro 10343
gen 10344
mp 10319 10328 10345
gen 10346
mp 16 10315 10347
intro 10348
+ 6 177
s 8913
= 10350 10351
imp 10 10352
all 10353
+ 177 0
= 10355 8709
ind 10
+ 6 0
= 10358 1
subst 8877 1 8708 10272 8902
add0 177
law 10361
subst 10359 177 8709 10360 10362
mp 10356 10357 10363
+ 160 6
= 10365 1
s 7
s 8929
= 10368 1
s 9
s 9898
= 10371 177
refl 10370
law 10373
subst 10372 9 8913 10292 10374
= 10368 177
refl 10367
law 10377
subst 10376 7 9 510 10378
subst 10369 10370 10351 10375 10379
addS 6 1
law 10381
subst 10366 10367 10351 10380 10382
intro 10383
gen 10384
mp 10354 10364 10385
gen 10386
mp 12 10349 10387
intro 10388
+ 0 177
= 10390 177
imp 3 10391
all 10392
+ 0 0
= 10394 0
ind 3
add0 0
law 10397
mp 10395 10396 10398
+ 0 6
= 10400 1
s 2
s 10322
= 10403 177
refl 10402
law 10405
subst 10404 2 1 510 10406
addS 0 1
law 10408
subst 10401 10402 177 10407 10409
intro 10410
gen 10411
mp 10393 10399 10412
mp 4 10389 10413"
run_cmd PeanisMeta.Checked.install ``target ``certificate `WeakMulReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ WeakMulKernel.Derives .pa [] target :=
  (WeakMulKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : WeakMulKernel.Env) : WeakMulKernel.Holds ρ target :=
  WeakMulKernel.accept_sound verified ρ
theorem paConsistent : ¬ WeakMulKernel.Derives .pa [] .bot := WeakMulKernel.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n9) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n10) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n11) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n12) → False)) → False) → (((∀ n14 : Nat, ((((Nat.succ 0) + n14) = n13) → False)) → False) → (((∀ n14 : Nat, (((((n0 * n10) + (n3 * n9)) + n14) = ((n1 * n10) + (n2 * n9))) → False)) → False) → ((((n5 * (n9 * n11)) + ((n1 * n4) * n12)) = ((n6 * (n9 * n11)) + ((n0 * n4) * n12))) → ((((n7 * (n10 * n11)) + ((n3 * n4) * n13)) = ((n8 * (n10 * n11)) + ((n2 * n4) * n13))) → ((∀ n14 : Nat, (((((n5 * n13) + (n8 * n12)) + n14) = ((n6 * n13) + (n7 * n12))) → False)) → False))))))))))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n6) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n7) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n8) → False)) → False) → (((∀ n9 : Nat, (((((n0 * n7) + (n3 * n6)) + n9) = ((n1 * n7) + (n2 * n6))) → False)) → False) → (((∀ n9 : Nat, (((((n2 * n8) + (n5 * n7)) + n9) = ((n3 * n8) + (n4 * n7))) → False)) → False) → ((∀ n9 : Nat, (((((n0 * n8) + (n5 * n6)) + n9) = ((n1 * n8) + (n4 * n6))) → False)) → False))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 + 0) = (0 + n1)) → (n0 = n1)))) → False)) → False) → False)) → False) :=
  WeakMulKernel.export_negative verified WeakMulKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n9)) → ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n10)) → ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n11)) → ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n12)) → ((∃ n14 : Nat, (((Nat.succ 0) + n14) = n13)) → ((∃ n14 : Nat, ((((n0 * n10) + (n3 * n9)) + n14) = ((n1 * n10) + (n2 * n9)))) → ((((n5 * (n9 * n11)) + ((n1 * n4) * n12)) = ((n6 * (n9 * n11)) + ((n0 * n4) * n12))) → ((((n7 * (n10 * n11)) + ((n3 * n4) * n13)) = ((n8 * (n10 * n11)) + ((n2 * n4) * n13))) → (∃ n14 : Nat, ((((n5 * n13) + (n8 * n12)) + n14) = ((n6 * n13) + (n7 * n12)))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n6)) → ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n7)) → ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n8)) → ((∃ n9 : Nat, ((((n0 * n7) + (n3 * n6)) + n9) = ((n1 * n7) + (n2 * n6)))) → ((∃ n9 : Nat, ((((n2 * n8) + (n5 * n7)) + n9) = ((n3 * n8) + (n4 * n7)))) → (∃ n9 : Nat, ((((n0 * n8) + (n5 * n6)) + n9) = ((n1 * n8) + (n4 * n6)))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (((n0 + 0) = (0 + n1)) → (n0 = n1)))))) :=
  WeakMulKernel.export_correct verified WeakMulKernel.emptyEnv em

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
end WeakMulReplay
