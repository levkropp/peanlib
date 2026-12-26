-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact FMultReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace FMultKernel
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

end FMultKernel



namespace FMultKernel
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

end FMultKernel



namespace FMultKernel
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

end FMultKernel



namespace FMultKernel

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

end FMultKernel



namespace FMultKernel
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

end FMultKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace FMultKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``FMultKernel.Term.var
  | "z" => some ``FMultKernel.Term.zero
  | "s" => some ``FMultKernel.Term.succ
  | "+" => some ``FMultKernel.Term.add
  | "*" => some ``FMultKernel.Term.mul
  | "bot" => some ``FMultKernel.Form.bot
  | "=" => some ``FMultKernel.Form.eq
  | "in" => some ``FMultKernel.Form.mem
  | "imp" => some ``FMultKernel.Form.imp
  | "all" => some ``FMultKernel.Form.allN
  | "allS" => some ``FMultKernel.Form.allS
  | "refl" => some ``FMultKernel.Law.refl
  | "inj" => some ``FMultKernel.Law.injective
  | "nz" => some ``FMultKernel.Law.nonzero
  | "add0" => some ``FMultKernel.Law.addZero
  | "addS" => some ``FMultKernel.Law.addSucc
  | "mul0" => some ``FMultKernel.Law.mulZero
  | "mulS" => some ``FMultKernel.Law.mulSucc
  | "?" => some ``FMultKernel.Proof.hole
  | "hyp" => some ``FMultKernel.Proof.hyp
  | "law" => some ``FMultKernel.Proof.law
  | "intro" => some ``FMultKernel.Proof.intro
  | "mp" => some ``FMultKernel.Proof.app
  | "dne" => some ``FMultKernel.Proof.dne
  | "gen" => some ``FMultKernel.Proof.genN
  | "genS" => some ``FMultKernel.Proof.genS
  | "spec" => some ``FMultKernel.Proof.specN
  | "specS" => some ``FMultKernel.Proof.specS
  | "subst" => some ``FMultKernel.Proof.subst
  | "ind" => some ``FMultKernel.Proof.ind
  | "comp" => some ``FMultKernel.Proof.comp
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

end FMultKernel.Export



namespace FMultMeta.Direct
open FMultKernel Lean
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
  | term (t : FMultKernel.Term)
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

def termM : FMultKernel.Term → M Expr
  | .var n => do aM ``FMultKernel.Term.var #[← natM n]
  | .zero => cM ``FMultKernel.Term.zero
  | .succ x => do aM ``FMultKernel.Term.succ #[← termM x]
  | .add x y => do aM ``FMultKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``FMultKernel.Term.mul #[← termM x,← termM y]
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

end FMultMeta.Direct

open FMultKernel Lean
namespace FMultMeta.Checked
open FMultMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (FMultKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : FMultKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : FMultKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end FMultMeta.Checked

namespace FMultMeta.Checked
open FMultKernel Lean Direct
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
end FMultMeta.Checked



namespace FMultReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : FMultKernel.Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
s 25
= 24 26
imp 27 9
all 28
imp 29 9
s 5
+ 31 3
v n3
* 23 33
s 34
= 32 35
imp 36 9
all 37
imp 38 9
v n4
* 3 35
+ 41 5
= 40 42
imp 43 9
all 44
imp 45 9
imp 46 9
imp 39 47
imp 48 9
v n8
* 5 50
s 51
+ 52 3
s 23
* 54 33
s 55
= 53 56
imp 57 9
all 58
imp 59 9
* 3 56
+ 61 51
= 40 62
imp 63 9
all 64
imp 65 9
imp 66 9
imp 60 67
imp 68 9
imp 49 69
imp 30 70
all 71
all 72
s 33
+ 74 3
s 40
s 76
* 77 5
s 78
= 75 79
imp 80 9
all 81
imp 82 9
* 3 79
+ 84 33
= 13 85
imp 86 9
all 87
imp 88 9
imp 89 9
imp 83 90
imp 91 9
imp 92 9
imp 73 93
imp 94 9
imp 95 9
imp 22 96
imp 97 9
imp 98 9
all 99
imp 100 9
imp 101 9
all 102
imp 103 9
* 5 3
= 105 33
imp 106 9
all 107
imp 108 9
imp 109 9
imp 110 9
imp 104 111
imp 112 9
imp 113 9
all 114
imp 115 9
imp 116 9
all 117
imp 118 9
= 5 1
imp 120 9
+ 1 3
= 122 5
imp 123 9
all 124
imp 125 9
imp 126 9
imp 121 127
imp 128 9
imp 119 129
imp 129 119
imp 131 9
imp 130 132
imp 133 9
all 134
all 135
= 13 1
imp 137 9
= 122 13
imp 139 9
all 140
imp 141 9
v n7
* 5 143
s 144
+ 145 3
= 146 56
imp 147 9
all 148
imp 149 9
+ 61 144
= 40 151
imp 152 9
all 153
imp 154 9
imp 155 9
imp 150 156
imp 157 9
imp 49 158
imp 30 159
all 160
all 161
imp 162 93
imp 163 9
imp 164 9
imp 22 165
imp 166 9
imp 167 9
all 168
imp 169 9
imp 170 9
all 171
imp 172 9
= 105 13
imp 174 9
all 175
imp 176 9
imp 177 9
imp 173 178
imp 142 179
imp 138 180
all 181
all 182
all 183
imp 184 9
imp 136 185
imp 186 9"
noncomputable def certificate : FMultKernel.Proof :=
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
= 55 5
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
s 51
+ 346 1
* 51 5
s 348
= 347 349
imp 350 89
all 351
imp 352 89
* 1 349
+ 354 51
= 17 355
imp 356 89
all 357
imp 358 89
imp 359 89
imp 353 360
imp 361 89
= 174 0
imp 363 89
all 364
imp 365 89
v n6
* 5 367
s 368
+ 369 1
s 173
* 371 117
s 372
= 370 373
imp 374 89
all 375
imp 376 89
* 1 373
+ 378 368
= 132 379
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
imp 297 386
imp 366 387
all 388
all 389
+ 251 1
= 391 349
imp 392 89
all 393
imp 394 89
+ 354 117
= 17 396
imp 397 89
all 398
imp 399 89
imp 400 89
imp 395 401
imp 402 89
imp 403 89
imp 390 404
imp 405 89
imp 406 89
imp 362 407
imp 408 89
imp 409 89
all 410
imp 411 89
imp 412 89
all 413
imp 414 89
= 1 51
imp 415 416
all 417
all 418
+ 51 1
= 420 6
imp 421 89
all 422
imp 423 89
all 424
= 269 17
imp 426 89
all 427
imp 428 89
imp 429 89
imp 268 430
imp 431 89
imp 432 89
all 433
imp 434 89
all 435
all 436
imp 306 297
all 438
all 439
all 440
all 441
imp 297 89
all 443
imp 444 89
all 445
all 446
all 447
s 367
= 174 449
imp 450 89
all 451
imp 452 89
v n7
* 5 454
s 455
+ 456 1
= 457 373
imp 458 89
all 459
imp 460 89
+ 378 455
= 132 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 461 467
imp 468 89
imp 297 469
imp 453 470
all 471
all 472
s 228
* 474 5
s 475
= 391 476
imp 477 89
all 478
imp 479 89
* 1 476
+ 481 117
= 17 482
imp 483 89
all 484
imp 485 89
imp 486 89
imp 480 487
imp 488 89
imp 489 89
imp 473 490
imp 491 89
imp 492 89
imp 362 493
imp 494 89
imp 495 89
all 496
imp 497 89
imp 498 89
all 499
imp 500 89
= 174 454
imp 502 89
all 503
imp 504 89
v n8
* 5 506
s 507
+ 508 1
= 509 373
imp 510 89
all 511
imp 512 89
+ 378 507
= 132 514
imp 515 89
all 516
imp 517 89
imp 518 89
imp 513 519
imp 520 89
imp 297 521
imp 505 522
all 523
all 524
* 231 5
s 526
= 391 527
imp 528 89
all 529
imp 530 89
* 1 527
+ 532 117
= 17 533
imp 534 89
all 535
imp 536 89
imp 537 89
imp 531 538
imp 539 89
imp 540 89
imp 525 541
imp 542 89
imp 543 89
imp 362 544
imp 545 89
imp 546 89
all 547
imp 548 89
imp 549 89
all 550
imp 551 89
* 1 117
= 5 553
imp 554 89
imp 552 555
imp 556 89
imp 557 89
all 558
imp 559 89
imp 501 560
all 561
all 562
all 563
= 229 527
imp 565 89
all 566
imp 567 89
+ 532 132
= 17 569
imp 570 89
all 571
imp 572 89
imp 573 89
imp 568 574
imp 575 89
imp 576 89
imp 525 577
imp 578 89
imp 579 89
imp 362 580
imp 581 89
imp 582 89
all 583
imp 584 89
imp 585 89
all 586
imp 587 89
imp 552 109
imp 588 589
all 590
all 591
all 592
all 593
* 5 230
s 595
+ 596 1
= 597 373
imp 598 89
all 599
imp 600 89
+ 378 595
= 132 602
imp 603 89
all 604
imp 605 89
imp 606 89
imp 601 607
imp 608 89
imp 297 609
imp 366 610
all 611
all 612
imp 362 89
imp 613 614
imp 615 89
imp 616 89
imp 362 617
imp 618 89
imp 619 89
all 620
imp 621 89
imp 622 89
all 623
imp 624 89
all 625
= 420 17
imp 627 89
all 628
imp 629 89
= 420 5
imp 631 89
all 632
imp 633 89
= 420 69
imp 635 89
all 636
imp 637 89
imp 634 638
imp 630 639
all 640
all 641
* 117 1
= 643 17
imp 644 89
all 645
imp 646 89
= 643 69
imp 648 89
all 649
imp 650 89
imp 647 651
all 652
all 653
all 654
imp 178 113
all 656
all 657
= 25 69
imp 659 89
all 660
imp 661 89
imp 634 662
all 663
all 664
= 8 117
imp 666 89
all 667
imp 668 89
= 59 17
imp 670 89
all 671
imp 672 89
imp 669 673
imp 634 674
all 675
imp 126 89
imp 676 677
imp 678 89
imp 679 89
imp 634 680
imp 681 89
imp 682 89
all 683
imp 684 89
all 685
all 686
imp 634 202
all 688
* 5 5
* 5 690
s 691
= 58 692
imp 693 89
all 694
imp 695 89
imp 634 696
all 697
* 117 17
* 699 59
* 153 70
= 700 701
all 702
all 703
all 704
all 705
= 420 132
imp 707 89
all 708
imp 709 89
= 8 132
imp 711 89
all 712
imp 713 89
= 59 230
imp 715 89
all 716
imp 717 89
imp 714 718
imp 634 719
all 720
= 25 117
imp 722 89
all 723
imp 724 89
* 173 230
s 726
* 727 5
* 251 230
s 729
* 730 1
s 731
= 728 732
imp 733 89
all 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 224 739
imp 725 740
imp 721 741
imp 710 742
all 743
all 744
all 745
all 746
s 70
* 5 748
+ 749 1
* 17 750
s 751
s 69
* 753 748
= 752 754
all 755
all 756
all 757
= 59 117
imp 759 89
all 760
imp 761 89
imp 209 762
imp 634 763
all 764
= 7 117
imp 766 89
all 767
imp 768 89
* 6 132
s 770
* 771 1
* 313 17
s 773
= 772 774
imp 775 89
all 776
imp 777 89
imp 769 778
all 779
imp 780 89
all 781
imp 782 89
imp 765 783
imp 630 784
all 785
all 786
s 256
+ 699 5
* 788 789
+ 17 790
* 1 789
+ 792 17
* 793 251
+ 794 5
= 791 795
all 796
all 797
all 798
all 799
* 313 1
= 801 5
imp 802 89
all 803
imp 804 89
+ 230 5
= 806 319
imp 807 89
all 808
imp 809 89
imp 810 89
imp 317 811
imp 812 89
imp 805 813
imp 326 814
all 815
all 816
all 817
all 818
all 819
= 420 117
imp 821 89
all 822
imp 823 89
= 59 132
imp 825 89
all 826
imp 827 89
imp 669 828
imp 634 829
all 830
= 5 319
imp 832 89
all 833
imp 834 89
imp 835 89
imp 317 836
imp 837 89
= 174 230
imp 839 89
all 840
imp 841 89
* 173 367
s 843
= 7 844
imp 845 89
all 846
imp 847 89
* 1 844
+ 849 5
= 454 850
imp 851 89
all 852
imp 853 89
imp 854 89
imp 848 855
imp 856 89
= 117 850
imp 858 89
all 859
imp 860 89
imp 861 89
imp 848 862
imp 863 89
imp 857 864
imp 842 865
all 866
all 867
imp 868 89
imp 838 869
imp 870 89
imp 871 89
all 872
imp 873 89
imp 669 874
imp 831 875
imp 824 876
all 877
all 878
all 879
all 880
imp 297 714
all 882
all 883
all 884
all 885
= 133 5
imp 887 89
all 888
imp 889 89
* 173 132
s 891
= 7 892
imp 893 89
all 894
imp 895 89
* 1 892
+ 897 5
= 117 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 896 903
imp 904 89
imp 857 905
imp 842 906
all 907
all 908
imp 909 89
all 910
imp 911 89
imp 890 912
imp 676 913
imp 634 914
all 915
all 916
all 917
all 918
s 236
= 391 920
imp 921 89
all 922
imp 923 89
* 1 920
+ 925 117
= 17 926
imp 927 89
all 928
imp 929 89
imp 930 89
imp 924 931
imp 932 89
= 174 367
imp 934 89
all 935
imp 936 89
* 173 454
s 938
= 7 939
imp 940 89
all 941
imp 942 89
* 1 939
+ 944 5
= 506 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 943 950
imp 951 89
imp 952 297
imp 937 953
all 954
all 955
imp 956 89
imp 933 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
all 965
all 966
all 967
all 968
* 173 506
s 970
= 7 971
imp 972 89
all 973
imp 974 89
v n9
* 1 971
+ 977 5
= 976 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 975 983
imp 984 89
imp 985 857
imp 842 986
all 987
all 988
= 174 117
imp 990 89
all 991
imp 992 89
= 230 898
imp 994 89
all 995
imp 996 89
imp 997 89
imp 896 998
imp 999 89
imp 1000 857
imp 993 1001
imp 989 1002
all 1003
all 1004
all 1005
all 1006
all 1007
all 1008
all 1009
imp 937 470
all 1011
all 1012
imp 933 89
imp 1013 1014
imp 1015 89
imp 1016 89
imp 362 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
* 117 230
s 1026
+ 1027 1
= 1028 476
imp 1029 89
all 1030
imp 1031 89
+ 481 1026
= 17 1033
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
imp 1032 1038
imp 1039 89
imp 1040 89
imp 473 1041
imp 1042 89
imp 1043 89
imp 362 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
imp 1025 1052
all 1053
all 1054
all 1055
* 5 51
s 1057
+ 1058 1
= 1059 373
imp 1060 89
all 1061
imp 1062 89
+ 378 1057
= 132 1064
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
imp 1063 1069
imp 1070 89
imp 297 1071
imp 842 1072
all 1073
all 1074
* 251 5
s 1076
= 347 1077
imp 1078 89
all 1079
imp 1080 89
* 1 1077
+ 1082 51
= 17 1083
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
imp 1081 1088
imp 1089 89
imp 1090 89
imp 1075 1091
imp 1092 89
imp 1093 89
imp 362 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
all 1100
imp 1101 89
all 1102
imp 1025 89
all 1104
imp 1105 89
all 1106
all 1107
= 229 117
imp 1109 89
all 1110
imp 1111 89
s 151
+ 1113 1
= 1114 153
imp 1115 89
all 1116
imp 1117 89
imp 113 1118
imp 630 1119
imp 1112 1120
all 1121
all 1122
all 1123
all 1124
imp 1025 634
all 1126
all 1127
imp 634 1128
all 1129
= 70 5
imp 1131 89
all 1132
imp 1133 89
imp 197 113
imp 1134 1135
all 1136
all 1137
* 5 976
s 1139
+ 1140 1
= 1141 373
imp 1142 89
all 1143
imp 1144 89
+ 378 1139
= 132 1146
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
imp 1145 1151
imp 1152 89
imp 297 1153
imp 937 1154
all 1155
all 1156
imp 1157 1014
imp 1158 89
imp 1159 89
imp 362 1160
imp 1161 89
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
+ 506 367
= 174 1169
imp 1170 89
all 1171
imp 1172 89
imp 1173 1154
all 1174
all 1175
* 230 117
s 1177
+ 1178 1
+ 367 132
s 1180
* 1181 5
s 1182
= 1179 1183
imp 1184 89
all 1185
imp 1186 89
* 1 1183
+ 1188 1177
= 17 1189
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
imp 1187 1194
imp 1195 89
imp 1196 89
imp 1176 1197
imp 1198 89
imp 1199 89
imp 362 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1168 1208
all 1209
all 1210
imp 1025 1211
all 1212
all 1213
all 1214
= 174 506
imp 1216 89
all 1217
imp 1218 89
imp 1219 1154
all 1220
all 1221
* 449 5
s 1223
= 229 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 132
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
imp 1237 89
imp 1222 1238
imp 1239 89
imp 1240 89
imp 362 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
imp 505 1154
all 1250
all 1251
imp 1252 541
imp 1253 89
imp 1254 89
imp 362 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
imp 1263 1134
imp 1249 1264
imp 137 1265
all 1266
all 1267
all 1268
all 1269
all 1270
= 420 230
imp 1272 89
all 1273
imp 1274 89
imp 1263 113
imp 1249 1276
imp 137 1277
imp 1275 1278
all 1279
all 1280
all 1281
all 1282
all 1283
= 347 230
imp 1285 89
all 1286
imp 1287 89
imp 1263 191
imp 1249 1289
imp 1112 1290
imp 1288 1291
all 1292
all 1293
all 1294
all 1295
all 1296
= 347 5
imp 1298 89
all 1299
imp 1300 89
imp 1025 191
all 1302
all 1303
imp 1301 1304
all 1305
= 48 5
imp 1307 89
all 1308
imp 1309 89
imp 1310 196
all 1311
* 5 0
s 1313
+ 1314 1
= 1315 373
imp 1316 89
all 1317
imp 1318 89
+ 378 1313
= 132 1320
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
imp 1319 1325
imp 1326 89
imp 297 1327
imp 453 1328
all 1329
all 1330
imp 1331 490
imp 1332 89
imp 1333 89
imp 362 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 1342 196
all 1343
all 1344
= 17 51
imp 1346 89
imp 673 89
imp 501 1348
imp 630 1349
imp 1347 1350
all 1351
all 1352
all 1353
imp 453 522
all 1355
all 1356
imp 1357 490
imp 1358 89
imp 1359 89
imp 362 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 762 89
imp 1369 89
imp 1368 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
= 5 51
imp 1379 89
imp 634 89
imp 1380 1381
imp 1382 89
imp 1378 1383
imp 1383 1378
imp 1385 89
imp 1384 1386
imp 1387 89
all 1388
all 1389
hyp
mp 1390 1391 1391
mp 1354 1392 1391
intro 1393
intro 1394
imp 630 89
imp 1347 1396
imp 1397 89
= 117 51
imp 1399 89
imp 824 89
imp 1400 1401
imp 1402 89
= 1 5
imp 453 1072
all 1405
all 1406
= 347 476
imp 1408 89
all 1409
imp 1410 89
+ 481 51
= 17 1412
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
imp 1411 1417
imp 1418 89
imp 1419 89
imp 1407 1420
imp 1421 89
imp 1422 89
imp 362 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1407 490
imp 1432 89
imp 1433 89
imp 362 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
all 1440
imp 1441 89
s 454
= 174 1443
imp 1444 89
all 1445
imp 1446 89
imp 1447 1072
all 1448
all 1449
s 231
* 1451 5
s 1452
= 229 1453
imp 1454 89
all 1455
imp 1456 89
* 1 1453
+ 1458 132
= 17 1459
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
imp 1457 1464
imp 1465 89
imp 1466 89
imp 1450 1467
imp 1468 89
imp 1469 89
imp 362 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
= 391 1453
imp 1479 89
all 1480
imp 1481 89
+ 1458 117
= 17 1483
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
imp 1482 1488
imp 1489 89
imp 1490 89
imp 1450 1491
imp 1492 89
imp 1493 89
imp 362 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 1502 109
imp 1478 1503
s 506
= 174 1505
imp 1506 89
all 1507
imp 1508 89
imp 1509 1072
all 1510
all 1511
s 449
* 1513 5
s 1514
= 229 1515
imp 1516 89
all 1517
imp 1518 89
* 1 1515
+ 1520 132
= 17 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 1519 1526
imp 1527 89
imp 1528 89
imp 1512 1529
imp 1530 89
imp 1531 89
imp 362 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
= 391 1515
imp 1541 89
all 1542
imp 1543 89
+ 1520 117
= 17 1545
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
imp 1544 1550
imp 1551 89
imp 1552 89
imp 1512 1553
imp 1554 89
imp 1555 89
imp 362 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1564 109
imp 1540 1565
all 1566
imp 505 1072
all 1568
all 1569
imp 1570 577
imp 1571 89
imp 1572 89
imp 362 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
imp 1570 541
imp 1582 89
imp 1583 89
imp 362 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1592 109
imp 1581 1593
all 1594
all 1595
spec 593 51 1391
spec 1596 6 1597
spec 1567 1 1598
spec 1504 51 1599
imp 1447 610
all 1601
all 1602
imp 1603 1467
imp 1604 89
imp 1605 89
imp 362 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
subst 1614 117 51 1391 1391
mp 1442 1600 1615
spec 1102 6 1391
mp 1431 1616 1617
refl 1
law 1619
subst 1404 1 51 1618 1620
spec 92 17 1391
subst 828 51 1 1621 1622
mp 762 1391 1623
intro 1624
mp 1400 1391 1625
= 0 17
imp 1627 89
= 2 117
imp 1629 89
all 1630
imp 1631 89
= 0 1
imp 1633 89
imp 1634 634
imp 102 1635
spec 215 0 1391
spec 1636 17 1637
spec 102 17 1391
mp 1632 1638 1639
= 17 0
= 1 117
refl 17
law 1643
subst 1642 17 0 1391 1644
* 1 0
= 1646 0
= 59 0
imp 1648 89
spec 1649 0 1391
mul0 1
law 1651
mp 1647 1650 1652
intro 1653
subst 1134 0 17 1645 1654
mp 762 1391 1655
intro 1656
refl 0
law 1658
subst 196 0 17 1391 1659
mp 1641 1657 1660
intro 1661
mp 1628 1640 1662
mp 824 1626 1663
intro 1664
intro 1665
mp 1369 1391 1391
intro 1667
intro 1668
mp 1371 1391 1669
intro 1670
dne 1671
mp 1369 1666 1672
intro 1673
mp 1368 1391 1391
intro 1675
intro 1676
mp 1371 1391 1677
intro 1678
dne 1679
mp 1368 1674 1680
intro 1681
mp 1372 1682 1391
mp 1403 1391 1683
intro 1684
gen 1685
mp 1374 1391 1686
intro 1687
dne 1688
mp 1398 1391 1689
intro 1690
gen 1691
mp 1377 1391 1692
intro 1693
dne 1694
intro 1695
mp 1384 1391 1696
imp 501 89
all 1698
imp 937 522
all 1700
all 1701
imp 1702 1014
imp 1703 89
imp 1704 89
imp 362 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
spec 1107 5 1391
spec 1716 198 1717
imp 453 1154
all 1719
all 1720
imp 1721 490
imp 1722 89
imp 1723 89
imp 362 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
all 1730
imp 1731 89
imp 828 89
imp 1733 89
imp 1732 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 1447 522
all 1743
all 1744
imp 1745 1491
imp 1746 89
imp 1747 89
imp 362 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
imp 1756 1370
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
spec 1740 5 1391
imp 1348 89
imp 501 1763
imp 1764 89
spec 1759 1 1391
mp 501 1391 1391
imp 1756 1369
imp 824 1768
imp 1400 1769
= 132 51
imp 1771 89
imp 1732 1348
imp 630 1773
imp 1772 1774
all 1775
spec 1353 17 1391
spec 1776 5 1777
spec 1770 1 1778
mp 1347 1779 1391
mp 630 1780 1391
mp 501 1781 1391
mp 1348 1767 1782
intro 1783
mp 1765 1766 1784
intro 1785
mp 1761 1762 1786
intro 1787
mp 1742 1391 1788
intro 1789
gen 1790
mp 1699 1718 1791
intro 1792
dne 1793
intro 1794
mp 634 1391 1391
intro 1796
intro 1797
mp 1382 1391 1798
intro 1799
dne 1800
mp 634 1795 1801
intro 1802
mp 1380 1391 1391
intro 1804
intro 1805
mp 1382 1391 1806
intro 1807
dne 1808
mp 1380 1803 1809
intro 1810
mp 1383 1811 1391
intro 1812
mp 1385 1697 1813
intro 1814
gen 1815
gen 1816
mp 1390 1395 1817
intro 1818
imp 1641 89
= 174 17
imp 1821 89
all 1822
imp 1823 89
spec 186 5 1391
= 391 17
imp 1826 89
all 1827
imp 1828 89
= 391 5
imp 1830 89
all 1831
imp 1832 89
imp 113 1833
imp 1829 1834
= 229 17
imp 1836 89
all 1837
imp 1838 89
= 229 5
imp 1840 89
all 1841
imp 1842 89
imp 113 1843
imp 1839 1844
all 1845
spec 130 6 1391
spec 1846 1 1847
spec 1835 5 1848
+ 371 1
= 1850 5
imp 1851 89
all 1852
imp 1853 89
= 174 371
imp 1855 89
all 1856
imp 1857 89
s 251
= 391 1859
imp 1860 89
all 1861
imp 1862 89
+ 1859 1
= 1864 5
imp 1865 89
all 1866
imp 1867 89
imp 1868 1833
imp 1863 1869
s 6
spec 1846 1871 1847
spec 1870 1 1872
= 25 173
imp 1874 89
all 1875
imp 1876 89
= 391 6
imp 1878 89
all 1879
imp 1880 89
imp 126 1881
spec 180 5 1391
spec 1882 6 1883
spec 107 5 1391
mp 1877 1884 1885
mp 1858 1873 1886
imp 1756 1868
imp 1168 191
all 1889
= 347 117
imp 1891 89
all 1892
imp 1893 89
spec 1305 17 1391
= 51 17
imp 1896 89
= 51 1
imp 1898 89
imp 1899 1301
imp 634 1900
spec 215 51 1391
spec 1901 17 1902
mp 1641 1391 1660
intro 1904
mp 1628 1640 1905
mp 824 1903 1906
refl 51
law 1908
subst 416 51 17 1391 1909
mp 1346 1391 1910
intro 1911
mp 1897 1907 1912
mp 1894 1895 1913
spec 1890 6 1914
spec 1888 1 1915
mp 501 1916 1391
mp 1854 1887 1917
mp 191 1849 1918
= 5 0
imp 1920 89
spec 1137 1 1391
spec 1136 5 1922
mp 673 1923 1391
= 0 5
imp 634 1634
spec 194 0 1391
spec 1926 5 1927
mp 630 1928 1391
= 1 17
refl 5
law 1931
subst 1930 5 0 1391 1932
mp 1925 1929 1933
intro 1934
mp 1921 1924 1935
mp 209 1919 1936
mp 1824 1825 1937
intro 1938
dne 1939
intro 1940
mp 1348 1391 1941
intro 1942
= 48 17
imp 1944 89
all 1945
imp 1946 89
spec 1311 5 1391
imp 1447 1328
all 1949
all 1950
imp 1951 1491
imp 1952 89
imp 1953 89
imp 362 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 196
spec 1344 5 1391
spec 1963 1 1964
subst 1614 17 0 1391 1391
mp 1342 1965 1966
subst 762 1 0 1967 1391
mp 1947 1948 1968
subst 1930 5 0 1969 1932
mp 1925 1929 1970
intro 1971
mp 1348 1391 1972
intro 1973
mp 1820 1943 1974
intro 1975
dne 1976
intro 1977
intro 1978
intro 1979
gen 1980
gen 1981
gen 1982
mp 1354 1819 1983
intro 1984
imp 505 1328
all 1986
all 1987
imp 1988 541
imp 1989 89
imp 1990 89
imp 362 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
= 5 1646
imp 2000 89
imp 1999 2001
imp 2002 89
imp 2003 89
all 2004
imp 1219 1328
all 2006
all 2007
= 391 1224
imp 2009 89
all 2010
imp 2011 89
+ 1229 117
= 17 2013
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
imp 2012 2018
imp 2019 89
imp 2020 89
imp 2008 2021
imp 2022 89
imp 2023 89
imp 362 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 2032 2001
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 1962 2037
imp 2005 89
imp 1342 2039
all 2040
spec 563 0 1391
spec 2041 5 2042
spec 2038 1 2043
mp 1342 2044 1391
= 17 1
subst 2046 1646 0 1652 1391
intro 2047
mp 2000 1391 1391
intro 2049
intro 2050
mp 2002 1391 2051
intro 2052
dne 2053
mp 2000 2048 2054
intro 2055
mp 1999 1391 1391
intro 2057
intro 2058
mp 2002 1391 2059
intro 2060
dne 2061
mp 1999 2056 2062
intro 2063
mp 2003 2064 1391
mp 1920 1391 2065
intro 2066
gen 2067
mp 2005 2045 2068
intro 2069
dne 2070
intro 2071
gen 2072
gen 2073
mp 1345 1985 2074
intro 2075
spec 49 1 1391
* 0 5
= 1 2078
refl 48
law 2080
subst 2079 48 5 1391 2081
subst 2046 48 0 2077 2082
mp 1920 1391 2083
intro 2084
gen 2085
mp 1309 1391 2086
intro 2087
dne 2088
intro 2089
gen 2090
mp 1312 2076 2091
intro 2092
imp 501 1854
all 2094
imp 1303 2095
all 2096
imp 415 634
all 2098
ind 1303
imp 366 470
all 2101
all 2102
imp 2103 404
imp 2104 89
imp 2105 89
imp 362 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2114 416
spec 418 5 1391
spec 2115 1 2116
mp 415 2117 1391
subst 1404 1 51 2118 1620
spec 97 51 1391
subst 634 51 1 2119 2120
intro 2121
gen 2122
mp 2099 2100 2123
imp 552 89
all 2125
imp 1168 89
all 2127
imp 2128 89
spec 1107 17 1391
spec 2129 5 2130
= 1864 17
imp 2132 89
all 2133
imp 2134 89
= 1864 6
imp 2136 89
all 2137
imp 2138 89
+ 474 1
= 2140 173
imp 2141 89
all 2142
imp 2143 89
= 2140 5
imp 2145 89
all 2146
imp 2147 89
imp 191 2148
imp 2144 2149
+ 1451 1
= 2151 17
imp 2152 89
all 2153
imp 2154 89
= 2151 5
imp 2156 89
all 2157
imp 2158 89
imp 113 2159
imp 2155 2160
all 2161
spec 130 371 1391
spec 2162 198 2163
spec 2150 5 2164
= 2140 6
imp 2166 89
all 2167
imp 2168 89
imp 1843 2169
spec 180 173 1391
spec 2170 1 2171
imp 1222 2021
imp 2173 89
imp 2174 89
imp 362 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 1843
spec 2184 1 1391
mp 552 2185 1391
mp 1833 2172 2186
mp 2139 2165 2187
imp 1745 1467
imp 2189 89
imp 2190 89
imp 362 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
= 391 251
imp 2200 89
all 2201
imp 2202 89
= 347 132
imp 2204 89
all 2205
imp 2206 89
= 229 228
imp 2208 89
all 2209
imp 2210 89
imp 1509 1154
all 2212
all 2213
imp 2214 1553
imp 2215 89
imp 2216 89
imp 362 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 2225 191
imp 1249 2226
imp 2211 2227
imp 1288 2228
= 347 367
imp 2230 89
all 2231
imp 2232 89
+ 231 1
= 2234 231
imp 2235 89
all 2236
imp 2237 89
= 174 976
imp 2239 89
all 2240
imp 2241 89
v n10
* 5 2243
s 2244
+ 2245 1
= 2246 373
imp 2247 89
all 2248
imp 2249 89
+ 378 2244
= 132 2251
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
imp 2250 2256
imp 2257 89
imp 297 2258
imp 2242 2259
all 2260
all 2261
* 1443 5
s 2263
= 229 2264
imp 2265 89
all 2266
imp 2267 89
* 1 2264
+ 2269 132
= 17 2270
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
imp 2268 2275
imp 2276 89
imp 2277 89
imp 2262 2278
imp 2279 89
imp 2280 89
imp 362 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
s 976
= 174 2290
imp 2291 89
all 2292
imp 2293 89
imp 2294 2259
all 2295
all 2296
s 1443
* 2298 5
s 2299
= 391 2300
imp 2301 89
all 2302
imp 2303 89
* 1 2300
+ 2305 117
= 17 2306
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
imp 2304 2311
imp 2312 89
imp 2313 89
imp 2297 2314
imp 2315 89
imp 2316 89
imp 362 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 2325 191
imp 2289 2326
imp 2238 2327
imp 2233 2328
all 2329
= 347 454
imp 2331 89
all 2332
imp 2333 89
+ 449 1
= 2335 117
imp 2336 89
all 2337
imp 2338 89
= 174 2243
imp 2340 89
all 2341
imp 2342 89
v n11
* 5 2344
s 2345
+ 2346 1
= 2347 373
imp 2348 89
all 2349
imp 2350 89
+ 378 2345
= 132 2352
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
imp 2351 2357
imp 2358 89
imp 297 2359
imp 2343 2360
all 2361
all 2362
* 1505 5
s 2364
= 229 2365
imp 2366 89
all 2367
imp 2368 89
* 1 2365
+ 2370 132
= 17 2371
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
imp 2369 2376
imp 2377 89
imp 2378 89
imp 2363 2379
imp 2380 89
imp 2381 89
imp 362 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 505 2360
all 2391
all 2392
imp 2393 541
imp 2394 89
imp 2395 89
imp 362 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 191
imp 2390 2405
imp 2339 2406
imp 2334 2407
all 2408
all 2409
= 347 506
imp 2411 89
all 2412
imp 2413 89
v n12
* 5 2415
s 2416
+ 2417 1
= 2418 373
imp 2419 89
all 2420
imp 2421 89
+ 378 2416
= 132 2423
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 2422 2428
imp 2429 89
imp 297 2430
imp 1219 2431
all 2432
all 2433
imp 2434 1238
imp 2435 89
imp 2436 89
imp 362 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 505 2431
all 2446
all 2447
imp 2448 541
imp 2449 89
imp 2450 89
imp 362 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 2459 191
imp 2445 2460
imp 1112 2461
imp 2414 2462
all 2463
all 2464
all 2465
spec 1296 117 1391
spec 2466 17 2467
spec 2410 173 2468
spec 2330 1 2469
spec 2229 5 2470
mp 2207 2471 1391
spec 97 173 1391
mp 2203 2472 2473
mp 552 2474 1391
mp 2199 2475 1391
mp 224 2188 2476
mp 2135 1391 2477
intro 2478
gen 2479
mp 2126 2131 2480
intro 2481
dne 2482
intro 2483
gen 2484
intro 2485
gen 2486
mp 2097 2124 2487
intro 2488
gen 2489
mp 1306 2093 2490
intro 2491
* 17 230
+ 2493 1
= 2494 5
imp 2495 89
all 2496
imp 2497 89
= 174 2493
imp 2499 89
all 2500
imp 2501 89
* 117 367
= 391 2503
imp 2504 89
all 2505
imp 2506 89
+ 2503 1
= 2508 5
imp 2509 89
all 2510
imp 2511 89
imp 2512 1833
imp 2507 2513
* 5 132
spec 1846 2515 1847
spec 2514 1 2516
* 51 17
s 2518
+ 2519 1
= 2520 2493
imp 2521 89
all 2522
imp 2523 89
= 174 2519
imp 2525 89
all 2526
imp 2527 89
* 51 117
s 2529
= 391 2530
imp 2531 89
all 2532
imp 2533 89
+ 2530 1
= 2535 5
imp 2536 89
all 2537
imp 2538 89
imp 2539 1833
imp 2534 2540
spec 1846 349 1847
spec 2541 2515 2542
= 6 349
= 173 1
imp 2545 1833
spec 115 6 1391
spec 2546 349 2547
+ 51 5
= 1 2519
= 2519 1
+ 5 51
= 25 42
spec 15 5 1391
spec 2553 51 2554
+ 17 51
= 1 2556
= 2556 1
+ 5 0
s 2559
+ 17 0
s 2561
= 2562 198
add0 5
law 2564
refl 2560
law 2566
subst 2563 2559 5 2565 2567
addS 5 0
law 2569
subst 2558 2560 6 2568 2570
refl 2552
law 2572
subst 2557 2552 6 2571 2573
= 2519 198
spec 56 5 1391
refl 349
law 2577
subst 2575 348 5 2576 2578
subst 2551 6 2552 2574 2579
subst 2551 2552 2549 2555 2580
subst 2550 349 2549 2581 2578
subst 2545 2552 2549 2555 2574
subst 2545 2549 349 2582 2583
mp 2544 2548 2584
mp 2528 2543 2585
* 230 17
+ 2587 1
= 2588 2493
imp 2589 89
all 2590
imp 2591 89
= 2520 2587
imp 2593 89
all 2594
imp 2595 89
* 367 117
= 2535 2597
imp 2598 89
all 2599
imp 2600 89
+ 2597 1
= 2602 5
imp 2603 89
all 2604
imp 2605 89
imp 2606 2539
imp 2601 2607
* 51 132
s 2609
+ 2610 1
= 2611 17
imp 2612 89
all 2613
imp 2614 89
= 2611 5
imp 2616 89
all 2617
imp 2618 89
imp 113 2619
imp 2615 2620
all 2621
* 132 5
spec 130 349 1391
spec 2622 2623 2624
spec 2608 2515 2625
= 25 17
imp 2627 89
all 2628
imp 2629 89
* 367 5
= 2535 2631
imp 2632 89
all 2633
imp 2634 89
imp 126 2635
imp 824 2636
imp 2233 2637
* 454 5
= 2520 2639
imp 2640 89
all 2641
imp 2642 89
imp 113 2643
imp 630 2644
imp 2334 2645
all 2646
= 2520 153
imp 2648 89
all 2649
imp 2650 89
imp 113 2651
imp 630 2652
imp 1894 2653
all 2654
all 2655
spec 1124 51 1391
spec 2656 132 2657
spec 2647 5 2658
spec 2638 5 2659
mp 1288 2660 1391
= 391 2264
imp 2662 89
all 2663
imp 2664 89
+ 2269 117
= 17 2666
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
imp 2665 2671
imp 2672 89
imp 2673 89
imp 2262 2674
imp 2675 89
imp 2676 89
imp 362 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2685 634
imp 937 2360
all 2687
all 2688
imp 2689 1014
imp 2690 89
imp 2691 89
imp 362 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2700 634
all 2701
spec 1129 132 1391
= 420 346
imp 2704 89
all 2705
imp 2706 89
imp 1301 634
imp 2707 2708
imp 113 634
imp 630 2710
all 2711
spec 130 51 1391
spec 2712 346 2713
spec 2709 132 2714
spec 107 51 1391
mp 2707 2715 2716
mp 1288 2717 1391
mp 1275 2703 2718
spec 2702 117 2719
spec 2686 5 2720
mp 1249 2721 1391
mp 630 2661 2722
spec 97 5 1391
mp 2630 2723 2724
mp 2596 2626 2725
= 2623 2515
= 2587 1
imp 2728 2606
spec 115 2623 1391
spec 2729 2515 2730
* 230 1
* 1 230
= 2732 2733
spec 66 132 1391
spec 2734 5 2735
mp 2727 2731 2736
mp 2592 2726 2737
mp 2524 2586 2738
mp 2502 2517 2739
* 132 454
s 2741
+ 2742 1
= 2743 1515
imp 2744 89
all 2745
imp 2746 89
+ 1520 2741
= 17 2748
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
imp 2747 2753
imp 2754 89
imp 2755 89
imp 2214 2756
imp 2757 89
imp 2758 89
imp 362 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
= 420 367
imp 2768 89
all 2769
imp 2770 89
= 2234 132
imp 2772 89
all 2773
imp 2774 89
* 230 506
s 2776
+ 2777 1
= 2778 2300
imp 2779 89
all 2780
imp 2781 89
+ 2305 2776
= 17 2783
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 2782 2788
imp 2789 89
imp 2790 89
imp 2297 2791
imp 2792 89
imp 2793 89
imp 362 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 1219 2259
all 2803
all 2804
imp 2805 2021
imp 2806 89
imp 2807 89
imp 362 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 2512
imp 2802 2817
imp 2775 2818
imp 2771 2819
= 420 454
imp 2821 89
all 2822
imp 2823 89
= 2335 230
imp 2825 89
all 2826
imp 2827 89
s 2243
= 174 2829
imp 2830 89
all 2831
imp 2832 89
imp 2833 2360
all 2834
all 2835
s 1505
* 2837 5
s 2838
= 229 2839
imp 2840 89
all 2841
imp 2842 89
* 1 2839
+ 2844 132
= 17 2845
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
imp 2843 2850
imp 2851 89
imp 2852 89
imp 2836 2853
imp 2854 89
imp 2855 89
imp 362 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 2242 2360
all 2865
all 2866
imp 2867 2674
imp 2868 89
imp 2869 89
imp 362 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2878 113
imp 2864 2879
imp 2828 2880
imp 2824 2881
all 2882
= 420 506
imp 2884 89
all 2885
imp 2886 89
+ 1443 1
= 2888 117
imp 2889 89
all 2890
imp 2891 89
s 2344
= 174 2893
imp 2894 89
all 2895
imp 2896 89
imp 2897 2431
all 2898
all 2899
s 2290
* 2901 5
s 2902
= 229 2903
imp 2904 89
all 2905
imp 2906 89
* 1 2903
+ 2908 132
= 17 2909
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
imp 2907 2914
imp 2915 89
imp 2916 89
imp 2900 2917
imp 2918 89
imp 2919 89
imp 362 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2459 113
imp 2928 2929
imp 2892 2930
imp 2887 2931
all 2932
all 2933
= 420 976
imp 2935 89
all 2936
imp 2937 89
v n13
* 5 2939
s 2940
+ 2941 1
= 2942 373
imp 2943 89
all 2944
imp 2945 89
+ 378 2940
= 132 2947
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
imp 2946 2952
imp 2953 89
imp 297 2954
imp 1219 2955
all 2956
all 2957
imp 2958 1238
imp 2959 89
imp 2960 89
imp 362 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 505 2955
all 2970
all 2971
imp 2972 541
imp 2973 89
imp 2974 89
imp 362 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 113
imp 2969 2984
imp 137 2985
imp 2938 2986
all 2987
all 2988
all 2989
spec 1283 132 1391
spec 2990 251 2991
spec 2934 17 2992
spec 2883 2515 2993
spec 2820 1 2994
mp 1275 2995 2718
mp 1112 2996 1391
* 117 506
s 2998
+ 2999 1
= 3000 2300
imp 3001 89
all 3002
imp 3003 89
+ 2305 2998
= 17 3005
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
imp 3004 3010
imp 3011 89
imp 3012 89
imp 2297 3013
imp 3014 89
imp 3015 89
imp 362 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 2685 3024
imp 453 2360
all 3026
all 3027
* 117 976
s 3029
+ 3030 1
= 3031 476
imp 3032 89
all 3033
imp 3034 89
+ 481 3029
= 17 3036
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
imp 3035 3041
imp 3042 89
imp 3043 89
imp 3028 3044
imp 3045 89
imp 3046 89
imp 362 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 2700 3055
all 3056
spec 1055 132 1391
spec 3057 117 3058
spec 3025 5 3059
mp 1249 3060 1391
mp 2767 2997 3061
mp 1263 3062 1391
mp 2498 2740 3063
intro 3064
intro 3065
intro 3066
intro 3067
gen 3068
gen 3069
gen 3070
gen 3071
gen 3072
mp 1297 2492 3073
intro 3074
= 643 5
imp 3076 89
all 3077
imp 3078 89
imp 197 126
imp 3079 3080
spec 1137 5 1391
spec 3081 1 3082
+ 230 1
= 3084 132
imp 3085 89
all 3086
imp 3087 89
= 2234 2264
imp 3089 89
all 3090
imp 3091 89
+ 2269 230
= 17 3093
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
imp 3092 3098
imp 3099 89
imp 3100 89
imp 2262 3101
imp 3102 89
imp 3103 89
imp 362 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 2816 3079
imp 3112 3113
imp 3088 3114
+ 367 1
= 3116 230
imp 3117 89
all 3118
imp 3119 89
imp 2878 1134
imp 2390 3121
imp 3120 3122
all 3123
+ 454 1
= 3125 117
imp 3126 89
all 3127
imp 3128 89
= 174 2344
imp 3130 89
all 3131
imp 3132 89
imp 3133 2431
all 3134
all 3135
* 2290 5
s 3137
= 229 3138
imp 3139 89
all 3140
imp 3141 89
* 1 3138
+ 3143 132
= 17 3144
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
imp 3142 3149
imp 3150 89
imp 3151 89
imp 3136 3152
imp 3153 89
imp 3154 89
imp 362 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 2459 1134
imp 3163 3164
imp 3129 3165
all 3166
all 3167
imp 2983 1134
imp 2969 3169
imp 137 3170
all 3171
all 3172
all 3173
spec 1270 132 1391
spec 3174 117 3175
spec 3168 17 3176
spec 3124 5 3177
spec 3115 1 3178
mp 137 3179 1391
mp 1249 3180 1391
mp 1263 3181 1391
mp 1134 3083 3182
spec 1926 1 1927
imp 2816 634
mp 1275 2703 1391
spec 2702 17 3186
spec 3185 1 3187
mp 1263 3188 1391
mp 634 3184 3189
subst 1404 1 0 1391 1620
mp 1633 3190 3191
intro 3192
mp 197 3183 3193
intro 3194
intro 3195
intro 3196
intro 3197
gen 3198
gen 3199
gen 3200
gen 3201
gen 3202
mp 1284 3075 3203
intro 3204
imp 2700 89
all 3206
imp 937 2431
all 3208
all 3209
imp 3210 1014
imp 3211 89
imp 3212 89
imp 362 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
spec 1107 230 1391
spec 3224 1 3225
* 132 1
= 3227 117
imp 3228 89
all 3229
imp 3230 89
= 2732 5
imp 3232 89
all 3233
imp 3234 89
imp 2867 3101
imp 3236 89
imp 3237 89
imp 362 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
s 2597
+ 3247 1
= 3248 2264
imp 3249 89
all 3250
imp 3251 89
+ 2269 2597
= 17 3253
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
imp 3252 3258
imp 3259 89
imp 3260 89
imp 2867 3261
imp 3262 89
imp 3263 89
imp 362 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 2343 2431
all 3273
all 3274
* 454 132
s 3276
+ 3277 1
= 3278 2365
imp 3279 89
all 3280
imp 3281 89
+ 2370 3276
= 17 3283
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
imp 3282 3288
imp 3289 89
imp 3290 89
imp 3275 3291
imp 3292 89
imp 3293 89
imp 362 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
= 391 2365
imp 3303 89
all 3304
imp 3305 89
+ 2370 117
= 17 3307
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
imp 3306 3312
imp 3313 89
imp 3314 89
imp 3275 3315
imp 3316 89
imp 3317 89
imp 362 3318
imp 3319 89
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
= 2623 1
imp 3326 3327
imp 3302 3328
imp 3133 2955
all 3330
all 3331
imp 3332 3152
imp 3333 89
imp 3334 89
imp 362 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
= 391 3138
imp 3344 89
all 3345
imp 3346 89
+ 3143 117
= 17 3348
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
imp 3347 3353
imp 3354 89
imp 3355 89
imp 3332 3356
imp 3357 89
imp 3358 89
imp 362 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 3367 109
imp 3343 3368
all 3369
v n14
* 5 3371
s 3372
+ 3373 1
= 3374 373
imp 3375 89
all 3376
imp 3377 89
+ 378 3372
= 132 3379
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
imp 3378 3384
imp 3385 89
imp 297 3386
imp 505 3387
all 3388
all 3389
imp 3390 577
imp 3391 89
imp 3392 89
imp 362 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 3390 541
imp 3402 89
imp 3403 89
imp 362 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3412 109
imp 3401 3413
all 3414
all 3415
spec 593 367 1391
spec 3416 132 3417
spec 3370 643 3418
spec 3329 17 3419
imp 842 2431
all 3421
all 3422
= 3278 1077
imp 3424 89
all 3425
imp 3426 89
+ 1082 3276
= 17 3428
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
imp 3427 3433
imp 3434 89
imp 3435 89
imp 3423 3436
imp 3437 89
imp 3438 89
imp 362 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
+ 2344 454
= 174 3448
imp 3449 89
all 3450
imp 3451 89
imp 3452 2431
all 3453
all 3454
* 454 117
s 3456
+ 3457 1
+ 976 230
s 3459
* 3460 5
s 3461
= 3458 3462
imp 3463 89
all 3464
imp 3465 89
* 1 3462
+ 3467 3456
= 17 3468
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
imp 3466 3473
imp 3474 89
imp 3475 89
imp 3455 3476
imp 3477 89
imp 3478 89
imp 362 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 2459 3487
imp 937 2955
all 3489
all 3490
imp 3491 1014
imp 3492 89
imp 3493 89
imp 362 3494
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
+ 2415 367
= 174 3503
imp 3504 89
all 3505
imp 3506 89
imp 3507 2955
all 3508
all 3509
* 506 117
s 3511
+ 3512 1
+ 2243 132
s 3514
* 3515 5
s 3516
= 3513 3517
imp 3518 89
all 3519
imp 3520 89
* 1 3517
+ 3522 3511
= 17 3523
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
imp 3521 3528
imp 3529 89
imp 3530 89
imp 3510 3531
imp 3532 89
imp 3533 89
imp 362 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 3502 3542
all 3543
= 2335 2365
imp 3545 89
all 3546
imp 3547 89
+ 2370 367
= 17 3549
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
imp 3548 3554
imp 3555 89
imp 3556 89
imp 2363 3557
imp 3558 89
imp 3559 89
imp 362 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3136 3356
imp 3569 89
imp 3570 89
imp 362 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 937 3387
all 3580
all 3581
imp 3582 1014
imp 3583 89
imp 3584 89
imp 362 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
+ 2939 367
= 174 3594
imp 3595 89
all 3596
imp 3597 89
imp 3598 3387
all 3599
all 3600
+ 2344 132
s 3602
* 3603 5
s 3604
= 1179 3605
imp 3606 89
all 3607
imp 3608 89
* 1 3605
+ 3610 1177
= 17 3611
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
imp 3609 3616
imp 3617 89
imp 3618 89
imp 3601 3619
imp 3620 89
imp 3621 89
imp 362 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3593 3630
all 3631
all 3632
imp 3579 3633
v n15
* 5 3635
s 3636
+ 3637 1
= 3638 373
imp 3639 89
all 3640
imp 3641 89
+ 378 3636
= 132 3643
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
imp 3642 3648
imp 3649 89
imp 297 3650
imp 937 3651
all 3652
all 3653
imp 3654 1014
imp 3655 89
imp 3656 89
imp 362 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 1173 3651
all 3666
all 3667
imp 3668 1197
imp 3669 89
imp 3670 89
imp 362 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3665 3679
all 3680
all 3681
imp 3502 3682
all 3683
spec 1214 367 1391
spec 3684 230 3685
spec 3634 117 3686
mp 3568 3687 1391
spec 3544 5 3688
spec 3488 1 3689
mp 2700 3690 1391
subst 3447 806 132 1391 3691
mp 3272 3420 3692
mp 3246 3693 1391
= 643 643
= 3227 2623
imp 3696 89
spec 3697 1 1391
refl 643
law 3699
mp 3695 3698 3700
intro 3701
subst 3235 643 17 3694 3702
mp 3231 1391 3703
intro 3704
gen 3705
mp 3207 3226 3706
intro 3707
dne 3708
mp 647 1391 3709
intro 3710
gen 3711
mp 136 1391 3712
intro 3713
dne 3714
intro 3715
intro 3716
intro 3717
gen 3718
gen 3719
gen 3720
gen 3721
gen 3722
mp 1271 3205 3723
intro 3724
+ 506 449
= 174 3726
imp 3727 89
all 3728
imp 3729 89
imp 3730 1154
all 3731
all 3732
+ 367 228
s 3734
* 3735 5
s 3736
= 1179 3737
imp 3738 89
all 3739
imp 3740 89
* 1 3737
+ 3742 1177
= 17 3743
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
imp 3741 3748
imp 3749 89
imp 3750 89
imp 3733 3751
imp 3752 89
imp 3753 89
imp 362 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 1732 3762
all 3763
imp 1210 3764
all 3765
imp 366 522
all 3767
all 3768
imp 3769 404
imp 3770 89
imp 3771 89
imp 362 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
+ 454 0
= 174 3781
imp 3782 89
all 3783
imp 3784 89
imp 3785 522
all 3786
all 3787
* 132 117
s 3789
+ 3790 1
+ 230 0
s 3792
* 3793 5
s 3794
= 3791 3795
imp 3796 89
all 3797
imp 3798 89
* 1 3795
+ 3800 3789
= 17 3801
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
imp 3799 3806
imp 3807 89
imp 3808 89
imp 3788 3809
imp 3810 89
imp 3811 89
imp 362 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 3780 3820
all 3821
ind 1210
+ 506 0
= 174 3824
imp 3825 89
all 3826
imp 3827 89
imp 3828 1154
all 3829
all 3830
+ 367 0
s 3832
* 3833 5
s 3834
= 391 3835
imp 3836 89
all 3837
imp 3838 89
* 1 3835
+ 3840 117
= 17 3841
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
imp 3839 3846
imp 3847 89
imp 3848 89
imp 3831 3849
imp 3850 89
imp 3851 89
imp 362 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
= 1 69
= 70 17
imp 366 1154
all 3863
all 3864
imp 3865 404
imp 3866 89
imp 3867 89
imp 362 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3876 416
spec 418 117 1391
spec 3877 1 3878
mp 3780 3879 1391
subst 1404 1 51 3880 1620
spec 53 5 1391
subst 3862 51 1 3881 3882
refl 59
law 3884
subst 3861 59 5 3883 3885
imp 842 1154
all 3887
all 3888
= 2234 1077
imp 3890 89
all 3891
imp 3892 89
+ 1082 230
= 17 3894
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
imp 3893 3899
imp 3900 89
imp 3901 89
imp 3889 3902
imp 3903 89
imp 3904 89
imp 362 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
+ 117 0
= 1 3914
add0 17
law 3916
refl 2561
law 3918
subst 3915 2561 17 3917 3919
subst 3913 17 2561 3920 1391
subst 3860 5 59 3886 3921
intro 3922
gen 3923
mp 3822 3823 3924
imp 505 2259
all 3926
all 3927
imp 3928 541
imp 3929 89
imp 3930 89
imp 362 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
= 5 2733
imp 3940 89
imp 3939 3941
imp 3942 89
imp 3943 89
all 3944
imp 1447 2259
all 3946
all 3947
imp 3948 1491
imp 3949 89
imp 3950 89
imp 362 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
all 3957
imp 3958 89
imp 1219 2360
all 3960
all 3961
imp 3962 2021
imp 3963 89
imp 3964 89
imp 362 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
* 1 367
= 5 3974
imp 3975 89
imp 3973 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 3959 3981
imp 3028 490
imp 3983 89
imp 3984 89
imp 362 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
* 1 454
= 5 3994
imp 3995 89
imp 2459 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 3993 4001
all 4002
spec 563 132 1391
spec 4003 5 4004
spec 3982 1 4005
mp 1732 4006 1391
+ 976 1443
= 174 4008
imp 4009 89
all 4010
imp 4011 89
imp 4012 2259
all 4013
all 4014
* 367 132
s 4016
+ 4017 1
+ 454 231
s 4019
* 4020 5
s 4021
= 4018 4022
imp 4023 89
all 4024
imp 4025 89
* 1 4022
+ 4027 4016
= 17 4028
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
imp 4026 4033
imp 4034 89
imp 4035 89
imp 4015 4036
imp 4037 89
imp 4038 89
imp 362 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
+ 2243 1505
= 174 4048
imp 4049 89
all 4050
imp 4051 89
imp 4052 2360
all 4053
all 4054
s 3726
* 4056 5
s 4057
= 391 4058
imp 4059 89
all 4060
imp 4061 89
* 1 4058
+ 4063 117
= 17 4064
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
imp 4062 4069
imp 4070 89
imp 4071 89
imp 4055 4072
imp 4073 89
imp 4074 89
imp 362 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
* 643 230
* 2623 367
= 4085 1
* 117 2733
* 132 368
= 4088 3227
subst 1930 5 2733 1391 1932
refl 4087
law 4091
subst 4089 2733 5 4090 4092
* 1 1026
= 1 4088
= 4088 1
* 553 230
* 2515 1
* 5 3227
= 4098 4099
spec 86 1 1391
spec 85 117 4101
spec 4100 230 4102
= 4085 3974
* 1 132
= 3227 4105
spec 66 117 1391
spec 4106 1 4107
refl 4084
law 4109
subst 4104 643 553 4108 4110
= 1 4085
* 2623 1
* 132 59
= 4113 4114
* 230 5
* 4116 1
* 230 59
= 4117 4118
all 4119
spec 86 117 1391
spec 4120 1 4121
spec 4115 230 4122
subst 4112 4084 4087 4123 4110
subst 4096 4084 4097 4111 4124
subst 4096 4097 4094 4103 4125
subst 4095 4087 4094 4126 4092
subst 4086 4097 4094 4103 4111
subst 4086 4094 4087 4127 4128
subst 4086 4087 153 4093 4129
imp 842 2360
all 4131
all 4132
* 3276 976
s 4134
+ 4135 1
= 4136 1077
imp 4137 89
all 4138
imp 4139 89
+ 1082 4134
= 17 4141
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
imp 4140 4146
imp 4147 89
imp 4148 89
imp 4133 4149
imp 4150 89
imp 4151 89
imp 362 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
s 138
+ 132 173
+ 230 117
s 4163
= 4164 1
+ 17 132
+ 51 4166
+ 230 251
= 1 4168
= 4168 1
+ 51 17
+ 132 4171
+ 51 117
+ 230 4173
= 4174 1
+ 51 138
+ 51 4163
= 4177 420
+ 1 230
= 3084 4179
spec 15 132 1391
spec 4180 17 4181
refl 4176
law 4183
subst 4178 138 4166 4182 4184
+ 230 420
+ 51 3084
= 4186 4187
+ 367 8
+ 5 3116
= 4189 4190
all 4191
spec 34 132 1391
spec 4192 51 4193
spec 4188 17 4194
subst 4175 4176 4167 4185 4195
= 4168 3084
= 251 1
+ 1 117
= 118 4199
spec 15 17 1391
spec 4200 51 4201
+ 117 51
= 1 4203
= 4203 1
s 3914
= 4206 198
refl 2562
law 4208
subst 4207 2561 17 3917 4209
addS 17 0
law 4211
subst 4205 2562 173 4210 4212
refl 2556
law 4214
subst 4204 2556 173 4213 4215
subst 4198 2556 4171 4202 4216
refl 4162
law 4218
subst 4197 173 4171 4217 4219
subst 4170 4172 4167 4196 4220
subst 4169 4162 4167 4221 4219
+ 4166 51
+ 117 230
+ 4224 51
= 4225 1
+ 51 132
+ 17 4227
+ 117 420
+ 51 118
= 4229 4230
+ 132 8
+ 5 133
= 4232 4233
all 4234
spec 34 17 1391
spec 4235 51 4236
spec 4231 132 4237
+ 132 51
+ 17 4239
+ 230 51
+ 117 4241
= 4242 118
spec 4180 51 4181
refl 4240
law 4245
subst 4243 4239 4227 4244 4246
+ 4224 1
+ 117 3084
= 4248 4249
+ 132 5
+ 4251 1
= 4252 4232
all 4253
spec 23 17 1391
spec 4254 132 4255
spec 4250 51 4256
subst 4226 4240 4228 4247 4257
subst 4226 4228 4167 4238 4258
s 4166
= 1 4225
+ 4166 0
s 4262
+ 4224 0
s 4264
= 4265 198
add0 4166
law 4267
refl 4263
law 4269
subst 4266 4262 4166 4268 4270
addS 4166 0
law 4272
subst 4226 4263 4260 4271 4273
refl 4223
law 4275
subst 4261 4223 4260 4274 4276
= 4164 198
refl 4161
law 4279
subst 4278 138 4166 4182 4280
subst 4165 4260 4223 4277 4281
subst 4165 4223 4167 4259 4282
subst 4165 4167 4162 4222 4283
+ 976 454
= 174 4285
imp 4286 89
all 4287
imp 4288 89
imp 4289 2259
all 4290
all 4291
+ 454 230
s 4293
* 4294 5
s 4295
= 3248 4296
imp 4297 89
all 4298
imp 4299 89
* 1 4296
+ 4301 2597
= 17 4302
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
imp 4300 4307
imp 4308 89
imp 4309 89
imp 4292 4310
imp 4311 89
imp 4312 89
imp 362 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
+ 2243 506
= 174 4322
imp 4323 89
all 4324
imp 4325 89
imp 4326 2360
all 4327
all 4328
s 1169
* 4330 5
s 4331
= 391 4332
imp 4333 89
all 4334
imp 4335 89
* 1 4332
+ 4337 117
= 17 4338
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
imp 4336 4343
imp 4344 89
imp 4345 89
imp 4329 4346
imp 4347 89
imp 4348 89
imp 362 4349
imp 4350 89
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
s 4322
= 174 4358
imp 4359 89
all 4360
imp 4361 89
imp 4362 2360
all 4363
all 4364
s 4330
* 4366 5
s 4367
= 3031 4368
imp 4369 89
all 4370
imp 4371 89
* 1 4368
+ 4373 3029
= 17 4374
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
imp 4372 4379
imp 4380 89
imp 4381 89
imp 4365 4382
imp 4383 89
imp 4384 89
imp 362 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 4357 4393
imp 453 2431
all 4395
all 4396
* 117 2243
s 4398
+ 4399 1
= 4400 476
imp 4401 89
all 4402
imp 4403 89
+ 481 4398
= 17 4405
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
imp 4404 4410
imp 4411 89
imp 4412 89
imp 4397 4413
imp 4414 89
imp 4415 89
imp 362 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 3221 4424
all 4425
spec 1055 230 1391
spec 4426 138 4427
spec 4394 643 4428
= 3458 4332
imp 4430 89
all 4431
imp 4432 89
+ 4337 3456
= 17 4434
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
imp 4433 4439
imp 4440 89
imp 4441 89
imp 4329 4442
imp 4443 89
imp 4444 89
imp 362 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 3973 4453
spec 4454 1 1391
mp 3939 4455 1391
mp 4321 4429 4456
subst 4160 4161 4162 4284 4457
subst 4083 4084 153 4130 4458
intro 4459
mp 3940 1391 1391
intro 4461
intro 4462
mp 3942 1391 4463
intro 4464
dne 4465
mp 3940 4460 4466
intro 4467
mp 3939 1391 1391
intro 4469
intro 4470
mp 3942 1391 4471
intro 4472
dne 4473
mp 3939 4468 4474
intro 4475
mp 3943 4476 1391
mp 4047 1391 4477
intro 4478
gen 4479
mp 3945 4007 4480
intro 4481
dne 4482
intro 4483
gen 4484
intro 4485
gen 4486
mp 3766 3925 4487
intro 4488
gen 4489
gen 4490
gen 4491
mp 1215 3725 4492
intro 4493
+ 153 1
= 4495 17
imp 4496 89
all 4497
imp 4498 89
= 118 153
imp 4500 89
all 4501
imp 4502 89
= 133 151
imp 4504 89
all 4505
imp 4506 89
= 152 5
imp 4508 89
all 4509
imp 4510 89
imp 4511 890
imp 4507 4512
= 3084 17
imp 4514 89
all 4515
imp 4516 89
= 3084 5
imp 4518 89
all 4519
imp 4520 89
imp 113 4521
imp 4517 4522
all 4523
spec 130 17 1391
spec 4524 70 4525
spec 4513 5 4526
= 133 2623
imp 4528 89
all 4529
imp 4530 89
imp 634 4531
spec 664 17 1391
spec 4532 1 4533
spec 1636 1 1637
spec 102 1 1391
mp 102 4535 4536
subst 196 0 1 1391 1659
mp 196 1391 4538
intro 4539
mp 1634 4537 4540
mp 634 4534 4541
mp 4503 4527 4542
= 153 1
imp 4544 4511
spec 115 70 1391
spec 4545 5 4546
mp 1131 4547 1391
mp 4499 4543 4548
intro 4549
* 17 0
mul0 17
law 4552
= 153 643
refl 70
law 4555
subst 4554 1 0 1391 4556
subst 4544 4551 0 4553 4557
= 1 153
subst 4559 70 5 1391 4556
subst 2046 70 0 4558 4560
mp 1920 1391 4561
intro 4562
mp 197 4550 4563
mp 122 1391 4564
intro 4565
gen 4566
mp 1133 1391 4567
intro 4568
dne 4569
intro 4570
intro 4571
gen 4572
gen 4573
mp 1138 4494 4574
intro 4575
imp 501 634
all 4577
imp 1127 4578
all 4579
ind 1127
mp 2099 4581 2123
= 5 4105
imp 4583 89
imp 2183 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 1756 4589
imp 3945 89
imp 1732 4591
all 4592
spec 563 17 1391
spec 4593 5 4594
spec 4590 1 4595
mp 501 4596 1391
mp 554 1391 1391
intro 4598
intro 4599
mp 556 1391 4600
intro 4601
dne 4602
subst 1930 5 553 4603 1932
spec 641 1 1391
spec 640 117 4605
imp 2183 634
spec 4607 1 1391
mp 552 1391 1391
intro 4609
intro 4610
mp 556 1391 4611
intro 4612
dne 4613
mp 552 4608 4614
mp 634 4606 4615
mp 710 4616 1391
subst 634 553 5 4604 4617
mp 630 1391 4618
intro 4619
gen 4620
mp 559 4597 4621
intro 4622
dne 4623
intro 4624
gen 4625
intro 4626
gen 4627
mp 4580 4582 4628
intro 4629
gen 4630
mp 1130 4576 4631
intro 4632
* 228 17
+ 4634 1
= 4635 153
imp 4636 89
all 4637
imp 4638 89
= 1114 4634
imp 4640 89
all 4641
imp 4642 89
* 231 117
= 1179 4644
imp 4645 89
all 4646
imp 4647 89
+ 4644 1
= 4649 5
imp 4650 89
all 4651
imp 4652 89
= 1179 5
imp 4654 89
all 4655
imp 4656 89
imp 4653 4657
imp 4648 4658
= 4018 17
imp 4660 89
all 4661
imp 4662 89
= 4018 5
imp 4664 89
all 4665
imp 4666 89
imp 113 4667
imp 4663 4668
all 4669
s 153
spec 130 4671 1391
spec 4670 1076 4672
spec 4659 70 4673
+ 151 51
+ 4675 1
= 4676 4634
imp 4677 89
all 4678
imp 4679 89
= 1114 4675
imp 4681 89
all 4682
imp 4683 89
+ 1177 51
= 1179 4685
imp 4686 89
all 4687
imp 4688 89
+ 4685 1
= 4690 5
imp 4691 89
all 4692
imp 4693 89
imp 4694 4657
imp 4689 4695
+ 153 51
spec 4670 4697 4672
spec 4696 1076 4698
= 4671 4697
= 1113 1
imp 4701 4657
spec 115 4671 1391
spec 4702 4697 4703
* 5 117
+ 51 4705
= 1 4675
= 4675 1
+ 4705 51
* 17 132
+ 4710 1
+ 1 4710
= 4711 4712
spec 15 4705 1391
spec 4713 51 4714
+ 1 51
= 4675 4716
spec 4106 5 4107
refl 4697
law 4719
subst 4717 153 4705 4718 4720
subst 4708 4709 4706 4715 4721
subst 4707 4697 4706 4722 4720
s 4705
+ 4710 51
= 1 4725
= 4725 1
+ 4705 0
s 4728
+ 4710 0
s 4730
= 4731 198
add0 4705
law 4733
refl 4729
law 4735
subst 4732 4728 4705 4734 4736
addS 4705 0
law 4738
subst 4727 4729 4724 4737 4739
refl 4709
law 4741
subst 4726 4709 4724 4740 4742
= 1113 198
refl 4671
law 4745
subst 4744 153 4705 4718 4746
subst 4701 4724 4709 4743 4747
subst 4701 4709 4706 4715 4748
subst 4701 4706 4697 4723 4749
mp 4700 4704 4750
mp 4684 4699 4751
+ 151 17
+ 4753 1
= 4754 4634
imp 4755 89
all 4756
imp 4757 89
= 4676 4753
imp 4759 89
all 4760
imp 4761 89
+ 1177 117
= 4690 4763
imp 4764 89
all 4765
imp 4766 89
+ 4763 1
= 4768 5
imp 4769 89
all 4770
imp 4771 89
imp 4772 4694
imp 4767 4773
+ 4016 51
+ 4775 1
= 4776 17
imp 4777 89
all 4778
imp 4779 89
= 4776 5
imp 4781 89
all 4782
imp 4783 89
imp 113 4784
imp 4780 4785
all 4786
+ 153 5
spec 130 4697 1391
spec 4787 4788 4789
spec 4774 1076 4790
= 152 151
imp 4792 89
all 4793
imp 4794 89
+ 1177 1
= 4796 1177
imp 4797 89
all 4798
imp 4799 89
+ 1177 5
= 4690 4801
imp 4802 89
all 4803
imp 4804 89
imp 634 4805
imp 4800 4806
+ 4016 1
= 4808 4016
imp 4809 89
all 4810
imp 4811 89
+ 4016 17
+ 4813 1
+ 4016 5
= 4814 4815
imp 4816 89
all 4817
imp 4818 89
imp 113 4819
imp 4812 4820
all 4821
* 454 230
+ 4823 1
= 4824 117
imp 4825 89
all 4826
imp 4827 89
+ 4823 17
+ 4829 1
= 4830 140
imp 4831 89
all 4832
imp 4833 89
imp 113 4834
imp 4828 4835
all 4836
all 4837
spec 149 153 1391
spec 4838 153 4839
spec 4822 51 4840
spec 4807 5 4841
spec 97 153 1391
mp 4795 4842 4843
mp 630 4844 1391
mp 4762 4791 4845
= 4788 1076
= 4753 1
imp 4848 4772
spec 115 4788 1391
spec 4849 1076 4850
+ 5 4705
= 1 4634
= 4634 1
* 4173 5
* 4227 17
= 4856 1
+ 348 153
+ 2518 151
= 4859 1
+ 5 153
+ 17 151
= 4862 25
refl 4861
law 4864
subst 4863 153 4705 4718 4865
+ 1 151
= 4859 4867
refl 4858
law 4869
subst 4868 348 5 2576 4870
subst 4860 4861 4852 4866 4871
* 4227 1
+ 55 3227
= 4873 4874
* 2549 1
+ 55 59
= 4876 4877
all 4878
spec 80 51 1391
spec 4879 117 4880
spec 4875 5 4881
subst 4857 4858 4852 4872 4882
* 1 17
= 4634 4884
= 228 1
+ 1 132
= 133 4887
spec 15 117 1391
spec 4888 51 4889
= 1 4239
= 4239 1
+ 132 0
s 4893
= 4894 198
add0 117
law 4896
refl 4206
law 4898
subst 4895 3914 117 4897 4899
addS 117 0
law 4901
subst 4892 4206 251 4900 4902
refl 4203
law 4904
subst 4891 4203 251 4903 4905
subst 4886 4203 4173 4890 4906
refl 1076
law 4908
subst 4885 251 4173 4907 4909
subst 4854 4855 4852 4883 4910
subst 4853 1076 4852 4911 4909
+ 4705 5
spec 4713 5 4714
= 4753 42
refl 4788
law 4916
subst 4915 153 4705 4718 4917
subst 4848 4913 4852 4914 4918
subst 4848 4852 1076 4912 4919
mp 4847 4851 4920
mp 4758 4846 4921
mp 4680 4752 4922
mp 4643 4674 4923
= 4649 2623
imp 4925 89
all 4926
imp 4927 89
imp 126 4928
imp 2775 4929
* 449 17
+ 4931 1
= 4932 4116
imp 4933 89
all 4934
imp 4935 89
imp 113 4936
imp 2828 4937
all 4938
* 1443 17
+ 4940 1
= 4941 153
imp 4942 89
all 4943
imp 4944 89
imp 113 4945
imp 2892 4946
all 4947
all 4948
spec 162 251 1391
spec 4949 17 4950
spec 4939 5 4951
spec 4930 1 4952
mp 1112 4953 1391
mp 113 4954 1391
mp 4639 4924 4955
intro 4956
intro 4957
intro 4958
gen 4959
gen 4960
gen 4961
gen 4962
mp 1125 4633 4963
intro 4964
imp 1699 89
imp 1106 4966
all 4967
imp 415 89
all 4969
imp 4970 89
ind 1106
spec 4969 51 1391
spec 625 1 1391
mp 625 4973 4974
intro 4975
mp 4971 4972 4976
imp 1756 89
all 4978
imp 4979 89
spec 4978 4884 1391
s 2503
+ 4982 1
= 4983 1453
imp 4984 89
all 4985
imp 4986 89
+ 1458 2503
= 17 4988
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
imp 4987 4993
imp 4994 89
imp 4995 89
imp 1745 4996
imp 4997 89
imp 4998 89
imp 362 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 552 5007
* 117 454
s 5009
+ 5010 1
= 5011 476
imp 5012 89
all 5013
imp 5014 89
+ 481 5009
= 17 5016
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
imp 5015 5021
imp 5022 89
imp 5023 89
imp 1721 5024
imp 5025 89
imp 5026 89
imp 362 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 1168 5035
all 5036
spec 1055 17 1391
spec 5037 5 5038
spec 5008 1 5039
mp 1025 5040 1391
mp 1052 4981 5041
intro 5042
mp 4980 1391 5043
intro 5044
gen 5045
mp 1105 1391 5046
intro 5047
dne 5048
intro 5049
gen 5050
mp 4968 4977 5051
gen 5052
mp 1108 4965 5053
intro 5054
= 174 231
imp 5056 89
all 5057
imp 5058 89
imp 5059 1072
all 5060
all 5061
* 1859 5
s 5063
= 347 5064
imp 5065 89
all 5066
imp 5067 89
* 1 5064
+ 5069 51
= 17 5070
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
imp 5068 5075
imp 5076 89
imp 5077 89
imp 5062 5078
imp 5079 89
imp 5080 89
imp 362 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 1102 5089
all 5090
imp 366 1072
all 5092
all 5093
imp 5094 614
imp 5095 89
imp 5096 89
imp 362 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
ind 1102
spec 625 51 1391
mp 5105 5106 5107
* 51 51
spec 56 51 1391
imp 937 1072
all 5111
all 5112
imp 5113 1014
imp 5114 89
imp 5115 89
imp 362 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
* 117 51
s 5125
+ 5126 1
= 5127 476
imp 5128 89
all 5129
imp 5130 89
+ 481 5125
= 17 5132
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 5131 5137
imp 5138 89
imp 5139 89
imp 1407 5140
imp 5141 89
imp 5142 89
imp 362 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 5124 5151
all 5152
spec 1055 51 1391
spec 5153 1 5154
spec 5152 51 5155
mp 1102 5156 1391
subst 1442 5109 51 5110 5157
intro 5158
gen 5159
mp 5091 5108 5160
mp 1103 5055 5161
intro 5162
* 132 367
s 5164
+ 5165 1
= 5166 1453
imp 5167 89
all 5168
imp 5169 89
+ 1458 5164
= 17 5171
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
imp 5170 5176
imp 5177 89
imp 5178 89
imp 1745 5179
imp 5180 89
imp 5181 89
imp 362 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
* 230 454
s 5191
+ 5192 1
= 5193 1515
imp 5194 89
all 5195
imp 5196 89
+ 1520 5191
= 17 5198
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
imp 5197 5203
imp 5204 89
imp 5205 89
imp 2214 5206
imp 5207 89
imp 5208 89
imp 362 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
= 7 727
imp 5218 89
all 5219
imp 5220 89
* 1 727
+ 5222 5
= 367 5223
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
imp 5221 5228
imp 5229 89
imp 5230 297
imp 1509 5231
all 5232
all 5233
imp 5234 89
imp 5205 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
all 5241
imp 857 297
imp 2294 5243
all 5244
all 5245
imp 5246 89
imp 2313 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
= 976 945
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
imp 943 5260
imp 5261 89
imp 5262 297
imp 937 5263
all 5264
all 5265
imp 5266 89
imp 933 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
all 5275
all 5276
spec 968 5 1391
spec 5277 1 5278
spec 966 251 5279
spec 5255 4710 5280
* 367 506
s 5282
+ 5283 1
= 5284 2300
imp 5285 89
all 5286
imp 5287 89
+ 2305 5282
= 17 5289
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
imp 5288 5294
imp 5295 89
imp 5296 89
imp 2297 5297
imp 5298 89
imp 5299 89
imp 362 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
* 454 976
s 5309
+ 5310 1
= 5311 2839
imp 5312 89
all 5313
imp 5314 89
+ 2844 5309
= 17 5316
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
imp 5315 5321
imp 5322 89
imp 5323 89
imp 2836 5324
imp 5325 89
imp 5326 89
imp 362 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
= 117 355
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
imp 353 5340
imp 5341 89
= 230 290
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
imp 288 5347
imp 5348 89
= 230 2251
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
imp 2250 5354
imp 5355 89
imp 5349 5356
imp 2294 5357
all 5358
all 5359
= 117 5289
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
imp 5288 5365
imp 5366 89
imp 5367 89
imp 5360 5368
imp 5369 89
imp 5370 89
imp 5342 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
spec 5333 5 1391
spec 5374 1 1391
= 347 2530
imp 5379 89
all 5380
imp 5381 89
* 1 2530
+ 5383 51
= 132 5384
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
imp 5382 5389
imp 5390 89
= 420 449
imp 5392 89
all 5393
imp 5394 89
= 420 1443
imp 5396 89
all 5397
imp 5398 89
= 7 2610
imp 5400 89
all 5401
imp 5402 89
* 1 2610
+ 5404 5
= 230 5405
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
imp 5403 5410
imp 5411 89
= 7 2519
imp 5413 89
all 5414
imp 5415 89
* 1 2519
+ 5417 5
= 117 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 5416 5423
imp 5424 89
imp 5412 5425
imp 5399 5426
spec 5233 0 1391
spec 5427 51 5428
spec 424 230 1391
mp 5395 5429 5430
mp 5391 5431 1391
mp 362 1391 5432
= 5 454
imp 5434 89
* 371 230
s 5436
= 1141 5437
imp 5438 89
all 5439
imp 5440 89
* 1 5437
+ 5442 1139
= 367 5443
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
imp 5441 5448
imp 5449 89
= 1850 1505
imp 5451 89
all 5452
imp 5453 89
= 1864 2290
imp 5455 89
all 5456
imp 5457 89
* 1859 367
s 5459
= 7 5460
imp 5461 89
all 5462
imp 5463 89
* 1 5460
+ 5465 5
= 454 5466
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
imp 5464 5471
imp 5472 89
* 1859 132
s 5474
= 7 5475
imp 5476 89
all 5477
imp 5478 89
* 1 5475
+ 5480 5
= 230 5481
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
imp 5479 5486
imp 5487 89
imp 5473 5488
imp 5458 5489
* 1 506
imp 952 5230
imp 2833 5492
all 5493
spec 5494 6 1391
spec 5490 5491 5495
imp 1833 2139
spec 180 6 1391
spec 5497 454 5498
mp 1219 5499 1391
mp 5454 5496 5500
= 391 976
imp 5502 89
all 5503
imp 5504 89
* 251 367
s 5506
= 7 5507
imp 5508 89
all 5509
imp 5510 89
* 1 5507
+ 5512 5
= 454 5513
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
imp 5511 5518
imp 5519 89
= 2246 5460
imp 5521 89
all 5522
imp 5523 89
+ 5465 2244
= 454 5525
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
imp 5524 5530
imp 5531 89
imp 5520 5532
imp 5505 5533
* 371 454
s 5535
= 2347 5536
imp 5537 89
all 5538
imp 5539 89
* 1 5536
+ 5541 2345
= 506 5542
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
imp 5540 5547
imp 5548 89
imp 952 5549
imp 2343 5550
all 5551
spec 5552 5 1391
spec 5534 1 5553
mp 1219 5554 1391
all 5494
imp 2897 986
all 5557
all 5558
= 391 2290
imp 5560 89
all 5561
imp 5562 89
imp 338 5520
imp 5563 5564
imp 5559 5565
s 2415
= 174 5567
imp 5568 89
all 5569
imp 5570 89
* 173 976
s 5572
= 7 5573
imp 5574 89
all 5575
imp 5576 89
* 1 5573
+ 5578 5
= 2243 5579
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
imp 5577 5584
imp 5585 89
imp 5586 952
imp 5571 5587
all 5588
all 5589
imp 5230 952
imp 2833 5591
imp 5590 5592
all 5593
* 173 2243
s 5595
= 7 5596
imp 5597 89
all 5598
imp 5599 89
* 1 5596
+ 5601 5
= 2344 5602
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
imp 5600 5607
imp 5608 89
imp 5609 985
imp 842 5610
all 5611
all 5612
imp 857 985
imp 993 5614
imp 5613 5615
all 5616
all 5617
* 173 2344
s 5619
= 7 5620
imp 5621 89
all 5622
imp 5623 89
* 1 5620
+ 5625 5
= 2415 5626
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
imp 5624 5631
imp 5632 89
= 2243 850
imp 5634 89
all 5635
imp 5636 89
imp 5637 89
imp 848 5638
imp 5639 89
imp 5633 5640
imp 842 5641
all 5642
all 5643
= 506 898
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
imp 896 5649
imp 5650 89
imp 5651 5586
imp 993 5652
imp 5644 5653
all 5654
all 5655
all 5656
* 173 2415
s 5658
= 7 5659
imp 5660 89
all 5661
imp 5662 89
* 1 5659
+ 5664 5
= 2939 5665
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
imp 5663 5670
imp 5671 89
imp 5672 857
imp 842 5673
all 5674
all 5675
imp 1000 5609
imp 993 5677
imp 5676 5678
all 5679
all 5680
all 5681
all 5682
= 3371 978
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
imp 975 5688
imp 5689 89
imp 5690 857
imp 842 5691
all 5692
all 5693
= 2415 850
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
imp 848 5699
imp 5700 89
imp 1000 5701
imp 993 5702
imp 5694 5703
all 5704
all 5705
all 5706
all 5707
all 5708
spec 1009 230 1391
spec 5709 132 5710
spec 5683 117 5711
spec 5657 17 5712
spec 5618 1443 5713
spec 5594 5 5714
spec 5566 1 5715
mp 5556 5716 1391
mp 1509 5717 1391
mp 297 5718 1391
mp 5230 5555 5719
mp 5450 5501 5720
intro 5721
= 25 506
imp 5723 89
all 5724
imp 5725 89
imp 2046 89
imp 5727 1833
imp 126 5728
spec 215 5 1391
spec 5729 454 5730
imp 1881 126
spec 657 5 1391
spec 5732 454 5733
mp 1509 5734 1391
mp 5726 5731 5735
mp 5435 5736 1391
mp 1219 5722 5737
mp 1153 1391 5738
intro 5739
* 17 2243
s 5741
+ 5742 1
* 1871 132
s 5744
= 5743 5745
imp 5746 89
all 5747
imp 5748 89
* 1 5745
+ 5750 5741
= 230 5751
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
imp 5749 5756
imp 5757 89
subst 1930 5 454 1391 1932
* 2901 132
s 5760
= 2246 5761
imp 5762 89
all 5763
imp 5764 89
* 1 5761
+ 5766 2244
= 230 5767
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
imp 5765 5772
imp 5773 89
* 1505 117
s 5775
= 7 5776
imp 5777 89
all 5778
imp 5779 89
* 1 5776
+ 5781 5
= 132 5782
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
imp 5780 5787
imp 5788 89
= 2888 5776
imp 5790 89
all 5791
imp 5792 89
+ 5781 454
= 132 5794
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
imp 5793 5799
imp 5800 89
+ 1505 1
* 2290 132
s 5803
= 5802 5804
imp 5805 89
all 5806
imp 5807 89
* 1 5804
+ 5809 506
= 230 5810
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
imp 5808 5815
imp 5816 89
= 7 5804
imp 5818 89
all 5819
imp 5820 89
+ 5809 5
= 230 5822
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
imp 5821 5827
imp 5828 89
= 454 1
imp 5829 5830
imp 5817 5831
* 2829 230
s 5833
= 174 5834
imp 5835 89
all 5836
imp 5837 89
* 1 5834
+ 5839 17
= 367 5840
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
imp 5838 5845
imp 5846 89
= 7 5834
imp 5848 89
all 5849
imp 5850 89
+ 5839 5
= 367 5852
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
imp 5851 5857
imp 5858 89
imp 5859 109
imp 5847 5860
all 5861
= 174 5507
imp 5863 89
all 5864
imp 5865 89
+ 5512 17
= 454 5867
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
imp 5866 5872
imp 5873 89
imp 5520 109
imp 5874 5875
all 5876
all 5877
= 506 319
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
imp 317 5883
imp 5884 89
= 506 331
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
imp 330 5890
imp 5891 89
imp 5892 109
imp 5885 5893
all 5894
all 5895
all 5896
spec 344 117 1391
spec 5897 17 5898
spec 5878 454 5899
spec 5862 367 5900
spec 5832 1 5901
* 1505 230
s 5903
= 2888 5904
imp 5905 89
all 5906
imp 5907 89
* 1 5904
+ 5909 454
= 367 5910
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
imp 5908 5915
imp 5916 89
= 5802 1505
imp 5918 89
all 5919
imp 5920 89
+ 2290 1
= 5922 2290
imp 5923 89
all 5924
imp 5925 89
* 2290 367
s 5927
= 7 5928
imp 5929 89
all 5930
imp 5931 89
* 1 5928
+ 5933 5
= 454 5934
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
imp 5932 5939
imp 5940 89
imp 5941 5829
imp 5926 5942
spec 5494 454 1391
spec 5943 367 5944
spec 97 1443 1391
mp 5921 5945 5946
mp 5917 5947 1391
mp 5801 5902 5948
= 174 771
imp 5950 89
all 5951
imp 5952 89
* 1 771
+ 5954 17
= 230 5955
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
imp 5953 5960
imp 5961 89
subst 5962 5 454 1391 1391
mp 5789 5949 5963
subst 5774 367 1 5964 1391
subst 5758 454 5 5759 5965
mp 1153 1391 5966
intro 5967
mp 5435 5740 5968
intro 5969
dne 5970
intro 5971
intro 5972
gen 5973
gen 5974
mp 2214 1391 5975
mp 5205 5976 1391
intro 5977
mp 5208 5433 5978
intro 5979
mp 5211 5378 5980
intro 5981
mp 5376 5377 5982
intro 5983
intro 5984
mp 5234 1391 1391
intro 5986
intro 5987
mp 5236 1391 5988
intro 5989
dne 5990
mp 5234 5985 5991
intro 5992
mp 5205 1391 1391
intro 5994
intro 5995
mp 5236 1391 5996
intro 5997
dne 5998
mp 5205 5993 5999
intro 6000
mp 5237 6001 1391
mp 5335 1391 6002
intro 6003
gen 6004
mp 5239 1391 6005
intro 6006
dne 6007
mp 5308 1391 6008
intro 6009
gen 6010
mp 5242 5281 6011
intro 6012
dne 6013
intro 6014
mp 933 1391 1391
intro 6016
intro 6017
mp 1015 1391 6018
intro 6019
dne 6020
mp 933 6015 6021
intro 6022
mp 1013 1391 1391
intro 6024
intro 6025
mp 1015 1391 6026
intro 6027
dne 6028
mp 1013 6023 6029
intro 6030
mp 1016 1391 1391
intro 6032
intro 6033
mp 1018 1391 6034
intro 6035
dne 6036
mp 1016 6031 6037
intro 6038
mp 362 1391 1391
intro 6040
intro 6041
mp 1018 1391 6042
intro 6043
dne 6044
mp 362 6039 6045
intro 6046
mp 1019 6047 1391
mp 5217 1391 6048
intro 6049
gen 6050
mp 1021 1391 6051
intro 6052
dne 6053
mp 5190 1391 6054
intro 6055
gen 6056
mp 1024 1391 6057
intro 6058
dne 6059
intro 6060
gen 6061
gen 6062
gen 6063
mp 1056 5163 6064
intro 6065
* 251 454
s 6067
= 7 6068
imp 6069 89
all 6070
imp 6071 89
* 1 6068
+ 6073 5
= 506 6074
imp 6075 89
all 6076
imp 6077 89
imp 6078 89
imp 6072 6079
imp 6080 89
imp 6081 89
all 6082
imp 985 89
all 6084
imp 6085 89
= 2243 290
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
imp 288 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
all 6096
spec 447 367 1391
spec 6097 230 6098
spec 6086 5 6099
= 174 6068
imp 6101 89
all 6102
imp 6103 89
+ 6073 17
= 506 6105
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
imp 6104 6110
imp 6111 89
* 228 506
s 6113
= 7 6114
imp 6115 89
all 6116
imp 6117 89
* 1 6114
+ 6119 5
= 976 6120
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
imp 6118 6125
imp 6126 89
= 174 730
imp 6128 89
all 6129
imp 6130 89
* 1 730
+ 6132 17
= 367 6133
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
imp 6131 6138
imp 6139 89
= 7 730
imp 6141 89
all 6142
imp 6143 89
+ 6132 5
= 367 6145
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
imp 6144 6150
imp 6151 89
* 228 367
s 6153
= 174 6154
imp 6155 89
all 6156
imp 6157 89
* 1 6154
+ 6159 17
= 454 6160
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
imp 6158 6165
imp 6166 89
= 7 6154
imp 6168 89
all 6169
imp 6170 89
+ 6159 5
= 454 6172
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
imp 6171 6177
imp 6178 89
imp 6179 109
imp 6167 6180
* 231 454
s 6182
= 174 6183
imp 6184 89
all 6185
imp 6186 89
* 1 6183
+ 6188 17
= 506 6189
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
imp 6187 6194
imp 6195 89
= 7 6183
imp 6197 89
all 6198
imp 6199 89
+ 6188 5
= 506 6201
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
imp 6200 6206
imp 6207 89
imp 6208 109
imp 6196 6209
all 6210
* 251 506
s 6212
= 174 6213
imp 6214 89
all 6215
imp 6216 89
* 1 6213
+ 6218 17
= 976 6219
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
imp 6217 6224
imp 6225 89
= 7 6213
imp 6227 89
all 6228
imp 6229 89
+ 6218 5
= 976 6231
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
imp 6230 6236
imp 6237 89
imp 6238 109
imp 6226 6239
all 6240
all 6241
= 2243 319
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
imp 317 6247
imp 6248 89
= 2243 331
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
imp 330 6254
imp 6255 89
imp 6256 109
imp 6249 6257
all 6258
all 6259
all 6260
spec 344 230 1391
spec 6261 132 6262
spec 6242 17 6263
spec 6211 1 6264
spec 6181 5 6265
= 391 132
imp 6267 89
all 6268
imp 6269 89
= 229 230
imp 6271 89
all 6272
imp 6273 89
imp 6127 6179
imp 6274 6275
imp 937 5587
all 6277
spec 6278 17 1391
spec 6276 1 6279
mp 6270 6280 1391
mp 6081 6281 1391
mp 6152 6266 6282
mp 6140 6283 1391
subst 6127 1 5 6284 1391
mp 6112 1391 6285
intro 6286
gen 6287
mp 6083 6100 6288
intro 6289
dne 6290
intro 6291
intro 6292
intro 6293
gen 6294
gen 6295
gen 6296
gen 6297
gen 6298
gen 6299
gen 6300
mp 1010 6066 6301
intro 6302
imp 714 673
imp 634 6304
all 6305
+ 230 17
+ 6307 1
= 6308 5
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
imp 6306 6313
imp 6314 89
imp 6315 89
imp 634 6316
imp 6317 89
imp 6318 89
all 6319
+ 367 117
+ 6321 1
= 6322 5
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
imp 676 6327
imp 6328 89
imp 6329 89
imp 634 6330
imp 6331 89
imp 6332 89
all 6333
imp 6334 89
spec 686 118 1391
spec 6335 5 6336
imp 985 297
imp 505 6338
all 6339
all 6340
imp 6341 89
imp 576 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 952 905
imp 937 6351
all 6352
all 6353
imp 6354 89
all 6355
= 8 230
imp 6357 89
all 6358
imp 6359 89
imp 6360 673
imp 634 6361
all 6362
= 3116 5
imp 6364 89
all 6365
imp 6366 89
imp 985 905
imp 505 6368
all 6369
all 6370
imp 6371 89
all 6372
imp 6373 89
imp 6367 6374
imp 6363 6375
imp 634 6376
= 3125 5
imp 6378 89
all 6379
imp 6380 89
imp 5586 905
imp 842 6382
all 6383
all 6384
imp 6385 89
all 6386
imp 6387 89
imp 6381 6388
imp 676 6389
imp 634 6390
all 6391
+ 506 1
= 6393 5
imp 6394 89
all 6395
imp 6396 89
= 2344 850
imp 6398 89
all 6399
imp 6400 89
imp 6401 89
imp 848 6402
imp 6403 89
imp 6404 905
imp 842 6405
all 6406
all 6407
imp 6408 89
all 6409
imp 6410 89
imp 6397 6411
imp 676 6412
imp 634 6413
all 6414
all 6415
spec 918 132 1391
spec 6416 117 6417
spec 6392 17 6418
spec 6377 1 6419
mp 634 6420 1391
mp 6306 6421 1391
= 3084 6307
imp 6423 89
all 6424
imp 6425 89
= 3116 6321
imp 6427 89
all 6428
imp 6429 89
imp 6326 6367
imp 6430 6431
= 3125 17
imp 6433 89
all 6434
imp 6435 89
imp 113 6381
imp 6436 6437
all 6438
spec 130 132 1391
spec 6439 4251 6440
spec 6432 1 6441
= 4251 4251
spec 6424 5 1391
refl 4251
law 6445
mp 6443 6444 6446
intro 6447
mp 6426 6442 6448
mp 6312 6449 1391
mp 4521 6422 6450
= 2234 1224
imp 6452 89
all 6453
imp 6454 89
+ 1229 230
= 17 6456
imp 6457 89
all 6458
imp 6459 89
imp 6460 89
imp 6455 6461
imp 6462 89
imp 5586 297
imp 1219 6464
all 6465
all 6466
imp 6467 89
imp 6463 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
s 4644
= 229 6477
imp 6478 89
all 6479
imp 6480 89
* 1 6477
+ 6482 132
= 5 6483
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
imp 6481 6488
imp 6489 89
= 132 5223
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
imp 5221 6495
imp 6496 89
= 117 5223
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
imp 5221 6502
imp 6503 89
imp 6497 6504
imp 505 6505
all 6506
all 6507
imp 6508 89
imp 6490 6509
imp 6510 89
imp 6511 89
all 6512
imp 6360 762
imp 634 6514
all 6515
= 8 367
imp 6517 89
all 6518
imp 6519 89
imp 6520 828
imp 634 6521
all 6522
* 449 132
s 6524
= 174 6525
imp 6526 89
all 6527
imp 6528 89
* 1 6525
+ 6530 17
= 5 6531
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
imp 6529 6536
imp 6537 89
= 230 850
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
imp 848 6543
imp 6544 89
imp 6545 864
imp 1219 6546
all 6547
all 6548
imp 6549 89
imp 6538 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
imp 669 6555
imp 6523 6556
imp 824 6557
imp 669 718
imp 634 6559
all 6560
= 5 6133
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
imp 6131 6566
imp 6567 89
= 367 945
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
imp 943 6573
imp 6574 89
= 117 945
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
imp 943 6580
imp 6581 89
imp 6575 6582
imp 842 6583
all 6584
all 6585
imp 6586 89
imp 6568 6587
imp 6588 89
imp 6589 89
all 6590
imp 6591 89
imp 714 6592
imp 6561 6593
imp 710 6594
all 6595
spec 880 1 1391
spec 879 5 6597
spec 6596 117 6598
spec 6558 17 6599
mp 630 6600 1391
mp 6516 6601 1391
= 6322 17
imp 6603 89
all 6604
imp 6605 89
= 118 6321
imp 6607 89
all 6608
imp 6609 89
+ 454 132
= 133 6611
imp 6612 89
all 6613
imp 6614 89
+ 6611 1
= 6616 5
imp 6617 89
all 6618
imp 6619 89
imp 6620 890
imp 6615 6621
spec 4524 6307 4525
spec 6622 5 6623
+ 17 230
= 6625 6307
spec 6608 230 1391
spec 4200 230 4201
mp 6626 6627 6628
intro 6629
mp 6610 6624 6630
mp 6606 6631 1391
mp 122 6602 6632
= 2335 2264
imp 6634 89
all 6635
imp 6636 89
+ 2269 367
= 17 6638
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
imp 6637 6643
imp 6644 89
imp 5609 297
imp 2242 6646
all 6647
all 6648
imp 6649 89
imp 6645 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
all 6656
imp 6657 89
spec 6656 1 1391
imp 985 6504
imp 505 6660
all 6661
all 6662
imp 6663 89
imp 6490 6664
imp 6665 89
spec 6471 17 1391
mp 6490 1391 1391
= 391 506
imp 6669 89
all 6670
imp 6671 89
= 230 5513
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
imp 5511 6677
imp 6678 89
= 132 5513
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
imp 5511 6684
imp 6685 89
imp 6679 6686
imp 6672 6687
= 230 945
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
imp 943 6693
imp 6694 89
imp 6575 6695
imp 2242 6696
all 6697
spec 6698 5 1391
spec 6688 1 6699
mp 505 6700 1391
* 251 976
s 6702
= 7 6703
imp 6704 89
all 6705
imp 6706 89
* 1 6703
+ 6708 5
= 2243 6709
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
imp 6707 6714
imp 6715 89
imp 6716 6679
imp 6672 6717
imp 5609 6575
imp 2242 6719
all 6720
spec 6721 5 1391
spec 6718 1 6722
mp 505 6723 1391
mp 985 6724 1391
mp 6497 6701 6725
intro 6726
intro 6727
gen 6728
gen 6729
mp 6663 6668 6730
intro 6731
mp 6666 6667 6732
intro 6733
mp 6473 6659 6734
intro 6735
intro 6736
mp 6508 1391 1391
intro 6738
intro 6739
mp 6510 1391 6740
intro 6741
dne 6742
mp 6508 6737 6743
intro 6744
intro 6668
intro 6746
mp 6510 1391 6747
intro 6748
dne 6749
mp 6490 6745 6750
intro 6751
mp 6511 6752 1391
mp 6658 1391 6753
intro 6754
gen 6755
mp 6513 6633 6756
intro 6757
dne 6758
mp 6476 1391 6759
intro 6760
gen 6761
mp 6356 6451 6762
intro 6763
dne 6764
intro 6765
mp 6312 1391 1391
intro 6767
intro 6768
mp 6314 1391 6769
intro 6770
dne 6771
mp 6312 6766 6772
intro 6773
mp 6306 1391 1391
intro 6775
intro 6776
mp 6314 1391 6777
intro 6778
dne 6779
mp 6306 6774 6780
intro 6781
mp 6315 1391 1391
intro 6783
intro 6784
mp 6317 1391 6785
intro 6786
dne 6787
mp 6315 6782 6788
intro 6789
mp 6317 1391 1798
intro 6791
dne 6792
mp 634 6790 6793
intro 6794
mp 6318 6795 1391
mp 6350 1391 6796
intro 6797
gen 6798
mp 6320 6337 6799
intro 6800
dne 6801
gen 6802
gen 6803
gen 6804
gen 6805
mp 969 6303 6806
intro 6807
= 174 132
imp 6809 89
all 6810
imp 6811 89
imp 952 6504
imp 6812 6813
all 6814
all 6815
imp 6816 89
all 6817
imp 6818 89
imp 669 6819
all 6820
spec 6820 5 1391
mp 2630 6822 2724
intro 6823
= 174 228
imp 6825 89
all 6826
imp 6827 89
imp 6828 6813
all 6829
all 6830
imp 6831 89
all 6832
imp 6833 89
imp 769 6834
imp 6820 6835
all 6836
= 2 17
imp 6838 89
all 6839
imp 6840 89
imp 366 906
all 6842
all 6843
imp 6844 89
all 6845
imp 6846 89
imp 6841 6847
ind 6820
= 0 290
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
imp 288 6854
imp 6855 89
imp 5230 6856
imp 366 6857
all 6858
all 6859
spec 6845 0 1391
= 391 0
imp 6862 89
all 6863
imp 6864 89
imp 102 1833
imp 6865 6866
spec 1846 0 1847
spec 6867 5 6868
mp 366 6869 1391
spec 102 5 1391
mp 6841 6870 6871
mp 1824 1825 6872
intro 6873
dne 6874
intro 6875
intro 6876
gen 6877
gen 6878
mp 6860 6861 6879
intro 6880
intro 6881
mp 6848 6849 6882
mp 669 1391 1391
imp 985 864
imp 5059 6885
all 6886
all 6887
imp 6888 89
all 6889
imp 6890 89
imp 5520 89
all 6892
imp 952 89
all 6894
imp 6895 89
= 976 290
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
imp 288 6901
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
all 6906
spec 447 230 1391
spec 6907 132 6908
spec 6896 5 6909
imp 5586 6582
imp 453 6911
all 6912
all 6913
imp 6914 89
all 6915
imp 6916 89
* 228 230
s 6918
= 174 6919
imp 6920 89
all 6921
imp 6922 89
* 1 6919
+ 6924 17
= 5 6925
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
imp 6923 6930
imp 6931 89
imp 6695 6582
imp 937 6933
all 6934
all 6935
imp 6936 89
imp 6932 6937
imp 6938 89
imp 6939 89
all 6940
= 59 367
imp 6942 89
all 6943
imp 6944 89
imp 6360 6945
imp 634 6946
all 6947
* 231 367
s 6949
= 174 6950
imp 6951 89
all 6952
imp 6953 89
* 1 6950
+ 6955 17
= 5 6956
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
imp 6954 6961
imp 6962 89
= 367 978
imp 6964 89
all 6965
imp 6966 89
imp 6967 89
imp 975 6968
imp 6969 89
= 117 978
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
imp 975 6975
imp 6976 89
imp 6970 6977
imp 505 6978
all 6979
all 6980
imp 6981 89
imp 6963 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
imp 6360 6987
imp 6948 6988
imp 1275 6989
= 59 454
imp 6991 89
all 6992
imp 6993 89
imp 669 6994
imp 634 6995
all 6996
= 5 6105
imp 6998 89
all 6999
imp 7000 89
imp 7001 89
imp 6104 7002
imp 7003 89
= 454 5579
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
imp 5577 7009
imp 7010 89
= 117 5579
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
imp 5577 7016
imp 7017 89
imp 7011 7018
imp 842 7019
all 7020
all 7021
imp 7022 89
imp 7004 7023
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
imp 6520 7028
imp 6997 7029
imp 2771 7030
all 7031
= 506 850
imp 7033 89
all 7034
imp 7035 89
imp 7036 89
imp 848 7037
imp 7038 89
imp 7039 864
imp 842 7040
all 7041
all 7042
imp 7043 89
imp 838 7044
imp 7045 89
imp 7046 89
all 7047
imp 7048 89
imp 669 7049
imp 831 7050
imp 824 7051
all 7052
all 7053
spec 880 5 1391
spec 7054 117 7055
spec 7032 17 7056
spec 6990 1 7057
mp 710 7058 1391
= 8 454
imp 7060 89
all 7061
imp 7062 89
imp 7063 6945
imp 634 7064
spec 7065 1 1391
mp 634 7066 1391
= 133 367
imp 7068 89
all 7069
imp 7070 89
= 25 230
imp 7072 89
all 7073
imp 7074 89
imp 4521 113
imp 7075 7076
spec 130 1 1391
spec 129 117 7078
spec 7077 230 7079
mp 714 7080 1391
mp 7071 7081 1391
mp 6520 7067 7082
intro 7083
intro 7084
gen 7085
mp 721 7059 7086
= 3125 132
imp 7088 89
all 7089
imp 7090 89
imp 6397 113
imp 5726 7092
spec 129 367 7078
spec 7093 117 7094
* 228 454
s 7096
= 7 7097
imp 7098 89
all 7099
imp 7100 89
* 1 7097
+ 7102 5
= 506 7103
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
imp 7101 7108
imp 7109 89
= 8 506
imp 7111 89
all 7112
imp 7113 89
imp 7110 7114
= 8 976
imp 7116 89
all 7117
imp 7118 89
imp 985 7119
all 7120
= 8 2243
imp 7122 89
all 7123
imp 7124 89
imp 6093 7125
all 7126
all 7127
spec 885 367 1391
spec 7128 230 7129
spec 7121 17 7130
spec 7115 1 7131
mp 5520 7132 1391
mp 7063 7095 7133
mp 7091 7134 1391
mp 714 7087 7135
imp 5609 6977
imp 1447 7137
all 7138
all 7139
imp 7140 89
all 7141
imp 7142 89
spec 7141 1 1391
= 5 230
imp 7145 89
= 391 454
imp 7147 89
all 7148
imp 7149 89
= 367 6231
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
imp 6230 7155
imp 7156 89
= 132 6231
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
imp 6230 7162
imp 7163 89
imp 7157 7164
imp 7150 7165
= 230 5579
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
imp 5577 7171
imp 7172 89
imp 7011 7173
imp 1219 7174
all 7175
spec 7176 5 1391
spec 7166 1 7177
mp 937 7178 1391
* 251 2243
s 7180
= 7 7181
imp 7182 89
all 7183
imp 7184 89
* 1 7181
+ 7186 5
= 2344 7187
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
imp 7185 7192
imp 7193 89
imp 7194 7157
imp 7150 7195
imp 5633 7011
imp 1219 7197
all 7198
spec 7199 5 1391
spec 7196 1 7200
mp 937 7201 1391
mp 5586 7202 1391
mp 6695 7179 7203
intro 7204
= 25 367
imp 7206 89
all 7207
imp 7208 89
spec 5729 230 5730
spec 5732 230 5733
mp 453 7211 1391
mp 7209 7210 7212
mp 7146 7213 1391
mp 937 7205 7214
mp 6582 1391 7215
intro 7216
* 6 506
s 7218
= 174 7219
imp 7220 89
all 7221
imp 7222 89
* 1 7219
+ 7224 17
= 132 7225
imp 7226 89
all 7227
imp 7228 89
imp 7229 89
imp 7223 7230
imp 7231 89
subst 1930 5 230 1391 1932
* 449 976
s 7234
= 7 7235
imp 7236 89
all 7237
imp 7238 89
* 1 7235
+ 7240 5
= 2243 7241
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
imp 7239 7246
imp 7247 89
* 1443 506
s 7249
= 7 7250
imp 7251 89
all 7252
imp 7253 89
* 1 7250
+ 7255 5
= 132 7256
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
imp 7254 7261
imp 7262 89
= 229 7235
imp 7264 89
all 7265
imp 7266 89
+ 7240 132
= 2243 7268
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
imp 7267 7273
imp 7274 89
* 1443 2243
s 7276
= 2234 7277
imp 7278 89
all 7279
imp 7280 89
* 1 7277
+ 7282 230
= 2344 7283
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
imp 7281 7288
imp 7289 89
= 7 7277
imp 7291 89
all 7292
imp 7293 89
+ 7282 5
= 2344 7295
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
imp 7294 7300
imp 7301 89
= 132 1
imp 7302 7303
imp 7290 7304
* 1505 2344
s 7306
= 174 7307
imp 7308 89
all 7309
imp 7310 89
* 1 7307
+ 7312 17
= 2415 7313
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
imp 7311 7318
imp 7319 89
= 7 7307
imp 7321 89
all 7322
imp 7323 89
+ 7312 5
= 2415 7325
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
imp 7324 7330
imp 7331 89
imp 7332 109
imp 7320 7333
all 7334
* 251 2415
s 7336
= 174 7337
imp 7338 89
all 7339
imp 7340 89
* 1 7337
+ 7342 17
= 2939 7343
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
imp 7341 7348
imp 7349 89
= 7 7337
imp 7351 89
all 7352
imp 7353 89
+ 7342 5
= 2939 7355
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
imp 7354 7360
imp 7361 89
imp 7362 109
imp 7350 7363
all 7364
all 7365
= 3371 319
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
imp 317 7371
imp 7372 89
= 3371 331
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
imp 330 7378
imp 7379 89
imp 7380 109
imp 7373 7381
all 7382
all 7383
all 7384
spec 344 976 1391
spec 7385 506 7386
spec 7366 230 7387
spec 7335 117 7388
spec 7305 1 7389
mp 7275 7390 1391
mp 7248 7391 1391
subst 7263 117 1 7392 1391
intro 7393
* 6 2243
s 7395
= 174 7396
imp 7397 89
all 7398
imp 7399 89
* 1 7396
+ 7401 17
= 2344 7402
imp 7403 89
all 7404
imp 7405 89
imp 7406 89
imp 7400 7407
imp 7408 89
= 1 367
refl 230
law 7411
subst 7410 230 5 7233 7412
subst 7409 5 230 7413 1391
mp 7248 7394 7414
subst 7232 230 5 7233 7415
mp 6582 1391 7416
intro 7417
mp 7146 7217 7418
intro 7419
dne 7420
intro 7421
intro 7422
gen 7423
gen 7424
mp 6914 7144 7425
intro 7426
intro 7427
mp 6936 1391 1391
intro 7429
intro 7430
mp 6938 1391 7431
intro 7432
dne 7433
mp 6936 7428 7434
intro 7435
mp 6932 1391 1391
intro 7437
intro 7438
mp 6938 1391 7439
intro 7440
dne 7441
mp 6932 7436 7442
intro 7443
mp 6939 7444 1391
mp 7143 1391 7445
intro 7446
gen 7447
mp 6941 7136 7448
intro 7449
dne 7450
mp 6917 1391 7451
intro 7452
gen 7453
mp 6893 6910 7454
intro 7455
dne 7456
mp 6891 1391 7457
intro 7458
gen 7459
mp 6818 6884 7460
intro 7461
dne 7462
intro 7463
imp 191 113
imp 1877 7465
spec 129 198 7078
spec 7466 17 7467
spec 107 1 1391
mp 107 7468 7469
mp 769 7470 1391
mp 669 7464 7471
intro 7472
intro 7473
gen 7474
mp 6837 6883 7475
mp 6821 6824 7476
intro 7477
intro 7478
intro 7479
gen 7480
gen 7481
gen 7482
gen 7483
mp 919 6808 7484
intro 7485
mp 294 1391 1391
intro 7487
intro 7488
mp 296 1391 7489
intro 7490
dne 7491
+ 5 289
= 7493 132
spec 7073 289 1391
* 5 313
+ 17 7496
= 7497 1
= 1 230
refl 132
law 7500
subst 7499 132 290 1391 7501
spec 2553 289 2554
subst 7498 290 132 7502 7503
mp 7494 7495 7504
intro 7505
mp 7075 1391 7506
intro 7507
gen 7508
mp 293 7492 7509
intro 7510
dne 7511
intro 7512
gen 7513
gen 7514
gen 7515
gen 7516
mp 886 7486 7517
intro 7518
= 7 132
imp 7520 89
all 7521
imp 7522 89
* 6 230
s 7524
* 7525 1
* 6919 17
s 7527
= 7526 7528
imp 7529 89
all 7530
imp 7531 89
imp 7523 7532
all 7533
imp 7534 89
all 7535
imp 209 718
imp 634 7537
all 7538
* 6 367
s 7540
* 7541 1
* 5507 17
s 7543
= 7542 7544
imp 7545 89
all 7546
imp 7547 89
imp 769 7548
all 7549
imp 7550 89
all 7551
imp 7552 89
imp 7539 7553
imp 710 7554
spec 786 17 1391
spec 7555 5 7556
mp 824 7557 1391
mp 831 7558 1391
= 391 6919
imp 7560 89
all 7561
imp 7562 89
+ 6924 117
= 5 7564
imp 7565 89
all 7566
imp 7567 89
imp 7568 89
imp 7563 7569
imp 7570 89
imp 952 6582
imp 937 7572
all 7573
all 7574
imp 7575 89
imp 7571 7576
imp 7577 89
imp 7578 89
all 7579
imp 7580 89
* 313 5
s 7582
* 312 230
+ 7584 17
* 7583 7585
+ 230 7586
= 7587 319
imp 7588 89
all 7589
imp 7590 89
imp 7591 89
imp 317 7592
imp 7593 89
* 6950 117
s 7595
* 6949 454
+ 7597 132
* 7596 7598
+ 454 7599
= 7600 850
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
imp 848 7605
imp 7606 89
imp 857 7607
imp 842 7608
all 7609
all 7610
imp 7611 89
imp 7594 7612
imp 7613 89
s 298
* 283 132
+ 7616 5
* 7615 7617
+ 132 7618
spec 7579 7619 1391
= 25 312
imp 7621 89
all 7622
imp 7623 89
spec 1882 283 1883
= 133 312
imp 7626 89
all 7627
imp 7628 89
= 25 132
imp 7630 89
all 7631
imp 7632 89
= 118 230
imp 7634 89
all 7635
imp 7636 89
imp 4521 126
imp 7637 7638
= 133 17
imp 7640 89
all 7641
imp 7642 89
imp 113 890
imp 7643 7644
all 7645
spec 130 5 1391
spec 7646 117 7647
spec 7639 283 7648
mp 7633 7649 1391
+ 2609 1
= 7651 312
imp 7652 89
all 7653
imp 7654 89
= 133 2609
imp 7656 89
all 7657
imp 7658 89
* 51 230
= 3084 7660
imp 7661 89
all 7662
imp 7663 89
+ 7660 1
= 7665 5
imp 7666 89
all 7667
imp 7668 89
imp 7669 4521
imp 7664 7670
= 3116 17
imp 7672 89
all 7673
imp 7674 89
imp 113 6367
imp 7675 7676
all 7677
spec 130 117 1391
spec 7678 2529 7679
spec 7671 283 7680
= 117 2529
imp 7303 4521
spec 115 117 1391
spec 7683 2529 7684
= 1 2609
spec 56 117 1391
refl 2529
law 7688
subst 7686 2529 117 7687 7689
mp 7682 7685 7690
mp 7659 7681 7691
= 133 132
imp 7693 89
all 7694
imp 7695 89
= 420 251
imp 7697 89
all 7698
imp 7699 89
= 420 228
imp 7701 89
all 7702
imp 7703 89
= 7665 236
imp 7705 89
all 7706
imp 7707 89
imp 4521 7708
imp 7704 7709
= 420 231
imp 7711 89
all 7712
imp 7713 89
+ 2518 1
= 7715 526
imp 7716 89
all 7717
imp 7718 89
imp 113 7719
imp 7714 7720
all 7721
= 7715 153
imp 7723 89
all 7724
imp 7725 89
imp 113 7726
imp 824 7727
all 7728
all 7729
spec 162 51 1391
spec 7730 173 7731
spec 7722 117 7732
spec 7710 117 7733
spec 424 17 1391
mp 7700 7734 7735
spec 97 117 1391
mp 7696 7736 7737
mp 7655 7692 7738
mp 7629 7650 7739
mp 7624 7625 7740
mp 317 1391 7741
* 1 7617
+ 7743 132
* 7744 284
+ 7745 5
= 7619 7746
spec 7589 7744 1391
s 801
* 7749 7585
+ 230 7750
* 1 7585
+ 7752 230
* 7753 313
+ 7754 17
= 7751 7755
* 6919 1
s 7757
* 6918 367
+ 7759 5
* 7758 7760
+ 367 7761
* 1 7760
+ 7763 367
* 7764 6919
+ 7765 5
= 7762 7766
all 7767
* 6950 1
s 7769
* 6949 17
+ 7771 5
* 7770 7772
+ 17 7773
* 1 7772
+ 7775 17
* 7776 6950
+ 7777 5
= 7774 7778
all 7779
all 7780
spec 799 283 1391
spec 7781 132 7782
spec 7768 5 7783
spec 7756 1 7784
mp 7747 7748 7785
intro 7786
mp 7591 7742 7787
intro 7788
mp 7594 1391 7789
* 844 1
= 7791 7599
imp 7792 89
all 7793
imp 7794 89
* 6068 1
= 7796 5
imp 7797 89
all 7798
imp 7799 89
+ 506 5
= 7801 6105
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
imp 6104 7806
imp 7807 89
imp 7800 7808
imp 6112 7809
+ 7759 117
* 7528 7811
= 174 6114
imp 7813 89
all 7814
imp 7815 89
+ 6119 17
= 976 7817
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
imp 7816 7822
imp 7823 89
* 6114 1
= 7825 5
imp 7826 89
all 7827
imp 7828 89
+ 976 5
= 7830 7817
imp 7831 89
all 7832
imp 7833 89
imp 7834 89
imp 7816 7835
imp 7836 89
imp 7829 7837
imp 7824 7838
all 7839
= 174 6703
imp 7841 89
all 7842
imp 7843 89
+ 6708 17
= 2243 7845
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
imp 7844 7850
imp 7851 89
* 6703 1
= 7853 5
imp 7854 89
all 7855
imp 7856 89
+ 2243 5
= 7858 7845
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
imp 7844 7863
imp 7864 89
imp 7857 7865
imp 7852 7866
all 7867
all 7868
= 2344 319
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
imp 317 7874
imp 7875 89
+ 2344 5
= 7877 319
imp 7878 89
all 7879
imp 7880 89
imp 7881 89
imp 317 7882
imp 7883 89
imp 805 7884
imp 7876 7885
all 7886
all 7887
all 7888
spec 819 367 1391
spec 7889 230 7890
spec 7869 5 7891
spec 7840 1 7892
spec 7810 7812 7893
mp 857 7894 1391
= 7791 7596
imp 7896 89
all 7897
imp 7898 89
* 449 454
s 7900
* 7901 132
s 7902
= 7796 7903
imp 7904 89
all 7905
imp 7906 89
* 7903 5
= 7796 7908
imp 7909 89
all 7910
imp 7911 89
imp 7907 7912
= 7825 17
imp 7914 89
all 7915
imp 7916 89
= 7825 69
imp 7918 89
all 7919
imp 7920 89
imp 7917 7921
all 7922
spec 654 7525 1391
spec 7923 7528 7924
spec 7913 7811 7925
= 7 367
imp 7927 89
all 7928
imp 7929 89
* 6 454
s 7931
* 7932 1
= 7933 7903
imp 7934 89
all 7935
imp 7936 89
imp 7930 7937
spec 7938 5 1391
mp 842 7939 1391
mp 7899 7926 7940
mp 7795 7895 7941
intro 7942
intro 7943
gen 7944
gen 7945
mp 7611 7790 7946
intro 7947
mp 7614 7620 7948
intro 7949
mp 7581 1391 7950
intro 7951
gen 7952
mp 7536 7559 7953
intro 7954
dne 7955
intro 7956
intro 7957
intro 7958
gen 7959
gen 7960
gen 7961
gen 7962
mp 881 7519 7963
intro 7964
mp 317 1391 1391
intro 7966
intro 7967
mp 325 1391 7968
intro 7969
dne 7970
mp 317 1391 7971
mp 323 1391 1391
intro 7973
intro 7974
mp 325 1391 7975
intro 7976
dne 7977
+ 367 17
= 7979 7564
imp 7980 89
all 7981
imp 7982 89
= 7757 17
imp 7984 89
all 7985
+ 454 117
+ 6955 132
= 7987 7988
imp 7989 89
all 7990
imp 7991 89
* 8 6919
+ 7993 117
= 7979 7994
spec 7990 8 1391
* 18 6950
+ 7997 132
= 4199 7998
* 5 6919
+ 8000 117
= 1 454
refl 367
law 8003
subst 8002 367 8001 1391 8004
* 17 6950
+ 8006 132
+ 8007 1
= 8008 7998
* 6950 5
= 1 8010
refl 7757
law 8012
subst 8011 7757 17 1391 8013
subst 1642 17 7757 8014 1644
+ 8007 8010
= 8016 1
* 132 230
* 1 8018
* 5 8018
+ 595 117
+ 8020 8021
+ 5 8022
+ 2733 8023
+ 8019 8024
+ 1 8025
= 1 7998
= 7998 1
+ 8020 595
+ 5 8029
+ 2733 8030
+ 8019 8031
+ 1 8032
+ 8033 117
* 230 367
* 5 8035
* 17 8035
* 17 367
+ 8037 8038
+ 17 8039
+ 368 8040
+ 8036 8041
+ 5 8042
+ 8043 132
= 8044 1
+ 8032 117
+ 1 8046
+ 8042 132
+ 5 8048
= 8049 8
= 8048 1
+ 8031 117
+ 8019 8052
+ 8041 132
+ 8036 8054
+ 8036 1
= 8055 8056
= 8054 1
+ 8030 117
+ 2733 8059
+ 8040 132
+ 368 8061
+ 368 1
= 8062 8063
= 8061 1
+ 8029 117
+ 5 8066
+ 8039 132
+ 17 8068
= 8069 25
+ 8039 1
+ 8038 1
+ 8037 8072
= 8071 8073
* 367 454
* 117 8075
+ 8076 5
+ 8077 1
+ 8076 8
= 8078 8079
all 8080
spec 23 8020 1391
spec 8081 595 8082
spec 8074 117 8083
refl 8067
law 8085
subst 8070 8066 8022 8084 8086
+ 8040 1
+ 17 8071
= 8088 8089
+ 117 8
= 164 8091
all 8092
spec 23 5 1391
spec 8093 8029 8094
spec 8090 117 8095
subst 8065 8067 8023 8087 8096
refl 8060
law 8098
subst 8064 8059 8023 8097 8099
+ 8041 1
+ 368 8088
= 8101 8102
* 17 454
+ 8104 5
+ 8105 1
+ 8104 8
= 8106 8107
all 8108
spec 23 2733 1391
spec 8109 8030 8110
spec 8103 117 8111
subst 8058 8060 8024 8100 8112
refl 8053
law 8114
subst 8057 8052 8024 8113 8115
+ 8042 1
+ 8036 8101
= 8117 8118
* 17 8075
+ 8120 5
+ 8121 1
+ 8120 8
= 8122 8123
all 8124
spec 23 8019 1391
spec 8125 8031 8126
spec 8119 117 8127
subst 8051 8053 8025 8116 8128
refl 8047
law 8130
subst 8050 8046 8025 8129 8131
+ 8043 1
+ 5 8117
= 8133 8134
spec 23 1 1391
spec 22 8032 8136
spec 8135 117 8137
subst 8045 8047 8026 8132 8138
= 7998 4887
= 7997 1
+ 8018 230
+ 51 8142
* 13 8143
+ 5 17
+ 8035 367
+ 51 8146
* 8145 8147
= 8148 1
+ 8019 2733
+ 1 8150
+ 8151 8030
+ 8036 368
+ 5 8153
+ 8154 8040
= 8155 1
+ 8150 8030
+ 1 8157
+ 8153 8040
+ 5 8159
= 8160 8
+ 8153 1
+ 8036 8063
= 8162 8163
spec 8125 2733 8126
spec 8164 8030 8165
refl 8158
law 8167
subst 8161 8157 8032 8166 8168
+ 8154 1
+ 5 8162
= 8170 8171
spec 22 8150 8136
spec 8172 8030 8173
subst 8156 8158 8033 8169 8174
* 1 8143
* 5 8143
+ 8176 8177
* 5 8147
* 17 8147
+ 8179 8180
= 8181 1
+ 8151 8177
+ 8154 8180
= 8184 8170
= 8180 1
* 5 8142
+ 1057 8187
* 17 51
* 17 8146
+ 8189 8190
= 8191 1
+ 5 8187
+ 17 8190
= 8194 25
+ 8035 1
* 17 8196
+ 8037 70
= 8197 8198
* 117 8
+ 153 643
= 8200 8201
all 8202
spec 74 5 1391
spec 8203 8018 8204
spec 8199 230 8205
refl 8193
law 8207
subst 8195 8187 8029 8206 8208
+ 1 8190
= 8191 8210
refl 8188
law 8212
subst 8211 1057 5 3882 8213
subst 8192 8193 8030 8209 8214
* 17 420
+ 8189 70
= 8216 8217
spec 8203 51 8204
spec 8218 8142 8219
subst 8186 8188 8030 8215 8220
refl 8183
law 8222
subst 8185 8177 8030 8221 8223
+ 1 8180
= 8181 8225
= 8179 1
* 1 8142
+ 52 8228
* 5 8146
+ 1057 8230
= 8231 1
+ 1 8228
+ 5 8230
= 8234 8
* 5 8196
+ 8036 59
= 8236 8237
spec 74 1 1391
spec 73 8018 8239
spec 8238 230 8240
refl 8233
law 8242
subst 8235 8228 8150 8241 8243
+ 1 8230
= 8231 8245
spec 53 1 1391
refl 8229
law 8248
subst 8246 52 1 8247 8249
subst 8232 8233 8151 8244 8250
* 5 420
+ 1057 59
= 8252 8253
spec 73 51 8239
spec 8254 8142 8255
subst 8227 8229 8151 8251 8256
refl 8178
law 8258
subst 8226 8176 8151 8257 8259
subst 8182 8183 8152 8224 8260
* 8145 1
+ 59 70
= 8262 8263
spec 80 1 1391
spec 79 5 8265
spec 8264 8143 8266
subst 8149 8178 8152 8261 8267
subst 8149 8152 8033 8175 8268
* 13 6919
* 8145 6950
= 8271 8262
= 6950 1
+ 8142 51
+ 8146 51
= 8275 1
+ 51 230
+ 8018 8277
+ 8035 420
+ 51 8196
= 8279 8280
+ 8075 8
+ 8075 1
+ 5 8283
= 8282 8284
all 8285
spec 34 8018 1391
spec 8286 51 8287
spec 8281 230 8288
+ 8018 4241
+ 367 51
+ 8035 8291
= 8292 8196
+ 1 367
= 3116 8294
spec 15 230 1391
spec 8295 51 8296
refl 8290
law 8298
subst 8293 4241 8277 8297 8299
+ 8146 1
+ 8035 3116
= 8301 8302
+ 8075 5
+ 8304 1
= 8305 8282
all 8306
spec 23 8018 1391
spec 8307 230 8308
spec 8303 51 8309
subst 8276 8290 8278 8300 8310
subst 8276 8278 8143 8289 8311
s 8142
= 1 8275
+ 8142 0
s 8315
+ 8146 0
s 8317
= 8318 198
add0 8142
law 8320
refl 8316
law 8322
subst 8319 8315 8142 8321 8323
addS 8142 0
law 8325
subst 8276 8316 8313 8324 8326
refl 8274
law 8328
subst 8314 8274 8313 8327 8329
= 6950 198
= 6949 1
* 4227 230
* 8277 367
= 8334 1
+ 230 8018
spec 8295 8018 8296
+ 7660 8018
* 51 367
+ 8339 8035
+ 1 8035
= 8340 8341
spec 56 230 1391
refl 8338
law 8344
subst 8342 7660 230 8343 8345
* 8277 1
+ 55 2732
= 8347 8348
spec 4879 132 4880
spec 8349 230 8350
subst 8335 8338 8336 8346 8351
subst 8335 8336 8142 8337 8352
= 6949 3974
= 231 1
= 1 4241
= 4241 1
= 3793 198
add0 132
law 8359
refl 4894
law 8361
subst 8358 4893 132 8360 8362
addS 132 0
law 8364
subst 8357 4894 228 8363 8365
refl 4239
law 8367
subst 8356 4239 228 8366 8368
subst 8355 4239 4227 4244 8369
refl 6918
law 8371
subst 8354 228 4227 8370 8372
subst 8332 8333 8142 8353 8373
refl 6919
law 8375
subst 8331 6918 8142 8374 8376
subst 8273 8313 8274 8330 8377
subst 8273 8274 8143 8312 8378
refl 8270
law 8380
subst 8272 6919 8143 8379 8381
= 7997 6955
spec 2553 1 2554
refl 7993
law 8385
subst 8383 8 13 8384 8386
subst 8141 8270 8144 8382 8387
subst 8141 8144 8033 8269 8388
refl 7994
law 8390
subst 8140 7993 8033 8389 8391
subst 8028 8034 8026 8139 8392
subst 8027 7994 8026 8393 8391
+ 8023 8151
+ 8038 132
+ 8037 8396
+ 17 8397
+ 8398 8154
= 8399 1
+ 2733 8022
+ 8019 8401
+ 1 8402
+ 5 8403
+ 368 8397
+ 8036 8405
+ 5 8406
+ 17 8407
= 8408 1
+ 5 8402
+ 1 8410
+ 17 8406
+ 5 8412
= 8413 8
= 8412 1
+ 5 8401
+ 8019 8416
+ 17 8405
+ 8036 8418
= 8419 8056
+ 17 8063
+ 368 25
= 8421 8422
+ 5 118
= 8091 8424
all 8425
spec 34 5 1391
spec 8426 2733 8427
spec 8423 8022 8428
refl 8417
law 8430
subst 8420 8416 8024 8429 8431
+ 17 8056
+ 8036 25
= 8433 8434
spec 8426 8019 8427
spec 8435 8401 8436
subst 8415 8417 8025 8432 8437
refl 8411
law 8439
subst 8414 8410 8025 8438 8440
spec 8426 1 8427
spec 32 8402 8442
subst 8409 8411 8026 8441 8443
+ 8022 8151
+ 5 8445
+ 8397 8154
+ 17 8447
= 8448 25
= 8447 1
+ 2733 8021
+ 8019 8451
+ 1 8452
+ 8020 8453
+ 368 8396
+ 8036 8455
+ 5 8456
+ 8037 8457
= 8458 1
+ 8020 8452
+ 1 8460
+ 8037 8456
+ 5 8462
= 8463 8
= 8462 1
+ 8020 8451
+ 8019 8466
+ 8037 8455
+ 8036 8468
= 8469 8056
+ 8037 8063
+ 8037 1
+ 368 8472
= 8471 8473
+ 8076 1
+ 5 8475
= 8079 8476
all 8477
spec 34 8020 1391
spec 8478 2733 8479
spec 8474 8021 8480
refl 8467
law 8482
subst 8470 8466 8401 8481 8483
+ 8037 8056
+ 8036 8472
= 8485 8486
spec 8478 8019 8479
spec 8487 8451 8488
subst 8465 8467 8402 8484 8489
refl 8461
law 8491
subst 8464 8460 8402 8490 8492
+ 8037 8
+ 5 8472
= 8494 8495
spec 8478 1 8479
spec 8496 8452 8497
subst 8459 8461 8403 8493 8498
+ 8021 8151
+ 8020 8500
+ 8396 8154
+ 8037 8502
= 8503 8472
= 8502 1
+ 2733 117
+ 8019 8506
+ 1 8507
+ 595 8508
+ 368 132
+ 8036 8510
+ 5 8511
+ 8038 8512
= 8513 1
+ 595 8507
+ 1 8515
+ 8038 8511
+ 5 8517
= 8518 8
= 8517 1
+ 595 8506
+ 8019 8521
+ 8038 8510
+ 8036 8523
= 8524 8056
+ 8038 8063
+ 368 8072
= 8526 8527
+ 5009 8
+ 5009 1
+ 5 8530
= 8529 8531
all 8532
spec 34 595 1391
spec 8533 2733 8534
spec 8528 117 8535
refl 8522
law 8537
subst 8525 8521 8451 8536 8538
+ 8038 8056
+ 8036 8072
= 8540 8541
spec 8533 8019 8534
spec 8542 8506 8543
subst 8520 8522 8452 8539 8544
refl 8516
law 8546
subst 8519 8515 8452 8545 8547
+ 8038 8
+ 5 8072
= 8549 8550
spec 8533 1 8534
spec 8551 8507 8552
subst 8514 8516 8453 8548 8553
+ 117 8151
+ 595 8555
+ 132 8154
+ 8038 8557
= 8558 8072
= 8557 1
+ 117 8150
+ 1 8561
+ 132 8153
+ 5 8563
= 8564 8
= 8563 1
+ 117 2733
+ 8019 8567
+ 132 368
+ 8036 8569
= 8570 8056
spec 4888 2733 4889
refl 8568
law 8573
subst 8571 8567 8506 8572 8574
+ 132 8056
+ 8036 133
= 8576 8577
+ 230 8
+ 5 3084
= 8579 8580
all 8581
spec 34 117 1391
spec 8582 8019 8583
spec 8578 2733 8584
subst 8566 8568 8507 8575 8585
refl 8562
law 8587
subst 8565 8561 8507 8586 8588
spec 8582 1 8583
spec 4234 8150 8590
subst 8560 8562 8508 8589 8591
refl 8556
law 8593
subst 8559 8555 8508 8592 8594
+ 8396 1
+ 8038 133
= 8596 8597
+ 5009 5
+ 8599 1
= 8600 8529
all 8601
spec 23 595 1391
spec 8602 117 8603
spec 8598 8151 8604
subst 8505 8556 8509 8595 8605
subst 8505 8509 8453 8554 8606
refl 8501
law 8608
subst 8504 8500 8453 8607 8609
+ 8397 1
+ 8037 8596
= 8611 8612
spec 8081 8021 8082
spec 8613 8151 8614
subst 8450 8501 8454 8610 8615
subst 8450 8454 8403 8499 8616
refl 8446
law 8618
subst 8449 8445 8403 8617 8619
+ 8398 1
+ 17 8611
= 8621 8622
spec 8093 8022 8094
spec 8623 8151 8624
subst 8400 8446 8404 8620 8625
subst 8400 8404 8026 8444 8626
+ 8023 7757
+ 8398 8010
= 8629 8621
= 8010 1
* 8143 1
* 8147 5
= 8633 1
* 8142 1
+ 55 8635
* 8146 5
+ 348 8637
= 8638 1
+ 1 8635
+ 5 8637
= 8641 8
= 8637 1
* 8018 1
+ 8644 2732
* 8035 5
+ 8646 2631
= 8647 1
+ 8019 2732
+ 8036 2631
= 8650 8056
* 367 1
= 8652 3974
spec 66 230 1391
spec 8653 1 8654
refl 8649
law 8656
subst 8651 2732 2733 8655 8657
+ 1 2631
= 8647 8659
= 8646 1
* 132 2733
* 230 368
= 8663 1
* 4105 230
* 595 1
* 5 2732
= 8666 8667
spec 85 132 4101
spec 8668 230 8669
* 3227 230
* 4116 367
= 8672 3974
spec 2734 1 2735
refl 8671
law 8675
subst 8673 3227 4105 8674 8676
= 1 8672
* 2631 1
* 367 59
= 8679 8680
all 8681
spec 86 132 1391
spec 8682 1 8683
spec 4119 230 8684
subst 8678 8671 8662 8685 8676
subst 8664 8671 8665 8677 8686
subst 8664 8665 8019 8670 8687
* 132 2732
* 230 2631
= 8690 2732
refl 8689
law 8692
subst 8691 2732 2733 8655 8693
* 8035 1
* 230 8652
= 8695 8696
spec 8682 230 8683
spec 8697 1 8698
subst 8661 8689 8662 8694 8699
subst 8661 8662 8019 8688 8700
refl 8645
law 8702
subst 8660 8644 8019 8701 8703
subst 8648 8649 8150 8658 8704
* 8146 1
+ 8695 8652
= 8706 8707
* 8304 1
* 8075 1
+ 8710 59
= 8709 8711
all 8712
spec 80 8018 1391
spec 8713 230 8714
spec 8708 1 8715
subst 8643 8645 8150 8705 8716
refl 8640
law 8718
subst 8642 8635 8150 8717 8719
+ 1 8637
= 8638 8721
spec 56 1 1391
refl 8636
law 8724
subst 8722 55 1 8723 8725
subst 8639 8640 8151 8720 8726
* 8147 1
+ 55 8706
= 8728 8729
spec 4879 8142 4880
spec 8730 1 8731
subst 8634 8636 8151 8727 8732
= 8010 64
subst 8734 6919 8143 8379 8013
subst 8631 8632 8151 8733 8735
refl 8628
law 8737
subst 8630 7757 8151 8736 8738
+ 1 8010
= 8016 8740
= 8007 1
= 8007 4887
= 8006 1
= 8006 70
refl 8000
law 8746
subst 8745 6919 8143 8379 8747
subst 8744 8177 8030 8221 8748
refl 8001
law 8750
subst 8743 8000 8030 8749 8751
subst 8742 8059 8023 8097 8752
+ 8001 7757
refl 8754
law 8755
subst 8741 8001 8023 8753 8756
subst 8017 8628 8395 8739 8757
subst 8017 8395 8026 8627 8758
subst 8017 8026 7994 8394 8759
subst 8009 7757 17 8015 8760
subst 7999 8001 367 8005 8761
mp 7995 7996 8762
intro 8763
mp 7992 1391 8764
intro 8765
gen 8766
mp 7986 1391 8767
intro 8768
dne 8769
mp 7983 1391 8770
intro 8771
gen 8772
mp 322 7978 8773
intro 8774
dne 8775
mp 810 7972 8776
intro 8777
intro 8778
intro 8779
gen 8780
gen 8781
gen 8782
gen 8783
gen 8784
mp 820 7965 8785
intro 8786
+ 3789 17
* 920 8788
+ 117 8789
= 8790 1
* 1 4705
* 17 117
* 1 8793
* 117 117
* 17 8795
* 1 8796
+ 17 8793
+ 5 8798
+ 8797 8799
+ 8794 8800
+ 8792 8801
+ 64 8802
* 5 8788
+ 8804 117
* 8805 228
+ 8806 17
= 1 8807
= 8807 1
+ 8797 8798
+ 8794 8810
+ 8792 8811
+ 64 8812
+ 8813 5
* 5 17
* 5 4710
* 117 132
* 5 8817
* 132 132
* 117 8819
* 5 8820
+ 117 8817
+ 8821 8822
+ 8818 8823
+ 8816 8824
+ 8815 8825
+ 8826 17
= 8827 1
+ 8812 5
+ 64 8829
+ 8825 17
+ 8815 8831
+ 8815 1
= 8832 8833
= 8831 1
+ 8811 5
+ 8792 8836
+ 8824 17
+ 8816 8838
+ 8816 1
= 8839 8840
= 8838 1
+ 8810 5
+ 8794 8843
+ 8823 17
+ 8818 8845
+ 8818 1
= 8846 8847
= 8845 1
+ 8798 5
+ 8797 8850
+ 8822 17
+ 8821 8852
+ 8821 1
= 8853 8854
= 8852 1
+ 5 8793
+ 17 8857
+ 117 25
+ 17 118
= 8859 8860
spec 4235 5 4236
spec 8861 8793 8862
+ 8793 5
+ 17 8864
+ 8817 17
+ 117 8866
= 8867 118
+ 8817 1
+ 1 8817
= 8869 8870
spec 15 8793 1391
spec 8871 5 8872
refl 8865
law 8874
subst 8868 8864 8857 8873 8875
+ 8822 1
+ 117 8869
= 8877 8878
spec 4254 8793 4255
spec 8879 5 8880
subst 8856 8865 8858 8876 8881
subst 8856 8858 8799 8863 8882
refl 8851
law 8884
subst 8855 8850 8799 8883 8885
+ 8823 1
+ 8821 8877
= 8887 8888
* 230 230
* 132 8890
* 17 8891
+ 8892 5
+ 8893 1
+ 8892 8
= 8894 8895
all 8896
spec 23 8797 1391
spec 8897 8798 8898
spec 8889 5 8899
subst 8849 8851 8800 8886 8900
refl 8844
law 8902
subst 8848 8843 8800 8901 8903
+ 8824 1
+ 8818 8887
= 8905 8906
* 17 8018
+ 8908 5
+ 8909 1
+ 8908 8
= 8910 8911
all 8912
spec 23 8794 1391
spec 8913 8810 8914
spec 8907 5 8915
subst 8842 8844 8801 8904 8916
refl 8837
law 8918
subst 8841 8836 8801 8917 8919
+ 8825 1
+ 8816 8905
= 8921 8922
* 17 1026
+ 8924 5
+ 8925 1
+ 8924 8
= 8926 8927
all 8928
spec 23 8792 1391
spec 8929 8811 8930
spec 8923 5 8931
subst 8835 8837 8802 8920 8932
refl 8830
law 8934
subst 8834 8829 8802 8933 8935
+ 8826 1
+ 8815 8921
= 8937 8938
+ 8864 1
+ 8793 8
= 8940 8941
all 8942
spec 23 64 1391
spec 8943 8812 8944
spec 8939 5 8945
subst 8828 8830 8803 8936 8946
= 8807 42
= 8806 1
+ 8794 17
+ 64 8950
* 8951 4173
+ 8818 117
+ 8815 8953
* 8954 4227
= 8955 1
+ 64 8792
+ 8957 8811
+ 8815 8816
+ 8959 1
+ 8815 8840
= 8960 8961
spec 8943 8792 8944
spec 8962 8811 8963
* 64 4173
* 8950 4173
+ 8965 8966
* 8815 4227
* 8953 4227
+ 8968 8969
= 8970 1
+ 8957 8966
+ 8959 8969
= 8973 8960
= 8969 1
+ 8794 8797
+ 8976 8798
+ 8818 8821
+ 8978 1
+ 8818 8854
= 8979 8980
spec 8913 8797 8914
spec 8981 8798 8982
* 8794 4173
* 17 4173
+ 8984 8985
* 8818 4227
* 117 4227
+ 8987 8988
= 8989 1
+ 8976 8985
+ 8978 8988
= 8992 8979
= 8988 1
+ 8189 8793
+ 5125 8817
= 8996 8870
spec 53 17 1391
refl 8995
law 8999
subst 8997 8189 17 8998 9000
* 117 420
+ 5125 643
= 9002 9003
* 132 8
+ 2623 3227
= 9005 9006
all 9007
spec 74 17 1391
spec 9008 51 9009
spec 9004 117 9010
subst 8994 8995 8798 9001 9011
refl 8991
law 9013
subst 8993 8985 8798 9012 9014
+ 1 8988
= 8989 9016
= 8987 1
* 8794 51
* 8794 117
+ 9019 9020
* 8818 51
* 8818 132
+ 9022 9023
= 9024 1
+ 8794 9020
+ 8818 9023
= 9027 8847
= 9023 1
* 8793 117
* 1 9030
* 8817 132
* 5 9032
= 9033 59
* 8817 1
* 117 3227
= 9035 9036
all 4115
spec 86 17 1391
spec 9038 117 9039
spec 9037 117 9040
refl 9031
law 9042
subst 9034 9030 8796 9041 9043
* 8818 1
* 5 9035
= 9045 9046
spec 85 8793 4101
spec 9047 117 9048
subst 9029 9031 8797 9044 9049
refl 9026
law 9051
subst 9028 9020 8797 9050 9052
+ 1 9023
= 9024 9054
spec 53 8794 1391
refl 9021
law 9057
subst 9055 9019 8794 9056 9058
subst 9025 9026 8976 9053 9059
* 8818 420
+ 9022 9045
= 9061 9062
* 8908 8
* 8908 5
* 8908 1
+ 9065 9066
= 9064 9067
all 9068
spec 74 8794 1391
spec 9069 51 9070
spec 9063 117 9071
subst 9018 9021 8976 9060 9072
refl 8986
law 9074
subst 9017 8984 8976 9073 9075
subst 8990 8991 8977 9015 9076
* 8953 1
+ 9045 643
= 9078 9079
* 8909 1
+ 9066 59
= 9081 9082
all 9083
spec 80 8794 1391
spec 9084 17 9085
spec 9080 4173 9086
subst 8975 8986 8977 9077 9087
subst 8975 8977 8811 8983 9088
refl 8972
law 9090
subst 8974 8966 8811 9089 9091
+ 1 8969
= 8970 9093
= 8968 1
* 64 51
* 64 117
+ 9096 9097
* 8815 51
* 8815 132
+ 9099 9100
= 9101 1
+ 64 9097
+ 8815 9100
= 9104 8833
* 8815 1
* 5 70
= 9106 9107
spec 85 5 4101
spec 9108 117 9109
refl 9103
law 9111
subst 9105 9097 8792 9110 9112
+ 1 9100
= 9101 9114
spec 53 64 1391
refl 9098
law 9117
subst 9115 9096 64 9116 9118
subst 9102 9103 8957 9113 9119
* 8815 420
+ 9099 9106
= 9121 9122
* 8793 8
* 8793 5
* 8793 1
+ 9125 9126
= 9124 9127
all 9128
spec 74 64 1391
spec 9129 51 9130
spec 9123 117 9131
subst 9095 9098 8957 9120 9132
refl 8967
law 9134
subst 9094 8965 8957 9133 9135
subst 8971 8972 8958 9092 9136
* 8954 1
+ 9106 9078
= 9138 9139
* 8864 1
+ 9126 59
= 9141 9142
all 9143
spec 80 64 1391
spec 9144 8950 9145
spec 9140 4173 9146
subst 8956 8967 8958 9137 9147
subst 8956 8958 8813 8964 9148
* 8951 251
* 8954 228
= 9151 9138
refl 9150
law 9153
subst 9152 251 4173 4907 9154
* 1 228
= 8806 9156
= 8805 1
+ 64 8794
+ 9159 17
+ 8815 8818
+ 9161 1
+ 8815 8847
= 9162 9163
spec 8943 8794 8944
spec 9164 17 9165
= 8805 4199
= 8804 1
* 1 8857
* 5 25
+ 8815 59
= 9170 9171
spec 73 5 8239
spec 9172 8793 9173
= 8804 59
= 8788 1
= 8788 42
spec 4106 17 4107
refl 789
law 9179
subst 9177 699 8793 9178 9180
subst 9176 8864 8857 8873 9181
refl 792
law 9183
subst 9175 789 8857 9182 9184
subst 9168 9169 9159 9174 9185
refl 793
law 9187
subst 9167 792 9159 9186 9188
subst 9158 9160 8951 9166 9189
refl 794
law 9191
subst 9157 793 8951 9190 9192
subst 8949 9150 8952 9155 9193
subst 8949 8952 8813 9149 9194
refl 795
law 9196
subst 8948 794 8813 9195 9197
subst 8809 8814 8803 8947 9198
subst 8808 795 8803 9199 9197
+ 8797 8857
+ 8794 9201
+ 8792 9202
+ 64 9203
+ 17 9204
+ 17 8817
+ 8821 9206
+ 8818 9207
+ 8816 9208
+ 8815 9209
+ 117 9210
= 9211 1
+ 17 9203
+ 64 9213
+ 117 9209
+ 8815 9215
= 9216 8833
= 9215 1
+ 17 9202
+ 8792 9219
+ 117 9208
+ 8816 9221
= 9222 8840
= 9221 1
+ 17 9201
+ 8794 9225
+ 117 9207
+ 8818 9227
= 9228 8847
= 9227 1
+ 8797 8858
+ 117 9206
+ 8821 9232
= 9233 8854
refl 9231
law 9235
subst 9234 8858 8799 8863 9236
+ 117 8854
+ 8821 118
= 9238 9239
spec 4235 8797 4236
spec 9240 8857 9241
subst 9230 9231 8800 9237 9242
refl 9226
law 9244
subst 9229 9225 8800 9243 9245
+ 117 8847
+ 8818 118
= 9247 9248
spec 4235 8794 4236
spec 9249 9201 9250
subst 9224 9226 8801 9246 9251
refl 9220
law 9253
subst 9223 9219 8801 9252 9254
+ 117 8840
+ 8816 118
= 9256 9257
spec 4235 8792 4236
spec 9258 9202 9259
subst 9218 9220 8802 9255 9260
refl 9214
law 9262
subst 9217 9213 8802 9261 9263
+ 117 8833
+ 8815 118
= 9265 9266
spec 4235 64 4236
spec 9267 9203 9268
subst 9212 9214 8803 9264 9269
= 8790 118
= 8789 1
+ 1 553
+ 51 9273
* 9274 8857
+ 5 2515
+ 51 9276
* 9277 9206
= 9278 1
+ 8792 8976
+ 64 9280
+ 8857 9281
+ 8816 8978
+ 8815 9283
+ 9206 9284
= 9285 1
+ 8797 8793
+ 8794 9287
+ 8792 9288
+ 64 9289
+ 5 9290
+ 8821 8817
+ 8818 9292
+ 8816 9293
+ 8815 9294
+ 17 9295
= 9296 1
+ 5 9289
+ 64 9298
+ 17 9294
+ 8815 9300
= 9301 8833
= 9300 1
+ 5 9288
+ 8792 9304
+ 17 9293
+ 8816 9306
= 9307 8840
= 9306 1
+ 5 9287
+ 8794 9310
+ 17 9292
+ 8818 9312
= 9313 8847
+ 17 8854
+ 8821 25
= 9315 9316
spec 8426 8797 8427
spec 9317 8793 9318
refl 9311
law 9320
subst 9314 9310 9201 9319 9321
+ 17 8847
+ 8818 25
= 9323 9324
spec 8426 8794 8427
spec 9325 9287 9326
subst 9309 9311 9202 9322 9327
refl 9305
law 9329
subst 9308 9304 9202 9328 9330
+ 17 8840
+ 8816 25
= 9332 9333
spec 8426 8792 8427
spec 9334 9288 9335
subst 9303 9305 9203 9331 9336
refl 9299
law 9338
subst 9302 9298 9203 9337 9339
+ 17 8833
+ 8815 25
= 9341 9342
spec 8426 64 8427
spec 9343 9289 9344
subst 9297 9299 9204 9340 9345
+ 8793 9281
+ 5 9347
+ 8817 9284
+ 17 9349
= 9350 25
= 9349 1
+ 8793 9280
+ 64 9353
+ 8817 9283
+ 8815 9355
= 9356 8833
= 9355 1
+ 8793 8976
+ 8792 9359
+ 8817 8978
+ 8816 9361
= 9362 8840
= 9361 1
+ 8793 8797
+ 8794 9365
+ 8817 8821
+ 8818 9367
= 9368 8847
spec 8871 8797 8872
refl 9366
law 9371
subst 9369 9365 9287 9370 9372
+ 8817 8847
+ 8818 8869
= 9374 9375
+ 8018 8
+ 8018 1
+ 5 9378
= 9377 9379
all 9380
spec 34 8793 1391
spec 9381 8794 9382
spec 9376 8797 9383
subst 9364 9366 9288 9373 9384
refl 9360
law 9386
subst 9363 9359 9288 9385 9387
+ 8817 8840
+ 8816 8869
= 9389 9390
spec 9381 8792 9382
spec 9391 8976 9392
subst 9358 9360 9289 9388 9393
refl 9354
law 9395
subst 9357 9353 9289 9394 9396
+ 8817 8833
+ 8815 8869
= 9398 9399
spec 9381 64 9382
spec 9400 9280 9401
subst 9352 9354 9290 9397 9402
refl 9348
law 9404
subst 9351 9347 9290 9403 9405
+ 9206 1
+ 17 8869
= 9407 9408
spec 8093 8793 8094
spec 9409 9281 9410
subst 9286 9348 9291 9406 9411
subst 9286 9291 9204 9346 9412
* 51 8857
* 9273 8857
+ 9414 9415
* 51 9206
* 9276 9206
+ 9417 9418
= 9419 1
+ 8857 9415
+ 9206 9418
= 9422 9407
= 9418 1
+ 8792 8797
+ 9159 9425
+ 8816 8821
+ 9161 9427
= 9428 1
+ 8794 9425
+ 64 9430
+ 8818 9427
+ 8815 9432
= 9433 8833
+ 8818 8840
+ 8816 8847
= 9435 9436
+ 8908 1
+ 5 9438
= 8911 9439
all 9440
spec 34 8794 1391
spec 9441 8792 9442
spec 9437 8797 9443
refl 9431
law 9445
subst 9434 9430 9280 9444 9446
spec 9164 9425 9165
subst 9429 9431 9281 9447 9448
* 553 8857
+ 9169 9450
* 5 9206
* 2515 9206
+ 9452 9453
= 9454 1
+ 9159 9450
+ 9161 9453
= 9457 9162
= 9453 1
* 553 5
* 553 8793
+ 9460 9461
* 2515 17
* 2515 8817
+ 9463 9464
= 9465 1
+ 8792 9461
+ 8816 9464
= 9468 8840
= 9464 1
* 117 8793
* 1 9471
* 132 8817
* 5 9473
= 9474 59
= 9473 1
* 699 117
* 3789 132
= 9478 4105
refl 9477
law 9480
subst 9479 699 8793 9178 9481
= 1 9478
* 3789 1
* 132 643
= 9484 9485
spec 4120 17 4121
spec 9486 117 9487
subst 9483 9477 9471 9488 9481
subst 9476 9477 9030 9482 9489
subst 9476 9030 8796 9041 9490
refl 9472
law 9492
subst 9475 9471 8796 9491 9493
spec 4100 8793 4102
subst 9470 9472 8797 9494 9495
refl 9467
law 9497
subst 9469 9461 8797 9496 9498
+ 1 9464
= 9465 9500
= 9463 1
* 1 153
* 5 151
= 9504 59
refl 9503
law 9506
subst 9505 153 4705 4718 9507
spec 4100 5 4102
subst 9502 9503 8792 9508 9509
refl 9462
law 9511
subst 9501 9460 8792 9510 9512
subst 9466 9467 9425 9499 9513
* 2515 25
+ 9463 4098
= 9515 9516
* 2493 8
* 2493 5
* 2493 1
+ 9519 9520
= 9518 9521
all 9522
spec 74 553 1391
spec 9523 5 9524
spec 9517 8793 9525
subst 9459 9462 9425 9514 9526
refl 9456
law 9528
subst 9458 9450 9425 9527 9529
+ 1 9453
= 9454 9531
refl 9451
law 9533
subst 9532 9169 9159 9174 9534
subst 9455 9456 9426 9530 9535
* 9276 1
+ 59 4098
= 9537 9538
spec 79 553 8265
spec 9539 8857 9540
subst 9424 9451 9426 9536 9541
subst 9424 9426 9281 9449 9542
refl 9421
law 9544
subst 9423 9415 9281 9543 9545
+ 1 9418
= 9419 9547
= 9417 1
* 51 8793
+ 348 9550
* 51 8817
+ 2518 9552
= 9553 1
+ 5 9550
+ 17 9552
= 9556 25
spec 56 8793 1391
refl 9555
law 9559
subst 9557 9550 8793 9558 9560
+ 1 9552
= 9553 9562
refl 9551
law 9564
subst 9563 348 5 2576 9565
subst 9554 9555 8857 9561 9566
* 51 25
+ 2518 55
= 9568 9569
* 51 8
+ 348 55
= 9571 9572
all 9573
spec 74 51 1391
spec 9574 5 9575
spec 9570 8793 9576
subst 9549 9551 8857 9567 9577
refl 9416
law 9579
subst 9548 9414 8857 9578 9580
subst 9420 9421 9282 9546 9581
* 9277 1
+ 55 9537
= 9583 9584
spec 4879 9273 4880
spec 9585 8857 9586
subst 9279 9416 9282 9582 9587
subst 9279 9282 9204 9413 9588
* 9274 789
* 9277 8788
= 9591 9583
refl 9590
law 9593
subst 9592 789 8857 9182 9594
* 1 8788
= 8789 9596
= 920 1
+ 9273 51
+ 9276 51
= 9600 1
+ 51 553
+ 1 9602
+ 5 420
+ 51 8
= 9604 9605
spec 34 1 1391
spec 33 51 9607
spec 9606 553 9608
+ 553 51
+ 1 9610
+ 2515 51
+ 5 9612
= 9613 8
+ 2515 1
+ 1 2515
= 9615 9616
spec 15 553 1391
spec 9617 51 9618
refl 9611
law 9620
subst 9614 9610 9602 9619 9621
+ 9276 1
+ 5 9615
= 9623 9624
spec 22 553 8136
spec 9625 51 9626
subst 9601 9611 9603 9622 9627
subst 9601 9603 9274 9609 9628
s 9273
= 1 9600
+ 9273 0
s 9632
+ 9276 0
s 9634
= 9635 198
add0 9273
law 9637
refl 9633
law 9639
subst 9636 9632 9273 9638 9640
addS 9273 0
law 9642
subst 9601 9633 9630 9641 9643
refl 9599
law 9645
subst 9631 9599 9630 9644 9646
= 920 198
= 236 1
* 4173 1
* 4227 5
= 9651 1
+ 55 643
+ 348 2623
= 9654 1
+ 1 643
+ 5 2623
= 9657 8
refl 9656
law 9659
subst 9658 643 553 4108 9660
+ 1 2623
= 9654 9662
refl 9653
law 9664
subst 9663 55 1 8723 9665
subst 9655 9656 9273 9661 9666
spec 4875 1 4881
subst 9652 9653 9273 9667 9668
= 236 64
refl 256
law 9671
subst 9670 251 4173 4907 9672
subst 9649 9650 9273 9669 9673
refl 788
law 9675
subst 9648 256 9273 9674 9676
subst 9598 9630 9599 9647 9677
subst 9598 9599 9274 9629 9678
refl 790
law 9680
subst 9597 788 9274 9679 9681
subst 9272 9590 9275 9595 9682
subst 9272 9275 9204 9589 9683
refl 791
law 9685
subst 9271 790 9204 9684 9686
subst 8791 9205 8803 9270 9687
subst 8791 8803 795 9200 9688
gen 9689
gen 9690
gen 9691
gen 9692
mp 800 8787 9693
intro 9694
imp 769 7532
all 9696
imp 9697 89
all 9698
imp 9699 89
imp 209 9700
all 9701
spec 9701 1 1391
spec 97 1 1391
mp 97 9703 9704
intro 9705
imp 268 7532
all 9707
imp 9708 89
all 9709
imp 9710 89
imp 224 9711
imp 9701 9712
all 9713
= 7 0
imp 9715 89
all 9716
imp 9717 89
imp 9718 778
all 9719
imp 9720 89
all 9721
imp 9722 89
imp 102 9723
ind 9701
* 6 117
s 9726
* 9727 1
* 284 0
s 9729
= 9728 9730
imp 9731 89
all 9732
imp 9733 89
imp 9718 9734
all 9735
spec 9721 0 1391
spec 186 1 1391
imp 102 191
imp 366 9739
all 1835
spec 130 198 1391
spec 9741 0 9742
spec 9740 1 9743
mp 9718 9744 1391
mp 102 9745 4536
mp 185 9738 9746
intro 9747
dne 9748
intro 9749
gen 9750
mp 9736 9737 9751
intro 9752
intro 9753
mp 9724 9725 9754
spec 7466 5 7467
mp 107 9756 7469
mp 224 9757 1391
mp 209 1391 9758
= 7 228
imp 9760 89
all 9761
imp 9762 89
* 6950 17
s 9764
= 7542 9765
imp 9766 89
all 9767
imp 9768 89
imp 9763 9769
all 9770
imp 9771 89
all 9772
imp 9773 89
* 730 5
= 9775 7758
imp 9776 89
all 9777
imp 9778 89
imp 9779 89
all 9780
= 118 117
imp 9782 89
all 9783
imp 9784 89
* 844 5
= 9786 7770
imp 9787 89
all 9788
imp 9789 89
imp 9790 89
all 9791
imp 9792 89
imp 7523 9793
imp 7696 9794
imp 6948 9795
imp 1275 9796
imp 6520 6994
imp 634 9798
all 9799
* 939 5
s 7796
= 9801 9802
imp 9803 89
all 9804
imp 9805 89
imp 9806 89
all 9807
imp 9808 89
imp 224 9809
imp 7075 9810
imp 9800 9811
imp 2771 9812
all 9813
= 59 506
imp 9815 89
all 9816
imp 9817 89
imp 714 9818
imp 634 9819
all 9820
* 971 5
* 6213 1
s 9823
= 9822 9824
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
all 9829
imp 9830 89
imp 224 9831
imp 725 9832
imp 9821 9833
imp 2824 9834
all 9835
all 9836
spec 746 117 1391
spec 9837 17 9838
spec 9814 17 9839
spec 9797 5 9840
mp 710 9841 1391
mp 721 9842 1391
spec 97 17 1391
mp 9785 9843 9844
mp 993 9845 1391
= 7 231
imp 9847 89
all 9848
imp 9849 89
* 7901 17
s 9851
= 7933 9852
imp 9853 89
all 9854
imp 9855 89
imp 9850 9856
all 9857
imp 9858 89
all 9859
imp 9860 89
= 7 449
imp 9862 89
all 9863
imp 9864 89
* 7219 1
* 7250 17
s 9867
= 9866 9868
imp 9869 89
all 9870
imp 9871 89
imp 9865 9872
all 9873
imp 9874 89
all 9875
imp 9876 89
* 132 9852
+ 9878 17
* 7901 9879
s 9880
= 7933 9881
imp 9882 89
all 9883
imp 9884 89
imp 9850 9885
all 9886
* 17 7758
+ 9888 1
spec 9875 9889 1391
* 971 1
= 9891 5
imp 9892 89
all 9893
imp 9894 89
s 8010
* 7596 9896
* 117 9896
+ 9898 5
* 6950 9899
s 9900
= 1 9881
* 7901 1
s 9903
* 132 9904
+ 9905 1
* 7901 9906
s 9907
* 7903 9904
= 9908 9909
* 7250 1
s 9911
* 5 9912
+ 9913 1
* 7250 9914
s 9915
* 7250 5
s 9917
* 9918 9912
= 9916 9919
all 9920
spec 757 6950 1391
spec 9921 117 9922
spec 9910 5 9923
refl 9901
law 9925
subst 9902 9901 9897 9924 9926
= 1 132
imp 9928 89
* 7903 9852
= 7933 9930
imp 9931 89
all 9932
imp 9933 89
* 7250 230
s 9935
= 9891 9936
imp 9937 89
all 9938
imp 9939 89
* 9936 5
= 9891 9941
imp 9942 89
all 9943
imp 9944 89
imp 9940 9945
= 7853 17
imp 9947 89
all 9948
imp 9949 89
= 7853 69
imp 9951 89
all 9952
imp 9953 89
imp 9950 9954
all 9955
* 198 367
s 9957
spec 654 9958 1391
spec 9956 7596 9959
spec 9946 9896 9960
= 7 230
imp 9962 89
all 9963
imp 9964 89
= 9866 9936
imp 9966 89
all 9967
imp 9968 89
imp 7930 9969
spec 9970 1 1391
spec 215 1 1391
spec 214 132 9972
spec 657 1 1391
spec 656 132 9974
mp 9850 9975 1391
mp 6360 9973 9976
mp 9929 9977 1391
mp 9965 9971 9978
mp 7937 9961 9979
mp 9934 1391 9980
intro 9981
* 7250 117
s 9983
* 9936 9984
= 9866 9985
imp 9986 89
all 9987
imp 9988 89
subst 1404 1 132 1391 1620
* 449 506
s 9991
* 9992 1
= 9993 5
imp 9994 89
all 9995
imp 9996 89
* 9896 7596
= 1 9930
* 7903 1
* 1 7903
= 10000 10001
spec 66 7596 1391
spec 10002 9896 10003
refl 9897
law 10005
subst 9999 9897 9998 10004 10006
* 6183 1
= 10008 9852
imp 10009 89
all 10010
imp 10011 89
= 9993 9984
imp 10013 89
all 10014
imp 10015 89
* 9984 5
= 9993 10017
imp 10018 89
all 10019
imp 10020 89
imp 10016 10021
* 1443 976
s 10023
* 10024 1
= 10025 17
imp 10026 89
all 10027
imp 10028 89
= 10025 69
imp 10030 89
all 10031
imp 10032 89
imp 10029 10033
all 10034
spec 654 6154 1391
spec 10035 9896 10036
spec 10022 7596 10037
* 6154 17
= 10039 9896
spec 10010 17 1391
mp 10040 10041 1391
intro 10042
mp 10012 10038 10043
subst 9997 9998 9897 10007 10044
subst 9989 132 1 9990 10045
mp 9934 1391 10046
intro 10047
mp 9929 9982 10048
intro 10049
dne 10050
subst 9895 9897 9901 9927 10051
intro 10052
gen 10053
mp 9887 9890 10054
intro 10055
mp 9877 1391 10056
intro 10057
gen 10058
mp 9778 1391 10059
intro 10060
dne 10061
mp 9861 1391 10062
intro 10063
gen 10064
mp 9781 9846 10065
intro 10066
dne 10067
mp 9774 1391 10068
intro 10069
gen 10070
mp 9699 9759 10071
intro 10072
dne 10073
intro 10074
intro 10075
gen 10076
mp 9714 9755 10077
mp 9702 9706 10078
intro 10079
intro 10080
gen 10081
gen 10082
mp 787 9695 10083
intro 10084
* 17 4671
+ 10086 5
* 117 10087
s 10088
= 10089 1
* 17 17
* 5 10091
* 1 10092
+ 4884 8815
+ 10093 10094
+ 51 10095
s 699
* 10097 4671
= 1 10098
= 10098 1
+ 51 8815
+ 51 4884
* 10101 10102
+ 51 8793
* 10104 4706
= 10105 1
+ 10093 8815
+ 10102 10107
* 5 8796
+ 10109 8793
+ 4706 10110
= 10111 1
+ 4884 10107
+ 51 10113
+ 4705 10110
+ 51 10115
= 10116 420
+ 10109 1
+ 4705 10118
+ 4705 1
+ 10109 10120
= 10119 10121
+ 4710 8
+ 5 4711
= 10123 10124
all 10125
spec 34 4884 1391
spec 10126 10093 10127
spec 10122 8815 10128
refl 10114
law 10130
subst 10117 10113 10095 10129 10131
+ 4706 1
+ 51 10120
= 10133 10134
+ 2549 1
= 10136 9605
all 10137
spec 23 51 1391
spec 10138 4884 10139
spec 10135 10107 10140
subst 10112 10114 10096 10132 10141
* 51 10102
* 8815 10102
+ 10143 10144
* 51 4706
* 8793 4706
+ 10146 10147
= 10148 1
+ 10102 10144
+ 4706 10147
= 10151 10133
= 10147 1
+ 8815 10093
+ 8793 1
+ 1 8793
= 10155 10156
spec 15 8815 1391
spec 10157 10093 10158
* 8815 4884
+ 9099 10160
* 8793 51
* 8793 4705
+ 10162 10163
= 10164 1
+ 8815 10160
+ 8793 10163
= 10167 10155
= 10163 1
* 1 10091
* 5 10170
* 5 8795
* 17 10172
= 10173 1
* 64 10091
spec 9108 10091 9109
* 59 10091
* 69 8795
* 1 8795
= 10178 10179
= 70 4884
spec 66 5 1391
spec 10181 1 10182
refl 10177
law 10184
subst 10180 59 64 10183 10185
= 1 10178
* 153 1
* 117 59
= 10188 10189
all 10190
spec 86 5 1391
spec 10191 1 10192
spec 84 10091 10193
subst 10187 10177 10171 10194 10185
subst 10174 10177 10175 10186 10195
subst 10174 10175 10093 10176 10196
* 17 4884
* 5 10198
* 117 4705
* 17 10200
= 10201 70
= 10200 1
* 4884 17
* 4705 1
* 5 643
= 10205 10206
spec 85 17 4101
spec 10207 17 10208
* 70 17
* 153 117
= 10211 553
= 643 553
spec 66 17 1391
spec 10213 1 10214
refl 10210
law 10216
subst 10212 70 4884 10215 10217
= 1 10211
spec 9038 1 9039
spec 10190 17 10220
subst 10219 10210 10198 10221 10217
subst 10203 10210 10204 10218 10222
subst 10203 10204 10170 10209 10223
refl 10199
law 10225
subst 10202 10198 10170 10224 10226
* 17 643
= 9126 10228
spec 10191 17 10192
spec 10229 4884 10230
subst 10169 10199 10171 10227 10231
subst 10169 10171 10093 10197 10232
refl 10166
law 10234
subst 10168 10160 10093 10233 10235
+ 1 10163
= 10164 10237
spec 53 8815 1391
refl 10161
law 10240
subst 10238 9099 8815 10239 10241
subst 10165 10166 10154 10236 10242
* 8793 420
+ 10162 9126
= 10244 10245
* 8817 8
* 8817 5
+ 10248 9035
= 10247 10249
all 10250
spec 74 8815 1391
spec 10251 51 10252
spec 10246 4884 10253
subst 10153 10161 10154 10243 10254
subst 10153 10154 10107 10159 10255
refl 10150
law 10257
subst 10152 10144 10107 10256 10258
+ 1 10147
= 10148 10260
= 10146 1
* 51 4884
+ 5109 10263
* 51 4705
+ 5109 10265
= 10266 1
+ 51 10263
+ 51 10265
= 10269 420
spec 56 4884 1391
refl 10268
law 10272
subst 10270 10263 4884 10271 10273
+ 1 10265
= 10266 10275
refl 10264
law 10277
subst 10276 5109 51 5110 10278
subst 10267 10268 10102 10274 10279
* 51 420
+ 5109 55
= 10281 10282
spec 9574 51 9575
spec 10283 4884 10284
subst 10262 10264 10102 10280 10285
refl 10145
law 10287
subst 10261 10143 10102 10286 10288
subst 10149 10150 10108 10259 10289
* 10104 1
+ 55 9126
= 10291 10292
spec 4879 8815 4880
spec 10293 10102 10294
subst 10106 10145 10108 10290 10295
subst 10106 10108 10096 10142 10296
* 10101 748
* 10104 4671
= 10299 10291
= 4671 1
+ 4884 51
+ 1 4705
= 10120 10303
spec 15 4884 1391
spec 10304 51 10305
s 4884
= 1 4709
= 4709 1
+ 4884 0
s 10310
= 4729 198
add0 4884
law 10313
refl 10311
law 10315
subst 10312 10310 4884 10314 10316
addS 4884 0
law 10318
subst 10309 10311 10307 10317 10319
refl 10302
law 10321
subst 10308 10302 10307 10320 10322
= 4671 198
refl 748
law 10325
subst 10324 70 4884 10215 10326
subst 10301 10307 10302 10323 10327
subst 10301 10302 10102 10306 10328
refl 10298
law 10330
subst 10300 748 10102 10329 10331
* 1 4671
= 10098 10333
= 10097 1
+ 8815 51
spec 10157 51 10158
s 8815
+ 8793 51
= 1 10339
= 10339 1
+ 8815 0
s 10342
+ 8793 0
s 10344
= 10345 198
add0 8815
law 10347
refl 10343
law 10349
subst 10346 10342 8815 10348 10350
addS 8815 0
law 10352
subst 10341 10343 10338 10351 10353
refl 10336
law 10355
subst 10340 10336 10338 10354 10356
= 10097 198
spec 10213 5 10214
refl 753
law 10360
subst 10358 69 8815 10359 10361
subst 10335 10338 10336 10357 10362
subst 10335 10336 10101 10337 10363
refl 754
law 10365
subst 10334 753 10101 10364 10366
subst 10100 10298 10103 10332 10367
subst 10100 10103 10096 10297 10368
subst 10099 754 10096 10369 10366
+ 10095 51
+ 4705 8793
+ 10109 10372
+ 10373 51
= 10374 1
+ 51 10094
+ 10093 10376
+ 10109 420
+ 51 10118
= 10378 10379
* 17 8820
+ 10381 8
+ 10381 1
+ 5 10383
= 10382 10384
all 10385
spec 34 10093 1391
spec 10386 51 10387
spec 10380 10094 10388
+ 10094 51
+ 10093 10390
+ 10372 51
+ 10109 10392
= 10393 10118
= 10392 1
+ 4884 10101
+ 4705 420
= 10397 10134
spec 10126 51 10127
spec 10398 8815 10399
+ 4884 10336
+ 4705 10339
= 10402 10120
refl 10401
law 10404
subst 10403 10336 10101 10337 10405
+ 10372 1
+ 4705 10155
= 10407 10408
+ 4710 5
+ 10410 1
= 10411 10123
all 10412
spec 23 4884 1391
spec 10413 8815 10414
spec 10409 51 10415
subst 10395 10401 10396 10406 10416
subst 10395 10396 10376 10400 10417
refl 10391
law 10419
subst 10394 10390 10376 10418 10420
+ 10373 1
+ 10109 10407
= 10422 10423
+ 10381 5
+ 10425 1
= 10426 10382
all 10427
spec 23 10093 1391
spec 10428 10094 10429
spec 10424 51 10430
subst 10375 10391 10377 10421 10431
subst 10375 10377 10096 10389 10432
s 10095
= 1 10374
+ 10095 0
s 10436
+ 10373 0
s 10438
= 10439 198
add0 10095
law 10441
refl 10437
law 10443
subst 10440 10436 10095 10442 10444
addS 10095 0
law 10446
subst 10375 10437 10434 10445 10447
refl 10371
law 10449
subst 10435 10371 10434 10448 10450
= 10089 198
= 10088 1
* 1 8815
+ 10454 5
+ 1 10455
* 17 10456
* 5 8793
+ 10458 17
+ 5 10459
* 117 10460
= 10461 1
* 17 10455
+ 70 10463
* 117 10459
+ 153 10465
= 10466 1
+ 4884 10463
+ 4705 10465
= 10469 10120
= 10465 1
* 17 10454
+ 10472 69
* 117 10458
+ 10474 699
= 10475 1
+ 10093 69
+ 10109 699
= 10478 10118
refl 10477
law 10480
subst 10479 69 8815 10359 10481
+ 1 699
= 10475 10483
= 10474 1
* 17 8815
* 1 10486
* 5 9471
= 10488 59
= 9471 1
* 8815 17
spec 10229 17 10230
* 69 17
= 9477 553
refl 10493
law 10495
subst 10494 69 8815 10359 10496
= 1 9477
* 699 1
* 117 70
= 10499 10500
spec 9038 5 9039
spec 10501 17 10502
subst 10498 10493 10486 10503 10496
subst 10490 10493 10491 10497 10504
subst 10490 10491 10092 10492 10505
refl 10487
law 10507
subst 10489 10486 10092 10506 10508
* 4884 8815
spec 10207 8815 10208
* 70 8815
* 153 8793
= 10513 8794
refl 10512
law 10515
subst 10514 70 4884 10215 10516
= 1 10513
spec 10190 8815 10220
subst 10518 10512 10472 10519 10516
subst 10485 10512 10510 10517 10520
subst 10485 10510 10487 10511 10521
subst 10485 10487 10093 10509 10522
refl 10473
law 10524
subst 10484 10472 10093 10523 10525
subst 10476 10477 10107 10482 10526
+ 10458 1
* 117 10528
+ 10474 643
= 10529 10530
spec 9008 10454 9009
spec 10531 5 10532
subst 10471 10473 10107 10527 10533
refl 10468
law 10535
subst 10470 10463 10107 10534 10536
+ 1 10465
= 10466 10538
refl 10464
law 10540
subst 10539 70 4884 10215 10541
subst 10467 10468 10113 10537 10542
spec 9008 1 9009
spec 8202 10455 10544
subst 10462 10464 10113 10543 10545
subst 10462 10113 10095 10129 10546
= 10088 643
= 10087 1
+ 10455 1
+ 10459 5
= 10551 1
+ 10454 13
+ 10458 8
+ 5 10528
= 10554 10555
* 17 8817
+ 10557 8
+ 10557 1
+ 5 10559
= 10558 10560
all 10561
spec 34 10454 1391
spec 10562 1 10563
spec 10556 5 10564
+ 10454 8
+ 10458 18
= 10567 10528
refl 10566
law 10569
subst 10568 8 13 8384 10570
+ 10459 1
+ 10458 25
= 10572 10573
+ 10557 5
+ 10575 1
= 10576 10558
all 10577
spec 23 10454 1391
spec 10578 5 10579
spec 10574 1 10580
subst 10552 10566 10553 10571 10581
subst 10552 10553 10456 10565 10582
= 10087 13
= 10086 1
* 5 10102
* 17 4706
= 10587 1
+ 5 10454
spec 2553 10454 2554
* 5 4884
+ 1057 10591
* 17 4705
+ 8189 10593
= 10594 1
+ 5 10591
+ 17 10593
= 10597 25
= 10593 1
* 64 17
spec 9108 17 9109
* 59 17
* 69 117
= 10603 553
refl 10602
law 10605
subst 10604 59 64 10183 10606
= 1 10603
spec 84 17 10193
subst 10608 10602 10591 10609 10606
subst 10599 10602 10600 10607 10610
subst 10599 10600 10454 10601 10611
refl 10596
law 10613
subst 10598 10591 10454 10612 10614
+ 1 10593
= 10594 10616
refl 10592
law 10618
subst 10617 1057 5 3882 10619
subst 10595 10596 10589 10615 10620
spec 8218 4884 8219
subst 10588 10592 10589 10621 10622
subst 10588 10589 10455 10590 10623
= 10086 70
refl 749
law 10626
subst 10625 748 10102 10329 10627
subst 10585 10586 10455 10624 10628
refl 750
law 10630
subst 10584 749 10455 10629 10631
subst 10549 10550 10456 10583 10632
refl 751
law 10634
subst 10548 750 10456 10633 10635
subst 10453 10457 10095 10547 10636
refl 752
law 10638
subst 10452 751 10095 10637 10639
subst 10090 10434 10371 10451 10640
subst 10090 10371 10096 10433 10641
subst 10090 10096 754 10370 10642
gen 10643
gen 10644
gen 10645
mp 758 10085 10646
intro 10647
* 5507 5
* 6154 1
s 10650
= 10649 10651
imp 10652 89
all 10653
imp 10654 89
imp 10655 89
all 10656
imp 10657 89
= 58 230
imp 10659 89
all 10660
spec 6947 198 1391
spec 424 1 1391
mp 424 10662 10663
= 118 132
imp 10665 89
all 10666
imp 10667 89
imp 890 191
imp 6812 10669
spec 9741 17 9742
spec 10670 117 10671
+ 198 5
= 10673 17
spec 767 5 1391
+ 6 17
= 10676 1
+ 51 13
+ 173 5
= 1 10679
= 10679 1
+ 4171 5
= 10682 1
+ 51 18
= 10684 420
refl 9605
law 10686
subst 10685 8 13 8384 10687
+ 4171 1
+ 51 25
= 10689 10690
spec 10138 5 10139
spec 10691 1 10692
subst 10683 9605 10678 10688 10693
= 10679 13
refl 7
law 10696
subst 10695 6 2549 2583 10697
subst 10681 10136 10678 10694 10698
subst 10680 7 10678 10699 10697
+ 420 5
spec 10138 1 10139
spec 10137 5 10702
= 10676 42
= 6 1
spec 15 1 1391
spec 14 51 10706
= 1 2552
= 2552 1
+ 1 0
s 10710
= 2560 198
add0 1
law 10713
refl 10711
law 10715
subst 10712 10710 1 10714 10716
addS 1 0
law 10718
subst 10709 10711 198 10717 10719
refl 4716
law 10721
subst 10708 4716 198 10720 10722
subst 10705 4716 420 10707 10723
refl 10673
law 10725
subst 10704 198 420 10724 10726
subst 10677 10701 10678 10703 10727
subst 10677 10678 7 10700 10728
subst 10677 7 17 1391 10729
mp 10674 10675 10730
intro 10731
mp 769 10672 10732
mp 10668 10733 1391
mp 7523 10664 10734
* 7097 5
s 10008
= 10736 10737
imp 10738 89
all 10739
imp 10740 89
imp 10741 89
all 10742
imp 10743 89
* 5507 1
* 5506 5506
* 5506 10746
s 10747
= 10745 10748
imp 10749 89
all 10750
= 420 5506
imp 10752 89
all 10753
imp 10754 89
spec 697 726 1391
= 420 236
imp 10757 89
all 10758
imp 10759 89
imp 634 10760
imp 7704 10761
spec 641 173 1391
spec 10762 230 10763
mp 7700 10764 7735
mp 2771 10765 1391
mp 10755 10756 10766
* 231 506
s 10768
* 10769 5
s 9993
= 10770 10771
imp 10772 89
all 10773
imp 10774 89
imp 10775 89
all 10776
imp 10777 89
* 228 7096
* 4634 10779
+ 10780 5
* 7097 10781
= 10782 10737
imp 10783 89
all 10784
imp 10785 89
* 251 5506
* 1076 10787
+ 10788 1
spec 10776 10789 1391
* 5507 10789
* 6154 10788
s 10792
= 10791 10793
spec 10784 10788 1391
= 10782 1
* 5507 10788
+ 10797 10745
* 7097 10780
+ 10799 10736
= 10800 1
+ 10797 10748
* 7096 7096
* 7096 10803
s 10804
+ 10799 10805
= 10806 1
* 843 10788
s 10808
+ 10797 10809
* 6067 10780
s 10811
+ 10799 10812
= 10813 1
+ 5507 843
* 10815 10788
s 10816
+ 7097 6067
* 10818 10780
s 10819
* 1 10780
s 10821
= 10820 10822
= 1 6183
= 6183 1
+ 251 173
* 10826 367
s 10827
+ 228 251
* 10829 454
s 10830
= 10831 1
+ 5506 843
s 10833
= 1 10818
+ 7097 1
+ 7096 1
s 10837
= 10836 10838
spec 11 5506 1391
spec 10839 843 10840
refl 10815
law 10842
subst 10835 10815 10834 10841 10843
= 10831 198
* 10829 1
+ 239 256
= 10846 10847
+ 231 5
* 10849 1
* 231 1
+ 10851 59
= 10850 10852
all 10853
spec 80 251 1391
spec 10854 173 10855
spec 10848 367 10856
refl 10828
law 10858
subst 10845 10827 10833 10857 10859
subst 10832 10834 10815 10844 10860
s 3994
= 6183 10862
+ 251 17
s 10864
= 1 10829
addS 251 17
law 10867
refl 10826
law 10869
subst 10866 10826 10865 10868 10870
= 231 198
+ 228 117
= 1 10873
refl 10864
law 10875
subst 10874 10864 132 1391 10876
refl 228
law 10878
subst 10872 132 10864 10877 10879
subst 8355 10865 10826 10871 10880
refl 6154
law 10882
subst 10863 228 10826 10881 10883
subst 10825 10828 10815 10861 10884
subst 10824 6154 10815 10885 10883
refl 10817
law 10887
subst 10823 10815 6154 10886 10888
+ 10797 10808
s 10890
+ 10799 10811
s 10892
= 10893 198
= 1 10819
* 10818 1
* 7097 1
* 6067 1
+ 10897 10898
= 10896 10899
+ 10769 5
* 10901 1
* 10769 1
+ 10903 59
= 10902 10904
all 10905
spec 80 5507 1391
spec 10906 843 10907
spec 10900 10788 10908
refl 10816
law 10910
subst 10895 10816 10890 10909 10911
refl 10891
law 10913
subst 10894 10890 10816 10912 10914
addS 10797 10808
law 10916
subst 10814 10891 10817 10915 10917
subst 10814 10817 10793 10889 10918
+ 10799 198
= 10806 10920
= 1 10811
= 10811 1
* 173 1076
* 367 10787
* 10924 10925
* 454 10779
* 1 10927
= 10928 10804
* 251 4634
= 1 10930
= 10930 1
* 173 5
* 251 10933
* 251 17
* 228 10935
= 10936 239
refl 10934
law 10938
subst 10937 10933 367 1391 10939
+ 10458 4705
+ 8815 10941
+ 5 10942
= 1 10936
= 10936 1
+ 5 8815
* 4173 10946
* 4227 8798
= 10948 1
+ 10946 10941
+ 8798 1
+ 17 10155
= 10951 10952
spec 8093 8815 8094
spec 10953 10941 10954
* 51 10946
* 117 10946
+ 10956 10957
* 51 8798
* 132 8798
+ 10959 10960
= 10961 1
+ 10946 10957
+ 8798 10960
= 10964 10951
= 10960 1
+ 4705 10458
spec 4713 10458 4714
* 117 8815
+ 153 10969
* 132 8793
+ 151 10971
= 10972 1
+ 4705 10969
+ 4710 10971
= 10975 4711
= 10971 1
* 5 699
* 17 3789
= 10979 70
refl 10978
law 10981
subst 10980 699 8793 9178 10982
* 4705 17
* 4710 1
* 17 3227
= 10985 10986
spec 10191 117 10192
spec 10987 17 10988
* 153 17
* 151 117
= 10991 553
refl 10990
law 10993
subst 10992 153 4705 4718 10994
= 1 10991
* 151 1
* 132 70
= 10997 10998
spec 4120 5 4121
spec 10999 17 11000
subst 10996 10990 10969 11001 10994
subst 10977 10990 10984 10995 11002
subst 10977 10984 10978 10989 11003
subst 10977 10978 10458 10983 11004
refl 10974
law 11006
subst 10976 10969 10458 11005 11007
+ 1 10971
= 10972 11009
refl 10970
law 11011
subst 11010 153 4705 4718 11012
subst 10973 10974 10967 11008 11013
* 132 25
+ 151 3227
= 11015 11016
* 230 8
+ 4116 2732
= 11018 11019
all 11020
spec 74 117 1391
spec 11021 5 11022
spec 11017 8815 11023
subst 10966 10970 10967 11014 11024
subst 10966 10967 10941 10968 11025
refl 10963
law 11027
subst 10965 10957 10941 11026 11028
+ 1 10960
= 10961 11030
= 10959 1
* 51 8815
+ 348 11033
+ 2518 9550
= 11035 1
+ 5 11033
+ 17 9550
= 11038 25
spec 56 8815 1391
refl 11037
law 11041
subst 11039 11033 8815 11040 11042
+ 1 9550
= 11035 11044
refl 11034
law 11046
subst 11045 348 5 2576 11047
subst 11036 11037 10946 11043 11048
spec 9570 8815 9576
subst 11032 11034 10946 11049 11050
refl 10958
law 11052
subst 11031 10956 10946 11051 11053
subst 10962 10963 10950 11029 11054
spec 4875 10946 4881
subst 10949 10958 10950 11055 11056
subst 10949 10950 10943 10955 11057
* 4173 10933
* 4227 10935
= 11060 4873
= 10935 1
* 4171 5
* 4173 17
= 11064 1
+ 348 69
+ 2518 699
= 11067 1
+ 5 69
+ 17 699
= 11070 25
refl 11069
law 11072
subst 11071 69 8815 10359 11073
= 11067 10483
refl 11066
law 11076
subst 11075 348 5 2576 11077
subst 11068 11069 10946 11074 11078
= 9650 9653
spec 4879 17 4880
spec 11080 5 11081
subst 11065 11066 10946 11079 11082
= 10935 4884
refl 10933
law 11085
subst 11084 173 4171 4217 11086
subst 11062 11063 10946 11083 11087
refl 11059
law 11089
subst 11061 10933 10946 11088 11090
* 1 10935
= 10936 11092
subst 11093 251 4173 4907 10939
subst 10945 11059 10947 11091 11094
subst 10945 10947 10943 11058 11095
subst 10944 10934 10943 11096 10939
* 4171 4852
+ 17 4710
* 4173 11099
= 11100 1
+ 8815 10458
+ 4852 11102
+ 8793 10557
+ 11099 11104
= 11105 1
+ 4705 11102
+ 5 11107
+ 4710 11104
+ 17 11109
= 11110 25
= 11109 1
+ 8815 10967
+ 4710 10557
+ 8793 11114
= 11115 10155
refl 11113
law 11117
subst 11116 10967 10941 10968 11118
+ 4710 10155
+ 8793 4711
= 11120 11121
+ 1026 8
+ 1026 1
+ 5 11124
= 11123 11125
all 11126
spec 34 4705 1391
spec 11127 8815 11128
spec 11122 10458 11129
subst 11112 11113 10942 11119 11130
refl 11108
law 11132
subst 11111 11107 10942 11131 11133
+ 11099 1
+ 17 4711
= 11135 11136
spec 8093 4705 8094
spec 11137 11102 11138
subst 11106 11108 10943 11134 11139
* 51 4852
* 17 4852
+ 11141 11142
* 51 11099
* 117 11099
+ 11144 11145
= 11146 1
+ 4852 11142
+ 11099 11145
= 11149 11135
= 11145 1
+ 69 10593
* 117 4710
+ 699 11153
= 11154 1
+ 8815 10593
+ 8793 11153
= 11157 10155
= 11153 1
* 8815 117
spec 10229 117 10230
* 699 132
= 11162 4105
refl 10603
law 11164
subst 11163 69 8815 10359 11165
= 1 11162
spec 10501 117 10502
subst 11167 10603 10593 11168 11165
subst 11159 10603 11160 11166 11169
subst 11159 11160 10458 11161 11170
refl 11156
law 11172
subst 11158 10593 10458 11171 11173
+ 1 11153
= 11154 11175
refl 11152
law 11177
subst 11176 69 8815 10359 11178
subst 11155 11156 11102 11174 11179
* 117 25
+ 699 643
= 11181 11182
spec 9008 5 9009
spec 11183 4705 11184
subst 11151 11152 11102 11180 11185
refl 11148
law 11187
subst 11150 11142 11102 11186 11188
+ 1 11145
= 11146 11190
= 11144 1
+ 348 10265
* 51 4710
+ 2518 11194
= 11195 1
+ 5 10265
+ 17 11194
= 11198 25
spec 56 4705 1391
refl 11197
law 11201
subst 11199 10265 4705 11200 11202
+ 1 11194
= 11195 11204
refl 11193
law 11206
subst 11205 348 5 2576 11207
subst 11196 11197 4852 11203 11208
spec 9570 4705 9576
subst 11192 11193 4852 11209 11210
refl 11143
law 11212
subst 11191 11141 4852 11211 11213
subst 11147 11148 11103 11189 11214
spec 11080 4852 11081
subst 11101 11143 11103 11215 11216
subst 11101 11103 10943 11140 11217
* 4171 1076
* 4173 4634
= 11220 9650
refl 11219
law 11222
subst 11221 1076 4852 4911 11223
* 1 4634
= 10930 11225
refl 10924
law 11227
subst 11226 173 4171 4217 11228
subst 10932 11219 11098 11224 11229
subst 10932 11098 10943 11218 11230
subst 10932 10943 10934 11097 11231
subst 10932 10934 5506 10940 11232
subst 10931 10924 5506 11233 11228
* 7096 1
= 11235 10804
= 1 10927
= 10927 1
* 367 251
* 11239 5506
* 454 228
* 11241 7096
* 1 7096
= 11242 11243
* 454 1
= 11245 3994
spec 66 367 1391
spec 11246 251 11247
refl 11240
law 11249
subst 11244 11239 5506 11248 11250
= 1 11242
* 11241 1
* 454 239
= 11253 11254
* 506 5
* 11256 1
* 506 59
= 11257 11258
all 11259
spec 86 367 1391
spec 11260 251 11261
spec 11255 5506 11262
subst 11252 11240 10925 11263 11250
subst 11238 11240 10746 11251 11264
refl 10925
law 11266
subst 11237 10925 10746 11265 11267
refl 10747
law 11269
subst 11236 10746 10925 11268 11270
subst 10929 5506 10924 11234 11271
* 4634 1
* 6067 11273
* 10930 11245
= 11274 11275
* 6113 59
* 506 1
* 236 11278
= 11277 11279
all 11280
* 231 17
* 11282 59
* 526 70
= 11283 11284
all 11285
all 11286
spec 705 173 1391
spec 11287 367 11288
spec 11281 1076 11289
spec 11276 10787 11290
subst 10923 10926 10747 11272 11291
refl 10808
law 11293
subst 10922 10808 10747 11292 11294
refl 10802
law 11296
subst 10921 10747 10808 11295 11297
subst 10807 10810 10793 10919 11298
+ 10799 1
= 10800 11300
refl 10798
law 11302
subst 11301 10745 10748 1391 11303
subst 10801 10802 10793 11299 11304
+ 10780 1
* 7097 11306
+ 10799 10897
= 11307 11308
* 10769 8
+ 10770 10903
= 11310 11311
all 11312
spec 74 5507 1391
spec 11313 10788 11314
spec 11309 1 11315
subst 10796 10798 10793 11305 11316
mp 10794 10795 11317
intro 11318
mp 10786 10790 11319
intro 11320
mp 10778 1391 11321
intro 11322
gen 11323
mp 10751 10767 11324
intro 11325
dne 11326
mp 10744 1391 11327
intro 11328
gen 11329
mp 10661 10735 11330
intro 11331
dne 11332
mp 10658 1391 11333
intro 11334
gen 11335
mp 223 1391 11336
intro 11337
dne 11338
intro 11339
intro 11340
intro 11341
intro 11342
gen 11343
gen 11344
gen 11345
gen 11346
mp 747 10648 11347
intro 11348
* 3789 69
= 11350 1
* 117 83
* 117 69
* 132 11353
= 11354 1
* 117 9107
* 151 153
= 1 11357
spec 10999 70 11000
refl 701
law 11360
subst 11358 701 11356 11359 11361
= 11354 3227
= 11353 1
* 17 153
= 1 11365
= 11365 1
= 11365 70
refl 9107
law 11369
subst 11368 70 4884 10215 11370
subst 11367 10591 10454 10612 11371
subst 11366 9107 10454 11372 11370
* 17 64
= 10969 1
* 1 69
= 10978 59
refl 11376
law 11378
subst 11377 69 8815 10359 11379
* 4884 5
spec 10207 5 10208
* 70 5
= 10990 4884
refl 11383
law 11385
subst 11384 70 4884 10215 11386
= 1 10990
spec 10190 5 10220
subst 11388 11383 11374 11389 11386
subst 11375 11383 11381 11387 11390
subst 11375 11381 11376 11382 11391
subst 11375 11376 10454 11380 11392
= 11353 643
refl 83
law 11395
subst 11394 59 64 10183 11396
subst 11364 11374 10454 11393 11397
subst 11364 10454 9107 11373 11398
refl 11352
law 11400
subst 11363 83 9107 11399 11401
subst 11355 11356 701 11362 11402
spec 9486 59 9487
subst 11351 11352 701 11403 11404
gen 11405
gen 11406
gen 11407
gen 11408
mp 706 11349 11409
intro 11410
spec 688 1 1391
mp 634 11412 1391
* 173 1
* 17 10091
s 11415
= 11414 11416
imp 11417 89
all 11418
imp 11419 89
s 59
* 6 11421
= 11422 692
spec 11418 11421 1391
s 64
* 198 11425
* 1 1
* 1 11427
s 11428
= 11426 11429
subst 1930 5 198 1391 1932
* 6 5
s 11432
* 1871 11433
= 11434 1
+ 11427 11428
+ 11427 11436
+ 11427 11437
+ 1 11438
+ 1 11439
+ 1 11440
+ 51 11441
+ 51 11442
* 198 198
* 198 11444
s 11445
* 6 6
* 6 11447
s 11448
= 1 11449
= 11449 1
+ 11442 51
+ 690 691
+ 690 11453
+ 690 11454
+ 5 11455
+ 5 11456
+ 5 11457
+ 51 11458
+ 11459 51
= 11460 1
+ 11441 51
+ 51 11462
+ 11458 51
+ 51 11464
= 11465 420
= 11464 1
+ 51 11440
+ 1 11468
spec 9606 11440 9608
+ 11440 51
+ 1 11471
+ 11457 51
+ 5 11473
= 11474 8
= 11473 1
+ 51 11439
+ 1 11477
spec 9606 11439 9608
+ 11439 51
+ 1 11480
+ 11456 51
+ 5 11482
= 11483 8
= 11482 1
+ 51 11438
+ 1 11486
spec 9606 11438 9608
+ 11438 51
+ 1 11489
+ 11455 51
+ 5 11491
= 11492 8
= 11491 1
+ 51 11437
+ 11427 11495
+ 690 420
+ 690 1
+ 51 11498
= 11497 11499
+ 10091 8
+ 10091 1
+ 5 11502
= 11501 11503
all 11504
spec 34 11427 1391
spec 11505 51 11506
spec 11500 11437 11507
+ 11437 51
+ 11427 11509
+ 11454 51
+ 690 11511
= 11512 11498
= 11511 1
+ 51 11436
+ 11427 11515
spec 11500 11436 11507
+ 11436 51
+ 11427 11518
+ 11453 51
+ 690 11520
= 11521 11498
= 11520 1
+ 51 11428
+ 11427 11524
spec 11500 11428 11507
+ 11428 51
+ 11427 11527
+ 691 51
+ 690 11529
= 11530 11498
+ 691 1
+ 1 691
= 11532 11533
spec 15 11428 1391
spec 11534 51 11535
refl 11528
law 11537
subst 11531 11527 11524 11536 11538
+ 11453 1
+ 690 11532
= 11540 11541
+ 10091 5
+ 11543 1
= 11544 11501
all 11545
spec 23 11427 1391
spec 11546 11428 11547
spec 11542 51 11548
subst 11523 11528 11525 11539 11549
subst 11523 11525 11515 11526 11550
refl 11519
law 11552
subst 11522 11518 11515 11551 11553
+ 11454 1
+ 690 11540
= 11555 11556
spec 11546 11436 11547
spec 11557 51 11558
subst 11514 11519 11516 11554 11559
subst 11514 11516 11495 11517 11560
refl 11510
law 11562
subst 11513 11509 11495 11561 11563
+ 11455 1
+ 690 11555
= 11565 11566
spec 11546 11437 11547
spec 11567 51 11568
subst 11494 11510 11496 11564 11569
subst 11494 11496 11486 11508 11570
refl 11490
law 11572
subst 11493 11489 11486 11571 11573
+ 11456 1
+ 5 11565
= 11575 11576
spec 22 11438 8136
spec 11577 51 11578
subst 11485 11490 11487 11574 11579
subst 11485 11487 11477 11488 11580
refl 11481
law 11582
subst 11484 11480 11477 11581 11583
+ 11457 1
+ 5 11575
= 11585 11586
spec 22 11439 8136
spec 11587 51 11588
subst 11476 11481 11478 11584 11589
subst 11476 11478 11468 11479 11590
refl 11472
law 11592
subst 11475 11471 11468 11591 11593
+ 11458 1
+ 5 11585
= 11595 11596
spec 22 11440 8136
spec 11597 51 11598
subst 11467 11472 11469 11594 11599
subst 11467 11469 11442 11470 11600
refl 11463
law 11602
subst 11466 11462 11442 11601 11603
+ 11459 1
+ 51 11595
= 11605 11606
spec 10138 11441 10139
spec 11607 51 11608
subst 11461 11463 11443 11604 11609
s 11442
= 1 11460
+ 11442 0
s 11613
+ 11459 0
s 11615
= 11616 198
add0 11442
law 11618
refl 11614
law 11620
subst 11617 11613 11442 11619 11621
addS 11442 0
law 11623
subst 11461 11614 11611 11622 11624
refl 11452
law 11626
subst 11612 11452 11611 11625 11627
= 11449 198
= 11448 1
+ 1 11427
+ 1 11631
+ 51 11632
* 420 11633
+ 5 690
+ 5 11635
+ 51 11636
* 2549 11637
= 11638 1
+ 1 11437
+ 11633 11640
+ 5 11454
+ 11637 11642
= 11643 1
+ 11632 11640
+ 51 11645
+ 11636 11642
+ 51 11647
= 11648 420
= 11647 1
+ 11631 11640
+ 1 11651
+ 11635 11642
+ 5 11653
= 11654 8
= 11653 1
+ 11427 11640
+ 1 11657
+ 690 11642
+ 5 11659
= 11660 8
+ 690 8
+ 5 11498
= 11662 11663
spec 11505 1 11506
spec 11664 11437 11665
refl 11658
law 11667
subst 11661 11657 11439 11666 11668
+ 11635 1
= 11670 11663
spec 22 11427 8136
spec 11671 11640 11672
subst 11656 11658 11440 11669 11673
refl 11652
law 11675
subst 11655 11651 11440 11674 11676
+ 11636 1
+ 5 11670
= 11678 11679
spec 22 11631 8136
spec 11680 11640 11681
subst 11650 11652 11441 11677 11682
refl 11646
law 11684
subst 11649 11645 11441 11683 11685
+ 11637 1
+ 51 11678
= 11687 11688
spec 10138 11632 10139
spec 11689 11640 11690
subst 11644 11646 11442 11686 11691
* 51 11633
* 1 11633
+ 11693 11694
* 51 11637
* 5 11637
+ 11696 11697
= 11698 1
+ 11633 11694
+ 11637 11697
= 11701 11687
= 11697 1
* 1 11632
+ 52 11704
* 5 11636
+ 1057 11706
= 11707 1
+ 1 11704
+ 5 11706
= 11710 8
= 11706 1
* 1 11631
+ 11427 11713
* 5 11635
+ 690 11715
= 11716 11498
* 5 8
+ 690 59
= 11718 11719
spec 73 1 8239
spec 11720 11427 11721
refl 11714
law 11723
subst 11717 11713 11436 11722 11724
spec 11720 11631 11721
subst 11712 11714 11437 11725 11726
refl 11709
law 11728
subst 11711 11704 11437 11727 11729
+ 1 11706
= 11707 11731
refl 11705
law 11733
subst 11732 52 1 8247 11734
subst 11708 11709 11640 11730 11735
spec 8254 11632 8255
subst 11703 11705 11640 11736 11737
refl 11700
law 11739
subst 11702 11694 11640 11738 11740
+ 1 11697
= 11698 11742
= 11696 1
* 51 11632
+ 5109 11745
* 51 11636
+ 5109 11747
= 11748 1
+ 51 11745
+ 51 11747
= 11751 420
= 11747 1
* 51 11631
+ 55 11754
* 51 11635
+ 348 11756
= 11757 1
+ 1 11754
+ 5 11756
= 11760 8
= 11756 1
* 51 11427
+ 55 11763
* 51 690
+ 348 11765
= 11766 1
+ 1 11763
+ 5 11765
= 11769 8
spec 56 11427 1391
refl 11768
law 11772
subst 11770 11763 11427 11771 11773
+ 1 11765
= 11766 11775
refl 11764
law 11777
subst 11776 55 1 8723 11778
subst 11767 11768 11631 11774 11779
spec 9574 1 9575
spec 9573 11427 11781
subst 11762 11764 11631 11780 11782
refl 11759
law 11784
subst 11761 11754 11631 11783 11785
+ 1 11756
= 11757 11787
refl 11755
law 11789
subst 11788 55 1 8723 11790
subst 11758 11759 11632 11786 11791
spec 9573 11631 11781
subst 11753 11755 11632 11792 11793
refl 11750
law 11795
subst 11752 11745 11632 11794 11796
+ 1 11747
= 11748 11798
refl 11746
law 11800
subst 11799 5109 51 5110 11801
subst 11749 11750 11633 11797 11802
spec 10283 11632 10284
subst 11744 11746 11633 11803 11804
refl 11695
law 11806
subst 11743 11693 11633 11805 11807
subst 11699 11700 11641 11741 11808
spec 4879 1 4880
spec 4878 11633 11810
subst 11639 11695 11641 11809 11811
subst 11639 11641 11442 11692 11812
* 420 11444
* 2549 11447
= 11815 4876
= 11447 1
* 420 420
* 2549 2549
= 11819 1
+ 420 11631
spec 10137 11631 10702
* 1 420
+ 10281 11823
* 51 2549
* 5 2549
+ 11825 11826
= 11827 1
+ 420 11823
+ 2549 11826
= 11830 10136
= 11826 1
+ 52 11427
+ 1057 690
+ 1 690
= 11834 11835
refl 11833
law 11837
subst 11836 52 1 8247 11838
spec 8254 1 8255
subst 11832 11833 11631 11839 11840
refl 11829
law 11842
subst 11831 11823 11631 11841 11843
+ 1 11826
= 11827 11845
= 11825 1
+ 5109 348
= 11848 1
+ 51 55
+ 51 348
= 11851 420
refl 11850
law 11853
subst 11852 55 1 8723 11854
+ 1 348
= 11848 11856
refl 10282
law 11858
subst 11857 5109 51 5110 11859
subst 11849 11850 420 11855 11860
spec 10283 1 10284
subst 11847 10282 420 11861 11862
refl 11824
law 11864
subst 11846 10281 420 11863 11865
subst 11828 11829 11821 11844 11866
spec 4878 420 11810
subst 11820 11824 11821 11867 11868
subst 11820 11821 11633 11822 11869
* 420 198
* 2549 6
= 11872 4876
refl 11871
law 11874
subst 11873 198 420 10724 11875
* 1 6
= 11447 11877
refl 11444
law 11879
subst 11878 198 420 10724 11880
subst 11817 11871 11818 11876 11881
subst 11817 11818 11633 11870 11882
refl 11814
law 11884
subst 11816 11444 11633 11883 11885
* 1 11447
= 11448 11887
refl 11445
law 11889
subst 11888 198 420 10724 11890
subst 11630 11814 11634 11886 11891
subst 11630 11634 11442 11813 11892
refl 11446
law 11894
subst 11629 11445 11442 11893 11895
subst 11451 11611 11452 11628 11896
subst 11451 11452 11443 11610 11897
subst 11450 11446 11443 11898 11895
+ 51 420
+ 51 11631
* 11900 11901
+ 51 2549
+ 51 11635
* 11903 11904
= 11905 1
+ 1 11640
+ 51 11907
+ 11901 11908
+ 5 11642
+ 51 11910
+ 11904 11911
= 11912 1
+ 11631 11908
+ 51 11914
+ 11635 11911
+ 51 11916
= 11917 420
= 11916 1
+ 11427 11908
+ 1 11920
+ 690 11911
+ 5 11922
= 11923 8
= 11922 1
+ 11427 11907
+ 51 11926
+ 690 11910
+ 51 11928
= 11929 420
= 11928 1
spec 11664 11640 11665
subst 11931 11658 11440 11669 11932
refl 11927
law 11934
subst 11930 11926 11440 11933 11935
spec 11500 11907 11507
subst 11925 11927 11468 11936 11937
refl 11921
law 11939
subst 11924 11920 11468 11938 11940
spec 11671 11908 11672
subst 11919 11921 11469 11941 11942
subst 11919 11469 11442 11470 11943
refl 11915
law 11945
subst 11918 11914 11442 11944 11946
+ 11904 1
+ 51 11670
= 11948 11949
spec 10138 11631 10139
spec 11950 11908 11951
subst 11913 11915 11443 11947 11952
* 51 11901
* 420 11901
+ 11954 11955
* 51 11904
* 2549 11904
+ 11957 11958
= 11959 1
+ 11901 11955
+ 11904 11958
= 11962 11948
= 11958 1
+ 1 11436
+ 11901 11965
+ 5 11453
+ 11904 11967
= 11968 1
+ 11631 11965
+ 51 11970
+ 11635 11967
+ 51 11972
= 11973 420
= 11972 1
+ 11427 11965
+ 1 11976
+ 690 11967
+ 5 11978
= 11979 8
spec 11664 11436 11665
refl 11977
law 11982
subst 11980 11976 11640 11981 11983
spec 11671 11965 11672
subst 11975 11977 11907 11984 11985
refl 11971
law 11987
subst 11974 11970 11907 11986 11988
spec 11950 11965 11951
subst 11969 11971 11908 11989 11990
* 1 11901
+ 11954 11992
* 5 11904
+ 11957 11994
= 11995 1
+ 11901 11992
+ 11904 11994
= 11998 11948
= 11994 1
+ 52 11713
+ 1057 11715
= 12002 1
+ 1 11713
+ 5 11715
= 12005 8
refl 12004
law 12007
subst 12006 11713 11436 11722 12008
+ 1 11715
= 12002 12010
refl 12001
law 12012
subst 12011 52 1 8247 12013
subst 12003 12004 11965 12009 12014
spec 8254 11631 8255
subst 12000 12001 11965 12015 12016
refl 11997
law 12018
subst 11999 11992 11965 12017 12019
+ 1 11994
= 11995 12021
= 11957 1
+ 5109 11754
+ 5109 11756
= 12025 1
+ 51 11754
+ 51 11756
= 12028 420
refl 12027
law 12030
subst 12029 11754 11631 11783 12031
= 12025 11787
refl 12024
law 12034
subst 12033 5109 51 5110 12035
subst 12026 12027 11901 12032 12036
spec 10283 11631 10284
subst 12023 12024 11901 12037 12038
refl 11993
law 12040
subst 12022 11954 11901 12039 12041
subst 11996 11997 11966 12020 12042
spec 4878 11901 11810
subst 11964 11993 11966 12043 12044
subst 11964 11966 11908 11991 12045
refl 11961
law 12047
subst 11963 11955 11908 12046 12048
+ 1 11958
= 11959 12050
refl 11956
law 12052
subst 12051 11954 11901 12039 12053
subst 11960 11961 11909 12049 12054
* 11903 1
+ 55 4876
= 12056 12057
spec 4879 420 4880
spec 12058 11901 12059
subst 11906 11956 11909 12055 12060
subst 11906 11909 11443 11953 12061
* 198 1
s 12063
* 11900 12064
* 11903 11433
= 12066 12056
= 11433 1
+ 11631 51
+ 11635 51
= 12070 1
+ 51 11427
+ 1 12072
spec 9606 11427 9608
+ 11427 51
+ 1 12075
+ 690 51
+ 5 12077
= 12078 8
= 11498 11835
spec 15 11427 1391
spec 12080 51 12081
refl 12076
law 12083
subst 12079 12075 12072 12082 12084
spec 11671 51 11672
subst 12071 12076 12073 12085 12086
subst 12071 12073 11901 12074 12087
s 11631
= 1 12070
+ 11631 0
s 12091
+ 11635 0
s 12093
= 12094 198
add0 11631
law 12096
refl 12092
law 12098
subst 12095 12091 11631 12097 12099
addS 11631 0
law 12101
subst 12071 12092 12089 12100 12102
refl 12069
law 12104
subst 12090 12069 12089 12103 12105
= 11433 198
= 11432 1
* 420 1
* 2549 5
= 12110 1
+ 55 11427
+ 348 690
= 12113 11835
refl 12112
law 12115
subst 12114 55 1 8723 12116
spec 4878 1 11810
subst 12111 12112 11631 12117 12118
= 11432 64
refl 12063
law 12121
subst 12120 198 420 10724 12122
subst 12108 12109 11631 12119 12123
refl 12064
law 12125
subst 12107 12063 11631 12124 12126
subst 12068 12089 12069 12106 12127
subst 12068 12069 11901 12088 12128
refl 12065
law 12130
subst 12067 12064 11901 12129 12131
* 1 11433
= 11434 12133
s 198
= 1871 1
+ 420 51
+ 2549 51
= 12138 1
+ 51 4716
+ 51 2552
= 12141 420
refl 12140
law 12143
subst 12142 4716 420 10707 12144
spec 10137 51 10702
subst 12139 12140 11900 12145 12146
s 420
= 1 12138
+ 420 0
s 12150
+ 2549 0
s 12152
= 12153 198
add0 420
law 12155
refl 12151
law 12157
subst 12154 12150 420 12156 12158
addS 420 0
law 12160
subst 12139 12151 12148 12159 12161
refl 12137
law 12163
subst 12149 12137 12148 12162 12164
= 1871 198
refl 12135
law 12167
subst 12166 198 420 10724 12168
subst 12136 12148 12137 12165 12169
subst 12136 12137 11900 12147 12170
* 12135 12064
refl 12172
law 12173
subst 12134 12135 11900 12171 12174
subst 11435 12065 11902 12132 12175
subst 11435 11902 11443 12062 12176
subst 11435 11443 11446 11899 12177
subst 11430 198 5 11431 12178
mp 11423 11424 12179
intro 12180
mp 11420 1391 12181
intro 12182
gen 12183
mp 201 11413 12184
intro 12185
dne 12186
intro 12187
gen 12188
mp 698 11411 12189
intro 12190
spec 203 1 1391
mp 634 3184 1391
mp 1633 12193 3191
intro 12194
mp 197 12192 12195
intro 12196
gen 12197
mp 689 12191 12198
intro 12199
= 8 251
imp 12201 89
all 12202
imp 12203 89
imp 12204 673
imp 634 12205
all 12206
imp 12207 677
imp 12208 89
imp 12209 89
imp 634 12210
imp 12211 89
imp 12212 89
all 12213
imp 12214 89
imp 685 12215
all 12216
= 8 0
imp 12218 89
all 12219
imp 12220 89
imp 12221 673
imp 634 12222
all 12223
imp 12224 205
imp 12225 89
imp 12226 89
imp 634 12227
imp 12228 89
imp 12229 89
all 12230
imp 12231 89
ind 685
= 59 173
imp 12234 89
all 12235
imp 12236 89
imp 12221 12237
imp 634 12238
all 12239
imp 107 89
imp 12240 12241
imp 12242 89
imp 12243 89
imp 424 12244
imp 12245 89
spec 12230 198 1391
mp 424 1391 10663
= 420 0
imp 12249 89
all 12250
imp 12251 89
spec 186 0 1391
spec 2712 1 2713
spec 2711 0 12254
mp 634 12255 1391
mp 12221 12256 1391
mp 12252 12253 12257
intro 12258
dne 12259
intro 12260
intro 12261
gen 12262
mp 12240 1391 12263
mp 107 12264 7469
intro 12265
mp 12243 12248 12266
intro 12267
mp 12246 12247 12268
intro 12269
mp 12232 12233 12270
= 8 228
imp 12272 89
all 12273
imp 12274 89
imp 12275 673
imp 634 12276
all 12277
imp 890 89
imp 12278 12279
imp 12280 89
imp 12281 89
imp 634 12282
imp 12283 89
imp 12284 89
all 12285
imp 12286 89
* 5 173
= 420 12288
imp 12289 89
all 12290
imp 12291 89
* 17 251
= 59 12293
imp 12294 89
all 12295
imp 12296 89
imp 12204 12297
imp 634 12298
all 12299
= 118 12288
imp 12301 89
all 12302
imp 12303 89
imp 12304 89
imp 12300 12305
imp 12306 89
imp 12307 89
imp 12292 12308
imp 12309 89
spec 12285 11877 1391
= 420 173
imp 12312 89
all 12313
imp 12314 89
spec 640 6 4605
mp 634 12316 1391
spec 424 5 1391
mp 12315 12317 12318
mp 12292 1391 12319
= 1 173
imp 12321 89
= 70 117
imp 12323 89
all 12324
imp 12325 89
= 70 153
imp 12327 89
all 12328
imp 12329 89
imp 12326 12330
spec 654 1 1391
spec 653 5 12332
spec 12331 173 12333
imp 714 762
imp 634 12335
spec 12336 1 1391
mp 634 12337 1391
spec 656 17 9974
spec 214 173 9972
mp 12204 12340 1391
mp 12322 12341 1391
mp 268 12339 12342
mp 669 12338 12343
mp 673 12334 12344
mp 12297 1391 12345
intro 12346
= 64 12288
spec 12295 5 1391
= 4884 12293
subst 1404 1 173 1391 1620
* 1 251
= 256 12352
spec 66 173 1391
spec 12353 5 12354
subst 12350 173 1 12351 12355
mp 12348 12349 12356
intro 12357
mp 12297 1391 12358
intro 12359
mp 12322 12347 12360
intro 12361
dne 12362
intro 12363
intro 12364
gen 12365
mp 12300 1391 12366
= 8 12288
imp 12368 89
all 12369
imp 12370 89
spec 4524 1 4525
spec 7645 11877 12372
mp 126 12373 1391
spec 664 1 1391
spec 663 6 12375
mp 12315 12376 12318
mp 12371 12374 12377
mp 12304 12367 12378
intro 12379
mp 12307 12320 12380
intro 12381
mp 12310 12311 12382
intro 12383
intro 12384
mp 126 1391 1391
intro 12386
intro 12387
mp 678 1391 12388
intro 12389
dne 12390
mp 126 12385 12391
intro 12392
mp 676 1391 1391
intro 12394
intro 12395
mp 678 1391 12396
intro 12397
dne 12398
mp 676 12393 12399
intro 12400
mp 679 1391 1391
intro 12402
intro 12403
mp 681 1391 12404
intro 12405
dne 12406
mp 679 12401 12407
intro 12408
mp 681 1391 1798
intro 12410
dne 12411
mp 634 12409 12412
intro 12413
mp 682 12414 1391
mp 12287 1391 12415
intro 12416
gen 12417
mp 684 1391 12418
intro 12419
dne 12420
intro 12421
gen 12422
mp 12217 12271 12423
gen 12424
mp 687 12200 12425
intro 12426
+ 8189 1
= 12428 69
imp 12429 89
all 12430
imp 12431 89
= 25 8189
imp 12433 89
all 12434
imp 12435 89
= 118 5125
imp 12437 89
all 12438
imp 12439 89
+ 5125 1
= 12441 5
imp 12442 89
all 12443
imp 12444 89
imp 12445 126
imp 12440 12446
spec 7646 1057 7647
spec 12447 59 12448
= 5 1057
imp 2046 126
spec 115 5 1391
spec 12451 1057 12452
= 1 8189
refl 1057
law 12455
subst 12454 1057 5 3882 12456
mp 12450 12453 12457
mp 12436 12449 12458
= 12441 153
imp 12460 89
all 12461
imp 12462 89
imp 634 12463
imp 9785 12464
= 152 2623
imp 12466 89
all 12467
imp 12468 89
imp 113 12469
imp 7696 12470
all 12471
= 3084 117
imp 12473 89
all 12474
imp 12475 89
= 2588 153
imp 12477 89
all 12478
imp 12479 89
imp 113 12480
imp 12476 12481
all 12482
all 12483
spec 162 5 1391
spec 12484 5 12485
spec 12472 51 12486
spec 12465 1 12487
mp 2630 12488 2724
mp 634 12489 1391
mp 12432 12459 12490
intro 12491
gen 12492
gen 12493
mp 665 12427 12494
intro 12495
+ 2556 1
= 12497 2552
imp 12498 89
all 12499
imp 12500 89
= 4252 18
imp 12502 89
all 12503
imp 12504 89
imp 12505 7643
all 12506
spec 171 5 1391
spec 12507 1 12508
spec 169 51 12509
= 174 2552
imp 12511 89
all 12512
imp 12513 89
= 12497 173
imp 12515 89
all 12516
imp 12517 89
+ 4203 1
= 12519 251
imp 12520 89
all 12521
imp 12522 89
= 12519 5
imp 12524 89
all 12525
imp 12526 89
imp 1833 12527
imp 12523 12528
+ 4239 1
= 12530 17
imp 12531 89
all 12532
imp 12533 89
= 12530 5
imp 12535 89
all 12536
imp 12537 89
imp 113 12538
imp 12534 12539
all 12540
spec 130 2552 1391
spec 12541 6 12542
spec 12529 4716 12543
= 2552 6
imp 2558 12527
spec 115 2552 1391
spec 12546 6 12547
refl 6
law 12549
subst 12321 6 2549 2583 12550
subst 2558 2549 6 12551 2555
mp 12545 12548 12552
mp 12518 12544 12553
= 7 2552
imp 12555 89
all 12556
imp 12557 89
= 391 173
imp 12559 89
all 12560
imp 12561 89
imp 191 1833
imp 12562 12563
spec 1846 198 1847
spec 12564 4716 12565
mp 178 12566 1391
= 198 4716
imp 10705 191
spec 115 198 1391
spec 12569 4716 12570
subst 10708 4716 420 10707 10722
subst 10705 420 4716 12572 10724
mp 12568 12571 12573
mp 12558 12567 12574
mp 12514 12554 12575
mp 12501 12510 12576
intro 12577
gen 12578
gen 12579
mp 658 12496 12580
intro 12581
= 3227 699
imp 12583 89
all 12584
imp 12585 89
* 117 64
= 12587 69
spec 12584 64 1391
* 132 8815
= 12590 1
* 643 5
* 2623 17
= 12593 4884
refl 12592
law 12595
subst 12594 643 17 1391 12596
= 1 12593
spec 4115 5 4122
subst 12598 12592 12587 12599 12596
subst 12591 12592 69 12597 12600
mp 12588 12589 12601
intro 12602
mp 12586 1391 12603
intro 12604
gen 12605
mp 646 1391 12606
intro 12607
dne 12608
intro 12609
gen 12610
gen 12611
gen 12612
mp 655 12582 12613
intro 12614
+ 5109 1
= 12616 69
imp 12617 89
all 12618
imp 12619 89
= 420 5109
imp 12621 89
all 12622
imp 12623 89
= 12616 5
imp 12625 89
all 12626
imp 12627 89
imp 12628 634
imp 12624 12629
spec 2712 5109 2713
spec 12630 59 12631
= 51 5109
imp 1898 634
spec 115 51 1391
spec 12634 5109 12635
= 1 5109
refl 5109
law 12638
subst 12637 5109 51 5110 12639
mp 12633 12636 12640
mp 12624 12632 12641
= 12616 153
imp 12643 89
all 12644
imp 12645 89
imp 634 12646
imp 824 12647
= 7715 2623
imp 12649 89
all 12650
imp 12651 89
imp 113 12652
imp 710 12653
all 12654
spec 7730 5 7731
spec 12655 51 12656
spec 12648 1 12657
mp 630 12658 1391
mp 634 12659 1391
mp 12620 12642 12660
intro 12661
intro 12662
gen 12663
gen 12664
mp 642 12615 12665
intro 12666
= 51 355
imp 12668 89
all 12669
imp 12670 89
imp 12671 89
imp 353 12672
imp 12673 89
= 51 290
imp 12675 89
all 12676
imp 12677 89
imp 12678 89
imp 288 12679
imp 12680 89
s 2515
+ 12682 1
= 12683 373
imp 12684 89
all 12685
imp 12686 89
+ 378 2515
= 51 12688
imp 12689 89
all 12690
imp 12691 89
imp 12692 89
imp 12687 12693
imp 12694 89
imp 12681 12695
imp 366 12696
all 12697
all 12698
imp 12674 89
imp 12699 12700
imp 12701 89
imp 12702 89
imp 12674 12703
imp 12704 89
imp 12705 89
all 12706
imp 12707 89
spec 623 51 1391
s 5109
= 347 12710
imp 12711 89
all 12712
imp 12713 89
* 1 12710
+ 12715 51
= 51 12716
imp 12717 89
all 12718
imp 12719 89
imp 12720 89
imp 12714 12721
imp 12722 89
* 173 51
s 12724
= 7 12725
imp 12726 89
all 12727
imp 12728 89
* 1 12725
+ 12730 5
= 51 12731
imp 12732 89
all 12733
imp 12734 89
imp 12735 89
imp 12729 12736
imp 12737 89
+ 4724 1
* 371 51
s 12740
= 12739 12741
imp 12742 89
all 12743
imp 12744 89
* 1 12741
+ 12746 4705
= 51 12747
imp 12748 89
all 12749
imp 12750 89
imp 12751 89
imp 12745 12752
imp 12753 89
imp 12738 12754
imp 366 12755
all 12756
all 12757
imp 12723 89
imp 12758 12759
imp 12760 89
imp 12761 89
imp 12723 12762
imp 12763 89
spec 12706 51 1391
+ 346 0
= 12766 12710
spec 12712 0 1391
= 12766 1
+ 51 51
= 1 12710
= 12710 1
= 1 12770
= 12770 1
+ 51 0
s 12775
= 12776 198
add0 51
law 12778
refl 12776
law 12780
subst 12777 12775 51 12779 12781
addS 51 0
law 12783
subst 12774 12776 346 12782 12784
refl 12770
law 12786
subst 12773 12770 346 12785 12787
= 12710 198
refl 12710
law 12790
subst 12789 5109 51 5110 12791
subst 12772 346 12770 12788 12792
subst 12771 12710 12770 12793 12791
+ 12770 0
add0 12770
law 12796
= 12766 10710
refl 12766
law 12799
subst 12798 346 12770 12788 12800
subst 12769 12795 12770 12797 12801
subst 12769 12770 12710 12794 12802
mp 12767 12768 12803
intro 12804
mp 12714 1391 12805
* 0 12710
+ 12807 51
= 51 12808
spec 12718 0 1391
= 1 12808
= 12808 1
+ 0 51
spec 3 51 1391
= 12808 4716
= 12807 1
* 0 12770
spec 49 12770 1391
= 12807 48
refl 12807
law 12820
subst 12819 12710 12770 12793 12821
subst 12816 12817 0 12818 12822
refl 12808
law 12824
subst 12815 12807 0 12823 12825
subst 12812 12813 51 12814 12826
subst 12811 12808 51 12827 12825
mp 12809 12810 12828
intro 12829
mp 12720 12806 12830
intro 12831
mp 12723 1391 12832
mp 12758 1391 6879
mp 12723 12834 12832
intro 12835
mp 12761 12833 12836
intro 12837
mp 12764 12765 12838
intro 12839
mp 12708 12709 12840
intro 12841
gen 12842
mp 626 12667 12843
intro 12844
imp 1756 109
imp 2199 12846
all 12847
all 12848
imp 592 12849
all 12850
= 229 349
imp 12852 89
all 12853
imp 12854 89
+ 354 132
= 17 12856
imp 12857 89
all 12858
imp 12859 89
imp 12860 89
imp 12855 12861
imp 12862 89
imp 12863 89
imp 2103 12864
imp 12865 89
imp 12866 89
imp 362 12867
imp 12868 89
imp 12869 89
all 12870
imp 12871 89
imp 12872 89
all 12873
imp 12874 89
imp 2114 109
imp 12875 12876
all 12877
all 12878
ind 592
imp 3780 416
spec 418 17 1391
spec 12881 1 12882
mp 2114 12883 1391
subst 1404 1 51 12884 1620
spec 12881 5 12882
mp 12875 12886 1391
subst 2046 51 1 12885 12887
intro 12888
intro 12889
gen 12890
gen 12891
mp 12879 12880 12892
= 17 4105
imp 12894 89
imp 2183 12895
imp 12896 89
imp 12897 89
all 12898
imp 2685 3941
imp 12900 89
imp 12901 89
all 12902
imp 12903 89
imp 2225 12904
imp 453 2259
all 12906
all 12907
imp 12908 490
imp 12909 89
imp 12910 89
imp 362 12911
imp 12912 89
imp 12913 89
all 12914
imp 12915 89
imp 12916 89
all 12917
imp 12918 89
imp 2404 3976
imp 12920 89
imp 12921 89
all 12922
imp 12923 89
imp 12919 12924
all 12925
spec 563 117 1391
spec 12926 17 12927
spec 12905 5 12928
mp 2199 12929 1391
= 17 2733
imp 12931 89
imp 2685 12932
imp 12933 89
imp 12934 89
all 12935
imp 2214 1529
imp 12937 89
imp 12938 89
imp 362 12939
imp 12940 89
imp 12941 89
all 12942
imp 12943 89
imp 12944 89
all 12945
imp 12946 89
imp 2363 3315
imp 12948 89
imp 12949 89
imp 362 12950
imp 12951 89
imp 12952 89
all 12953
imp 12954 89
imp 12955 89
all 12956
imp 12957 89
imp 12958 3976
imp 12959 89
imp 12960 89
all 12961
imp 12962 89
imp 2325 12963
spec 4003 117 4004
spec 12964 5 12965
mp 12947 12966 1391
= 117 17
= 8038 1
mp 12931 1391 1391
intro 12970
intro 12971
mp 12933 1391 12972
intro 12973
dne 12974
subst 1642 17 2733 12975 1644
= 8038 3974
= 2234 2365
imp 12978 89
all 12979
imp 12980 89
+ 2370 230
= 17 12982
imp 12983 89
all 12984
imp 12985 89
imp 12986 89
imp 12981 12987
imp 12988 89
imp 12989 89
imp 2363 12990
imp 12991 89
imp 12992 89
imp 362 12993
imp 12994 89
imp 12995 89
all 12996
imp 12997 89
imp 12998 89
all 12999
imp 13000 89
imp 12958 2046
imp 13001 13002
imp 3579 109
imp 3163 13004
all 13005
spec 13006 5 1391
spec 13003 1 13007
= 117 595
imp 13009 89
imp 2289 13010
mp 2289 1391 1391
intro 13012
intro 13013
mp 13011 1391 13014
intro 13015
dne 13016
mp 2289 13008 13017
mp 2685 1391 1391
intro 13019
intro 13020
mp 12933 1391 13021
intro 13022
dne 13023
mp 2685 13018 13024
refl 595
law 13026
subst 12977 5 1 13025 13027
subst 12969 2733 17 12976 13028
mp 13009 1391 1391
intro 13030
intro 13031
mp 13011 1391 13032
intro 13033
dne 13034
subst 7303 595 17 13029 13035
mp 12968 1391 13036
intro 13037
gen 13038
mp 12936 12967 13039
intro 13040
dne 13041
mp 37 1391 13042
intro 13043
gen 13044
mp 12899 12930 13045
intro 13046
dne 13047
intro 13048
intro 13049
gen 13050
gen 13051
intro 13052
gen 13053
mp 12851 12893 13054
gen 13055
mp 594 12845 13056
intro 13057
imp 12899 89
= 117 2733
imp 13060 89
imp 2685 13061
imp 13062 89
imp 13063 89
all 13064
imp 13065 89
s 11282
= 7 13067
imp 13068 89
all 13069
imp 13070 89
* 1 13067
+ 13072 5
= 117 13073
imp 13074 89
all 13075
imp 13076 89
imp 13077 89
imp 13071 13078
imp 13079 89
imp 13080 89
all 13081
imp 5349 89
all 13083
imp 13084 89
all 13085
spec 447 5 1391
spec 13086 1 13087
spec 445 117 13088
= 132 3974
imp 13090 89
imp 12958 13091
imp 13092 89
imp 13093 89
all 13094
imp 13095 89
spec 13094 1 1391
= 132 355
imp 13098 89
all 13099
imp 13100 89
imp 13101 89
imp 353 13102
imp 13103 89
= 367 290
imp 13105 89
all 13106
imp 13107 89
imp 13108 89
imp 288 13109
imp 13110 89
= 367 1146
imp 13112 89
all 13113
imp 13114 89
imp 13115 89
imp 1145 13116
imp 13117 89
imp 13111 13118
imp 1219 13119
all 13120
all 13121
= 174 1224
imp 13123 89
all 13124
imp 13125 89
+ 1229 17
= 132 13127
imp 13128 89
all 13129
imp 13130 89
imp 13131 89
imp 13126 13132
imp 13133 89
imp 13134 89
imp 13122 13135
imp 13136 89
imp 13137 89
imp 13104 13138
imp 13139 89
imp 13140 89
all 13141
imp 13142 89
spec 2683 17 1391
= 347 2519
imp 13145 89
all 13146
imp 13147 89
+ 5417 51
= 117 13149
imp 13150 89
all 13151
imp 13152 89
imp 13153 89
imp 13148 13154
imp 13155 89
* 371 132
s 13157
= 509 13158
imp 13159 89
all 13160
imp 13161 89
* 1 13158
+ 13163 507
= 230 13164
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
imp 13162 13169
imp 13170 89
imp 1000 13171
imp 505 13172
all 13173
all 13174
imp 13175 13081
imp 13176 89
imp 13177 89
imp 13156 13178
imp 13179 89
spec 13141 5 1391
mp 13156 1391 1391
= 391 1505
imp 13183 89
all 13184
imp 13185 89
* 1859 230
s 13187
= 1141 13188
imp 13189 89
all 13190
imp 13191 89
* 1 13188
+ 13193 1139
= 367 13194
imp 13195 89
all 13196
imp 13197 89
imp 13198 89
imp 13192 13199
imp 13200 89
imp 6152 13201
imp 13186 13202
* 371 367
s 13204
= 2246 13205
imp 13206 89
all 13207
imp 13208 89
* 1 13205
+ 13210 2244
= 454 13211
imp 13212 89
all 13213
imp 13214 89
imp 13215 89
imp 13209 13216
imp 13217 89
imp 857 13218
imp 2294 13219
all 13220
spec 13221 5 1391
spec 13203 1 13222
= 3125 1443
imp 13224 89
all 13225
imp 13226 89
imp 6397 1833
imp 6672 13228
spec 1846 367 1847
spec 13229 449 13230
mp 505 13231 1391
spec 107 367 1391
mp 13227 13232 13233
mp 1447 13223 13234
mp 1000 13235 1391
intro 13236
intro 13237
gen 13238
gen 13239
mp 13175 1391 13240
mp 13080 13241 1391
intro 13242
mp 13177 13182 13243
intro 13244
mp 13180 13181 13245
intro 13246
mp 13143 13144 13247
intro 13248
mp 2685 1391 13249
* 1451 17
s 13251
= 370 13252
imp 13253 89
all 13254
imp 13255 89
* 1 13252
+ 13257 368
= 117 13258
imp 13259 89
all 13260
imp 13261 89
imp 13262 89
imp 13256 13263
imp 13264 89
= 229 13252
imp 13266 89
all 13267
imp 13268 89
+ 13257 132
= 117 13270
imp 13271 89
all 13272
imp 13273 89
imp 13274 89
imp 13269 13275
imp 13276 89
* 1513 117
s 13278
= 2234 13279
imp 13280 89
all 13281
imp 13282 89
* 1 13279
+ 13284 230
= 132 13285
imp 13286 89
all 13287
imp 13288 89
imp 13289 89
imp 13283 13290
imp 13291 89
= 7 13279
imp 13293 89
all 13294
imp 13295 89
+ 13284 5
= 132 13297
imp 13298 89
all 13299
imp 13300 89
imp 13301 89
imp 13296 13302
imp 13303 89
imp 13304 7303
imp 13292 13305
* 2298 132
s 13307
= 174 13308
imp 13309 89
all 13310
imp 13311 89
* 1 13308
+ 13313 17
= 230 13314
imp 13315 89
all 13316
imp 13317 89
imp 13318 89
imp 13312 13319
imp 13320 89
= 7 13308
imp 13322 89
all 13323
imp 13324 89
+ 13313 5
= 230 13326
imp 13327 89
all 13328
imp 13329 89
imp 13330 89
imp 13325 13331
imp 13332 89
imp 13333 109
imp 13321 13334
all 13335
imp 6152 109
imp 6140 13337
all 13338
all 13339
= 454 319
imp 13341 89
all 13342
imp 13343 89
imp 13344 89
imp 317 13345
imp 13346 89
= 454 331
imp 13348 89
all 13349
imp 13350 89
imp 13351 89
imp 330 13352
imp 13353 89
imp 13354 109
imp 13347 13355
all 13356
all 13357
all 13358
spec 344 17 1391
spec 13359 5 13360
spec 13340 228 13361
spec 13336 117 13362
spec 13306 2733 13363
mp 13277 13364 1391
= 2335 449
imp 13366 89
all 13367
imp 13368 89
* 449 117
s 13370
= 7 13371
imp 13372 89
all 13373
imp 13374 89
* 1 13371
+ 13376 5
= 132 13377
imp 13378 89
all 13379
imp 13380 89
imp 13381 89
imp 13375 13382
imp 13383 89
= 457 13279
imp 13385 89
all 13386
imp 13387 89
+ 13284 455
= 132 13389
imp 13390 89
all 13391
imp 13392 89
imp 13393 89
imp 13388 13394
imp 13395 89
imp 13384 13396
imp 13369 13397
imp 1447 13172
all 13399
spec 13400 132 1391
spec 13398 1 13401
spec 97 228 1391
mp 2238 13402 13403
mp 13080 13404 1391
mp 13265 13365 13405
mp 13060 13250 13406
intro 13407
mp 13063 13097 13408
intro 13409
mp 13096 1391 13410
intro 13411
gen 13412
mp 13082 13089 13413
intro 13414
dne 13415
intro 13416
mp 489 1391 1391
intro 13418
intro 13419
mp 491 1391 13420
intro 13421
dne 13422
mp 489 13417 13423
intro 13424
mp 473 1391 1391
intro 13426
intro 13427
mp 491 1391 13428
intro 13429
dne 13430
mp 473 13425 13431
intro 13432
mp 492 1391 1391
intro 13434
intro 13435
mp 494 1391 13436
intro 13437
dne 13438
mp 492 13433 13439
intro 13440
mp 494 1391 6042
intro 13442
dne 13443
mp 362 13441 13444
intro 13445
mp 495 13446 1391
mp 13066 1391 13447
intro 13448
gen 13449
mp 497 1391 13450
intro 13451
dne 13452
mp 13059 1391 13453
intro 13454
gen 13455
mp 500 1391 13456
intro 13457
dne 13458
intro 13459
gen 13460
gen 13461
gen 13462
mp 564 13058 13463
intro 13464
imp 306 89
all 13466
+ 801 5
= 13468 17
imp 13469 89
all 13470
imp 13471 89
imp 13472 89
imp 330 13473
imp 13474 89
imp 13475 89
all 13476
imp 13477 89
* 198 5
spec 436 13479 1391
spec 13478 17 13480
imp 338 89
all 13482
imp 13483 89
spec 13482 1 1391
= 13468 230
imp 13486 89
all 13487
imp 13488 89
imp 13489 89
imp 330 13490
imp 13491 89
imp 13492 338
* 727 1
+ 13494 5
= 13495 367
imp 13496 89
all 13497
imp 13498 89
imp 13499 89
imp 5221 13500
imp 13501 89
imp 13502 5230
all 13503
= 299 454
imp 13505 89
all 13506
imp 13507 89
imp 13508 89
imp 288 13509
imp 13510 89
= 454 290
imp 13512 89
all 13513
imp 13514 89
imp 13515 89
imp 288 13516
imp 13517 89
imp 13511 13518
all 13519
all 13520
spec 441 117 1391
spec 13521 17 13522
spec 13504 5 13523
spec 13493 1 13524
mp 306 13525 1391
mp 297 13485 13526
intro 13527
mp 13484 1391 13528
intro 13529
gen 13530
mp 13467 13481 13531
intro 13532
dne 13533
gen 13534
gen 13535
gen 13536
mp 448 13465 13537
intro 13538
mp 288 1391 1391
intro 13540
intro 13541
mp 305 1391 13542
intro 13543
dne 13544
mp 288 1391 13545
mp 303 1391 1391
intro 13547
intro 13548
mp 305 1391 13549
intro 13550
dne 13551
spec 321 1 1391
= 230 1
+ 7582 17
= 13555 42
= 801 318
spec 66 284 1391
spec 13557 1 13558
refl 299
law 13560
subst 13556 298 289 13559 13561
= 1 13555
subst 13563 299 132 1391 13561
subst 13554 299 290 13562 13564
mp 291 13553 13565
intro 13566
mp 323 1391 13567
intro 13568
gen 13569
mp 302 13552 13570
intro 13571
dne 13572
mp 294 13546 13573
intro 13574
intro 13575
gen 13576
gen 13577
gen 13578
gen 13579
mp 442 13539 13580
intro 13581
= 269 173
imp 13583 89
all 13584
imp 13585 89
imp 13586 89
imp 268 13587
imp 13588 89
imp 13589 89
all 13590
imp 13591 89
imp 435 13592
all 13593
= 7 173
imp 13595 89
all 13596
imp 13597 89
+ 11414 5
= 13599 0
imp 13600 89
all 13601
imp 13602 89
imp 13603 89
imp 13598 13604
imp 13605 89
imp 13606 89
all 13607
imp 13608 89
ind 435
+ 58 0
= 13611 0
imp 13612 89
all 13613
imp 13614 89
imp 13615 89
imp 424 13616
imp 13617 89
spec 13607 0 1391
* 198 0
+ 13620 0
= 13621 0
spec 13613 0 1391
* 6 0
+ 13624 0
= 13625 1
mul0 198
law 13627
add0 13620
law 13629
subst 13626 13620 0 13628 13630
mp 13622 13623 13631
intro 13632
mp 13615 12248 13633
intro 13634
mp 13618 13619 13635
intro 13636
mp 13609 13610 13637
+ 239 5
= 13639 251
imp 13640 89
all 13641
imp 13642 89
imp 13643 89
imp 9763 13644
imp 13645 89
imp 13646 89
all 13647
imp 13648 89
mp 429 1391 1391
intro 13650
intro 13651
mp 431 1391 13652
intro 13653
dne 13654
+ 10851 5
= 13656 228
imp 13657 89
all 13658
imp 13659 89
imp 13660 89
imp 9850 13661
imp 13662 89
imp 13663 89
all 13664
imp 13665 89
= 6 251
imp 13667 89
= 1850 228
imp 13669 89
all 13670
imp 13671 89
+ 239 173
= 13673 251
imp 13674 89
all 13675
imp 13676 89
imp 13677 89
imp 13672 13678
imp 13679 89
spec 13664 6 1391
imp 2545 89
imp 13682 1868
imp 1833 13683
spec 215 6 1391
spec 13684 251 13685
mp 6828 13686 1391
mp 13668 13687 1391
mp 13672 1391 13688
+ 256 6
= 13690 173
spec 13675 1 1391
+ 236 173
= 13693 1
s 269
+ 236 17
s 13696
= 13697 198
refl 13695
law 13699
subst 13698 269 17 1391 13700
addS 256 5
law 13702
subst 13694 13695 173 13701 13703
mp 13691 13692 13704
intro 13705
mp 13677 13689 13706
intro 13707
mp 13680 13681 13708
intro 13709
mp 13666 1391 13710
intro 13711
+ 239 0
= 13713 251
imp 13714 89
all 13715
imp 13716 89
imp 13717 89
imp 7704 13718
imp 13719 89
spec 13664 0 1391
spec 424 117 1391
mp 7704 1391 13722
* 251 198
+ 13724 0
= 13725 173
spec 13715 198 1391
* 228 6
+ 13728 0
= 13729 1
+ 256 251
+ 236 228
= 13732 1
+ 64 1
+ 64 173
= 13734 13735
= 1 228
subst 12321 6 251 1391 12550
refl 251
law 13739
subst 13737 251 6 13738 13740
+ 58 6
refl 13742
law 13743
subst 13736 6 251 13741 13744
subst 13733 13690 173 13704 13745
mulS 251 1
law 13747
add0 13724
law 13749
subst 13730 13724 13731 13748 13750
subst 13730 13731 173 13746 13751
mp 13726 13727 13752
intro 13753
mp 13717 13723 13754
intro 13755
mp 13720 13721 13756
intro 13757
mp 13666 1391 13758
intro 13759
mp 13668 13712 13760
intro 13761
dne 13762
mp 13666 1391 13763
intro 13764
gen 13765
mp 428 13655 13766
intro 13767
dne 13768
intro 13769
mp 268 1391 1391
intro 13771
intro 13772
mp 431 1391 13773
intro 13774
dne 13775
mp 268 13770 13776
mp 13649 1391 13777
intro 13778
gen 13779
mp 434 1391 13780
intro 13781
dne 13782
intro 13783
gen 13784
mp 13594 13638 13785
gen 13786
mp 437 13582 13787
intro 13788
imp 102 424
spec 180 0 1391
spec 13790 1 13791
mp 102 13792 4536
gen 13793
mp 425 13789 13794
intro 13795
= 229 2519
imp 13797 89
all 13798
imp 13799 89
+ 5417 132
= 117 13801
imp 13802 89
all 13803
imp 13804 89
imp 13805 89
imp 13800 13806
imp 13807 89
= 117 1
imp 5425 13809
imp 13808 13810
= 174 2530
imp 13812 89
all 13813
imp 13814 89
+ 5383 17
= 132 13816
imp 13817 89
all 13818
imp 13819 89
imp 13820 89
imp 13815 13821
imp 13822 89
= 7 2530
imp 13824 89
all 13825
imp 13826 89
+ 5383 5
= 132 13828
imp 13829 89
all 13830
imp 13831 89
imp 13832 89
imp 13827 13833
imp 13834 89
imp 13835 109
imp 13823 13836
all 13837
= 367 319
imp 13839 89
all 13840
imp 13841 89
imp 13842 89
imp 317 13843
imp 13844 89
= 367 331
imp 13846 89
all 13847
imp 13848 89
imp 13849 89
imp 330 13850
imp 13851 89
imp 13852 109
imp 13845 13853
all 13854
all 13855
all 13856
spec 344 5 1391
spec 13857 1 13858
spec 342 0 13859
spec 13838 17 13860
spec 13811 51 13861
mp 403 13862 1391
mp 362 13863 1391
intro 13864
mp 403 1391 1391
intro 13866
intro 13867
mp 405 1391 13868
intro 13869
dne 13870
mp 403 13865 13871
intro 13872
mp 390 1391 1391
intro 13874
intro 13875
mp 405 1391 13876
intro 13877
dne 13878
mp 390 13873 13879
intro 13880
mp 406 1391 1391
intro 13882
intro 13883
mp 408 1391 13884
intro 13885
dne 13886
mp 406 13881 13887
intro 13888
mp 408 1391 6042
intro 13890
dne 13891
mp 362 13889 13892
intro 13893
mp 409 13894 1391
mp 1346 1391 13895
intro 13896
gen 13897
mp 411 1391 13898
intro 13899
dne 13900
mp 1379 1391 13901
intro 13902
gen 13903
mp 414 1391 13904
intro 13905
dne 13906
intro 13907
gen 13908
gen 13909
mp 419 13796 13910
intro 13911
+ 801 17
= 13913 230
imp 13914 89
all 13915
imp 13916 89
imp 13917 89
imp 317 13918
imp 13919 89
+ 7757 117
= 13921 367
imp 13922 89
all 13923
imp 13924 89
imp 13925 89
imp 7563 13926
imp 13927 89
= 7 6919
imp 13929 89
all 13930
imp 13931 89
+ 7757 5
= 13933 367
imp 13934 89
all 13935
imp 13936 89
imp 13937 89
imp 13932 13938
imp 13939 89
imp 13940 2046
imp 13928 13941
+ 7769 17
= 13943 454
imp 13944 89
all 13945
imp 13946 89
imp 13947 89
imp 6954 13948
imp 13949 89
= 7 6950
imp 13951 89
all 13952
imp 13953 89
+ 7769 5
= 13955 454
imp 13956 89
all 13957
imp 13958 89
imp 13959 89
imp 13954 13960
imp 13961 89
imp 13962 109
imp 13950 13963
all 13964
= 257 506
imp 13966 89
all 13967
imp 13968 89
imp 13969 89
imp 255 13970
imp 13971 89
= 269 506
imp 13973 89
all 13974
imp 13975 89
imp 13976 89
imp 268 13977
imp 13978 89
imp 13979 109
imp 13972 13980
all 13981
all 13982
spec 281 132 1391
spec 13983 283 13984
spec 13965 5 13985
spec 13942 1 13986
+ 6924 5
= 367 13988
imp 13989 89
all 13990
imp 13991 89
imp 13992 89
imp 13932 13993
imp 13994 89
imp 13995 13940
+ 7791 5
= 13997 454
imp 13998 89
all 13999
imp 14000 89
imp 14001 89
imp 848 14002
imp 14003 89
imp 857 14004
all 14005
= 506 290
imp 14007 89
all 14008
imp 14009 89
imp 14010 89
imp 288 14011
imp 14012 89
= 299 506
imp 14014 89
all 14015
imp 14016 89
imp 14017 89
imp 288 14018
imp 14019 89
imp 14013 14020
all 14021
all 14022
spec 310 132 1391
spec 14023 117 14024
spec 14006 17 14025
spec 13996 5 14026
mp 326 14027 1391
mp 13920 13987 14028
spec 13996 1 14026
mp 338 14030 1391
mp 13492 14029 14031
intro 14032
intro 14033
gen 14034
gen 14035
gen 14036
gen 14037
gen 14038
mp 345 13912 14039
intro 14040
mp 296 1391 13542
intro 14042
dne 14043
mp 288 1391 14044
spec 13915 1 1391
= 13555 1
subst 14047 290 132 7502 13562
mp 300 14046 14048
intro 14049
mp 13917 1391 14050
intro 14051
gen 14052
mp 293 7492 14053
intro 14054
dne 14055
mp 303 14045 14056
intro 14057
intro 14058
gen 14059
gen 14060
gen 14061
gen 14062
mp 311 14041 14063
intro 14064
imp 241 89
all 14066
= 237 13696
= 4887 4199
= 132 117
imp 14069 14070
= 4179 13
= 230 5
imp 14072 14073
all 14074
spec 46 117 1391
spec 14075 17 14076
spec 14071 236 14077
+ 11282 132
= 14079 1
= 367 1
+ 10851 117
+ 11282 117
= 14082 14083
imp 669 2046
imp 126 14085
spec 219 5 1391
spec 14086 1 14087
= 391 231
imp 14089 89
all 14090
imp 14091 89
= 229 449
imp 14093 89
all 14094
imp 14095 89
+ 526 117
= 14097 367
+ 10851 132
= 14099 367
imp 14100 209
imp 14098 14101
imp 14096 14102
= 2234 1443
imp 14104 89
all 14105
imp 14106 89
+ 1223 132
= 14108 454
* 449 1
+ 14110 230
= 14111 454
imp 14112 209
imp 14109 14113
imp 14107 14114
all 14115
= 2335 1505
imp 14117 89
all 14118
imp 14119 89
+ 2263 230
= 14121 506
* 1443 1
+ 14123 17
= 14124 506
imp 14125 209
imp 14122 14126
imp 14120 14127
all 14128
all 14129
= 229 2290
imp 14131 89
all 14132
imp 14133 89
+ 2364 117
= 14135 976
* 1505 1
+ 14137 17
= 14138 976
imp 14139 209
imp 14136 14140
imp 14134 14141
all 14142
all 14143
all 14144
= 237 2243
= 240 2243
imp 14147 209
imp 14146 14148
imp 235 14149
all 14150
all 14151
all 14152
all 14153
spec 249 230 1391
spec 14154 132 14155
spec 14145 17 14156
spec 14130 117 14157
spec 14116 1 14158
spec 14103 5 14159
mp 14092 14160 1391
mp 241 14161 1391
mp 238 14162 1391
mp 113 14088 14163
= 2234 449
imp 14165 89
all 14166
imp 14167 89
= 14079 367
= 14082 367
imp 14170 669
imp 14169 14171
imp 14168 14172
= 2335 1443
imp 14174 89
all 14175
imp 14176 89
+ 1223 230
= 14178 454
+ 14110 132
= 14180 454
imp 14181 209
imp 14179 14182
imp 14177 14183
all 14184
= 2888 1505
imp 14186 89
all 14187
imp 14188 89
+ 2263 367
= 14190 506
imp 14191 14126
imp 14189 14192
all 14193
all 14194
spec 14145 117 14156
spec 14195 17 14196
spec 14185 5 14197
spec 14173 1 14198
mp 235 14199 1391
mp 238 14200 1391
mp 241 14201 1391
mp 209 14164 14202
subst 1930 5 1 14203 1932
subst 1404 1 5 14204 1620
refl 13696
law 14206
subst 14084 5 1 14205 14207
= 1 14097
refl 240
law 14210
subst 14209 240 230 1391 14211
subst 14081 240 13696 14208 14212
subst 14080 230 13696 14213 1391
mp 14068 14078 14214
mp 12968 1391 14215
intro 14216
gen 14217
mp 14067 1391 14218
intro 14219
dne 14220
mp 37 1391 14221
intro 14222
gen 14223
mp 260 1391 14224
intro 14225
dne 14226
intro 14227
mp 273 1391 1391
intro 14229
intro 14230
mp 275 1391 14231
intro 14232
dne 14233
mp 273 14228 14234
intro 14235
mp 275 1391 13773
intro 14237
dne 14238
mp 268 14236 14239
intro 14240
mp 276 14241 1391
intro 14242
mp 261 1391 1391
intro 14244
intro 14245
mp 263 1391 14246
intro 14247
dne 14248
mp 261 14243 14249
intro 14250
mp 255 1391 1391
intro 14252
intro 14253
mp 263 1391 14254
intro 14255
dne 14256
mp 255 14251 14257
intro 14258
mp 264 14259 1391
intro 14260
intro 14261
gen 14262
gen 14263
gen 14264
gen 14265
mp 282 14065 14266
intro 14267
s 14079
+ 14269 1
= 14270 14079
imp 14271 89
all 14272
imp 14273 89
spec 186 237 1391
+ 14097 1
= 14276 14079
imp 14277 89
all 14278
imp 14279 89
= 14270 14097
imp 14281 89
all 14282
imp 14283 89
+ 13370 230
s 14285
+ 14286 1
+ 4931 132
= 14287 14288
imp 14289 89
all 14290
imp 14291 89
+ 14288 1
= 14293 5
imp 14294 89
all 14295
imp 14296 89
= 14287 5
imp 14298 89
all 14299
imp 14300 89
imp 14297 14301
imp 14292 14302
* 1443 132
+ 14304 367
s 14305
+ 14306 1
= 14307 17
imp 14308 89
all 14309
imp 14310 89
= 14307 5
imp 14312 89
all 14313
imp 14314 89
imp 113 14315
imp 14311 14316
all 14317
s 237
spec 130 14319 1391
spec 14318 240 14320
spec 14303 237 14321
+ 11282 231
+ 14323 1
= 14324 14097
imp 14325 89
all 14326
imp 14327 89
= 14270 14323
imp 14329 89
all 14330
imp 14331 89
+ 13370 449
= 14287 14333
imp 14334 89
all 14335
imp 14336 89
+ 14333 1
= 14338 5
imp 14339 89
all 14340
imp 14341 89
imp 14342 14301
imp 14337 14343
spec 14318 13732 14320
spec 14344 240 14345
+ 11282 228
+ 14347 1
= 14348 14323
imp 14349 89
all 14350
imp 14351 89
= 14270 14347
imp 14353 89
all 14354
imp 14355 89
+ 13370 231
= 14287 14357
imp 14358 89
all 14359
imp 14360 89
+ 14357 1
= 14362 5
imp 14363 89
all 14364
imp 14365 89
imp 14366 14301
imp 14361 14367
+ 236 251
spec 14318 14369 14320
spec 14368 13732 14370
= 14319 14369
= 14269 1
imp 14373 14301
spec 115 14319 1391
spec 14374 14369 14375
= 1 14347
addS 236 117
law 14378
refl 14369
law 14380
subst 14377 14369 14319 14379 14381
mp 14372 14376 14382
mp 14356 14371 14383
+ 11282 1
= 14385 11282
imp 14386 89
all 14387
imp 14388 89
+ 13370 1
= 14390 13370
imp 14391 89
all 14392
imp 14393 89
= 2234 5
imp 14395 89
all 14396
imp 14397 89
+ 13370 5
= 14362 14399
imp 14400 89
all 14401
imp 14402 89
imp 14398 14403
imp 14394 14404
+ 14304 1
= 14406 14304
imp 14407 89
all 14408
imp 14409 89
+ 14304 17
+ 14411 1
+ 14304 5
= 14412 14413
imp 14414 89
all 14415
imp 14416 89
imp 113 14417
imp 14410 14418
all 14419
+ 5903 1
= 14421 117
imp 14422 89
all 14423
imp 14424 89
+ 5903 17
+ 14426 1
= 14427 140
imp 14428 89
all 14429
imp 14430 89
imp 113 14431
imp 14425 14432
all 14433
all 14434
spec 149 236 1391
spec 14435 236 14436
spec 14420 251 14437
spec 14405 228 14438
spec 97 236 1391
mp 14389 14439 14440
mp 235 14441 1391
mp 14352 14384 14442
mp 14332 14346 14443
+ 526 1
= 14445 14097
imp 14446 89
all 14447
imp 14448 89
= 14324 526
imp 14450 89
all 14451
imp 14452 89
= 14338 4931
imp 14454 89
all 14455
imp 14456 89
= 4932 5
imp 14458 89
all 14459
imp 14460 89
imp 14461 14342
imp 14457 14462
+ 14304 1443
+ 14464 1
= 14465 17
imp 14466 89
all 14467
imp 14468 89
= 14465 5
imp 14470 89
all 14471
imp 14472 89
imp 113 14473
imp 14469 14474
all 14475
spec 130 13732 1391
spec 14476 239 14477
spec 14463 240 14478
* 231 173
+ 14480 1
= 14481 526
imp 14482 89
all 14483
imp 14484 89
= 14324 14480
imp 14486 89
all 14487
imp 14488 89
* 449 251
= 14338 14490
imp 14491 89
all 14492
imp 14493 89
+ 14490 1
= 14495 5
imp 14496 89
all 14497
imp 14498 89
imp 14499 14342
imp 14494 14500
spec 14476 13728 14477
spec 14501 239 14502
= 13732 13728
= 14323 1
imp 14505 14342
spec 115 13732 1391
spec 14506 13728 14507
= 1 14480
mulS 228 5
law 14510
refl 13728
law 14512
subst 14509 13728 13732 14511 14513
mp 14504 14508 14514
mp 14489 14503 14515
= 14495 1223
imp 14517 89
all 14518
imp 14519 89
imp 1833 14520
imp 13369 14521
= 2888 1443
imp 14523 89
all 14524
imp 14525 89
= 4941 2263
imp 14527 89
all 14528
imp 14529 89
imp 113 14530
imp 14526 14531
all 14532
= 5802 117
imp 14534 89
all 14535
imp 14536 89
* 1505 17
+ 14538 1
= 14539 153
imp 14540 89
all 14541
imp 14542 89
imp 113 14543
imp 14537 14544
all 14545
all 14546
spec 162 228 1391
spec 14547 228 14548
spec 14533 6 14549
spec 14522 1 14550
mp 2238 14551 13403
mp 191 14552 1391
mp 14485 14516 14553
mp 14453 14479 14554
= 240 240
spec 14447 17 1391
mp 14556 14557 14211
intro 14558
mp 14449 14555 14559
mp 14328 14444 14560
mp 14284 14322 14561
= 240 237
= 14097 1
imp 14564 14297
spec 115 240 1391
spec 14565 237 14566
= 1 14079
refl 237
law 14569
subst 14568 237 230 1391 14570
subst 14564 230 237 14571 1391
mp 14563 14567 14572
mp 14280 14562 14573
mp 14274 14275 14574
intro 14575
imp 209 89
spec 226 1 1391
spec 225 5 14578
mp 14577 14579 1391
mp 191 14576 14580
intro 14581
dne 14582
intro 14583
intro 14584
intro 14585
gen 14586
gen 14587
gen 14588
gen 14589
gen 14590
gen 14591
mp 250 14268 14592
intro 14593
imp 1404 89
spec 214 5 9972
imp 677 669
spec 211 5 1391
spec 14597 1 14598
mp 205 14599 1391
mp 209 14596 14600
spec 12451 1 12452
subst 1404 1 5 1391 1620
mp 109 14602 14603
mp 113 1391 14604
intro 14605
mp 14595 14601 14606
intro 14607
gen 14608
gen 14609
mp 227 14594 14610
intro 14611
spec 5729 1 5730
mp 113 14613 1391
mp 192 14614 1391
mp 191 1849 14615
mp 209 14616 1391
mp 1824 1825 14617
intro 14618
dne 14619
intro 14620
intro 14621
gen 14622
gen 14623
mp 220 14612 14624
intro 14625
mp 197 12192 1391
spec 1110 1 1391
+ 228 5
= 14629 1
= 1 138
refl 140
law 14632
subst 14631 140 17 1391 14633
subst 1642 17 140 14634 1644
= 14629 133
+ 51 4199
+ 117 198
+ 132 6
= 1 14639
= 14639 1
+ 132 2549
= 14642 1
+ 51 4251
= 14644 420
spec 4888 1 4889
refl 4230
law 14647
subst 14645 118 4199 14646 14648
+ 132 420
+ 51 133
= 14650 14651
spec 8582 51 8583
spec 14652 1 14653
subst 14643 4230 14637 14649 14654
= 14639 133
refl 14638
law 14657
subst 14656 198 420 10724 14658
subst 14641 4229 14637 14655 14659
subst 14640 14638 14637 14660 14658
+ 4173 1
+ 4227 5
= 14663 1
+ 4227 1
= 14665 14651
spec 10138 117 10139
spec 14666 1 14667
subst 14664 4230 14637 14649 14668
= 14629 13
refl 391
law 14671
subst 14670 251 4173 4907 14672
subst 14630 14662 14637 14669 14673
subst 14630 14637 14638 14661 14674
subst 14636 198 5 11431 14675
subst 14630 140 17 14635 14676
mp 1826 14628 14677
intro 14678
mp 1112 1391 14679
intro 14680
gen 14681
mp 201 14627 14682
intro 14683
dne 14684
mp 1829 1391 14685
intro 14686
= 117 118
subst 14688 0 1 3191 3920
subst 13809 25 5 1391 14689
mp 37 1391 14690
intro 14691
dne 14692
mp 1829 1391 14693
intro 14694
mp 197 14687 14695
intro 14696
dne 14697
mp 1829 1391 14698
intro 14699
gen 14700
mp 112 1391 14701
intro 14702
dne 14703
intro 14704
intro 14705
gen 14706
gen 14707
mp 216 14626 14708
intro 14709
imp 191 89
= 8 173
imp 14712 89
all 14713
imp 14714 89
imp 14711 14715
all 14716
imp 211 14717
all 14718
imp 102 89
imp 14720 12221
all 14721
ind 211
mp 102 1391 4536
intro 14724
dne 14725
intro 14726
gen 14727
mp 14722 14723 14728
= 25 251
imp 14730 89
all 14731
imp 14732 89
spec 180 1 1391
spec 179 17 14734
imp 12279 714
spec 14736 1 1391
= 229 6
imp 14738 89
all 14739
imp 14740 89
imp 890 14741
spec 180 17 1391
spec 14742 1 14743
mp 126 14744 1391
subst 1843 198 5 11431 14745
mp 1829 1391 14746
intro 14747
mp 677 14737 14748
mp 669 14735 14749
subst 12275 198 5 11431 14750
mp 14733 1391 14751
intro 14752
gen 14753
mp 201 14627 14754
intro 14755
dne 14756
mp 14715 1391 14757
intro 14758
spec 102 6 1391
subst 12204 0 1 3191 14760
mp 14715 1391 14761
intro 14762
mp 197 14759 14763
intro 14764
dne 14765
intro 14766
gen 14767
intro 14768
gen 14769
mp 14719 14729 14770
mp 212 14710 14771
intro 14772
= 198 0
imp 14774 89
= 6 198
imp 14776 89
all 14777
imp 14778 89
imp 14775 14779
imp 203 14780
all 14781
= 0 0
imp 14783 89
= 0 198
imp 14785 89
all 14786
imp 14787 89
imp 14784 14788
ind 203
mp 14783 1391 1659
intro 14791
dne 14792
intro 14793
mp 14789 14790 14794
= 198 198
spec 14777 1 1391
refl 198
law 14798
mp 14796 14797 14799
intro 14800
intro 14801
intro 14802
gen 14803
mp 14782 14795 14804
mp 204 14773 14805
intro 14806
mp 191 1849 1391
spec 115 1 1391
spec 114 5 14809
subst 1930 5 1 1391 1932
mp 1404 14810 14811
mp 209 14808 14812
mp 1824 1825 14813
intro 14814
intro 14815
gen 14816
gen 14817
mp 195 14807 14818
intro 14819
nz 1
law 14821
+ 5 198
= 14823 2559
+ 1 6
= 14825 10710
= 6 0
imp 14826 14827
+ 1 173
= 14829 13
= 173 5
imp 14830 14831
all 14832
spec 46 198 1391
spec 14833 0 14834
spec 14828 5 14835
+ 17 6
= 14837 1
= 1 2561
refl 2559
law 14840
subst 14839 2559 5 2565 14841
subst 10681 5 2559 14842 1391
+ 17 2549
= 14844 1
+ 17 420
= 14846 10690
spec 8426 51 8427
spec 14847 1 14848
subst 14845 9605 10678 10688 14849
= 14837 25
refl 14823
law 14852
subst 14851 198 420 10724 14853
subst 14838 9604 10678 14850 14854
subst 14838 10678 7 10700 14855
subst 14838 7 2559 14843 14856
mp 14824 14836 14857
mp 14774 14822 14858
mp 89 1391 14859
intro 14860
gen 14861
mp 184 1391 14862
intro 14863
dne 14864
intro 14865
gen 14866
mp 187 14820 14867
intro 14868
spec 12560 1 1391
+ 251 5
= 14871 198
= 1 140
refl 25
law 14874
subst 14873 25 5 1391 14875
subst 1930 5 25 14876 1932
= 14871 1
+ 51 42
s 25
s 140
= 1 14881
= 14881 1
+ 42 51
+ 5 117
+ 14885 51
= 14886 1
+ 1 4171
spec 9606 17 9608
+ 1 2556
+ 5 4203
= 14891 8
refl 14890
law 14893
subst 14892 2556 4171 4202 14894
+ 14885 1
= 14896 8424
spec 22 17 8136
spec 14897 51 14898
subst 14887 14890 14888 14895 14899
subst 14887 14888 14879 14889 14900
s 42
= 1 14886
+ 42 0
s 14904
+ 14885 0
s 14906
= 14907 198
add0 42
law 14909
refl 14905
law 14911
subst 14908 14904 42 14910 14912
addS 42 0
law 14914
subst 14887 14905 14902 14913 14915
refl 14884
law 14917
subst 14903 14884 14902 14916 14918
= 14881 198
spec 4200 1 4201
refl 14880
law 14922
subst 14920 25 42 14921 14923
subst 14883 14902 14884 14919 14924
subst 14883 14884 14879 14901 14925
subst 14882 14880 14879 14926 14923
+ 4173 5
= 14928 1
+ 51 140
= 14930 420
refl 10690
law 14932
subst 14931 25 42 14921 14933
= 14662 4230
spec 10138 17 10139
spec 14935 1 14936
subst 14929 10690 14879 14934 14937
= 14871 13
refl 174
law 14940
subst 14939 173 4171 4217 14941
subst 14878 10689 14879 14938 14942
subst 14878 14879 14880 14927 14943
subst 14872 25 5 14877 14944
mp 175 14870 14945
intro 14946
mp 12562 1391 14947
intro 14948
gen 14949
mp 112 1391 14950
intro 14951
dne 14952
intro 14953
gen 14954
gen 14955
mp 181 14869 14956
intro 14957
spec 135 1 1391
+ 118 5
= 14960 18
= 4252 118
= 4251 117
imp 14962 14963
= 6308 8
= 6307 5
imp 14965 14966
all 14967
spec 40 118 1391
spec 14968 17 14969
spec 14964 5 14970
+ 4251 17
= 14972 1
+ 1 14885
+ 138 5
= 1 14975
= 14975 1
+ 4166 5
= 14978 1
+ 5 4199
spec 32 117 8442
+ 17 4251
= 14982 25
refl 8424
law 14984
subst 14983 118 4199 14646 14985
+ 4166 1
+ 17 133
= 14987 14988
spec 8093 117 8094
spec 14989 1 14990
subst 14979 8424 14980 14986 14991
subst 14979 14980 14974 14981 14992
= 14975 13
spec 4888 5 4889
refl 164
law 14996
subst 14994 140 14885 14995 14997
subst 14977 14896 14974 14993 14998
subst 14976 164 14974 14999 14997
+ 4199 5
+ 5 132
+ 15002 17
= 15003 1
+ 1 140
+ 5 138
= 15006 8
refl 15005
law 15008
subst 15007 140 14885 14995 15009
+ 15002 1
= 15011 4233
spec 22 117 8136
spec 15012 5 15013
subst 15004 15005 14974 15010 15014
= 14972 42
refl 14960
law 15017
subst 15016 118 4199 14646 15018
subst 14973 15001 14974 15015 15019
subst 14973 14974 164 15000 15020
subst 14973 164 18 1391 15021
mp 14961 14971 15022
mp 119 14959 15023
intro 15024
mp 137 1391 15025
intro 15026
gen 15027
mp 167 1391 15028
intro 15029
dne 15030
intro 15031
gen 15032
gen 15033
gen 15034
mp 172 14958 15035
intro 15036
= 4796 151
imp 15038 89
all 15039
imp 15040 89
= 4808 1177
imp 15042 89
all 15043
imp 15044 89
+ 4705 3227
+ 1177 15046
= 15047 151
spec 15043 15046 1391
+ 4710 64
+ 4016 15050
= 15051 553
= 1 7979
refl 806
law 15054
subst 15053 806 132 1391 15055
subst 7499 132 806 15056 7501
* 7979 5
+ 4710 15058
+ 4016 15059
* 7979 1
= 15060 15061
= 1 4251
refl 118
law 15064
subst 15063 118 17 1391 15065
subst 1642 17 118 15066 1644
= 15060 1
+ 4705 1026
+ 2733 15069
+ 64 15070
* 806 118
* 7979 4251
= 1 15073
= 15073 1
+ 5 230
* 15076 4199
+ 17 367
* 15078 15002
= 15079 1
+ 64 4705
+ 2733 1026
+ 15081 15082
+ 8815 4710
+ 368 5164
+ 15084 15085
= 15086 1
+ 4705 15082
+ 64 15088
+ 4710 15085
+ 8815 15090
= 15091 8833
+ 4710 8063
+ 368 4711
= 15093 15094
spec 11127 2733 11128
spec 15095 1026 15096
refl 15089
law 15098
subst 15092 15088 15070 15097 15099
+ 15084 1
+ 8815 4711
= 15101 15102
spec 8943 4705 8944
spec 15103 15082 15104
subst 15087 15089 15071 15100 15105
* 5 4199
* 230 4199
+ 15107 15108
* 17 15002
* 367 15002
+ 15110 15111
= 15112 1
+ 15081 15108
+ 15084 15111
= 15115 15101
= 15111 1
+ 2732 1177
+ 2631 4016
= 15119 1
+ 2733 1177
+ 368 4016
= 15122 8063
spec 8653 117 8654
refl 15121
law 15125
subst 15123 1177 1026 15124 15126
+ 1 4016
= 15119 15128
refl 15118
law 15130
subst 15129 2732 2733 8655 15131
subst 15120 15121 15082 15127 15132
* 367 8
+ 2631 8652
= 15134 15135
* 454 8
+ 2639 11245
= 15137 15138
all 15139
spec 74 230 1391
spec 15140 1 15141
spec 15136 117 15142
subst 15117 15118 15082 15133 15143
refl 15114
law 15145
subst 15116 15108 15082 15144 15146
+ 1 15111
= 15112 15148
= 15110 1
+ 59 4705
+ 69 4710
= 15152 4712
refl 15151
law 15154
subst 15153 59 64 10183 15155
spec 8203 1 8204
spec 72 117 15157
subst 15150 15151 15081 15156 15158
refl 15109
law 15160
subst 15149 15107 15081 15159 15161
subst 15113 15114 15083 15147 15162
* 15078 1
+ 70 8652
= 15164 15165
* 140 1
+ 643 59
= 15167 15168
all 15169
spec 80 5 1391
spec 15170 230 15171
spec 15166 4199 15172
subst 15080 15109 15083 15163 15173
subst 15080 15083 15071 15106 15174
* 15076 118
* 15078 4251
= 15177 15164
refl 15176
law 15179
subst 15178 118 4199 14646 15180
* 1 4251
= 15073 15182
spec 8295 5 8296
refl 15072
law 15185
subst 15183 806 15076 15184 15186
subst 15075 15176 15077 15181 15187
subst 15075 15077 15071 15175 15188
subst 15074 15072 15071 15189 15186
+ 2733 4705
+ 64 15191
+ 1026 15192
+ 368 4710
+ 8815 15194
+ 5164 15195
= 15196 1
+ 1026 15191
+ 64 15198
+ 5164 15194
+ 8815 15200
= 15201 8833
= 15200 1
+ 1026 4705
+ 2733 15204
+ 5164 4710
+ 368 15206
= 15207 8063
+ 5164 1
+ 1 5164
= 15209 15210
spec 15 1026 1391
spec 15211 4705 15212
refl 15205
law 15214
subst 15208 15204 15069 15213 15215
+ 5164 8063
+ 368 15209
= 15217 15218
+ 5191 8
+ 5191 1
+ 5 15221
= 15220 15222
all 15223
spec 34 1026 1391
spec 15224 2733 15225
spec 15219 4705 15226
subst 15203 15205 15070 15216 15227
refl 15199
law 15229
subst 15202 15198 15070 15228 15230
+ 5164 8833
+ 8815 15209
= 15232 15233
spec 15224 64 15225
spec 15234 15191 15235
subst 15197 15199 15071 15231 15236
* 806 1
+ 4705 15238
+ 1026 15239
+ 5164 15059
= 15241 15209
= 15059 1
+ 64 2733
+ 4705 15244
+ 8815 368
+ 4710 15246
= 15247 1
+ 4705 2733
+ 64 15249
+ 4710 368
+ 8815 15251
= 15252 8833
spec 4713 2733 4714
refl 15250
law 15255
subst 15253 15249 15191 15254 15256
+ 4710 8833
= 15258 15102
spec 11127 64 11128
spec 15259 2733 15260
subst 15248 15250 15192 15257 15261
= 15059 4711
= 15058 1
* 15076 1
* 15078 5
= 15266 1
+ 59 2732
+ 69 2631
= 15269 1
+ 64 2732
+ 8815 2631
= 15272 8833
refl 15271
law 15274
subst 15273 2732 2733 8655 15275
= 15269 8659
refl 15268
law 15278
subst 15277 59 64 10183 15279
subst 15270 15271 15244 15276 15280
spec 15166 1 15172
subst 15267 15268 15244 15281 15282
= 15058 64
refl 15238
law 15285
subst 15284 806 15076 15184 15286
subst 15264 15265 15244 15283 15287
refl 15239
law 15289
subst 15263 15238 15244 15288 15290
subst 15243 15245 15192 15262 15291
refl 15240
law 15293
subst 15242 15239 15192 15292 15294
+ 1 15059
= 15060 15296
+ 1177 15239
refl 15298
law 15299
subst 15297 1177 1026 15124 15300
subst 15068 15240 15193 15295 15301
subst 15068 15193 15071 15237 15302
subst 15068 15071 15072 15190 15303
subst 15062 118 17 15067 15304
subst 15052 806 132 15057 15305
mp 15048 15049 15306
intro 15307
mp 15045 1391 15308
intro 15309
gen 15310
mp 121 1391 15311
intro 15312
dne 15313
mp 15041 1391 15314
intro 15315
gen 15316
mp 136 1391 15317
intro 15318
dne 15319
intro 15320
intro 15321
gen 15322
gen 15323
gen 15324
gen 15325
mp 163 15037 15326
intro 15327
+ 4163 1
= 15329 138
imp 15330 89
all 15331
imp 15332 89
+ 1180 1
= 15334 4163
imp 15335 89
all 15336
imp 15337 89
+ 4163 8
= 15339 138
spec 15336 8 1391
+ 1180 18
= 15342 4199
+ 7979 1
= 15342 15344
= 15342 1
+ 5 4224
+ 1 15347
+ 806 118
+ 7979 4251
= 1 15350
= 15350 1
+ 15076 4199
+ 15078 15002
= 15354 1
+ 1 4224
+ 5 15356
spec 32 4224 8442
+ 230 4199
+ 5 15359
+ 367 15002
+ 17 15361
= 15362 25
= 15361 1
+ 1 4163
+ 5 1180
= 15366 8
spec 8295 117 8296
refl 15365
law 15369
subst 15367 4163 4224 15368 15370
+ 454 8
+ 5 3125
= 15372 15373
all 15374
spec 34 230 1391
spec 15375 1 15376
spec 4191 117 15377
subst 15364 15365 15356 15371 15378
refl 15360
law 15380
subst 15363 15359 15356 15379 15381
+ 15078 1
+ 17 3116
= 15383 15384
spec 8093 230 8094
spec 15385 4199 15386
subst 15355 15360 15357 15382 15387
subst 15355 15357 15348 15358 15388
+ 15076 118
+ 15078 4251
= 15391 15383
refl 15390
law 15393
subst 15392 118 4199 14646 15394
+ 1 4251
= 15350 15396
refl 15349
law 15398
subst 15397 806 15076 15184 15399
subst 15352 15390 15353 15395 15400
subst 15352 15353 15348 15389 15401
subst 15351 15349 15348 15402 15399
+ 4224 13
+ 132 367
+ 15405 8145
= 15406 1
+ 1 15076
+ 117 15408
+ 5 15078
+ 132 15410
= 15411 1
+ 117 15076
+ 1 15413
+ 132 15078
+ 5 15415
= 15416 8
+ 132 25
= 15418 14988
spec 8582 5 8583
spec 15419 230 15420
refl 15414
law 15422
subst 15417 15413 15347 15421 15423
spec 4234 15076 8590
subst 15412 15414 15348 15424 15425
+ 230 13
+ 117 15427
+ 367 8145
+ 132 15429
= 15430 133
= 15429 1
+ 1 806
+ 5 7979
= 15434 8
refl 15433
law 15436
subst 15435 806 15076 15184 15437
spec 4191 5 15377
subst 15432 15433 15408 15438 15439
refl 15428
law 15441
subst 15431 15427 15408 15440 15442
+ 15405 1
+ 132 3116
= 15444 15445
+ 806 1
= 15447 8579
all 15448
spec 23 117 1391
spec 15449 230 15450
spec 15446 13 15451
subst 15407 15428 15409 15443 15452
subst 15407 15409 15348 15426 15453
+ 4224 8
+ 15405 18
= 15456 15444
refl 15455
law 15458
subst 15457 8 13 8384 15459
+ 1 18
= 15342 15461
refl 15339
law 15463
subst 15462 4163 4224 15368 15464
subst 15346 15455 15404 15460 15465
subst 15346 15404 15348 15454 15466
subst 15346 15348 15349 15403 15467
subst 15345 118 17 15067 15468
subst 15343 806 132 15057 15469
mp 15340 15341 15470
intro 15471
mp 15338 1391 15472
intro 15473
gen 15474
mp 121 1391 15475
intro 15476
dne 15477
mp 15333 1391 15478
intro 15479
gen 15480
mp 136 1391 15481
intro 15482
dne 15483
intro 15484
intro 15485
gen 15486
gen 15487
gen 15488
gen 15489
mp 150 15328 15490
intro 15491
= 4232 17
spec 12474 8 1391
+ 230 18
= 15495 1
= 15495 13
= 1 6307
subst 15498 4251 117 1391 6446
refl 117
law 15500
subst 9928 117 4251 15499 15501
+ 1 15002
+ 6307 5
= 1 15504
= 15504 1
+ 6625 5
= 15507 1
+ 5 4887
spec 32 132 8442
+ 17 806
= 15511 25
spec 4180 1 4181
refl 4233
law 15514
subst 15512 133 4887 15513 15515
+ 6625 1
+ 17 3084
= 15517 15518
spec 8093 132 8094
spec 15519 1 15520
subst 15508 4233 15509 15516 15521
subst 15508 15509 15503 15510 15522
= 15504 13
spec 4180 5 4181
refl 4252
law 15526
subst 15524 4251 15002 15525 15527
subst 15506 15011 15503 15523 15528
subst 15505 4252 15503 15529 15527
+ 132 13
+ 230 8145
= 15532 1
+ 5 6307
= 15534 8
refl 15396
law 15536
subst 15535 4251 15002 15525 15537
spec 4192 1 4193
spec 8581 5 15539
subst 15533 15396 15503 15538 15540
= 15495 3084
refl 4232
law 15543
subst 15542 8 13 8384 15544
subst 15496 15531 15503 15541 15545
subst 15496 15503 4252 15530 15546
subst 15497 4251 117 15502 15547
subst 15496 118 17 15067 15548
mp 15493 15494 15549
intro 15550
mp 12476 1391 15551
intro 15552
gen 15553
mp 121 1391 15554
intro 15555
dne 15556
mp 7643 1391 15557
intro 15558
gen 15559
mp 121 1391 15560
intro 15561
dne 15562
intro 15563
intro 15564
gen 15565
gen 15566
gen 15567
mp 131 15492 15568
intro 15569
= 2559 1
spec 111 0 1391
= 2561 1
subst 15573 5 1 1391 2565
mp 15571 15572 15574
intro 15575
intro 15576
gen 15577
gen 15578
mp 116 15570 15579
intro 15580
= 4716 198
spec 105 51 1391
= 1 6
subst 15584 198 420 10724 14799
subst 10709 420 198 15585 10707
mp 15582 15583 15586
intro 15587
gen 15588
mp 108 15581 15589
intro 15590
spec 100 1 1391
spec 3 1 1391
mp 3 15592 15593
intro 15594
gen 15595
mp 103 15591 15596
intro 15597
= 10710 1
spec 95 0 1391
mp 15599 15600 10714
intro 15601
gen 15602
mp 98 15598 15603
intro 15604
spec 90 1 1391
mp 56 15606 8723
intro 15607
gen 15608
mp 93 15605 15609
intro 15610
* 69 198
* 5 198
* 17 15613
= 15612 15614
imp 84 15615
all 15616
* 59 0
* 5 1646
= 15618 15619
ind 84
* 69 0
= 15622 1
= 4551 70
= 1 1313
refl 1646
law 15626
subst 15625 1646 0 1652 15627
refl 1313
law 15629
subst 15624 0 1646 15628 15630
= 1 4551
mul0 5
law 15633
subst 15632 1313 0 15634 15630
subst 1633 1313 15619 15631 15635
mul0 59
law 15637
subst 15623 0 15619 15636 15638
mp 15620 15621 15639
* 699 6
= 15641 1
+ 82 69
* 699 5
+ 15644 699
= 15645 1
+ 83 69
+ 11353 699
= 15648 1
+ 59 5
* 17 15650
+ 69 17
* 117 15652
= 15653 643
* 17 6
= 1 15655
mulS 5 1
law 15657
refl 15613
law 15659
subst 15656 15613 15650 15658 15660
refl 15651
law 15662
subst 15654 15650 15613 15661 15663
= 1 15653
+ 69 1
* 117 15666
+ 11353 643
= 15667 15668
spec 9008 59 9009
spec 15669 5 15670
subst 15665 15651 15647 15671 15663
subst 15649 15651 15614 15664 15672
= 15645 10483
refl 15643
law 15675
subst 15674 82 83 1391 15676
subst 15646 15647 15614 15673 15677
mulS 69 1
law 15679
subst 15642 15643 15614 15678 15680
intro 15681
gen 15682
mp 15617 15640 15683
gen 15684
gen 15685
mp 87 15611 15686
intro 15687
+ 117 17
* 15689 5
= 15690 1
* 1 18
* 5 15689
= 15693 1
+ 4884 64
+ 4705 8815
= 15696 1
+ 70 64
+ 153 8815
= 15699 4495
spec 66 1 1391
spec 65 5 15701
refl 15698
law 15703
subst 15700 64 59 15702 15704
+ 1 8815
= 15696 15706
spec 65 17 15701
refl 15695
law 15709
subst 15707 4884 70 15708 15710
subst 15697 15698 77 15705 15711
* 5 118
+ 4705 59
= 15713 15714
spec 73 17 8239
spec 15715 5 15716
subst 15694 15695 77 15712 15717
* 15689 1
* 1 15689
= 15719 15720
spec 66 18 1391
spec 15721 1 15722
subst 15691 15692 77 15718 15723
gen 15724
gen 15725
gen 15726
mp 81 15688 15727
intro 15728
* 17 14823
* 17 198
+ 69 15731
= 15730 15732
imp 72 15733
all 15734
* 5 10710
+ 59 1313
= 15736 15737
ind 72
* 17 2559
= 15740 1
= 69 1
+ 59 0
+ 69 0
= 15744 15666
refl 15743
law 15746
subst 15745 0 1313 15635 15747
= 1 15744
add0 59
law 15750
subst 15749 15743 59 15751 15747
subst 15742 15743 15737 15748 15752
= 15740 70
refl 15736
law 15755
subst 15754 10710 1 10714 15756
subst 15741 59 15737 15753 15757
mp 15738 15739 15758
* 117 14837
= 15760 1
* 17 9
s 18
* 117 15763
= 15764 1
+ 68 17
* 117 18
+ 15767 117
= 15768 1
+ 71 17
+ 699 153
+ 15771 117
= 15772 1
+ 70 17
+ 69 15774
+ 153 117
+ 699 15776
+ 699 1
= 15777 15778
* 117 6
= 1 15780
mulS 17 1
law 15782
refl 15731
law 15784
subst 15781 15731 15774 15783 15785
refl 15775
law 15787
subst 15779 15774 15731 15786 15788
+ 15771 1
+ 699 4495
= 15790 15791
+ 3789 5
+ 15793 1
+ 3789 8
= 15794 15795
all 15796
spec 23 69 1391
spec 15797 70 15798
spec 15792 17 15799
subst 15773 15775 15732 15789 15800
= 15768 4199
refl 15766
law 15803
subst 15802 68 71 1391 15804
subst 15769 15770 15732 15801 15805
mulS 17 8
law 15807
subst 15765 15766 15732 15806 15808
= 15760 643
addS 5 1
law 15811
refl 15730
law 15813
subst 15810 14823 9 15812 15814
subst 15761 15762 15732 15809 15815
intro 15816
gen 15817
mp 15735 15759 15818
gen 15819
gen 15820
mp 75 15729 15821
intro 15822
= 15613 13479
imp 65 15824
all 15825
= 1646 48
ind 65
= 1313 1
subst 2079 48 0 2077 2081
subst 15829 0 48 15830 1652
mp 15827 15828 15831
= 15655 1
= 15652 1
+ 64 5
* 6 17
= 1 15836
spec 62 1 1391
spec 61 5 15838
refl 13479
law 15840
subst 15837 13479 15835 15839 15841
= 15652 42
refl 15650
law 15844
subst 15843 59 64 1391 15845
subst 15834 15835 13479 15842 15846
subst 15833 15650 13479 15847 15658
intro 15848
gen 15849
mp 15826 15832 15850
gen 15851
mp 67 15823 15852
intro 15853
* 6 198
+ 15613 198
= 15855 15856
imp 61 15857
all 15858
+ 1646 0
= 13620 15860
ind 61
= 13624 1
+ 1313 0
= 1 15864
add0 1646
law 15866
refl 15860
law 15868
subst 15865 15860 1646 15867 15869
subst 1633 1646 15860 15870 15628
subst 15863 0 15860 15871 13628
mp 15861 15862 15872
* 173 6
= 15874 1
+ 10933 173
= 15876 1
+ 60 6
+ 69 5
+ 15879 173
= 15880 1
+ 60 5
s 15882
+ 15879 17
s 15884
= 15885 1
+ 15650 1
s 15887
+ 15652 5
s 15889
= 15890 1
+ 15650 198
+ 15652 6
= 15893 14825
refl 15892
law 15895
subst 15894 15650 15613 15661 15896
= 1 15893
addS 15650 1
law 15899
subst 15898 15892 15888 15900 15896
subst 15891 15892 15856 15897 15901
= 15885 198
+ 15879 1
+ 15666 5
= 15904 15905
+ 789 1
+ 15778 5
= 15907 15908
all 15909
spec 29 59 1391
spec 15910 1 15911
spec 15906 5 15912
refl 15883
law 15914
subst 15903 15882 15887 15913 15915
subst 15886 15888 15856 15902 15916
addS 60 5
law 15918
subst 15881 15883 15856 15917 15919
= 15876 14829
subst 15921 58 60 1391 13744
subst 15877 15878 15856 15920 15922
mulS 6 1
law 15924
subst 15875 13742 15856 15923 15925
intro 15926
gen 15927
mp 15859 15873 15928
gen 15929
mp 63 15854 15930
intro 15931
* 51 198
= 15933 198
imp 56 15934
all 15935
* 51 0
= 15937 0
ind 56
mul0 51
law 15940
mp 15938 15939 15941
* 51 6
= 15943 1
+ 55 51
+ 348 51
= 15946 1
+ 55 0
s 15948
+ 348 0
s 15950
= 15951 1
s 55
= 349 198
refl 15953
law 15955
subst 15954 55 1 1391 15956
= 15951 198
add0 55
law 15959
refl 15949
law 15961
subst 15958 15948 55 15960 15962
subst 15952 15953 198 15957 15963
addS 55 0
law 15965
subst 15947 15949 198 15964 15966
mulS 51 1
law 15968
subst 15944 15945 198 15967 15969
intro 15970
gen 15971
mp 15936 15942 15972
mp 57 15932 15973
intro 15974
= 1057 1
+ 1646 1
+ 1313 5
= 15978 1
= 15978 13
refl 15977
law 15981
subst 15980 1646 0 1652 15982
subst 15979 2 1 15593 15983
mulS 1 0
law 15985
subst 15976 15977 1 15984 15986
gen 15987
mp 54 15975 15988
intro 15989
* 0 198
= 15991 0
imp 49 15992
all 15993
* 0 0
= 15995 0
ind 49
mul0 0
law 15998
mp 15996 15997 15999
* 0 6
= 16001 1
+ 48 0
+ 2078 0
= 16004 1
add0 48
law 16006
subst 16005 48 0 1391 16007
mulS 0 1
law 16009
subst 16002 16003 0 16008 16010
intro 16011
gen 16012
mp 15994 16000 16013
mp 50 15990 16014
intro 16015
= 118 25
imp 16017 12968
= 133 8
= 132 5
imp 16019 16020
all 16021
spec 40 17 1391
spec 16022 5 16023
spec 16018 1 16024
= 140 1
= 14885 1
spec 14 5 10706
subst 16027 13 8 16028 1391
subst 16026 42 8 16029 14921
mp 36 16025 16030
intro 16031
gen 16032
gen 16033
gen 16034
mp 47 16016 16035
intro 16036
+ 17 198
= 16038 14823
imp 16039 37
imp 38 16040
all 16041
= 2559 10710
imp 16043 109
ind 38
subst 15573 10710 1 10714 1391
subst 2046 2559 1 16046 14842
intro 16047
mp 16044 16045 16048
= 14880 9
inj 25 8
law 16051
+ 117 6
= 16053 1
subst 16054 14823 9 15812 1391
= 1 16053
addS 17 1
law 16057
refl 16038
law 16059
subst 16056 16038 14880 16058 16060
subst 14883 16038 9 16055 16061
mp 16050 16052 16062
mp 36 1391 16063
intro 16064
intro 16065
gen 16066
mp 16042 16049 16067
gen 16068
gen 16069
mp 41 16037 16070
intro 16071
+ 117 18
= 16073 1
+ 15689 5
= 16075 1
+ 8145 1
+ 17 117
+ 16078 1
= 16079 8860
spec 8093 17 8094
spec 16080 1 16081
= 16075 13
spec 4200 5 4201
refl 19
law 16085
subst 16083 18 8145 16084 16086
subst 16076 16077 31 16082 16087
= 1 16075
+ 15689 1
= 16090 8859
spec 4254 5 4255
spec 16091 1 16092
subst 16089 19 20 16093 16086
subst 16074 19 31 16088 16094
gen 16095
gen 16096
gen 16097
mp 35 16072 16098
intro 16099
+ 17 13
+ 140 17
= 1 16102
spec 4254 1 4255
spec 8092 5 16104
refl 26
law 16106
subst 16103 26 16101 16105 16107
= 16073 118
refl 20
law 16110
subst 16109 8 13 8384 16111
subst 16074 16101 26 16108 16112
subst 16076 20 26 16113 16093
gen 16114
gen 16115
gen 16116
mp 30 16100 16117
intro 16118
+ 18 198
+ 17 14823
= 16120 16121
imp 21 16122
all 16123
+ 8 0
+ 5 10710
= 16125 16126
ind 21
+ 18 0
= 16129 1
= 18 25
= 1 2559
refl 10710
law 16133
subst 16132 10710 1 10714 16134
refl 8
law 16136
subst 16131 1 10710 16135 16137
add0 8
law 16139
subst 16130 8 16126 16138 16140
mp 16127 16128 16141
+ 15689 6
= 16143 1
s 19
s 16075
= 16146 1
s 20
s 16073
= 16149 1
+ 17 9
+ 117 15763
= 16152 118
= 1 14837
subst 16154 14823 9 15812 14853
refl 16151
law 16156
subst 16153 9 14823 16155 16157
= 1 16152
addS 17 8
law 16160
subst 16159 16151 16148 16161 16157
subst 16150 16151 16121 16158 16162
= 16146 198
refl 16145
law 16165
subst 16164 19 20 1391 16166
subst 16147 16148 16121 16163 16167
addS 18 1
law 16169
subst 16144 16145 16121 16168 16170
intro 16171
gen 16172
mp 16124 16142 16173
gen 16174
gen 16175
mp 24 16119 16176
intro 16177
= 14823 10673
imp 14 16179
all 16180
= 10710 2
ind 14
+ 0 5
= 1 16184
refl 2
law 16186
subst 16185 2 1 15593 16187
subst 15571 1 2 16188 10714
mp 16182 16183 16189
= 15763 1
s 13
= 1 10676
spec 11 1 1391
spec 10 5 16194
subst 16193 10673 16192 16195 10726
= 15763 198
refl 9
law 16198
subst 16197 8 13 1391 16199
subst 16191 16192 10673 16196 16200
subst 14838 9 10673 16201 15812
intro 16202
gen 16203
mp 16181 16190 16204
gen 16205
mp 16 16178 16206
intro 16207
+ 6 198
s 14823
= 16209 16210
imp 10 16211
all 16212
+ 198 0
= 16214 10711
ind 10
+ 6 0
= 16217 1
subst 14776 1 10710 16135 14799
add0 198
law 16220
subst 16218 198 10711 16219 16221
mp 16215 16216 16222
+ 173 6
= 16224 1
s 7
s 10679
= 16227 1
s 9
s 15763
= 16230 198
refl 16229
law 16232
subst 16231 9 14823 16155 16233
= 16227 198
refl 16226
law 16236
subst 16235 7 9 1391 16237
subst 16228 16229 16210 16234 16238
addS 6 1
law 16240
subst 16225 16226 16210 16239 16241
intro 16242
gen 16243
mp 16213 16223 16244
gen 16245
mp 12 16208 16246
intro 16247
+ 0 198
= 16249 198
imp 3 16250
all 16251
+ 0 0
= 16253 0
ind 3
add0 0
law 16256
mp 16254 16255 16257
+ 0 6
= 16259 1
s 2
s 16184
= 16262 198
refl 16261
law 16264
subst 16263 2 1 1391 16265
addS 0 1
law 16267
subst 16260 16261 198 16266 16268
intro 16269
gen 16270
mp 16252 16258 16271
mp 4 16248 16272"
run_cmd FMultMeta.Checked.install ``target ``certificate `FMultReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ FMultKernel.Derives .pa [] target :=
  (FMultKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : FMultKernel.Env) : FMultKernel.Holds ρ target :=
  FMultKernel.accept_sound verified ρ
theorem paConsistent : ¬ FMultKernel.Derives .pa [] .bot := FMultKernel.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n2)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n0 = (Nat.succ 0)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → False)) → False)) → ((((((n0 = (Nat.succ 0)) → False) → (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n2)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ n1)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → False))))))) → False)) → False) :=
  FMultKernel.export_negative verified FMultKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n2))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, ((n3 * n4) = n1)) → False)))) → (((n0 = (Nat.succ 0)) → False) ∧ (∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)))) ∧ ((((n0 = (Nat.succ 0)) → False) ∧ (∃ n2 : Nat, (((Nat.succ 0) + n2) = n1))) → (∃ n2 : Nat, (∃ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n2))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)))))))) ∧ ((∃ n4 : Nat, ((n3 * n4) = n1)) → False)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = (Nat.succ 0)) → False) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ n1))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) + n2)))))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → False)))))))) :=
  FMultKernel.export_correct verified FMultKernel.emptyEnv em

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
end FMultReplay
