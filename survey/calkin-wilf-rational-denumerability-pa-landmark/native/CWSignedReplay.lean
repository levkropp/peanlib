-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact CWSignedReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace CWSignedKernel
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

end CWSignedKernel



namespace CWSignedKernel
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

end CWSignedKernel



namespace CWSignedKernel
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

end CWSignedKernel



namespace CWSignedKernel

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

end CWSignedKernel



namespace CWSignedKernel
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

end CWSignedKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace CWSignedKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``CWSignedKernel.Term.var
  | "z" => some ``CWSignedKernel.Term.zero
  | "s" => some ``CWSignedKernel.Term.succ
  | "+" => some ``CWSignedKernel.Term.add
  | "*" => some ``CWSignedKernel.Term.mul
  | "bot" => some ``CWSignedKernel.Form.bot
  | "=" => some ``CWSignedKernel.Form.eq
  | "in" => some ``CWSignedKernel.Form.mem
  | "imp" => some ``CWSignedKernel.Form.imp
  | "all" => some ``CWSignedKernel.Form.allN
  | "allS" => some ``CWSignedKernel.Form.allS
  | "refl" => some ``CWSignedKernel.Law.refl
  | "inj" => some ``CWSignedKernel.Law.injective
  | "nz" => some ``CWSignedKernel.Law.nonzero
  | "add0" => some ``CWSignedKernel.Law.addZero
  | "addS" => some ``CWSignedKernel.Law.addSucc
  | "mul0" => some ``CWSignedKernel.Law.mulZero
  | "mulS" => some ``CWSignedKernel.Law.mulSucc
  | "?" => some ``CWSignedKernel.Proof.hole
  | "hyp" => some ``CWSignedKernel.Proof.hyp
  | "law" => some ``CWSignedKernel.Proof.law
  | "intro" => some ``CWSignedKernel.Proof.intro
  | "mp" => some ``CWSignedKernel.Proof.app
  | "dne" => some ``CWSignedKernel.Proof.dne
  | "gen" => some ``CWSignedKernel.Proof.genN
  | "genS" => some ``CWSignedKernel.Proof.genS
  | "spec" => some ``CWSignedKernel.Proof.specN
  | "specS" => some ``CWSignedKernel.Proof.specS
  | "subst" => some ``CWSignedKernel.Proof.subst
  | "ind" => some ``CWSignedKernel.Proof.ind
  | "comp" => some ``CWSignedKernel.Proof.comp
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

end CWSignedKernel.Export



namespace PeanisMeta.Direct
open CWSignedKernel Lean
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
  | term (t : CWSignedKernel.Term)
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

def termM : CWSignedKernel.Term → M Expr
  | .var n => do aM ``CWSignedKernel.Term.var #[← natM n]
  | .zero => cM ``CWSignedKernel.Term.zero
  | .succ x => do aM ``CWSignedKernel.Term.succ #[← termM x]
  | .add x y => do aM ``CWSignedKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``CWSignedKernel.Term.mul #[← termM x,← termM y]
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

open CWSignedKernel Lean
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
  exact @decide_eq_true _ (CWSignedKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : CWSignedKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : CWSignedKernel.Term) (e d : Proof)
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
open CWSignedKernel Lean Direct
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



namespace CWSignedReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : CWSignedKernel.Form :=
  peanis_table% "z
= 0 0
bot
imp 1 2
imp 1 3
imp 4 2
imp 5 2
imp 1 6
imp 7 2
imp 8 2
s 0
= 0 10
s 10
* 12 0
+ 13 10
= 0 14
imp 15 2
imp 11 16
imp 17 2
imp 18 2
= 0 12
+ 13 12
= 0 21
imp 22 2
imp 20 23
imp 24 2
imp 19 25
imp 9 26
v n0
* 12 28
+ 29 10
= 30 0
= 10 0
= 28 0
imp 33 2
imp 32 34
imp 35 2
imp 36 2
imp 31 37
imp 38 2
imp 39 2
= 10 10
= 30 30
imp 42 2
imp 41 43
imp 44 2
imp 45 2
= 10 12
+ 29 12
= 30 48
imp 49 2
imp 47 50
imp 51 2
imp 46 52
imp 40 53
all 54
= 48 0
= 12 0
imp 57 34
imp 58 2
imp 59 2
imp 56 60
imp 61 2
imp 62 2
= 12 10
= 48 30
imp 65 2
imp 64 66
imp 67 2
imp 68 2
= 12 12
= 48 48
imp 71 2
imp 70 72
imp 73 2
imp 69 74
imp 63 75
all 76
v n2
= 78 0
v n1
= 80 0
imp 81 34
imp 82 2
imp 83 2
imp 79 84
imp 85 2
imp 86 2
= 80 10
= 78 30
imp 89 2
imp 88 90
imp 91 2
imp 92 2
= 80 12
= 78 48
imp 95 2
imp 94 96
imp 97 2
imp 93 98
imp 87 99
imp 100 2
all 101
imp 102 2
imp 103 2
all 104
imp 105 2
all 106
v n4
= 108 0
v n3
= 110 0
imp 79 2
imp 111 112
imp 113 2
imp 114 2
imp 109 115
imp 116 2
imp 117 2
= 110 10
* 12 78
+ 120 10
= 108 121
imp 122 2
imp 119 123
imp 124 2
imp 125 2
= 110 12
+ 120 12
= 108 128
imp 129 2
imp 127 130
imp 131 2
imp 126 132
imp 118 133
imp 109 84
imp 135 2
imp 136 2
= 108 30
imp 138 2
imp 88 139
imp 140 2
imp 141 2
= 108 48
imp 143 2
imp 94 144
imp 145 2
imp 142 146
imp 137 147
= 110 80
= 78 28
imp 150 2
imp 149 151
imp 152 2
imp 148 153
imp 134 154
all 155
all 156
all 157
all 158
all 159
imp 111 84
imp 161 2
imp 162 2
= 110 30
imp 164 2
imp 88 165
imp 166 2
imp 167 2
= 110 48
imp 169 2
imp 94 170
imp 171 2
imp 168 172
imp 163 173
= 110 78
imp 100 175
imp 174 176
all 177
all 178
all 179
all 180
imp 181 2
imp 160 182
imp 183 2
imp 184 2
imp 107 185
imp 186 2
imp 187 2
imp 77 188
imp 189 2
imp 190 2
imp 55 191
imp 192 2
imp 193 2
imp 27 194
imp 195 2"
noncomputable def certificate : CWSignedKernel.Proof :=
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 5 1
= 25 5
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 1
= 102 17
imp 103 83
all 104
imp 105 83
= 102 5
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
v n4
+ 116 1
= 117 101
imp 118 83
all 119
imp 120 83
+ 116 17
+ 122 1
+ 101 5
= 123 124
imp 125 83
all 126
imp 127 83
imp 97 128
imp 121 129
all 130
all 131
all 132
all 133
* 116 17
+ 135 1
* 101 5
= 136 137
imp 138 83
all 139
imp 140 83
imp 97 141
imp 121 142
all 143
all 144
all 145
all 146
+ 124 1
= 148 18
imp 149 83
all 150
imp 151 83
imp 152 106
all 153
all 154
all 155
s 17
+ 157 1
= 158 6
imp 159 83
all 160
imp 161 83
imp 97 162
all 163
all 164
= 7 5
imp 166 83
all 167
imp 168 83
imp 169 83
all 170
= 158 5
imp 172 83
all 173
imp 174 83
imp 93 83
imp 175 176
all 177
all 178
= 1 0
imp 180 83
s 1
= 5 182
imp 183 83
all 184
imp 185 83
imp 181 186
all 187
imp 97 83
= 8 17
imp 190 83
all 191
imp 192 83
imp 189 193
all 194
all 195
imp 176 175
imp 97 197
all 198
all 199
imp 193 93
imp 97 201
all 202
all 203
= 8 0
imp 205 180
all 206
all 207
* 17 182
* 5 182
= 209 210
imp 211 37
imp 106 212
all 213
all 214
all 215
all 212
all 217
all 218
= 0 0
imp 220 83
imp 220 221
imp 222 83
imp 223 83
imp 220 224
imp 225 83
imp 226 83
= 0 51
s 51
* 229 0
+ 230 51
= 0 231
imp 232 83
imp 228 233
imp 234 83
imp 235 83
= 0 229
+ 230 229
= 0 238
imp 239 83
imp 237 240
imp 241 83
imp 236 242
imp 227 243
* 229 1
+ 245 51
= 246 0
= 51 0
imp 248 181
imp 249 83
imp 250 83
imp 247 251
imp 252 83
imp 253 83
= 51 51
= 246 246
imp 256 83
imp 255 257
imp 258 83
imp 259 83
= 51 229
+ 245 229
= 246 262
imp 263 83
imp 261 264
imp 265 83
imp 260 266
imp 254 267
all 268
= 262 0
= 229 0
imp 271 181
imp 272 83
imp 273 83
imp 270 274
imp 275 83
imp 276 83
= 229 51
= 262 246
imp 279 83
imp 278 280
imp 281 83
imp 282 83
= 229 229
= 262 262
imp 285 83
imp 284 286
imp 287 83
imp 283 288
imp 277 289
all 290
+ 51 1
= 292 5
imp 293 83
all 294
imp 295 83
imp 296 186
all 297
= 292 6
imp 299 83
all 300
imp 301 83
all 302
s 101
= 7 304
imp 305 83
all 306
imp 307 83
* 304 1
+ 309 5
= 310 17
imp 311 83
all 312
imp 313 83
imp 314 83
imp 308 315
imp 316 83
imp 317 83
all 318
imp 319 83
all 320
all 321
= 7 101
imp 323 83
all 324
imp 325 83
+ 69 1
= 327 101
imp 328 83
imp 326 329
imp 330 83
imp 331 83
all 332
imp 333 83
imp 334 83
all 335
imp 336 83
imp 296 337
all 338
all 339
= 17 0
= 5 0
imp 341 342
= 292 101
imp 344 83
all 345
imp 346 83
= 7 116
imp 348 83
all 349
imp 350 83
* 101 17
+ 352 1
= 353 116
imp 354 83
imp 351 355
imp 356 83
imp 357 83
all 358
imp 359 83
imp 347 360
imp 361 83
imp 343 362
imp 363 83
imp 331 364
all 365
all 366
all 367
all 368
imp 342 180
= 292 17
imp 371 83
all 372
imp 373 83
imp 374 334
imp 375 83
imp 370 376
imp 377 83
imp 378 83
all 379
imp 380 83
all 381
all 382
= 1 101
imp 341 384
* 101 1
+ 386 5
= 387 116
imp 388 83
all 389
imp 390 83
imp 391 83
imp 326 392
imp 393 83
imp 347 394
imp 395 83
imp 385 396
imp 397 83
imp 331 398
all 399
all 400
all 401
all 402
= 1 17
imp 342 404
= 7 17
imp 406 83
all 407
imp 408 83
+ 70 5
= 410 101
imp 411 83
all 412
imp 413 83
imp 414 83
imp 409 415
imp 416 83
imp 374 417
imp 418 83
imp 405 419
imp 420 83
imp 421 83
all 422
imp 423 83
all 424
all 425
imp 162 97
all 427
all 428
= 1 5
imp 271 430
= 292 229
imp 432 83
all 433
imp 434 83
= 7 229
imp 436 83
all 437
imp 438 83
+ 245 5
= 440 17
imp 441 83
all 442
imp 443 83
imp 444 83
imp 439 445
imp 446 83
imp 435 447
imp 448 83
imp 431 449
imp 450 83
= 1 51
imp 181 452
imp 451 453
all 454
all 455
imp 189 409
all 457
all 458
s 116
+ 460 1
v n5
s 462
= 461 463
imp 464 83
all 465
imp 466 83
* 460 5
+ 468 101
= 469 462
* 460 1
+ 471 17
= 472 462
imp 473 193
imp 470 474
imp 467 475
all 476
all 477
all 478
all 479
all 480
all 481
+ 304 1
= 483 462
imp 484 83
all 485
imp 486 83
* 116 101
+ 488 17
= 489 462
imp 490 83
imp 487 491
imp 492 83
= 7 462
imp 494 83
all 495
imp 496 83
* 116 5
+ 498 1
= 499 462
imp 500 83
imp 497 501
imp 502 83
= 101 5
= 17 1
imp 505 83
imp 504 506
imp 507 83
imp 503 508
imp 493 509
all 510
all 511
all 512
all 513
all 514
all 515
imp 398 331
imp 364 517
imp 347 518
all 519
all 520
all 521
all 522
imp 398 328
imp 364 524
all 525
all 526
all 527
all 528
imp 342 181
imp 530 83
imp 531 83
imp 341 532
imp 533 83
imp 534 83
= 5 51
= 17 246
imp 537 83
imp 536 538
imp 539 83
imp 540 83
= 5 229
= 17 262
imp 543 83
imp 542 544
imp 545 83
imp 541 546
imp 535 547
imp 548 83
all 549
imp 550 83
imp 551 83
all 552
imp 553 83
all 554
* 229 5
+ 556 51
= 245 557
imp 558 83
all 559
all 560
imp 560 83
imp 562 83
all 563
= 116 0
= 101 0
imp 341 83
imp 566 567
imp 568 83
imp 569 83
imp 565 570
imp 571 83
imp 572 83
= 101 51
* 229 17
+ 575 51
= 116 576
imp 577 83
imp 574 578
imp 579 83
imp 580 83
= 101 229
+ 575 229
= 116 583
imp 584 83
imp 582 585
imp 586 83
imp 581 587
imp 573 588
imp 565 532
imp 590 83
imp 591 83
= 116 246
imp 593 83
imp 536 594
imp 595 83
imp 596 83
= 116 262
imp 598 83
imp 542 599
imp 600 83
imp 597 601
imp 592 602
imp 603 508
imp 589 604
all 605
all 606
all 607
all 608
all 609
imp 566 532
imp 611 83
imp 612 83
= 101 246
imp 614 83
imp 536 615
imp 616 83
imp 617 83
= 101 262
imp 619 83
imp 542 620
imp 621 83
imp 618 622
imp 613 623
= 101 17
imp 548 625
imp 624 626
all 627
all 628
all 629
all 630
imp 631 83
imp 610 632
imp 633 83
imp 634 83
imp 555 635
imp 636 83
imp 637 83
imp 291 638
imp 639 83
imp 640 83
imp 269 641
imp 642 83
hyp
mp 244 644 644
mp 269 644 644
mp 291 644 644
mp 555 644 644
mp 610 644 644
mp 631 649 644
intro 650
mp 634 648 651
intro 652
mp 637 647 653
intro 654
mp 640 646 655
intro 656
mp 643 645 657
intro 658
intro 659
= 116 1
refl 17
law 662
subst 384 17 262 644 663
subst 661 262 17 664 644
intro 665
mp 543 644 644
intro 667
intro 668
mp 545 644 669
intro 670
dne 671
mp 543 666 672
intro 673
mp 542 644 644
intro 675
intro 676
mp 545 644 677
intro 678
dne 679
mp 542 674 680
intro 681
mp 541 644 644
mp 546 682 683
mp 625 644 684
intro 685
+ 229 1
= 687 229
imp 688 83
all 689
imp 690 83
= 687 5
imp 692 83
all 693
imp 694 83
= 51 1
imp 696 83
imp 695 697
spec 178 51 644
spec 698 229 699
spec 86 229 644
mp 691 700 701
= 1 229
refl 229
law 704
subst 703 229 51 644 705
mp 261 702 706
intro 707
= 229 1
refl 5
law 710
subst 404 5 229 644 711
subst 709 5 51 644 712
mp 278 708 713
intro 714
dne 715
intro 716
mp 537 644 644
intro 718
intro 719
mp 539 644 720
intro 721
dne 722
mp 537 717 723
intro 724
mp 536 644 644
intro 726
intro 727
mp 539 644 728
intro 729
dne 730
mp 536 725 731
intro 732
mp 540 733 644
mp 625 644 734
intro 735
mp 541 686 736
intro 737
dne 738
intro 739
mp 535 644 644
mp 547 740 741
mp 625 644 742
intro 743
= 0 1
imp 745 83
imp 296 746
spec 178 0 644
spec 747 229 748
spec 302 51 644
mp 435 749 750
subst 404 5 0 644 711
subst 745 5 229 644 752
mp 237 751 753
intro 754
dne 755
intro 756
mp 180 644 644
intro 758
intro 759
mp 530 644 760
intro 761
dne 762
mp 180 757 763
intro 764
mp 342 644 644
intro 766
intro 767
mp 530 644 768
intro 769
dne 770
mp 342 765 771
intro 772
mp 531 644 644
intro 774
intro 775
mp 533 644 776
intro 777
dne 778
mp 531 773 779
intro 780
mp 341 644 644
intro 782
intro 783
mp 533 644 784
intro 785
dne 786
mp 341 781 787
intro 788
mp 534 789 644
mp 625 644 790
intro 791
mp 535 744 792
intro 793
dne 794
intro 795
mp 619 644 644
intro 797
intro 798
mp 621 644 799
intro 800
dne 801
mp 619 796 802
intro 803
mp 621 644 677
intro 805
dne 806
mp 542 804 807
intro 808
mp 618 644 644
mp 622 809 810
mp 625 644 811
intro 812
subst 404 5 51 644 711
subst 696 5 229 644 814
mp 261 702 815
intro 816
dne 817
intro 818
mp 543 819 672
intro 820
mp 542 821 680
intro 822
mp 546 823 683
mp 625 644 824
intro 825
subst 384 17 246 644 663
subst 661 246 17 827 644
intro 828
mp 537 829 723
intro 830
mp 536 831 731
intro 832
mp 540 833 644
mp 625 644 834
intro 835
mp 541 826 836
intro 837
dne 838
intro 839
mp 547 840 741
mp 625 644 841
intro 842
= 292 51
imp 844 83
all 845
imp 846 83
spec 747 51 748
spec 86 51 644
mp 847 848 849
refl 51
law 851
subst 452 51 0 644 852
mp 228 850 853
intro 854
subst 696 5 0 644 814
mp 248 855 856
intro 857
dne 858
intro 859
mp 180 860 763
intro 861
mp 342 862 771
intro 863
mp 531 864 779
intro 865
mp 341 866 787
intro 867
mp 534 868 644
mp 625 644 869
intro 870
mp 535 843 871
intro 872
dne 873
intro 874
mp 614 644 644
intro 876
intro 877
mp 616 644 878
intro 879
dne 880
mp 614 875 881
intro 882
mp 616 644 728
intro 884
dne 885
mp 536 883 886
intro 887
mp 617 888 644
mp 625 644 889
intro 890
mp 618 813 891
intro 892
dne 893
intro 894
mp 613 644 644
mp 623 895 896
mp 625 644 897
intro 898
mp 543 757 672
intro 900
mp 542 901 680
intro 902
mp 546 903 683
mp 625 644 904
intro 905
subst 745 5 51 644 752
mp 228 850 907
intro 908
dne 909
intro 910
mp 537 911 723
intro 912
mp 536 913 731
intro 914
mp 540 915 644
mp 625 644 916
intro 917
mp 541 906 918
intro 919
dne 920
intro 921
mp 547 922 741
mp 625 644 923
intro 924
subst 384 17 0 644 663
subst 661 0 17 926 644
intro 927
mp 180 928 763
intro 929
mp 342 930 771
intro 931
mp 531 932 779
intro 933
mp 341 934 787
intro 935
mp 534 936 644
mp 625 644 937
intro 938
mp 535 925 939
intro 940
dne 941
intro 942
mp 180 943 763
intro 944
mp 342 945 771
intro 946
mp 611 644 776
intro 948
dne 949
mp 531 947 950
intro 951
mp 566 644 644
intro 953
intro 954
mp 611 644 955
intro 956
dne 957
mp 566 952 958
intro 959
mp 612 960 644
mp 625 644 961
intro 962
mp 613 899 963
intro 964
dne 965
intro 966
intro 967
gen 968
gen 969
gen 970
gen 971
mp 631 660 972
intro 973
subst 661 229 5 712 644
mp 504 644 975
= 229 182
imp 977 83
all 978
imp 271 83
spec 187 229 644
subst 703 229 0 644 705
mp 237 751 982
intro 983
mp 980 981 984
* 101 182
= 986 210
* 116 182
= 988 209
= 116 17
imp 989 990
* 462 182
= 992 210
= 462 5
imp 993 994
all 995
spec 218 101 644
spec 996 5 997
spec 991 1 998
* 116 1
= 1000 70
* 116 229
= 1002 1
* 229 101
* 5 229
* 229 116
= 1006 1
= 575 1
+ 5 5
* 17 229
= 1 1010
= 1010 1
+ 51 51
* 5 1013
* 17 1013
= 1015 1
* 5 51
+ 1017 1017
* 17 51
+ 1019 1019
= 1020 1
+ 5 1017
+ 17 1019
= 1023 25
spec 53 5 644
refl 1022
law 1026
subst 1024 1017 5 1025 1027
+ 1 1019
= 1020 1029
refl 1018
law 1031
subst 1030 1017 5 1025 1032
subst 1021 1022 1009 1028 1033
* 17 292
+ 1019 70
= 1035 1036
* 101 8
+ 137 386
= 1038 1039
all 1040
spec 74 5 644
spec 1041 51 1042
spec 1037 51 1043
subst 1016 1018 1009 1034 1044
= 1010 70
= 1 1013
= 1013 1
+ 51 0
s 1049
= 1050 182
add0 51
law 1052
refl 1050
law 1054
subst 1051 1049 51 1053 1055
addS 51 0
law 1057
subst 1048 1050 229 1056 1058
refl 1013
law 1060
subst 1047 1013 229 1059 1061
refl 1005
law 1063
subst 1046 229 1013 1062 1064
subst 1012 1014 1009 1045 1065
subst 1011 1005 1009 1066 1064
* 1013 5
* 1013 17
= 1069 1
* 51 5
+ 1071 1071
* 51 17
+ 1073 1073
= 1074 1
+ 5 1071
+ 17 1073
= 1077 25
spec 56 5 644
refl 1076
law 1080
subst 1078 1071 5 1079 1081
+ 1 1073
= 1074 1083
refl 1072
law 1085
subst 1084 1071 5 1079 1086
subst 1075 1076 1009 1082 1087
* 1013 1
+ 55 55
= 1089 1090
+ 51 5
* 1092 1
+ 55 59
= 1093 1094
all 1095
spec 80 51 644
spec 1096 51 1097
spec 1091 5 1098
subst 1070 1072 1009 1088 1099
* 1 17
= 575 1101
refl 556
law 1103
subst 1102 229 1013 1062 1104
subst 1008 1068 1009 1100 1105
subst 1008 1009 1005 1067 1106
+ 229 1004
+ 229 556
= 1108 1109
+ 1 1006
+ 1 575
= 1111 1112
= 1006 575
imp 1113 1114
* 229 462
+ 1 1116
= 1117 13
= 1116 5
imp 1118 1119
all 1120
spec 46 1004 644
spec 1121 556 1122
spec 1115 229 1123
+ 229 1006
= 1125 1
+ 1004 229
+ 1006 229
= 1128 1
v n6
= 1130 1
+ 556 229
= 583 1
+ 51 1009
+ 51 1134
+ 229 575
= 1 1136
= 1136 1
+ 1013 1009
+ 1013 1
+ 51 292
= 1140 1141
+ 1092 1
+ 51 8
= 1143 1144
all 1145
spec 23 51 644
spec 1146 51 1147
spec 1142 1009 1148
+ 1013 556
+ 1013 575
= 1151 1140
refl 1150
law 1153
subst 1152 556 1009 1106 1154
= 1136 1112
refl 1109
law 1157
subst 1156 229 1013 1062 1158
subst 1138 1150 1139 1155 1159
subst 1138 1139 1135 1149 1160
subst 1137 1109 1135 1161 1158
+ 1009 1013
+ 17 17
+ 1164 1013
= 1165 1
+ 51 1092
+ 5 1167
+ 51 17
+ 51 1169
+ 17 1170
= 1171 1
+ 5 1092
+ 51 1173
+ 17 1169
+ 51 1175
= 1176 292
+ 17 292
+ 51 25
= 1178 1179
+ 101 8
+ 5 102
= 1181 1182
all 1183
spec 34 5 644
spec 1184 51 1185
spec 1180 5 1186
refl 1174
law 1188
subst 1177 1173 1134 1187 1189
spec 1180 1092 1186
subst 1172 1174 1135 1190 1191
+ 5 1013
+ 5 1193
+ 17 1013
+ 17 1195
= 1196 25
= 1195 1
+ 5 51
+ 51 1199
+ 17 51
+ 51 1201
= 1202 292
= 25 42
spec 15 5 644
spec 1204 51 1205
refl 1200
law 1207
subst 1203 1199 1092 1206 1208
spec 1180 51 1186
subst 1198 1200 1167 1209 1210
refl 1194
law 1212
subst 1197 1193 1167 1211 1213
+ 1164 1
+ 17 25
= 1215 1216
= 148 1181
all 1218
spec 23 5 644
spec 1219 5 1220
spec 1217 1013 1221
subst 1166 1194 1168 1214 1222
subst 1166 1168 1135 1192 1223
+ 1009 229
+ 1164 229
= 1226 1215
refl 1225
law 1228
subst 1227 229 1013 1062 1229
+ 1 229
= 583 1231
refl 1132
law 1233
subst 1232 556 1009 1106 1234
subst 1133 1225 1163 1230 1235
subst 1133 1163 1135 1224 1236
subst 1133 1135 1109 1162 1237
subst 1131 1132 1109 1238 644
= 1 1130
refl 462
law 1241
subst 1240 462 1127 644 1242
subst 1129 462 1109 1239 1243
+ 101 101
+ 51 1245
+ 51 1246
= 1 1128
+ 1245 1013
+ 116 116
+ 1250 1013
= 1251 1
+ 51 101
+ 51 1253
+ 101 1254
+ 51 116
+ 51 1256
+ 116 1257
= 1258 1
+ 101 1253
+ 51 1260
+ 116 1256
+ 51 1262
= 1263 292
+ 116 292
+ 51 117
= 1265 1266
+ 462 8
+ 462 1
+ 5 1269
= 1268 1270
all 1271
spec 34 101 644
spec 1272 51 1273
spec 1267 101 1274
refl 1261
law 1276
subst 1264 1260 1246 1275 1277
spec 1267 1253 1274
subst 1259 1261 1247 1278 1279
+ 101 1013
+ 101 1281
+ 116 1013
+ 116 1283
= 1284 117
= 1283 1
+ 101 51
+ 51 1287
+ 116 51
+ 51 1289
= 1290 292
+ 1 116
= 117 1292
spec 15 101 644
spec 1293 51 1294
refl 1288
law 1296
subst 1291 1287 1253 1295 1297
spec 1267 51 1274
subst 1286 1288 1254 1298 1299
refl 1282
law 1301
subst 1285 1281 1254 1300 1302
+ 1250 1
+ 116 117
= 1304 1305
+ 462 5
+ 1307 1
= 1308 1268
all 1309
spec 23 101 644
spec 1310 101 1311
spec 1306 1013 1312
subst 1252 1282 1255 1303 1313
subst 1252 1255 1247 1280 1314
+ 1245 229
+ 1250 229
= 1317 1304
refl 1316
law 1319
subst 1318 229 1013 1062 1320
= 1128 1231
* 1013 101
* 1013 116
= 1324 1
* 51 101
+ 1326 1326
* 51 116
+ 1328 1328
= 1329 1
+ 101 1326
+ 116 1328
= 1332 117
spec 56 101 644
refl 1331
law 1335
subst 1333 1326 101 1334 1336
+ 1 1328
= 1329 1338
refl 1327
law 1340
subst 1339 1326 101 1334 1341
subst 1330 1331 1245 1337 1342
spec 1091 101 1098
subst 1325 1327 1245 1343 1344
* 1 116
= 1006 1346
refl 1004
law 1348
subst 1347 229 1013 1062 1349
subst 1007 1323 1245 1345 1350
refl 1127
law 1352
subst 1322 1004 1245 1351 1353
subst 1129 1316 1249 1321 1354
subst 1129 1249 1247 1315 1355
subst 1248 1127 1247 1356 1353
+ 1013 1245
spec 1142 1245 1148
+ 1013 1004
+ 1013 1006
= 1361 1140
refl 1360
law 1363
subst 1362 1004 1245 1351 1364
= 1125 1111
refl 1108
law 1367
subst 1366 229 1013 1062 1368
subst 1126 1360 1358 1365 1369
subst 1126 1358 1247 1359 1370
subst 1126 1247 1127 1357 1371
subst 1126 1127 1109 1244 1372
mp 1110 1124 1373
subst 1007 556 1005 1107 1374
= 1 1006
subst 1376 1004 1245 1351 1349
* 101 1013
* 116 1013
= 1379 1
* 101 51
+ 1381 1381
* 116 51
+ 1383 1383
= 1384 1
+ 101 1381
+ 116 1383
= 1387 117
spec 53 101 644
refl 1386
law 1390
subst 1388 1381 101 1389 1391
+ 1 1383
= 1384 1393
refl 1382
law 1395
subst 1394 1381 101 1389 1396
subst 1385 1386 1245 1392 1397
* 116 292
+ 1383 1000
= 1399 1400
* 462 8
* 462 5
* 462 1
+ 1403 1404
= 1402 1405
all 1406
spec 74 101 644
spec 1407 51 1408
spec 1401 51 1409
subst 1380 1382 1245 1398 1410
= 1002 1000
* 101 229
refl 1413
law 1414
subst 1412 229 1013 1062 1415
subst 1003 1378 1245 1411 1416
subst 1003 1245 1004 1377 1417
subst 1003 1004 1005 1375 1418
subst 1001 229 182 644 1419
mp 987 999 1420
mp 504 644 1421
intro 1422
gen 1423
mp 979 985 1424
intro 1425
dne 1426
mp 505 976 1427
intro 1428
intro 1429
mp 598 644 644
intro 1431
intro 1432
mp 600 644 1433
intro 1434
dne 1435
mp 598 1430 1436
intro 1437
mp 600 644 677
intro 1439
dne 1440
mp 542 1438 1441
intro 1442
mp 597 644 644
mp 601 1443 1444
mp 508 644 1445
intro 1446
spec 563 1 644
* 229 157
= 1449 246
spec 559 157 644
* 229 304
= 1452 1
= 1127 1
= 1 462
refl 116
law 1456
subst 1455 116 583 644 1457
subst 1454 116 246 644 1458
+ 51 1164
+ 51 1460
= 1 1127
= 1249 1
= 1255 1
= 1261 292
+ 101 292
+ 51 102
= 1466 1467
+ 116 8
+ 5 117
= 1469 1470
all 1471
spec 34 17 644
spec 1472 51 1473
spec 1468 17 1474
refl 1176
law 1476
subst 1465 1175 1460 1475 1477
spec 1468 1169 1474
subst 1464 1176 1461 1478 1479
= 1282 102
= 1281 1
= 1288 292
+ 1 101
= 102 1484
spec 15 17 644
spec 1485 51 1486
refl 1202
law 1488
subst 1483 1201 1169 1487 1489
spec 1468 51 1474
subst 1482 1202 1170 1490 1491
refl 1196
law 1493
subst 1481 1195 1170 1492 1494
+ 1245 1
+ 101 102
= 1496 1497
+ 116 5
+ 1499 1
= 1500 1469
all 1501
spec 23 17 644
spec 1502 17 1503
spec 1498 1013 1504
subst 1463 1196 1171 1495 1505
subst 1463 1171 1461 1480 1506
= 1316 1496
refl 1226
law 1509
subst 1508 229 1013 1062 1510
= 1127 1231
= 1004 1
= 1323 1
= 1327 1
= 1331 102
spec 56 17 644
refl 1077
law 1518
subst 1516 1073 17 1517 1519
+ 1 1326
= 1327 1521
refl 1074
law 1523
subst 1522 1073 17 1517 1524
subst 1515 1077 1164 1520 1525
spec 1091 17 1098
subst 1514 1074 1164 1526 1527
* 1 101
= 1004 1529
refl 575
law 1531
subst 1530 229 1013 1062 1532
subst 1513 1069 1164 1528 1533
refl 583
law 1535
subst 1512 575 1164 1534 1536
subst 1454 1226 1165 1511 1537
subst 1454 1165 1461 1507 1538
subst 1462 583 1461 1539 1536
* 1013 1169
* 1013 1253
= 1542 1
+ 1169 1169
+ 1253 1253
= 1545 1
+ 1253 1
= 1547 1467
spec 1146 17 1147
spec 1548 1169 1549
subst 1546 1176 1461 1478 1550
* 51 1169
+ 1552 1552
* 51 1253
+ 1554 1554
= 1555 1
+ 1169 1552
+ 1253 1554
= 1558 1547
= 1554 1
* 51 51
+ 1561 1073
+ 1561 1326
= 1563 1
+ 51 1073
+ 51 1326
= 1566 292
refl 1565
law 1568
subst 1567 1073 17 1517 1569
= 1563 1521
spec 56 51 644
refl 1562
law 1573
subst 1571 1561 51 1572 1574
subst 1564 1565 1169 1570 1575
* 51 292
+ 1561 55
= 1577 1578
* 51 8
+ 1071 55
= 1580 1581
all 1582
spec 74 51 644
spec 1583 51 1584
spec 1579 17 1585
subst 1560 1562 1169 1576 1586
refl 1557
law 1588
subst 1559 1552 1169 1587 1589
+ 1 1554
= 1555 1591
refl 1553
law 1593
subst 1592 1552 1169 1587 1594
subst 1556 1557 1544 1590 1595
spec 1091 1169 1098
subst 1543 1553 1544 1596 1597
subst 1543 1544 1461 1551 1598
* 1013 157
* 1013 304
= 1601 1089
= 304 1
= 1 1287
= 1287 1
+ 17 0
s 1606
+ 101 0
s 1608
= 1609 182
add0 17
law 1611
refl 1607
law 1613
subst 1610 1606 17 1612 1614
addS 17 0
law 1616
subst 1605 1607 157 1615 1617
refl 1201
law 1619
subst 1604 1201 157 1618 1620
subst 1603 1201 1169 1487 1621
refl 1600
law 1623
subst 1602 157 1169 1622 1624
* 1 304
= 1452 1626
refl 1449
law 1628
subst 1627 229 1013 1062 1629
subst 1453 1600 1541 1625 1630
subst 1453 1541 1461 1599 1631
subst 1453 1461 583 1540 1632
subst 1453 583 246 1459 1633
mp 1450 1451 1634
intro 1635
mp 562 1448 1636
intro 1637
dne 1638
intro 1639
mp 593 644 644
intro 1641
intro 1642
mp 595 644 1643
intro 1644
dne 1645
mp 593 1640 1646
intro 1647
mp 595 644 728
intro 1649
dne 1650
mp 536 1648 1651
intro 1652
mp 596 1653 644
mp 508 644 1654
intro 1655
mp 597 1447 1656
intro 1657
dne 1658
intro 1659
mp 592 644 644
mp 602 1660 1661
mp 508 644 1662
intro 1663
= 0 583
= 292 1127
imp 1666 83
all 1667
imp 1668 83
spec 747 583 748
imp 296 296
imp 847 1671
imp 97 296
imp 374 1673
all 1674
spec 114 51 644
spec 1675 51 1676
spec 1672 583 1677
imp 696 296
spec 99 51 644
spec 1679 51 1680
mp 255 1681 852
mp 847 1678 1682
s 1004
s 1684
+ 1685 1
= 1686 1127
imp 1687 83
all 1688
imp 1689 83
= 292 1685
imp 1691 83
all 1692
imp 1693 83
s 1006
s 1695
= 292 1696
imp 1697 83
all 1698
imp 1699 83
+ 1696 1
= 1701 5
imp 1702 83
all 1703
imp 1704 83
imp 1705 296
imp 1700 1706
s 575
s 1708
spec 1675 1709 1676
spec 1707 583 1710
spec 302 1708 644
mp 1694 1711 1712
= 1709 583
= 1685 1
imp 1715 1705
spec 99 1709 644
spec 1716 583 1717
+ 1460 51
+ 1246 51
= 1720 1
+ 1164 51
+ 51 1722
+ 1245 51
+ 51 1724
= 1725 292
= 1724 1
+ 17 1201
+ 101 1287
= 1729 102
refl 1728
law 1731
subst 1730 1201 1169 1487 1732
spec 1498 51 1504
subst 1727 1728 1175 1733 1734
subst 1727 1175 1460 1475 1735
refl 1723
law 1737
subst 1726 1722 1460 1736 1738
+ 1246 1
+ 51 1496
= 1740 1741
spec 1146 1164 1147
spec 1742 51 1743
subst 1721 1723 1461 1739 1744
s 1460
= 1 1720
+ 1460 0
s 1748
+ 1246 0
s 1750
= 1751 182
add0 1460
law 1753
refl 1749
law 1755
subst 1752 1748 1460 1754 1756
addS 1460 0
law 1758
subst 1721 1749 1746 1757 1759
refl 1719
law 1761
subst 1747 1719 1746 1760 1762
= 1685 182
= 1684 1
s 1164
= 1 1724
+ 1164 0
s 1768
+ 1245 0
s 1770
= 1771 182
add0 1164
law 1773
refl 1769
law 1775
subst 1772 1768 1164 1774 1776
addS 1164 0
law 1778
subst 1727 1769 1766 1777 1779
refl 1722
law 1781
subst 1767 1722 1766 1780 1782
= 1684 182
refl 1708
law 1785
subst 1784 575 1164 1534 1786
subst 1765 1766 1722 1783 1787
subst 1765 1722 1460 1736 1788
refl 1709
law 1790
subst 1764 1708 1460 1789 1791
subst 1715 1746 1719 1763 1792
subst 1715 1719 1461 1745 1793
subst 1715 1461 583 1540 1794
mp 1714 1718 1795
mp 1690 1713 1796
mp 1669 1683 1797
mp 1669 1670 1798
subst 1455 116 0 644 1457
subst 745 116 583 644 1800
mp 1665 1799 1801
intro 1802
dne 1803
intro 1804
mp 180 1805 763
intro 1806
mp 342 1807 771
intro 1808
mp 590 644 776
intro 1810
dne 1811
mp 531 1809 1812
intro 1813
mp 565 644 644
intro 1815
intro 1816
mp 590 644 1817
intro 1818
dne 1819
mp 565 1814 1820
intro 1821
mp 591 1822 644
mp 508 644 1823
intro 1824
mp 592 1664 1825
intro 1826
dne 1827
intro 1828
mp 584 644 644
intro 1830
intro 1831
mp 586 644 1832
intro 1833
dne 1834
mp 584 1829 1835
intro 1836
mp 582 644 644
intro 1838
intro 1839
mp 586 644 1840
intro 1841
dne 1842
mp 582 1837 1843
intro 1844
mp 581 644 644
mp 587 1845 1846
mp 508 644 1847
intro 1848
+ 1004 51
= 245 1850
imp 1851 83
all 1852
imp 1853 83
spec 563 17 644
* 229 182
= 1856 576
spec 1852 182 644
* 229 6
= 1859 1
= 1132 1
subst 1455 116 262 644 1457
subst 1861 116 576 644 1862
+ 1 1
+ 51 1864
+ 51 1865
= 1 1132
+ 1864 1013
= 1163 1
+ 1 1141
= 1168 1
+ 1 292
+ 51 1872
= 1174 292
+ 5 292
= 1875 1144
spec 34 1 644
spec 33 51 1877
spec 1876 1 1878
refl 1873
law 1880
subst 1874 1872 1865 1879 1881
spec 1876 292 1878
subst 1871 1873 1866 1882 1883
+ 1 1013
+ 1 1885
= 1194 8
= 1193 1
+ 1 51
+ 51 1889
= 1200 292
spec 15 1 644
spec 14 51 1892
refl 1890
law 1894
subst 1891 1889 292 1893 1895
spec 1876 51 1878
subst 1888 1890 1141 1896 1897
refl 1886
law 1899
subst 1887 1885 1141 1898 1900
+ 1009 1
+ 5 8
= 1902 1903
spec 23 1 644
spec 22 1 1905
spec 1904 1013 1906
subst 1869 1886 1870 1901 1907
subst 1869 1870 1866 1884 1908
+ 1864 229
= 1225 1902
refl 1910
law 1912
subst 1911 229 1013 1062 1913
= 1132 1231
= 556 1
= 1068 1
= 1072 1
+ 1 55
= 1076 8
spec 56 1 644
refl 1919
law 1922
subst 1920 55 1 1921 1923
+ 1 1071
= 1072 1925
refl 1090
law 1927
subst 1926 55 1 1921 1928
subst 1918 1919 1864 1924 1929
spec 1091 1 1098
subst 1917 1090 1864 1930 1931
= 556 64
refl 245
law 1934
subst 1933 229 1013 1062 1935
subst 1916 1089 1864 1932 1936
refl 262
law 1938
subst 1915 245 1864 1937 1939
subst 1861 1910 1868 1914 1940
subst 1861 1868 1866 1909 1941
subst 1867 262 1866 1942 1939
* 1013 292
* 1013 1092
= 1945 1
+ 292 292
+ 1092 1092
= 1948 1
spec 1146 1 1147
spec 1145 292 1950
subst 1949 1873 1866 1882 1951
+ 1577 1577
* 51 1092
+ 1954 1954
= 1955 1
+ 292 1577
+ 1092 1954
= 1958 1143
= 1954 1
+ 1561 1071
= 1961 1
+ 51 55
+ 51 1071
= 1964 292
refl 1963
law 1966
subst 1965 55 1 1921 1967
= 1961 1925
refl 1578
law 1970
subst 1969 1561 51 1572 1971
subst 1962 1963 292 1968 1972
spec 1579 1 1585
subst 1960 1578 292 1973 1974
refl 1957
law 1976
subst 1959 1577 292 1975 1977
+ 1 1954
= 1955 1979
refl 1953
law 1981
subst 1980 1577 292 1975 1982
subst 1956 1957 1947 1978 1983
spec 1091 292 1098
subst 1946 1953 1947 1984 1985
subst 1946 1947 1866 1952 1986
* 1013 182
* 1013 6
= 1989 1089
= 6 1
= 1 1199
= 1199 1
+ 1 0
s 1994
+ 5 0
s 1996
= 1997 182
add0 1
law 1999
refl 1995
law 2001
subst 1998 1994 1 2000 2002
addS 1 0
law 2004
subst 1993 1995 182 2003 2005
refl 1889
law 2007
subst 1992 1889 182 2006 2008
subst 1991 1889 292 1893 2009
refl 1988
law 2011
subst 1990 182 292 2010 2012
* 1 6
= 1859 2014
refl 1856
law 2016
subst 2015 229 1013 1062 2017
subst 1860 1988 1944 2013 2018
subst 1860 1944 1866 1987 2019
subst 1860 1866 262 1943 2020
subst 1860 262 576 1863 2021
mp 1857 1858 2022
intro 2023
mp 1854 1855 2024
intro 2025
dne 2026
intro 2027
mp 598 2028 1436
intro 2029
mp 542 2030 1441
intro 2031
mp 601 2032 1444
mp 508 644 2033
intro 2034
subst 661 51 5 814 644
mp 504 644 2036
+ 51 1004
+ 51 556
= 2038 2039
spec 1115 51 1123
+ 51 1006
= 2042 1
+ 1006 51
= 2044 1
= 576 1
+ 51 575
= 1 2047
= 2047 292
refl 2039
law 2050
subst 2049 556 1009 1106 2051
subst 2048 2039 1134 2052 2051
+ 1009 51
= 1722 1
+ 5 1199
= 1728 25
refl 2056
law 2058
subst 2057 1199 1092 1206 2059
spec 1217 51 1221
subst 2055 2056 1173 2060 2061
subst 2055 1173 1134 1187 2062
= 576 1889
refl 557
law 2065
subst 2064 556 1009 1106 2066
subst 2046 2054 1134 2063 2067
subst 2046 1134 2039 2053 2068
subst 1131 557 2039 2069 644
subst 1240 462 1850 644 1242
subst 2045 462 2039 2070 2071
= 1 2044
+ 1250 51
= 2074 1
+ 116 1289
= 2076 117
refl 1729
law 2078
subst 2077 1287 1253 1295 2079
spec 1306 51 1312
subst 2075 1729 1260 2080 2081
subst 2075 1260 1246 1275 2082
= 2044 1889
refl 1850
law 2085
subst 2084 1004 1245 1351 2086
subst 2045 1724 1246 2083 2087
subst 2073 1850 1246 2088 2086
= 2042 292
refl 2038
law 2091
subst 2090 1004 1245 1351 2092
subst 2043 1246 1850 2089 2093
subst 2043 1850 2039 2072 2094
mp 2040 2041 2095
subst 1007 556 1005 1107 2096
subst 1003 1004 1005 2097 1418
subst 1001 229 182 644 2098
mp 987 999 2099
mp 504 644 2100
intro 2101
gen 2102
mp 979 985 2103
intro 2104
dne 2105
mp 505 2037 2106
intro 2107
intro 2108
mp 593 2109 1646
intro 2110
mp 536 2111 1651
intro 2112
mp 596 2113 644
mp 508 644 2114
intro 2115
mp 597 2035 2116
intro 2117
dne 2118
intro 2119
mp 602 2120 1661
mp 508 644 2121
intro 2122
= 0 576
= 292 1850
imp 2125 83
all 2126
imp 2127 83
spec 747 576 748
spec 1672 576 1677
mp 847 2130 1682
+ 1684 1
= 2132 1850
imp 2133 83
all 2134
imp 2135 83
= 292 1684
imp 2137 83
all 2138
imp 2139 83
= 292 1695
imp 2141 83
all 2142
imp 2143 83
+ 1695 1
= 2145 5
imp 2146 83
all 2147
imp 2148 83
imp 2149 296
imp 2144 2150
spec 1675 1708 1676
spec 2151 576 2152
spec 302 575 644
mp 2140 2153 2154
= 1708 576
imp 1765 2149
spec 99 1708 644
spec 2157 576 2158
= 1 1850
= 1850 1
= 1850 1889
refl 576
law 2163
subst 2162 575 1164 1534 2164
subst 2161 1722 1460 1736 2165
subst 2160 576 1460 2166 2164
subst 1765 1460 576 2167 1789
mp 2156 2159 2168
mp 2136 2155 2169
mp 2128 2131 2170
mp 2128 2129 2171
subst 745 116 576 644 1800
mp 2124 2172 2173
intro 2174
dne 2175
intro 2176
mp 180 2177 763
intro 2178
mp 342 2179 771
intro 2180
mp 531 2181 1812
intro 2182
mp 565 2183 1820
intro 2184
mp 591 2185 644
mp 508 644 2186
intro 2187
mp 592 2123 2188
intro 2189
dne 2190
intro 2191
mp 577 644 644
intro 2193
intro 2194
mp 579 644 2195
intro 2196
dne 2197
mp 577 2192 2198
intro 2199
mp 574 644 644
intro 2201
intro 2202
mp 579 644 2203
intro 2204
dne 2205
mp 574 2200 2206
intro 2207
mp 580 2208 644
mp 508 644 2209
intro 2210
mp 581 1849 2211
intro 2212
dne 2213
intro 2214
mp 573 644 644
mp 588 2215 2216
mp 508 644 2217
intro 2218
= 0 262
= 292 1132
imp 2221 83
all 2222
imp 2223 83
spec 747 262 748
spec 1672 262 1677
mp 847 2226 1682
s 556
s 2228
+ 2229 1
= 2230 1132
imp 2231 83
all 2232
imp 2233 83
= 292 2229
imp 2235 83
all 2236
imp 2237 83
= 292 1709
imp 2239 83
all 2240
imp 2241 83
+ 1709 1
= 2243 5
imp 2244 83
all 2245
imp 2246 83
imp 2247 296
imp 2242 2248
s 245
s 2250
spec 1675 2251 1676
spec 2249 262 2252
spec 302 2250 644
mp 2238 2253 2254
= 2251 262
= 2229 1
imp 2257 2247
spec 99 2251 644
spec 2258 262 2259
+ 1865 51
+ 1134 51
= 2262 1
+ 1864 51
+ 51 2264
+ 51 2054
= 2266 292
= 2054 1
+ 1 1889
= 2056 8
refl 2269
law 2271
subst 2270 1889 292 1893 2272
spec 1904 51 1906
subst 2268 2269 1872 2273 2274
subst 2268 1872 1865 1879 2275
refl 2265
law 2277
subst 2267 2264 1865 2276 2278
+ 1134 1
+ 51 1902
= 2280 2281
spec 1146 1864 1147
spec 2282 51 2283
subst 2263 2265 1866 2279 2284
s 1865
= 1 2262
+ 1865 0
s 2288
+ 1134 0
s 2290
= 2291 182
add0 1865
law 2293
refl 2289
law 2295
subst 2292 2288 1865 2294 2296
addS 1865 0
law 2298
subst 2263 2289 2286 2297 2299
refl 2261
law 2301
subst 2287 2261 2286 2300 2302
= 2229 182
= 2228 1
s 1864
= 1 2054
+ 1864 0
s 2308
+ 1009 0
s 2310
= 2311 182
add0 1864
law 2313
refl 2309
law 2315
subst 2312 2308 1864 2314 2316
addS 1864 0
law 2318
subst 2268 2309 2306 2317 2319
refl 2264
law 2321
subst 2307 2264 2306 2320 2322
= 2228 182
refl 2250
law 2325
subst 2324 245 1864 1937 2326
subst 2305 2306 2264 2323 2327
subst 2305 2264 1865 2276 2328
refl 2251
law 2330
subst 2304 2250 1865 2329 2331
subst 2257 2286 2261 2303 2332
subst 2257 2261 1866 2285 2333
subst 2257 1866 262 1943 2334
mp 2256 2260 2335
mp 2234 2255 2336
mp 2224 2227 2337
mp 2224 2225 2338
subst 745 116 262 644 1800
mp 2220 2339 2340
intro 2341
dne 2342
intro 2343
mp 598 2344 1436
intro 2345
mp 542 2346 1441
intro 2347
mp 601 2348 1444
mp 508 644 2349
intro 2350
= 0 246
= 292 557
imp 2353 83
all 2354
imp 2355 83
spec 747 246 748
spec 1672 246 1677
mp 847 2358 1682
+ 2228 1
= 2360 557
imp 2361 83
all 2362
imp 2363 83
= 292 2228
imp 2365 83
all 2366
imp 2367 83
= 292 1708
imp 2369 83
all 2370
imp 2371 83
+ 1708 1
= 2373 5
imp 2374 83
all 2375
imp 2376 83
imp 2377 296
imp 2372 2378
spec 1675 2250 1676
spec 2379 246 2380
spec 302 245 644
mp 2368 2381 2382
= 2250 246
imp 2305 2377
spec 99 2250 644
spec 2385 246 2386
= 1 557
= 557 1
= 557 1889
refl 246
law 2391
subst 2390 245 1864 1937 2392
subst 2389 2264 1865 2276 2393
subst 2388 246 1865 2394 2392
subst 2305 1865 246 2395 2329
mp 2384 2387 2396
mp 2364 2383 2397
mp 2356 2359 2398
mp 2356 2357 2399
subst 745 116 246 644 1800
mp 2352 2400 2401
intro 2402
dne 2403
intro 2404
mp 593 2405 1646
intro 2406
mp 536 2407 1651
intro 2408
mp 596 2409 644
mp 508 644 2410
intro 2411
mp 597 2351 2412
intro 2413
dne 2414
intro 2415
mp 602 2416 1661
mp 508 644 2417
intro 2418
subst 661 0 5 752 644
mp 504 644 2420
= 101 1
refl 1
law 2423
subst 430 1 0 644 2424
subst 2422 0 1 2425 644
mp 505 2421 2426
intro 2427
intro 2428
mp 180 2429 763
intro 2430
mp 342 2431 771
intro 2432
mp 531 2433 1812
intro 2434
mp 565 2435 1820
intro 2436
mp 591 2437 644
mp 508 644 2438
intro 2439
mp 592 2419 2440
intro 2441
dne 2442
intro 2443
mp 568 644 784
intro 2445
dne 2446
mp 341 2444 2447
intro 2448
mp 568 644 955
intro 2450
dne 2451
mp 566 2449 2452
intro 2453
mp 569 644 644
intro 2455
intro 2456
mp 571 644 2457
intro 2458
dne 2459
mp 569 2454 2460
intro 2461
mp 571 644 1817
intro 2463
dne 2464
mp 565 2462 2465
intro 2466
mp 572 2467 644
mp 508 644 2468
intro 2469
mp 573 2219 2470
intro 2471
dne 2472
intro 2473
intro 2474
gen 2475
gen 2476
gen 2477
gen 2478
gen 2479
mp 610 974 2480
intro 2481
gen 1448
mp 564 2482 2483
intro 2484
= 245 576
imp 2486 83
spec 560 5 644
spec 2487 1 2488
mp 558 2489 644
mp 83 644 2490
intro 2491
gen 2492
mp 560 644 2493
intro 2494
dne 2495
intro 2496
gen 2497
mp 564 2485 2498
intro 2499
imp 193 83
s 576
+ 2502 1
= 2503 576
imp 2504 83
all 2505
imp 2506 83
spec 170 557 644
+ 576 1
= 2509 576
imp 2510 83
all 2511
imp 2512 83
s 1850
+ 2514 1
= 2515 1850
imp 2516 83
all 2517
imp 2518 83
+ 1850 1
= 2520 5
imp 2521 83
all 2522
imp 2523 83
= 2515 5
imp 2525 83
all 2526
imp 2527 83
imp 2524 2528
imp 2519 2529
s 2044
+ 2531 1
= 2532 17
imp 2533 83
all 2534
imp 2535 83
= 2532 5
imp 2537 83
all 2538
imp 2539 83
imp 97 2540
imp 2536 2541
all 2542
s 557
spec 114 2544 644
spec 2543 557 2545
spec 2530 557 2546
+ 1449 1
= 2548 576
imp 2549 83
all 2550
imp 2551 83
= 2503 1449
imp 2553 83
all 2554
imp 2555 83
= 2515 1452
imp 2557 83
all 2558
imp 2559 83
+ 1452 1
= 2561 5
imp 2562 83
all 2563
imp 2564 83
imp 2565 2528
imp 2560 2566
spec 2543 1859 2545
spec 2567 557 2568
= 2544 1859
= 2502 1
imp 2571 2528
spec 99 2544 644
spec 2572 1859 2573
= 1 1449
= 1449 1
= 1541 1
= 1544 1
+ 1169 1
= 2579 1179
spec 1146 5 1147
spec 2580 1092 2581
subst 2578 1174 1135 1190 2582
= 1553 1
= 1557 2579
= 1552 1
= 1562 1
= 1565 292
refl 1964
law 2589
subst 2588 1071 5 1079 2590
= 1562 1083
refl 1961
law 2593
subst 2592 1561 51 1572 2594
subst 2587 1964 1092 2591 2595
spec 1579 5 1585
subst 2586 1961 1092 2596 2597
refl 1958
law 2599
subst 2585 1954 1092 2598 2600
+ 1 1552
= 1553 2602
refl 1955
law 2604
subst 2603 1954 1092 2598 2605
subst 2584 1958 1948 2601 2606
spec 1091 1092 1098
subst 2577 1955 1948 2607 2608
subst 2577 1948 1135 2583 2609
= 1600 1089
= 157 1
= 1 1201
= 1201 1
= 1607 182
add0 5
law 2616
refl 1997
law 2618
subst 2615 1996 5 2617 2619
addS 5 0
law 2621
subst 2614 1997 6 2620 2622
refl 1199
law 2624
subst 2613 1199 6 2623 2625
subst 2612 1199 1092 1206 2626
refl 1989
law 2628
subst 2611 6 1092 2627 2629
* 1 157
= 1449 2631
refl 1859
law 2633
subst 2632 229 1013 1062 2634
subst 2576 1989 1945 2630 2635
subst 2576 1945 1135 2610 2636
subst 2575 1859 1135 2637 2634
= 1719 1
= 1723 292
refl 2266
law 2641
subst 2640 2054 1134 2063 2642
+ 1460 1
+ 51 1215
= 2644 2645
spec 1146 1009 1147
spec 2646 51 2647
subst 2639 2266 1135 2643 2648
s 1134
= 1 1719
= 1749 182
add0 1134
law 2653
refl 2291
law 2655
subst 2652 2290 1134 2654 2656
addS 1134 0
law 2658
subst 2639 2291 2650 2657 2659
refl 2262
law 2661
subst 2651 2262 2650 2660 2662
= 2502 182
refl 2544
law 2665
subst 2664 557 1134 2068 2666
subst 2571 2650 2262 2663 2667
subst 2571 2262 1135 2649 2668
subst 2571 1135 1859 2638 2669
mp 2570 2574 2670
mp 2556 2569 2671
+ 556 1
= 2673 576
imp 2674 83
all 2675
imp 2676 83
= 2548 556
imp 2678 83
all 2679
imp 2680 83
= 2561 575
imp 2682 83
all 2683
imp 2684 83
+ 575 1
= 2686 5
imp 2687 83
all 2688
imp 2689 83
imp 2690 2565
imp 2685 2691
* 229 460
+ 2693 1
= 2694 17
imp 2695 83
all 2696
imp 2697 83
= 2694 5
imp 2699 83
all 2700
imp 2701 83
imp 97 2702
imp 2698 2703
all 2704
spec 114 1859 644
spec 2705 245 2706
spec 2692 557 2707
= 483 5
imp 2709 83
all 2710
imp 2711 83
= 2561 556
imp 2713 83
all 2714
imp 2715 83
imp 2712 2716
imp 691 2717
= 2686 556
imp 2719 83
all 2720
imp 2721 83
imp 97 2722
imp 691 2723
all 2724
= 687 101
imp 2726 83
all 2727
imp 2728 83
= 2686 137
imp 2730 83
all 2731
imp 2732 83
imp 97 2733
imp 2729 2734
all 2735
all 2736
spec 146 229 644
spec 2737 229 2738
spec 2725 6 2739
spec 2718 1 2740
mp 691 2741 701
spec 458 1 644
spec 457 5 2743
mp 2501 2744 644
mp 175 2742 2745
mp 2681 2708 2746
imp 1916 2690
spec 99 245 644
spec 2748 557 2749
mp 558 2750 644
mp 2677 2747 2751
mp 2552 2672 2752
mp 2507 2547 2753
spec 86 557 644
mp 2513 2754 2755
mp 2507 2508 2756
mp 83 644 2757
intro 2758
= 2373 575
imp 2760 83
all 2761
imp 2762 83
spec 170 556 644
= 2686 575
imp 2765 83
all 2766
imp 2767 83
= 2132 1004
imp 2769 83
all 2770
imp 2771 83
+ 1004 1
= 2773 5
imp 2774 83
all 2775
imp 2776 83
= 2132 5
imp 2778 83
all 2779
imp 2780 83
imp 2777 2781
imp 2772 2782
= 2145 17
imp 2784 83
all 2785
imp 2786 83
imp 97 2149
imp 2787 2788
all 2789
spec 114 2228 644
spec 2790 556 2791
spec 2783 556 2792
= 2673 575
imp 2794 83
all 2795
imp 2796 83
= 2373 556
imp 2798 83
all 2799
imp 2800 83
= 2132 575
imp 2802 83
all 2803
imp 2804 83
imp 2690 2781
imp 2805 2806
spec 2790 245 2791
spec 2807 556 2808
= 2228 245
= 1708 1
imp 2811 2781
spec 99 2228 644
spec 2812 245 2813
= 1 556
subst 2815 245 557 644 1935
= 1 576
subst 2817 557 1134 2068 2066
s 1009
= 1 1722
= 1769 182
add0 1009
law 2822
refl 2311
law 2824
subst 2821 2310 1009 2823 2825
addS 1009 0
law 2827
subst 2055 2311 2819 2826 2828
refl 2054
law 2830
subst 2820 2054 2819 2829 2831
= 1708 182
refl 2228
law 2834
subst 2833 556 1009 1106 2835
subst 2811 2819 2054 2832 2836
subst 2811 2054 1134 2063 2837
subst 2811 1134 557 2818 2838
subst 2811 557 245 2816 2839
mp 2810 2814 2840
mp 2801 2809 2841
spec 2725 1 2739
spec 2724 5 2843
mp 691 2844 701
mp 193 2845 644
mp 2797 2842 2846
mp 2763 2793 2847
spec 86 556 644
mp 2768 2848 2849
mp 2763 2764 2850
mp 83 644 2851
intro 2852
mp 2501 2759 2853
intro 2854
dne 2855
intro 2856
gen 2857
gen 2858
mp 561 2500 2859
intro 2860
spec 297 1 644
imp 746 296
imp 91 2863
spec 199 0 644
spec 2864 1 2865
spec 91 1 644
mp 91 2866 2867
refl 0
law 2869
subst 180 0 1 644 2870
mp 180 644 2871
intro 2872
mp 746 2868 2873
mp 296 2862 2874
imp 624 83
all 2876
imp 2877 83
imp 2878 83
all 2879
imp 2880 83
imp 271 180
= 2673 17
imp 2883 83
imp 439 2884
imp 2885 83
imp 2886 83
all 2887
imp 2888 83
imp 435 2889
imp 2890 83
imp 2882 2891
imp 2892 83
imp 2893 83
all 2894
spec 382 1 644
spec 381 229 2896
imp 603 83
all 2898
imp 2899 83
imp 2900 83
all 2901
imp 2902 83
imp 271 404
= 440 101
imp 2905 83
all 2906
imp 2907 83
imp 2908 83
imp 439 2909
imp 2910 83
imp 435 2911
imp 2912 83
imp 2904 2913
imp 2914 83
imp 2915 83
all 2916
imp 342 384
= 410 116
imp 2919 83
all 2920
imp 2921 83
imp 2922 83
imp 409 2923
imp 2924 83
imp 374 2925
imp 2926 83
imp 2918 2927
imp 2928 83
imp 2929 83
all 2930
imp 2931 83
spec 425 5 644
spec 2932 229 2933
= 462 0
imp 2935 532
imp 2936 83
imp 2937 83
= 462 246
imp 2939 83
imp 536 2940
imp 2941 83
imp 2942 83
= 462 262
imp 2944 83
imp 542 2945
imp 2946 83
imp 2943 2947
imp 2938 2948
imp 2949 83
all 2950
imp 2951 83
imp 2952 83
all 2953
imp 2954 83
= 101 1132
imp 565 274
imp 2957 83
imp 2958 83
imp 278 594
imp 2960 83
imp 2961 83
imp 284 599
imp 2963 83
imp 2962 2964
imp 2959 2965
imp 2966 83
all 2967
imp 2968 83
spec 2953 229 644
imp 342 83
imp 271 2971
imp 2972 83
imp 2973 83
imp 566 2974
imp 2975 83
imp 2976 83
= 101 557
imp 2978 83
imp 278 2979
imp 2980 83
imp 2981 83
imp 2956 83
imp 284 2983
imp 2984 83
imp 2982 2985
imp 2977 2986
spec 2967 5 644
imp 271 567
imp 2989 83
imp 2990 83
imp 180 2991
imp 2992 83
imp 2993 83
imp 2817 83
imp 278 2995
imp 2996 83
imp 2997 83
= 1 583
imp 2999 83
imp 284 3000
imp 3001 83
imp 2998 3002
imp 2994 3003
= 1 116
refl 101
law 3006
subst 3005 101 1132 644 3007
spec 290 5 644
subst 3004 1132 101 3008 3009
mp 2987 2988 3010
intro 3011
mp 2969 2970 3012
intro 3013
intro 3014
s 2673
+ 575 5
s 3017
= 3018 1
subst 2999 1132 1135 1237 1234
subst 2571 1135 1132 3020 2669
s 2686
= 3018 3022
refl 3016
law 3024
subst 3023 1 51 644 3025
subst 3019 2544 1132 3021 3026
= 304 182
= 1 3017
imp 271 342
= 2686 101
imp 3031 83
imp 439 3032
imp 3033 83
imp 3034 83
all 3035
imp 3036 83
imp 435 3037
imp 3038 83
imp 3030 3039
imp 3040 83
imp 271 341
= 2773 116
imp 3043 83
imp 439 3044
imp 3045 83
imp 3046 83
all 3047
imp 3048 83
imp 435 3049
imp 3050 83
imp 3042 3051
imp 3052 83
imp 271 384
= 440 116
imp 3055 83
all 3056
imp 3057 83
imp 3058 83
imp 439 3059
imp 3060 83
imp 435 3061
imp 3062 83
imp 3054 3063
imp 3064 83
imp 3065 3031
imp 3053 3066
= 2686 462
imp 3068 83
imp 439 3069
imp 3070 83
imp 3071 83
all 3072
imp 3073 83
imp 435 3074
imp 3075 83
imp 3030 3076
imp 3077 83
imp 271 3005
= 440 462
imp 3080 83
all 3081
imp 3082 83
imp 3083 83
imp 439 3084
imp 3085 83
imp 435 3086
imp 3087 83
imp 3079 3088
imp 3089 83
= 2673 116
imp 3090 3091
imp 3078 3092
all 3093
= 353 1130
imp 3095 83
imp 351 3096
imp 3097 83
imp 3098 83
all 3099
imp 3100 83
imp 347 3101
imp 3102 83
imp 343 3103
imp 3104 83
imp 341 1455
= 387 1130
imp 3107 83
all 3108
imp 3109 83
imp 3110 83
imp 326 3111
imp 3112 83
imp 347 3113
imp 3114 83
imp 3106 3115
imp 3116 83
= 327 462
imp 3117 3118
imp 3105 3119
all 3120
all 3121
spec 528 17 644
spec 3122 229 3123
spec 3094 5 3124
spec 3067 1 3125
mp 3041 3126 644
mp 2915 3127 644
refl 2673
law 3129
subst 3029 2673 17 3128 3130
refl 157
law 3132
subst 3028 17 2673 3131 3133
subst 1603 3016 1132 3027 3134
subst 661 157 1132 3135 644
mp 2956 3015 3136
intro 3137
mp 181 644 644
mp 452 3138 3139
mp 2955 644 3140
intro 3141
imp 565 251
imp 3143 83
imp 3144 83
imp 255 594
imp 3146 83
imp 3147 83
imp 261 599
imp 3149 83
imp 3148 3150
imp 3145 3151
imp 3152 83
all 3153
imp 3154 83
spec 2953 51 644
imp 248 2971
imp 3157 83
imp 3158 83
imp 566 3159
imp 3160 83
imp 3161 83
imp 255 2979
imp 3163 83
imp 3164 83
imp 261 2983
imp 3166 83
imp 3165 3167
imp 3162 3168
spec 3153 5 644
imp 248 567
imp 3171 83
imp 3172 83
imp 180 3173
imp 3174 83
imp 3175 83
imp 255 2995
imp 3177 83
imp 3178 83
imp 261 3000
imp 3180 83
imp 3179 3181
imp 3176 3182
subst 3005 101 557 644 3007
spec 268 5 644
subst 3183 557 101 3184 3185
mp 3169 3170 3186
intro 3187
mp 3155 3156 3188
intro 3189
intro 3190
+ 556 0
s 3192
+ 575 0
s 3194
= 3195 1
= 3195 182
= 3194 1
= 3194 1994
refl 3192
law 3200
subst 3199 556 1009 1106 3201
subst 3198 2310 1009 2823 3202
refl 3193
law 3204
subst 3197 3192 1009 3203 3205
subst 3196 2819 2054 2832 3206
subst 3196 2054 1134 2063 3207
subst 3196 1134 557 2818 3208
subst 3023 1 0 644 3025
subst 3019 3193 557 3209 3210
subst 1603 3016 557 3211 3134
subst 661 157 557 3212 644
mp 2978 3191 3213
mp 2955 644 3214
intro 3215
mp 181 3142 3216
intro 3217
dne 3218
intro 3219
imp 3065 453
spec 455 17 644
spec 3221 1 3222
mp 2915 3223 644
mp 453 3220 3224
mp 2955 644 3225
intro 3226
gen 3227
mp 2917 2934 3228
intro 3229
dne 3230
mp 2903 644 3231
intro 3232
gen 3233
mp 2895 2897 3234
intro 3235
dne 3236
mp 2881 644 3237
intro 3238
gen 3239
mp 185 2875 3240
intro 3241
dne 3242
mp 554 644 3243
intro 3244
imp 220 181
imp 3246 83
imp 3247 83
imp 342 3248
imp 3249 83
imp 3250 83
= 5 246
imp 3252 83
imp 228 3253
imp 3254 83
imp 3255 83
= 5 262
imp 3257 83
imp 237 3258
imp 3259 83
imp 3256 3260
imp 3251 3261
imp 3262 83
all 3263
imp 3264 83
spec 552 0 644
imp 180 224
imp 3267 83
imp 3268 83
= 1 231
imp 3270 83
imp 228 3271
imp 3272 83
imp 3273 83
= 1 238
imp 3275 83
imp 237 3276
imp 3277 83
imp 3274 3278
imp 3269 3279
spec 3263 0 644
subst 3280 0 1 2425 644
mp 3280 3281 3282
intro 3283
mp 3265 3266 3284
intro 3285
mp 554 644 3286
intro 3287
mp 181 3245 3288
intro 3289
dne 3290
gen 3291
mp 555 2861 3292
intro 3293
= 292 116
imp 3295 83
all 3296
imp 3297 83
imp 566 341
+ 488 1
= 3300 462
imp 3301 83
imp 497 3302
imp 3303 83
imp 3304 83
all 3305
imp 3306 83
imp 3298 3307
imp 3308 83
imp 3299 3309
imp 3310 83
imp 566 3005
+ 1000 5
= 3313 462
imp 3314 83
all 3315
imp 3316 83
imp 3317 83
imp 351 3318
imp 3319 83
imp 3298 3320
imp 3321 83
imp 3312 3322
imp 3323 83
imp 3324 357
imp 3311 3325
imp 3298 3326
= 292 462
imp 3328 83
all 3329
imp 3330 83
imp 565 342
= 7 1130
imp 3333 83
all 3334
imp 3335 83
* 462 17
+ 3337 1
= 3338 1130
imp 3339 83
imp 3336 3340
imp 3341 83
imp 3342 83
all 3343
imp 3344 83
imp 3331 3345
imp 3346 83
imp 3332 3347
imp 3348 83
imp 565 1455
+ 1404 5
= 3351 1130
imp 3352 83
all 3353
imp 3354 83
imp 3355 83
imp 497 3356
imp 3357 83
imp 3331 3358
imp 3359 83
imp 3350 3360
imp 3361 83
imp 3362 503
imp 3349 3363
imp 3331 3364
all 3365
v n7
= 353 3367
imp 3368 83
imp 351 3369
imp 3370 83
imp 3371 83
all 3372
imp 3373 83
imp 347 3374
imp 3375 83
imp 343 3376
imp 3377 83
imp 341 1240
= 387 3367
imp 3380 83
all 3381
imp 3382 83
imp 3383 83
imp 326 3384
imp 3385 83
imp 347 3386
imp 3387 83
imp 3379 3388
imp 3389 83
= 327 1130
imp 3391 83
imp 326 3392
imp 3393 83
imp 3390 3394
imp 3378 3395
imp 347 3396
all 3397
all 3398
spec 522 101 644
spec 3399 17 3400
spec 3366 5 3401
spec 3327 1 3402
= 0 17
imp 3404 83
= 2 101
imp 3406 83
all 3407
imp 3408 83
spec 2864 17 2865
spec 91 17 644
mp 3409 3410 3411
subst 180 0 17 644 2870
mp 341 644 3413
intro 3414
mp 3405 3412 3415
mp 347 3403 3416
mp 364 3417 644
mp 398 3418 644
mp 328 644 644
intro 3420
intro 3421
mp 330 3419 3422
intro 3423
dne 3424
mp 328 644 3425
intro 3426
+ 352 5
= 3428 1
mp 385 644 644
intro 3430
intro 3431
mp 397 644 3432
intro 3433
dne 3434
mp 341 3435 644
spec 3 1 644
= 3428 13
= 352 1
* 0 5
spec 49 5 644
= 352 1101
refl 69
law 3443
subst 3442 17 0 644 3444
subst 3439 3440 0 3441 3445
refl 327
law 3447
subst 3438 69 0 3446 3448
subst 3429 2 1 3437 3449
subst 3429 1 101 3436 3450
mp 328 644 3451
intro 3452
mp 567 3427 3453
intro 3454
dne 3455
intro 3456
intro 3457
gen 3458
gen 3459
gen 3460
gen 3461
mp 529 3294 3462
intro 3463
mp 361 644 644
intro 3465
intro 3466
mp 363 644 3467
intro 3468
dne 3469
mp 347 3470 644
= 158 116
imp 3472 83
all 3473
imp 3474 83
= 3428 116
imp 3476 83
imp 3475 3477
imp 3478 83
+ 1000 17
= 3480 462
imp 3481 83
all 3482
imp 3483 83
imp 3484 83
imp 3475 3485
imp 3486 83
imp 487 3482
imp 3488 83
* 462 116
+ 3490 1
= 3491 1130
imp 3492 83
imp 3336 3493
imp 3494 83
= 5 17
imp 3496 83
imp 2422 3497
= 158 462
imp 3499 83
all 3500
imp 3501 83
+ 488 5
= 3503 462
imp 3504 83
imp 3502 3505
imp 3506 83
= 483 1130
imp 3508 83
all 3509
imp 3510 83
+ 3490 17
= 3512 1130
imp 3513 83
imp 3511 3514
imp 3515 83
+ 1403 1
= 3517 1130
imp 3518 83
imp 3336 3519
imp 3520 83
= 116 5
imp 3522 506
imp 3523 83
imp 3521 3524
imp 3516 3525
= 461 3367
imp 3527 83
all 3528
imp 3529 83
* 1130 462
+ 3531 101
= 3532 3367
imp 3533 83
imp 3530 3534
imp 3535 83
= 7 3367
imp 3537 83
all 3538
imp 3539 83
* 1130 5
+ 3541 1
= 3542 3367
imp 3543 83
imp 3540 3544
imp 3545 83
imp 2422 83
imp 994 3547
imp 3548 83
imp 3546 3549
imp 3536 3550
all 3551
v n8
= 483 3553
imp 3554 83
all 3555
imp 3556 83
* 3367 1130
+ 3558 17
= 3559 3553
imp 3560 83
imp 3557 3561
imp 3562 83
= 7 3553
imp 3564 83
all 3565
imp 3566 83
* 3367 5
+ 3568 1
= 3569 3553
imp 3570 83
imp 3567 3571
imp 3572 83
= 1130 5
imp 3574 506
imp 3575 83
imp 3573 3576
imp 3563 3577
all 3578
all 3579
v n9
= 483 3581
imp 3582 83
all 3583
imp 3584 83
* 3553 101
+ 3586 17
= 3587 3581
imp 3588 83
imp 3585 3589
imp 3590 83
= 7 3581
imp 3592 83
all 3593
imp 3594 83
* 3553 5
+ 3596 1
= 3597 3581
imp 3598 83
imp 3595 3599
imp 3600 83
imp 3601 508
imp 3591 3602
all 3603
all 3604
all 3605
v n10
= 489 3607
imp 3608 83
imp 487 3609
imp 3610 83
= 499 3607
imp 3612 83
imp 497 3613
imp 3614 83
imp 3615 508
imp 3611 3616
all 3617
all 3618
all 3619
all 3620
spec 515 462 644
spec 3621 116 3622
spec 3606 101 3623
spec 3580 5 3624
spec 3552 1 3625
spec 3526 17 3626
mp 3507 3627 644
mp 3489 3628 644
mp 3496 644 644
intro 3630
intro 3631
mp 3498 3629 3632
intro 3633
dne 3634
subst 3495 5 17 3635 644
intro 3636
mp 487 644 644
mp 3481 3638 644
intro 3639
mp 3489 3637 3640
mp 493 644 3641
intro 3642
gen 3643
mp 3483 644 3644
intro 3645
dne 3646
intro 3647
mp 3484 644 644
intro 3649
intro 3650
mp 3486 644 3651
intro 3652
dne 3653
mp 3484 3648 3654
intro 3655
mp 3475 644 644
intro 3657
intro 3658
mp 3486 644 3659
intro 3660
dne 3661
mp 3475 3656 3662
intro 3663
= 5 116
imp 566 3665
imp 3298 3487
imp 3667 83
imp 3666 3668
mp 3667 644 644
intro 3670
intro 3671
mp 3669 644 3672
intro 3673
dne 3674
mp 3298 3675 644
mp 3487 3664 3676
intro 3677
mp 354 644 644
intro 3679
intro 3680
mp 356 644 3681
intro 3682
dne 3683
mp 354 3678 3684
intro 3685
mp 351 644 644
intro 3687
intro 3688
mp 356 644 3689
intro 3690
dne 3691
mp 351 3686 3692
intro 3693
mp 357 3694 644
mp 3479 644 3695
intro 3696
gen 3697
mp 359 3471 3698
intro 3699
dne 3700
intro 3701
intro 3702
intro 3703
gen 3704
gen 3705
gen 3706
gen 3707
mp 523 3464 3708
intro 3709
= 462 182
imp 3711 83
all 3712
spec 297 116 644
= 292 304
imp 3715 83
all 3716
imp 3717 83
= 292 460
imp 3719 83
all 3720
imp 3721 83
= 461 5
imp 3723 83
all 3724
imp 3725 83
imp 3726 296
imp 3722 3727
spec 1675 157 1676
spec 3728 116 3729
imp 91 302
spec 164 0 644
spec 3731 17 3732
mp 3409 3733 3411
mp 3718 3730 3734
intro 3638
intro 3736
mp 492 644 3737
intro 3738
dne 3739
mp 487 3735 3740
mp 3331 3714 3741
imp 504 83
imp 990 3743
imp 3744 83
= 461 6
imp 3746 83
all 3747
imp 3748 83
* 182 116
+ 3750 101
= 3751 1130
imp 3752 83
imp 3749 3753
imp 3754 83
* 182 17
+ 3756 5
= 3757 1130
imp 3758 83
imp 162 3759
imp 3760 83
= 102 462
imp 3762 83
all 3763
imp 3764 83
= 1269 101
imp 3766 83
all 3767
imp 3768 83
+ 1130 1
= 3770 5
imp 3771 83
all 3772
imp 3773 83
= 8 1130
imp 3775 83
all 3776
imp 3777 83
= 462 1
imp 3778 3779
imp 3774 3780
spec 203 116 644
spec 3781 17 3782
= 483 157
imp 3784 83
all 3785
imp 3786 83
* 6 101
+ 3788 17
= 3789 3367
+ 58 116
= 3791 3367
= 8 116
imp 3793 83
all 3794
imp 3795 83
imp 3792 3796
imp 3790 3797
imp 3787 3798
= 461 304
imp 3800 83
all 3801
imp 3802 83
* 157 5
+ 3804 101
= 3805 3553
* 157 1
+ 3807 462
= 3808 3553
imp 3809 193
imp 3806 3810
imp 3803 3811
all 3812
+ 463 1
= 3814 460
imp 3815 83
all 3816
imp 3817 83
* 304 5
+ 3819 116
= 3820 3581
+ 309 17
= 3822 3581
imp 3823 193
imp 3821 3824
imp 3818 3825
all 3826
all 3827
= 469 3607
= 472 3607
imp 3830 193
imp 3829 3831
imp 467 3832
all 3833
all 3834
all 3835
v n11
= 469 3837
= 472 3837
imp 3839 193
imp 3838 3840
imp 467 3841
all 3842
all 3843
all 3844
all 3845
spec 481 1130 644
spec 3846 1 3847
spec 3836 5 3848
spec 3828 101 3849
spec 3813 17 3850
spec 3799 116 3851
mp 162 3852 644
mp 3758 3853 644
mp 3752 3854 644
mp 3769 3783 3855
= 3814 157
imp 3857 83
all 3858
imp 3859 83
* 6 462
+ 3861 116
= 3862 3367
+ 58 17
= 3864 3367
imp 3865 3778
imp 3863 3866
imp 3860 3867
s 1130
+ 3869 1
= 3870 304
imp 3871 83
all 3872
imp 3873 83
+ 3804 462
= 3875 3553
+ 3807 101
= 3877 3553
imp 3878 193
imp 3876 3879
imp 3874 3880
all 3881
s 3367
+ 3883 1
= 3884 460
imp 3885 83
all 3886
imp 3887 83
+ 3819 1130
= 3889 3581
imp 3890 3824
imp 3888 3891
all 3892
all 3893
spec 3836 101 3848
spec 3894 5 3895
spec 3882 116 3896
spec 3868 17 3897
mp 3749 3898 644
mp 3752 3899 644
mp 3758 3900 644
mp 3765 3856 3901
mp 990 644 3902
+ 3750 5
= 3751 3904
= 1292 42
imp 3906 990
+ 1 462
= 3908 13
imp 3909 994
all 3910
spec 46 101 644
spec 3911 5 3912
spec 3907 3750 3913
= 3862 1
= 3367 1
= 3789 3864
subst 1455 116 17 3902 1457
refl 3757
law 3919
subst 3917 17 116 3918 3920
= 1 3789
subst 3922 3757 1130 644 3920
subst 3916 3757 3904 3921 3923
subst 3915 1130 3904 3924 644
mp 3905 3914 3925
mp 504 3903 3926
intro 3927
intro 3928
mp 3758 644 644
intro 3930
intro 3931
mp 3760 644 3932
intro 3933
dne 3934
mp 3758 3929 3935
intro 3936
mp 162 644 644
intro 3938
intro 3939
mp 3760 644 3940
intro 3941
dne 3942
mp 162 3937 3943
intro 3944
+ 1529 17
= 3946 3367
imp 3947 83
imp 2712 3948
imp 3949 83
subst 3950 462 182 644 644
mp 3761 3945 3951
intro 3952
mp 3752 644 644
intro 3954
intro 3955
mp 3754 644 3956
intro 3957
dne 3958
mp 3752 3953 3959
intro 3960
mp 3749 644 644
intro 3962
intro 3963
mp 3754 644 3964
intro 3965
dne 3966
mp 3749 3961 3967
intro 3968
= 3814 5
imp 3970 83
all 3971
imp 3972 83
* 1 462
+ 3974 116
= 3975 3367
imp 3976 83
imp 3973 3977
imp 3978 83
subst 3979 462 182 644 644
mp 3755 3969 3980
mp 3745 644 3981
intro 3982
gen 3983
mp 3713 3742 3984
intro 3985
dne 3986
intro 3987
intro 3988
gen 3989
gen 3990
gen 3991
gen 3992
gen 3993
gen 3994
mp 516 3710 3995
intro 3996
* 463 17
+ 3998 116
s 3999
+ 4000 1
= 4001 3999
imp 4002 83
all 4003
imp 4004 83
spec 170 469 644
* 463 5
+ 4007 101
+ 4008 1
= 4009 3999
imp 4010 83
all 4011
imp 4012 83
= 4001 4008
imp 4014 83
all 4015
imp 4016 83
* 3869 101
+ 4018 462
s 4019
+ 4020 1
* 3869 17
+ 4022 116
= 4021 4023
imp 4024 83
all 4025
imp 4026 83
+ 4023 1
= 4028 5
imp 4029 83
all 4030
imp 4031 83
= 4021 5
imp 4033 83
all 4034
imp 4035 83
imp 4032 4036
imp 4027 4037
* 3883 116
+ 4039 1130
s 4040
+ 4041 1
= 4042 17
imp 4043 83
all 4044
imp 4045 83
= 4042 5
imp 4047 83
all 4048
imp 4049 83
imp 97 4050
imp 4046 4051
all 4052
s 469
spec 114 4054 644
spec 4053 472 4055
spec 4038 469 4056
+ 3998 463
+ 4058 1
= 4059 4008
imp 4060 83
all 4061
imp 4062 83
= 4001 4058
imp 4064 83
all 4065
imp 4066 83
+ 4018 3869
= 4021 4068
imp 4069 83
all 4070
imp 4071 83
+ 4068 1
= 4073 5
imp 4074 83
all 4075
imp 4076 83
imp 4077 4036
imp 4072 4078
+ 468 460
spec 4053 4080 4055
spec 4079 472 4081
+ 3998 460
+ 4083 1
= 4084 4058
imp 4085 83
all 4086
imp 4087 83
= 4001 4083
imp 4089 83
all 4090
imp 4091 83
+ 4018 463
= 4021 4093
imp 4094 83
all 4095
imp 4096 83
+ 4093 1
= 4098 5
imp 4099 83
all 4100
imp 4101 83
imp 4102 4036
imp 4097 4103
+ 468 304
spec 4053 4105 4055
spec 4104 4080 4106
= 4054 4105
= 4000 1
imp 4109 4036
spec 99 4054 644
spec 4110 4105 4111
= 1 4083
addS 468 101
law 4114
refl 4105
law 4116
subst 4113 4105 4054 4115 4117
mp 4108 4112 4118
mp 4092 4107 4119
+ 3998 1
= 4121 3998
imp 4122 83
all 4123
imp 4124 83
+ 4018 1
= 4126 4018
imp 4127 83
all 4128
imp 4129 83
+ 4018 5
= 4098 4131
imp 4132 83
all 4133
imp 4134 83
imp 3973 4135
imp 4130 4136
+ 4039 1
= 4138 4039
imp 4139 83
all 4140
imp 4141 83
+ 4039 17
+ 4143 1
+ 4039 5
= 4144 4145
imp 4146 83
all 4147
imp 4148 83
imp 97 4149
imp 4142 4150
all 4151
s 3553
* 4153 462
+ 4154 1
= 4155 101
imp 4156 83
all 4157
imp 4158 83
+ 4154 17
+ 4160 1
= 4161 124
imp 4162 83
all 4163
imp 4164 83
imp 97 4165
imp 4159 4166
all 4167
all 4168
spec 133 468 644
spec 4169 468 4170
spec 4152 304 4171
spec 4137 460 4172
spec 86 468 644
mp 4125 4173 4174
mp 467 4175 644
mp 4088 4120 4176
mp 4067 4082 4177
+ 4007 1
= 4179 4008
imp 4180 83
all 4181
imp 4182 83
= 4059 4007
imp 4184 83
all 4185
imp 4186 83
= 4073 4022
imp 4188 83
all 4189
imp 4190 83
+ 4022 1
= 4192 5
imp 4193 83
all 4194
imp 4195 83
imp 4196 4077
imp 4191 4197
+ 4039 3883
+ 4199 1
= 4200 17
imp 4201 83
all 4202
imp 4203 83
= 4200 5
imp 4205 83
all 4206
imp 4207 83
imp 97 4208
imp 4204 4209
all 4210
spec 114 4080 644
spec 4211 471 4212
spec 4198 472 4213
* 463 157
+ 4215 1
= 4216 4007
imp 4217 83
all 4218
imp 4219 83
= 4059 4215
imp 4221 83
all 4222
imp 4223 83
* 3869 304
= 4073 4225
imp 4226 83
all 4227
imp 4228 83
+ 4225 1
= 4230 5
imp 4231 83
all 4232
imp 4233 83
imp 4234 4077
imp 4229 4235
* 460 6
spec 4211 4237 4212
spec 4236 471 4238
= 4080 4237
= 4058 1
imp 4241 4077
spec 99 4080 644
spec 4242 4237 4243
= 1 4215
mulS 460 5
law 4246
refl 4237
law 4248
subst 4245 4237 4080 4247 4249
mp 4240 4244 4250
mp 4224 4239 4251
= 3814 463
imp 4253 83
all 4254
imp 4255 83
= 3870 3869
imp 4257 83
all 4258
imp 4259 83
* 3869 5
= 4230 4261
imp 4262 83
all 4263
imp 4264 83
imp 2712 4265
imp 4260 4266
= 3884 3883
imp 4268 83
all 4269
imp 4270 83
* 3883 17
+ 4272 1
* 3883 5
= 4273 4274
imp 4275 83
all 4276
imp 4277 83
imp 97 4278
imp 4271 4279
all 4280
+ 4153 1
= 4282 101
imp 4283 83
all 4284
imp 4285 83
* 4153 17
+ 4287 1
= 4288 137
imp 4289 83
all 4290
imp 4291 83
imp 97 4292
imp 4286 4293
all 4294
all 4295
spec 146 460 644
spec 4296 460 4297
spec 4281 6 4298
spec 4267 1 4299
spec 86 460 644
mp 4256 4300 4301
mp 175 4302 644
mp 4220 4252 4303
mp 4187 4214 4304
= 472 472
spec 4181 17 644
refl 472
law 4308
mp 4306 4307 4309
intro 4310
mp 4183 4305 4311
mp 4063 4178 4312
mp 4017 4057 4313
= 472 469
= 4008 1
imp 4316 4032
spec 99 472 644
spec 4317 469 4318
= 1 3999
refl 469
law 4321
subst 4320 469 462 644 4322
subst 4316 462 469 4323 644
mp 4315 4319 4324
mp 4013 4314 4325
mp 4005 4006 4326
intro 4327
mp 175 4328 2745
intro 4329
dne 4330
intro 4331
intro 4332
intro 4333
gen 4334
gen 4335
gen 4336
gen 4337
gen 4338
gen 4339
mp 482 3997 4340
intro 4341
imp 430 83
spec 199 1 644
spec 198 5 4344
imp 110 83
= 8 101
imp 4347 83
all 4348
imp 4349 83
imp 4346 4350
spec 195 5 644
spec 4351 1 4352
mp 189 4353 644
mp 193 4345 4354
imp 505 110
spec 99 5 644
spec 4356 1 4357
subst 430 1 5 644 2424
mp 93 4358 4359
mp 97 644 4360
intro 4361
mp 4343 4355 4362
intro 4363
gen 4364
gen 4365
mp 459 4342 4366
intro 4367
= 8 51
imp 4369 83
all 4370
imp 4371 83
spec 203 1 644
spec 202 51 4373
spec 428 1 644
spec 427 51 4375
mp 448 644 644
intro 4377
intro 4378
mp 450 644 4379
intro 4380
dne 4381
mp 435 4382 750
mp 439 644 644
intro 4384
intro 4385
mp 446 4383 4386
intro 4387
dne 4388
mp 439 4376 4389
mp 4372 4374 4390
mp 296 4391 2874
intro 4392
intro 4393
gen 4394
gen 4395
mp 456 4368 4396
intro 4397
+ 1201 1
= 4399 1199
imp 4400 83
all 4401
imp 4402 83
= 1500 18
imp 4404 83
all 4405
imp 4406 83
= 117 17
imp 4408 83
all 4409
imp 4410 83
imp 4407 4411
all 4412
spec 155 5 644
spec 4413 1 4414
spec 153 51 4415
= 158 1199
imp 4417 83
all 4418
imp 4419 83
= 4399 157
imp 4421 83
all 4422
imp 4423 83
+ 1287 1
= 4425 304
imp 4426 83
all 4427
imp 4428 83
= 4425 5
imp 4430 83
all 4431
imp 4432 83
imp 2712 4433
imp 4429 4434
+ 1289 1
= 4436 17
imp 4437 83
all 4438
imp 4439 83
= 4436 5
imp 4441 83
all 4442
imp 4443 83
imp 97 4444
imp 4440 4445
all 4446
spec 114 1199 644
spec 4447 6 4448
spec 4435 1889 4449
= 1199 6
imp 2614 4433
spec 99 1199 644
spec 4452 6 4453
= 1 157
refl 6
law 4456
subst 4455 6 1092 2627 4457
subst 2614 1092 6 4458 1206
mp 4451 4454 4459
mp 4424 4450 4460
= 7 1199
imp 4462 83
all 4463
imp 4464 83
imp 175 2712
imp 3787 4466
= 461 17
imp 4468 83
all 4469
imp 4470 83
imp 97 3726
imp 4471 4472
all 4473
spec 114 6 644
spec 4474 182 4475
spec 4467 1889 4476
mp 162 4477 644
= 182 1889
imp 1991 175
spec 99 182 644
spec 4480 1889 4481
subst 1992 1889 292 1893 2008
subst 1991 292 1889 4483 2010
mp 4479 4482 4484
mp 4465 4478 4485
mp 4420 4461 4486
mp 4403 4416 4487
intro 4488
gen 4489
gen 4490
mp 429 4398 4491
intro 4492
= 327 116
imp 4494 83
imp 326 4495
imp 4496 83
imp 4497 83
all 4498
imp 4499 83
imp 4500 83
all 4501
imp 4502 83
imp 296 4503
spec 339 5 644
spec 4504 1 4505
mp 296 4506 2874
imp 398 83
all 4508
imp 4509 83
imp 3324 83
all 4511
imp 4512 83
spec 4511 1 644
imp 357 3324
imp 503 3362
all 4516
imp 3394 3390
all 4518
all 4519
spec 402 101 644
spec 4520 17 4521
spec 4517 5 4522
spec 4515 1 4523
mp 331 4524 644
mp 398 4514 4525
intro 4526
mp 4513 644 4527
intro 4528
gen 4529
mp 333 644 4530
intro 4531
dne 4532
mp 4510 644 4533
intro 4534
gen 4535
mp 336 4507 4536
intro 4537
dne 4538
mp 424 644 4539
intro 4540
= 5 5
imp 180 4542
+ 59 17
= 4544 17
imp 4545 83
all 4546
imp 4547 83
imp 4548 83
imp 175 4549
imp 4550 83
imp 296 4551
imp 4552 83
imp 4543 4553
imp 4554 83
spec 422 5 644
intro 711
mp 4543 644 4557
spec 747 1 748
mp 296 4559 644
mp 745 4560 2425
intro 4561
dne 4562
intro 4563
mp 4552 4558 4564
intro 4565
mp 4555 4556 4566
intro 4567
mp 424 644 4568
intro 4569
mp 181 4541 4570
intro 4571
dne 4572
gen 4573
gen 4574
mp 426 4493 4575
intro 4576
spec 747 17 748
= 292 157
imp 4579 83
all 4580
imp 4581 83
imp 175 296
imp 4582 4583
spec 1675 182 1676
spec 4584 17 4585
spec 3731 1 3732
mp 91 4587 2867
mp 302 4586 4588
mp 326 644 644
intro 4590
intro 4591
mp 330 644 4592
intro 4593
dne 4594
mp 326 4589 4595
mp 347 4578 4596
mp 3404 4597 926
intro 4598
dne 4599
intro 4600
mp 385 644 4601
mp 326 644 4595
spec 389 5 644
mp 330 644 3422
intro 4605
dne 4606
mp 328 4604 4607
intro 4608
mp 391 4603 4609
intro 4610
intro 4611
mp 395 4602 4612
intro 4613
intro 4614
gen 4615
gen 4616
gen 4617
gen 4618
mp 403 4577 4619
intro 4620
imp 341 180
+ 137 1
= 4623 116
imp 4624 83
imp 351 4625
imp 4626 83
imp 4627 83
all 4628
imp 4629 83
imp 347 4630
imp 4631 83
imp 4622 4632
imp 4633 83
imp 4634 83
all 4635
imp 4636 83
imp 566 180
imp 503 83
all 4639
imp 4640 83
imp 3298 4641
imp 4642 83
imp 4638 4643
imp 4644 83
imp 4645 83
all 4646
imp 4647 83
spec 4646 5 644
imp 357 3311
imp 503 3349
all 4651
imp 3394 3378
all 4653
all 4654
spec 368 101 644
spec 4655 17 4656
spec 4652 5 4657
spec 4650 1 4658
mp 331 4659 644
mp 364 4649 4660
intro 4661
mp 4648 644 4662
intro 4663
gen 4664
mp 333 644 4665
intro 4666
dne 4667
mp 4637 644 4668
intro 4669
gen 4670
mp 336 4507 4671
intro 4672
dne 4673
mp 381 644 4674
intro 4675
imp 180 220
* 5 0
+ 4678 1
= 4679 17
imp 4680 83
imp 409 4681
imp 4682 83
imp 4683 83
all 4684
imp 4685 83
imp 296 4686
imp 4687 83
imp 4677 4688
imp 4689 83
spec 379 0 644
intro 2870
mp 4677 644 4692
mp 4687 4693 4564
intro 4694
mp 4690 4691 4695
intro 4696
mp 381 644 4697
intro 4698
mp 181 4676 4699
intro 4700
dne 4701
gen 4702
gen 4703
mp 383 4621 4704
intro 4705
mp 343 644 4601
spec 358 1 644
mp 331 4708 644
intro 4709
intro 4710
mp 361 4707 4711
intro 4712
intro 4713
gen 4714
gen 4715
gen 4716
gen 4717
mp 369 4706 4718
intro 4719
mp 296 2862 644
imp 4630 83
all 4722
imp 4723 83
imp 3118 83
imp 326 4725
imp 4726 83
imp 4727 83
all 4728
imp 4729 83
imp 4730 83
all 4731
imp 4732 83
subst 404 5 182 644 711
= 7 157
imp 4735 83
all 4736
imp 4737 83
+ 3807 5
= 4739 116
imp 4740 83
all 4741
imp 4742 83
imp 4743 83
imp 4738 4744
imp 4745 83
imp 4746 83
all 4747
spec 321 1 644
spec 320 17 4749
= 7 460
imp 4751 83
all 4752
imp 4753 83
+ 3819 1
= 4755 462
imp 4756 83
imp 4754 4757
imp 4758 83
imp 4759 83
all 4760
imp 4761 83
imp 4762 83
all 4763
imp 4764 83
= 7 463
imp 4766 83
all 4767
imp 4768 83
+ 468 1
= 4770 1130
imp 4771 83
imp 4769 4772
imp 4773 83
imp 4774 83
all 4775
imp 4776 83
imp 4777 83
all 4778
imp 4779 83
spec 4778 1 644
= 158 304
imp 4782 83
all 4783
imp 4784 83
imp 4785 4741
imp 4786 83
spec 4760 5 644
mp 4785 644 644
mp 4740 4789 644
intro 4790
mp 4787 4788 4791
intro 4792
mp 4762 4781 4793
intro 4794
mp 4780 644 4795
intro 4796
gen 4797
mp 4742 644 4798
intro 4799
dne 4800
intro 4801
mp 4743 644 644
intro 4803
intro 4804
mp 4745 644 4805
intro 4806
dne 4807
mp 4743 4802 4808
intro 4809
mp 4738 644 644
intro 4811
intro 4812
mp 4745 644 4813
intro 4814
dne 4815
mp 4738 4810 4816
intro 4817
mp 4746 4818 644
mp 4765 644 4819
intro 4820
gen 4821
mp 4748 4750 4822
intro 4823
dne 4824
subst 4733 182 5 4734 4825
mp 4724 644 4826
intro 4827
gen 4828
mp 185 4721 4829
intro 4830
dne 4831
intro 4832
gen 4833
gen 4834
mp 340 4720 4835
intro 4836
= 310 157
imp 4838 83
all 4839
imp 4840 83
imp 4841 83
imp 308 4842
imp 4843 83
imp 4844 83
all 4845
imp 4846 83
imp 320 4847
all 4848
= 4739 0
imp 4850 83
all 4851
imp 4852 83
imp 4853 83
imp 4738 4854
imp 4855 83
imp 4856 83
all 4857
imp 4858 83
ind 320
+ 58 0
= 4861 0
imp 4862 83
all 4863
imp 4864 83
imp 4865 83
imp 302 4866
imp 4867 83
spec 4857 0 644
spec 302 1 644
mp 302 644 4870
* 182 0
+ 4872 0
= 4873 0
spec 4863 0 644
* 6 0
+ 4876 0
= 4877 1
mul0 182
law 4879
add0 4872
law 4881
subst 4878 4872 0 4880 4882
mp 4874 4875 4883
intro 4884
mp 4865 4871 4885
intro 4886
mp 4868 4869 4887
intro 4888
mp 4859 4860 4889
+ 471 5
= 4891 304
imp 4892 83
all 4893
imp 4894 83
imp 4895 83
imp 4754 4896
imp 4897 83
imp 4898 83
all 4899
imp 4900 83
mp 314 644 644
intro 4902
intro 4903
mp 316 644 4904
intro 4905
dne 4906
* 463 1
+ 4908 5
= 4909 460
imp 4910 83
all 4911
imp 4912 83
imp 4913 83
imp 4769 4914
imp 4915 83
imp 4916 83
all 4917
imp 4918 83
= 6 304
imp 4920 83
s 157
+ 4922 1
= 4923 460
imp 4924 83
all 4925
imp 4926 83
+ 471 157
= 4928 304
imp 4929 83
all 4930
imp 4931 83
imp 4932 83
imp 4927 4933
imp 4934 83
spec 4917 6 644
= 158 460
imp 4937 83
all 4938
imp 4939 83
imp 2612 83
s 304
+ 4942 1
= 4943 5
imp 4944 83
all 4945
imp 4946 83
imp 4941 4947
imp 2712 4948
spec 199 6 644
spec 4949 304 4950
mp 4940 4951 644
mp 4921 4952 644
mp 4927 644 4953
+ 309 6
= 4955 157
spec 4930 1 644
+ 468 157
= 4958 1
s 310
+ 468 17
s 4961
= 4962 182
refl 4960
law 4964
subst 4963 310 17 644 4965
addS 309 5
law 4967
subst 4959 4960 157 4966 4968
mp 4956 4957 4969
intro 4970
mp 4932 4954 4971
intro 4972
mp 4935 4936 4973
intro 4974
mp 4919 644 4975
intro 4976
+ 471 0
= 4978 304
imp 4979 83
all 4980
imp 4981 83
imp 4982 83
imp 3722 4983
imp 4984 83
spec 4917 0 644
spec 302 101 644
mp 3722 644 4987
* 304 182
+ 4989 0
= 4990 157
spec 4980 182 644
+ 4237 0
= 4993 1
+ 309 304
= 4080 1
+ 64 1
+ 64 157
= 4997 4998
= 1 460
subst 4455 6 304 644 4457
refl 304
law 5002
subst 5000 304 6 5001 5003
+ 58 6
refl 5005
law 5006
subst 4999 6 304 5004 5007
subst 4996 4955 157 4969 5008
mulS 304 1
law 5010
add0 4989
law 5012
subst 4994 4989 4995 5011 5013
subst 4994 4995 157 5009 5014
mp 4991 4992 5015
intro 5016
mp 4982 4988 5017
intro 5018
mp 4985 4986 5019
intro 5020
mp 4919 644 5021
intro 5022
mp 4921 4977 5023
intro 5024
dne 5025
mp 4919 644 5026
intro 5027
gen 5028
mp 313 4907 5029
intro 5030
dne 5031
intro 5032
mp 308 644 644
intro 5034
intro 5035
mp 316 644 5036
intro 5037
dne 5038
mp 308 5033 5039
mp 4901 644 5040
intro 5041
gen 5042
mp 319 644 5043
intro 5044
dne 5045
intro 5046
gen 5047
mp 4849 4890 5048
gen 5049
mp 322 4837 5050
intro 5051
gen 4588
mp 303 5052 5053
intro 5054
spec 187 1 644
mp 181 5056 4562
intro 5057
gen 5058
mp 298 5055 5059
intro 5060
mp 284 644 705
mp 285 5062 1939
intro 5063
intro 5064
intro 5065
gen 5066
mp 291 5061 5067
intro 5068
mp 255 644 852
mp 256 5070 2392
intro 5071
mp 259 644 5072
intro 5073
dne 5074
intro 5075
intro 5076
gen 5077
mp 269 5069 5078
intro 5079
mp 220 644 2870
mp 220 5081 2870
intro 5082
mp 223 5081 5083
intro 5084
mp 226 644 5085
intro 5086
dne 5087
intro 5088
mp 244 5080 5089
intro 5090
imp 106 83
= 210 209
= 25 101
imp 5094 83
all 5095
imp 5096 83
= 102 116
imp 5098 83
all 5099
imp 5100 83
= 209 986
= 17 101
imp 5102 5103
imp 5101 5104
imp 987 504
imp 4411 5106
all 5107
spec 215 5 644
spec 5108 17 5109
spec 5105 1 5110
= 117 5
imp 5112 83
all 5113
imp 5114 83
imp 5115 83
imp 5116 3796
spec 195 17 644
spec 5117 5 5118
mp 5092 5119 644
mp 5097 5111 5120
* 101 6
= 1 5122
refl 209
law 5124
subst 5123 209 210 644 5125
mp 5093 5121 5126
subst 404 5 17 5127 711
mp 37 644 5128
intro 5129
= 986 209
imp 5131 625
imp 121 5132
= 1269 17
imp 5134 83
all 5135
imp 5136 83
= 988 210
imp 5138 3522
imp 5137 5139
all 5140
spec 215 17 644
spec 5141 5 5142
spec 5133 1 5143
mp 106 5144 644
mp 211 5145 644
mp 37 644 5146
intro 5147
mp 5092 5130 5148
intro 5149
dne 5150
intro 5151
gen 5152
gen 5153
gen 5154
mp 219 5091 5155
intro 5156
= 2014 0
= 116 117
+ 116 0
= 1 5160
add0 101
law 5162
refl 1608
law 5164
subst 5161 1608 101 5163 5165
subst 5159 0 1 2425 5166
subst 661 102 17 644 5167
intro 5168
= 4997 0
* 5 17
+ 5171 1
= 5172 0
imp 5173 180
spec 207 64 644
spec 5174 1 5175
+ 5171 5
= 5177 1
* 5 157
= 1 5179
mulS 1 5
law 5181
refl 2014
law 5183
subst 5180 2014 4997 5182 5184
subst 5178 2014 0 644 5185
mp 5170 5176 5186
mp 180 5169 5187
intro 5188
+ 5122 2014
+ 5122 0
= 5190 5191
+ 1 5179
= 5193 1994
= 5179 0
imp 5194 5195
* 17 304
+ 1 5197
= 5198 13
= 5197 5
imp 5199 5200
all 5201
spec 46 2014 644
spec 5202 0 5203
spec 5196 5122 5204
* 116 157
+ 5206 5179
= 5207 1
* 102 6
* 1499 157
= 5210 1
* 17 6
* 101 157
= 5213 1
+ 5206 0
= 1 5215
add0 5122
law 5217
refl 5191
law 5219
subst 5216 5191 5122 5218 5220
= 1 5206
refl 5122
law 5223
subst 5222 5122 5212 644 5224
subst 5214 5122 5191 5221 5225
= 5210 2631
refl 5209
law 5228
subst 5227 102 17 644 5229
subst 5211 5212 5191 5226 5230
* 5 101
+ 5232 101
+ 64 5233
+ 1 5234
= 1 5210
* 1484 1092
+ 5 116
* 5238 1169
= 5239 1
+ 1 64
+ 5241 5233
+ 5 5171
+ 5243 1
+ 5 5172
= 5244 5245
spec 22 64 1905
spec 5246 5233 5247
* 1 1092
* 101 1092
+ 5249 5250
* 5 1169
* 116 1169
+ 5252 5253
= 5254 1
+ 5241 5250
+ 5243 5253
= 5257 5244
= 5253 1
+ 101 5232
spec 1293 5232 1294
+ 1381 137
+ 1383 135
= 5263 1
+ 101 137
+ 116 135
= 5266 117
= 1000 1346
spec 66 101 644
spec 5268 5 5269
refl 5265
law 5271
subst 5267 137 5232 5270 5272
+ 1 135
= 5263 5274
refl 5262
law 5276
subst 5275 1381 101 1389 5277
subst 5264 5265 5260 5273 5278
spec 1401 5 1409
subst 5259 5262 5260 5279 5280
subst 5259 5260 5233 5261 5281
refl 5256
law 5283
subst 5258 5250 5233 5282 5284
+ 1 5253
= 5254 5286
= 5252 1
+ 52 64
+ 1017 5171
+ 1 5171
= 5290 5291
spec 53 1 644
refl 5289
law 5294
subst 5292 52 1 5293 5295
* 5 292
+ 1017 59
= 5297 5298
spec 74 1 644
spec 73 51 5300
spec 5299 5 5301
subst 5288 5289 5241 5296 5302
refl 5251
law 5304
subst 5287 5249 5241 5303 5305
subst 5255 5256 5242 5285 5306
* 5238 1
+ 59 1000
= 5308 5309
spec 80 1 644
spec 79 101 5311
spec 5310 1092 5312
subst 5240 5251 5242 5307 5313
subst 5240 5242 5235 5248 5314
* 1484 6
* 5238 157
= 5317 5308
refl 5316
law 5319
subst 5318 6 1092 2627 5320
spec 1293 1 1294
subst 5227 102 1484 5322 5229
subst 5211 5316 5237 5321 5323
subst 5211 5237 5235 5315 5324
subst 5236 5209 5235 5325 5229
+ 5233 5241
* 17 116
+ 5328 116
+ 5329 5243
= 5330 1
+ 64 101
+ 1 5332
+ 5232 5333
+ 5171 116
+ 5 5335
+ 5328 5336
= 5337 1
+ 5232 5332
+ 1 5339
+ 5328 5335
+ 5 5341
= 5342 8
+ 5328 5172
+ 5328 1
+ 5171 5345
= 5344 5346
* 101 462
+ 5348 8
+ 5348 1
+ 5 5350
= 5349 5351
all 5352
spec 34 5232 644
spec 5353 64 5354
spec 5347 101 5355
refl 5340
law 5357
subst 5343 5339 5234 5356 5358
+ 5328 8
+ 5 5345
= 5360 5361
spec 5353 1 5354
spec 5362 5332 5363
subst 5338 5340 5235 5359 5364
+ 101 5241
+ 5232 5366
+ 116 5243
+ 5328 5368
= 5369 5345
= 5368 1
+ 101 64
+ 1 5372
+ 116 5171
+ 5 5374
= 5375 8
spec 1293 64 1294
refl 5373
law 5378
subst 5376 5372 5332 5377 5379
spec 1272 1 1273
spec 1471 64 5381
subst 5371 5373 5333 5380 5382
refl 5367
law 5384
subst 5370 5366 5333 5383 5385
+ 5329 1
+ 5328 117
= 5387 5388
+ 5348 5
+ 5390 1
= 5391 5349
all 5392
spec 23 5232 644
spec 5393 101 5394
spec 5389 5241 5395
subst 5331 5367 5334 5386 5396
subst 5331 5334 5235 5365 5397
+ 5233 2014
+ 5329 5179
= 5400 5387
= 5179 1
= 5179 59
subst 5403 6 1092 2627 5184
subst 5402 5249 5241 5303 5404
refl 5399
law 5406
subst 5401 2014 5241 5405 5407
= 5207 5193
= 5206 1
= 5206 1000
subst 5411 6 1092 2627 5224
subst 5410 5250 5233 5282 5412
refl 5190
law 5414
subst 5409 5122 5233 5413 5415
subst 5208 5399 5327 5408 5416
subst 5208 5327 5235 5398 5417
subst 5208 5235 5209 5326 5418
subst 5208 5209 5191 5231 5419
mp 5192 5205 5420
mp 5158 5189 5421
mp 625 644 5422
intro 5423
gen 5424
mp 105 644 5425
intro 5426
dne 5427
intro 5428
intro 5429
gen 5430
gen 5431
gen 5432
mp 216 5157 5433
intro 5434
+ 5 182
= 5436 0
= 182 0
imp 5437 5438
imp 206 5439
all 5440
= 1994 0
imp 5442 220
ind 206
mp 5443 5444 4692
= 9 0
nz 8
law 5447
s 18
= 5449 1
+ 17 6
= 1 5451
addS 5 1
law 5453
refl 5436
law 5455
subst 5452 5436 9 5454 5456
subst 5450 5436 0 644 5457
mp 5446 5448 5458
intro 5459
dne 5460
intro 5461
intro 5462
gen 5463
mp 5441 5445 5464
gen 5465
mp 208 5435 5466
intro 5467
= 158 17
imp 5469 83
all 5470
imp 5471 83
spec 170 5 644
= 483 17
imp 5474 83
all 5475
imp 5476 83
imp 97 2712
imp 5477 5478
spec 4474 1 4475
spec 5479 5 5480
imp 506 2712
imp 110 5482
spec 199 5 644
spec 5483 1 5484
mp 97 5485 644
mp 176 5486 644
mp 175 5481 5487
mp 193 5488 644
mp 5472 5473 5489
intro 5490
dne 5491
intro 5492
intro 5493
gen 5494
gen 5495
mp 204 5468 5496
intro 5497
mp 181 5056 644
= 461 101
imp 5500 83
all 5501
imp 5502 83
spec 5501 1 644
+ 460 5
= 5505 1
= 1 122
refl 124
law 5508
subst 5507 124 17 644 5509
subst 384 17 124 5510 663
= 5505 117
+ 51 1484
+ 101 182
+ 116 6
= 1 5515
= 5515 1
+ 116 1092
= 5518 1
+ 51 1499
= 5520 292
refl 1467
law 5522
subst 5521 102 1484 5322 5523
spec 1267 1 1274
subst 5519 1467 5513 5524 5525
= 5515 117
refl 5514
law 5528
subst 5527 182 292 2010 5529
subst 5517 1466 5513 5526 5530
subst 5516 5514 5513 5531 5529
+ 1256 5
= 5533 1
+ 1256 1
= 5535 1266
spec 1146 101 1147
spec 5536 1 5537
subst 5534 1467 5513 5524 5538
= 5505 13
= 460 1
= 1 1289
= 1289 1
s 5160
= 5544 182
refl 1609
law 5546
subst 5545 1608 101 5163 5547
addS 101 0
law 5549
subst 5543 1609 304 5548 5550
refl 1287
law 5552
subst 5542 1287 304 5551 5553
subst 5541 1287 1253 1295 5554
refl 483
law 5556
subst 5540 304 1253 5555 5557
subst 5506 1547 5513 5539 5558
subst 5506 5513 5514 5532 5559
subst 5512 182 5 4734 5560
subst 5506 124 17 5511 5561
mp 5474 5504 5562
intro 5563
mp 5503 644 5564
intro 5565
gen 5566
mp 185 5499 5567
intro 5568
dne 5569
mp 5477 644 5570
intro 5571
= 101 102
= 1 1608
refl 1606
law 5575
subst 5574 1606 17 1612 5576
subst 5573 0 1 2425 5577
subst 2422 25 5 644 5578
mp 37 644 5579
intro 5580
dne 5581
mp 5477 644 5582
intro 5583
mp 181 5572 5584
intro 5585
dne 5586
mp 5477 644 5587
intro 5588
gen 5589
mp 96 644 5590
intro 5591
dne 5592
intro 5593
intro 5594
gen 5595
gen 5596
mp 200 5498 5597
intro 5598
imp 175 83
= 8 157
imp 5601 83
all 5602
imp 5603 83
imp 5600 5604
all 5605
imp 195 5606
all 5607
imp 91 83
imp 205 83
all 5610
imp 5611 83
imp 5609 5612
all 5613
ind 195
mp 91 644 2867
intro 5616
dne 5617
intro 5618
gen 5619
mp 5614 5615 5620
= 25 304
imp 5622 83
all 5623
imp 5624 83
= 8 460
imp 5626 83
all 5627
imp 5628 83
spec 164 1 644
spec 163 17 5630
spec 5117 1 644
imp 5115 3749
spec 164 17 644
spec 5633 1 5634
mp 110 5635 644
subst 3726 182 5 4734 5636
mp 5477 644 5637
intro 5638
mp 4346 5632 5639
mp 4350 5631 5640
subst 5629 182 5 4734 5641
mp 5625 644 5642
intro 5643
gen 5644
mp 185 5499 5645
intro 5646
dne 5647
mp 5604 644 5648
intro 5649
= 8 304
imp 5651 83
all 5652
imp 5653 83
spec 91 6 644
subst 5654 0 1 2425 5655
mp 5604 644 5656
intro 5657
mp 181 5650 5658
intro 5659
dne 5660
intro 5661
gen 5662
intro 5663
gen 5664
mp 5608 5621 5665
mp 196 5599 5666
intro 5667
imp 5438 83
= 6 182
imp 5670 83
all 5671
imp 5672 83
imp 5669 5673
imp 187 5674
all 5675
= 0 182
imp 5677 83
all 5678
imp 5679 83
imp 221 5680
ind 187
intro 5081
dne 5683
intro 5684
mp 5681 5682 5685
= 182 182
spec 5671 1 644
refl 182
law 5689
mp 5687 5688 5690
intro 5691
intro 5692
intro 5693
gen 5694
mp 5676 5686 5695
mp 188 5668 5696
intro 5697
mp 175 5481 644
spec 99 1 644
spec 98 5 5700
subst 404 5 1 644 711
mp 430 5701 5702
mp 193 5699 5703
mp 5472 5473 5704
intro 5705
intro 5706
gen 5707
gen 5708
mp 179 5698 5709
intro 5710
nz 1
law 5712
= 5436 1996
+ 1 6
= 5715 1994
= 6 0
imp 5716 5717
+ 1 157
= 5719 13
= 157 5
imp 5720 5721
all 5722
spec 46 182 644
spec 5723 0 5724
spec 5718 5 5725
= 5451 1
+ 157 5
= 5728 1
= 1 1606
refl 1996
law 5731
subst 5730 1996 5 2617 5732
subst 5729 5 1996 5733 644
+ 51 13
= 1 5728
+ 1169 5
= 5737 1
+ 51 18
= 5739 292
spec 1204 1 1205
refl 1144
law 5742
subst 5740 8 13 5741 5743
spec 2580 1 2581
subst 5738 1144 5735 5744 5745
= 5728 13
refl 7
law 5748
subst 5747 6 1092 2627 5749
subst 5729 1143 5735 5746 5750
subst 5736 7 5735 5751 5749
+ 17 1092
= 5753 1
spec 1180 1 1186
subst 5754 1144 5735 5744 5755
= 5451 25
subst 5757 182 292 2010 5456
subst 5727 1875 5735 5756 5758
subst 5727 5735 7 5752 5759
subst 5727 7 1996 5734 5760
mp 5714 5726 5761
mp 5438 5713 5762
mp 83 644 5763
intro 5764
gen 5765
mp 168 644 5766
intro 5767
dne 5768
intro 5769
gen 5770
mp 171 5711 5771
intro 5772
spec 3785 1 644
+ 304 5
= 5775 182
= 1 124
refl 25
law 5778
subst 5777 25 5 644 5779
subst 404 5 25 5780 711
= 5775 1
+ 51 42
s 25
s 124
= 1 5785
= 5785 1
+ 42 51
+ 5 101
+ 5789 51
= 5790 1
+ 1 1169
spec 1876 17 1878
+ 1 1201
+ 5 1287
= 5795 8
refl 5794
law 5797
subst 5796 1201 1169 1487 5798
+ 5789 1
= 5800 1182
spec 22 17 1905
spec 5801 51 5802
subst 5791 5794 5792 5799 5803
subst 5791 5792 5783 5793 5804
s 42
= 1 5790
+ 42 0
s 5808
+ 5789 0
s 5810
= 5811 182
add0 42
law 5813
refl 5809
law 5815
subst 5812 5808 42 5814 5816
addS 42 0
law 5818
subst 5791 5809 5806 5817 5819
refl 5788
law 5821
subst 5807 5788 5806 5820 5822
= 5785 182
spec 1485 1 1486
refl 5784
law 5826
subst 5824 25 42 5825 5827
subst 5787 5806 5788 5823 5828
subst 5787 5788 5783 5805 5829
subst 5786 5784 5783 5830 5827
+ 1253 5
= 5832 1
+ 51 124
= 5834 292
refl 1179
law 5836
subst 5835 25 42 5825 5837
spec 1548 1 1549
subst 5833 1179 5783 5838 5839
= 5775 13
refl 158
law 5842
subst 5841 157 1169 1622 5843
subst 5782 2579 5783 5840 5844
subst 5782 5783 5784 5831 5845
subst 5776 25 5 5781 5846
mp 159 5774 5847
intro 5848
mp 3787 644 5849
intro 5850
gen 5851
mp 96 644 5852
intro 5853
dne 5854
intro 5855
gen 5856
gen 5857
mp 165 5773 5858
intro 5859
spec 119 1 644
+ 102 5
= 5862 18
= 1500 102
= 1499 101
imp 5864 5865
+ 462 17
+ 5867 1
= 5868 8
= 5867 5
imp 5869 5870
all 5871
spec 40 102 644
spec 5872 17 5873
spec 5866 5 5874
+ 1499 17
= 5876 1
+ 1 5789
+ 122 5
= 1 5879
= 5879 1
+ 17 116
+ 5882 5
= 5883 1
+ 5 1484
spec 1184 1 1185
spec 32 101 5886
+ 17 1499
= 5888 25
refl 1182
law 5890
subst 5889 102 1484 5322 5891
+ 5882 1
+ 17 117
= 5893 5894
spec 1219 101 1220
spec 5895 1 5896
subst 5884 1182 5885 5892 5897
subst 5884 5885 5878 5887 5898
= 5879 13
spec 1293 5 1294
refl 148
law 5902
subst 5900 124 5789 5901 5903
subst 5881 5800 5878 5899 5904
subst 5880 148 5878 5905 5903
+ 1484 5
+ 5238 17
= 5908 1
+ 1 124
+ 5 122
= 5911 8
refl 5910
law 5913
subst 5912 124 5789 5901 5914
+ 5238 1
= 5916 1470
spec 22 101 1905
spec 5917 5 5918
subst 5909 5910 5878 5915 5919
= 5876 42
refl 5862
law 5922
subst 5921 102 1484 5322 5923
subst 5877 5907 5878 5920 5924
subst 5877 5878 148 5906 5925
subst 5877 148 18 644 5926
mp 5863 5875 5927
mp 103 5861 5928
intro 5929
mp 121 644 5930
intro 5931
gen 5932
mp 151 644 5933
intro 5934
dne 5935
intro 5936
gen 5937
gen 5938
gen 5939
mp 156 5860 5940
intro 5941
* 462 101
+ 5943 1
= 5944 135
imp 5945 83
all 5946
imp 5947 83
* 1130 116
+ 5949 1
= 5950 5943
imp 5951 83
all 5952
imp 5953 83
+ 5232 1000
+ 5943 5955
= 5956 135
spec 5952 5955 644
+ 5328 64
+ 5949 5959
= 5960 1529
+ 1130 17
= 1 5962
refl 1307
law 5964
subst 5963 1307 116 644 5965
subst 1455 116 1307 5966 1457
* 5962 5
+ 5328 5968
+ 5949 5969
* 5962 1
= 5970 5971
= 1 1499
refl 102
law 5974
subst 5973 102 17 644 5975
subst 384 17 102 5976 663
= 5970 1
+ 5232 5348
+ 3974 5979
+ 64 5980
* 1307 102
* 5962 1499
= 1 5983
= 5983 1
+ 5 462
* 5986 1484
+ 17 1130
* 5988 5238
= 5989 1
+ 64 5232
+ 3974 5348
+ 5991 5992
+ 5171 5328
* 5 1130
* 116 1130
+ 5995 5996
+ 5994 5997
= 5998 1
+ 5232 5992
+ 64 6000
+ 5328 5997
+ 5171 6002
= 6003 5172
+ 5995 1
+ 5328 6005
+ 5995 5345
= 6006 6007
spec 5353 3974 5354
spec 6008 5348 6009
refl 6001
law 6011
subst 6004 6000 5980 6010 6012
+ 5994 1
= 6014 5346
* 17 101
+ 6016 5
+ 6017 1
+ 6016 8
= 6018 6019
all 6020
spec 23 64 644
spec 6021 5232 6022
spec 6015 5992 6023
subst 5999 6001 5981 6013 6024
* 5 1484
* 462 1484
+ 6026 6027
* 17 5238
* 1130 5238
+ 6029 6030
= 6031 1
+ 5991 6027
+ 5994 6030
= 6034 6014
= 6030 1
+ 1404 5943
+ 3541 5949
= 6038 1
+ 3974 5943
+ 5995 5949
= 6041 6005
* 1130 1
* 1 1130
= 6043 6044
spec 66 462 644
spec 6045 101 6046
refl 6040
law 6048
subst 6042 5943 5348 6047 6049
+ 1 5949
= 6038 6051
spec 6045 1 6046
refl 6037
law 6054
subst 6052 1404 3974 6053 6055
subst 6039 6040 5992 6050 6056
* 1130 8
+ 3541 6043
= 6058 6059
* 3367 8
* 3367 1
+ 3568 6062
= 6061 6063
all 6064
spec 74 462 644
spec 6065 1 6066
spec 6060 101 6067
subst 6036 6037 5992 6057 6068
refl 6033
law 6070
subst 6035 6027 5992 6069 6071
+ 1 6030
= 6031 6073
= 6029 1
+ 59 5232
+ 69 5328
+ 1 5328
= 6077 6078
= 70 1101
spec 66 5 644
spec 6080 1 6081
refl 6076
law 6083
subst 6079 59 64 6082 6084
spec 1041 1 1042
spec 72 101 6086
subst 6075 6076 5991 6085 6087
refl 6028
law 6089
subst 6074 6026 5991 6088 6090
subst 6032 6033 5993 6072 6091
* 5988 1
+ 70 6043
= 6093 6094
* 124 1
+ 386 59
= 6096 6097
all 6098
spec 80 5 644
spec 6099 462 6100
spec 6095 1484 6101
subst 5990 6028 5993 6092 6102
subst 5990 5993 5981 6025 6103
* 5986 102
* 5988 1499
= 6106 6093
refl 6105
law 6108
subst 6107 102 1484 5322 6109
* 1 1499
= 5983 6111
+ 1 1130
= 3770 6113
spec 15 462 644
spec 6114 5 6115
refl 5982
law 6117
subst 6112 1307 5986 6116 6118
subst 5985 6105 5987 6110 6119
subst 5985 5987 5981 6104 6120
subst 5984 5982 5981 6121 6118
+ 3974 5232
+ 64 6123
+ 5348 6124
+ 5995 5328
+ 5171 6126
+ 5996 6127
= 6128 1
+ 5348 6123
+ 64 6130
+ 5996 6126
+ 5171 6132
= 6133 5172
= 6132 1
+ 5348 5232
+ 3974 6136
+ 5996 5328
+ 5995 6138
= 6139 6005
+ 5996 1
+ 1 5996
= 6141 6142
spec 15 5348 644
spec 6143 5232 6144
refl 6137
law 6146
subst 6140 6136 5979 6145 6147
+ 5996 6005
+ 5995 6141
= 6149 6150
* 462 3367
+ 6152 8
+ 6152 1
+ 5 6154
= 6153 6155
all 6156
spec 34 5348 644
spec 6157 3974 6158
spec 6151 5232 6159
subst 6135 6137 5980 6148 6160
refl 6131
law 6162
subst 6134 6130 5980 6161 6163
+ 5996 5172
+ 5171 6141
= 6165 6166
spec 6157 64 6158
spec 6167 6123 6168
subst 6129 6131 5981 6164 6169
* 1307 1
+ 5232 6171
+ 5348 6172
+ 5996 5969
= 6174 6141
= 5969 1
+ 64 3974
+ 5232 6177
+ 5171 5995
+ 5328 6179
= 6180 1
+ 5232 3974
+ 64 6182
+ 5328 5995
+ 5171 6184
= 6185 5172
= 5345 6078
spec 15 5232 644
spec 6187 3974 6188
refl 6183
law 6190
subst 6186 6182 6123 6189 6191
spec 5347 3974 5355
subst 6181 6183 6124 6192 6193
= 5969 5345
= 5968 1
* 5986 1
* 5988 5
= 6198 1
+ 59 1404
+ 69 3541
= 6201 1
+ 64 1404
+ 5171 3541
= 6204 5172
refl 6203
law 6206
subst 6205 1404 3974 6053 6207
+ 1 3541
= 6201 6209
refl 6200
law 6211
subst 6210 59 64 6082 6212
subst 6202 6203 6177 6208 6213
spec 6095 1 6101
subst 6199 6200 6177 6214 6215
= 5968 64
refl 6171
law 6218
subst 6217 1307 5986 6116 6219
subst 6196 6197 6177 6216 6220
refl 6172
law 6222
subst 6195 6171 6177 6221 6223
subst 6176 6178 6124 6194 6224
refl 6173
law 6226
subst 6175 6172 6124 6225 6227
+ 1 5969
= 5970 6229
+ 5943 6172
refl 6231
law 6232
subst 6230 5943 5348 6047 6233
subst 5978 6173 6125 6228 6234
subst 5978 6125 5981 6170 6235
subst 5978 5981 5982 6122 6236
subst 5972 102 17 5977 6237
subst 5961 1307 116 5967 6238
mp 5957 5958 6239
intro 6240
mp 5954 644 6241
intro 6242
gen 6243
mp 105 644 6244
intro 6245
dne 6246
mp 5948 644 6247
intro 6248
gen 6249
mp 120 644 6250
intro 6251
dne 6252
intro 6253
intro 6254
gen 6255
gen 6256
gen 6257
gen 6258
mp 147 5942 6259
intro 6260
+ 462 101
+ 6262 1
= 6263 122
imp 6264 83
all 6265
imp 6266 83
+ 1130 116
+ 6268 1
= 6269 6262
imp 6270 83
all 6271
imp 6272 83
+ 6262 8
= 6274 122
spec 6271 8 644
+ 6268 18
= 6277 1484
+ 5962 1
= 6277 6279
= 6277 1
+ 101 462
+ 5 6282
+ 1 6283
+ 1307 102
+ 5962 1499
= 1 6286
= 6286 1
+ 5986 1484
+ 5988 5238
= 6290 1
+ 1 6282
+ 5 6292
spec 32 6282 5886
+ 462 1484
+ 5 6295
+ 1130 5238
+ 17 6297
= 6298 25
= 6297 1
+ 1 6262
+ 5 6268
= 6302 8
spec 6114 101 6115
refl 6301
law 6305
subst 6303 6262 6282 6304 6306
+ 1130 8
+ 5 3770
= 6308 6309
+ 3367 8
+ 3367 1
+ 5 6312
= 6311 6313
all 6314
spec 34 462 644
spec 6315 1 6316
spec 6310 101 6317
subst 6300 6301 6292 6307 6318
refl 6296
law 6320
subst 6299 6295 6292 6319 6321
+ 5988 1
+ 17 3770
= 6323 6324
spec 1219 462 1220
spec 6325 1484 6326
subst 6291 6296 6293 6322 6327
subst 6291 6293 6284 6294 6328
+ 5986 102
+ 5988 1499
= 6331 6323
refl 6330
law 6333
subst 6332 102 1484 5322 6334
+ 1 1499
= 6286 6336
refl 6285
law 6338
subst 6337 1307 5986 6116 6339
subst 6288 6330 6289 6335 6340
subst 6288 6289 6284 6329 6341
subst 6287 6285 6284 6342 6339
+ 6282 13
+ 116 1130
+ 5 17
+ 6345 6346
= 6347 1
+ 1 5986
+ 101 6349
+ 5 5988
+ 116 6351
= 6352 1
+ 101 5986
+ 1 6354
+ 116 5988
+ 5 6356
= 6357 8
+ 116 25
= 6359 5894
spec 1272 5 1273
spec 6360 462 6361
refl 6355
law 6363
subst 6358 6354 6283 6362 6364
spec 1471 5986 5381
subst 6353 6355 6284 6365 6366
+ 462 13
+ 101 6368
+ 1130 6346
+ 116 6370
= 6371 117
= 6370 1
+ 1 1307
+ 5 5962
= 6375 8
refl 6374
law 6377
subst 6376 1307 5986 6116 6378
spec 6310 5 6317
subst 6373 6374 6349 6379 6380
refl 6369
law 6382
subst 6372 6368 6349 6381 6383
+ 6345 1
+ 116 3770
= 6385 6386
spec 1310 462 1311
spec 6387 13 6388
subst 6348 6369 6350 6384 6389
subst 6348 6350 6284 6367 6390
+ 6282 8
+ 6345 18
= 6393 6385
refl 6392
law 6395
subst 6394 8 13 5741 6396
+ 1 18
= 6277 6398
refl 6274
law 6400
subst 6399 6262 6282 6304 6401
subst 6281 6392 6344 6397 6402
subst 6281 6344 6284 6391 6403
subst 6281 6284 6285 6343 6404
subst 6280 102 17 5977 6405
subst 6278 1307 116 5967 6406
mp 6275 6276 6407
intro 6408
mp 6273 644 6409
intro 6410
gen 6411
mp 105 644 6412
intro 6413
dne 6414
mp 6267 644 6415
intro 6416
gen 6417
mp 120 644 6418
intro 6419
dne 6420
intro 6421
intro 6422
gen 6423
gen 6424
gen 6425
gen 6426
mp 134 6261 6427
intro 6428
= 1469 17
spec 3767 8 644
+ 462 18
= 6432 1
= 6432 13
= 1 5867
refl 1499
law 6436
subst 6435 1499 101 644 6437
subst 3005 101 1499 6438 3007
+ 1 5238
+ 5867 5
= 1 6441
= 6441 1
+ 17 462
+ 6444 5
= 6445 1
+ 5 1292
spec 32 116 5886
+ 17 1307
= 6449 25
= 1269 3908
spec 15 116 644
spec 6451 1 6452
refl 1470
law 6454
subst 6450 117 1292 6453 6455
+ 6444 1
+ 17 1269
= 6457 6458
spec 1219 116 1220
spec 6459 1 6460
subst 6446 1470 6447 6456 6461
subst 6446 6447 6440 6448 6462
= 6441 13
spec 6451 5 6452
refl 1500
law 6466
subst 6464 1499 5238 6465 6467
subst 6443 5916 6440 6463 6468
subst 6442 1500 6440 6469 6467
+ 116 13
+ 462 6346
= 6472 1
+ 5 5867
= 6474 8
refl 6336
law 6476
subst 6475 1499 5238 6465 6477
all 6310
spec 34 116 644
spec 6479 1 6480
spec 1271 5 6481
subst 6473 6336 6440 6478 6482
= 6432 1269
refl 1469
law 6485
subst 6484 8 13 5741 6486
subst 6433 6471 6440 6483 6487
subst 6433 6440 1500 6470 6488
subst 6434 1499 101 6439 6489
subst 6433 102 17 5977 6490
mp 6430 6431 6491
intro 6492
mp 3769 644 6493
intro 6494
gen 6495
mp 105 644 6496
intro 6497
dne 6498
mp 4411 644 6499
intro 6500
gen 6501
mp 105 644 6502
intro 6503
dne 6504
intro 6505
intro 6506
gen 6507
gen 6508
gen 6509
mp 115 6429 6510
intro 6511
= 1996 1
spec 95 0 644
= 1606 1
subst 6515 5 1 644 2617
mp 6513 6514 6516
intro 6517
intro 6518
gen 6519
gen 6520
mp 100 6512 6521
intro 6522
spec 89 1 644
mp 3 6524 3437
intro 6525
gen 6526
mp 92 6523 6527
intro 6528
= 1994 1
spec 84 0 644
mp 6530 6531 2000
intro 6532
gen 6533
mp 87 6529 6534
intro 6535
+ 101 17
* 6537 5
= 6538 1
* 1 18
* 5 6537
= 6541 1
+ 1101 64
+ 5232 5171
= 6544 1
+ 70 64
+ 137 5171
= 6547 4623
spec 66 1 644
spec 65 5 6549
refl 6546
law 6551
subst 6548 64 59 6550 6552
= 6544 5291
spec 65 17 6549
refl 6543
law 6556
subst 6554 1101 70 6555 6557
subst 6545 6546 77 6553 6558
* 5 102
+ 5232 59
= 6560 6561
spec 73 17 5300
spec 6562 5 6563
subst 6542 6543 77 6559 6564
* 6537 1
* 1 6537
= 6566 6567
spec 66 18 644
spec 6568 1 6569
subst 6539 6540 77 6565 6570
gen 6571
gen 6572
gen 6573
mp 81 6536 6574
intro 6575
* 17 5436
+ 69 209
= 6577 6578
imp 72 6579
all 6580
* 5 1994
+ 59 4678
= 6582 6583
ind 72
* 17 1996
= 6586 1
= 69 1
+ 59 0
+ 69 0
= 6590 327
* 17 0
= 1 6592
mul0 5
law 6594
refl 4678
law 6596
subst 6593 4678 0 6595 6597
refl 6589
law 6599
subst 6591 0 4678 6598 6600
= 1 6590
add0 59
law 6603
subst 6602 6589 59 6604 6600
subst 6588 6589 6583 6601 6605
= 6586 70
refl 6582
law 6608
subst 6607 1994 1 2000 6609
subst 6587 59 6583 6606 6610
mp 6584 6585 6611
* 101 5451
= 6613 1
* 17 9
* 101 5449
= 6616 1
+ 68 17
* 101 18
+ 6619 101
= 6620 1
+ 71 17
+ 352 137
+ 6623 101
= 6624 1
+ 70 17
+ 69 6626
+ 137 101
+ 352 6628
= 6629 353
mulS 17 1
law 6631
subst 5123 209 6626 6632 5125
refl 6627
law 6634
subst 6630 6626 209 6633 6635
+ 6623 1
+ 352 4623
= 6637 6638
+ 3503 1
+ 488 8
= 6640 6641
all 6642
spec 23 69 644
spec 6643 70 6644
spec 6639 17 6645
subst 6625 6627 6578 6636 6646
= 6620 1484
refl 6618
law 6649
subst 6648 68 71 644 6650
subst 6621 6622 6578 6647 6651
mulS 17 8
law 6653
subst 6617 6618 6578 6652 6654
= 6613 386
refl 6577
law 6657
subst 6656 5436 9 5454 6658
subst 6614 6615 6578 6655 6659
intro 6660
gen 6661
mp 6581 6612 6662
gen 6663
gen 6664
mp 75 6576 6665
intro 6666
* 182 5
= 210 6668
imp 65 6669
all 6670
* 1 0
= 6672 48
ind 65
= 4678 1
= 1 3440
spec 49 1 644
refl 48
law 6678
subst 6676 48 0 6677 6679
mul0 1
law 6681
subst 6675 0 48 6680 6682
mp 6673 6674 6683
= 5212 1
+ 59 5
+ 69 17
= 6687 1
+ 64 5
* 6 17
= 1 6690
spec 62 1 644
spec 61 5 6692
refl 6668
law 6694
subst 6691 6668 6689 6693 6695
= 6687 42
refl 6686
law 6698
subst 6697 59 64 644 6699
subst 6688 6689 6668 6696 6700
mulS 5 1
law 6702
subst 6685 6686 6668 6701 6703
intro 6704
gen 6705
mp 6671 6684 6706
gen 6707
mp 67 6667 6708
intro 6709
* 6 182
+ 210 182
= 6711 6712
imp 61 6713
all 6714
+ 6672 0
= 4872 6716
ind 61
= 4876 1
+ 4678 0
= 1 6720
add0 6672
law 6722
refl 6716
law 6724
subst 6721 6716 6672 6723 6725
= 1 4678
refl 6672
law 6728
subst 6727 6672 0 6682 6729
subst 745 6672 6716 6726 6730
subst 6719 0 6716 6731 4880
mp 6717 6718 6732
* 157 6
= 6734 1
+ 3804 157
= 6736 1
+ 60 6
+ 69 5
+ 6739 157
= 6740 1
+ 60 5
s 6742
+ 6739 17
s 6744
= 6745 1
+ 6686 1
s 6747
+ 6687 5
s 6749
= 6750 1
+ 6686 182
+ 6687 6
= 6753 5715
= 1 5212
refl 210
law 6756
subst 6755 210 6686 6703 6757
refl 6752
law 6759
subst 6754 6686 210 6758 6760
= 1 6753
addS 6686 1
law 6763
subst 6762 6752 6748 6764 6760
subst 6751 6752 6712 6761 6765
= 6745 182
+ 6739 1
+ 327 5
= 6768 6769
+ 3428 1
+ 353 5
= 6771 6772
all 6773
spec 29 59 644
spec 6774 1 6775
spec 6770 5 6776
refl 6743
law 6778
subst 6767 6742 6747 6777 6779
subst 6746 6748 6712 6766 6780
addS 60 5
law 6782
subst 6741 6743 6712 6781 6783
= 6736 5719
subst 6785 58 60 644 5007
subst 6737 6738 6712 6784 6786
mulS 6 1
law 6788
subst 6735 5005 6712 6787 6789
intro 6790
gen 6791
mp 6715 6733 6792
gen 6793
mp 63 6710 6794
intro 6795
* 51 182
= 6797 182
imp 56 6798
all 6799
* 51 0
= 6801 0
ind 56
mul0 51
law 6804
mp 6802 6803 6805
* 51 6
= 6807 1
+ 55 51
+ 1071 51
= 6810 1
+ 55 0
s 6812
+ 1071 0
s 6814
= 6815 1
s 55
s 1071
= 6818 182
refl 6817
law 6820
subst 6819 55 1 644 6821
= 6815 182
add0 55
law 6824
refl 6813
law 6826
subst 6823 6812 55 6825 6827
subst 6816 6817 182 6822 6828
addS 55 0
law 6830
subst 6811 6813 182 6829 6831
mulS 51 1
law 6833
subst 6808 6809 182 6832 6834
intro 6835
gen 6836
mp 6800 6806 6837
mp 57 6796 6838
intro 6839
= 1017 1
+ 6672 1
+ 4678 5
= 6843 1
= 6843 13
refl 6842
law 6846
subst 6845 6672 0 6682 6847
subst 6844 2 1 3437 6848
mulS 1 0
law 6850
subst 6841 6842 1 6849 6851
gen 6852
mp 54 6840 6853
intro 6854
* 0 182
= 6856 0
imp 49 6857
all 6858
* 0 0
= 6860 0
ind 49
mul0 0
law 6863
mp 6861 6862 6864
* 0 6
= 6866 1
+ 48 0
+ 3440 0
= 6869 1
add0 48
law 6871
subst 6870 48 0 644 6872
mulS 0 1
law 6874
subst 6867 6868 0 6873 6875
intro 6876
gen 6877
mp 6859 6865 6878
mp 50 6855 6879
intro 6880
= 102 25
imp 6882 625
= 117 8
imp 6884 3522
all 6885
spec 40 17 644
spec 6886 5 6887
spec 6883 1 6888
= 124 1
= 5789 1
spec 14 5 1892
subst 6891 13 8 6892 644
subst 6890 42 8 6893 5825
mp 36 6889 6894
intro 6895
gen 6896
gen 6897
gen 6898
mp 47 6881 6899
intro 6900
+ 17 182
= 6902 5436
imp 6903 37
imp 38 6904
all 6905
= 1996 1994
imp 6907 93
ind 38
subst 6515 1994 1 2000 644
subst 505 1996 1 6910 5733
intro 6911
mp 6908 6909 6912
= 5784 9
inj 25 8
law 6915
+ 101 6
= 6917 1
subst 6918 5436 9 5454 644
= 1 6917
addS 17 1
law 6921
refl 6902
law 6923
subst 6920 6902 5784 6922 6924
subst 5787 6902 9 6919 6925
mp 6914 6916 6926
mp 36 644 6927
intro 6928
intro 6929
gen 6930
mp 6906 6913 6931
gen 6932
gen 6933
mp 41 6901 6934
intro 6935
+ 101 18
= 6937 1
+ 6537 5
= 6939 1
+ 6346 1
+ 17 101
+ 6942 1
+ 17 102
= 6943 6944
spec 1219 17 1220
spec 6945 1 6946
= 6939 13
spec 1485 5 1486
refl 19
law 6950
subst 6948 18 6346 6949 6951
subst 6940 6941 31 6947 6952
= 1 6939
+ 6537 1
+ 101 25
= 6955 6956
spec 1502 5 1503
spec 6957 1 6958
subst 6954 19 20 6959 6951
subst 6938 19 31 6953 6960
gen 6961
gen 6962
gen 6963
mp 35 6936 6964
intro 6965
+ 17 13
+ 124 17
= 1 6968
spec 1502 1 1503
spec 1218 5 6970
refl 26
law 6972
subst 6969 26 6967 6971 6973
= 6937 102
refl 20
law 6976
subst 6975 8 13 5741 6977
subst 6938 6967 26 6974 6978
subst 6940 20 26 6979 6959
gen 6980
gen 6981
gen 6982
mp 30 6966 6983
intro 6984
+ 18 182
+ 17 5436
= 6986 6987
imp 21 6988
all 6989
+ 8 0
+ 5 1994
= 6991 6992
ind 21
+ 18 0
= 6995 1
= 18 25
= 1 1996
refl 1994
law 6999
subst 6998 1994 1 2000 7000
refl 8
law 7002
subst 6997 1 1994 7001 7003
add0 8
law 7005
subst 6996 8 6992 7004 7006
mp 6993 6994 7007
+ 6537 6
= 7009 1
s 19
s 6939
= 7012 1
s 20
s 6937
= 7015 1
+ 17 9
+ 101 5449
= 7018 102
refl 7017
law 7020
subst 7019 9 5436 5457 7021
= 1 7018
addS 17 8
law 7024
subst 7023 7017 7014 7025 7021
subst 7016 7017 6987 7022 7026
= 7012 182
refl 7011
law 7029
subst 7028 19 20 644 7030
subst 7013 7014 6987 7027 7031
addS 18 1
law 7033
subst 7010 7011 6987 7032 7034
intro 7035
gen 7036
mp 6990 7008 7037
gen 7038
gen 7039
mp 24 6985 7040
intro 7041
+ 182 5
= 5436 7043
imp 14 7044
all 7045
= 1994 2
ind 14
+ 0 5
= 1 7049
refl 2
law 7051
subst 7050 2 1 3437 7052
subst 6513 1 2 7053 2000
mp 7047 7048 7054
s 13
+ 6 17
= 1 7057
spec 11 1 644
spec 10 5 7059
refl 7043
law 7061
subst 7058 7043 7056 7060 7062
= 5449 182
refl 9
law 7065
subst 7064 8 13 644 7066
subst 5450 7056 7043 7063 7067
subst 5727 9 7043 7068 5454
intro 7069
gen 7070
mp 7046 7055 7071
gen 7072
mp 16 7042 7073
intro 7074
+ 6 182
s 5436
= 7076 7077
imp 10 7078
all 7079
+ 182 0
= 7081 1995
ind 10
+ 6 0
= 7084 1
subst 5670 1 1994 7001 5690
add0 182
law 7087
subst 7085 182 1995 7086 7088
mp 7082 7083 7089
+ 157 6
= 7091 1
s 7
s 5728
= 7094 1
s 9
s 5449
= 7097 182
refl 7096
law 7099
subst 7098 9 5436 5457 7100
= 7094 182
refl 7093
law 7103
subst 7102 7 9 644 7104
subst 7095 7096 7077 7101 7105
addS 6 1
law 7107
subst 7092 7093 7077 7106 7108
intro 7109
gen 7110
mp 7080 7090 7111
gen 7112
mp 12 7075 7113
intro 7114
+ 0 182
= 7116 182
imp 3 7117
all 7118
+ 0 0
= 7120 0
ind 3
add0 0
law 7123
mp 7121 7122 7124
+ 0 6
= 7126 1
s 2
s 7049
= 7129 182
refl 7128
law 7131
subst 7130 2 1 644 7132
addS 0 1
law 7134
subst 7127 7128 182 7133 7135
intro 7136
gen 7137
mp 7119 7125 7138
mp 4 7115 7139"
run_cmd PeanisMeta.Checked.install ``target ``certificate `CWSignedReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ CWSignedKernel.Derives .pa [] target :=
  (CWSignedKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : CWSignedKernel.Env) : CWSignedKernel.Holds ρ target :=
  CWSignedKernel.accept_sound verified ρ
theorem paConsistent : ¬ CWSignedKernel.Derives .pa [] .bot := CWSignedKernel.consistent .pa
theorem exportedNegative :
    (((((((0 = 0) → ((((0 = 0) → ((0 = 0) → False)) → False) → False)) → False) → False) → (((((0 = (Nat.succ 0)) → ((0 = (((Nat.succ (Nat.succ 0)) * 0) + (Nat.succ 0))) → False)) → False) → False) → (((0 = (Nat.succ (Nat.succ 0))) → ((0 = (((Nat.succ (Nat.succ 0)) * 0) + (Nat.succ (Nat.succ 0)))) → False)) → False))) → ((((∀ n0 : Nat, ((((((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) = 0) → (((((Nat.succ 0) = 0) → ((n0 = 0) → False)) → False) → False)) → False) → False) → ((((((Nat.succ 0) = (Nat.succ 0)) → (((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) → False)) → False) → False) → ((((Nat.succ 0) = (Nat.succ (Nat.succ 0))) → (((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False)))) → ((((∀ n0 : Nat, ((((((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ (Nat.succ 0))) = 0) → (((((Nat.succ (Nat.succ 0)) = 0) → ((n0 = 0) → False)) → False) → False)) → False) → False) → ((((((Nat.succ (Nat.succ 0)) = (Nat.succ 0)) → (((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ (Nat.succ 0))) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) → False)) → False) → False) → ((((Nat.succ (Nat.succ 0)) = (Nat.succ (Nat.succ 0))) → (((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ (Nat.succ 0))) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ (Nat.succ 0)))) → False)) → False)))) → ((((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, ((((((n0 = 0) → ((((n1 = 0) → ((n2 = 0) → False)) → False) → False)) → False) → False) → (((((n1 = (Nat.succ 0)) → ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → False) → (((n1 = (Nat.succ (Nat.succ 0))) → ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ (Nat.succ 0)))) → False)) → False))) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((n0 = 0) → ((((n1 = 0) → ((n2 = 0) → False)) → False) → False)) → False) → False) → (((((n1 = (Nat.succ 0)) → ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0))) → False)) → False) → False) → (((n1 = (Nat.succ (Nat.succ 0))) → ((n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ (Nat.succ 0)))) → False)) → False))) → ((((((n0 = 0) → ((((n3 = 0) → ((n4 = 0) → False)) → False) → False)) → False) → False) → (((((n3 = (Nat.succ 0)) → ((n0 = (((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0))) → False)) → False) → False) → (((n3 = (Nat.succ (Nat.succ 0))) → ((n0 = (((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ (Nat.succ 0)))) → False)) → False))) → (((n1 = n3) → ((n2 = n4) → False)) → False)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((n0 = 0) → ((((n2 = 0) → ((n3 = 0) → False)) → False) → False)) → False) → False) → (((((n2 = (Nat.succ 0)) → ((n0 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False) → False) → (((n2 = (Nat.succ (Nat.succ 0))) → ((n0 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ (Nat.succ 0)))) → False)) → False))) → ((((((n1 = 0) → ((((n2 = 0) → ((n3 = 0) → False)) → False) → False)) → False) → False) → (((((n2 = (Nat.succ 0)) → ((n1 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))) → False)) → False) → False) → (((n2 = (Nat.succ (Nat.succ 0))) → ((n1 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ (Nat.succ 0)))) → False)) → False))) → (n0 = n1))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  CWSignedKernel.export_negative verified CWSignedKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((((0 = 0) ∧ ((0 = 0) ∧ (0 = 0))) → False) → ((((0 = (Nat.succ 0)) ∧ (0 = (((Nat.succ (Nat.succ 0)) * 0) + (Nat.succ 0)))) → False) → ((0 = (Nat.succ (Nat.succ 0))) ∧ (0 = (((Nat.succ (Nat.succ 0)) * 0) + (Nat.succ (Nat.succ 0))))))) ∧ ((∀ n0 : Nat, (((((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) = 0) ∧ (((Nat.succ 0) = 0) ∧ (n0 = 0))) → False) → (((((Nat.succ 0) = (Nat.succ 0)) ∧ ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)))) → False) → (((Nat.succ 0) = (Nat.succ (Nat.succ 0))) ∧ ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ (Nat.succ 0)))))))) ∧ ((∀ n0 : Nat, (((((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ (Nat.succ 0))) = 0) ∧ (((Nat.succ (Nat.succ 0)) = 0) ∧ (n0 = 0))) → False) → (((((Nat.succ (Nat.succ 0)) = (Nat.succ 0)) ∧ ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ (Nat.succ 0))) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)))) → False) → (((Nat.succ (Nat.succ 0)) = (Nat.succ (Nat.succ 0))) ∧ ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ (Nat.succ 0))) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ (Nat.succ 0)))))))) ∧ ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, ((((n0 = 0) ∧ ((n1 = 0) ∧ (n2 = 0))) → False) → ((((n1 = (Nat.succ 0)) ∧ (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → False) → ((n1 = (Nat.succ (Nat.succ 0))) ∧ (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ (Nat.succ 0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((n0 = 0) ∧ ((n1 = 0) ∧ (n2 = 0))) → False) → ((((n1 = (Nat.succ 0)) ∧ (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ 0)))) → False) → ((n1 = (Nat.succ (Nat.succ 0))) ∧ (n0 = (((Nat.succ (Nat.succ 0)) * n2) + (Nat.succ (Nat.succ 0))))))) → (((((n0 = 0) ∧ ((n3 = 0) ∧ (n4 = 0))) → False) → ((((n3 = (Nat.succ 0)) ∧ (n0 = (((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0)))) → False) → ((n3 = (Nat.succ (Nat.succ 0))) ∧ (n0 = (((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ (Nat.succ 0))))))) → ((n1 = n3) ∧ (n2 = n4))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 = 0) ∧ ((n2 = 0) ∧ (n3 = 0))) → False) → ((((n2 = (Nat.succ 0)) ∧ (n0 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)))) → False) → ((n2 = (Nat.succ (Nat.succ 0))) ∧ (n0 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ (Nat.succ 0))))))) → (((((n1 = 0) ∧ ((n2 = 0) ∧ (n3 = 0))) → False) → ((((n2 = (Nat.succ 0)) ∧ (n1 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)))) → False) → ((n2 = (Nat.succ (Nat.succ 0))) ∧ (n1 = (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ (Nat.succ 0))))))) → (n0 = n1)))))))))))) :=
  CWSignedKernel.export_correct verified CWSignedKernel.emptyEnv em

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
end CWSignedReplay
