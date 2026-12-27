-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact AtomIndexReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace AtomIndexKernel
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

end AtomIndexKernel



namespace AtomIndexKernel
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

end AtomIndexKernel



namespace AtomIndexKernel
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

end AtomIndexKernel



namespace AtomIndexKernel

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

end AtomIndexKernel



namespace AtomIndexKernel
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

end AtomIndexKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace AtomIndexKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``AtomIndexKernel.Term.var
  | "z" => some ``AtomIndexKernel.Term.zero
  | "s" => some ``AtomIndexKernel.Term.succ
  | "+" => some ``AtomIndexKernel.Term.add
  | "*" => some ``AtomIndexKernel.Term.mul
  | "bot" => some ``AtomIndexKernel.Form.bot
  | "=" => some ``AtomIndexKernel.Form.eq
  | "in" => some ``AtomIndexKernel.Form.mem
  | "imp" => some ``AtomIndexKernel.Form.imp
  | "all" => some ``AtomIndexKernel.Form.allN
  | "allS" => some ``AtomIndexKernel.Form.allS
  | "refl" => some ``AtomIndexKernel.Law.refl
  | "inj" => some ``AtomIndexKernel.Law.injective
  | "nz" => some ``AtomIndexKernel.Law.nonzero
  | "add0" => some ``AtomIndexKernel.Law.addZero
  | "addS" => some ``AtomIndexKernel.Law.addSucc
  | "mul0" => some ``AtomIndexKernel.Law.mulZero
  | "mulS" => some ``AtomIndexKernel.Law.mulSucc
  | "?" => some ``AtomIndexKernel.Proof.hole
  | "hyp" => some ``AtomIndexKernel.Proof.hyp
  | "law" => some ``AtomIndexKernel.Proof.law
  | "intro" => some ``AtomIndexKernel.Proof.intro
  | "mp" => some ``AtomIndexKernel.Proof.app
  | "dne" => some ``AtomIndexKernel.Proof.dne
  | "gen" => some ``AtomIndexKernel.Proof.genN
  | "genS" => some ``AtomIndexKernel.Proof.genS
  | "spec" => some ``AtomIndexKernel.Proof.specN
  | "specS" => some ``AtomIndexKernel.Proof.specS
  | "subst" => some ``AtomIndexKernel.Proof.subst
  | "ind" => some ``AtomIndexKernel.Proof.ind
  | "comp" => some ``AtomIndexKernel.Proof.comp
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

end AtomIndexKernel.Export



namespace AtomIndexMeta.Direct
open AtomIndexKernel Lean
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
  | term (t : AtomIndexKernel.Term)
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

def termM : AtomIndexKernel.Term → M Expr
  | .var n => do aM ``AtomIndexKernel.Term.var #[← natM n]
  | .zero => cM ``AtomIndexKernel.Term.zero
  | .succ x => do aM ``AtomIndexKernel.Term.succ #[← termM x]
  | .add x y => do aM ``AtomIndexKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``AtomIndexKernel.Term.mul #[← termM x,← termM y]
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

end AtomIndexMeta.Direct

open AtomIndexKernel Lean
namespace AtomIndexMeta.Checked
open AtomIndexMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (AtomIndexKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : AtomIndexKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : AtomIndexKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end AtomIndexMeta.Checked

namespace AtomIndexMeta.Checked
open AtomIndexKernel Lean Direct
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
end AtomIndexMeta.Checked



namespace AtomIndexReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : AtomIndexKernel.Form :=
  peanis_table% "v n1
+ 0 0
z
* 2 0
s 2
s 4
v n0
* 5 6
+ 3 7
+ 1 8
+ 6 6
* 5 0
* 2 6
+ 11 12
+ 10 13
= 9 14
all 15
all 16
v n2
+ 18 0
v n3
+ 20 6
+ 19 21
+ 21 19
= 22 23
all 24
all 25
all 26
all 27
+ 18 6
+ 20 0
+ 29 30
+ 30 29
= 31 32
all 33
all 34
all 35
all 36
= 32 31
all 38
all 39
all 40
all 41
+ 0 18
+ 43 21
+ 6 20
+ 45 19
= 44 46
all 47
all 48
all 49
all 50
* 5 20
* 2 18
+ 52 53
+ 54 13
* 2 30
* 5 29
+ 56 57
+ 55 58
* 2 20
* 5 18
+ 60 61
+ 62 8
* 5 30
* 2 29
+ 64 65
+ 63 66
= 59 67
all 68
all 69
all 70
all 71
+ 54 8
* 2 21
* 5 19
+ 74 75
+ 73 76
+ 62 13
* 5 21
* 2 19
+ 79 80
+ 78 81
= 77 82
all 83
all 84
all 85
all 86
+ 54 4
+ 13 4
+ 88 89
+ 30 4
* 2 91
+ 29 2
* 5 93
+ 92 94
+ 90 95
+ 62 2
+ 8 2
+ 97 98
* 5 91
* 2 93
+ 100 101
+ 99 102
= 96 103
all 104
all 105
all 106
all 107
+ 88 98
+ 109 76
+ 97 89
+ 111 81
= 110 112
all 113
all 114
all 115
all 116
bot
imp 117 118
imp 108 119
imp 120 118
imp 121 118
imp 87 122
imp 123 118
imp 124 118
imp 72 125
imp 126 118
imp 127 118
imp 51 128
imp 129 118
imp 130 118
imp 42 131
imp 132 118
imp 133 118
imp 37 134
imp 135 118
imp 136 118
imp 28 137
imp 138 118
imp 139 118
imp 17 140
imp 141 118"
noncomputable def certificate : AtomIndexKernel.Proof :=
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
s 0
* 39 1
= 40 1
all 41
* 6 1
* 5 1
+ 44 1
= 43 45
all 46
all 47
* 1 5
= 44 49
all 50
all 51
* 17 8
* 17 5
* 17 1
+ 54 55
= 53 56
all 57
all 58
all 59
* 18 1
+ 55 44
= 61 62
all 63
all 64
all 65
+ 5 5
* 0 5
s 39
* 69 1
+ 68 70
+ 67 71
+ 1 1
* 69 5
+ 74 36
+ 73 75
= 72 76
all 77
all 78
v n3
+ 80 1
+ 18 81
+ 81 18
= 82 83
all 84
all 85
all 86
all 87
+ 80 5
+ 25 89
+ 89 25
= 90 91
all 92
all 93
all 94
all 95
= 91 90
all 97
all 98
all 99
all 100
+ 5 17
+ 102 81
+ 1 80
+ 104 18
= 103 105
all 106
all 107
all 108
all 109
* 69 80
* 0 17
+ 111 112
+ 113 75
* 0 89
* 69 25
+ 115 116
+ 114 117
* 0 80
* 69 17
+ 119 120
+ 121 71
* 69 89
* 0 25
+ 123 124
+ 122 125
= 118 126
all 127
all 128
all 129
all 130
+ 113 71
* 0 81
* 69 18
+ 133 134
+ 132 135
+ 121 75
* 69 81
* 0 18
+ 138 139
+ 137 140
= 136 141
all 142
all 143
all 144
all 145
+ 113 39
+ 75 39
+ 147 148
+ 89 39
* 0 150
+ 25 0
* 69 152
+ 151 153
+ 149 154
+ 121 0
+ 71 0
+ 156 157
* 69 150
* 0 152
+ 159 160
+ 158 161
= 155 162
all 163
all 164
all 165
all 166
+ 147 157
+ 168 135
+ 156 148
+ 170 140
= 169 171
all 172
all 173
all 174
all 175
bot
imp 176 177
imp 167 178
imp 179 177
imp 180 177
imp 146 181
imp 182 177
imp 183 177
imp 131 184
imp 185 177
imp 186 177
imp 110 187
imp 188 177
imp 189 177
imp 101 190
imp 191 177
imp 192 177
imp 96 193
imp 194 177
imp 195 177
imp 88 196
imp 197 177
hyp
+ 17 17
+ 112 70
+ 200 201
+ 120 36
+ 73 203
= 202 204
spec 78 5 199
spec 205 1 206
gen 207
gen 208
mp 79 199 209
+ 80 17
v n4
+ 212 1
+ 211 213
+ 213 211
= 214 215
+ 212 5
v n5
+ 218 1
+ 217 219
+ 219 217
= 220 221
all 222
v n6
+ 224 1
+ 18 225
+ 225 18
= 226 227
all 228
all 229
spec 87 80 199
spec 230 17 231
spec 223 5 232
spec 216 1 233
gen 234
gen 235
gen 236
gen 237
mp 88 199 238
+ 212 17
+ 81 240
+ 240 81
= 241 242
+ 218 5
+ 213 244
+ 244 213
= 245 246
all 247
+ 224 5
+ 25 249
+ 249 25
= 250 251
all 252
all 253
spec 95 80 199
spec 254 17 255
spec 248 5 256
spec 243 1 257
gen 258
gen 259
gen 260
gen 261
mp 96 199 262
= 242 241
= 246 245
all 265
= 251 250
all 267
all 268
spec 100 80 199
spec 269 17 270
spec 266 5 271
spec 264 1 272
gen 273
gen 274
gen 275
gen 276
mp 101 199 277
+ 17 80
+ 279 213
+ 1 212
+ 281 211
= 280 282
+ 5 212
+ 284 219
+ 1 218
+ 286 217
= 285 287
all 288
+ 102 225
+ 1 224
+ 291 18
= 290 292
all 293
all 294
spec 109 80 199
spec 295 17 296
spec 289 5 297
spec 283 1 298
gen 299
gen 300
gen 301
gen 302
mp 110 199 303
* 69 212
+ 305 119
+ 306 203
* 0 240
+ 308 138
+ 307 309
* 0 212
+ 311 111
+ 312 201
* 69 240
+ 314 133
+ 313 315
= 310 316
* 69 218
+ 318 311
+ 319 75
* 0 244
* 69 213
+ 321 322
+ 320 323
* 0 218
+ 325 305
+ 326 71
* 69 244
* 0 213
+ 328 329
+ 327 330
= 324 331
all 332
* 69 224
+ 334 112
+ 335 75
* 0 249
+ 337 116
+ 336 338
* 0 224
+ 340 120
+ 341 71
* 69 249
+ 343 124
+ 342 344
= 339 345
all 346
all 347
spec 130 80 199
spec 348 17 349
spec 333 5 350
spec 317 1 351
gen 352
gen 353
gen 354
gen 355
mp 131 199 356
+ 306 201
* 69 211
+ 329 359
+ 358 360
+ 312 203
* 0 211
+ 322 363
+ 362 364
= 361 365
+ 319 71
* 0 219
* 69 217
+ 368 369
+ 367 370
+ 326 75
* 69 219
* 0 217
+ 373 374
+ 372 375
= 371 376
all 377
+ 335 71
* 0 225
+ 380 134
+ 379 381
+ 341 75
* 69 225
+ 384 139
+ 383 385
= 382 386
all 387
all 388
spec 145 80 199
spec 389 17 390
spec 378 5 391
spec 366 1 392
gen 393
gen 394
gen 395
gen 396
mp 146 199 397
+ 306 39
+ 203 39
+ 399 400
+ 240 39
* 0 402
+ 81 0
* 69 404
+ 403 405
+ 401 406
+ 312 0
+ 201 0
+ 408 409
* 69 402
* 0 404
+ 411 412
+ 410 413
= 407 414
+ 319 39
+ 416 148
+ 244 39
* 0 418
+ 213 0
* 69 420
+ 419 421
+ 417 422
+ 326 0
+ 424 157
* 69 418
* 0 420
+ 426 427
+ 425 428
= 423 429
all 430
+ 335 39
+ 432 148
+ 249 39
* 0 434
+ 435 153
+ 433 436
+ 341 0
+ 438 157
* 69 434
+ 440 160
+ 439 441
= 437 442
all 443
all 444
spec 166 80 199
spec 445 17 446
spec 431 5 447
spec 415 1 448
gen 449
gen 450
gen 451
gen 452
mp 167 199 453
+ 399 409
+ 455 360
+ 408 400
+ 457 364
= 456 458
+ 416 157
+ 460 370
+ 424 148
+ 462 375
= 461 463
all 464
+ 432 157
+ 466 381
+ 438 148
+ 468 385
= 467 469
all 470
all 471
spec 175 80 199
spec 472 17 473
spec 465 5 474
spec 459 1 475
gen 476
gen 477
gen 478
gen 479
mp 176 454 480
intro 481
mp 180 398 482
intro 483
mp 183 357 484
intro 485
mp 186 304 486
intro 487
mp 189 278 488
intro 489
mp 192 263 490
intro 491
mp 195 239 492
intro 493
mp 198 210 494
intro 495
intro 496
+ 112 74
+ 498 0
+ 399 499
+ 374 359
+ 500 501
= 502 1
+ 80 80
+ 17 504
+ 17 505
+ 5 506
+ 5 507
+ 1 508
+ 1 509
+ 39 510
+ 120 68
+ 512 39
+ 408 513
+ 369 363
+ 514 515
= 1 516
= 516 1
+ 5 200
+ 5 519
+ 39 520
+ 1 504
+ 1 522
+ 521 523
+ 39 506
+ 212 212
+ 5 526
+ 5 527
+ 525 528
= 529 1
+ 520 523
+ 39 531
+ 506 528
+ 39 533
+ 39 1
= 534 535
= 533 1
+ 1 507
+ 1 538
+ 5 539
+ 80 526
+ 80 541
+ 17 542
+ 5 543
+ 5 544
+ 17 545
= 546 1
+ 5 538
+ 1 548
+ 17 544
+ 5 550
= 551 8
+ 80 8
+ 5 81
= 553 554
all 555
spec 34 5 199
spec 556 1 557
spec 32 507 558
refl 549
law 560
subst 552 548 509 559 561
spec 32 538 558
subst 547 549 510 562 563
+ 519 523
+ 5 565
+ 505 528
+ 17 567
= 568 25
= 567 1
+ 1 506
+ 1 571
+ 5 572
+ 5 542
+ 5 574
+ 17 575
= 576 1
+ 5 571
+ 1 578
+ 17 574
+ 5 580
= 581 8
spec 32 506 558
refl 579
law 584
subst 582 578 538 583 585
spec 32 571 558
subst 577 579 539 586 587
+ 200 523
+ 5 589
+ 504 528
+ 17 591
= 592 25
= 591 1
+ 1 505
+ 1 595
+ 17 596
+ 5 541
+ 5 598
+ 80 599
= 600 1
+ 17 595
+ 1 602
+ 80 598
+ 5 604
= 605 8
+ 212 8
+ 5 213
= 607 608
all 609
spec 34 17 199
spec 610 1 611
spec 555 505 612
refl 603
law 614
subst 606 602 571 613 615
spec 555 595 612
subst 601 603 572 616 617
+ 17 523
+ 17 619
+ 80 528
+ 80 621
= 622 81
= 621 1
+ 17 522
+ 1 625
+ 80 527
+ 5 627
= 628 8
spec 555 504 612
refl 626
law 631
subst 629 625 595 630 632
spec 555 522 612
subst 624 626 596 633 634
refl 620
law 636
subst 623 619 596 635 637
+ 504 1
+ 80 81
= 639 640
+ 217 1
= 642 607
all 643
spec 23 17 199
spec 644 17 645
spec 641 523 646
subst 594 620 597 638 647
subst 594 597 572 618 648
refl 590
law 650
subst 593 589 572 649 651
+ 505 1
+ 17 639
= 653 654
+ 89 1
= 656 553
all 657
spec 23 5 199
spec 658 200 659
spec 655 523 660
subst 570 590 573 652 661
subst 570 573 539 588 662
refl 566
law 664
subst 569 565 539 663 665
+ 506 1
+ 17 653
= 667 668
spec 658 519 659
spec 669 523 670
subst 537 566 540 666 671
subst 537 540 510 564 672
refl 532
law 674
subst 536 531 510 673 675
+ 525 1
+ 39 667
= 677 678
+ 39 5
+ 680 1
+ 39 8
= 681 682
all 683
spec 23 39 199
spec 684 520 685
spec 679 523 686
subst 530 532 511 676 687
+ 521 140
+ 525 515
= 690 677
= 515 1
+ 523 0
add0 523
law 694
+ 523 139
+ 528 363
+ 528 1
= 697 698
= 363 1
* 0 102
spec 37 102 199
= 363 36
= 81 104
spec 15 17 199
spec 704 5 705
refl 139
law 707
subst 703 18 102 706 708
subst 700 701 0 702 709
refl 696
law 711
subst 699 139 0 710 712
+ 1 363
= 515 714
= 369 1
+ 39 39
* 717 104
* 717 284
= 719 1
+ 104 104
+ 284 284
= 722 1
+ 80 104
+ 1 724
+ 212 284
+ 5 726
= 727 8
+ 218 8
+ 5 219
= 729 730
all 731
spec 34 80 199
spec 732 1 733
spec 609 80 734
refl 725
law 736
subst 728 724 522 735 737
+ 284 1
= 739 608
spec 23 1 199
spec 22 80 741
spec 740 104 742
subst 723 725 523 738 743
* 39 104
+ 745 745
* 39 284
+ 747 747
= 748 1
+ 104 745
+ 284 747
= 751 739
= 747 1
* 39 80
+ 40 754
* 39 5
* 39 212
+ 756 757
= 758 1
+ 1 754
+ 5 757
= 761 8
spec 41 80 199
refl 760
law 764
subst 762 754 80 763 765
+ 1 757
= 758 767
spec 41 1 199
refl 755
law 770
subst 768 40 1 769 771
subst 759 760 104 766 772
* 39 8
+ 756 40
= 774 775
all 776
spec 59 39 199
spec 777 1 778
spec 776 80 779
subst 753 755 104 773 780
refl 750
law 782
subst 752 745 104 781 783
+ 1 747
= 748 785
refl 746
law 787
subst 786 745 104 781 788
subst 749 750 721 784 789
* 717 1
+ 40 40
= 791 792
* 680 1
+ 40 44
= 794 795
all 796
spec 65 39 199
spec 797 39 798
spec 793 104 799
subst 720 746 721 790 800
subst 720 721 523 744 801
* 717 81
* 717 217
= 804 791
= 213 281
spec 15 80 199
spec 806 1 807
refl 803
law 809
subst 805 81 104 808 810
* 1 217
= 369 812
= 1 717
= 717 1
+ 39 0
s 816
s 1
= 817 818
add0 39
law 820
refl 817
law 822
subst 819 816 39 821 823
addS 39 0
law 825
subst 815 817 69 824 826
refl 717
law 828
subst 814 717 69 827 829
refl 138
law 831
subst 813 69 717 830 832
subst 716 803 718 811 833
subst 716 718 523 802 834
refl 140
law 836
subst 715 138 523 835 837
subst 692 696 693 713 838
subst 692 693 523 695 839
refl 689
law 841
subst 691 140 523 840 842
+ 1 515
= 516 844
= 514 1
+ 39 67
+ 200 847
+ 39 200
+ 504 849
= 850 1
+ 5 102
+ 39 852
+ 17 853
+ 17 279
+ 39 855
+ 80 856
= 857 1
+ 17 852
+ 39 859
+ 80 855
+ 39 861
= 862 535
= 861 1
+ 17 102
+ 5 865
+ 80 279
+ 17 867
= 868 25
+ 80 25
+ 17 81
= 870 871
spec 610 5 611
spec 872 17 873
refl 866
law 875
subst 869 865 519 874 876
spec 872 102 873
subst 864 866 520 877 878
refl 860
law 880
subst 863 859 520 879 881
+ 80 535
+ 39 81
= 883 884
spec 610 39 611
spec 885 852 886
subst 858 860 521 882 887
+ 17 847
+ 17 889
+ 80 849
+ 80 891
= 892 81
= 891 1
+ 17 67
+ 39 895
+ 80 200
+ 39 897
= 898 535
= 897 1
+ 5 18
+ 17 211
= 902 25
refl 901
law 904
subst 903 18 102 706 905
spec 872 5 873
subst 900 901 852 906 907
refl 896
law 909
subst 899 895 852 908 910
spec 885 67 886
subst 894 896 853 911 912
refl 890
law 914
subst 893 889 853 913 915
spec 641 847 646
subst 851 890 854 916 917
subst 851 854 521 888 918
+ 200 148
+ 504 513
= 921 639
= 513 1
+ 67 39
+ 200 39
= 925 1
+ 5 680
+ 17 535
+ 39 25
= 928 929
spec 556 39 557
spec 930 5 931
+ 5 39
+ 5 933
+ 17 39
+ 17 935
= 936 25
+ 1 17
= 25 938
spec 15 5 199
spec 939 39 940
refl 934
law 942
subst 937 933 680 941 943
+ 200 1
+ 17 25
= 945 946
spec 658 5 659
spec 947 39 948
subst 926 934 927 944 949
subst 926 927 847 932 950
+ 1 39
= 513 952
= 512 1
+ 67 0
add0 67
law 956
+ 67 36
+ 200 68
= 959 945
spec 37 1 199
refl 958
law 962
subst 960 36 0 961 963
+ 1 68
= 512 965
= 120 1
* 717 5
* 717 17
= 969 1
+ 756 756
* 39 17
+ 972 972
= 973 1
+ 5 756
+ 17 972
= 976 25
spec 41 5 199
refl 975
law 979
subst 977 756 5 978 980
+ 1 972
= 973 982
refl 971
law 984
subst 983 756 5 978 985
subst 974 975 67 981 986
spec 793 5 799
subst 970 971 67 987 988
* 1 17
= 120 990
refl 74
law 992
subst 991 69 717 830 993
subst 967 968 67 989 994
refl 75
law 996
subst 966 74 67 995 997
subst 954 958 955 964 998
subst 954 955 67 957 999
refl 148
law 1001
subst 953 75 67 1000 1002
subst 923 924 847 951 1003
refl 920
law 1005
subst 922 148 847 1004 1006
+ 1 513
= 514 1008
= 408 1
+ 200 0
add0 200
law 1012
+ 1 0
= 408 1014
= 312 1
+ 0 200
spec 3 200 199
+ 0 120
+ 0 111
= 1020 2
= 111 1
* 717 80
= 1023 1
+ 754 754
= 1025 1
+ 80 754
= 1027 81
spec 41 17 199
refl 976
law 1030
subst 1028 972 17 1029 1031
= 1025 760
refl 973
law 1034
subst 1033 972 17 1029 1035
subst 1026 976 200 1032 1036
spec 793 17 799
subst 1024 973 200 1037 1038
* 1 80
= 111 1040
refl 120
law 1042
subst 1041 69 717 830 1043
subst 1022 969 200 1039 1044
refl 1019
law 1046
subst 1021 120 200 1045 1047
+ 1 111
= 312 1049
spec 37 80 199
refl 121
law 1052
subst 1050 119 0 1051 1053
subst 1016 1019 1017 1048 1054
subst 1016 1017 200 1018 1055
refl 156
law 1057
subst 1015 121 200 1056 1058
subst 1010 1011 200 1013 1059
refl 170
law 1061
subst 1009 156 200 1060 1062
subst 846 920 848 1007 1063
subst 846 848 521 919 1064
refl 171
law 1066
subst 845 170 521 1065 1067
subst 518 689 524 843 1068
subst 518 524 511 688 1069
subst 517 171 511 1070 1067
+ 39 523
+ 1072 520
+ 39 528
+ 1074 506
= 1075 1
+ 523 520
+ 39 1077
+ 528 506
+ 39 1079
= 1080 535
= 1079 1
+ 522 520
+ 1 1083
+ 527 506
+ 5 1085
= 1086 8
= 1085 1
+ 504 520
+ 1 1089
+ 526 506
+ 5 1091
= 1092 8
= 1091 1
+ 5 855
+ 5 1095
+ 80 1096
+ 80 212
+ 80 1098
+ 17 1099
+ 17 1100
+ 212 1101
= 1102 1
+ 80 1095
+ 5 1104
+ 212 1100
+ 17 1106
= 1107 25
= 1106 1
+ 5 861
+ 212 1099
+ 17 1111
= 1112 25
= 1111 1
+ 212 1098
+ 80 1115
= 1116 81
+ 212 81
+ 80 213
= 1118 1119
spec 732 17 733
spec 1120 80 1121
refl 868
law 1123
subst 1117 867 505 1122 1124
spec 1120 279 1121
subst 1114 868 506 1125 1126
refl 1110
law 1128
subst 1113 861 506 1127 1129
+ 212 25
+ 17 213
= 1131 1132
spec 732 5 733
spec 1133 855 1134
subst 1109 1110 507 1130 1135
refl 1105
law 1137
subst 1108 1104 507 1136 1138
spec 1133 1095 1134
subst 1103 1105 508 1139 1140
+ 80 520
+ 80 1142
+ 212 506
+ 212 1144
= 1145 213
= 1144 1
+ 80 519
+ 5 1148
+ 212 505
+ 17 1150
= 1151 25
= 1150 1
+ 5 897
+ 212 504
+ 17 1155
= 1156 25
= 1155 1
+ 212 80
+ 80 1159
= 1160 81
spec 806 17 807
refl 902
law 1163
subst 1161 211 279 1162 1164
spec 1120 17 1121
subst 1158 902 855 1165 1166
refl 1154
law 1168
subst 1157 897 855 1167 1169
spec 1133 200 1134
subst 1153 1154 1095 1170 1171
refl 1149
law 1173
subst 1152 1148 1095 1172 1174
spec 1133 519 1134
subst 1147 1149 1096 1175 1176
refl 1143
law 1178
subst 1146 1142 1096 1177 1179
+ 526 1
+ 212 213
= 1181 1182
+ 244 1
= 1184 729
all 1185
spec 23 80 199
spec 1186 80 1187
spec 1183 520 1188
subst 1094 1143 1097 1180 1189
subst 1094 1097 508 1141 1190
refl 1090
law 1192
subst 1093 1089 508 1191 1193
+ 527 1
+ 5 1181
= 1195 1196
spec 22 504 741
spec 1197 520 1198
subst 1088 1090 509 1194 1199
refl 1084
law 1201
subst 1087 1083 509 1200 1202
+ 5 1195
= 698 1204
spec 22 522 741
spec 1205 520 1206
subst 1082 1084 510 1203 1207
refl 1078
law 1209
subst 1081 1077 510 1208 1210
+ 1074 1
+ 39 698
= 1212 1213
spec 684 523 685
spec 1214 520 1215
subst 1076 1078 511 1211 1216
+ 1072 135
+ 1074 501
= 1219 1212
= 501 1
+ 0 520
spec 3 520 199
+ 0 134
+ 0 359
= 1225 2
= 359 1
* 717 102
* 717 279
= 1229 1
+ 102 102
+ 279 279
= 1232 1
+ 279 1
= 1234 871
spec 658 17 659
spec 1235 102 1236
subst 1233 866 520 877 1237
* 39 102
+ 1239 1239
* 39 279
+ 1241 1241
= 1242 1
+ 102 1239
+ 279 1241
= 1245 1234
= 1241 1
+ 756 972
+ 972 754
= 1249 1
+ 5 972
+ 17 754
= 1252 25
refl 1251
law 1254
subst 1253 972 17 1029 1255
= 1249 760
refl 1248
law 1258
subst 1257 756 5 978 1259
subst 1250 1251 102 1256 1260
* 39 25
+ 972 40
= 1262 1263
spec 777 5 778
spec 1264 17 1265
subst 1247 1248 102 1261 1266
refl 1244
law 1268
subst 1246 1239 102 1267 1269
+ 1 1241
= 1242 1271
refl 1240
law 1273
subst 1272 1239 102 1267 1274
subst 1243 1244 1231 1270 1275
spec 793 102 799
subst 1230 1240 1231 1276 1277
subst 1230 1231 520 1238 1278
* 717 18
* 717 211
= 1281 791
refl 1280
law 1283
subst 1282 18 102 706 1284
* 1 211
= 359 1286
refl 134
law 1288
subst 1287 69 717 830 1289
subst 1227 1280 1228 1285 1290
subst 1227 1228 520 1279 1291
refl 1224
law 1293
subst 1226 134 520 1292 1294
+ 1 359
= 501 1296
= 374 1
* 0 104
spec 37 104 199
= 374 36
refl 133
law 1302
subst 1301 81 104 808 1303
subst 1298 1299 0 1300 1304
refl 135
law 1306
subst 1297 133 0 1305 1307
subst 1221 1224 1222 1295 1308
subst 1221 1222 520 1223 1309
refl 1218
law 1311
subst 1220 135 520 1310 1312
+ 1 501
= 502 1314
= 500 1
+ 39 504
+ 1317 73
+ 39 526
+ 1319 67
= 1320 1
+ 504 73
+ 39 1322
+ 526 67
+ 39 1324
= 1325 535
= 1324 1
+ 1 104
+ 80 1328
+ 5 284
+ 212 1330
= 1331 1
spec 609 104 734
subst 1332 725 523 738 1333
+ 80 73
+ 80 1335
+ 212 67
+ 212 1337
= 1338 213
= 1337 1
+ 1 81
+ 5 217
= 1342 8
refl 1341
law 1344
subst 1343 81 104 808 1345
spec 609 1 734
subst 1340 1341 1328 1346 1347
refl 1336
law 1349
subst 1339 1335 1328 1348 1350
spec 1183 73 1188
subst 1327 1336 1329 1351 1352
subst 1327 1329 523 1334 1353
refl 1323
law 1355
subst 1326 1322 523 1354 1356
+ 1319 1
+ 39 1181
= 1358 1359
spec 684 504 685
spec 1360 73 1361
subst 1321 1323 1072 1357 1362
+ 1317 157
+ 1319 499
= 1365 1358
= 499 1
+ 73 0
add0 73
law 1369
= 499 1014
= 498 1
+ 0 73
spec 3 73 199
+ 0 70
+ 0 74
= 1376 2
= 74 1
= 968 1
= 971 1
+ 1 40
= 975 8
refl 1381
law 1383
subst 1382 40 1 769 1384
+ 1 756
= 971 1386
refl 792
law 1388
subst 1387 40 1 769 1389
subst 1380 1381 73 1385 1390
spec 793 1 799
subst 1379 792 73 1391 1392
= 74 49
refl 70
law 1395
subst 1394 69 717 830 1396
subst 1378 791 73 1393 1397
refl 1375
law 1399
subst 1377 70 73 1398 1400
+ 1 74
= 498 1402
spec 37 5 199
refl 71
law 1405
subst 1403 68 0 1404 1406
subst 1372 1375 1373 1401 1407
subst 1372 1373 73 1374 1408
refl 157
law 1410
subst 1371 71 73 1409 1411
subst 1367 1368 73 1370 1412
refl 1364
law 1414
subst 1366 157 73 1413 1415
+ 1 499
= 500 1417
= 399 1
+ 504 39
+ 526 39
= 1421 1
+ 39 80
+ 80 1423
+ 212 535
+ 39 213
= 1425 1426
spec 732 39 733
spec 1427 80 1428
+ 80 39
+ 80 1430
+ 212 39
+ 212 1432
= 1433 213
spec 806 39 807
refl 1431
law 1436
subst 1434 1430 1423 1435 1437
spec 1183 39 1188
subst 1422 1431 1424 1438 1439
subst 1422 1424 1317 1429 1440
= 399 952
= 306 1
+ 504 0
add0 504
law 1445
+ 504 112
+ 526 119
= 1448 1181
spec 37 17 199
refl 1447
law 1451
subst 1449 112 0 1450 1452
+ 1 119
= 306 1454
= 305 1
* 717 212
= 1457 1
+ 757 757
= 1459 1
+ 212 757
= 1461 213
refl 1027
law 1463
subst 1462 754 80 763 1464
= 1459 767
refl 1025
law 1467
subst 1466 754 80 763 1468
subst 1460 1027 504 1465 1469
spec 793 80 799
subst 1458 1025 504 1470 1471
* 1 212
= 305 1473
refl 111
law 1475
subst 1474 69 717 830 1476
subst 1456 1023 504 1472 1477
refl 113
law 1479
subst 1455 111 504 1478 1480
subst 1443 1447 1444 1453 1481
subst 1443 1444 504 1446 1482
refl 147
law 1484
subst 1442 113 504 1483 1485
subst 1419 1420 1317 1441 1486
refl 168
law 1488
subst 1418 147 1317 1487 1489
subst 1316 1364 1318 1416 1490
subst 1316 1318 1072 1363 1491
refl 169
law 1493
subst 1315 168 1072 1492 1494
subst 503 1218 1073 1313 1495
subst 503 1073 511 1217 1496
subst 503 511 171 1071 1497
gen 1498
gen 1499
gen 1500
gen 1501
mp 176 497 1502
intro 1503
+ 399 513
+ 89 0
* 69 1506
+ 403 1507
+ 1505 1508
= 1509 1
+ 39 511
+ 408 499
* 0 1506
+ 411 1513
+ 1512 1514
= 1 1515
= 1515 1
+ 1 200
+ 1 1518
+ 5 504
+ 5 1520
+ 39 1521
+ 39 1522
+ 1519 1523
+ 17 526
+ 17 1525
+ 39 1526
+ 39 1527
+ 1521 1528
= 1529 1
+ 39 509
+ 39 1531
+ 1 1532
+ 17 543
+ 5 1534
+ 39 1535
+ 39 1536
+ 5 1537
= 1538 1
+ 1 1531
+ 39 1540
+ 5 1536
+ 39 1542
= 1543 535
+ 5 535
= 1545 682
spec 34 1 199
spec 33 39 1547
spec 1546 509 1548
refl 1541
law 1550
subst 1544 1540 511 1549 1551
spec 1546 1531 1548
subst 1539 1541 1511 1552 1553
+ 1518 1523
+ 1 1555
+ 1520 1528
+ 5 1557
= 1558 8
= 1557 1
+ 39 508
+ 39 1561
+ 1 1562
+ 39 1534
+ 39 1564
+ 5 1565
= 1566 1
+ 1 1561
+ 39 1568
+ 5 1564
+ 39 1570
= 1571 535
spec 1546 508 1548
refl 1569
law 1574
subst 1572 1568 1531 1573 1575
spec 1546 1561 1548
subst 1567 1569 1532 1576 1577
+ 200 1523
+ 1 1579
+ 504 1528
+ 5 1581
= 1582 8
= 1581 1
+ 5 505
+ 5 1585
+ 39 1586
+ 39 1587
+ 17 1588
+ 17 541
+ 17 1590
+ 39 1591
+ 39 1592
+ 80 1593
= 1594 1
+ 17 1587
+ 39 1596
+ 80 1592
+ 39 1598
= 1599 535
= 1598 1
+ 17 1586
+ 39 1602
+ 80 1591
+ 39 1604
= 1605 535
= 1604 1
+ 17 1585
+ 5 1608
+ 80 1590
+ 17 1610
= 1611 25
spec 872 505 873
refl 1609
law 1614
subst 1612 1608 507 1613 1615
spec 872 1585 873
subst 1607 1609 508 1616 1617
refl 1603
law 1619
subst 1606 1602 508 1618 1620
spec 885 1586 886
subst 1601 1603 1561 1621 1622
refl 1597
law 1624
subst 1600 1596 1561 1623 1625
spec 885 1587 886
subst 1595 1597 1562 1626 1627
+ 17 1523
+ 17 1629
+ 80 1528
+ 80 1631
= 1632 81
= 1631 1
+ 17 1522
+ 39 1635
+ 80 1527
+ 39 1637
= 1638 535
= 1637 1
+ 17 1521
+ 39 1641
+ 80 1526
+ 39 1643
= 1644 535
= 1643 1
+ 17 1520
+ 5 1647
+ 80 1525
+ 17 1649
= 1650 25
spec 872 504 873
refl 1648
law 1653
subst 1651 1647 1585 1652 1654
spec 872 1520 873
subst 1646 1648 1586 1655 1656
refl 1642
law 1658
subst 1645 1641 1586 1657 1659
spec 885 1521 886
subst 1640 1642 1587 1660 1661
refl 1636
law 1663
subst 1639 1635 1587 1662 1664
spec 885 1522 886
subst 1634 1636 1588 1665 1666
refl 1630
law 1668
subst 1633 1629 1588 1667 1669
spec 641 1523 646
subst 1584 1630 1589 1670 1671
subst 1584 1589 1562 1628 1672
refl 1580
law 1674
subst 1583 1579 1562 1673 1675
+ 1520 1
+ 5 639
= 1677 1678
spec 22 200 741
spec 1679 1523 1680
subst 1560 1580 1563 1676 1681
subst 1560 1563 1532 1578 1682
refl 1556
law 1684
subst 1559 1555 1532 1683 1685
+ 1521 1
+ 5 1677
= 1687 1688
spec 22 1518 741
spec 1689 1523 1690
subst 1530 1556 1533 1686 1691
subst 1530 1533 1511 1554 1692
+ 1519 161
+ 1521 1514
= 1695 1687
= 1514 1
+ 1523 0
add0 1523
law 1699
+ 1523 160
+ 1528 1513
+ 1528 1
= 1702 1703
= 1513 1
* 0 938
spec 37 938 199
= 1513 36
= 1506 1
+ 938 0
add0 938
law 1711
= 1506 1014
spec 704 1 705
refl 152
law 1715
subst 1713 25 938 1714 1716
subst 1709 1710 938 1712 1717
refl 160
law 1719
subst 1708 152 938 1718 1720
subst 1705 1706 0 1707 1721
refl 1701
law 1723
subst 1704 160 0 1722 1724
+ 1 1513
= 1514 1726
= 411 1
+ 5 80
+ 39 1729
* 717 1730
+ 17 212
+ 39 1732
* 717 1733
= 1734 1
+ 1730 1730
+ 1733 1733
= 1737 1
+ 1729 1730
+ 39 1739
+ 1732 1733
+ 39 1741
= 1742 535
= 1741 1
+ 39 1520
+ 5 1745
spec 930 1520 931
+ 80 1730
+ 5 1748
+ 212 1733
+ 17 1750
= 1751 25
= 1750 1
+ 80 1729
+ 39 1754
+ 212 1732
+ 39 1756
= 1757 535
spec 1133 80 1134
refl 1755
law 1760
subst 1758 1754 1520 1759 1761
spec 1427 1729 1428
subst 1753 1755 1745 1762 1763
refl 1749
law 1765
subst 1752 1748 1745 1764 1766
+ 1732 1
= 1768 1132
spec 658 80 659
spec 1769 1730 1770
subst 1744 1749 1746 1767 1771
subst 1744 1746 1522 1747 1772
refl 1740
law 1774
subst 1743 1739 1522 1773 1775
+ 1733 1
+ 39 1768
= 1777 1778
spec 684 1729 685
spec 1779 1730 1780
subst 1738 1740 1523 1776 1781
* 39 1730
+ 1783 1783
* 39 1733
+ 1785 1785
= 1786 1
+ 1730 1783
+ 1733 1785
= 1789 1777
= 1785 1
* 39 39
* 39 1729
+ 1792 1793
* 39 1732
+ 1792 1795
= 1796 1
+ 39 1793
+ 39 1795
= 1799 535
= 1795 1
+ 756 754
+ 972 757
= 1803 1
+ 5 754
+ 17 757
= 1806 25
refl 1805
law 1808
subst 1807 754 80 763 1809
= 1803 767
refl 1802
law 1812
subst 1811 756 5 978 1813
subst 1804 1805 1729 1810 1814
spec 1264 80 1265
subst 1801 1802 1729 1815 1816
refl 1798
law 1818
subst 1800 1793 1729 1817 1819
+ 1 1795
= 1796 1821
spec 41 39 199
refl 1794
law 1824
subst 1822 1792 39 1823 1825
subst 1797 1798 1730 1820 1826
* 39 535
+ 1792 40
= 1828 1829
spec 777 39 778
spec 1830 1729 1831
subst 1791 1794 1730 1827 1832
refl 1788
law 1834
subst 1790 1783 1730 1833 1835
+ 1 1785
= 1786 1837
refl 1784
law 1839
subst 1838 1783 1730 1833 1840
subst 1787 1788 1736 1836 1841
spec 793 1730 799
subst 1735 1784 1736 1842 1843
subst 1735 1736 1523 1782 1844
* 717 150
* 717 402
= 1847 791
= 402 1
+ 1729 39
+ 1732 39
= 1851 1
+ 5 1423
spec 930 80 931
+ 5 1430
+ 17 1432
= 1856 25
refl 1855
law 1858
subst 1857 1430 1423 1435 1859
spec 1769 39 1770
subst 1852 1855 1853 1860 1861
subst 1852 1853 1730 1854 1862
= 402 952
spec 806 5 807
refl 150
law 1866
subst 1864 89 1729 1865 1867
subst 1849 1850 1730 1863 1868
refl 1846
law 1870
subst 1848 150 1730 1869 1871
* 1 402
= 411 1873
refl 159
law 1875
subst 1874 69 717 830 1876
subst 1728 1846 1731 1872 1877
subst 1728 1731 1523 1845 1878
refl 161
law 1880
subst 1727 159 1523 1879 1881
subst 1697 1701 1698 1725 1882
subst 1697 1698 1523 1700 1883
refl 1694
law 1885
subst 1696 161 1523 1884 1886
+ 1 1514
= 1515 1888
= 1512 1
+ 200 73
+ 504 67
= 1892 1
+ 1 938
+ 17 1894
+ 5 1729
+ 80 1896
= 1897 1
+ 17 938
+ 1 1899
+ 5 1754
= 1901 8
spec 555 17 612
refl 1900
law 1904
subst 1902 1899 1518 1903 1905
spec 555 938 612
subst 1898 1900 1519 1906 1907
+ 17 73
+ 17 1909
+ 80 67
+ 80 1911
= 1912 81
= 1911 1
+ 1 25
+ 5 89
= 1916 8
refl 1915
law 1918
subst 1917 25 938 1714 1919
spec 555 1 612
subst 1914 1915 1894 1920 1921
refl 1910
law 1923
subst 1913 1909 1894 1922 1924
spec 641 73 646
subst 1893 1910 1895 1925 1926
subst 1893 1895 1519 1908 1927
+ 200 157
+ 504 499
= 1930 639
refl 1929
law 1932
subst 1931 157 73 1413 1933
= 1512 1417
refl 158
law 1936
subst 1935 156 200 1060 1937
subst 1890 1929 1891 1934 1938
subst 1890 1891 1519 1928 1939
refl 162
law 1941
subst 1889 158 1519 1940 1942
subst 1517 1694 1524 1887 1943
subst 1517 1524 1511 1693 1944
subst 1516 162 1511 1945 1942
+ 1523 1519
+ 1528 1521
= 1948 1
+ 1522 1519
+ 39 1950
+ 1527 1521
+ 39 1952
= 1953 535
= 1952 1
+ 1521 1519
+ 39 1956
+ 1526 1521
+ 39 1958
= 1959 535
= 1958 1
+ 1520 1519
+ 5 1962
+ 1525 1521
+ 17 1964
= 1965 25
= 1964 1
+ 504 1519
+ 5 1968
+ 526 1521
+ 17 1970
= 1971 25
= 1970 1
+ 1 855
+ 1 1974
+ 80 1975
+ 5 1099
+ 5 1977
+ 212 1978
= 1979 1
+ 80 1974
+ 1 1981
+ 212 1977
+ 5 1983
= 1984 8
= 1983 1
+ 1 861
+ 5 1111
= 1988 8
refl 1987
law 1990
subst 1989 861 506 1127 1991
spec 609 855 734
subst 1986 1987 571 1992 1993
refl 1982
law 1995
subst 1985 1981 571 1994 1996
spec 609 1974 734
subst 1980 1982 572 1997 1998
+ 80 1519
+ 80 2000
+ 212 1521
+ 212 2002
= 2003 213
= 2002 1
+ 80 1518
+ 1 2006
+ 212 1520
+ 5 2008
= 2009 8
= 2008 1
+ 1 897
+ 5 1155
= 2013 8
refl 2012
law 2015
subst 2014 897 855 1167 2016
spec 609 200 734
subst 2011 2012 1974 2017 2018
refl 2007
law 2020
subst 2010 2006 1974 2019 2021
spec 609 1518 734
subst 2005 2007 1975 2022 2023
refl 2001
law 2025
subst 2004 2000 1975 2024 2026
spec 1183 1519 1188
subst 1973 2001 1976 2027 2028
subst 1973 1976 572 1999 2029
refl 1969
law 2031
subst 1972 1968 572 2030 2032
+ 1525 1
+ 17 1181
= 2034 2035
spec 658 504 659
spec 2036 1519 2037
subst 1967 1969 573 2033 2038
subst 1967 573 539 588 2039
refl 1963
law 2041
subst 1966 1962 539 2040 2042
+ 1526 1
+ 17 2034
= 2044 2045
spec 658 1520 659
spec 2046 1519 2047
subst 1961 1963 540 2043 2048
subst 1961 540 510 564 2049
refl 1957
law 2051
subst 1960 1956 510 2050 2052
+ 1527 1
+ 39 2044
= 2054 2055
spec 684 1521 685
spec 2056 1519 2057
subst 1955 1957 511 2053 2058
refl 1951
law 2060
subst 1954 1950 511 2059 2061
+ 39 2054
= 1703 2063
spec 684 1522 685
spec 2064 1519 2065
subst 1949 1951 1511 2062 2066
+ 1523 154
+ 1528 1508
= 2069 1703
= 1508 1
+ 0 1519
spec 3 1519 199
+ 0 153
+ 0 1507
= 2075 2
= 1507 1
* 717 938
* 717 1729
= 2079 1
+ 938 938
+ 1729 1729
= 2082 1
+ 1729 1
= 2084 554
spec 22 17 741
spec 2085 938 2086
subst 2083 1900 1519 1906 2087
* 39 938
+ 2089 2089
+ 1793 1793
= 2091 1
+ 938 2089
+ 1729 1793
= 2094 2084
= 1793 1
+ 40 972
= 1802 1
= 1805 8
refl 982
law 2100
subst 2099 972 17 1029 2101
= 1802 760
refl 2097
law 2104
subst 2103 40 1 769 2105
subst 2098 982 938 2102 2106
spec 776 17 779
subst 2096 2097 938 2107 2108
refl 2093
law 2110
subst 2095 2089 938 2109 2111
+ 1 1793
= 2091 2113
refl 2090
law 2115
subst 2114 2089 938 2109 2116
subst 2092 2093 2081 2112 2117
spec 793 938 799
subst 2080 2090 2081 2118 2119
subst 2080 2081 1519 2088 2120
* 717 152
* 717 1506
= 2123 791
refl 2122
law 2125
subst 2124 152 938 1718 2126
* 1 1506
= 1507 2128
refl 153
law 2130
subst 2129 69 717 830 2131
subst 2077 2122 2078 2127 2132
subst 2077 2078 1519 2121 2133
refl 2074
law 2135
subst 2076 153 1519 2134 2136
+ 1 1507
= 1508 2138
= 403 1
* 0 1730
spec 37 1730 199
= 403 36
refl 151
law 2144
subst 2143 150 1730 1869 2145
subst 2140 2141 0 2142 2146
refl 154
law 2148
subst 2139 151 0 2147 2149
subst 2071 2074 2072 2137 2150
subst 2071 2072 1519 2073 2151
refl 2068
law 2153
subst 2070 154 1519 2152 2154
+ 1 1508
= 1509 2156
= 1505 1
+ 1317 847
+ 1319 849
= 2160 1
+ 504 847
+ 39 2162
+ 526 849
+ 39 2164
= 2165 535
= 2164 1
+ 39 1896
+ 80 2168
+ 17 1732
+ 39 2170
+ 212 2171
= 2172 1
+ 39 1897
+ 212 2170
+ 39 2175
= 2176 535
= 2175 1
+ 17 1756
= 2179 25
refl 1901
law 2181
subst 2180 1754 1520 1759 2182
spec 1133 1729 1134
subst 2178 1901 1521 2183 2184
refl 2174
law 2186
subst 2177 1897 1521 2185 2187
spec 1427 1896 1428
subst 2173 2174 1522 2188 2189
+ 80 847
+ 80 2191
+ 212 849
+ 212 2193
= 2194 213
= 2193 1
+ 39 1911
+ 212 200
+ 39 2198
= 2199 535
= 2198 1
+ 17 240
= 2202 25
refl 1916
law 2204
subst 2203 89 1729 1865 2205
spec 1133 5 1134
subst 2201 1916 1896 2206 2207
refl 2197
law 2209
subst 2200 1911 1896 2208 2210
spec 1427 67 1428
subst 2196 2197 2168 2211 2212
refl 2192
law 2214
subst 2195 2191 2168 2213 2215
spec 1183 847 1188
subst 2167 2192 2169 2216 2217
subst 2167 2169 1522 2190 2218
refl 2163
law 2220
subst 2166 2162 1522 2219 2221
spec 1360 847 1361
subst 2161 2163 1523 2222 2223
+ 1317 148
+ 1319 513
= 2226 1358
refl 2225
law 2228
subst 2227 148 847 1004 2229
= 1505 1008
refl 149
law 2232
subst 2231 147 1317 1487 2233
subst 2158 2225 2159 2230 2234
subst 2158 2159 1523 2224 2235
refl 155
law 2237
subst 2157 149 1523 2236 2238
subst 1510 2068 1947 2155 2239
subst 1510 1947 1511 2067 2240
subst 1510 1511 162 1946 2241
gen 2242
gen 2243
gen 2244
gen 2245
mp 167 1504 2246
intro 2247
+ 306 498
+ 2249 501
= 2250 1
+ 312 512
+ 2252 515
= 1 2253
= 2253 1
+ 520 140
+ 506 515
= 2257 667
refl 2256
law 2259
subst 2258 140 523 840 2260
= 2253 844
= 2252 1
+ 200 67
+ 504 200
= 2265 1
+ 17 895
+ 80 897
= 2268 81
refl 2267
law 2270
subst 2269 895 852 908 2271
spec 641 67 646
subst 2266 2267 859 2272 2273
subst 2266 859 520 879 2274
+ 200 75
+ 504 512
= 2277 639
refl 2276
law 2279
subst 2278 75 67 1000 2280
+ 1 512
= 2252 2282
refl 137
law 2284
subst 2283 121 200 1056 2285
subst 2263 2276 2264 2281 2286
subst 2263 2264 520 2275 2287
refl 141
law 2289
subst 2262 137 520 2288 2290
subst 2255 2256 531 2261 2291
subst 2255 531 510 673 2292
subst 2254 141 510 2293 2290
+ 523 135
+ 528 501
= 2296 698
refl 2295
law 2298
subst 2297 135 520 1310 2299
= 2250 1314
= 2249 1
+ 504 71
+ 526 498
= 2304 1181
refl 2303
law 2306
subst 2305 71 73 1409 2307
+ 1 498
= 2249 2309
refl 132
law 2311
subst 2310 113 504 1483 2312
subst 2302 2303 1322 2308 2313
subst 2302 1322 523 1354 2314
refl 136
law 2316
subst 2301 132 523 2315 2317
subst 2251 2295 1077 2300 2318
subst 2251 1077 510 1208 2319
subst 2251 510 141 2294 2320
gen 2321
gen 2322
gen 2323
gen 2324
mp 146 2248 2325
intro 2326
+ 306 512
+ 308 123
+ 2328 2329
= 2330 1
+ 312 498
+ 314 115
+ 2332 2333
= 1 2334
= 2334 1
+ 1519 1521
+ 1521 1526
= 2338 1
+ 1518 1521
+ 1 2340
+ 1520 1526
+ 5 2342
= 2343 8
= 2342 1
+ 200 1521
+ 1 2346
+ 504 1526
+ 5 2348
= 2349 8
= 2348 1
+ 17 1641
+ 80 1643
= 2353 81
refl 2352
law 2355
subst 2354 1641 1586 1657 2356
spec 641 1521 646
subst 2351 2352 1602 2357 2358
subst 2351 1602 508 1618 2359
refl 2347
law 2361
subst 2350 2346 508 2360 2362
spec 1679 1521 1680
subst 2345 2347 509 2363 2364
refl 2341
law 2366
subst 2344 2340 509 2365 2367
spec 1689 1521 1690
subst 2339 2341 510 2368 2369
+ 1519 125
+ 1521 2333
= 2372 1687
= 2333 1
+ 1521 0
add0 1521
law 2376
+ 1521 124
+ 1526 115
= 2379 2044
= 115 1
= 115 36
refl 124
law 2383
subst 2382 25 938 1714 2384
subst 2381 1706 0 1707 2385
refl 2378
law 2387
subst 2380 124 0 2386 2388
+ 1 115
= 2333 2390
= 314 1
* 717 1732
= 2393 1
+ 1732 1732
= 2395 1
spec 1769 1729 1770
subst 2396 1901 1521 2183 2397
+ 1795 1795
= 2399 1
+ 1732 1795
= 2401 1768
refl 2094
law 2403
subst 2402 1793 1729 1817 2404
= 2399 1821
refl 2091
law 2407
subst 2406 1793 1729 1817 2408
subst 2400 2094 2082 2405 2409
spec 793 1729 799
subst 2394 2091 2082 2410 2411
subst 2394 2082 1521 2398 2412
* 717 89
* 717 240
= 2415 791
refl 2414
law 2417
subst 2416 89 1729 1865 2418
* 1 240
= 314 2420
refl 123
law 2422
subst 2421 69 717 830 2423
subst 2392 2414 2079 2419 2424
subst 2392 2079 1521 2413 2425
refl 125
law 2427
subst 2391 123 1521 2426 2428
subst 2374 2378 2375 2389 2429
subst 2374 2375 1521 2377 2430
refl 2371
law 2432
subst 2373 125 1521 2431 2433
+ 1 2333
= 2334 2435
= 2332 1
+ 200 71
+ 504 498
= 2439 639
refl 2438
law 2441
subst 2440 71 73 1409 2442
= 2332 2309
refl 122
law 2445
subst 2444 121 200 1056 2446
subst 2437 2438 1891 2443 2447
subst 2437 1891 1519 1928 2448
refl 126
law 2450
subst 2436 122 1519 2449 2451
subst 2336 2371 2337 2434 2452
subst 2336 2337 510 2370 2453
subst 2335 126 510 2454 2451
+ 1521 117
+ 1526 2329
= 2457 2044
= 2329 1
+ 0 116
+ 0 123
= 2461 2
= 123 1
* 717 25
= 2414 791
refl 2464
law 2466
subst 2465 25 938 1714 2467
* 1 89
= 123 2469
refl 116
law 2471
subst 2470 69 717 830 2472
subst 2463 2464 2078 2468 2473
subst 2463 2078 1519 2121 2474
refl 2460
law 2476
subst 2462 116 1519 2475 2477
+ 1 123
= 2329 2479
= 308 1
* 0 1729
spec 37 1729 199
= 308 36
refl 115
law 2485
subst 2484 89 1729 1865 2486
subst 2481 2482 0 2483 2487
refl 117
law 2489
subst 2480 115 0 2488 2490
subst 2459 2460 2072 2478 2491
subst 2459 2072 1519 2073 2492
refl 2456
law 2494
subst 2458 117 1519 2493 2495
+ 1 2329
= 2330 2497
= 2328 1
+ 526 200
= 2500 1
+ 212 2198
= 2502 213
refl 1912
law 2504
subst 2503 1911 1896 2208 2505
spec 1183 67 1188
subst 2501 1912 1897 2506 2507
subst 2501 1897 1521 2185 2508
+ 504 75
+ 526 512
= 2511 1181
refl 2510
law 2513
subst 2512 75 67 1000 2514
= 2328 2282
refl 114
law 2517
subst 2516 113 504 1483 2518
subst 2499 2510 1892 2515 2519
subst 2499 1892 1521 2509 2520
refl 118
law 2522
subst 2498 114 1521 2521 2523
subst 2331 2456 1956 2496 2524
subst 2331 1956 510 2050 2525
subst 2331 510 126 2455 2526
gen 2527
gen 2528
gen 2529
gen 2530
mp 131 2327 2531
intro 2532
+ 279 217
= 2534 1
+ 5 279
+ 1 2536
+ 284 211
= 1 2538
= 2538 1
+ 104 102
+ 284 279
= 2542 1
+ 80 102
+ 1 2544
+ 212 279
+ 5 2546
= 2547 8
= 2546 1
+ 5 211
+ 17 1159
= 2551 25
refl 2550
law 2553
subst 2552 211 279 1162 2554
spec 1133 17 1134
subst 2549 2550 2536 2555 2556
refl 2545
law 2558
subst 2548 2544 2536 2557 2559
spec 740 102 742
subst 2543 2545 2537 2560 2561
= 2538 739
refl 105
law 2564
subst 2563 18 102 706 2565
subst 2540 2541 2537 2562 2566
subst 2539 105 2537 2567 2565
+ 102 104
+ 279 284
= 2570 1
+ 1 279
+ 5 2572
spec 32 279 558
+ 17 104
+ 5 2575
+ 80 284
+ 17 2577
= 2578 25
spec 555 80 612
refl 2576
law 2581
subst 2579 2575 2572 2580 2582
spec 1235 104 1236
subst 2571 2576 2573 2583 2584
subst 2571 2573 2537 2574 2585
= 2534 1234
refl 103
law 2588
subst 2587 81 104 808 2589
subst 2535 2569 2537 2586 2590
subst 2535 2537 105 2568 2591
gen 2592
gen 2593
gen 2594
gen 2595
mp 110 2533 2596
intro 2597
+ 240 89
= 2599 1
+ 89 240
= 1 2601
= 2601 1
+ 938 1729
+ 1729 1732
= 2605 1
+ 17 1729
+ 1 2607
+ 80 1732
+ 5 2609
= 2610 8
spec 872 80 873
refl 2608
law 2613
subst 2611 2607 2536 2612 2614
spec 2085 1729 2086
subst 2606 2608 2537 2615 2616
+ 938 89
+ 1729 240
= 2619 2084
refl 2618
law 2621
subst 2620 89 1729 1865 2622
+ 1 240
= 2601 2624
refl 90
law 2626
subst 2625 25 938 1714 2627
subst 2603 2618 2604 2623 2628
subst 2603 2604 2537 2617 2629
subst 2602 90 2537 2630 2627
+ 1729 938
+ 1732 1729
= 2633 1
+ 80 938
+ 5 2635
+ 212 1729
+ 17 2637
= 2638 25
= 2637 1
+ 1 211
+ 5 1159
= 2642 8
refl 2641
law 2644
subst 2643 211 279 1162 2645
spec 609 17 734
subst 2640 2641 2572 2646 2647
refl 2636
law 2649
subst 2639 2635 2572 2648 2650
spec 1769 938 1770
subst 2634 2636 2573 2651 2652
subst 2634 2573 2537 2574 2653
+ 1729 25
+ 1732 89
= 2656 1768
refl 2655
law 2658
subst 2657 25 938 1714 2659
+ 1 89
= 2599 2661
refl 91
law 2663
subst 2662 89 1729 1865 2664
subst 2600 2655 2632 2660 2665
subst 2600 2632 2537 2654 2666
subst 2600 2537 90 2631 2667
gen 2668
gen 2669
gen 2670
gen 2671
mp 101 2598 2672
intro 2673
= 1 2599
subst 2675 91 2537 2667 2664
subst 2603 2537 91 2676 2630
gen 2677
gen 2678
gen 2679
gen 2680
mp 96 2674 2681
intro 2682
+ 211 217
= 2684 1
+ 217 211
= 1 2686
= 2686 1
= 2686 2641
refl 83
law 2690
subst 2689 81 104 808 2691
subst 2688 105 2541 2566 2692
subst 2688 2541 2537 2562 2693
subst 2687 83 2537 2694 2691
+ 1 217
= 2684 2696
refl 82
law 2698
subst 2697 18 102 706 2699
subst 2685 103 2569 2590 2700
subst 2685 2569 2537 2586 2701
subst 2685 2537 83 2695 2702
gen 2703
gen 2704
gen 2705
gen 2706
mp 88 2683 2707
intro 2708
+ 200 498
= 2710 1
+ 1 67
+ 1 2712
+ 67 512
= 1 2714
= 2714 1
+ 73 67
+ 67 1
+ 5 8
= 2718 2719
spec 22 1 741
spec 2720 67 2721
= 2714 2718
refl 76
law 2724
subst 2723 75 67 1000 2725
subst 2716 2717 2713 2722 2726
subst 2715 76 2713 2727 2725
+ 67 73
= 2264 1
+ 1 13
+ 5 2731
= 859 1
+ 5 13
+ 1 2734
= 866 8
spec 32 5 558
refl 2735
law 2738
subst 2736 2734 2712 2737 2739
spec 32 13 558
subst 2733 2735 2713 2740 2741
+ 5 73
+ 5 2743
= 2267 25
= 895 1
+ 1 8
= 901 8
spec 939 1 940
refl 2747
law 2750
subst 2748 8 13 2749 2751
spec 32 1 558
subst 2746 2747 2731 2752 2753
refl 2744
law 2755
subst 2745 2743 2731 2754 2756
spec 947 73 948
subst 2730 2744 2732 2757 2758
subst 2730 2732 2713 2742 2759
= 2710 945
refl 72
law 2762
subst 2761 71 73 1409 2763
subst 2711 2729 2713 2760 2764
subst 2711 2713 76 2728 2765
gen 2766
gen 2767
mp 79 2709 2768
intro 2769
* 211 5
= 2771 1
* 1 18
* 5 211
= 2774 1
+ 990 49
* 5 80
* 5 17
+ 2777 2778
= 2779 1
+ 55 49
* 80 5
+ 2782 2778
+ 2782 1
= 2783 2784
spec 51 1 199
spec 50 5 2786
refl 2781
law 2788
subst 2785 49 44 2787 2789
+ 1 2778
= 2779 2791
spec 50 17 2786
refl 2776
law 2794
subst 2792 990 55 2793 2795
subst 2780 2781 62 2790 2796
* 5 81
+ 2777 44
= 2798 2799
spec 59 1 199
spec 58 17 2801
spec 2800 5 2802
subst 2775 2776 62 2797 2803
* 211 1
= 2805 1286
spec 51 18 199
spec 2806 1 2807
subst 2772 2773 62 2804 2808
gen 2809
gen 2810
gen 2811
mp 66 2770 2812
intro 2813
+ 5 818
* 17 2815
* 17 818
+ 54 2817
= 2816 2818
imp 57 2819
all 2820
* 5 1014
* 5 0
+ 44 2823
= 2822 2824
ind 57
+ 5 0
* 17 2827
= 2828 1
= 54 1
+ 44 0
+ 54 0
+ 54 1
= 2832 2833
* 17 0
= 1 2835
mul0 5
law 2837
refl 2823
law 2839
subst 2836 2823 0 2838 2840
refl 2831
law 2842
subst 2834 0 2823 2841 2843
= 1 2832
add0 44
law 2846
subst 2845 2831 44 2847 2843
subst 2830 2831 2824 2844 2848
= 2828 55
add0 1
law 2851
refl 2822
law 2853
subst 2850 1014 1 2852 2854
subst 2829 44 2824 2849 2855
mp 2825 2826 2856
+ 17 6
* 80 2858
= 2859 1
* 17 9
s 18
* 80 2862
= 2863 1
+ 53 17
* 80 18
+ 2866 80
= 2867 1
+ 56 17
* 80 17
+ 2870 2782
+ 2871 80
= 2872 1
+ 55 17
+ 54 2874
+ 2782 80
+ 2870 2876
+ 2870 1
= 2877 2878
* 80 6
= 1 2880
mulS 17 1
law 2882
refl 2817
law 2884
subst 2881 2817 2874 2883 2885
refl 2875
law 2887
subst 2879 2874 2817 2886 2888
+ 2871 1
+ 2870 2784
= 2890 2891
* 212 80
+ 2893 5
+ 2894 1
+ 2893 8
= 2895 2896
all 2897
spec 23 54 199
spec 2898 55 2899
spec 2892 17 2900
subst 2873 2875 2818 2889 2901
= 2867 104
refl 2865
law 2904
subst 2903 53 56 199 2905
subst 2868 2869 2818 2902 2906
mulS 17 8
law 2908
subst 2864 2865 2818 2907 2909
* 80 1
= 2859 2911
addS 5 1
law 2913
refl 2816
law 2915
subst 2912 2815 9 2914 2916
subst 2860 2861 2818 2910 2917
intro 2918
gen 2919
mp 2821 2857 2920
gen 2921
gen 2922
mp 60 2814 2923
intro 2924
* 5 818
* 818 5
= 2926 2927
imp 50 2928
all 2929
* 1 0
= 2931 36
ind 50
= 2823 1
= 1 68
refl 36
law 2936
subst 2935 36 0 961 2937
mul0 1
law 2939
subst 2934 0 36 2938 2940
mp 2932 2933 2941
* 17 6
= 2943 1
+ 44 5
+ 54 17
= 2946 1
+ 49 5
* 6 17
= 1 2949
spec 47 1 199
spec 46 5 2951
refl 2927
law 2953
subst 2950 2927 2948 2952 2954
= 2946 938
refl 2945
law 2957
subst 2956 44 49 199 2958
subst 2947 2948 2927 2955 2959
mulS 5 1
law 2961
subst 2944 2945 2927 2960 2962
intro 2963
gen 2964
mp 2930 2942 2965
gen 2966
mp 52 2925 2967
intro 2968
* 6 818
+ 2926 818
= 2970 2971
imp 46 2972
all 2973
* 818 0
+ 2931 0
= 2975 2976
ind 46
* 6 0
= 2979 1
= 0 1
+ 2823 0
= 1 2982
add0 2931
law 2984
refl 2976
law 2986
subst 2983 2976 2931 2985 2987
= 1 2823
refl 2931
law 2990
subst 2989 2931 0 2940 2991
subst 2981 2931 2976 2988 2992
mul0 818
law 2994
subst 2980 0 2976 2993 2995
mp 2977 2978 2996
s 17
* 2998 6
= 2999 1
+ 43 6
* 2998 5
+ 3002 2998
= 3003 1
+ 45 6
+ 54 5
+ 3006 2998
= 3007 1
+ 45 5
s 3009
+ 3006 17
s 3011
= 3012 1
+ 2945 1
s 3014
+ 2946 5
s 3016
= 3017 1
+ 2945 818
+ 2946 6
+ 1 6
= 3020 3021
= 1 2943
refl 2926
law 3024
subst 3023 2926 2945 2962 3025
refl 3019
law 3027
subst 3022 2945 2926 3026 3028
= 1 3020
addS 2945 1
law 3031
subst 3030 3019 3015 3032 3028
subst 3018 3019 2971 3029 3033
= 3012 818
+ 3006 1
+ 2833 5
= 3036 3037
+ 2870 5
+ 3039 1
+ 2878 5
= 3040 3041
all 3042
spec 29 44 199
spec 3043 1 3044
spec 3038 5 3045
refl 3010
law 3047
subst 3035 3009 3014 3046 3048
subst 3013 3015 2971 3034 3049
addS 45 5
law 3051
subst 3008 3010 2971 3050 3052
+ 1 2998
= 3003 3054
refl 3001
law 3056
subst 3055 43 45 199 3057
subst 3004 3005 2971 3053 3058
mulS 6 1
law 3060
subst 3000 3001 2971 3059 3061
intro 3062
gen 3063
mp 2974 2997 3064
gen 3065
mp 48 2969 3066
intro 3067
* 39 818
= 3069 818
imp 41 3070
all 3071
* 39 0
= 3073 0
ind 41
mul0 39
law 3076
mp 3074 3075 3077
* 39 6
= 3079 1
+ 40 39
+ 756 39
= 3082 1
+ 40 0
s 3084
+ 756 0
s 3086
= 3087 1
s 40
s 756
= 3090 818
refl 3089
law 3092
subst 3091 40 1 199 3093
= 3087 818
add0 40
law 3096
refl 3085
law 3098
subst 3095 3084 40 3097 3099
subst 3088 3089 818 3094 3100
addS 40 0
law 3102
subst 3083 3085 818 3101 3103
mulS 39 1
law 3105
subst 3080 3081 818 3104 3106
intro 3107
gen 3108
mp 3072 3078 3109
mp 42 3068 3110
intro 3111
* 0 818
= 3113 0
imp 37 3114
all 3115
* 0 0
= 3117 0
ind 37
mul0 0
law 3120
mp 3118 3119 3121
* 0 6
= 3123 1
+ 36 0
+ 68 0
= 3126 1
add0 36
law 3128
subst 3127 36 0 199 3129
mulS 0 1
law 3131
subst 3124 3125 0 3130 3132
intro 3133
gen 3134
mp 3116 3122 3135
mp 38 3112 3136
intro 3137
+ 80 18
= 3139 1
+ 211 5
= 3141 1
+ 102 1
spec 1235 1 1236
= 3141 13
refl 19
law 3146
subst 3145 18 102 706 3147
subst 3142 3143 31 3144 3148
= 1 3141
+ 211 1
= 3151 870
spec 644 5 645
spec 3152 1 3153
subst 3150 19 20 3154 3147
subst 3140 19 31 3149 3155
gen 3156
gen 3157
gen 3158
mp 35 3138 3159
intro 3160
+ 17 13
+ 89 17
= 1 3163
spec 644 1 645
spec 657 5 3165
refl 26
law 3167
subst 3164 26 3162 3166 3168
= 3139 81
refl 20
law 3171
subst 3170 8 13 2749 3172
subst 3140 3162 26 3169 3173
subst 3142 20 26 3174 3154
gen 3175
gen 3176
gen 3177
mp 30 3161 3178
intro 3179
+ 18 818
+ 17 2815
= 3181 3182
imp 21 3183
all 3184
+ 8 0
+ 5 1014
= 3186 3187
ind 21
+ 18 0
= 3190 1
= 18 25
= 1 2827
refl 1014
law 3194
subst 3193 1014 1 2852 3195
refl 8
law 3197
subst 3192 1 1014 3196 3198
add0 8
law 3200
subst 3191 8 3187 3199 3201
mp 3188 3189 3202
+ 211 6
= 3204 1
s 19
s 3141
= 3207 1
s 20
s 3139
= 3210 1
+ 17 9
+ 80 2862
= 3213 81
= 1 2858
refl 2815
law 3216
subst 3215 2815 9 2914 3217
refl 3212
law 3219
subst 3214 9 2815 3218 3220
= 1 3213
addS 17 8
law 3223
subst 3222 3212 3209 3224 3220
subst 3211 3212 3182 3221 3225
= 3207 818
refl 3206
law 3228
subst 3227 19 20 199 3229
subst 3208 3209 3182 3226 3230
addS 18 1
law 3232
subst 3205 3206 3182 3231 3233
intro 3234
gen 3235
mp 3185 3203 3236
gen 3237
gen 3238
mp 24 3180 3239
intro 3240
+ 818 5
= 2815 3242
imp 14 3243
all 3244
= 1014 2
ind 14
= 2827 1
+ 0 5
= 1 3249
spec 3 1 199
refl 2
law 3252
subst 3250 2 1 3251 3253
subst 3248 1 2 3254 2852
mp 3246 3247 3255
= 2858 1
= 2862 1
s 13
+ 6 17
= 1 3260
spec 11 1 199
spec 10 5 3262
refl 3242
law 3264
subst 3261 3242 3259 3263 3265
= 2862 818
refl 9
law 3268
subst 3267 8 13 199 3269
subst 3258 3259 3242 3266 3270
subst 3257 9 3242 3271 2914
intro 3272
gen 3273
mp 3245 3256 3274
gen 3275
mp 16 3241 3276
intro 3277
+ 6 818
s 2815
= 3279 3280
imp 10 3281
all 3282
+ 818 0
s 1014
= 3284 3285
ind 10
+ 6 0
= 3288 1
= 6 818
refl 818
law 3291
subst 3290 1 1014 3196 3292
add0 818
law 3294
subst 3289 818 3285 3293 3295
mp 3286 3287 3296
+ 2998 6
= 3298 1
s 7
+ 2998 5
s 3301
= 3302 1
s 9
s 2862
= 3305 818
refl 3304
law 3307
subst 3306 9 2815 3218 3308
= 3302 818
refl 3300
law 3311
subst 3310 7 9 199 3312
subst 3303 3304 3280 3309 3313
addS 6 1
law 3315
subst 3299 3300 3280 3314 3316
intro 3317
gen 3318
mp 3283 3297 3319
gen 3320
mp 12 3278 3321
intro 3322
+ 0 818
= 3324 818
imp 3 3325
all 3326
+ 0 0
= 3328 0
ind 3
add0 0
law 3331
mp 3329 3330 3332
+ 0 6
= 3334 1
s 2
s 3249
= 3337 818
refl 3336
law 3339
subst 3338 2 1 199 3340
addS 0 1
law 3342
subst 3335 3336 818 3341 3343
intro 3344
gen 3345
mp 3327 3333 3346
mp 4 3323 3347"
run_cmd AtomIndexMeta.Checked.install ``target ``certificate `AtomIndexReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ AtomIndexKernel.Derives .pa [] target :=
  (AtomIndexKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : AtomIndexKernel.Env) : AtomIndexKernel.Holds ρ target :=
  AtomIndexKernel.accept_sound verified ρ
theorem paConsistent : ¬ AtomIndexKernel.Derives .pa [] .bot := AtomIndexKernel.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((n0 + n0) + ((0 * n0) + ((Nat.succ (Nat.succ 0)) * n1))) = ((n1 + n1) + (((Nat.succ (Nat.succ 0)) * n0) + (0 * n1)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 + n2) + (n0 + n3)) = ((n0 + n3) + (n1 + n2))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 + n3) + (n0 + n2)) = ((n0 + n2) + (n1 + n3))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 + n2) + (n1 + n3)) = ((n1 + n3) + (n0 + n2))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n2 + n1) + (n0 + n3)) = ((n3 + n0) + (n1 + n2))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((Nat.succ (Nat.succ 0)) * n0) + (0 * n1)) + (((Nat.succ (Nat.succ 0)) * n2) + (0 * n3))) + ((0 * (n0 + n2)) + ((Nat.succ (Nat.succ 0)) * (n1 + n3)))) = ((((0 * n0) + ((Nat.succ (Nat.succ 0)) * n1)) + ((0 * n2) + ((Nat.succ (Nat.succ 0)) * n3))) + (((Nat.succ (Nat.succ 0)) * (n0 + n2)) + (0 * (n1 + n3))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((Nat.succ (Nat.succ 0)) * n0) + (0 * n1)) + ((0 * n2) + ((Nat.succ (Nat.succ 0)) * n3))) + ((0 * (n0 + n3)) + ((Nat.succ (Nat.succ 0)) * (n1 + n2)))) = ((((0 * n0) + ((Nat.succ (Nat.succ 0)) * n1)) + (((Nat.succ (Nat.succ 0)) * n2) + (0 * n3))) + (((Nat.succ (Nat.succ 0)) * (n0 + n3)) + (0 * (n1 + n2))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((((Nat.succ (Nat.succ 0)) * n0) + (0 * n1)) + (Nat.succ 0)) + ((((Nat.succ (Nat.succ 0)) * n2) + (0 * n3)) + (Nat.succ 0))) + ((0 * ((n0 + n2) + (Nat.succ 0))) + ((Nat.succ (Nat.succ 0)) * ((n1 + n3) + 0)))) = (((((0 * n0) + ((Nat.succ (Nat.succ 0)) * n1)) + 0) + (((0 * n2) + ((Nat.succ (Nat.succ 0)) * n3)) + 0)) + (((Nat.succ (Nat.succ 0)) * ((n0 + n2) + (Nat.succ 0))) + (0 * ((n1 + n3) + 0))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((((Nat.succ (Nat.succ 0)) * n0) + (0 * n1)) + (Nat.succ 0)) + (((0 * n2) + ((Nat.succ (Nat.succ 0)) * n3)) + 0)) + ((0 * (n0 + n3)) + ((Nat.succ (Nat.succ 0)) * (n1 + n2)))) = (((((0 * n0) + ((Nat.succ (Nat.succ 0)) * n1)) + 0) + ((((Nat.succ (Nat.succ 0)) * n2) + (0 * n3)) + (Nat.succ 0))) + (((Nat.succ (Nat.succ 0)) * (n0 + n3)) + (0 * (n1 + n2))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  AtomIndexKernel.export_negative verified AtomIndexKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 + n0) + ((0 * n0) + ((Nat.succ (Nat.succ 0)) * n1))) = ((n1 + n1) + (((Nat.succ (Nat.succ 0)) * n0) + (0 * n1)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 + n2) + (n0 + n3)) = ((n0 + n3) + (n1 + n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 + n3) + (n0 + n2)) = ((n0 + n2) + (n1 + n3))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 + n2) + (n1 + n3)) = ((n1 + n3) + (n0 + n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n2 + n1) + (n0 + n3)) = ((n3 + n0) + (n1 + n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((Nat.succ (Nat.succ 0)) * n0) + (0 * n1)) + (((Nat.succ (Nat.succ 0)) * n2) + (0 * n3))) + ((0 * (n0 + n2)) + ((Nat.succ (Nat.succ 0)) * (n1 + n3)))) = ((((0 * n0) + ((Nat.succ (Nat.succ 0)) * n1)) + ((0 * n2) + ((Nat.succ (Nat.succ 0)) * n3))) + (((Nat.succ (Nat.succ 0)) * (n0 + n2)) + (0 * (n1 + n3))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((Nat.succ (Nat.succ 0)) * n0) + (0 * n1)) + ((0 * n2) + ((Nat.succ (Nat.succ 0)) * n3))) + ((0 * (n0 + n3)) + ((Nat.succ (Nat.succ 0)) * (n1 + n2)))) = ((((0 * n0) + ((Nat.succ (Nat.succ 0)) * n1)) + (((Nat.succ (Nat.succ 0)) * n2) + (0 * n3))) + (((Nat.succ (Nat.succ 0)) * (n0 + n3)) + (0 * (n1 + n2))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((((Nat.succ (Nat.succ 0)) * n0) + (0 * n1)) + (Nat.succ 0)) + ((((Nat.succ (Nat.succ 0)) * n2) + (0 * n3)) + (Nat.succ 0))) + ((0 * ((n0 + n2) + (Nat.succ 0))) + ((Nat.succ (Nat.succ 0)) * ((n1 + n3) + 0)))) = (((((0 * n0) + ((Nat.succ (Nat.succ 0)) * n1)) + 0) + (((0 * n2) + ((Nat.succ (Nat.succ 0)) * n3)) + 0)) + (((Nat.succ (Nat.succ 0)) * ((n0 + n2) + (Nat.succ 0))) + (0 * ((n1 + n3) + 0))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((((Nat.succ (Nat.succ 0)) * n0) + (0 * n1)) + (Nat.succ 0)) + (((0 * n2) + ((Nat.succ (Nat.succ 0)) * n3)) + 0)) + ((0 * (n0 + n3)) + ((Nat.succ (Nat.succ 0)) * (n1 + n2)))) = (((((0 * n0) + ((Nat.succ (Nat.succ 0)) * n1)) + 0) + ((((Nat.succ (Nat.succ 0)) * n2) + (0 * n3)) + (Nat.succ 0))) + (((Nat.succ (Nat.succ 0)) * (n0 + n3)) + (0 * (n1 + n2))))))))))))))))) :=
  AtomIndexKernel.export_correct verified AtomIndexKernel.emptyEnv em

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
end AtomIndexReplay
