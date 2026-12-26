-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact PadicLogReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace PadicLogKernel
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

end PadicLogKernel



namespace PadicLogKernel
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

end PadicLogKernel



namespace PadicLogKernel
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

end PadicLogKernel



namespace PadicLogKernel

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

end PadicLogKernel



namespace PadicLogKernel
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

end PadicLogKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace PadicLogKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``PadicLogKernel.Term.var
  | "z" => some ``PadicLogKernel.Term.zero
  | "s" => some ``PadicLogKernel.Term.succ
  | "+" => some ``PadicLogKernel.Term.add
  | "*" => some ``PadicLogKernel.Term.mul
  | "bot" => some ``PadicLogKernel.Form.bot
  | "=" => some ``PadicLogKernel.Form.eq
  | "in" => some ``PadicLogKernel.Form.mem
  | "imp" => some ``PadicLogKernel.Form.imp
  | "all" => some ``PadicLogKernel.Form.allN
  | "allS" => some ``PadicLogKernel.Form.allS
  | "refl" => some ``PadicLogKernel.Law.refl
  | "inj" => some ``PadicLogKernel.Law.injective
  | "nz" => some ``PadicLogKernel.Law.nonzero
  | "add0" => some ``PadicLogKernel.Law.addZero
  | "addS" => some ``PadicLogKernel.Law.addSucc
  | "mul0" => some ``PadicLogKernel.Law.mulZero
  | "mulS" => some ``PadicLogKernel.Law.mulSucc
  | "?" => some ``PadicLogKernel.Proof.hole
  | "hyp" => some ``PadicLogKernel.Proof.hyp
  | "law" => some ``PadicLogKernel.Proof.law
  | "intro" => some ``PadicLogKernel.Proof.intro
  | "mp" => some ``PadicLogKernel.Proof.app
  | "dne" => some ``PadicLogKernel.Proof.dne
  | "gen" => some ``PadicLogKernel.Proof.genN
  | "genS" => some ``PadicLogKernel.Proof.genS
  | "spec" => some ``PadicLogKernel.Proof.specN
  | "specS" => some ``PadicLogKernel.Proof.specS
  | "subst" => some ``PadicLogKernel.Proof.subst
  | "ind" => some ``PadicLogKernel.Proof.ind
  | "comp" => some ``PadicLogKernel.Proof.comp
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

end PadicLogKernel.Export



namespace PadicLogMeta.Direct
open PadicLogKernel Lean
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
  | term (t : PadicLogKernel.Term)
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

def termM : PadicLogKernel.Term → M Expr
  | .var n => do aM ``PadicLogKernel.Term.var #[← natM n]
  | .zero => cM ``PadicLogKernel.Term.zero
  | .succ x => do aM ``PadicLogKernel.Term.succ #[← termM x]
  | .add x y => do aM ``PadicLogKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``PadicLogKernel.Term.mul #[← termM x,← termM y]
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

end PadicLogMeta.Direct

open PadicLogKernel Lean
namespace PadicLogMeta.Checked
open PadicLogMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (PadicLogKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : PadicLogKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : PadicLogKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end PadicLogMeta.Checked

namespace PadicLogMeta.Checked
open PadicLogKernel Lean Direct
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
end PadicLogMeta.Checked



namespace PadicLogReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : PadicLogKernel.Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n6
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n7
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
v n4
= 27 0
imp 28 7
+ 13 3
= 30 1
imp 31 7
all 32
imp 33 7
imp 34 28
v n5
= 36 0
imp 37 28
* 1 11
s 39
= 4 40
imp 41 7
all 42
imp 43 7
v n2
* 3 40
+ 46 1
= 45 47
imp 48 7
all 49
imp 50 7
imp 51 7
imp 44 52
imp 53 7
s 45
+ 55 3
v n10
= 56 57
imp 58 7
all 59
imp 60 7
s 11
+ 62 3
v n3
* 55 64
s 65
= 63 66
imp 67 7
all 68
imp 69 7
* 3 66
+ 71 11
= 27 72
imp 73 7
all 74
imp 75 7
imp 76 7
imp 70 77
imp 78 7
v n12
* 11 80
s 81
+ 82 3
s 55
* 84 64
s 85
= 83 86
imp 87 7
all 88
imp 89 7
* 3 86
+ 91 81
= 27 92
imp 93 7
all 94
imp 95 7
imp 96 7
imp 90 97
imp 98 7
imp 79 99
imp 61 100
all 101
all 102
s 64
+ 104 3
v n8
s 106
* 107 11
s 108
= 105 109
imp 110 7
all 111
imp 112 7
* 3 109
+ 114 64
= 45 115
imp 116 7
all 117
imp 118 7
imp 119 7
imp 113 120
imp 121 7
imp 122 7
imp 103 123
imp 124 7
imp 125 7
imp 54 126
imp 127 7
imp 128 7
all 129
imp 130 7
imp 131 7
all 132
imp 133 7
* 3 11
= 135 5
imp 136 7
imp 134 137
imp 138 7
imp 139 7
all 140
imp 141 7
= 4 13
imp 143 7
all 144
imp 145 7
imp 37 7
* 13 3
= 148 11
imp 149 7
all 150
imp 151 7
imp 152 7
imp 147 153
imp 146 154
imp 155 7
imp 142 156
imp 157 7
imp 158 7
imp 38 159
imp 160 7
imp 161 7
imp 35 162
imp 163 7
imp 164 7
all 165
imp 166 7
imp 26 167
imp 26 7
= 64 0
imp 169 170
imp 171 7
imp 168 172
imp 173 7
+ 5 3
= 175 1
imp 176 7
all 177
imp 178 7
= 45 0
imp 179 180
imp 28 180
+ 1 3
= 183 36
imp 184 7
all 185
imp 186 7
= 56 106
imp 188 7
all 189
imp 190 7
v n11
* 11 192
s 193
+ 194 3
= 195 86
imp 196 7
all 197
imp 198 7
+ 91 193
= 27 200
imp 201 7
all 202
imp 203 7
imp 204 7
imp 199 205
imp 206 7
imp 79 207
imp 191 208
all 209
all 210
s 5
* 212 11
s 213
= 105 214
imp 215 7
all 216
imp 217 7
* 3 214
+ 219 64
= 45 220
imp 221 7
all 222
imp 223 7
imp 224 7
imp 218 225
imp 226 7
imp 227 7
imp 211 228
imp 229 7
imp 230 7
imp 54 231
imp 232 7
imp 233 7
all 234
imp 235 7
imp 236 7
all 237
imp 238 7
+ 11 3
= 240 5
imp 241 7
all 242
imp 243 7
+ 212 3
* 11 13
= 245 246
imp 247 7
all 248
imp 249 7
imp 250 7
imp 244 251
imp 252 7
imp 253 7
imp 239 254
imp 255 7
imp 256 7
all 257
imp 258 7
imp 187 259
imp 10 260
imp 261 7
imp 182 262
imp 263 7
imp 264 7
imp 181 265
imp 266 7
* 11 57
s 268
+ 269 3
= 270 86
imp 271 7
all 272
imp 273 7
+ 91 268
= 27 275
imp 276 7
all 277
imp 278 7
imp 279 7
imp 274 280
imp 281 7
imp 79 282
imp 191 283
all 284
all 285
s 27
+ 287 3
= 288 214
imp 289 7
all 290
imp 291 7
+ 219 27
= 45 293
imp 294 7
all 295
imp 296 7
imp 297 7
imp 292 298
imp 299 7
imp 300 7
imp 286 301
imp 302 7
imp 303 7
imp 54 304
imp 305 7
imp 306 7
all 307
imp 308 7
imp 309 7
all 310
imp 311 7
= 56 107
imp 313 7
all 314
imp 315 7
imp 316 283
all 317
all 318
s 212
* 320 11
s 321
= 105 322
imp 323 7
all 324
imp 325 7
* 3 322
+ 327 64
= 45 328
imp 329 7
all 330
imp 331 7
imp 332 7
imp 326 333
imp 334 7
imp 335 7
imp 319 336
imp 337 7
imp 338 7
imp 54 339
imp 340 7
imp 341 7
all 342
imp 343 7
imp 344 7
all 345
imp 346 7
= 45 64
s 36
+ 349 3
= 350 11
imp 351 7
all 352
imp 353 7
imp 348 354
imp 354 348
imp 356 7
imp 355 357
imp 358 7
imp 347 359
imp 312 360
imp 267 361
imp 174 362
imp 29 363
imp 26 364
all 365
all 366
all 367
all 368
all 369
all 370"
noncomputable def certificate : PadicLogKernel.Proof :=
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
s 51
+ 221 1
= 222 117
imp 223 89
all 224
imp 225 89
+ 51 1
= 227 17
imp 228 89
all 229
imp 230 89
= 118 51
imp 232 89
all 233
imp 234 89
imp 235 196
= 5 0
imp 237 196
* 51 5
s 239
= 222 240
imp 241 89
all 242
imp 243 89
* 1 240
+ 245 51
= 17 246
imp 247 89
all 248
imp 249 89
imp 250 89
imp 244 251
imp 252 89
v n6
= 174 254
imp 255 89
all 256
imp 257 89
* 173 117
s 259
= 7 260
imp 261 89
all 262
imp 263 89
* 1 260
+ 265 5
= 132 266
imp 267 89
all 268
imp 269 89
imp 270 89
imp 264 271
imp 272 89
v n8
* 5 274
s 275
+ 276 1
s 173
* 278 117
s 279
= 277 280
imp 281 89
all 282
imp 283 89
* 1 280
+ 285 275
= 132 286
imp 287 89
all 288
imp 289 89
imp 290 89
imp 284 291
imp 292 89
imp 273 293
imp 258 294
all 295
all 296
s 117
+ 298 1
s 132
* 300 5
s 301
= 299 302
imp 303 89
all 304
imp 305 89
* 1 302
+ 307 117
= 17 308
imp 309 89
all 310
imp 311 89
imp 312 89
imp 306 313
imp 314 89
imp 315 89
imp 297 316
imp 317 89
imp 318 89
imp 253 319
imp 320 89
imp 321 89
all 322
imp 323 89
imp 324 89
all 325
imp 326 89
= 8 117
imp 328 89
all 329
imp 330 89
* 5 132
= 299 332
imp 333 89
all 334
imp 335 89
imp 336 89
imp 331 337
imp 338 89
imp 339 89
imp 327 340
imp 341 89
imp 342 89
all 343
imp 344 89
imp 231 345
imp 226 346
imp 347 89
imp 238 348
imp 349 89
imp 350 89
imp 236 351
imp 352 89
imp 353 345
imp 231 354
imp 226 355
all 356
all 357
all 358
= 227 5
imp 360 89
all 361
imp 362 89
= 25 69
imp 364 89
all 365
imp 366 89
imp 363 367
all 368
all 369
= 70 5
imp 371 89
all 372
imp 373 89
imp 197 113
imp 374 375
all 376
all 377
= 174 0
imp 379 89
all 380
imp 381 89
v n5
* 5 383
s 384
+ 385 1
= 386 280
imp 387 89
all 388
imp 389 89
+ 285 384
= 132 391
imp 392 89
all 393
imp 394 89
imp 395 89
imp 390 396
imp 397 89
imp 273 398
imp 382 399
all 400
all 401
imp 253 89
imp 402 403
imp 404 89
imp 405 89
imp 253 406
imp 407 89
imp 408 89
all 409
imp 410 89
imp 411 89
all 412
imp 413 89
all 414
= 227 6
imp 416 89
all 417
imp 418 89
all 419
= 227 69
imp 421 89
all 422
imp 423 89
imp 363 424
imp 231 425
all 426
all 427
* 117 1
= 429 17
imp 430 89
all 431
imp 432 89
= 429 69
imp 434 89
all 435
imp 436 89
imp 433 437
all 438
all 439
all 440
imp 178 113
all 442
all 443
= 59 17
imp 445 89
all 446
imp 447 89
imp 331 448
imp 363 449
all 450
imp 126 89
imp 451 452
imp 453 89
imp 454 89
imp 363 455
imp 456 89
imp 457 89
all 458
imp 459 89
all 460
all 461
= 7 298
imp 463 89
all 464
imp 465 89
* 298 1
+ 467 5
= 468 17
imp 469 89
all 470
imp 471 89
imp 472 89
imp 466 473
imp 474 89
imp 475 89
all 476
imp 477 89
all 478
all 479
* 260 1
+ 481 5
= 482 132
imp 483 89
all 484
imp 485 89
imp 486 89
imp 264 487
imp 488 89
imp 489 273
all 490
all 491
all 492
all 493
imp 273 89
all 495
imp 496 89
all 497
all 498
all 499
imp 363 202
all 501
* 5 5
* 5 503
s 504
= 58 505
imp 506 89
all 507
imp 508 89
imp 363 509
all 510
* 117 17
* 512 59
* 153 70
= 513 514
all 515
all 516
all 517
all 518
= 227 132
imp 520 89
all 521
imp 522 89
= 8 132
imp 524 89
all 525
imp 526 89
= 59 383
imp 528 89
all 529
imp 530 89
imp 527 531
imp 363 532
all 533
= 25 117
imp 535 89
all 536
imp 537 89
= 7 17
imp 539 89
all 540
imp 541 89
* 173 383
s 543
* 544 5
* 298 383
s 546
* 547 1
s 548
= 545 549
imp 550 89
all 551
imp 552 89
imp 553 89
all 554
imp 555 89
imp 542 556
imp 538 557
imp 534 558
imp 523 559
all 560
all 561
all 562
all 563
s 70
* 5 565
+ 566 1
* 17 567
s 568
s 69
* 570 565
= 569 571
all 572
all 573
all 574
= 59 117
imp 576 89
all 577
imp 578 89
imp 209 579
imp 363 580
all 581
= 7 117
imp 583 89
all 584
imp 585 89
* 6 132
s 587
* 588 1
* 298 132
s 590
* 591 17
s 592
= 589 593
imp 594 89
all 595
imp 596 89
imp 586 597
all 598
imp 599 89
all 600
imp 601 89
imp 582 602
imp 231 603
all 604
all 605
s 467
+ 512 5
* 607 608
+ 17 609
* 1 608
+ 611 17
* 612 298
+ 613 5
= 610 614
all 615
all 616
all 617
all 618
= 174 591
imp 620 89
all 621
imp 622 89
* 1 591
+ 624 17
= 383 625
imp 626 89
all 627
imp 628 89
imp 629 89
imp 623 630
imp 631 89
* 591 1
= 633 5
imp 634 89
all 635
imp 636 89
+ 383 5
= 638 625
imp 639 89
all 640
imp 641 89
imp 642 89
imp 623 643
imp 644 89
imp 637 645
imp 632 646
all 647
all 648
all 649
all 650
all 651
= 227 117
imp 653 89
all 654
imp 655 89
= 59 132
imp 657 89
all 658
imp 659 89
imp 331 660
imp 363 661
all 662
= 5 625
imp 664 89
all 665
imp 666 89
imp 667 89
imp 623 668
imp 669 89
= 174 383
imp 671 89
all 672
imp 673 89
* 173 254
s 675
= 7 676
imp 677 89
all 678
imp 679 89
v n7
* 1 676
+ 682 5
= 681 683
imp 684 89
all 685
imp 686 89
imp 687 89
imp 680 688
imp 689 89
= 117 683
imp 691 89
all 692
imp 693 89
imp 694 89
imp 680 695
imp 696 89
imp 690 697
imp 674 698
all 699
all 700
imp 701 89
imp 670 702
imp 703 89
imp 704 89
all 705
imp 706 89
imp 331 707
imp 663 708
imp 656 709
all 710
all 711
all 712
all 713
imp 273 527
all 715
all 716
all 717
all 718
imp 205 542
all 720
all 721
+ 300 1
s 383
= 723 724
imp 725 89
all 726
imp 727 89
+ 301 117
= 729 383
* 300 1
+ 731 17
= 732 383
imp 733 209
imp 730 734
imp 728 735
all 736
all 737
all 738
all 739
all 740
all 741
= 174 298
imp 743 89
all 744
imp 745 89
+ 467 17
= 747 132
imp 748 89
all 749
imp 750 89
imp 751 89
imp 746 752
imp 753 89
= 468 132
imp 755 89
all 756
imp 757 89
imp 758 89
imp 466 759
imp 760 89
imp 761 109
imp 754 762
all 763
all 764
all 765
all 766
imp 273 489
all 768
all 769
all 770
all 771
= 7 591
imp 773 89
all 774
imp 775 89
+ 624 5
= 383 777
imp 778 89
all 779
imp 780 89
imp 781 89
imp 776 782
imp 783 89
imp 784 109
imp 632 785
all 786
all 787
all 788
all 789
all 790
= 133 5
imp 792 89
all 793
imp 794 89
* 173 132
s 796
= 7 797
imp 798 89
all 799
imp 800 89
* 1 797
+ 802 5
= 117 803
imp 804 89
all 805
imp 806 89
imp 807 89
imp 801 808
imp 809 89
imp 690 810
imp 674 811
all 812
all 813
imp 814 89
all 815
imp 816 89
imp 795 817
imp 451 818
imp 363 819
all 820
all 821
all 822
all 823
* 173 681
s 825
= 7 826
imp 827 89
all 828
imp 829 89
* 1 826
+ 831 5
= 274 832
imp 833 89
all 834
imp 835 89
imp 836 89
imp 830 837
imp 838 89
imp 839 273
imp 258 840
all 841
all 842
imp 843 89
imp 315 844
imp 845 89
imp 846 89
all 847
imp 848 89
imp 849 89
all 850
imp 851 89
all 852
all 853
all 854
all 855
* 173 274
s 857
= 7 858
imp 859 89
all 860
imp 861 89
v n9
* 1 858
+ 864 5
= 863 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 862 870
imp 871 89
imp 872 690
imp 674 873
all 874
all 875
= 174 117
imp 877 89
all 878
imp 879 89
= 383 803
imp 881 89
all 882
imp 883 89
imp 884 89
imp 801 885
imp 886 89
imp 887 690
imp 880 888
imp 876 889
all 890
all 891
all 892
all 893
all 894
all 895
all 896
* 5 681
s 898
+ 899 1
= 900 280
imp 901 89
all 902
imp 903 89
+ 285 898
= 132 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 904 910
imp 911 89
imp 273 912
imp 258 913
all 914
all 915
imp 916 316
imp 917 89
imp 918 89
imp 253 919
imp 920 89
imp 921 89
all 922
imp 923 89
imp 924 89
all 925
imp 926 89
s 254
= 174 928
imp 929 89
all 930
imp 931 89
imp 932 913
all 933
all 934
* 117 383
s 936
+ 937 1
s 300
* 939 5
s 940
= 938 941
imp 942 89
all 943
imp 944 89
* 1 941
+ 946 936
= 17 947
imp 948 89
all 949
imp 950 89
imp 951 89
imp 945 952
imp 953 89
imp 954 89
imp 935 955
imp 956 89
imp 957 89
imp 253 958
imp 959 89
imp 960 89
all 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 927 966
all 967
all 968
all 969
imp 927 89
all 971
imp 972 89
all 973
all 974
* 5 254
s 976
+ 977 1
= 978 280
imp 979 89
all 980
imp 981 89
+ 285 976
= 132 983
imp 984 89
all 985
imp 986 89
imp 987 89
imp 982 988
imp 989 89
imp 273 990
imp 382 991
all 992
all 993
= 299 240
imp 995 89
all 996
imp 997 89
+ 245 117
= 17 999
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
imp 998 1004
imp 1005 89
imp 1006 89
imp 994 1007
imp 1008 89
imp 1009 89
imp 253 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
= 1 51
imp 1018 1019
all 1020
all 1021
= 299 941
imp 1023 89
all 1024
imp 1025 89
+ 946 117
= 17 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 1026 1032
imp 1033 89
imp 1034 89
imp 935 1035
imp 1036 89
imp 1037 89
imp 253 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
= 174 681
imp 1047 89
all 1048
imp 1049 89
imp 1050 294
all 1051
all 1052
* 724 5
s 1054
= 299 1055
imp 1056 89
all 1057
imp 1058 89
* 1 1055
+ 1060 117
= 17 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1059 1066
imp 1067 89
imp 1068 89
imp 1053 1069
imp 1070 89
imp 1071 89
imp 253 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
* 1 117
= 5 1081
imp 1082 89
imp 1080 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
imp 1046 1088
all 1089
all 1090
all 1091
= 723 1055
imp 1093 89
all 1094
imp 1095 89
+ 1060 132
= 17 1097
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 1096 1102
imp 1103 89
imp 1104 89
imp 1053 1105
imp 1106 89
imp 1107 89
imp 253 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1080 109
imp 1116 1117
all 1118
all 1119
all 1120
all 1121
* 5 863
s 1123
+ 1124 1
= 1125 280
imp 1126 89
all 1127
imp 1128 89
+ 285 1123
= 132 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
imp 1129 1135
imp 1136 89
imp 273 1137
imp 258 1138
all 1139
all 1140
imp 1141 316
imp 1142 89
imp 1143 89
imp 253 1144
imp 1145 89
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
all 1150
imp 1151 89
+ 274 254
= 174 1153
imp 1154 89
all 1155
imp 1156 89
imp 1157 1138
all 1158
all 1159
* 383 117
s 1161
+ 1162 1
+ 254 132
s 1164
* 1165 5
s 1166
= 1163 1167
imp 1168 89
all 1169
imp 1170 89
* 1 1167
+ 1172 1161
= 17 1173
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
imp 1171 1178
imp 1179 89
imp 1180 89
imp 1160 1181
imp 1182 89
imp 1183 89
imp 253 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1152 1192
all 1193
all 1194
imp 927 1195
all 1196
all 1197
all 1198
= 174 274
imp 1200 89
all 1201
imp 1202 89
imp 1203 1138
all 1204
all 1205
* 928 5
s 1207
= 723 1208
imp 1209 89
all 1210
imp 1211 89
* 1 1208
+ 1213 132
= 17 1214
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
imp 1212 1219
imp 1220 89
imp 1221 89
imp 1206 1222
imp 1223 89
imp 1224 89
imp 253 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
all 1231
imp 1232 89
imp 1050 1138
all 1234
all 1235
imp 1236 1069
imp 1237 89
imp 1238 89
imp 253 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
imp 1247 374
imp 1233 1248
imp 137 1249
all 1250
all 1251
all 1252
all 1253
all 1254
imp 927 363
all 1256
all 1257
imp 363 1258
all 1259
= 227 383
imp 1261 89
all 1262
imp 1263 89
imp 1247 113
imp 1233 1265
imp 137 1266
imp 1264 1267
all 1268
all 1269
all 1270
all 1271
all 1272
= 222 383
imp 1274 89
all 1275
imp 1276 89
+ 383 1
= 1278 51
imp 1279 89
all 1280
imp 1281 89
= 17 0
imp 1282 1283
= 117 0
imp 1285 1283
v n10
* 5 1287
s 1288
+ 1289 1
= 1290 280
imp 1291 89
all 1292
imp 1293 89
+ 285 1288
= 132 1295
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
imp 1294 1300
imp 1301 89
imp 273 1302
imp 1203 1303
all 1304
all 1305
= 299 1208
imp 1307 89
all 1308
imp 1309 89
+ 1213 117
= 17 1311
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
imp 1310 1316
imp 1317 89
imp 1318 89
imp 1306 1319
imp 1320 89
imp 1321 89
imp 253 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
= 8 383
imp 1331 89
all 1332
imp 1333 89
+ 724 1
= 1335 976
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
imp 1334 1340
imp 1341 89
imp 1342 89
imp 1330 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 523 1348
imp 1277 1349
imp 1350 89
imp 1286 1351
imp 1352 89
imp 1353 89
imp 1284 1354
imp 1355 89
= 299 17
imp 1357 89
all 1358
imp 1359 89
= 723 5
imp 1361 89
all 1362
imp 1363 89
imp 1152 1364
imp 1360 1365
imp 1356 1366
imp 523 1367
imp 1277 1368
all 1369
all 1370
all 1371
all 1372
all 1373
imp 191 89
imp 1375 209
all 1376
all 1377
= 25 51
imp 1379 89
all 1380
imp 1381 89
imp 1382 196
= 0 0
imp 1384 196
= 222 17
imp 1386 89
all 1387
imp 1388 89
= 227 0
imp 1390 89
all 1391
imp 1392 89
= 8 0
imp 1394 89
all 1395
imp 1396 89
* 5 117
= 227 1398
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
imp 1397 1403
imp 1404 89
imp 1405 89
imp 927 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
imp 1393 1411
imp 1389 1412
imp 1413 89
imp 1385 1414
imp 1415 89
imp 1416 89
imp 1383 1417
imp 1418 89
imp 1419 196
all 1420
all 1421
imp 353 196
imp 235 1423
all 1424
all 1425
all 1426
= 133 51
imp 1428 89
all 1429
imp 1430 89
imp 1431 237
imp 1283 237
= 222 132
imp 1434 89
all 1435
imp 1436 89
= 723 384
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
imp 527 1442
imp 1443 89
imp 1444 89
imp 1247 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
imp 656 1450
imp 1437 1451
imp 1452 89
imp 1433 1453
imp 1454 89
imp 1455 89
imp 1432 1456
imp 1457 89
imp 1431 196
imp 1283 196
imp 1152 1445
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 656 1465
imp 1437 1466
imp 1467 89
imp 1460 1468
imp 1469 89
imp 1470 89
imp 1459 1471
imp 1472 89
imp 1473 109
imp 1458 1474
all 1475
all 1476
all 1477
all 1478
imp 336 1458
imp 331 1480
imp 327 1481
imp 656 1482
imp 1437 1483
all 1484
all 1485
all 1486
all 1487
* 1 17
= 1489 132
imp 1490 89
imp 1330 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 1285 89
* 383 1
= 1498 17
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
imp 1497 1503
imp 1277 1504
imp 1505 89
imp 1496 1506
imp 1507 89
imp 1508 89
imp 1286 1509
imp 1510 89
imp 1511 89
imp 1284 1512
imp 1513 89
= 64 117
imp 1247 1515
imp 1514 1516
all 1517
all 1518
all 1519
all 1520
all 1521
imp 1019 89
= 1 117
imp 1523 1524
imp 660 1525
all 1526
imp 1527 89
imp 226 1528
imp 1529 89
imp 1431 1283
= 132 0
imp 1532 1283
imp 1206 1319
imp 1534 89
imp 1535 89
imp 253 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
= 64 383
imp 1545 89
imp 1544 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 1532 89
* 132 1
= 1553 5
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 1552 1558
imp 1437 1559
imp 1560 89
imp 1551 1561
imp 1562 89
imp 1563 89
imp 1533 1564
imp 1565 89
imp 1566 89
imp 1531 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1530 1572
imp 1530 89
imp 1574 237
imp 1575 89
imp 1573 1576
imp 1577 89
imp 927 660
imp 1578 1579
all 1580
all 1581
all 1582
all 1583
= 1335 5
imp 1585 89
all 1586
imp 1587 89
= 17 117
imp 1588 1589
imp 1589 1588
hyp
s 274
= 174 1593
imp 1594 89
all 1595
imp 1596 89
imp 1597 1303
all 1598
all 1599
s 928
* 1601 5
s 1602
= 299 1603
imp 1604 89
all 1605
imp 1606 89
* 1 1603
+ 1608 117
= 17 1609
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
imp 1607 1614
imp 1615 89
imp 1616 89
imp 1600 1617
imp 1618 89
imp 1619 89
imp 253 1620
imp 1621 89
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
= 299 300
imp 1629 89
all 1630
imp 1631 89
+ 254 1
= 1633 51
imp 1634 89
all 1635
imp 1636 89
imp 1637 1283
= 222 254
imp 1639 89
all 1640
imp 1641 89
v n11
* 5 1643
s 1644
+ 1645 1
= 1646 280
imp 1647 89
all 1648
imp 1649 89
+ 285 1644
= 132 1651
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
imp 1650 1656
imp 1657 89
imp 273 1658
imp 1203 1659
all 1660
all 1661
imp 1662 1319
imp 1663 89
imp 1664 89
imp 253 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
= 8 254
imp 1674 89
all 1675
imp 1676 89
+ 928 1
= 1678 898
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
imp 1677 1683
imp 1684 89
imp 1685 89
imp 1673 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
imp 1264 1691
imp 1642 1692
imp 1693 89
imp 1533 1694
imp 1695 89
imp 1696 89
imp 1638 1697
imp 1698 89
= 222 681
imp 1700 89
all 1701
imp 1702 89
= 227 254
imp 1704 89
all 1705
imp 1706 89
+ 681 1
= 1708 51
imp 1709 89
all 1710
imp 1711 89
imp 1712 1285
= 383 0
imp 1714 1285
= 174 863
imp 1716 89
all 1717
imp 1718 89
v n12
* 5 1720
s 1721
+ 1722 1
= 1723 280
imp 1724 89
all 1725
imp 1726 89
+ 285 1721
= 132 1728
imp 1729 89
all 1730
imp 1731 89
imp 1732 89
imp 1727 1733
imp 1734 89
imp 273 1735
imp 1719 1736
all 1737
all 1738
s 681
* 1740 5
s 1741
= 299 1742
imp 1743 89
all 1744
imp 1745 89
* 1 1742
+ 1747 117
= 17 1748
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 1746 1753
imp 1754 89
imp 1755 89
imp 1739 1756
imp 1757 89
imp 1758 89
imp 253 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
= 8 681
imp 1768 89
all 1769
imp 1770 89
+ 1740 1
= 1772 275
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
imp 1771 1777
imp 1778 89
imp 1779 89
imp 1767 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
imp 1707 1785
imp 1703 1786
imp 1787 89
imp 1715 1788
imp 1789 89
imp 1790 89
imp 1713 1791
imp 1792 89
s 863
= 174 1794
imp 1795 89
all 1796
imp 1797 89
imp 1798 1659
all 1799
all 1800
s 1740
* 1802 5
s 1803
= 299 1804
imp 1805 89
all 1806
imp 1807 89
* 1 1804
+ 1809 117
= 17 1810
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
imp 1808 1815
imp 1816 89
imp 1817 89
imp 1801 1818
imp 1819 89
imp 1820 89
imp 253 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
= 1678 5
imp 1830 89
all 1831
imp 1832 89
imp 1829 1833
imp 728 1834
imp 1793 1835
imp 1707 1836
imp 1703 1837
= 222 274
imp 1839 89
all 1840
imp 1841 89
= 227 681
imp 1843 89
all 1844
imp 1845 89
+ 274 1
= 1847 51
imp 1848 89
all 1849
imp 1850 89
imp 1851 1532
= 254 0
imp 1853 1532
= 174 1287
imp 1855 89
all 1856
imp 1857 89
v n13
* 5 1859
s 1860
+ 1861 1
= 1862 280
imp 1863 89
all 1864
imp 1865 89
+ 285 1860
= 132 1867
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
imp 1866 1872
imp 1873 89
imp 273 1874
imp 1858 1875
all 1876
all 1877
* 1593 5
s 1879
= 299 1880
imp 1881 89
all 1882
imp 1883 89
* 1 1880
+ 1885 117
= 17 1886
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
imp 1884 1891
imp 1892 89
imp 1893 89
imp 1878 1894
imp 1895 89
imp 1896 89
imp 253 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
= 8 274
imp 1906 89
all 1907
imp 1908 89
+ 1593 1
= 1910 1123
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
imp 1909 1915
imp 1916 89
imp 1917 89
imp 1905 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1846 1923
imp 1842 1924
imp 1925 89
imp 1854 1926
imp 1927 89
imp 1928 89
imp 1852 1929
imp 1930 89
= 1335 17
imp 1932 89
all 1933
imp 1934 89
imp 258 1736
all 1936
all 1937
imp 1938 316
imp 1939 89
imp 1940 89
imp 253 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
= 1772 5
imp 1950 89
all 1951
imp 1952 89
imp 1949 1953
imp 1935 1954
imp 1931 1955
imp 1846 1956
imp 1842 1957
all 1958
= 222 863
imp 1960 89
all 1961
imp 1962 89
= 227 274
imp 1964 89
all 1965
imp 1966 89
+ 863 1
= 1968 51
imp 1969 89
all 1970
imp 1971 89
imp 1972 1283
= 681 0
imp 1974 1283
v n14
* 5 1976
s 1977
+ 1978 1
= 1979 280
imp 1980 89
all 1981
imp 1982 89
+ 285 1977
= 132 1984
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
imp 1983 1989
imp 1990 89
imp 273 1991
imp 1203 1992
all 1993
all 1994
imp 1995 1319
imp 1996 89
imp 1997 89
imp 253 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
= 8 863
imp 2007 89
all 2008
imp 2009 89
+ 1794 1
= 2011 1288
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
imp 2010 2016
imp 2017 89
imp 2018 89
imp 2006 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 1967 2024
imp 1963 2025
imp 2026 89
imp 1975 2027
imp 2028 89
imp 2029 89
imp 1973 2030
imp 2031 89
imp 258 1875
all 2033
all 2034
imp 2035 316
imp 2036 89
imp 2037 89
imp 253 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
= 1910 5
imp 2047 89
all 2048
imp 2049 89
imp 2046 2050
imp 1360 2051
imp 2032 2052
imp 1967 2053
imp 1963 2054
all 2055
all 2056
= 222 1287
imp 2058 89
all 2059
imp 2060 89
+ 1287 1
= 2062 51
imp 2063 89
all 2064
imp 2065 89
imp 2066 1283
v n15
* 5 2068
s 2069
+ 2070 1
= 2071 280
imp 2072 89
all 2073
imp 2074 89
+ 285 2069
= 132 2076
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
imp 2075 2081
imp 2082 89
imp 273 2083
imp 1203 2084
all 2085
all 2086
imp 2087 1319
imp 2088 89
imp 2089 89
imp 253 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
= 1335 1644
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
imp 1334 2103
imp 2104 89
imp 2105 89
imp 2098 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 523 2111
imp 2061 2112
imp 2113 89
imp 1286 2114
imp 2115 89
imp 2116 89
imp 2067 2117
imp 2118 89
imp 258 1992
all 2120
all 2121
imp 2122 316
imp 2123 89
imp 2124 89
imp 253 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2133 1364
imp 1360 2134
imp 2119 2135
imp 523 2136
imp 2061 2137
all 2138
all 2139
all 2140
spec 1373 383 1592
spec 2141 132 2142
spec 2057 17 2143
spec 1959 298 2144
spec 1838 1 2145
= 59 681
imp 2147 89
all 2148
imp 2149 89
= 1 254
imp 1523 2151
imp 2150 2152
all 2153
imp 2154 89
imp 1642 2155
mp 1642 1592 1592
intro 2157
intro 2158
mp 2156 1592 2159
intro 2160
dne 2161
mp 1642 2146 2162
= 0 132
imp 2164 89
= 2 383
imp 2166 89
all 2167
imp 2168 89
= 0 1
imp 2170 89
imp 2171 363
imp 102 2172
spec 215 0 1592
spec 2173 132 2174
spec 102 132 1592
mp 2169 2175 2176
refl 0
law 2178
subst 196 0 132 1592 2179
mp 1532 1592 2180
intro 2181
mp 2165 2177 2182
mp 1264 2163 2183
mp 1699 2184 1592
= 7 724
imp 2186 89
all 2187
imp 2188 89
refl 17
law 2190
subst 1524 17 117 1592 2191
spec 97 298 1592
subst 2189 117 17 2192 2193
mp 1632 2185 2194
mp 1628 2195 1592
intro 2196
mp 1591 1592 2197
imp 1637 1285
imp 1532 1285
imp 1719 1659
all 2201
all 2202
imp 2203 1756
imp 2204 89
imp 2205 89
imp 253 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 1686
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 1264 2219
imp 1642 2220
imp 2221 89
imp 2200 2222
imp 2223 89
imp 2224 89
imp 2199 2225
imp 2226 89
imp 1712 196
imp 1714 196
imp 1949 1780
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 1707 2234
imp 1703 2235
imp 2236 89
imp 2229 2237
imp 2238 89
imp 2239 89
imp 2228 2240
imp 2241 89
= 117 1
imp 2242 2243
imp 1793 2244
imp 1851 237
imp 1853 237
imp 1050 1875
all 2248
all 2249
imp 2250 1069
imp 2251 89
imp 2252 89
imp 253 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 1918
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 1846 2266
imp 1842 2267
imp 2268 89
imp 2247 2269
imp 2270 89
imp 2271 89
imp 2246 2272
imp 2273 89
imp 1851 196
imp 1853 196
imp 2046 1918
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 1846 2281
imp 1842 2282
imp 2283 89
imp 2276 2284
imp 2285 89
imp 2286 89
imp 2275 2287
imp 2288 89
imp 2289 109
imp 2274 2290
all 2291
imp 1972 237
imp 1050 1992
all 2294
all 2295
imp 2296 1069
imp 2297 89
imp 2298 89
imp 253 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
= 723 1288
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
imp 527 2312
imp 2313 89
imp 2314 89
imp 2307 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 656 2320
imp 1963 2321
imp 2322 89
imp 1433 2323
imp 2324 89
imp 2325 89
imp 2293 2326
imp 2327 89
imp 1972 196
imp 2133 2315
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
imp 656 2334
imp 1963 2335
imp 2336 89
imp 1460 2337
imp 2338 89
imp 2339 89
imp 2329 2340
imp 2341 89
imp 2342 109
imp 2328 2343
all 2344
all 2345
spec 1478 383 1592
spec 2346 132 2347
spec 2292 17 2348
spec 2245 117 2349
mp 1699 2350 1592
* 17 254
= 1335 2352
imp 2353 89
all 2354
imp 2355 89
= 25 383
imp 2357 89
all 2358
imp 2359 89
imp 1306 1222
imp 2361 89
imp 2362 89
imp 253 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 1712 1532
imp 1714 1532
imp 1858 1736
all 2374
all 2375
imp 2376 1894
imp 2377 89
imp 2378 89
imp 253 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 1780
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 1707 2392
imp 1703 2393
imp 2394 89
imp 2373 2395
imp 2396 89
imp 2397 89
imp 2372 2398
imp 2399 89
imp 1682 2400
imp 1677 2401
imp 2214 2402
imp 1707 2403
imp 1703 2404
imp 1776 2274
imp 1771 2406
imp 1949 2407
imp 1846 2408
imp 1842 2409
all 2410
= 299 1123
imp 2412 89
all 2413
imp 2414 89
imp 2415 2328
imp 331 2416
imp 2046 2417
imp 656 2418
imp 1963 2419
all 2420
all 2421
spec 1487 383 1592
spec 2422 132 2423
spec 2411 117 2424
spec 2405 5 2425
mp 1642 2426 2162
mp 1264 2427 2183
mp 2371 2428 1592
= 70 383
imp 2430 89
all 2431
imp 2432 89
= 429 5
imp 2434 89
all 2435
imp 2436 89
imp 197 126
imp 2437 2438
spec 377 5 1592
spec 2439 132 2440
imp 2156 89
= 64 254
imp 2443 89
imp 2387 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 1714 89
* 681 1
= 2451 5
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
imp 2450 2456
imp 1703 2457
imp 2458 89
imp 2449 2459
imp 2460 89
imp 2461 89
imp 2373 2462
imp 2463 89
imp 2464 89
imp 2372 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2442 2470
imp 2442 89
imp 2472 1285
imp 2473 89
imp 2471 2474
imp 2475 89
= 59 274
imp 2477 89
all 2478
imp 2479 89
= 1 681
imp 1523 2481
imp 2480 2482
all 2483
imp 2484 89
imp 1703 2485
imp 2486 89
imp 1851 1714
imp 1853 1714
= 174 1643
imp 2490 89
all 2491
imp 2492 89
imp 2493 1875
all 2494
all 2495
* 1794 5
s 2497
= 299 2498
imp 2499 89
all 2500
imp 2501 89
* 1 2498
+ 2503 117
= 17 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
imp 2502 2509
imp 2510 89
imp 2511 89
imp 2496 2512
imp 2513 89
imp 2514 89
imp 253 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
= 64 681
imp 2524 89
imp 2523 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 1853 89
* 274 1
= 2532 5
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
imp 2531 2537
imp 1842 2538
imp 2539 89
imp 2530 2540
imp 2541 89
imp 2542 89
imp 2489 2543
imp 2544 89
imp 2545 89
imp 2488 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2487 2551
imp 2487 89
imp 2553 1532
imp 2554 89
imp 2552 2555
imp 2556 89
= 59 254
imp 2558 89
all 2559
imp 2560 89
imp 2214 2561
imp 2557 2562
= 59 863
imp 2564 89
all 2565
imp 2566 89
= 1 274
imp 1523 2568
imp 2567 2569
all 2570
imp 2571 89
imp 1842 2572
imp 2573 89
= 64 274
imp 2575 89
imp 2006 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 1974 89
* 863 1
= 2583 5
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
imp 2582 2588
imp 1963 2589
imp 2590 89
imp 2581 2591
imp 2592 89
imp 2593 89
imp 1975 2594
imp 2595 89
imp 2596 89
imp 1973 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2574 2602
imp 2574 89
imp 2604 237
imp 2605 89
imp 2603 2606
imp 2607 89
imp 1949 2150
imp 2608 2609
all 2610
= 274 0
imp 2612 1283
= 64 863
imp 2614 89
imp 1544 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2612 89
imp 2621 1558
imp 1437 2622
imp 2623 89
imp 2620 2624
imp 2625 89
imp 2626 89
imp 2613 2627
imp 2628 89
imp 2629 89
imp 1531 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 1530 2635
imp 2636 1576
imp 2637 89
imp 927 2480
imp 2638 2639
all 2640
all 2641
spec 1583 132 1592
spec 2642 383 2643
spec 2611 117 2644
spec 2563 5 2645
mp 2476 2646 1592
mp 2371 2647 1592
mp 2433 2441 2648
mp 1552 2649 1592
mp 2360 2429 2650
* 132 274
s 2652
+ 2653 1
= 2654 1603
imp 2655 89
all 2656
imp 2657 89
+ 1608 2652
= 17 2659
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
imp 2658 2664
imp 2665 89
imp 2666 89
imp 1600 2667
imp 2668 89
imp 2669 89
imp 253 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
= 723 1804
imp 2679 89
all 2680
imp 2681 89
+ 1809 132
= 17 2683
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
imp 2682 2688
imp 2689 89
imp 2690 89
imp 1801 2691
imp 2692 89
imp 2693 89
imp 253 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 1829 109
imp 2702 2703
s 1287
= 174 2705
imp 2706 89
all 2707
imp 2708 89
imp 2709 1736
all 2710
all 2711
s 1593
* 2713 5
s 2714
= 723 2715
imp 2716 89
all 2717
imp 2718 89
* 1 2715
+ 2720 132
= 17 2721
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
imp 2719 2726
imp 2727 89
imp 2728 89
imp 2712 2729
imp 2730 89
imp 2731 89
imp 253 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
= 299 2715
imp 2741 89
all 2742
imp 2743 89
+ 2720 117
= 17 2745
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
imp 2744 2750
imp 2751 89
imp 2752 89
imp 2712 2753
imp 2754 89
imp 2755 89
imp 253 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2764 109
imp 2740 2765
all 2766
imp 2250 1105
imp 2768 89
imp 2769 89
imp 253 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2261 109
imp 2778 2779
all 2780
all 2781
spec 1121 383 1592
spec 2782 298 2783
spec 2767 1 2784
spec 2704 384 2785
mp 1628 2786 1592
* 117 863
s 2788
+ 2789 1
= 2790 1804
imp 2791 89
all 2792
imp 2793 89
+ 1809 2788
= 17 2795
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 2794 2800
imp 2801 89
imp 2802 89
imp 1801 2803
imp 2804 89
imp 2805 89
imp 253 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2214 2814
imp 932 1736
all 2816
all 2817
* 117 1287
s 2819
+ 2820 1
= 2821 941
imp 2822 89
all 2823
imp 2824 89
+ 946 2819
= 17 2826
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
imp 2825 2831
imp 2832 89
imp 2833 89
imp 2818 2834
imp 2835 89
imp 2836 89
imp 253 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 1949 2845
all 2846
spec 969 383 1592
spec 2847 117 2848
spec 2815 5 2849
mp 2371 2850 1592
mp 2678 2787 2851
subst 1833 1 384 2852 1592
mp 2356 2651 2853
mp 2227 2351 2854
intro 2855
mp 1590 2198 2856
intro 2857
intro 2858
intro 2859
intro 2860
intro 2861
intro 2862
intro 2863
gen 2864
gen 2865
gen 2866
gen 2867
gen 2868
gen 2869
intro 2870
= 1 5
imp 382 913
all 2873
all 2874
imp 2875 1007
imp 2876 89
imp 2877 89
imp 253 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 382 294
all 2887
all 2888
imp 2889 1007
imp 2890 89
imp 2891 89
imp 253 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
imp 2900 1019
spec 1021 17 1592
spec 2901 1 2902
imp 674 294
all 2904
all 2905
* 298 5
s 2907
= 723 2908
imp 2909 89
all 2910
imp 2911 89
* 1 2908
+ 2913 132
= 17 2914
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
imp 2912 2919
imp 2920 89
imp 2921 89
imp 2906 2922
imp 2923 89
imp 2924 89
imp 253 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
mp 1575 1592 1592
intro 2934
intro 2935
mp 1577 1592 2936
intro 2937
dne 2938
mp 1574 2939 1592
subst 2933 5 0 2940 1592
mp 2886 2903 2941
refl 1
law 2943
subst 2872 1 51 2942 2944
spec 92 117 1592
subst 531 51 1 2945 2946
mp 660 1592 2947
intro 2948
mp 1573 1592 1592
intro 2950
intro 2951
mp 1577 1592 2952
intro 2953
dne 2954
mp 1530 2955 1592
spec 2431 1 1592
imp 1282 1285
imp 1719 1303
all 2959
all 2960
imp 2961 1756
imp 2962 89
imp 2963 89
imp 253 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
= 1489 254
imp 2973 89
imp 2972 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2450 1503
imp 1277 2980
imp 2981 89
imp 2979 2982
imp 2983 89
imp 2984 89
imp 1715 2985
imp 2986 89
imp 2987 89
imp 2958 2988
imp 2989 89
imp 1544 1545
imp 2990 2991
imp 1637 1532
imp 1858 1659
all 2994
all 2995
imp 2996 1894
imp 2997 89
imp 2998 89
imp 253 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
= 1489 681
imp 3008 89
imp 3007 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
* 254 1
= 3015 17
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
imp 2531 3020
imp 1642 3021
imp 3022 89
imp 3014 3023
imp 3024 89
imp 3025 89
imp 1854 3026
imp 3027 89
imp 3028 89
imp 2993 3029
imp 3030 89
imp 2972 2443
imp 3031 3032
all 3033
imp 1712 1283
imp 1203 1736
all 3036
all 3037
imp 3038 1319
imp 3039 89
imp 3040 89
imp 253 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
= 1489 274
imp 3050 89
imp 3049 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
= 2451 17
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
imp 2582 3061
imp 1703 3062
imp 3063 89
imp 3056 3064
imp 3065 89
imp 3066 89
imp 1975 3067
imp 3068 89
imp 3069 89
imp 3035 3070
imp 3071 89
imp 1050 1659
all 3073
all 3074
imp 3075 1069
imp 3076 89
imp 3077 89
imp 253 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3086 2524
imp 3072 3087
all 3088
all 3089
imp 1851 1283
imp 1203 1875
all 3092
all 3093
imp 3094 1319
imp 3095 89
imp 3096 89
imp 253 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 1491
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
= 2532 17
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
imp 1497 3115
imp 1842 3116
imp 3117 89
imp 3110 3118
imp 3119 89
imp 3120 89
imp 1286 3121
imp 3122 89
imp 3123 89
imp 3091 3124
imp 3125 89
imp 1050 1736
all 3127
all 3128
imp 3129 1069
imp 3130 89
imp 3131 89
imp 253 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 1515
imp 3126 3141
all 3142
all 3143
all 3144
spec 1521 117 1592
spec 3145 132 3146
spec 3090 17 3147
spec 3034 1 3148
spec 2992 5 3149
mp 1569 3150 1592
mp 1116 3151 1592
mp 657 2957 3152
intro 3153
mp 2433 1592 3154
intro 3155
gen 3156
mp 1571 2956 3157
intro 3158
dne 3159
mp 660 1592 3160
intro 3161
mp 1574 2949 3162
intro 3163
dne 3164
intro 3165
intro 3166
gen 3167
gen 3168
gen 3169
gen 3170
mp 1584 2871 3171
intro 3172
* 5 17
= 3174 132
= 1081 383
= 723 1742
imp 3177 89
all 3178
imp 3179 89
+ 1747 132
= 17 3181
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
imp 3180 3186
imp 3187 89
imp 3188 89
imp 2203 3189
imp 3190 89
imp 3191 89
imp 253 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 2214 109
imp 3200 3201
= 723 1880
imp 3203 89
all 3204
imp 3205 89
+ 1885 132
= 17 3207
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
imp 3206 3212
imp 3213 89
imp 3214 89
imp 2376 3215
imp 3216 89
imp 3217 89
imp 253 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 2387 109
imp 3226 3227
all 3228
spec 2782 117 2783
spec 3229 1 3230
spec 3202 5 3231
mp 1330 3232 1592
mp 2371 3233 1592
subst 3176 1 5 3234 1592
intro 3235
mp 1490 1592 1592
intro 3237
intro 3238
mp 1492 1592 3239
intro 3240
dne 3241
mp 1490 3236 3242
intro 3243
mp 1330 1592 1592
intro 3245
intro 3246
mp 1492 1592 3247
intro 3248
dne 3249
mp 1330 3244 3250
intro 3251
mp 1493 3252 1592
mp 3175 1592 3253
intro 3254
gen 3255
mp 1495 1592 3256
intro 3257
dne 3258
intro 3259
mp 1505 1592 1592
intro 3261
intro 3262
mp 1507 1592 3263
intro 3264
dne 3265
mp 1505 3260 3266
intro 3267
mp 1496 1592 1592
intro 3269
intro 3270
mp 1507 1592 3271
intro 3272
dne 3273
mp 1496 3268 3274
intro 3275
mp 1508 1592 1592
intro 3277
intro 3278
mp 1510 1592 3279
intro 3280
dne 3281
mp 1508 3276 3282
intro 3283
mp 1286 1592 1592
intro 3285
intro 3286
mp 1510 1592 3287
intro 3288
dne 3289
mp 1286 3284 3290
intro 3291
mp 1511 1592 1592
intro 3293
intro 3294
mp 1513 1592 3295
intro 3296
dne 3297
mp 1511 3292 3298
intro 3299
mp 1284 1592 1592
intro 3301
intro 3302
mp 1513 1592 3303
intro 3304
dne 3305
mp 1284 3300 3306
intro 3307
mp 1514 3308 1592
intro 3309
intro 3310
gen 3311
gen 3312
gen 3313
gen 3314
gen 3315
mp 1522 3173 3316
intro 3317
= 222 51
imp 3319 89
all 3320
imp 3321 89
spec 186 51 1592
= 1278 5
imp 3324 89
all 3325
imp 3326 89
= 222 5
imp 3328 89
all 3329
imp 3330 89
imp 3327 3331
imp 1277 3332
imp 113 3331
imp 1389 3334
all 3335
spec 130 221 1592
spec 3336 117 3337
spec 3333 51 3338
mp 1437 3339 1592
mp 1431 3340 1592
mp 3322 3323 3341
intro 3342
dne 3343
intro 3344
mp 1432 1592 3345
spec 186 0 1592
= 118 0
imp 3348 89
all 3349
imp 3350 89
imp 795 363
imp 523 3352
imp 113 363
imp 231 3354
all 3355
spec 130 51 1592
spec 3356 17 3357
spec 3353 0 3358
mp 656 3359 1592
imp 2243 795
spec 115 17 1592
spec 3361 0 3362
mp 1283 3363 1592
mp 3351 3360 3364
mp 1393 3347 3365
intro 3366
dne 3367
intro 3368
mp 1433 1592 3369
spec 1448 1 1592
mp 327 1592 1592
mp 331 1592 1592
mp 336 3373 1592
intro 3374
mp 339 3372 3375
intro 3376
mp 342 3371 3377
intro 3378
intro 3379
intro 3380
mp 1452 3370 3381
intro 3382
mp 1455 3346 3383
intro 3384
intro 3385
intro 3386
intro 3387
intro 3388
intro 3389
gen 3390
gen 3391
gen 3392
gen 3393
mp 1488 3318 3394
intro 3395
imp 1431 89
imp 1283 89
= 17 1
imp 331 3399
imp 126 3400
spec 219 5 1592
spec 3401 1 3402
imp 542 89
spec 1377 1 1592
spec 1376 5 3405
imp 1282 196
imp 1285 196
imp 258 1303
all 3409
all 3410
imp 3411 316
imp 3412 89
imp 3413 89
imp 253 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 3422 1343
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 523 3427
imp 1277 3428
imp 3429 89
imp 3408 3430
imp 3431 89
imp 3432 89
imp 3407 3433
imp 3434 89
imp 3435 3427
imp 523 3436
imp 1277 3437
imp 1637 196
imp 258 1659
all 3440
all 3441
imp 3442 316
imp 3443 89
imp 3444 89
imp 253 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
= 299 898
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
imp 331 3458
imp 3459 89
imp 3460 89
imp 3453 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 231 3466
imp 1642 3467
imp 3468 89
imp 238 3469
imp 3470 89
imp 3471 89
imp 3439 3472
imp 3473 89
imp 3474 3466
imp 231 3475
imp 1642 3476
all 3477
spec 358 117 1592
spec 3478 17 3479
spec 3438 5 3480
mp 1437 3481 1592
mp 656 3482 1592
mp 1458 3483 1592
= 723 132
imp 3485 89
all 3486
imp 3487 89
spec 186 117 1592
imp 113 1588
imp 1935 3490
= 1678 17
imp 3492 89
all 3493
imp 3494 89
imp 113 1833
imp 3495 3496
all 3497
spec 130 298 1592
spec 3498 1 3499
spec 3491 117 3500
imp 1282 237
imp 1285 237
imp 1050 1303
all 3504
all 3505
imp 3506 1069
imp 3507 89
imp 3508 89
imp 253 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3517 1343
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 523 3522
imp 1277 3523
imp 3524 89
imp 3503 3525
imp 3526 89
imp 3527 89
imp 3502 3528
imp 3529 89
= 299 132
imp 3531 89
all 3532
imp 3533 89
imp 1330 1588
imp 3534 3535
imp 1699 3536
imp 1264 3537
imp 1642 3538
= 723 17
imp 3540 89
all 3541
imp 3542 89
imp 3453 1833
imp 3543 3544
imp 1793 3545
imp 1707 3546
imp 1703 3547
all 3548
imp 1853 1283
imp 3105 1918
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 1846 3555
imp 1842 3556
imp 3557 89
imp 3550 3558
imp 3559 89
imp 3560 89
imp 3091 3561
imp 3562 89
imp 1360 1954
imp 3563 3564
imp 1846 3565
imp 1842 3566
all 3567
all 3568
= 1335 1288
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
imp 1334 3574
imp 3575 89
imp 3576 89
imp 2006 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 523 3582
imp 1963 3583
imp 3584 89
imp 1286 3585
imp 3586 89
imp 3587 89
imp 1973 3588
imp 3589 89
imp 2046 1364
imp 1360 3591
imp 3590 3592
imp 523 3593
imp 1963 3594
all 3595
all 3596
all 3597
spec 1373 132 1592
spec 3598 117 3599
spec 3569 5 3600
spec 3549 17 3601
spec 3539 1 3602
mp 1277 3603 1592
mp 523 3604 1592
mp 3530 3605 1592
mp 880 3606 1592
mp 1247 3607 1592
mp 1364 3501 3608
mp 527 3609 1592
mp 3488 3489 3610
intro 3611
mp 1441 1592 1592
intro 3613
intro 3614
mp 1443 1592 3615
intro 3616
dne 3617
mp 1441 3612 3618
intro 3619
mp 527 1592 1592
intro 3621
intro 3622
mp 1443 1592 3623
intro 3624
dne 3625
mp 527 3620 3626
intro 3627
mp 1444 1592 1592
intro 3629
intro 3630
mp 1446 1592 3631
intro 3632
dne 3633
mp 1444 3628 3634
intro 3635
mp 1247 1592 1592
intro 3637
intro 3638
mp 1446 1592 3639
intro 3640
dne 3641
mp 1247 3636 3642
intro 3643
mp 1447 3644 1592
mp 89 1592 3645
intro 3646
gen 3647
mp 1449 3484 3648
intro 3649
dne 3650
intro 3651
mp 3404 3406 3652
mp 113 3403 3653
= 299 5
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
imp 3659 331
spec 1377 5 1592
spec 3660 1 3661
spec 3438 1 3480
mp 1437 3663 1592
mp 656 3664 1592
mp 1473 3665 1592
= 723 117
imp 3667 89
all 3668
imp 3669 89
imp 3517 1588
imp 3670 3671
imp 2227 3672
imp 1264 3673
imp 1642 3674
imp 1935 3544
imp 2400 3676
imp 1707 3677
imp 1703 3678
all 3679
spec 3569 17 3600
spec 3680 5 3681
spec 3675 1 3682
mp 1277 3683 1592
mp 523 3684 1592
mp 1356 3685 1592
mp 1360 3686 1592
mp 1152 3687 1592
mp 1364 3501 3688
mp 527 3689 1592
mp 3488 3489 3690
intro 3691
mp 1441 3692 3618
intro 3693
mp 527 3694 3626
intro 3695
mp 1461 1592 3631
intro 3697
dne 3698
mp 1444 3696 3699
intro 3700
mp 1152 1592 1592
intro 3702
intro 3703
mp 1461 1592 3704
intro 3705
dne 3706
mp 1152 3701 3707
intro 3708
mp 1462 3709 1592
mp 89 1592 3710
intro 3711
gen 3712
mp 1464 3666 3713
intro 3714
dne 3715
intro 3716
mp 1375 3662 3717
mp 209 3654 3718
intro 3719
= 0 17
imp 3721 89
= 2 117
imp 3723 89
all 3724
imp 3725 89
spec 2173 17 2174
spec 102 17 1592
mp 3726 3727 3728
subst 196 0 17 1592 2179
mp 1283 1592 3730
intro 3731
mp 3722 3729 3732
mp 656 3720 3733
intro 3734
imp 3327 89
= 7 383
imp 3737 89
all 3738
imp 3739 89
imp 3736 3740
spec 721 117 1592
spec 3741 51 3742
mp 3397 3743 1592
mp 1437 3735 3744
mp 109 1592 3745
intro 3746
= 227 384
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
imp 1397 3752
imp 3753 89
imp 3754 89
imp 1152 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 1393 3760
imp 1437 3761
imp 3762 89
imp 1385 3763
imp 3764 89
imp 3765 89
imp 1459 3766
imp 3767 89
= 227 976
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
imp 1397 3773
imp 3774 89
imp 3775 89
imp 3422 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 1393 3781
imp 1277 3782
imp 3783 89
imp 1385 3784
imp 3785 89
imp 3786 89
imp 3407 3787
imp 3788 89
imp 3789 196
spec 1421 117 1592
spec 3790 1 3791
imp 196 237
= 174 976
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
imp 209 3798
imp 3799 89
imp 3800 89
imp 3517 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 363 3806
imp 1277 3807
imp 3808 89
imp 3793 3809
imp 3810 89
imp 3811 89
imp 3502 3812
imp 3813 89
subst 3814 17 0 1592 1592
mp 3768 3792 3815
subst 2872 1 0 3816 2944
imp 1384 237
imp 1247 3755
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 1393 3823
imp 1437 3824
imp 3825 89
imp 3818 3826
imp 3827 89
imp 3828 89
imp 1432 3829
imp 3830 89
spec 3790 5 3791
imp 196 1283
imp 1330 3801
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 363 3838
imp 1277 3839
imp 3840 89
imp 3833 3841
imp 3842 89
imp 3843 89
imp 1284 3844
imp 3845 89
subst 3846 17 0 1592 1592
mp 3831 3832 3847
subst 3399 0 1 3817 3848
mp 109 1592 3849
intro 3850
mp 3398 3747 3851
intro 3852
dne 3853
mp 109 1592 3854
intro 3855
imp 3435 196
imp 1282 3857
imp 3474 196
imp 1637 3859
all 3860
spec 1426 117 1592
spec 3861 17 3862
spec 3858 1 3863
mp 1431 3864 1592
mp 1473 3865 1592
subst 2872 1 0 3866 2944
spec 3858 5 3863
mp 1431 3868 1592
mp 1458 3869 1592
subst 3399 0 1 3867 3870
mp 109 1592 3871
intro 3872
mp 3397 3856 3873
intro 3874
dne 3875
intro 3876
intro 3877
gen 3878
gen 3879
gen 3880
gen 3881
mp 1479 3396 3882
intro 3883
mp 236 1592 1592
intro 3885
intro 3886
mp 352 1592 3887
intro 3888
dne 3889
mp 235 3890 1592
intro 3891
intro 3892
gen 3893
gen 3894
gen 3895
mp 1427 3884 3896
intro 3897
mp 1416 1592 1592
intro 3899
intro 3900
mp 1418 1592 3901
intro 3902
dne 3903
mp 1385 1592 1592
intro 3905
intro 3906
mp 1415 3904 3907
intro 3908
dne 3909
mp 1384 3910 2179
intro 3911
gen 3912
gen 3913
mp 1422 3898 3914
intro 3915
imp 209 89
spec 721 1 1592
spec 720 5 3918
mp 3917 3919 1592
mp 191 1592 3920
intro 3921
dne 3922
intro 3923
gen 3924
gen 3925
mp 1378 3916 3926
intro 3927
imp 1532 196
imp 3453 1686
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 1264 3934
imp 1642 3935
imp 3936 89
imp 3929 3937
imp 3938 89
imp 3939 89
imp 3439 3940
imp 3941 89
imp 3942 3934
imp 1264 3943
imp 1642 3944
= 299 275
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
imp 331 3950
imp 3951 89
imp 3952 89
imp 1949 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
imp 231 3958
imp 1703 3959
imp 3960 89
imp 238 3961
imp 3962 89
imp 3963 89
imp 2228 3964
imp 3965 89
imp 3966 3958
imp 231 3967
imp 1703 3968
all 3969
spec 358 132 1592
spec 3970 117 3971
spec 3945 17 3972
mp 1277 3973 1592
mp 523 3974 1592
mp 1356 3975 1592
+ 976 1
= 3977 17
imp 3978 89
all 3979
imp 3980 89
* 17 681
= 1678 3982
imp 3983 89
all 3984
imp 3985 89
+ 3982 1
= 3987 5
imp 3988 89
all 3989
imp 3990 89
imp 3991 1833
imp 3986 3992
= 1772 17
imp 3994 89
all 3995
imp 3996 89
imp 113 1953
imp 3997 3998
all 3999
* 1 383
spec 130 300 1592
spec 4000 4001 4002
spec 3993 5 4003
mp 1339 4004 1592
imp 3506 1105
imp 4006 89
imp 4007 89
imp 253 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
* 117 274
s 4017
+ 4018 1
= 4019 1603
imp 4020 89
all 4021
imp 4022 89
+ 1608 4017
= 17 4024
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
imp 4023 4029
imp 4030 89
imp 4031 89
imp 1600 4032
imp 4033 89
imp 4034 89
imp 253 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
= 1335 132
imp 4044 89
all 4045
imp 4046 89
* 132 863
s 4048
+ 4049 1
= 4050 1804
imp 4051 89
all 4052
imp 4053 89
+ 1809 4048
= 17 4055
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
imp 4054 4060
imp 4061 89
imp 4062 89
imp 1801 4063
imp 4064 89
imp 4065 89
imp 253 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 1673 3991
imp 4074 4075
imp 4047 4076
imp 1846 4077
= 1678 383
imp 4079 89
all 4080
imp 4081 89
imp 1767 113
imp 2740 4083
imp 4082 4084
imp 1967 4085
all 4086
= 227 863
imp 4088 89
all 4089
imp 4090 89
= 1772 117
imp 4092 89
all 4093
imp 4094 89
s 1643
= 174 4096
imp 4097 89
all 4098
imp 4099 89
imp 4100 1875
all 4101
all 4102
s 1794
* 4104 5
s 4105
= 723 4106
imp 4107 89
all 4108
imp 4109 89
* 1 4106
+ 4111 132
= 17 4112
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
imp 4110 4117
imp 4118 89
imp 4119 89
imp 4103 4120
imp 4121 89
imp 4122 89
imp 253 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 2261 113
imp 4131 4132
imp 4095 4133
imp 4091 4134
all 4135
all 4136
= 227 1287
imp 4138 89
all 4139
imp 4140 89
imp 1995 1222
imp 4142 89
imp 4143 89
imp 253 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
imp 2307 113
imp 4152 4153
imp 137 4154
imp 4141 4155
all 4156
all 4157
all 4158
spec 1272 383 1592
spec 4159 298 4160
spec 4137 17 4161
spec 4087 4001 4162
spec 4078 5 4163
= 227 221
imp 4165 89
all 4166
imp 4167 89
imp 3331 363
imp 4168 4169
spec 3356 221 3357
spec 4170 383 4171
spec 107 51 1592
mp 4168 4172 4173
mp 1642 4174 1592
mp 1707 4164 4175
mp 3670 4176 1592
spec 2815 1 2849
mp 1330 4178 1592
mp 4043 4177 4179
mp 4016 4180 1592
mp 3981 4005 4181
intro 4182
mp 1339 1592 1592
intro 4184
intro 4185
mp 1341 1592 4186
intro 4187
dne 4188
mp 1339 4183 4189
intro 4190
mp 1334 1592 1592
intro 4192
intro 4193
mp 1341 1592 4194
intro 4195
dne 4196
mp 1334 4191 4197
intro 4198
mp 1342 1592 1592
intro 4200
intro 4201
mp 1344 1592 4202
intro 4203
dne 4204
mp 1342 4199 4205
intro 4206
mp 1344 1592 3247
intro 4208
dne 4209
mp 1330 4207 4210
intro 4211
mp 1345 4212 1592
mp 1935 1592 4213
intro 4214
gen 4215
mp 1347 3976 4216
intro 4217
dne 4218
intro 4219
intro 4220
intro 4221
intro 4222
intro 4223
gen 4224
gen 4225
gen 4226
gen 4227
gen 4228
mp 1374 3928 4229
intro 4230
spec 2439 1 2440
= 1278 132
imp 4233 89
all 4234
imp 4235 89
= 1335 1742
imp 4237 89
all 4238
imp 4239 89
+ 1747 383
= 17 4241
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
imp 4240 4246
imp 4247 89
imp 4248 89
imp 2961 4249
imp 4250 89
imp 4251 89
imp 253 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 1330 2437
imp 4260 4261
imp 4236 4262
= 1633 383
imp 4264 89
all 4265
imp 4266 89
imp 2996 3215
imp 4268 89
imp 4269 89
imp 253 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 2214 374
imp 4278 4279
imp 4267 4280
all 4281
= 1708 117
imp 4283 89
all 4284
imp 4285 89
imp 2493 1736
all 4287
all 4288
= 723 2498
imp 4290 89
all 4291
imp 4292 89
+ 2503 132
= 17 4294
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
imp 4293 4299
imp 4300 89
imp 4301 89
imp 4289 4302
imp 4303 89
imp 4304 89
imp 253 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 3140 374
imp 4313 4314
imp 4286 4315
all 4316
all 4317
imp 3094 1222
imp 4319 89
imp 4320 89
imp 253 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
imp 2261 374
imp 4329 4330
imp 137 4331
all 4332
all 4333
all 4334
spec 1254 132 1592
spec 4335 117 4336
spec 4318 17 4337
spec 4282 5 4338
spec 4263 1 4339
mp 137 4340 1592
mp 1233 4341 1592
mp 1247 4342 1592
mp 374 4232 4343
imp 363 2171
spec 194 0 1592
spec 4345 1 4346
imp 1330 363
imp 3453 363
all 4349
spec 1259 132 1592
mp 1264 4351 1592
spec 4350 17 4352
spec 4348 1 4353
mp 1247 4354 1592
mp 363 4347 4355
subst 2872 1 0 1592 2944
mp 2170 4356 4357
intro 4358
mp 197 4344 4359
intro 4360
intro 4361
intro 4362
intro 4363
gen 4364
gen 4365
gen 4366
gen 4367
gen 4368
mp 1273 4231 4369
intro 4370
imp 1046 363
all 4372
imp 1257 4373
all 4374
imp 1018 363
all 4376
ind 1257
imp 2886 1019
spec 1021 5 1592
spec 4379 1 4380
mp 1018 4381 1592
subst 2872 1 51 4382 2944
spec 97 51 1592
subst 363 51 1 4383 4384
intro 4385
gen 4386
mp 4377 4378 4387
= 174 1740
imp 4389 89
all 4390
imp 4391 89
imp 4392 294
all 4393
all 4394
s 724
* 4396 5
s 4397
= 299 4398
imp 4399 89
all 4400
imp 4401 89
* 1 4398
+ 4403 117
= 17 4404
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
imp 4402 4409
imp 4410 89
imp 4411 89
imp 4395 4412
imp 4413 89
imp 4414 89
imp 253 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
* 1 132
= 5 4424
imp 4425 89
imp 1544 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4423 4431
imp 932 1138
all 4433
all 4434
imp 4435 1035
imp 4436 89
imp 4437 89
imp 253 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
= 5 4001
imp 4447 89
imp 3517 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4446 4453
all 4454
spec 1091 17 1592
spec 4455 5 4456
spec 4432 1 4457
mp 1046 4458 1592
= 1 17
mp 1082 1592 1592
intro 4461
intro 4462
mp 1084 1592 4463
intro 4464
dne 4465
refl 5
law 4467
subst 4460 5 1081 4466 4468
spec 427 1 1592
spec 426 117 4470
imp 1544 363
spec 4472 1 1592
mp 1080 1592 1592
intro 4474
intro 4475
mp 1084 1592 4476
intro 4477
dne 4478
mp 1080 4473 4479
mp 363 4471 4480
mp 523 4481 1592
subst 363 1081 5 4469 4482
mp 231 1592 4483
intro 4484
gen 4485
mp 1087 4459 4486
intro 4487
dne 4488
intro 4489
gen 4490
intro 4491
gen 4492
mp 4375 4388 4493
intro 4494
gen 4495
mp 1260 4371 4496
intro 4497
imp 3453 89
all 4499
imp 1949 89
all 4501
imp 4502 89
spec 974 383 1592
spec 4503 1 4504
= 1553 117
imp 4506 89
all 4507
imp 4508 89
= 1498 5
imp 4510 89
all 4511
imp 4512 89
imp 2203 4249
imp 4514 89
imp 4515 89
imp 253 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
* 254 117
s 4525
+ 4526 1
= 4527 1742
imp 4528 89
all 4529
imp 4530 89
+ 1747 4525
= 17 4532
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
imp 4531 4537
imp 4538 89
imp 4539 89
imp 2203 4540
imp 4541 89
imp 4542 89
imp 253 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
* 681 132
s 4552
+ 4553 1
= 4554 1880
imp 4555 89
all 4556
imp 4557 89
+ 1885 4552
= 17 4559
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
imp 4558 4564
imp 4565 89
imp 4566 89
imp 2376 4567
imp 4568 89
imp 4569 89
imp 253 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
* 132 5
= 4579 1
imp 2387 4580
imp 4578 4581
imp 2496 4302
imp 4583 89
imp 4584 89
imp 253 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 2523 109
imp 4593 4594
all 4595
imp 2296 1105
imp 4597 89
imp 4598 89
imp 253 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 2307 109
imp 4607 4608
all 4609
all 4610
spec 1121 254 1592
spec 4611 132 4612
spec 4596 429 4613
spec 4582 17 4614
imp 674 1736
all 4616
all 4617
= 4554 2908
imp 4619 89
all 4620
imp 4621 89
+ 2913 4552
= 17 4623
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
imp 4622 4628
imp 4629 89
imp 4630 89
imp 4618 4631
imp 4632 89
imp 4633 89
imp 253 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
+ 1643 681
= 174 4643
imp 4644 89
all 4645
imp 4646 89
imp 4647 1736
all 4648
all 4649
* 681 117
s 4651
+ 4652 1
+ 863 383
s 4654
* 4655 5
s 4656
= 4653 4657
imp 4658 89
all 4659
imp 4660 89
* 1 4657
+ 4662 4651
= 17 4663
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
imp 4661 4668
imp 4669 89
imp 4670 89
imp 4650 4671
imp 4672 89
imp 4673 89
imp 253 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
imp 3140 4682
+ 1720 254
= 174 4684
imp 4685 89
all 4686
imp 4687 89
imp 4688 1875
all 4689
all 4690
* 274 117
s 4692
+ 4693 1
+ 1287 132
s 4695
* 4696 5
s 4697
= 4694 4698
imp 4699 89
all 4700
imp 4701 89
* 1 4698
+ 4703 4692
= 17 4704
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
imp 4702 4709
imp 4710 89
imp 4711 89
imp 4691 4712
imp 4713 89
imp 4714 89
imp 253 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
imp 2046 4723
all 4724
= 1678 1880
imp 4726 89
all 4727
imp 4728 89
+ 1885 254
= 17 4730
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
imp 4729 4735
imp 4736 89
imp 4737 89
imp 2996 4738
imp 4739 89
imp 4740 89
imp 253 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4289 2512
imp 4750 89
imp 4751 89
imp 253 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
+ 1859 254
= 174 4761
imp 4762 89
all 4763
imp 4764 89
imp 4765 1992
all 4766
all 4767
+ 1643 132
s 4769
* 4770 5
s 4771
= 1163 4772
imp 4773 89
all 4774
imp 4775 89
* 1 4772
+ 4777 1161
= 17 4778
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
imp 4776 4783
imp 4784 89
imp 4785 89
imp 4768 4786
imp 4787 89
imp 4788 89
imp 253 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 2133 4797
all 4798
all 4799
imp 4760 4800
imp 258 2084
all 4802
all 4803
imp 4804 316
imp 4805 89
imp 4806 89
imp 253 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 1157 2084
all 4816
all 4817
imp 4818 1181
imp 4819 89
imp 4820 89
imp 253 4821
imp 4822 89
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4815 4829
all 4830
all 4831
imp 2046 4832
all 4833
spec 1198 254 1592
spec 4834 383 4835
spec 4801 117 4836
mp 4749 4837 1592
spec 4725 5 4838
spec 4683 1 4839
mp 3453 4840 1592
subst 4642 638 132 1592 4841
mp 4551 4615 4842
mp 4524 4843 1592
= 429 429
= 1553 4579
imp 4846 89
spec 4847 1 1592
refl 429
law 4849
mp 4845 4848 4850
intro 4851
subst 4513 429 17 4844 4852
mp 4509 1592 4853
intro 4854
gen 4855
mp 4500 4505 4856
intro 4857
dne 4858
mp 433 1592 4859
intro 4860
gen 4861
mp 136 1592 4862
intro 4863
dne 4864
intro 4865
intro 4866
intro 4867
gen 4868
gen 4869
gen 4870
gen 4871
gen 4872
mp 1255 4498 4873
intro 4874
+ 274 928
= 174 4876
imp 4877 89
all 4878
imp 4879 89
imp 4880 1138
all 4881
all 4882
+ 254 300
s 4884
* 4885 5
s 4886
= 1163 4887
imp 4888 89
all 4889
imp 4890 89
* 1 4887
+ 4892 1161
= 17 4893
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
imp 4891 4898
imp 4899 89
imp 4900 89
imp 4883 4901
imp 4902 89
imp 4903 89
imp 253 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4446 4912
all 4913
imp 1194 4914
all 4915
+ 681 0
= 174 4917
imp 4918 89
all 4919
imp 4920 89
imp 4921 294
all 4922
all 4923
* 132 117
s 4925
+ 4926 1
+ 383 0
s 4928
* 4929 5
s 4930
= 4927 4931
imp 4932 89
all 4933
imp 4934 89
* 1 4931
+ 4936 4925
= 17 4937
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
imp 4935 4942
imp 4943 89
imp 4944 89
imp 4924 4945
imp 4946 89
imp 4947 89
imp 253 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 2900 4956
all 4957
ind 1194
+ 274 0
= 174 4960
imp 4961 89
all 4962
imp 4963 89
imp 4964 1138
all 4965
all 4966
+ 254 0
s 4968
* 4969 5
s 4970
= 299 4971
imp 4972 89
all 4973
imp 4974 89
* 1 4971
+ 4976 117
= 17 4977
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
imp 4975 4982
imp 4983 89
imp 4984 89
imp 4967 4985
imp 4986 89
imp 4987 89
imp 253 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
= 1 69
= 70 17
imp 382 1138
all 4999
all 5000
imp 5001 1007
imp 5002 89
imp 5003 89
imp 253 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 5012 1019
spec 1021 117 1592
spec 5013 1 5014
mp 2900 5015 1592
subst 2872 1 51 5016 2944
spec 53 5 1592
subst 4998 51 1 5017 5018
refl 59
law 5020
subst 4997 59 5 5019 5021
imp 674 1138
all 5023
all 5024
= 1335 2908
imp 5026 89
all 5027
imp 5028 89
+ 2913 383
= 17 5030
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
imp 5029 5035
imp 5036 89
imp 5037 89
imp 5025 5038
imp 5039 89
imp 5040 89
imp 253 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
+ 17 0
+ 117 0
= 1 5051
add0 17
law 5053
refl 5050
law 5055
subst 5052 5050 17 5054 5056
subst 5049 17 5050 5057 1592
subst 4996 5 59 5022 5058
intro 5059
gen 5060
mp 4958 4959 5061
imp 4392 1303
all 5063
all 5064
imp 5065 4412
imp 5066 89
imp 5067 89
imp 253 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
* 1 254
= 5 5077
imp 5078 89
imp 1673 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 5076 5084
imp 932 1659
all 5086
all 5087
imp 5088 1035
imp 5089 89
imp 5090 89
imp 253 5091
imp 5092 89
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
* 1 681
= 5 5100
imp 5101 89
imp 3140 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5099 5107
all 5108
spec 1091 132 1592
spec 5109 5 5110
spec 5085 1 5111
mp 4446 5112 1592
+ 863 1740
= 174 5114
imp 5115 89
all 5116
imp 5117 89
imp 5118 1303
all 5119
all 5120
* 254 132
s 5122
+ 5123 1
+ 681 724
s 5125
* 5126 5
s 5127
= 5124 5128
imp 5129 89
all 5130
imp 5131 89
* 1 5128
+ 5133 5122
= 17 5134
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 5132 5139
imp 5140 89
imp 5141 89
imp 5121 5142
imp 5143 89
imp 5144 89
imp 253 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
+ 1287 1593
= 174 5154
imp 5155 89
all 5156
imp 5157 89
imp 5158 1659
all 5159
all 5160
s 4876
* 5162 5
s 5163
= 299 5164
imp 5165 89
all 5166
imp 5167 89
* 1 5164
+ 5169 117
= 17 5170
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
imp 5168 5175
imp 5176 89
imp 5177 89
imp 5161 5178
imp 5179 89
imp 5180 89
imp 253 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
* 429 383
* 4579 254
= 5191 1
* 117 4001
* 132 976
= 5194 1553
subst 4460 5 4001 1592 4468
refl 5193
law 5197
subst 5195 4001 5 5196 5198
* 1 936
= 1 5194
= 5194 1
* 1081 383
* 332 1
* 5 1553
= 5204 5205
spec 86 1 1592
spec 85 117 5207
spec 5206 383 5208
= 5191 5077
= 1553 4424
spec 66 117 1592
spec 5211 1 5212
refl 5190
law 5214
subst 5210 429 1081 5213 5215
= 1 5191
* 4579 1
* 132 59
= 5218 5219
* 383 5
* 5221 1
* 383 59
= 5222 5223
all 5224
spec 86 117 1592
spec 5225 1 5226
spec 5220 383 5227
subst 5217 5190 5193 5228 5215
subst 5202 5190 5203 5216 5229
subst 5202 5203 5200 5209 5230
subst 5201 5193 5200 5231 5198
subst 5192 5203 5200 5209 5216
subst 5192 5200 5193 5232 5233
subst 5192 5193 153 5199 5234
imp 674 1659
all 5236
all 5237
* 4552 863
s 5239
+ 5240 1
= 5241 2908
imp 5242 89
all 5243
imp 5244 89
+ 2913 5239
= 17 5246
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
imp 5245 5251
imp 5252 89
imp 5253 89
imp 5238 5254
imp 5255 89
imp 5256 89
imp 253 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
s 138
+ 132 173
+ 383 117
s 5268
= 5269 1
+ 17 132
+ 51 5271
+ 383 298
= 1 5273
= 5273 1
+ 51 17
+ 132 5276
+ 51 117
+ 383 5278
= 5279 1
+ 51 138
+ 51 5268
= 5282 227
+ 1 383
= 1278 5284
spec 15 132 1592
spec 5285 17 5286
refl 5281
law 5288
subst 5283 138 5271 5287 5289
+ 383 227
+ 51 1278
= 5291 5292
+ 254 8
+ 5 1633
= 5294 5295
all 5296
spec 34 132 1592
spec 5297 51 5298
spec 5293 17 5299
subst 5280 5281 5272 5290 5300
= 5273 1278
= 298 1
+ 17 51
+ 1 117
= 118 5305
spec 15 17 1592
spec 5306 51 5307
+ 117 51
= 1 5309
= 5309 1
s 5050
s 5051
= 5313 198
refl 5312
law 5315
subst 5314 5050 17 5054 5316
addS 17 0
law 5318
subst 5311 5312 173 5317 5319
refl 5304
law 5321
subst 5310 5304 173 5320 5322
subst 5303 5304 5276 5308 5323
refl 5267
law 5325
subst 5302 173 5276 5324 5326
subst 5275 5277 5272 5301 5327
subst 5274 5267 5272 5328 5326
+ 5271 51
+ 117 383
+ 5331 51
= 5332 1
+ 51 132
+ 17 5334
+ 117 227
+ 51 118
= 5336 5337
+ 132 8
+ 5 133
= 5339 5340
all 5341
spec 34 17 1592
spec 5342 51 5343
spec 5338 132 5344
+ 132 51
+ 17 5346
+ 383 51
+ 117 5348
= 5349 118
spec 5285 51 5286
refl 5347
law 5352
subst 5350 5346 5334 5351 5353
+ 5331 1
+ 117 1278
= 5355 5356
+ 132 5
+ 5358 1
= 5359 5339
all 5360
spec 23 17 1592
spec 5361 132 5362
spec 5357 51 5363
subst 5333 5347 5335 5354 5364
subst 5333 5335 5272 5345 5365
s 5271
= 1 5332
+ 5271 0
s 5369
+ 5331 0
s 5371
= 5372 198
add0 5271
law 5374
refl 5370
law 5376
subst 5373 5369 5271 5375 5377
addS 5271 0
law 5379
subst 5333 5370 5367 5378 5380
refl 5330
law 5382
subst 5368 5330 5367 5381 5383
= 5269 198
refl 5266
law 5386
subst 5385 138 5271 5287 5387
subst 5270 5367 5330 5384 5388
subst 5270 5330 5272 5366 5389
subst 5270 5272 5267 5329 5390
+ 863 681
= 174 5392
imp 5393 89
all 5394
imp 5395 89
imp 5396 1303
all 5397
all 5398
+ 681 383
s 5400
* 5401 5
s 5402
= 4527 5403
imp 5404 89
all 5405
imp 5406 89
* 1 5403
+ 5408 4525
= 17 5409
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
imp 5407 5414
imp 5415 89
imp 5416 89
imp 5399 5417
imp 5418 89
imp 5419 89
imp 253 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
+ 1287 274
= 174 5429
imp 5430 89
all 5431
imp 5432 89
imp 5433 1659
all 5434
all 5435
s 1153
* 5437 5
s 5438
= 299 5439
imp 5440 89
all 5441
imp 5442 89
* 1 5439
+ 5444 117
= 17 5445
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
imp 5443 5450
imp 5451 89
imp 5452 89
imp 5436 5453
imp 5454 89
imp 5455 89
imp 253 5456
imp 5457 89
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
s 5429
= 174 5465
imp 5466 89
all 5467
imp 5468 89
imp 5469 1659
all 5470
all 5471
s 5437
* 5473 5
s 5474
= 2790 5475
imp 5476 89
all 5477
imp 5478 89
* 1 5475
+ 5480 2788
= 17 5481
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
imp 5479 5486
imp 5487 89
imp 5488 89
imp 5472 5489
imp 5490 89
imp 5491 89
imp 253 5492
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 5464 5500
spec 2847 138 2848
spec 5501 429 5502
= 4653 5439
imp 5504 89
all 5505
imp 5506 89
+ 5444 4651
= 17 5508
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
imp 5507 5513
imp 5514 89
imp 5515 89
imp 5436 5516
imp 5517 89
imp 5518 89
imp 253 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
imp 1673 5527
spec 5528 1 1592
mp 3517 5529 1592
mp 5428 5503 5530
subst 5265 5266 5267 5391 5531
subst 5189 5190 153 5235 5532
intro 5533
mp 4447 1592 1592
intro 5535
intro 5536
mp 4449 1592 5537
intro 5538
dne 5539
mp 4447 5534 5540
intro 5541
mp 3517 1592 1592
intro 5543
intro 5544
mp 4449 1592 5545
intro 5546
dne 5547
mp 3517 5542 5548
intro 5549
mp 4450 5550 1592
mp 5153 1592 5551
intro 5552
gen 5553
mp 4452 5113 5554
intro 5555
dne 5556
intro 5557
gen 5558
intro 5559
gen 5560
mp 4916 5062 5561
intro 5562
gen 5563
gen 5564
gen 5565
mp 1199 4875 5566
intro 5567
= 723 4398
imp 5569 89
all 5570
imp 5571 89
+ 4403 132
= 17 5573
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
imp 5572 5578
imp 5579 89
imp 5580 89
imp 4395 5581
imp 5582 89
imp 5583 89
imp 253 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 4423 109
imp 5592 5593
all 5594
all 5595
imp 1120 5596
all 5597
= 723 240
imp 5599 89
all 5600
imp 5601 89
+ 245 132
= 17 5603
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
imp 5602 5608
imp 5609 89
imp 5610 89
imp 2875 5611
imp 5612 89
imp 5613 89
imp 253 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 2886 109
imp 5622 5623
all 5624
all 5625
ind 1120
mp 2886 2903 1592
subst 2872 1 51 5628 2944
spec 2901 5 2902
mp 5622 5630 1592
subst 3399 51 1 5629 5631
intro 5632
intro 5633
gen 5634
gen 5635
mp 5626 5627 5636
= 17 4424
imp 5638 89
imp 1544 5639
imp 5640 89
imp 5641 89
all 5642
imp 1597 1138
all 5644
all 5645
imp 5646 1617
imp 5647 89
imp 5648 89
imp 253 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 2972 4448
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
imp 5657 5662
imp 932 1303
all 5664
all 5665
imp 5666 1035
imp 5667 89
imp 5668 89
imp 253 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
imp 3086 5079
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
imp 5677 5682
all 5683
spec 1091 117 1592
spec 5684 17 5685
spec 5663 5 5686
mp 5592 5687 1592
= 17 4001
imp 5689 89
imp 2972 5690
imp 5691 89
imp 5692 89
all 5693
= 723 1603
imp 5695 89
all 5696
imp 5697 89
+ 1608 132
= 17 5699
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
imp 5698 5704
imp 5705 89
imp 5706 89
imp 5646 5707
imp 5708 89
imp 5709 89
imp 253 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
imp 1798 1303
all 5719
all 5720
imp 5721 1818
imp 5722 89
imp 5723 89
imp 253 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
imp 3007 5079
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
imp 5732 5737
spec 5109 117 5110
spec 5738 5 5739
mp 5718 5740 1592
= 117 17
= 132 1
= 2352 1
mp 5689 1592 1592
intro 5745
intro 5746
mp 5691 1592 5747
intro 5748
dne 5749
subst 1524 17 4001 5750 2191
= 2352 5077
imp 2961 3189
imp 5753 89
imp 5754 89
imp 253 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
= 1335 1880
imp 5764 89
all 5765
imp 5766 89
+ 1885 383
= 17 5768
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
imp 5767 5773
imp 5774 89
imp 5775 89
imp 2996 5776
imp 5777 89
imp 5778 89
imp 253 5779
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
imp 3007 3399
imp 5787 5788
imp 4760 109
imp 4313 5790
all 5791
spec 5792 5 1592
spec 5789 1 5793
= 117 384
imp 5795 89
imp 5763 5796
mp 5763 1592 1592
intro 5798
intro 5799
mp 5797 1592 5800
intro 5801
dne 5802
mp 5763 5794 5803
mp 2972 1592 1592
intro 5805
intro 5806
mp 5691 1592 5807
intro 5808
dne 5809
mp 2972 5804 5810
refl 384
law 5812
subst 5752 5 1 5811 5813
subst 5744 4001 17 5751 5814
mp 5795 1592 1592
intro 5816
intro 5817
mp 5797 1592 5818
intro 5819
dne 5820
subst 5743 384 17 5815 5821
mp 5742 1592 5822
intro 5823
gen 5824
mp 5694 5741 5825
intro 5826
dne 5827
mp 37 1592 5828
intro 5829
gen 5830
mp 5643 5688 5831
intro 5832
dne 5833
intro 5834
intro 5835
gen 5836
gen 5837
intro 5838
gen 5839
mp 5598 5637 5840
gen 5841
mp 1122 5568 5842
intro 5843
imp 5643 89
= 117 4001
imp 5846 89
imp 2972 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
* 724 17
s 5853
= 7 5854
imp 5855 89
all 5856
imp 5857 89
* 1 5854
+ 5859 5
= 117 5860
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
imp 5858 5865
imp 5866 89
imp 5867 89
all 5868
= 383 266
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
imp 264 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
all 5879
spec 499 5 1592
spec 5880 1 5881
spec 497 117 5882
= 132 5077
imp 5884 89
imp 3007 5885
imp 5886 89
imp 5887 89
all 5888
imp 5889 89
spec 5888 1 1592
= 132 246
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
imp 244 5896
imp 5897 89
= 254 266
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
imp 264 5903
imp 5904 89
= 254 1130
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
imp 1129 5910
imp 5911 89
imp 5905 5912
imp 1203 5913
all 5914
all 5915
= 174 1208
imp 5917 89
all 5918
imp 5919 89
+ 1213 17
= 132 5921
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
imp 5920 5926
imp 5927 89
imp 5928 89
imp 5916 5929
imp 5930 89
imp 5931 89
imp 5898 5932
imp 5933 89
imp 5934 89
all 5935
imp 5936 89
spec 2970 17 1592
* 51 17
s 5939
= 222 5940
imp 5941 89
all 5942
imp 5943 89
* 1 5940
+ 5945 51
= 117 5946
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
imp 5944 5951
imp 5952 89
* 278 132
s 5954
= 277 5955
imp 5956 89
all 5957
imp 5958 89
* 1 5955
+ 5960 275
= 383 5961
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
imp 5959 5966
imp 5967 89
imp 887 5968
imp 1050 5969
all 5970
all 5971
imp 5972 5868
imp 5973 89
imp 5974 89
imp 5953 5975
imp 5976 89
spec 5935 5 1592
mp 5953 1592 1592
= 299 1593
imp 5980 89
all 5981
imp 5982 89
= 7 547
imp 5984 89
all 5985
imp 5986 89
* 1 547
+ 5988 5
= 254 5989
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
imp 5987 5994
imp 5995 89
s 298
* 5997 383
s 5998
= 1125 5999
imp 6000 89
all 6001
imp 6002 89
* 1 5999
+ 6004 1123
= 254 6005
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
imp 6003 6010
imp 6011 89
imp 5996 6012
imp 5983 6013
* 278 254
s 6015
= 1290 6016
imp 6017 89
all 6018
imp 6019 89
* 1 6016
+ 6021 1288
= 681 6022
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
imp 6020 6027
imp 6028 89
imp 690 6029
imp 1798 6030
all 6031
spec 6032 5 1592
spec 6014 1 6033
= 1708 1740
imp 6035 89
all 6036
imp 6037 89
= 299 274
imp 6039 89
all 6040
imp 6041 89
= 1847 5
imp 6043 89
all 6044
imp 6045 89
imp 6046 3658
imp 6042 6047
imp 113 1364
imp 3543 6049
all 6050
spec 130 6 1592
spec 6051 254 6052
spec 6048 928 6053
mp 1050 6054 1592
spec 107 254 1592
mp 6038 6055 6056
mp 4392 6034 6057
mp 887 6058 1592
intro 6059
intro 6060
gen 6061
gen 6062
mp 5972 1592 6063
mp 5867 6064 1592
intro 6065
mp 5974 5979 6066
intro 6067
mp 5977 5978 6068
intro 6069
mp 5937 5938 6070
intro 6071
mp 2972 1592 6072
* 4396 17
s 6074
= 978 6075
imp 6076 89
all 6077
imp 6078 89
* 1 6075
+ 6080 976
= 117 6081
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
imp 6079 6086
imp 6087 89
= 723 6075
imp 6089 89
all 6090
imp 6091 89
+ 6080 132
= 117 6093
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
imp 6092 6098
imp 6099 89
* 1601 117
s 6101
= 1335 6102
imp 6103 89
all 6104
imp 6105 89
* 1 6102
+ 6107 383
= 132 6108
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
imp 6106 6113
imp 6114 89
= 7 6102
imp 6116 89
all 6117
imp 6118 89
+ 6107 5
= 132 6120
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
imp 6119 6125
imp 6126 89
imp 6127 5743
imp 6115 6128
* 1802 132
s 6130
= 174 6131
imp 6132 89
all 6133
imp 6134 89
* 1 6131
+ 6136 17
= 383 6137
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
imp 6135 6142
imp 6143 89
= 7 6131
imp 6145 89
all 6146
imp 6147 89
+ 6136 5
= 383 6149
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
imp 6148 6154
imp 6155 89
imp 6156 109
imp 6144 6157
all 6158
= 174 547
imp 6160 89
all 6161
imp 6162 89
+ 5988 17
= 254 6164
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
imp 6163 6169
imp 6170 89
imp 5996 109
imp 6171 6172
all 6173
all 6174
= 681 625
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
imp 623 6180
imp 6181 89
= 681 777
imp 6183 89
all 6184
imp 6185 89
imp 6186 89
imp 776 6187
imp 6188 89
imp 6189 109
imp 6182 6190
all 6191
all 6192
all 6193
spec 790 17 1592
spec 6194 5 6195
spec 6175 300 6196
spec 6159 117 6197
spec 6129 4001 6198
mp 6100 6199 1592
= 1335 724
imp 6201 89
all 6202
imp 6203 89
= 1678 928
imp 6205 89
all 6206
imp 6207 89
* 928 117
s 6209
= 7 6210
imp 6211 89
all 6212
imp 6213 89
* 1 6210
+ 6215 5
= 132 6216
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
imp 6214 6221
imp 6222 89
= 900 6102
imp 6224 89
all 6225
imp 6226 89
+ 6107 898
= 132 6228
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
imp 6227 6233
imp 6234 89
imp 6223 6235
imp 6208 6236
imp 4392 5969
all 6238
spec 6239 132 1592
spec 6237 1 6240
spec 97 300 1592
mp 6204 6241 6242
mp 5867 6243 1592
mp 6088 6200 6244
mp 5846 6073 6245
intro 6246
mp 5849 5891 6247
intro 6248
mp 5890 1592 6249
intro 6250
gen 6251
mp 5869 5883 6252
intro 6253
dne 6254
intro 6255
mp 1034 1592 1592
intro 6257
intro 6258
mp 1036 1592 6259
intro 6260
dne 6261
mp 1034 6256 6262
intro 6263
mp 935 1592 1592
intro 6265
intro 6266
mp 1036 1592 6267
intro 6268
dne 6269
mp 935 6264 6270
intro 6271
mp 1037 1592 1592
intro 6273
intro 6274
mp 1039 1592 6275
intro 6276
dne 6277
mp 1037 6272 6278
intro 6279
mp 253 1592 1592
intro 6281
intro 6282
mp 1039 1592 6283
intro 6284
dne 6285
mp 253 6280 6286
intro 6287
mp 1040 6288 1592
mp 5852 1592 6289
intro 6290
gen 6291
mp 1042 1592 6292
intro 6293
dne 6294
mp 5845 1592 6295
intro 6296
gen 6297
mp 1045 1592 6298
intro 6299
dne 6300
intro 6301
gen 6302
gen 6303
gen 6304
mp 1092 5844 6305
intro 6306
= 5 51
= 17 51
= 723 5940
imp 6310 89
all 6311
imp 6312 89
+ 5945 132
= 117 6314
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
imp 6313 6319
imp 6320 89
= 7 5940
imp 6322 89
all 6323
imp 6324 89
+ 5945 5
= 117 6326
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
imp 6325 6331
imp 6332 89
imp 6333 2243
imp 6321 6334
* 51 117
s 6336
= 174 6337
imp 6338 89
all 6339
imp 6340 89
* 1 6337
+ 6342 17
= 132 6343
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
imp 6341 6348
imp 6349 89
= 7 6337
imp 6351 89
all 6352
imp 6353 89
+ 6342 5
= 132 6355
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
imp 6354 6360
imp 6361 89
imp 6362 109
imp 6350 6363
all 6364
= 254 625
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
imp 623 6370
imp 6371 89
= 254 777
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
imp 776 6377
imp 6378 89
imp 6379 109
imp 6372 6380
all 6381
all 6382
all 6383
spec 790 5 1592
spec 6384 1 6385
spec 788 0 6386
spec 6365 17 6387
spec 6335 51 6388
mp 1006 6389 1592
mp 253 6390 1592
intro 6391
mp 1006 1592 1592
intro 6393
intro 6394
mp 1008 1592 6395
intro 6396
dne 6397
mp 1006 6392 6398
intro 6399
mp 994 1592 1592
intro 6401
intro 6402
mp 1008 1592 6403
intro 6404
dne 6405
mp 994 6400 6406
intro 6407
mp 1009 1592 1592
intro 6409
intro 6410
mp 1011 1592 6411
intro 6412
dne 6413
mp 1009 6408 6414
intro 6415
mp 1011 1592 6283
intro 6417
dne 6418
mp 253 6416 6419
intro 6420
mp 1012 6421 1592
mp 6309 1592 6422
intro 6423
gen 6424
mp 1014 1592 6425
intro 6426
dne 6427
mp 6308 1592 6428
intro 6429
gen 6430
mp 1017 1592 6431
intro 6432
dne 6433
intro 6434
gen 6435
gen 6436
mp 1022 6307 6437
intro 6438
imp 1046 89
all 6440
imp 6441 89
imp 973 6442
all 6443
imp 1018 89
all 6445
imp 6446 89
ind 973
spec 6445 51 1592
spec 414 1 1592
mp 414 6449 6450
intro 6451
mp 6447 6448 6452
imp 4423 89
all 6454
imp 6455 89
spec 6454 1489 1592
* 117 254
s 6458
+ 6459 1
= 6460 4398
imp 6461 89
all 6462
imp 6463 89
+ 4403 6458
= 17 6465
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
imp 6464 6470
imp 6471 89
imp 6472 89
imp 4395 6473
imp 6474 89
imp 6475 89
imp 253 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
imp 1080 6484
* 117 681
s 6486
+ 6487 1
= 6488 941
imp 6489 89
all 6490
imp 6491 89
+ 946 6486
= 17 6493
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
imp 6492 6498
imp 6499 89
imp 6500 89
imp 4435 6501
imp 6502 89
imp 6503 89
imp 253 6504
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
imp 1152 6512
all 6513
spec 969 17 1592
spec 6514 5 6515
spec 6485 1 6516
mp 927 6517 1592
mp 966 6457 6518
intro 6519
mp 6456 1592 6520
intro 6521
gen 6522
mp 972 1592 6523
intro 6524
dne 6525
intro 6526
gen 6527
mp 6444 6453 6528
gen 6529
mp 975 6439 6530
intro 6531
* 132 254
s 6533
+ 6534 1
= 6535 4398
imp 6536 89
all 6537
imp 6538 89
+ 4403 6533
= 17 6540
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
imp 6539 6545
imp 6546 89
imp 6547 89
imp 4395 6548
imp 6549 89
imp 6550 89
imp 253 6551
imp 6552 89
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
* 383 681
s 6560
+ 6561 1
= 6562 1603
imp 6563 89
all 6564
imp 6565 89
+ 1608 6560
= 17 6567
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
imp 6566 6572
imp 6573 89
imp 6574 89
imp 5646 6575
imp 6576 89
imp 6577 89
imp 253 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
= 7 544
imp 6587 89
all 6588
imp 6589 89
* 1 544
+ 6591 5
= 254 6592
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
imp 6590 6597
imp 6598 89
imp 6599 273
imp 1597 6600
all 6601
all 6602
imp 6603 89
imp 6574 6604
imp 6605 89
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
all 6610
imp 690 273
imp 1798 6612
all 6613
all 6614
imp 6615 89
imp 1817 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
* 17 132
= 863 832
imp 6626 89
all 6627
imp 6628 89
imp 6629 89
imp 830 6630
imp 6631 89
imp 6632 273
imp 258 6633
all 6634
all 6635
imp 6636 89
imp 315 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
all 6643
imp 6644 89
all 6645
all 6646
spec 855 5 1592
spec 6647 1 6648
spec 853 298 6649
spec 6624 6625 6650
* 254 274
s 6652
+ 6653 1
= 6654 1804
imp 6655 89
all 6656
imp 6657 89
+ 1809 6652
= 17 6659
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
imp 6658 6664
imp 6665 89
imp 6666 89
imp 5721 6667
imp 6668 89
imp 6669 89
imp 253 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
all 6676
imp 6677 89
imp 2709 1659
all 6679
all 6680
* 681 863
s 6682
+ 6683 1
= 6684 2715
imp 6685 89
all 6686
imp 6687 89
+ 2720 6682
= 17 6689
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
imp 6688 6694
imp 6695 89
imp 6696 89
imp 6681 6697
imp 6698 89
imp 6699 89
imp 253 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
imp 6705 89
all 6706
imp 6707 89
= 117 246
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
imp 244 6713
imp 6714 89
= 383 1295
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
imp 1294 6720
imp 6721 89
imp 5876 6722
imp 1798 6723
all 6724
all 6725
= 117 6659
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
imp 6658 6731
imp 6732 89
imp 6733 89
imp 6726 6734
imp 6735 89
imp 6736 89
imp 6715 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
spec 6706 5 1592
spec 6740 1 1592
= 222 6337
imp 6745 89
all 6746
imp 6747 89
+ 6342 51
= 132 6749
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
imp 6748 6754
imp 6755 89
= 227 928
imp 6757 89
all 6758
imp 6759 89
= 227 1740
imp 6761 89
all 6762
imp 6763 89
* 51 132
s 6765
= 7 6766
imp 6767 89
all 6768
imp 6769 89
* 1 6766
+ 6771 5
= 383 6772
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
imp 6770 6777
imp 6778 89
imp 6779 6333
imp 6764 6780
spec 6602 0 1592
spec 6781 51 6782
spec 419 383 1592
mp 6760 6783 6784
mp 6756 6785 1592
mp 253 1592 6786
= 5 681
imp 6788 89
* 278 383
s 6790
= 1125 6791
imp 6792 89
all 6793
imp 6794 89
* 1 6791
+ 6796 1123
= 254 6797
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
imp 6795 6802
imp 6803 89
+ 278 1
= 6805 1593
imp 6806 89
all 6807
imp 6808 89
+ 5997 1
= 6810 1794
imp 6811 89
all 6812
imp 6813 89
* 5997 254
s 6815
= 7 6816
imp 6817 89
all 6818
imp 6819 89
* 1 6816
+ 6821 5
= 681 6822
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
imp 6820 6827
imp 6828 89
* 5997 132
s 6830
= 7 6831
imp 6832 89
all 6833
imp 6834 89
* 1 6831
+ 6836 5
= 383 6837
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
imp 6835 6842
imp 6843 89
imp 6829 6844
imp 6814 6845
* 1 274
imp 839 6599
imp 2709 6848
all 6849
spec 6850 6 1592
spec 6846 6847 6851
= 6810 6
imp 6853 89
all 6854
imp 6855 89
imp 3658 6856
spec 180 6 1592
spec 6857 681 6858
mp 1203 6859 1592
mp 6809 6852 6860
= 299 863
imp 6862 89
all 6863
imp 6864 89
* 298 254
s 6866
= 7 6867
imp 6868 89
all 6869
imp 6870 89
* 1 6867
+ 6872 5
= 681 6873
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
imp 6871 6878
imp 6879 89
= 1290 6816
imp 6881 89
all 6882
imp 6883 89
+ 6821 1288
= 681 6885
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
imp 6884 6890
imp 6891 89
imp 6880 6892
imp 6865 6893
* 278 681
s 6895
= 1646 6896
imp 6897 89
all 6898
imp 6899 89
* 1 6896
+ 6901 1644
= 274 6902
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
imp 6900 6907
imp 6908 89
imp 839 6909
imp 1858 6910
all 6911
spec 6912 5 1592
spec 6894 1 6913
mp 1203 6914 1592
all 6850
imp 4100 873
all 6917
all 6918
= 299 1794
imp 6920 89
all 6921
imp 6922 89
imp 784 6880
imp 6923 6924
imp 6919 6925
s 1720
= 174 6927
imp 6928 89
all 6929
imp 6930 89
* 173 863
s 6932
= 7 6933
imp 6934 89
all 6935
imp 6936 89
* 1 6933
+ 6938 5
= 1287 6939
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
imp 6937 6944
imp 6945 89
imp 6946 839
imp 6931 6947
all 6948
all 6949
imp 6599 839
imp 2709 6951
imp 6950 6952
all 6953
* 173 1287
s 6955
= 7 6956
imp 6957 89
all 6958
imp 6959 89
* 1 6956
+ 6961 5
= 1643 6962
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
imp 6960 6967
imp 6968 89
imp 6969 872
imp 674 6970
all 6971
all 6972
imp 690 872
imp 880 6974
imp 6973 6975
all 6976
all 6977
* 173 1643
s 6979
= 7 6980
imp 6981 89
all 6982
imp 6983 89
* 1 6980
+ 6985 5
= 1720 6986
imp 6987 89
all 6988
imp 6989 89
imp 6990 89
imp 6984 6991
imp 6992 89
= 1287 683
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
imp 680 6998
imp 6999 89
imp 6993 7000
imp 674 7001
all 7002
all 7003
= 274 803
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
imp 801 7009
imp 7010 89
imp 7011 6946
imp 880 7012
imp 7004 7013
all 7014
all 7015
all 7016
* 173 1720
s 7018
= 7 7019
imp 7020 89
all 7021
imp 7022 89
* 1 7019
+ 7024 5
= 1859 7025
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
imp 7023 7030
imp 7031 89
imp 7032 690
imp 674 7033
all 7034
all 7035
imp 887 6969
imp 880 7037
imp 7036 7038
all 7039
all 7040
all 7041
all 7042
= 1976 865
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
imp 862 7048
imp 7049 89
imp 7050 690
imp 674 7051
all 7052
all 7053
= 1720 683
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
imp 680 7059
imp 7060 89
imp 887 7061
imp 880 7062
imp 7054 7063
all 7064
all 7065
all 7066
all 7067
all 7068
spec 896 383 1592
spec 7069 132 7070
spec 7043 117 7071
spec 7017 17 7072
spec 6978 1740 7073
spec 6954 5 7074
spec 6926 1 7075
mp 6916 7076 1592
mp 1597 7077 1592
mp 273 7078 1592
mp 6599 6915 7079
mp 6804 6861 7080
intro 7081
= 25 274
imp 7083 89
all 7084
imp 7085 89
imp 3399 89
imp 7087 3658
imp 126 7088
spec 215 5 1592
spec 7089 681 7090
= 299 6
imp 7092 89
all 7093
imp 7094 89
imp 7095 126
spec 443 5 1592
spec 7096 681 7097
mp 1597 7098 1592
mp 7086 7091 7099
mp 6789 7100 1592
mp 1203 7082 7101
mp 1137 1592 7102
intro 7103
* 17 1287
s 7105
+ 7106 1
s 6
* 7108 132
s 7109
= 7107 7110
imp 7111 89
all 7112
imp 7113 89
* 1 7110
+ 7115 7105
= 383 7116
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
imp 7114 7121
imp 7122 89
subst 4460 5 681 1592 4468
* 4104 132
s 7125
= 1290 7126
imp 7127 89
all 7128
imp 7129 89
* 1 7126
+ 7131 1288
= 383 7132
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
imp 7130 7137
imp 7138 89
* 1593 117
s 7140
= 7 7141
imp 7142 89
all 7143
imp 7144 89
* 1 7141
+ 7146 5
= 132 7147
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
imp 7145 7152
imp 7153 89
= 1772 7141
imp 7155 89
all 7156
imp 7157 89
+ 7146 681
= 132 7159
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
imp 7158 7164
imp 7165 89
* 1794 132
s 7167
= 1910 7168
imp 7169 89
all 7170
imp 7171 89
* 1 7168
+ 7173 274
= 383 7174
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
imp 7172 7179
imp 7180 89
= 7 7168
imp 7182 89
all 7183
imp 7184 89
+ 7173 5
= 383 7186
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
imp 7185 7191
imp 7192 89
= 681 1
imp 7193 7194
imp 7181 7195
* 2705 383
s 7197
= 174 7198
imp 7199 89
all 7200
imp 7201 89
* 1 7198
+ 7203 17
= 254 7204
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
imp 7202 7209
imp 7210 89
= 7 7198
imp 7212 89
all 7213
imp 7214 89
+ 7203 5
= 254 7216
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
imp 7215 7221
imp 7222 89
imp 7223 109
imp 7211 7224
all 7225
= 174 6867
imp 7227 89
all 7228
imp 7229 89
+ 6872 17
= 681 7231
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
imp 7230 7236
imp 7237 89
imp 6880 109
imp 7238 7239
all 7240
all 7241
= 274 625
imp 7243 89
all 7244
imp 7245 89
imp 7246 89
imp 623 7247
imp 7248 89
= 274 777
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
imp 776 7254
imp 7255 89
imp 7256 109
imp 7249 7257
all 7258
all 7259
all 7260
spec 790 117 1592
spec 7261 17 7262
spec 7242 681 7263
spec 7226 254 7264
spec 7196 1 7265
* 1593 383
s 7267
= 1772 7268
imp 7269 89
all 7270
imp 7271 89
* 1 7268
+ 7273 681
= 254 7274
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
imp 7272 7279
imp 7280 89
= 1910 1593
imp 7282 89
all 7283
imp 7284 89
= 2011 1794
imp 7286 89
all 7287
imp 7288 89
* 1794 254
s 7290
= 7 7291
imp 7292 89
all 7293
imp 7294 89
* 1 7291
+ 7296 5
= 681 7297
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
imp 7295 7302
imp 7303 89
imp 7304 7193
imp 7289 7305
spec 6850 681 1592
spec 7306 254 7307
spec 97 1740 1592
mp 7285 7308 7309
mp 7281 7310 1592
mp 7166 7266 7311
= 174 588
imp 7313 89
all 7314
imp 7315 89
* 1 588
+ 7317 17
= 383 7318
imp 7319 89
all 7320
imp 7321 89
imp 7322 89
imp 7316 7323
imp 7324 89
subst 7325 5 681 1592 1592
mp 7154 7312 7326
subst 7139 254 1 7327 1592
subst 7123 681 5 7124 7328
mp 1137 1592 7329
intro 7330
mp 6789 7104 7331
intro 7332
dne 7333
intro 7334
intro 7335
gen 7336
gen 7337
mp 5646 1592 7338
mp 6574 7339 1592
intro 7340
mp 6577 6787 7341
intro 7342
mp 6580 6744 7343
intro 7344
mp 6742 6743 7345
intro 7346
intro 7347
mp 6603 1592 1592
intro 7349
intro 7350
mp 6605 1592 7351
intro 7352
dne 7353
mp 6603 7348 7354
intro 7355
mp 6574 1592 1592
intro 7357
intro 7358
mp 6605 1592 7359
intro 7360
dne 7361
mp 6574 7356 7362
intro 7363
mp 6606 7364 1592
mp 6708 1592 7365
intro 7366
gen 7367
mp 6608 1592 7368
intro 7369
dne 7370
mp 6678 1592 7371
intro 7372
gen 7373
mp 6611 6651 7374
intro 7375
dne 7376
intro 7377
mp 315 1592 1592
intro 7379
intro 7380
mp 917 1592 7381
intro 7382
dne 7383
mp 315 7378 7384
intro 7385
mp 916 1592 1592
intro 7387
intro 7388
mp 917 1592 7389
intro 7390
dne 7391
mp 916 7386 7392
intro 7393
mp 918 1592 1592
intro 7395
intro 7396
mp 920 1592 7397
intro 7398
dne 7399
mp 918 7394 7400
intro 7401
mp 920 1592 6283
intro 7403
dne 7404
mp 253 7402 7405
intro 7406
mp 921 7407 1592
mp 6586 1592 7408
intro 7409
gen 7410
mp 923 1592 7411
intro 7412
dne 7413
mp 6559 1592 7414
intro 7415
gen 7416
mp 926 1592 7417
intro 7418
dne 7419
intro 7420
gen 7421
gen 7422
gen 7423
mp 970 6532 7424
intro 7425
* 298 681
s 7427
= 7 7428
imp 7429 89
all 7430
imp 7431 89
* 1 7428
+ 7433 5
= 274 7434
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
imp 7432 7439
imp 7440 89
imp 7441 89
all 7442
imp 872 89
all 7444
imp 7445 89
= 1287 266
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
imp 264 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
all 7456
spec 499 254 1592
spec 7457 383 7458
spec 7446 5 7459
= 174 7428
imp 7461 89
all 7462
imp 7463 89
+ 7433 17
= 274 7465
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
imp 7464 7470
imp 7471 89
* 300 274
s 7473
= 7 7474
imp 7475 89
all 7476
imp 7477 89
* 1 7474
+ 7479 5
= 863 7480
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
imp 7478 7485
imp 7486 89
* 300 254
s 7488
= 174 7489
imp 7490 89
all 7491
imp 7492 89
* 1 7489
+ 7494 17
= 681 7495
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
imp 7493 7500
imp 7501 89
= 7 7489
imp 7503 89
all 7504
imp 7505 89
+ 7494 5
= 681 7507
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
imp 7506 7512
imp 7513 89
imp 7514 109
imp 7502 7515
* 724 681
s 7517
= 174 7518
imp 7519 89
all 7520
imp 7521 89
* 1 7518
+ 7523 17
= 274 7524
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
imp 7522 7529
imp 7530 89
= 7 7518
imp 7532 89
all 7533
imp 7534 89
+ 7523 5
= 274 7536
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
imp 7535 7541
imp 7542 89
imp 7543 109
imp 7531 7544
all 7545
* 298 274
s 7547
= 174 7548
imp 7549 89
all 7550
imp 7551 89
* 1 7548
+ 7553 17
= 863 7554
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
imp 7552 7559
imp 7560 89
= 7 7548
imp 7562 89
all 7563
imp 7564 89
+ 7553 5
= 863 7566
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
imp 7565 7571
imp 7572 89
imp 7573 109
imp 7561 7574
all 7575
all 7576
= 1287 625
imp 7578 89
all 7579
imp 7580 89
imp 7581 89
imp 623 7582
imp 7583 89
= 1287 777
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
imp 776 7589
imp 7590 89
imp 7591 109
imp 7584 7592
all 7593
all 7594
all 7595
spec 790 383 1592
spec 7596 132 7597
spec 7577 17 7598
spec 7546 1 7599
spec 7516 5 7600
= 723 383
imp 7602 89
all 7603
imp 7604 89
imp 7487 7514
imp 7605 7606
imp 258 6947
all 7608
spec 7609 17 1592
spec 7607 1 7610
mp 3534 7611 1592
mp 7441 7612 1592
mp 5996 7601 7613
mp 6171 7614 1592
subst 7487 1 5 7615 1592
mp 7472 1592 7616
intro 7617
gen 7618
mp 7443 7460 7619
intro 7620
dne 7621
intro 7622
intro 7623
intro 7624
gen 7625
gen 7626
gen 7627
gen 7628
gen 7629
gen 7630
gen 7631
mp 897 7426 7632
intro 7633
imp 527 448
imp 363 7635
all 7636
+ 383 17
+ 7638 1
= 7639 5
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
imp 7637 7644
imp 7645 89
imp 7646 89
imp 363 7647
imp 7648 89
imp 7649 89
all 7650
+ 254 117
+ 7652 1
= 7653 5
imp 7654 89
all 7655
imp 7656 89
imp 7657 89
imp 451 7658
imp 7659 89
imp 7660 89
imp 363 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
spec 461 118 1592
spec 7666 5 7667
imp 872 273
imp 1050 7669
all 7670
all 7671
imp 7672 89
imp 1104 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 839 810
imp 258 7682
all 7683
all 7684
imp 7685 89
all 7686
imp 1334 448
imp 363 7688
all 7689
= 1633 5
imp 7691 89
all 7692
imp 7693 89
imp 872 810
imp 1050 7695
all 7696
all 7697
imp 7698 89
all 7699
imp 7700 89
imp 7694 7701
imp 7690 7702
imp 363 7703
= 1708 5
imp 7705 89
all 7706
imp 7707 89
imp 6946 810
imp 674 7709
all 7710
all 7711
imp 7712 89
all 7713
imp 7714 89
imp 7708 7715
imp 451 7716
imp 363 7717
all 7718
= 1643 683
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
imp 680 7724
imp 7725 89
imp 7726 810
imp 674 7727
all 7728
all 7729
imp 7730 89
all 7731
imp 7732 89
imp 6046 7733
imp 451 7734
imp 363 7735
all 7736
all 7737
spec 823 132 1592
spec 7738 117 7739
spec 7719 17 7740
spec 7704 1 7741
mp 363 7742 1592
mp 7637 7743 1592
= 1278 7638
imp 7745 89
all 7746
imp 7747 89
= 1633 7652
imp 7749 89
all 7750
imp 7751 89
imp 7657 7694
imp 7752 7753
= 1708 17
imp 7755 89
all 7756
imp 7757 89
imp 113 7708
imp 7758 7759
all 7760
spec 130 132 1592
spec 7761 5358 7762
spec 7754 1 7763
= 5358 5358
spec 7746 5 1592
refl 5358
law 7767
mp 7765 7766 7768
intro 7769
mp 7748 7764 7770
mp 7643 7771 1592
mp 3327 7744 7772
= 1335 1208
imp 7774 89
all 7775
imp 7776 89
+ 1213 383
= 17 7778
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
imp 7777 7783
imp 7784 89
imp 6946 273
imp 1203 7786
all 7787
all 7788
imp 7789 89
imp 7785 7790
imp 7791 89
imp 7792 89
all 7793
imp 7794 89
imp 7795 89
all 7796
imp 7797 89
* 724 117
s 7799
= 723 7800
imp 7801 89
all 7802
imp 7803 89
* 1 7800
+ 7805 132
= 5 7806
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
imp 7804 7811
imp 7812 89
= 132 6592
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
imp 6590 7818
imp 7819 89
= 117 6592
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
imp 6590 7825
imp 7826 89
imp 7820 7827
imp 1050 7828
all 7829
all 7830
imp 7831 89
imp 7813 7832
imp 7833 89
imp 7834 89
all 7835
imp 1334 579
imp 363 7837
all 7838
imp 1677 660
imp 363 7840
all 7841
* 928 132
s 7843
= 174 7844
imp 7845 89
all 7846
imp 7847 89
* 1 7844
+ 7849 17
= 5 7850
imp 7851 89
all 7852
imp 7853 89
imp 7854 89
imp 7848 7855
imp 7856 89
= 383 683
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
imp 680 7862
imp 7863 89
imp 7864 697
imp 1203 7865
all 7866
all 7867
imp 7868 89
imp 7857 7869
imp 7870 89
imp 7871 89
all 7872
imp 7873 89
imp 331 7874
imp 7842 7875
imp 656 7876
imp 331 531
imp 363 7878
all 7879
= 5 6164
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
imp 6163 7885
imp 7886 89
= 254 832
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
imp 830 7892
imp 7893 89
= 117 832
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
imp 830 7899
imp 7900 89
imp 7894 7901
imp 674 7902
all 7903
all 7904
imp 7905 89
imp 7887 7906
imp 7907 89
imp 7908 89
all 7909
imp 7910 89
imp 527 7911
imp 7880 7912
imp 523 7913
all 7914
spec 713 1 1592
spec 712 5 7916
spec 7915 117 7917
spec 7877 17 7918
mp 231 7919 1592
mp 7839 7920 1592
= 7653 17
imp 7922 89
all 7923
imp 7924 89
= 118 7652
imp 7926 89
all 7927
imp 7928 89
+ 681 132
= 133 7930
imp 7931 89
all 7932
imp 7933 89
+ 7930 1
= 7935 5
imp 7936 89
all 7937
imp 7938 89
imp 7939 795
imp 7934 7940
= 1278 17
imp 7942 89
all 7943
imp 7944 89
imp 113 3327
imp 7945 7946
all 7947
spec 130 17 1592
spec 7948 7638 7949
spec 7941 5 7950
+ 17 383
= 7952 7638
spec 7927 383 1592
spec 5306 383 5307
mp 7953 7954 7955
intro 7956
mp 7929 7951 7957
mp 7925 7958 1592
mp 122 7921 7959
= 1678 1742
imp 7961 89
all 7962
imp 7963 89
+ 1747 254
= 17 7965
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
imp 7964 7970
imp 7971 89
imp 6969 273
imp 1719 7973
all 7974
all 7975
imp 7976 89
imp 7972 7977
imp 7978 89
imp 7979 89
all 7980
imp 7981 89
imp 7982 89
all 7983
imp 7984 89
spec 7983 1 1592
imp 872 7827
imp 1050 7987
all 7988
all 7989
imp 7990 89
imp 7813 7991
imp 7992 89
spec 7793 17 1592
mp 7813 1592 1592
= 383 6873
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
imp 6871 8000
imp 8001 89
= 132 6873
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
imp 6871 8007
imp 8008 89
imp 8002 8009
imp 6042 8010
= 383 832
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
imp 830 8016
imp 8017 89
imp 7894 8018
imp 1719 8019
all 8020
spec 8021 5 1592
spec 8011 1 8022
mp 1050 8023 1592
* 298 863
s 8025
= 7 8026
imp 8027 89
all 8028
imp 8029 89
* 1 8026
+ 8031 5
= 1287 8032
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
imp 8030 8037
imp 8038 89
imp 8039 8002
imp 6042 8040
imp 6969 7894
imp 1719 8042
all 8043
spec 8044 5 1592
spec 8041 1 8045
mp 1050 8046 1592
mp 872 8047 1592
mp 7820 8024 8048
intro 8049
intro 8050
gen 8051
gen 8052
mp 7990 7995 8053
intro 8054
mp 7993 7994 8055
intro 8056
mp 7795 7986 8057
intro 8058
intro 8059
mp 7831 1592 1592
intro 8061
intro 8062
mp 7833 1592 8063
intro 8064
dne 8065
mp 7831 8060 8066
intro 8067
intro 7995
intro 8069
mp 7833 1592 8070
intro 8071
dne 8072
mp 7813 8068 8073
intro 8074
mp 7834 8075 1592
mp 7985 1592 8076
intro 8077
gen 8078
mp 7836 7960 8079
intro 8080
dne 8081
mp 7798 1592 8082
intro 8083
gen 8084
mp 7687 7773 8085
intro 8086
dne 8087
intro 8088
mp 7643 1592 1592
intro 8090
intro 8091
mp 7645 1592 8092
intro 8093
dne 8094
mp 7643 8089 8095
intro 8096
mp 7637 1592 1592
intro 8098
intro 8099
mp 7645 1592 8100
intro 8101
dne 8102
mp 7637 8097 8103
intro 8104
mp 7646 1592 1592
intro 8106
intro 8107
mp 7648 1592 8108
intro 8109
dne 8110
mp 7646 8105 8111
intro 8112
mp 363 1592 1592
intro 8114
intro 8115
mp 7648 1592 8116
intro 8117
dne 8118
mp 363 8113 8119
intro 8120
mp 7649 8121 1592
mp 7681 1592 8122
intro 8123
gen 8124
mp 7651 7668 8125
intro 8126
dne 8127
gen 8128
gen 8129
gen 8130
gen 8131
mp 856 7634 8132
intro 8133
= 174 132
imp 8135 89
all 8136
imp 8137 89
imp 839 7827
imp 8138 8139
all 8140
all 8141
imp 8142 89
all 8143
imp 8144 89
imp 331 8145
all 8146
= 25 17
imp 8148 89
all 8149
imp 8150 89
spec 8146 5 1592
spec 97 5 1592
mp 8151 8152 8153
intro 8154
= 174 300
imp 8156 89
all 8157
imp 8158 89
imp 8159 8139
all 8160
all 8161
imp 8162 89
all 8163
imp 8164 89
imp 586 8165
imp 8146 8166
all 8167
= 2 17
imp 8169 89
all 8170
imp 8171 89
imp 382 811
all 8173
all 8174
imp 8175 89
all 8176
imp 8177 89
imp 8172 8178
ind 8146
= 0 266
imp 8181 89
all 8182
imp 8183 89
imp 8184 89
imp 264 8185
imp 8186 89
imp 6599 8187
imp 382 8188
all 8189
all 8190
spec 8176 0 1592
= 174 17
imp 8193 89
all 8194
imp 8195 89
spec 186 5 1592
= 299 0
imp 8198 89
all 8199
imp 8200 89
imp 102 3658
imp 8201 8202
spec 6051 0 6052
spec 8203 5 8204
mp 382 8205 1592
spec 102 5 1592
mp 8172 8206 8207
mp 8196 8197 8208
intro 8209
dne 8210
intro 8211
intro 8212
gen 8213
gen 8214
mp 8191 8192 8215
intro 8216
intro 8217
mp 8179 8180 8218
= 174 724
imp 8220 89
all 8221
imp 8222 89
imp 872 697
imp 8223 8224
all 8225
all 8226
imp 8227 89
all 8228
imp 8229 89
imp 6880 89
all 8231
imp 839 89
all 8233
imp 8234 89
= 863 266
imp 8236 89
all 8237
imp 8238 89
imp 8239 89
imp 264 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
all 8245
spec 499 383 1592
spec 8246 132 8247
spec 8235 5 8248
imp 6946 7901
imp 932 8250
all 8251
all 8252
imp 8253 89
all 8254
imp 8255 89
* 300 383
s 8257
= 174 8258
imp 8259 89
all 8260
imp 8261 89
* 1 8258
+ 8263 17
= 5 8264
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
imp 8262 8269
imp 8270 89
imp 8018 7901
imp 258 8272
all 8273
all 8274
imp 8275 89
imp 8271 8276
imp 8277 89
imp 8278 89
all 8279
imp 1334 2561
imp 363 8281
all 8282
* 724 254
s 8284
= 174 8285
imp 8286 89
all 8287
imp 8288 89
* 1 8285
+ 8290 17
= 5 8291
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
imp 8289 8296
imp 8297 89
= 254 865
imp 8299 89
all 8300
imp 8301 89
imp 8302 89
imp 862 8303
imp 8304 89
= 117 865
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
imp 862 8310
imp 8311 89
imp 8305 8312
imp 1050 8313
all 8314
all 8315
imp 8316 89
imp 8298 8317
imp 8318 89
imp 8319 89
all 8320
imp 8321 89
imp 1334 8322
imp 8283 8323
imp 1264 8324
imp 331 2150
imp 363 8326
all 8327
= 5 7465
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
imp 7464 8333
imp 8334 89
= 681 6939
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
imp 6937 8340
imp 8341 89
= 117 6939
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
imp 6937 8347
imp 8348 89
imp 8342 8349
imp 674 8350
all 8351
all 8352
imp 8353 89
imp 8335 8354
imp 8355 89
imp 8356 89
all 8357
imp 8358 89
imp 1677 8359
imp 8328 8360
imp 1707 8361
all 8362
= 274 683
imp 8364 89
all 8365
imp 8366 89
imp 8367 89
imp 680 8368
imp 8369 89
imp 8370 697
imp 674 8371
all 8372
all 8373
imp 8374 89
imp 670 8375
imp 8376 89
imp 8377 89
all 8378
imp 8379 89
imp 331 8380
imp 663 8381
imp 656 8382
all 8383
all 8384
spec 713 5 1592
spec 8385 117 8386
spec 8363 17 8387
spec 8325 1 8388
mp 523 8389 1592
imp 1771 2561
imp 363 8391
spec 8392 1 1592
mp 363 8393 1592
= 133 254
imp 8395 89
all 8396
imp 8397 89
imp 3327 113
imp 2360 8399
spec 130 1 1592
spec 129 117 8401
spec 8400 383 8402
mp 527 8403 1592
mp 8398 8404 1592
mp 1677 8394 8405
intro 8406
intro 8407
gen 8408
mp 534 8390 8409
= 1708 132
imp 8411 89
all 8412
imp 8413 89
imp 6046 113
imp 7086 8415
spec 129 254 8401
spec 8416 117 8417
* 300 681
s 8419
= 7 8420
imp 8421 89
all 8422
imp 8423 89
* 1 8420
+ 8425 5
= 274 8426
imp 8427 89
all 8428
imp 8429 89
imp 8430 89
imp 8424 8431
imp 8432 89
imp 8433 1909
imp 872 2010
all 8435
= 8 1287
imp 8437 89
all 8438
imp 8439 89
imp 7453 8440
all 8441
all 8442
spec 718 254 1592
spec 8443 383 8444
spec 8436 17 8445
spec 8434 1 8446
mp 6880 8447 1592
mp 1771 8418 8448
mp 8414 8449 1592
mp 527 8410 8450
imp 6969 8312
imp 4392 8452
all 8453
all 8454
imp 8455 89
all 8456
imp 8457 89
spec 8456 1 1592
= 5 383
imp 8460 89
= 299 681
imp 8462 89
all 8463
imp 8464 89
= 254 7566
imp 8466 89
all 8467
imp 8468 89
imp 8469 89
imp 7565 8470
imp 8471 89
= 132 7566
imp 8473 89
all 8474
imp 8475 89
imp 8476 89
imp 7565 8477
imp 8478 89
imp 8472 8479
imp 8465 8480
= 383 6939
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
imp 6937 8486
imp 8487 89
imp 8342 8488
imp 1203 8489
all 8490
spec 8491 5 1592
spec 8481 1 8492
mp 258 8493 1592
* 298 1287
s 8495
= 7 8496
imp 8497 89
all 8498
imp 8499 89
* 1 8496
+ 8501 5
= 1643 8502
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
imp 8500 8507
imp 8508 89
imp 8509 8472
imp 8465 8510
imp 6993 8342
imp 1203 8512
all 8513
spec 8514 5 1592
spec 8511 1 8515
mp 258 8516 1592
mp 6946 8517 1592
mp 8018 8494 8518
intro 8519
= 25 254
imp 8521 89
all 8522
imp 8523 89
spec 7089 383 7090
spec 7096 383 7097
mp 932 8526 1592
mp 8524 8525 8527
mp 8461 8528 1592
mp 258 8520 8529
mp 7901 1592 8530
intro 8531
* 6 274
s 8533
= 174 8534
imp 8535 89
all 8536
imp 8537 89
* 1 8534
+ 8539 17
= 132 8540
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
imp 8538 8545
imp 8546 89
subst 4460 5 383 1592 4468
* 928 863
s 8549
= 7 8550
imp 8551 89
all 8552
imp 8553 89
* 1 8550
+ 8555 5
= 1287 8556
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
imp 8554 8561
imp 8562 89
* 1740 274
s 8564
= 7 8565
imp 8566 89
all 8567
imp 8568 89
* 1 8565
+ 8570 5
= 132 8571
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
imp 8569 8576
imp 8577 89
= 723 8550
imp 8579 89
all 8580
imp 8581 89
+ 8555 132
= 1287 8583
imp 8584 89
all 8585
imp 8586 89
imp 8587 89
imp 8582 8588
imp 8589 89
* 1740 1287
s 8591
= 1335 8592
imp 8593 89
all 8594
imp 8595 89
* 1 8592
+ 8597 383
= 1643 8598
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
imp 8596 8603
imp 8604 89
= 7 8592
imp 8606 89
all 8607
imp 8608 89
+ 8597 5
= 1643 8610
imp 8611 89
all 8612
imp 8613 89
imp 8614 89
imp 8609 8615
imp 8616 89
imp 8617 5743
imp 8605 8618
* 1593 1643
s 8620
= 174 8621
imp 8622 89
all 8623
imp 8624 89
* 1 8621
+ 8626 17
= 1720 8627
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
imp 8625 8632
imp 8633 89
= 7 8621
imp 8635 89
all 8636
imp 8637 89
+ 8626 5
= 1720 8639
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
imp 8638 8644
imp 8645 89
imp 8646 109
imp 8634 8647
all 8648
* 298 1720
s 8650
= 174 8651
imp 8652 89
all 8653
imp 8654 89
* 1 8651
+ 8656 17
= 1859 8657
imp 8658 89
all 8659
imp 8660 89
imp 8661 89
imp 8655 8662
imp 8663 89
= 7 8651
imp 8665 89
all 8666
imp 8667 89
+ 8656 5
= 1859 8669
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
imp 8668 8674
imp 8675 89
imp 8676 109
imp 8664 8677
all 8678
all 8679
= 1976 625
imp 8681 89
all 8682
imp 8683 89
imp 8684 89
imp 623 8685
imp 8686 89
= 1976 777
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
imp 776 8692
imp 8693 89
imp 8694 109
imp 8687 8695
all 8696
all 8697
all 8698
spec 790 863 1592
spec 8699 274 8700
spec 8680 383 8701
spec 8649 117 8702
spec 8619 1 8703
mp 8590 8704 1592
mp 8563 8705 1592
subst 8578 117 1 8706 1592
intro 8707
* 6 1287
s 8709
= 174 8710
imp 8711 89
all 8712
imp 8713 89
* 1 8710
+ 8715 17
= 1643 8716
imp 8717 89
all 8718
imp 8719 89
imp 8720 89
imp 8714 8721
imp 8722 89
refl 383
law 8724
subst 2151 383 5 8548 8725
subst 8723 5 383 8726 1592
mp 8563 8708 8727
subst 8547 383 5 8548 8728
mp 7901 1592 8729
intro 8730
mp 8461 8532 8731
intro 8732
dne 8733
intro 8734
intro 8735
gen 8736
gen 8737
mp 8253 8459 8738
intro 8739
intro 8740
mp 8275 1592 1592
intro 8742
intro 8743
mp 8277 1592 8744
intro 8745
dne 8746
mp 8275 8741 8747
intro 8748
mp 8271 1592 1592
intro 8750
intro 8751
mp 8277 1592 8752
intro 8753
dne 8754
mp 8271 8749 8755
intro 8756
mp 8278 8757 1592
mp 8458 1592 8758
intro 8759
gen 8760
mp 8280 8451 8761
intro 8762
dne 8763
mp 8256 1592 8764
intro 8765
gen 8766
mp 8232 8249 8767
intro 8768
dne 8769
mp 8230 1592 8770
intro 8771
gen 8772
mp 8144 3373 8773
intro 8774
dne 8775
intro 8776
= 25 173
imp 8778 89
all 8779
imp 8780 89
imp 191 113
imp 8781 8782
spec 129 198 8401
spec 8783 17 8784
spec 107 1 1592
mp 107 8785 8786
mp 586 8787 1592
mp 331 8777 8788
intro 8789
intro 8790
gen 8791
mp 8168 8219 8792
mp 8147 8155 8793
intro 8794
intro 8795
intro 8796
gen 8797
gen 8798
gen 8799
gen 8800
mp 824 8134 8801
intro 8802
+ 633 5
= 8804 383
imp 8805 89
all 8806
imp 8807 89
imp 8808 89
imp 776 8809
imp 8810 89
+ 633 17
= 8812 383
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
imp 623 8817
imp 8818 89
= 299 8258
imp 8820 89
all 8821
imp 8822 89
* 8258 1
+ 8824 117
= 8825 254
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
imp 8823 8830
imp 8831 89
= 7 8258
imp 8833 89
all 8834
imp 8835 89
+ 8824 5
= 8837 254
imp 8838 89
all 8839
imp 8840 89
imp 8841 89
imp 8836 8842
imp 8843 89
imp 8844 3399
imp 8832 8845
* 8285 1
+ 8847 17
= 8848 681
imp 8849 89
all 8850
imp 8851 89
imp 8852 89
imp 8289 8853
imp 8854 89
= 7 8285
imp 8856 89
all 8857
imp 8858 89
+ 8847 5
= 8860 681
imp 8861 89
all 8862
imp 8863 89
imp 8864 89
imp 8859 8865
imp 8866 89
imp 8867 109
imp 8855 8868
all 8869
= 747 274
imp 8871 89
all 8872
imp 8873 89
imp 8874 89
imp 746 8875
imp 8876 89
= 468 274
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
imp 466 8882
imp 8883 89
imp 8884 109
imp 8877 8885
all 8886
all 8887
spec 766 132 1592
spec 8888 259 8889
spec 8870 5 8890
spec 8846 1 8891
+ 8263 5
= 254 8893
imp 8894 89
all 8895
imp 8896 89
imp 8897 89
imp 8836 8898
imp 8899 89
imp 8900 8844
* 676 1
+ 8902 5
= 8903 681
imp 8904 89
all 8905
imp 8906 89
imp 8907 89
imp 680 8908
imp 8909 89
imp 690 8910
all 8911
= 274 266
imp 8913 89
all 8914
imp 8915 89
imp 8916 89
imp 264 8917
imp 8918 89
= 482 274
imp 8920 89
all 8921
imp 8922 89
imp 8923 89
imp 264 8924
imp 8925 89
imp 8919 8926
all 8927
all 8928
spec 771 132 1592
spec 8929 117 8930
spec 8912 17 8931
spec 8901 5 8932
mp 632 8933 1592
mp 8819 8892 8934
spec 8901 1 8932
mp 784 8936 1592
mp 8811 8935 8937
intro 8938
intro 8939
gen 8940
gen 8941
gen 8942
gen 8943
gen 8944
mp 791 8803 8945
intro 8946
mp 264 1592 1592
intro 8948
intro 8949
mp 272 1592 8950
intro 8951
dne 8952
mp 264 1592 8953
mp 270 1592 1592
intro 8955
intro 8956
mp 272 1592 8957
intro 8958
dne 8959
spec 8814 1 1592
* 591 5
+ 8962 17
= 8963 1
= 1 383
refl 132
law 8966
subst 8965 132 266 1592 8967
= 8963 42
= 633 624
spec 66 260 1592
spec 8970 1 8971
refl 482
law 8973
subst 8969 481 265 8972 8974
subst 8964 266 132 8968 8975
mp 483 8961 8976
intro 8977
mp 8816 1592 8978
intro 8979
gen 8980
mp 269 8960 8981
intro 8982
dne 8983
mp 486 8954 8984
intro 8985
intro 8986
gen 8987
gen 8988
gen 8989
gen 8990
mp 772 8947 8991
intro 8992
imp 733 89
all 8994
+ 301 17
= 729 8996
+ 1 132
= 8998 5305
= 132 117
imp 8999 9000
= 5284 13
= 383 5
imp 9002 9003
all 9004
spec 46 117 1592
spec 9005 17 9006
spec 9001 301 9007
+ 5853 132
= 9009 1
= 254 1
* 724 1
+ 9012 117
+ 5853 117
= 9013 9014
= 299 724
imp 9016 89
all 9017
imp 9018 89
= 723 928
imp 9020 89
all 9021
imp 9022 89
+ 1054 117
= 9024 254
+ 9012 132
= 9026 254
imp 9027 209
imp 9025 9028
imp 9023 9029
= 1335 1740
imp 9031 89
all 9032
imp 9033 89
+ 1207 132
= 9035 681
* 928 1
+ 9037 383
= 9038 681
imp 9039 209
imp 9036 9040
imp 9034 9041
all 9042
= 1678 1593
imp 9044 89
all 9045
imp 9046 89
+ 1741 383
= 9048 274
* 1740 1
+ 9050 17
= 9051 274
imp 9052 209
imp 9049 9053
imp 9047 9054
all 9055
all 9056
= 723 1794
imp 9058 89
all 9059
imp 9060 89
+ 1879 117
= 9062 863
* 1593 1
+ 9064 17
= 9065 863
imp 9066 209
imp 9063 9067
imp 9061 9068
all 9069
all 9070
all 9071
= 729 1287
= 732 1287
imp 9074 209
imp 9073 9075
imp 728 9076
all 9077
all 9078
all 9079
all 9080
spec 741 383 1592
spec 9081 132 9082
spec 9072 17 9083
spec 9057 117 9084
spec 9043 1 9085
spec 9030 5 9086
mp 9019 9087 1592
mp 733 9088 1592
mp 730 9089 1592
mp 113 3403 9090
= 1335 928
imp 9092 89
all 9093
imp 9094 89
= 9009 254
= 9013 254
imp 9097 331
imp 9096 9098
imp 9095 9099
= 1678 1740
imp 9101 89
all 9102
imp 9103 89
+ 1207 383
= 9105 681
+ 9037 132
= 9107 681
imp 9108 209
imp 9106 9109
imp 9104 9110
all 9111
= 1772 1593
imp 9113 89
all 9114
imp 9115 89
+ 1741 254
= 9117 274
imp 9118 9053
imp 9116 9119
all 9120
all 9121
spec 9072 117 9083
spec 9122 17 9123
spec 9112 5 9124
spec 9100 1 9125
mp 728 9126 1592
mp 730 9127 1592
mp 733 9128 1592
mp 209 9091 9129
subst 4460 5 1 9130 4468
subst 2872 1 5 9131 2944
refl 8996
law 9133
subst 9015 5 1 9132 9134
= 1 9024
refl 732
law 9137
subst 9136 732 383 1592 9138
subst 9011 732 8996 9135 9139
subst 9010 383 8996 9140 1592
mp 8997 9008 9141
mp 5742 1592 9142
intro 9143
gen 9144
mp 8995 1592 9145
intro 9146
dne 9147
mp 37 1592 9148
intro 9149
gen 9150
mp 750 1592 9151
intro 9152
dne 9153
intro 9154
mp 758 1592 1592
intro 9156
intro 9157
mp 760 1592 9158
intro 9159
dne 9160
mp 758 9155 9161
intro 9162
mp 466 1592 1592
intro 9164
intro 9165
mp 760 1592 9166
intro 9167
dne 9168
mp 466 9163 9169
intro 9170
mp 761 9171 1592
intro 9172
mp 751 1592 1592
intro 9174
intro 9175
mp 753 1592 9176
intro 9177
dne 9178
mp 751 9173 9179
intro 9180
mp 746 1592 1592
intro 9182
intro 9183
mp 753 1592 9184
intro 9185
dne 9186
mp 746 9181 9187
intro 9188
mp 754 9189 1592
intro 9190
intro 9191
gen 9192
gen 9193
gen 9194
gen 9195
mp 767 8993 9196
intro 9197
s 9009
+ 9199 1
= 9200 9009
imp 9201 89
all 9202
imp 9203 89
spec 186 729 1592
+ 9024 1
= 9206 9009
imp 9207 89
all 9208
imp 9209 89
= 9200 9024
imp 9211 89
all 9212
imp 9213 89
+ 6209 383
s 9215
+ 9216 1
* 928 17
+ 9218 132
= 9217 9219
imp 9220 89
all 9221
imp 9222 89
+ 9219 1
= 9224 5
imp 9225 89
all 9226
imp 9227 89
= 9217 5
imp 9229 89
all 9230
imp 9231 89
imp 9228 9232
imp 9223 9233
* 1740 132
+ 9235 254
s 9236
+ 9237 1
= 9238 17
imp 9239 89
all 9240
imp 9241 89
= 9238 5
imp 9243 89
all 9244
imp 9245 89
imp 113 9246
imp 9242 9247
all 9248
s 729
spec 130 9250 1592
spec 9249 732 9251
spec 9234 729 9252
+ 5853 724
+ 9254 1
= 9255 9024
imp 9256 89
all 9257
imp 9258 89
= 9200 9254
imp 9260 89
all 9261
imp 9262 89
+ 6209 928
= 9217 9264
imp 9265 89
all 9266
imp 9267 89
+ 9264 1
= 9269 5
imp 9270 89
all 9271
imp 9272 89
imp 9273 9232
imp 9268 9274
+ 301 300
spec 9249 9276 9251
spec 9275 732 9277
+ 5853 300
+ 9279 1
= 9280 9254
imp 9281 89
all 9282
imp 9283 89
= 9200 9279
imp 9285 89
all 9286
imp 9287 89
+ 6209 724
= 9217 9289
imp 9290 89
all 9291
imp 9292 89
+ 9289 1
= 9294 5
imp 9295 89
all 9296
imp 9297 89
imp 9298 9232
imp 9293 9299
+ 301 298
spec 9249 9301 9251
spec 9300 9276 9302
= 9250 9301
= 9199 1
imp 9305 9232
spec 115 9250 1592
spec 9306 9301 9307
= 1 9279
addS 301 117
law 9310
refl 9301
law 9312
subst 9309 9301 9250 9311 9313
mp 9304 9308 9314
mp 9288 9303 9315
+ 5853 1
= 9317 5853
imp 9318 89
all 9319
imp 9320 89
+ 6209 1
= 9322 6209
imp 9323 89
all 9324
imp 9325 89
+ 6209 5
= 9294 9327
imp 9328 89
all 9329
imp 9330 89
imp 1588 9331
imp 9326 9332
+ 9235 1
= 9334 9235
imp 9335 89
all 9336
imp 9337 89
+ 9235 17
+ 9339 1
+ 9235 5
= 9340 9341
imp 9342 89
all 9343
imp 9344 89
imp 113 9345
imp 9338 9346
all 9347
+ 7267 1
= 9349 117
imp 9350 89
all 9351
imp 9352 89
+ 7267 17
+ 9354 1
= 9355 140
imp 9356 89
all 9357
imp 9358 89
imp 113 9359
imp 9353 9360
all 9361
all 9362
spec 149 301 1592
spec 9363 301 9364
spec 9348 298 9365
spec 9333 300 9366
spec 97 301 1592
mp 9321 9367 9368
mp 728 9369 1592
mp 9284 9316 9370
mp 9263 9278 9371
+ 1054 1
= 9373 9024
imp 9374 89
all 9375
imp 9376 89
= 9255 1054
imp 9378 89
all 9379
imp 9380 89
= 9269 9218
imp 9382 89
all 9383
imp 9384 89
+ 9218 1
= 9386 5
imp 9387 89
all 9388
imp 9389 89
imp 9390 9273
imp 9385 9391
+ 9235 1740
+ 9393 1
= 9394 17
imp 9395 89
all 9396
imp 9397 89
= 9394 5
imp 9399 89
all 9400
imp 9401 89
imp 113 9402
imp 9398 9403
all 9404
spec 130 9276 1592
spec 9405 731 9406
spec 9392 732 9407
* 724 173
+ 9409 1
= 9410 1054
imp 9411 89
all 9412
imp 9413 89
= 9255 9409
imp 9415 89
all 9416
imp 9417 89
* 928 298
= 9269 9419
imp 9420 89
all 9421
imp 9422 89
+ 9419 1
= 9424 5
imp 9425 89
all 9426
imp 9427 89
imp 9428 9273
imp 9423 9429
* 300 6
spec 9405 9431 9406
spec 9430 731 9432
= 9276 9431
= 9254 1
imp 9435 9273
spec 115 9276 1592
spec 9436 9431 9437
= 1 9409
mulS 300 5
law 9440
refl 9431
law 9442
subst 9439 9431 9276 9441 9443
mp 9434 9438 9444
mp 9418 9433 9445
= 9424 1207
imp 9447 89
all 9448
imp 9449 89
imp 3658 9450
imp 6208 9451
= 1772 1740
imp 9453 89
all 9454
imp 9455 89
* 1740 17
+ 9457 1
= 9458 1741
imp 9459 89
all 9460
imp 9461 89
imp 113 9462
imp 9456 9463
all 9464
= 1910 117
imp 9466 89
all 9467
imp 9468 89
* 1593 17
+ 9470 1
= 9471 153
imp 9472 89
all 9473
imp 9474 89
imp 113 9475
imp 9469 9476
all 9477
all 9478
spec 162 300 1592
spec 9479 300 9480
spec 9465 6 9481
spec 9452 1 9482
mp 6204 9483 6242
mp 191 9484 1592
mp 9414 9446 9485
mp 9381 9408 9486
= 732 732
spec 9375 17 1592
mp 9488 9489 9138
intro 9490
mp 9377 9487 9491
mp 9259 9372 9492
mp 9214 9253 9493
= 732 729
= 9024 1
imp 9496 9228
spec 115 732 1592
spec 9497 729 9498
= 1 9009
refl 729
law 9501
subst 9500 729 383 1592 9502
subst 9496 383 729 9503 1592
mp 9495 9499 9504
mp 9210 9494 9505
mp 9204 9205 9506
intro 9507
mp 191 9508 3920
intro 9509
dne 9510
intro 9511
intro 9512
intro 9513
gen 9514
gen 9515
gen 9516
gen 9517
gen 9518
gen 9519
mp 742 9198 9520
intro 9521
imp 2872 89
spec 215 1 1592
spec 214 5 9524
imp 452 331
spec 211 5 1592
spec 9526 1 9527
mp 205 9528 1592
mp 209 9525 9529
imp 3399 126
spec 115 5 1592
spec 9531 1 9532
subst 2872 1 5 1592 2944
mp 109 9533 9534
mp 113 1592 9535
intro 9536
mp 9523 9530 9537
intro 9538
gen 9539
gen 9540
mp 722 9522 9541
intro 9542
+ 5 265
= 9544 132
spec 2358 265 1592
* 5 591
+ 17 9547
= 9548 1
= 25 42
spec 15 5 1592
spec 9550 265 9551
subst 9549 266 132 8968 9552
mp 9545 9546 9553
intro 9554
mp 2360 1592 9555
intro 9556
gen 9557
mp 269 8960 9558
intro 9559
dne 9560
intro 9561
gen 9562
gen 9563
gen 9564
gen 9565
mp 719 9543 9566
intro 9567
= 7 132
imp 9569 89
all 9570
imp 9571 89
* 6 383
s 9573
* 9574 1
* 8258 17
s 9576
= 9575 9577
imp 9578 89
all 9579
imp 9580 89
imp 9572 9581
all 9582
imp 9583 89
all 9584
imp 209 531
imp 363 9586
all 9587
* 6 254
s 9589
* 9590 1
* 6867 17
s 9592
= 9591 9593
imp 9594 89
all 9595
imp 9596 89
imp 586 9597
all 9598
imp 9599 89
all 9600
imp 9601 89
imp 9588 9602
imp 523 9603
spec 605 17 1592
spec 9604 5 9605
mp 656 9606 1592
mp 663 9607 1592
+ 8263 117
= 5 9609
imp 9610 89
all 9611
imp 9612 89
imp 9613 89
imp 8823 9614
imp 9615 89
imp 839 7901
imp 258 9617
all 9618
all 9619
imp 9620 89
imp 9616 9621
imp 9622 89
imp 9623 89
all 9624
imp 9625 89
s 8962
* 590 383
+ 9628 17
* 9627 9629
+ 383 9630
= 9631 625
imp 9632 89
all 9633
imp 9634 89
imp 9635 89
imp 623 9636
imp 9637 89
* 8285 117
s 9639
* 8284 681
+ 9641 132
* 9640 9642
+ 681 9643
= 9644 683
imp 9645 89
all 9646
imp 9647 89
imp 9648 89
imp 680 9649
imp 9650 89
imp 690 9651
imp 674 9652
all 9653
all 9654
imp 9655 89
imp 9638 9656
imp 9657 89
s 481
* 259 132
+ 9660 5
* 9659 9661
+ 132 9662
spec 9624 9663 1592
= 25 590
imp 9665 89
all 9666
imp 9667 89
imp 126 7095
spec 180 5 1592
spec 9669 259 9670
= 133 590
imp 9672 89
all 9673
imp 9674 89
= 25 132
imp 9676 89
all 9677
imp 9678 89
= 118 383
imp 9680 89
all 9681
imp 9682 89
imp 3327 126
imp 9683 9684
= 133 17
imp 9686 89
all 9687
imp 9688 89
imp 113 795
imp 9689 9690
all 9691
spec 130 5 1592
spec 9692 117 9693
spec 9685 259 9694
mp 9679 9695 1592
+ 6765 1
= 9697 590
imp 9698 89
all 9699
imp 9700 89
= 133 6765
imp 9702 89
all 9703
imp 9704 89
* 51 383
= 1278 9706
imp 9707 89
all 9708
imp 9709 89
+ 9706 1
= 9711 5
imp 9712 89
all 9713
imp 9714 89
imp 9715 3327
imp 9710 9716
= 1633 17
imp 9718 89
all 9719
imp 9720 89
imp 113 7694
imp 9721 9722
all 9723
spec 130 117 1592
spec 9724 6336 9725
spec 9717 259 9726
= 117 6336
imp 5743 3327
spec 115 117 1592
spec 9729 6336 9730
= 1 6765
spec 56 117 1592
refl 6336
law 9734
subst 9732 6336 117 9733 9735
mp 9728 9731 9736
mp 9705 9727 9737
= 133 132
imp 9739 89
all 9740
imp 9741 89
= 227 298
imp 9743 89
all 9744
imp 9745 89
= 227 300
imp 9747 89
all 9748
imp 9749 89
= 9711 301
imp 9751 89
all 9752
imp 9753 89
imp 3327 9754
imp 9750 9755
= 227 724
imp 9757 89
all 9758
imp 9759 89
+ 5939 1
= 9761 1054
imp 9762 89
all 9763
imp 9764 89
imp 113 9765
imp 9760 9766
all 9767
= 9761 153
imp 9769 89
all 9770
imp 9771 89
imp 113 9772
imp 656 9773
all 9774
all 9775
spec 162 51 1592
spec 9776 173 9777
spec 9768 117 9778
spec 9756 117 9779
spec 419 17 1592
mp 9746 9780 9781
spec 97 117 1592
mp 9742 9782 9783
mp 9701 9738 9784
mp 9675 9696 9785
mp 9668 9671 9786
mp 623 1592 9787
* 1 9661
+ 9789 132
* 9790 260
+ 9791 5
= 9663 9792
spec 9633 9790 1592
s 633
* 9795 9629
+ 383 9796
* 1 9629
+ 9798 383
* 9799 591
+ 9800 17
= 9797 9801
s 8824
* 8257 254
+ 9804 5
* 9803 9805
+ 254 9806
* 1 9805
+ 9808 254
* 9809 8258
+ 9810 5
= 9807 9811
all 9812
s 8847
* 8284 17
+ 9815 5
* 9814 9816
+ 17 9817
* 1 9816
+ 9819 17
* 9820 8285
+ 9821 5
= 9818 9822
all 9823
all 9824
spec 618 259 1592
spec 9825 132 9826
spec 9813 5 9827
spec 9802 1 9828
mp 9793 9794 9829
intro 9830
mp 9635 9788 9831
intro 9832
mp 9638 1592 9833
= 8902 9643
imp 9835 89
all 9836
imp 9837 89
* 7428 1
= 9839 5
imp 9840 89
all 9841
imp 9842 89
+ 274 5
= 9844 7465
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
imp 7464 9849
imp 9850 89
imp 9843 9851
imp 7472 9852
+ 9804 117
* 9577 9854
= 174 7474
imp 9856 89
all 9857
imp 9858 89
+ 7479 17
= 863 9860
imp 9861 89
all 9862
imp 9863 89
imp 9864 89
imp 9859 9865
imp 9866 89
* 7474 1
= 9868 5
imp 9869 89
all 9870
imp 9871 89
+ 863 5
= 9873 9860
imp 9874 89
all 9875
imp 9876 89
imp 9877 89
imp 9859 9878
imp 9879 89
imp 9872 9880
imp 9867 9881
all 9882
= 174 8026
imp 9884 89
all 9885
imp 9886 89
+ 8031 17
= 1287 9888
imp 9889 89
all 9890
imp 9891 89
imp 9892 89
imp 9887 9893
imp 9894 89
* 8026 1
= 9896 5
imp 9897 89
all 9898
imp 9899 89
+ 1287 5
= 9901 9888
imp 9902 89
all 9903
imp 9904 89
imp 9905 89
imp 9887 9906
imp 9907 89
imp 9900 9908
imp 9895 9909
all 9910
all 9911
= 1643 625
imp 9913 89
all 9914
imp 9915 89
imp 9916 89
imp 623 9917
imp 9918 89
+ 1643 5
= 9920 625
imp 9921 89
all 9922
imp 9923 89
imp 9924 89
imp 623 9925
imp 9926 89
imp 637 9927
imp 9919 9928
all 9929
all 9930
all 9931
spec 651 254 1592
spec 9932 383 9933
spec 9912 5 9934
spec 9883 1 9935
spec 9853 9855 9936
mp 690 9937 1592
= 8902 9640
imp 9939 89
all 9940
imp 9941 89
* 928 681
s 9943
* 9944 132
s 9945
= 9839 9946
imp 9947 89
all 9948
imp 9949 89
* 9946 5
= 9839 9951
imp 9952 89
all 9953
imp 9954 89
imp 9950 9955
= 9868 17
imp 9957 89
all 9958
imp 9959 89
= 9868 69
imp 9961 89
all 9962
imp 9963 89
imp 9960 9964
all 9965
spec 440 9574 1592
spec 9966 9577 9967
spec 9956 9854 9968
= 7 254
imp 9970 89
all 9971
imp 9972 89
* 6 681
s 9974
* 9975 1
= 9976 9946
imp 9977 89
all 9978
imp 9979 89
imp 9973 9980
spec 9981 5 1592
mp 674 9982 1592
mp 9942 9969 9983
mp 9838 9938 9984
intro 9985
intro 9986
gen 9987
gen 9988
mp 9655 9834 9989
intro 9990
mp 9658 9664 9991
intro 9992
mp 9626 1592 9993
intro 9994
gen 9995
mp 9585 9608 9996
intro 9997
dne 9998
intro 9999
intro 10000
intro 10001
gen 10002
gen 10003
gen 10004
gen 10005
mp 714 9568 10006
intro 10007
mp 623 1592 1592
intro 10009
intro 10010
mp 631 1592 10011
intro 10012
dne 10013
mp 623 1592 10014
mp 629 1592 1592
intro 10016
intro 10017
mp 631 1592 10018
intro 10019
dne 10020
+ 254 17
= 10022 9609
imp 10023 89
all 10024
imp 10025 89
= 8824 17
imp 10027 89
all 10028
+ 681 117
+ 8290 132
= 10030 10031
imp 10032 89
all 10033
imp 10034 89
* 8 8258
+ 10036 117
= 10022 10037
spec 10033 8 1592
* 18 8285
+ 10040 132
= 5305 10041
* 5 8258
+ 10043 117
refl 254
law 10045
subst 2481 254 10044 1592 10046
* 17 8285
+ 10048 132
+ 10049 1
= 10050 10041
* 8285 5
= 1 10052
refl 8824
law 10054
subst 10053 8824 17 1592 10055
subst 1524 17 8824 10056 2191
+ 10049 10052
= 10058 1
* 132 383
* 1 10060
* 5 10060
+ 384 117
+ 10062 10063
+ 5 10064
+ 4001 10065
+ 10061 10066
+ 1 10067
= 1 10041
= 10041 1
+ 10062 384
+ 5 10071
+ 4001 10072
+ 10061 10073
+ 1 10074
+ 10075 117
* 383 254
* 5 10077
* 17 10077
+ 10079 2352
+ 17 10080
+ 976 10081
+ 10078 10082
+ 5 10083
+ 10084 132
= 10085 1
+ 10074 117
+ 1 10087
+ 10083 132
+ 5 10089
= 10090 8
= 10089 1
+ 10073 117
+ 10061 10093
+ 10082 132
+ 10078 10095
+ 10078 1
= 10096 10097
= 10095 1
+ 10072 117
+ 4001 10100
+ 10081 132
+ 976 10102
= 10103 3977
= 10102 1
+ 10071 117
+ 5 10106
+ 10080 132
+ 17 10108
= 10109 25
+ 10080 1
+ 2352 1
+ 10079 10112
= 10111 10113
* 254 681
* 117 10115
+ 10116 5
+ 10117 1
+ 10116 8
= 10118 10119
all 10120
spec 23 10062 1592
spec 10121 384 10122
spec 10114 117 10123
refl 10107
law 10125
subst 10110 10106 10064 10124 10126
+ 10081 1
+ 17 10111
= 10128 10129
+ 117 8
= 164 10131
all 10132
spec 23 5 1592
spec 10133 10071 10134
spec 10130 117 10135
subst 10105 10107 10065 10127 10136
refl 10101
law 10138
subst 10104 10100 10065 10137 10139
+ 10082 1
+ 976 10128
= 10141 10142
+ 3982 5
+ 10144 1
+ 3982 8
= 10145 10146
all 10147
spec 23 4001 1592
spec 10148 10072 10149
spec 10143 117 10150
subst 10099 10101 10066 10140 10151
refl 10094
law 10153
subst 10098 10093 10066 10152 10154
+ 10083 1
+ 10078 10141
= 10156 10157
* 17 10115
+ 10159 5
+ 10160 1
+ 10159 8
= 10161 10162
all 10163
spec 23 10061 1592
spec 10164 10073 10165
spec 10158 117 10166
subst 10092 10094 10067 10155 10167
refl 10088
law 10169
subst 10091 10087 10067 10168 10170
+ 10084 1
+ 5 10156
= 10172 10173
spec 23 1 1592
spec 22 10074 10175
spec 10174 117 10176
subst 10086 10088 10068 10171 10177
= 10041 8998
= 10040 1
+ 10060 383
+ 51 10181
* 13 10182
+ 5 17
+ 10077 254
+ 51 10185
* 10184 10186
= 10187 1
+ 10061 4001
+ 1 10189
+ 10190 10072
+ 10078 976
+ 5 10192
+ 10193 10081
= 10194 1
+ 10189 10072
+ 1 10196
+ 10192 10081
+ 5 10198
= 10199 8
+ 10192 1
+ 10078 3977
= 10201 10202
spec 10164 4001 10165
spec 10203 10072 10204
refl 10197
law 10206
subst 10200 10196 10074 10205 10207
+ 10193 1
+ 5 10201
= 10209 10210
spec 22 10189 10175
spec 10211 10072 10212
subst 10195 10197 10075 10208 10213
* 1 10182
* 5 10182
+ 10215 10216
* 5 10186
* 17 10186
+ 10218 10219
= 10220 1
+ 10190 10216
+ 10193 10219
= 10223 10209
= 10219 1
* 5 51
* 5 10181
+ 10226 10227
* 17 51
* 17 10185
+ 10229 10230
= 10231 1
+ 5 10227
+ 17 10230
= 10234 25
+ 10077 1
* 17 10236
+ 10079 70
= 10237 10238
* 117 8
+ 153 429
= 10240 10241
all 10242
spec 74 5 1592
spec 10243 10060 10244
spec 10239 383 10245
refl 10233
law 10247
subst 10235 10227 10071 10246 10248
+ 1 10230
= 10231 10250
refl 10228
law 10252
subst 10251 10226 5 5018 10253
subst 10232 10233 10072 10249 10254
* 17 227
+ 10229 70
= 10256 10257
spec 10243 51 10244
spec 10258 10181 10259
subst 10225 10228 10072 10255 10260
refl 10222
law 10262
subst 10224 10216 10072 10261 10263
+ 1 10219
= 10220 10265
= 10218 1
* 1 10181
+ 52 10268
* 5 10185
+ 10226 10270
= 10271 1
+ 1 10268
+ 5 10270
= 10274 8
* 5 10236
+ 10078 59
= 10276 10277
spec 74 1 1592
spec 73 10060 10279
spec 10278 383 10280
refl 10273
law 10282
subst 10275 10268 10189 10281 10283
+ 1 10270
= 10271 10285
spec 53 1 1592
refl 10269
law 10288
subst 10286 52 1 10287 10289
subst 10272 10273 10190 10284 10290
* 5 227
+ 10226 59
= 10292 10293
spec 73 51 10279
spec 10294 10181 10295
subst 10267 10269 10190 10291 10296
refl 10217
law 10298
subst 10266 10215 10190 10297 10299
subst 10221 10222 10191 10264 10300
* 10184 1
+ 59 70
= 10302 10303
spec 80 1 1592
spec 79 5 10305
spec 10304 10182 10306
subst 10188 10217 10191 10301 10307
subst 10188 10191 10075 10214 10308
* 13 8258
* 10184 8285
= 10311 10302
= 8285 1
+ 10181 51
+ 10185 51
= 10315 1
+ 51 383
+ 10060 10317
+ 10077 227
+ 51 10236
= 10319 10320
+ 10115 8
+ 10115 1
+ 5 10323
= 10322 10324
all 10325
spec 34 10060 1592
spec 10326 51 10327
spec 10321 383 10328
+ 10060 5348
+ 254 51
+ 10077 10331
= 10332 10236
+ 1 254
= 1633 10334
spec 15 383 1592
spec 10335 51 10336
refl 10330
law 10338
subst 10333 5348 10317 10337 10339
+ 10185 1
+ 10077 1633
= 10341 10342
+ 10115 5
+ 10344 1
= 10345 10322
all 10346
spec 23 10060 1592
spec 10347 383 10348
spec 10343 51 10349
subst 10316 10330 10318 10340 10350
subst 10316 10318 10182 10329 10351
s 10181
= 1 10315
+ 10181 0
s 10355
+ 10185 0
s 10357
= 10358 198
add0 10181
law 10360
refl 10356
law 10362
subst 10359 10355 10181 10361 10363
addS 10181 0
law 10365
subst 10316 10356 10353 10364 10366
refl 10314
law 10368
subst 10354 10314 10353 10367 10369
= 8285 198
= 8284 1
* 5334 383
* 10317 254
= 10374 1
+ 383 10060
spec 10335 10060 10336
+ 9706 10060
* 51 254
+ 10379 10077
+ 1 10077
= 10380 10381
spec 56 383 1592
refl 10378
law 10384
subst 10382 9706 383 10383 10385
* 10317 1
+ 55 1498
= 10387 10388
+ 51 5
* 10390 1
+ 55 59
= 10391 10392
all 10393
spec 80 51 1592
spec 10394 132 10395
spec 10389 383 10396
subst 10375 10378 10376 10386 10397
subst 10375 10376 10181 10377 10398
= 8284 5077
= 724 1
= 1 5348
= 5348 1
+ 132 0
s 10404
= 4929 198
add0 132
law 10407
refl 10405
law 10409
subst 10406 10404 132 10408 10410
addS 132 0
law 10412
subst 10403 10405 300 10411 10413
refl 5346
law 10415
subst 10402 5346 300 10414 10416
subst 10401 5346 5334 5351 10417
refl 8257
law 10419
subst 10400 300 5334 10418 10420
subst 10372 10373 10181 10399 10421
refl 8258
law 10423
subst 10371 8257 10181 10422 10424
subst 10313 10353 10314 10370 10425
subst 10313 10314 10182 10352 10426
refl 10310
law 10428
subst 10312 8258 10182 10427 10429
= 10040 8290
spec 9550 1 9551
refl 10036
law 10433
subst 10431 8 13 10432 10434
subst 10180 10310 10183 10430 10435
subst 10180 10183 10075 10309 10436
refl 10037
law 10438
subst 10179 10036 10075 10437 10439
subst 10070 10076 10068 10178 10440
subst 10069 10037 10068 10441 10439
+ 10065 10190
+ 2352 132
+ 10079 10444
+ 17 10445
+ 10446 10193
= 10447 1
+ 4001 10064
+ 10061 10449
+ 1 10450
+ 5 10451
+ 976 10445
+ 10078 10453
+ 5 10454
+ 17 10455
= 10456 1
+ 5 10450
+ 1 10458
+ 17 10454
+ 5 10460
= 10461 8
= 10460 1
+ 5 10449
+ 10061 10464
+ 17 10453
+ 10078 10466
= 10467 10097
+ 17 3977
+ 976 25
= 10469 10470
+ 5 118
= 10131 10472
all 10473
spec 34 5 1592
spec 10474 4001 10475
spec 10471 10064 10476
refl 10465
law 10478
subst 10468 10464 10066 10477 10479
+ 17 10097
+ 10078 25
= 10481 10482
spec 10474 10061 10475
spec 10483 10449 10484
subst 10463 10465 10067 10480 10485
refl 10459
law 10487
subst 10462 10458 10067 10486 10488
spec 10474 1 10475
spec 32 10450 10490
subst 10457 10459 10068 10489 10491
+ 10064 10190
+ 5 10493
+ 10445 10193
+ 17 10495
= 10496 25
= 10495 1
+ 4001 10063
+ 10061 10499
+ 1 10500
+ 10062 10501
+ 976 10444
+ 10078 10503
+ 5 10504
+ 10079 10505
= 10506 1
+ 10062 10500
+ 1 10508
+ 10079 10504
+ 5 10510
= 10511 8
= 10510 1
+ 10062 10499
+ 10061 10514
+ 10079 10503
+ 10078 10516
= 10517 10097
+ 10079 3977
+ 10079 1
+ 976 10520
= 10519 10521
+ 10116 1
+ 5 10523
= 10119 10524
all 10525
spec 34 10062 1592
spec 10526 4001 10527
spec 10522 10063 10528
refl 10515
law 10530
subst 10518 10514 10449 10529 10531
+ 10079 10097
+ 10078 10520
= 10533 10534
spec 10526 10061 10527
spec 10535 10499 10536
subst 10513 10515 10450 10532 10537
refl 10509
law 10539
subst 10512 10508 10450 10538 10540
+ 10079 8
+ 5 10520
= 10542 10543
spec 10526 1 10527
spec 10544 10500 10545
subst 10507 10509 10451 10541 10546
+ 10063 10190
+ 10062 10548
+ 10444 10193
+ 10079 10550
= 10551 10520
= 10550 1
+ 4001 117
+ 10061 10554
+ 1 10555
+ 384 10556
+ 976 132
+ 10078 10558
+ 5 10559
+ 2352 10560
= 10561 1
+ 384 10555
+ 1 10563
+ 2352 10559
+ 5 10565
= 10566 8
= 10565 1
+ 384 10554
+ 10061 10569
+ 2352 10558
+ 10078 10571
= 10572 10097
+ 2352 3977
+ 976 10112
= 10574 10575
+ 6486 8
+ 6486 1
+ 5 10578
= 10577 10579
all 10580
spec 34 384 1592
spec 10581 4001 10582
spec 10576 117 10583
refl 10570
law 10585
subst 10573 10569 10499 10584 10586
+ 2352 10097
+ 10078 10112
= 10588 10589
spec 10581 10061 10582
spec 10590 10554 10591
subst 10568 10570 10500 10587 10592
refl 10564
law 10594
subst 10567 10563 10500 10593 10595
+ 2352 8
+ 5 10112
= 10597 10598
spec 10581 1 10582
spec 10599 10555 10600
subst 10562 10564 10501 10596 10601
+ 117 10190
+ 384 10603
+ 132 10193
+ 2352 10605
= 10606 10112
= 10605 1
+ 117 10189
+ 1 10609
+ 132 10192
+ 5 10611
= 10612 8
= 10611 1
+ 117 4001
+ 10061 10615
+ 132 976
+ 10078 10617
= 10618 10097
= 133 8998
spec 15 117 1592
spec 10620 4001 10621
refl 10616
law 10623
subst 10619 10615 10554 10622 10624
+ 132 10097
+ 10078 133
= 10626 10627
+ 383 8
+ 5 1278
= 10629 10630
all 10631
spec 34 117 1592
spec 10632 10061 10633
spec 10628 4001 10634
subst 10614 10616 10555 10625 10635
refl 10610
law 10637
subst 10613 10609 10555 10636 10638
spec 10632 1 10633
spec 5341 10189 10640
subst 10608 10610 10556 10639 10641
refl 10604
law 10643
subst 10607 10603 10556 10642 10644
+ 10444 1
+ 2352 133
= 10646 10647
+ 6486 5
+ 10649 1
= 10650 10577
all 10651
spec 23 384 1592
spec 10652 117 10653
spec 10648 10190 10654
subst 10553 10604 10557 10645 10655
subst 10553 10557 10501 10602 10656
refl 10549
law 10658
subst 10552 10548 10501 10657 10659
+ 10445 1
+ 10079 10646
= 10661 10662
spec 10121 10063 10122
spec 10663 10190 10664
subst 10498 10549 10502 10660 10665
subst 10498 10502 10451 10547 10666
refl 10494
law 10668
subst 10497 10493 10451 10667 10669
+ 10446 1
+ 17 10661
= 10671 10672
spec 10133 10064 10134
spec 10673 10190 10674
subst 10448 10494 10452 10670 10675
subst 10448 10452 10068 10492 10676
+ 10065 8824
+ 10446 10052
= 10679 10671
= 10052 1
* 10182 1
* 10186 5
= 10683 1
* 10181 1
+ 55 10685
* 10185 5
+ 239 10687
= 10688 1
+ 1 10685
+ 5 10687
= 10691 8
= 10687 1
* 10060 1
+ 10694 1498
* 10077 5
* 254 5
+ 10696 10697
= 10698 1
+ 10061 1498
+ 10078 10697
= 10701 10097
= 3015 5077
spec 66 383 1592
spec 10703 1 10704
refl 10700
law 10706
subst 10702 1498 4001 10705 10707
+ 1 10697
= 10698 10709
= 10696 1
* 132 4001
* 383 976
= 10713 1
* 4424 383
* 384 1
* 5 1498
= 10716 10717
spec 85 132 5207
spec 10718 383 10719
* 1553 383
* 5221 254
= 10722 5077
= 1498 4001
spec 66 132 1592
spec 10724 1 10725
refl 10721
law 10727
subst 10723 1553 4424 10726 10728
= 1 10722
* 10697 1
* 254 59
= 10731 10732
all 10733
spec 86 132 1592
spec 10734 1 10735
spec 5224 383 10736
subst 10730 10721 10712 10737 10728
subst 10714 10721 10715 10729 10738
subst 10714 10715 10061 10720 10739
* 132 1498
* 383 10697
= 10742 1498
refl 10741
law 10744
subst 10743 1498 4001 10705 10745
* 10077 1
* 383 3015
= 10747 10748
spec 10734 383 10735
spec 10749 1 10750
subst 10711 10741 10712 10746 10751
subst 10711 10712 10061 10740 10752
refl 10695
law 10754
subst 10710 10694 10061 10753 10755
subst 10699 10700 10189 10708 10756
* 10185 1
+ 10747 3015
= 10758 10759
* 10344 1
* 10115 1
+ 10762 59
= 10761 10763
all 10764
spec 80 10060 1592
spec 10765 383 10766
spec 10760 1 10767
subst 10693 10695 10189 10757 10768
refl 10690
law 10770
subst 10692 10685 10189 10769 10771
+ 1 10687
= 10688 10773
spec 56 1 1592
refl 10686
law 10776
subst 10774 55 1 10775 10777
subst 10689 10690 10190 10772 10778
* 10186 1
+ 55 10758
= 10780 10781
spec 10394 10181 10395
spec 10782 1 10783
subst 10684 10686 10190 10779 10784
= 10052 64
subst 10786 8258 10182 10427 10055
subst 10681 10682 10190 10785 10787
refl 10678
law 10789
subst 10680 8824 10190 10788 10790
+ 1 10052
= 10058 10792
= 10049 1
= 10049 8998
= 10048 1
= 10048 70
refl 10043
law 10798
subst 10797 8258 10182 10427 10799
subst 10796 10216 10072 10261 10800
refl 10044
law 10802
subst 10795 10043 10072 10801 10803
subst 10794 10100 10065 10137 10804
+ 10044 8824
refl 10806
law 10807
subst 10793 10044 10065 10805 10808
subst 10059 10678 10443 10791 10809
subst 10059 10443 10068 10677 10810
subst 10059 10068 10037 10442 10811
subst 10051 8824 17 10057 10812
subst 10042 10044 254 10047 10813
mp 10038 10039 10814
intro 10815
mp 10035 1592 10816
intro 10817
gen 10818
mp 10029 1592 10819
intro 10820
dne 10821
mp 10026 1592 10822
intro 10823
gen 10824
mp 628 10021 10825
intro 10826
dne 10827
mp 642 10015 10828
intro 10829
intro 10830
intro 10831
gen 10832
gen 10833
gen 10834
gen 10835
gen 10836
mp 652 10008 10837
intro 10838
+ 4925 17
* 302 10840
+ 117 10841
= 10842 1
* 1 1398
* 17 117
* 1 10845
* 117 117
* 17 10847
* 1 10848
+ 17 10845
+ 5 10850
+ 10849 10851
+ 10846 10852
+ 10844 10853
+ 64 10854
* 5 10840
+ 10856 117
* 10857 300
+ 10858 17
= 1 10859
= 10859 1
+ 10849 10850
+ 10846 10862
+ 10844 10863
+ 64 10864
+ 10865 5
* 5 6625
* 117 132
* 5 10868
* 132 132
* 117 10870
* 5 10871
+ 117 10868
+ 10872 10873
+ 10869 10874
+ 10867 10875
+ 3174 10876
+ 10877 17
= 10878 1
+ 10864 5
+ 64 10880
+ 10876 17
+ 3174 10882
+ 3174 1
= 10883 10884
= 10882 1
+ 10863 5
+ 10844 10887
+ 10875 17
+ 10867 10889
+ 10867 1
= 10890 10891
= 10889 1
+ 10862 5
+ 10846 10894
+ 10874 17
+ 10869 10896
+ 10869 1
= 10897 10898
= 10896 1
+ 10850 5
+ 10849 10901
+ 10873 17
+ 10872 10903
+ 10872 1
= 10904 10905
= 10903 1
+ 5 10845
+ 17 10908
+ 117 25
+ 17 118
= 10910 10911
spec 5342 5 5343
spec 10912 10845 10913
+ 10845 5
+ 17 10915
+ 10868 17
+ 117 10917
= 10918 118
+ 10868 1
+ 1 10868
= 10920 10921
spec 15 10845 1592
spec 10922 5 10923
refl 10916
law 10925
subst 10919 10915 10908 10924 10926
+ 10873 1
+ 117 10920
= 10928 10929
spec 5361 10845 5362
spec 10930 5 10931
subst 10907 10916 10909 10927 10932
subst 10907 10909 10851 10914 10933
refl 10902
law 10935
subst 10906 10901 10851 10934 10936
+ 10874 1
+ 10872 10928
= 10938 10939
* 383 383
* 132 10941
* 17 10942
+ 10943 5
+ 10944 1
+ 10943 8
= 10945 10946
all 10947
spec 23 10849 1592
spec 10948 10850 10949
spec 10940 5 10950
subst 10900 10902 10852 10937 10951
refl 10895
law 10953
subst 10899 10894 10852 10952 10954
+ 10875 1
+ 10869 10938
= 10956 10957
* 17 10060
+ 10959 5
+ 10960 1
+ 10959 8
= 10961 10962
all 10963
spec 23 10846 1592
spec 10964 10862 10965
spec 10958 5 10966
subst 10893 10895 10853 10955 10967
refl 10888
law 10969
subst 10892 10887 10853 10968 10970
+ 10876 1
+ 10867 10956
= 10972 10973
* 17 936
+ 10975 5
+ 10976 1
+ 10975 8
= 10977 10978
all 10979
spec 23 10844 1592
spec 10980 10863 10981
spec 10974 5 10982
subst 10886 10888 10854 10971 10983
refl 10881
law 10985
subst 10885 10880 10854 10984 10986
+ 10877 1
+ 3174 10972
= 10988 10989
+ 10915 1
+ 10845 8
= 10991 10992
all 10993
spec 23 64 1592
spec 10994 10864 10995
spec 10990 5 10996
subst 10879 10881 10855 10987 10997
= 10859 42
= 10858 1
+ 10846 17
+ 64 11001
* 11002 5278
+ 10869 117
+ 3174 11004
* 11005 5334
= 11006 1
+ 64 10844
+ 11008 10863
+ 3174 10867
+ 11010 1
+ 3174 10891
= 11011 11012
spec 10994 10844 10995
spec 11013 10863 11014
* 64 5278
* 11001 5278
+ 11016 11017
* 3174 5334
* 11004 5334
+ 11019 11020
= 11021 1
+ 11008 11017
+ 11010 11020
= 11024 11011
= 11020 1
+ 10846 10849
+ 11027 10850
+ 10869 10872
+ 11029 1
+ 10869 10905
= 11030 11031
spec 10964 10849 10965
spec 11032 10850 11033
* 10846 5278
* 17 5278
+ 11035 11036
* 10869 5334
* 117 5334
+ 11038 11039
= 11040 1
+ 11027 11036
+ 11029 11039
= 11043 11030
= 11039 1
+ 10229 10845
* 117 51
+ 11047 10868
= 11048 10921
spec 53 17 1592
refl 11046
law 11051
subst 11049 10229 17 11050 11052
* 117 227
+ 11047 429
= 11054 11055
* 132 8
+ 4579 1553
= 11057 11058
all 11059
spec 74 17 1592
spec 11060 51 11061
spec 11056 117 11062
subst 11045 11046 10850 11053 11063
refl 11042
law 11065
subst 11044 11036 10850 11064 11066
+ 1 11039
= 11040 11068
= 11038 1
* 10846 51
* 10846 117
+ 11071 11072
* 10869 51
* 10869 132
+ 11074 11075
= 11076 1
+ 10846 11072
+ 10869 11075
= 11079 10898
= 11075 1
* 10845 117
* 1 11082
* 10868 132
* 5 11084
= 11085 59
* 10868 1
* 117 1553
= 11087 11088
all 5220
spec 86 17 1592
spec 11090 117 11091
spec 11089 117 11092
refl 11083
law 11094
subst 11086 11082 10848 11093 11095
* 10869 1
* 5 11087
= 11097 11098
spec 85 10845 5207
spec 11099 117 11100
subst 11081 11083 10849 11096 11101
refl 11078
law 11103
subst 11080 11072 10849 11102 11104
+ 1 11075
= 11076 11106
spec 53 10846 1592
refl 11073
law 11109
subst 11107 11071 10846 11108 11110
subst 11077 11078 11027 11105 11111
* 10869 227
+ 11074 11097
= 11113 11114
* 10959 8
* 10959 5
* 10959 1
+ 11117 11118
= 11116 11119
all 11120
spec 74 10846 1592
spec 11121 51 11122
spec 11115 117 11123
subst 11070 11073 11027 11112 11124
refl 11037
law 11126
subst 11069 11035 11027 11125 11127
subst 11041 11042 11028 11067 11128
* 11004 1
+ 11097 429
= 11130 11131
* 10960 1
+ 11118 59
= 11133 11134
all 11135
spec 80 10846 1592
spec 11136 17 11137
spec 11132 5278 11138
subst 11026 11037 11028 11129 11139
subst 11026 11028 10863 11034 11140
refl 11023
law 11142
subst 11025 11017 10863 11141 11143
+ 1 11020
= 11021 11145
= 11019 1
* 64 51
* 64 117
+ 11148 11149
* 3174 51
* 3174 132
+ 11151 11152
= 11153 1
+ 64 11149
+ 3174 11152
= 11156 10884
* 3174 1
* 5 70
= 11158 11159
spec 85 5 5207
spec 11160 117 11161
refl 11155
law 11163
subst 11157 11149 10844 11162 11164
+ 1 11152
= 11153 11166
spec 53 64 1592
refl 11150
law 11169
subst 11167 11148 64 11168 11170
subst 11154 11155 11008 11165 11171
* 3174 227
+ 11151 11158
= 11173 11174
* 10845 8
* 10845 5
* 10845 1
+ 11177 11178
= 11176 11179
all 11180
spec 74 64 1592
spec 11181 51 11182
spec 11175 117 11183
subst 11147 11150 11008 11172 11184
refl 11018
law 11186
subst 11146 11016 11008 11185 11187
subst 11022 11023 11009 11144 11188
* 11005 1
+ 11158 11130
= 11190 11191
* 10915 1
+ 11178 59
= 11193 11194
all 11195
spec 80 64 1592
spec 11196 11001 11197
spec 11192 5278 11198
subst 11007 11018 11009 11189 11199
subst 11007 11009 10865 11015 11200
* 11002 298
* 11005 300
= 11203 11190
= 300 1
spec 10620 51 10621
= 1 5346
= 5346 1
= 10405 198
add0 117
law 11210
refl 5313
law 11212
subst 11209 5051 117 11211 11213
addS 117 0
law 11215
subst 11208 5313 298 11214 11216
refl 5309
law 11218
subst 11207 5309 298 11217 11219
subst 11205 5309 5278 11206 11220
refl 11202
law 11222
subst 11204 298 5278 11221 11223
* 1 300
= 10858 11225
= 10857 1
+ 64 10846
+ 11228 17
+ 3174 10869
+ 11230 1
+ 3174 10898
= 11231 11232
spec 10994 10846 10995
spec 11233 17 11234
= 10857 5305
= 10856 1
* 1 10908
* 5 25
+ 3174 59
= 11239 11240
spec 73 5 10279
spec 11241 10845 11242
= 10856 59
= 10840 1
= 10840 42
spec 5211 17 5212
refl 608
law 11248
subst 11246 512 10845 11247 11249
subst 11245 10915 10908 10924 11250
refl 611
law 11252
subst 11244 608 10908 11251 11253
subst 11237 11238 11228 11243 11254
refl 612
law 11256
subst 11236 611 11228 11255 11257
subst 11227 11229 11002 11235 11258
refl 613
law 11260
subst 11226 612 11002 11259 11261
subst 11000 11202 11003 11224 11262
subst 11000 11003 10865 11201 11263
refl 614
law 11265
subst 10999 613 10865 11264 11266
subst 10861 10866 10855 10998 11267
subst 10860 614 10855 11268 11266
+ 10849 10908
+ 10846 11270
+ 10844 11271
+ 64 11272
+ 17 11273
+ 17 10868
+ 10872 11275
+ 10869 11276
+ 10867 11277
+ 3174 11278
+ 117 11279
= 11280 1
+ 17 11272
+ 64 11282
+ 117 11278
+ 3174 11284
= 11285 10884
= 11284 1
+ 17 11271
+ 10844 11288
+ 117 11277
+ 10867 11290
= 11291 10891
= 11290 1
+ 17 11270
+ 10846 11294
+ 117 11276
+ 10869 11296
= 11297 10898
= 11296 1
+ 10849 10909
+ 117 11275
+ 10872 11301
= 11302 10905
refl 11300
law 11304
subst 11303 10909 10851 10914 11305
+ 117 10905
+ 10872 118
= 11307 11308
spec 5342 10849 5343
spec 11309 10908 11310
subst 11299 11300 10852 11306 11311
refl 11295
law 11313
subst 11298 11294 10852 11312 11314
+ 117 10898
+ 10869 118
= 11316 11317
spec 5342 10846 5343
spec 11318 11270 11319
subst 11293 11295 10853 11315 11320
refl 11289
law 11322
subst 11292 11288 10853 11321 11323
+ 117 10891
+ 10867 118
= 11325 11326
spec 5342 10844 5343
spec 11327 11271 11328
subst 11287 11289 10854 11324 11329
refl 11283
law 11331
subst 11286 11282 10854 11330 11332
+ 117 10884
+ 3174 118
= 11334 11335
spec 5342 64 5343
spec 11336 11272 11337
subst 11281 11283 10855 11333 11338
= 10842 118
= 10841 1
+ 1 1081
+ 51 11342
* 11343 10908
+ 5 332
+ 51 11345
* 11346 11275
= 11347 1
+ 10844 11027
+ 64 11349
+ 10908 11350
+ 10867 11029
+ 3174 11352
+ 11275 11353
= 11354 1
+ 10849 10845
+ 10846 11356
+ 10844 11357
+ 64 11358
+ 5 11359
+ 10872 10868
+ 10869 11361
+ 10867 11362
+ 3174 11363
+ 17 11364
= 11365 1
+ 5 11358
+ 64 11367
+ 17 11363
+ 3174 11369
= 11370 10884
= 11369 1
+ 5 11357
+ 10844 11373
+ 17 11362
+ 10867 11375
= 11376 10891
= 11375 1
+ 5 11356
+ 10846 11379
+ 17 11361
+ 10869 11381
= 11382 10898
+ 17 10905
+ 10872 25
= 11384 11385
spec 10474 10849 10475
spec 11386 10845 11387
refl 11380
law 11389
subst 11383 11379 11270 11388 11390
+ 17 10898
+ 10869 25
= 11392 11393
spec 10474 10846 10475
spec 11394 11356 11395
subst 11378 11380 11271 11391 11396
refl 11374
law 11398
subst 11377 11373 11271 11397 11399
+ 17 10891
+ 10867 25
= 11401 11402
spec 10474 10844 10475
spec 11403 11357 11404
subst 11372 11374 11272 11400 11405
refl 11368
law 11407
subst 11371 11367 11272 11406 11408
+ 17 10884
+ 3174 25
= 11410 11411
spec 10474 64 10475
spec 11412 11358 11413
subst 11366 11368 11273 11409 11414
+ 10845 11350
+ 5 11416
+ 10868 11353
+ 17 11418
= 11419 25
= 11418 1
+ 10845 11349
+ 64 11422
+ 10868 11352
+ 3174 11424
= 11425 10884
= 11424 1
+ 10845 11027
+ 10844 11428
+ 10868 11029
+ 10867 11430
= 11431 10891
= 11430 1
+ 10845 10849
+ 10846 11434
+ 10868 10872
+ 10869 11436
= 11437 10898
spec 10922 10849 10923
refl 11435
law 11440
subst 11438 11434 11356 11439 11441
+ 10868 10898
+ 10869 10920
= 11443 11444
+ 10060 8
+ 10060 1
+ 5 11447
= 11446 11448
all 11449
spec 34 10845 1592
spec 11450 10846 11451
spec 11445 10849 11452
subst 11433 11435 11357 11442 11453
refl 11429
law 11455
subst 11432 11428 11357 11454 11456
+ 10868 10891
+ 10867 10920
= 11458 11459
spec 11450 10844 11451
spec 11460 11027 11461
subst 11427 11429 11358 11457 11462
refl 11423
law 11464
subst 11426 11422 11358 11463 11465
+ 10868 10884
+ 3174 10920
= 11467 11468
spec 11450 64 11451
spec 11469 11349 11470
subst 11421 11423 11359 11466 11471
refl 11417
law 11473
subst 11420 11416 11359 11472 11474
+ 11275 1
+ 17 10920
= 11476 11477
spec 10133 10845 10134
spec 11478 11350 11479
subst 11355 11417 11360 11475 11480
subst 11355 11360 11273 11415 11481
* 51 10908
* 11342 10908
+ 11483 11484
* 51 11275
* 11345 11275
+ 11486 11487
= 11488 1
+ 10908 11484
+ 11275 11487
= 11491 11476
= 11487 1
+ 10844 10849
+ 11228 11494
+ 10867 10872
+ 11230 11496
= 11497 1
+ 10846 11494
+ 64 11499
+ 10869 11496
+ 3174 11501
= 11502 10884
+ 10869 10891
+ 10867 10898
= 11504 11505
+ 10959 1
+ 5 11507
= 10962 11508
all 11509
spec 34 10846 1592
spec 11510 10844 11511
spec 11506 10849 11512
refl 11500
law 11514
subst 11503 11499 11349 11513 11515
spec 11233 11494 11234
subst 11498 11500 11350 11516 11517
* 1081 10908
+ 11238 11519
* 5 11275
* 332 11275
+ 11521 11522
= 11523 1
+ 11228 11519
+ 11230 11522
= 11526 11231
= 11522 1
* 1081 5
* 1081 10845
+ 11529 11530
* 332 17
* 332 10868
+ 11532 11533
= 11534 1
+ 10844 11530
+ 10867 11533
= 11537 10891
= 11533 1
* 117 10845
* 1 11540
* 132 10868
* 5 11542
= 11543 59
= 11542 1
* 512 117
* 4925 132
= 11547 4424
refl 11546
law 11549
subst 11548 512 10845 11247 11550
= 1 11547
* 4925 1
* 132 429
= 11553 11554
spec 5225 17 5226
spec 11555 117 11556
subst 11552 11546 11540 11557 11550
subst 11545 11546 11082 11551 11558
subst 11545 11082 10848 11093 11559
refl 11541
law 11561
subst 11544 11540 10848 11560 11562
spec 5206 10845 5208
subst 11539 11541 10849 11563 11564
refl 11536
law 11566
subst 11538 11530 10849 11565 11567
+ 1 11533
= 11534 11569
= 11532 1
* 1 153
* 5 151
= 11573 59
spec 5211 5 5212
refl 11572
law 11576
subst 11574 153 1398 11575 11577
spec 5206 5 5208
subst 11571 11572 10844 11578 11579
refl 11531
law 11581
subst 11570 11529 10844 11580 11582
subst 11535 11536 11494 11568 11583
* 332 25
+ 11532 5204
= 11585 11586
* 17 383
* 11588 8
* 11588 5
* 11588 1
+ 11590 11591
= 11589 11592
all 11593
spec 74 1081 1592
spec 11594 5 11595
spec 11587 10845 11596
subst 11528 11531 11494 11584 11597
refl 11525
law 11599
subst 11527 11519 11494 11598 11600
+ 1 11522
= 11523 11602
refl 11520
law 11604
subst 11603 11238 11228 11243 11605
subst 11524 11525 11495 11601 11606
* 11345 1
+ 59 5204
= 11608 11609
spec 79 1081 10305
spec 11610 10908 11611
subst 11493 11520 11495 11607 11612
subst 11493 11495 11350 11518 11613
refl 11490
law 11615
subst 11492 11484 11350 11614 11616
+ 1 11487
= 11488 11618
= 11486 1
* 51 10845
+ 239 11621
* 51 10868
+ 5939 11623
= 11624 1
+ 5 11621
+ 17 11623
= 11627 25
spec 56 10845 1592
refl 11626
law 11630
subst 11628 11621 10845 11629 11631
+ 1 11623
= 11624 11633
spec 56 5 1592
refl 11622
law 11636
subst 11634 239 5 11635 11637
subst 11625 11626 10908 11632 11638
* 51 25
+ 5939 55
= 11640 11641
* 51 8
+ 239 55
= 11643 11644
all 11645
spec 74 51 1592
spec 11646 5 11647
spec 11642 10845 11648
subst 11620 11622 10908 11639 11649
refl 11485
law 11651
subst 11619 11483 10908 11650 11652
subst 11489 11490 11351 11617 11653
* 11346 1
+ 55 11608
= 11655 11656
spec 10394 11342 10395
spec 11657 10908 11658
subst 11348 11485 11351 11654 11659
subst 11348 11351 11273 11482 11660
* 11343 608
* 11346 10840
= 11663 11655
refl 11662
law 11665
subst 11664 608 10908 11251 11666
* 1 10840
= 10841 11668
= 302 1
+ 11342 51
+ 11345 51
= 11672 1
+ 51 1081
+ 1 11674
+ 5 227
+ 51 8
= 11676 11677
spec 34 1 1592
spec 33 51 11679
spec 11678 1081 11680
+ 1081 51
+ 1 11682
+ 332 51
+ 5 11684
= 11685 8
+ 332 1
+ 1 332
= 11687 11688
spec 15 1081 1592
spec 11689 51 11690
refl 11683
law 11692
subst 11686 11682 11674 11691 11693
+ 11345 1
+ 5 11687
= 11695 11696
spec 22 1081 10175
spec 11697 51 11698
subst 11673 11683 11675 11694 11699
subst 11673 11675 11343 11681 11700
s 11342
= 1 11672
+ 11342 0
s 11704
+ 11345 0
s 11706
= 11707 198
add0 11342
law 11709
refl 11705
law 11711
subst 11708 11704 11342 11710 11712
addS 11342 0
law 11714
subst 11673 11705 11702 11713 11715
refl 11671
law 11717
subst 11703 11671 11702 11716 11718
= 302 198
= 301 1
* 5278 1
* 5334 5
= 11723 1
+ 55 429
+ 239 4579
= 11726 1
+ 1 429
+ 5 4579
= 11729 8
refl 11728
law 11731
subst 11730 429 1081 5213 11732
+ 1 4579
= 11726 11734
refl 11725
law 11736
subst 11735 55 1 10775 11737
subst 11727 11728 11342 11733 11738
* 5334 1
+ 55 1553
= 11740 11741
spec 10394 117 10395
spec 11742 1 11743
subst 11724 11725 11342 11739 11744
= 301 64
refl 467
law 11747
subst 11746 298 5278 11221 11748
subst 11721 11722 11342 11745 11749
refl 607
law 11751
subst 11720 467 11342 11750 11752
subst 11670 11702 11671 11719 11753
subst 11670 11671 11343 11701 11754
refl 609
law 11756
subst 11669 607 11343 11755 11757
subst 11341 11662 11344 11667 11758
subst 11341 11344 11273 11661 11759
refl 610
law 11761
subst 11340 609 11273 11760 11762
subst 10843 11274 10855 11339 11763
subst 10843 10855 614 11269 11764
gen 11765
gen 11766
gen 11767
gen 11768
mp 619 10839 11769
intro 11770
imp 586 9581
all 11772
imp 11773 89
all 11774
imp 11775 89
imp 209 11776
all 11777
spec 11777 1 1592
spec 97 1 1592
mp 97 11779 11780
intro 11781
imp 466 9581
all 11783
imp 11784 89
all 11785
imp 11786 89
imp 542 11787
imp 11777 11788
all 11789
= 7 0
imp 11791 89
all 11792
imp 11793 89
imp 11794 597
all 11795
imp 11796 89
all 11797
imp 11798 89
imp 102 11799
ind 11777
* 6 117
s 11802
* 11803 1
* 260 0
s 11805
= 11804 11806
imp 11807 89
all 11808
imp 11809 89
imp 11794 11810
all 11811
spec 11797 0 1592
spec 186 1 1592
imp 102 191
imp 382 11815
imp 113 3658
imp 1360 11817
all 11818
spec 130 198 1592
spec 11819 0 11820
spec 11816 1 11821
mp 11794 11822 1592
spec 102 1 1592
mp 102 11823 11824
mp 185 11814 11825
intro 11826
dne 11827
intro 11828
gen 11829
mp 11812 11813 11830
intro 11831
intro 11832
mp 11800 11801 11833
spec 8783 5 8784
mp 107 11835 8786
mp 542 11836 1592
mp 209 1592 11837
= 7 300
imp 11839 89
all 11840
imp 11841 89
* 8285 17
s 11843
= 9591 11844
imp 11845 89
all 11846
imp 11847 89
imp 11842 11848
all 11849
imp 11850 89
all 11851
imp 11852 89
* 547 5
= 11854 9803
imp 11855 89
all 11856
imp 11857 89
imp 11858 89
all 11859
= 118 117
imp 11861 89
all 11862
imp 11863 89
* 676 5
= 11865 9814
imp 11866 89
all 11867
imp 11868 89
imp 11869 89
all 11870
imp 11871 89
imp 9572 11872
imp 9742 11873
imp 8283 11874
imp 1264 11875
imp 1677 2150
imp 363 11877
all 11878
* 826 5
s 9839
= 11880 11881
imp 11882 89
all 11883
imp 11884 89
imp 11885 89
all 11886
imp 11887 89
imp 542 11888
imp 2360 11889
imp 11879 11890
imp 1707 11891
all 11892
imp 527 2480
imp 363 11894
all 11895
* 858 5
* 7548 1
s 11898
= 11897 11899
imp 11900 89
all 11901
imp 11902 89
imp 11903 89
all 11904
imp 11905 89
imp 542 11906
imp 538 11907
imp 11896 11908
imp 1846 11909
all 11910
all 11911
spec 563 117 1592
spec 11912 17 11913
spec 11893 17 11914
spec 11876 5 11915
mp 523 11916 1592
mp 534 11917 1592
spec 97 17 1592
mp 11864 11918 11919
mp 880 11920 1592
* 9944 17
s 11922
= 9976 11923
imp 11924 89
all 11925
imp 11926 89
imp 2189 11927
all 11928
imp 11929 89
all 11930
imp 11931 89
= 7 928
imp 11933 89
all 11934
imp 11935 89
* 8534 1
* 8565 17
s 11938
= 11937 11939
imp 11940 89
all 11941
imp 11942 89
imp 11936 11943
all 11944
imp 11945 89
all 11946
imp 11947 89
* 132 11923
+ 11949 17
* 9944 11950
s 11951
= 9976 11952
imp 11953 89
all 11954
imp 11955 89
imp 2189 11956
all 11957
* 17 9803
+ 11959 1
spec 11946 11960 1592
* 858 1
= 11962 5
imp 11963 89
all 11964
imp 11965 89
s 10052
* 9640 11967
* 117 11967
+ 11969 5
* 8285 11970
s 11971
= 1 11952
* 9944 1
s 11974
* 132 11975
+ 11976 1
* 9944 11977
s 11978
* 9946 11975
= 11979 11980
* 8565 1
s 11982
* 5 11983
+ 11984 1
* 8565 11985
s 11986
* 8565 5
s 11988
* 11989 11983
= 11987 11990
all 11991
spec 574 8285 1592
spec 11992 117 11993
spec 11981 5 11994
refl 11972
law 11996
subst 11973 11972 11968 11995 11997
= 1 132
imp 11999 89
* 9946 11923
= 9976 12001
imp 12002 89
all 12003
imp 12004 89
* 8565 383
s 12006
= 11962 12007
imp 12008 89
all 12009
imp 12010 89
* 12007 5
= 11962 12012
imp 12013 89
all 12014
imp 12015 89
imp 12011 12016
= 9896 17
imp 12018 89
all 12019
imp 12020 89
= 9896 69
imp 12022 89
all 12023
imp 12024 89
imp 12021 12025
all 12026
* 198 254
s 12028
spec 440 12029 1592
spec 12027 9640 12030
spec 12017 11967 12031
= 11937 12007
imp 12033 89
all 12034
imp 12035 89
imp 9973 12036
spec 12037 1 1592
spec 214 132 9524
spec 443 1 1592
spec 442 132 12040
mp 2189 12041 1592
mp 1334 12039 12042
mp 12000 12043 1592
mp 3740 12038 12044
mp 9980 12032 12045
mp 12005 1592 12046
intro 12047
* 8565 117
s 12049
* 12007 12050
= 11937 12051
imp 12052 89
all 12053
imp 12054 89
subst 2872 1 132 1592 2944
* 928 274
s 12057
* 12058 1
= 12059 5
imp 12060 89
all 12061
imp 12062 89
* 11967 9640
= 1 12001
* 9946 1
* 1 9946
= 12066 12067
spec 66 9640 1592
spec 12068 11967 12069
refl 11968
law 12071
subst 12065 11968 12064 12070 12072
* 7518 1
= 12074 11923
imp 12075 89
all 12076
imp 12077 89
= 12059 12050
imp 12079 89
all 12080
imp 12081 89
* 12050 5
= 12059 12083
imp 12084 89
all 12085
imp 12086 89
imp 12082 12087
* 1740 863
s 12089
* 12090 1
= 12091 17
imp 12092 89
all 12093
imp 12094 89
= 12091 69
imp 12096 89
all 12097
imp 12098 89
imp 12095 12099
all 12100
spec 440 7489 1592
spec 12101 11967 12102
spec 12088 9640 12103
* 7489 17
= 12105 11967
spec 12076 17 1592
mp 12106 12107 1592
intro 12108
mp 12078 12104 12109
subst 12063 12064 11968 12073 12110
subst 12055 132 1 12056 12111
mp 12005 1592 12112
intro 12113
mp 12000 12048 12114
intro 12115
dne 12116
subst 11966 11968 11972 11998 12117
intro 12118
gen 12119
mp 11958 11961 12120
intro 12121
mp 11948 1592 12122
intro 12123
gen 12124
mp 11857 1592 12125
intro 12126
dne 12127
mp 11932 1592 12128
intro 12129
gen 12130
mp 11860 11921 12131
intro 12132
dne 12133
mp 11853 1592 12134
intro 12135
gen 12136
mp 11775 11838 12137
intro 12138
dne 12139
intro 12140
intro 12141
gen 12142
mp 11790 11834 12143
mp 11778 11782 12144
intro 12145
intro 12146
gen 12147
gen 12148
mp 606 11771 12149
intro 12150
s 153
* 17 12152
+ 12153 5
* 117 12154
s 12155
= 12156 1
* 17 17
* 5 12158
* 1 12159
+ 1489 3174
+ 12160 12161
+ 51 12162
s 512
* 12164 12152
= 1 12165
= 12165 1
+ 51 3174
+ 51 1489
* 12168 12169
+ 51 10845
+ 51 1398
* 12171 12172
= 12173 1
+ 12160 3174
+ 12169 12175
* 5 10848
+ 12177 10845
+ 12172 12178
= 12179 1
+ 1489 12175
+ 51 12181
+ 1398 12178
+ 51 12183
= 12184 227
+ 12177 1
+ 1398 12186
+ 1398 1
+ 12177 12188
= 12187 12189
+ 6625 8
+ 6625 1
+ 5 12192
= 12191 12193
all 12194
spec 34 1489 1592
spec 12195 12160 12196
spec 12190 3174 12197
refl 12182
law 12199
subst 12185 12181 12162 12198 12200
+ 12172 1
+ 51 12188
= 12202 12203
+ 10390 1
= 12205 11677
all 12206
spec 23 51 1592
spec 12207 1489 12208
spec 12204 12175 12209
subst 12180 12182 12163 12201 12210
* 51 12169
* 3174 12169
+ 12212 12213
* 51 12172
* 10845 12172
+ 12215 12216
= 12217 1
+ 12169 12213
+ 12172 12216
= 12220 12202
= 12216 1
+ 3174 12160
+ 10845 1
+ 1 10845
= 12224 12225
spec 15 3174 1592
spec 12226 12160 12227
* 3174 1489
+ 11151 12229
* 10845 51
* 10845 1398
+ 12231 12232
= 12233 1
+ 3174 12229
+ 10845 12232
= 12236 12224
= 12232 1
* 1 12158
* 5 12239
* 5 10847
* 17 12241
= 12242 1
* 64 12158
spec 11160 12158 11161
* 59 12158
* 69 10847
* 1 10847
= 12247 12248
= 70 1489
spec 66 5 1592
spec 12250 1 12251
refl 12246
law 12253
subst 12249 59 64 12252 12254
= 1 12247
* 153 1
* 117 59
= 12257 12258
all 12259
spec 86 5 1592
spec 12260 1 12261
spec 84 12158 12262
subst 12256 12246 12240 12263 12254
subst 12243 12246 12244 12255 12264
subst 12243 12244 12160 12245 12265
* 17 1489
* 5 12267
* 117 1398
* 17 12269
= 12270 70
= 12269 1
* 1489 17
* 1398 1
* 5 429
= 12274 12275
spec 85 17 5207
spec 12276 17 12277
* 70 17
* 153 117
= 12280 1081
= 429 1081
spec 66 17 1592
spec 12282 1 12283
refl 12279
law 12285
subst 12281 70 1489 12284 12286
= 1 12280
spec 11090 1 11091
spec 12259 17 12289
subst 12288 12279 12267 12290 12286
subst 12272 12279 12273 12287 12291
subst 12272 12273 12239 12278 12292
refl 12268
law 12294
subst 12271 12267 12239 12293 12295
* 17 429
= 11178 12297
spec 12260 17 12261
spec 12298 1489 12299
subst 12238 12268 12240 12296 12300
subst 12238 12240 12160 12266 12301
refl 12235
law 12303
subst 12237 12229 12160 12302 12304
+ 1 12232
= 12233 12306
spec 53 3174 1592
refl 12230
law 12309
subst 12307 11151 3174 12308 12310
subst 12234 12235 12223 12305 12311
* 10845 227
+ 12231 11178
= 12313 12314
* 10868 8
* 10868 5
+ 12317 11087
= 12316 12318
all 12319
spec 74 3174 1592
spec 12320 51 12321
spec 12315 1489 12322
subst 12222 12230 12223 12312 12323
subst 12222 12223 12175 12228 12324
refl 12219
law 12326
subst 12221 12213 12175 12325 12327
+ 1 12216
= 12217 12329
= 12215 1
* 51 51
* 51 1489
+ 12332 12333
* 51 1398
+ 12332 12335
= 12336 1
+ 51 12333
+ 51 12335
= 12339 227
spec 56 1489 1592
refl 12338
law 12342
subst 12340 12333 1489 12341 12343
+ 1 12335
= 12336 12345
spec 56 51 1592
refl 12334
law 12348
subst 12346 12332 51 12347 12349
subst 12337 12338 12169 12344 12350
* 51 227
+ 12332 55
= 12352 12353
spec 11646 51 11647
spec 12354 1489 12355
subst 12331 12334 12169 12351 12356
refl 12214
law 12358
subst 12330 12212 12169 12357 12359
subst 12218 12219 12176 12328 12360
* 12171 1
+ 55 11178
= 12362 12363
spec 10394 3174 10395
spec 12364 12169 12365
subst 12174 12214 12176 12361 12366
subst 12174 12176 12163 12211 12367
* 12168 565
* 12171 12152
= 12370 12362
= 12152 1
+ 1489 51
+ 1 1398
= 12188 12374
spec 15 1489 1592
spec 12375 51 12376
s 1489
+ 1398 51
= 1 12379
= 12379 1
+ 1489 0
s 12382
+ 1398 0
s 12384
= 12385 198
add0 1489
law 12387
refl 12383
law 12389
subst 12386 12382 1489 12388 12390
addS 1489 0
law 12392
subst 12381 12383 12378 12391 12393
refl 12373
law 12395
subst 12380 12373 12378 12394 12396
= 12152 198
refl 565
law 12399
subst 12398 70 1489 12284 12400
subst 12372 12378 12373 12397 12401
subst 12372 12373 12169 12377 12402
refl 12369
law 12404
subst 12371 565 12169 12403 12405
* 1 12152
= 12165 12407
= 12164 1
+ 3174 51
spec 12226 51 12227
s 3174
+ 10845 51
= 1 12413
= 12413 1
+ 3174 0
s 12416
+ 10845 0
s 12418
= 12419 198
add0 3174
law 12421
refl 12417
law 12423
subst 12420 12416 3174 12422 12424
addS 3174 0
law 12426
subst 12415 12417 12412 12425 12427
refl 12410
law 12429
subst 12414 12410 12412 12428 12430
= 12164 198
spec 12282 5 12283
refl 570
law 12434
subst 12432 69 3174 12433 12435
subst 12409 12412 12410 12431 12436
subst 12409 12410 12168 12411 12437
refl 571
law 12439
subst 12408 570 12168 12438 12440
subst 12167 12369 12170 12406 12441
subst 12167 12170 12163 12368 12442
subst 12166 571 12163 12443 12440
+ 12162 51
+ 1398 10845
+ 12177 12446
+ 12447 51
= 12448 1
+ 51 12161
+ 12160 12450
+ 12177 227
+ 51 12186
= 12452 12453
* 17 10871
+ 12455 8
+ 12455 1
+ 5 12457
= 12456 12458
all 12459
spec 34 12160 1592
spec 12460 51 12461
spec 12454 12161 12462
+ 12161 51
+ 12160 12464
+ 12446 51
+ 12177 12466
= 12467 12186
= 12466 1
+ 1489 12168
+ 1398 227
= 12471 12203
spec 12195 51 12196
spec 12472 3174 12473
+ 1489 12410
+ 1398 12413
= 12476 12188
refl 12475
law 12478
subst 12477 12410 12168 12411 12479
+ 12446 1
+ 1398 12224
= 12481 12482
+ 6625 5
+ 12484 1
= 12485 12191
all 12486
spec 23 1489 1592
spec 12487 3174 12488
spec 12483 51 12489
subst 12469 12475 12470 12480 12490
subst 12469 12470 12450 12474 12491
refl 12465
law 12493
subst 12468 12464 12450 12492 12494
+ 12447 1
+ 12177 12481
= 12496 12497
+ 12455 5
+ 12499 1
= 12500 12456
all 12501
spec 23 12160 1592
spec 12502 12161 12503
spec 12498 51 12504
subst 12449 12465 12451 12495 12505
subst 12449 12451 12163 12463 12506
s 12162
= 1 12448
+ 12162 0
s 12510
+ 12447 0
s 12512
= 12513 198
add0 12162
law 12515
refl 12511
law 12517
subst 12514 12510 12162 12516 12518
addS 12162 0
law 12520
subst 12449 12511 12508 12519 12521
refl 12445
law 12523
subst 12509 12445 12508 12522 12524
= 12156 198
= 12155 1
* 1 3174
+ 12528 5
+ 1 12529
* 17 12530
* 5 10845
+ 12532 17
+ 5 12533
* 117 12534
= 12535 1
* 17 12529
+ 70 12537
* 117 12533
+ 153 12539
= 12540 1
+ 1489 12537
+ 1398 12539
= 12543 12188
= 12539 1
* 17 12528
+ 12546 69
* 117 12532
+ 12548 512
= 12549 1
+ 12160 69
+ 12177 512
= 12552 12186
refl 12551
law 12554
subst 12553 69 3174 12433 12555
+ 1 512
= 12549 12557
= 12548 1
* 17 3174
* 1 12560
* 5 11540
= 12562 59
= 11540 1
* 3174 17
spec 12298 17 12299
* 69 17
= 11546 1081
refl 12567
law 12569
subst 12568 69 3174 12433 12570
= 1 11546
* 512 1
* 117 70
= 12573 12574
spec 11090 5 11091
spec 12575 17 12576
subst 12572 12567 12560 12577 12570
subst 12564 12567 12565 12571 12578
subst 12564 12565 12159 12566 12579
refl 12561
law 12581
subst 12563 12560 12159 12580 12582
* 1489 3174
spec 12276 3174 12277
* 70 3174
* 153 10845
= 12587 10846
refl 12586
law 12589
subst 12588 70 1489 12284 12590
= 1 12587
spec 12259 3174 12289
subst 12592 12586 12546 12593 12590
subst 12559 12586 12584 12591 12594
subst 12559 12584 12561 12585 12595
subst 12559 12561 12160 12583 12596
refl 12547
law 12598
subst 12558 12546 12160 12597 12599
subst 12550 12551 12175 12556 12600
+ 12532 1
* 117 12602
+ 12548 429
= 12603 12604
spec 11060 12528 11061
spec 12605 5 12606
subst 12545 12547 12175 12601 12607
refl 12542
law 12609
subst 12544 12537 12175 12608 12610
+ 1 12539
= 12540 12612
refl 12538
law 12614
subst 12613 70 1489 12284 12615
subst 12541 12542 12181 12611 12616
spec 11060 1 11061
spec 10242 12529 12618
subst 12536 12538 12181 12617 12619
subst 12536 12181 12162 12198 12620
= 12155 429
= 12154 1
+ 12529 1
+ 12533 5
= 12625 1
+ 12528 13
+ 12532 8
+ 5 12602
= 12628 12629
* 17 10868
+ 12631 8
+ 12631 1
+ 5 12633
= 12632 12634
all 12635
spec 34 12528 1592
spec 12636 1 12637
spec 12630 5 12638
+ 12528 8
+ 12532 18
= 12641 12602
refl 12640
law 12643
subst 12642 8 13 10432 12644
+ 12533 1
+ 12532 25
= 12646 12647
+ 12631 5
+ 12649 1
= 12650 12632
all 12651
spec 23 12528 1592
spec 12652 5 12653
spec 12648 1 12654
subst 12626 12640 12627 12645 12655
subst 12626 12627 12530 12639 12656
= 12154 13
= 12153 1
* 5 12169
* 17 12172
= 12661 1
+ 5 12528
spec 9550 12528 9551
* 5 1489
+ 10226 12665
* 17 1398
+ 10229 12667
= 12668 1
+ 5 12665
+ 17 12667
= 12671 25
= 12667 1
* 64 17
spec 11160 17 11161
* 59 17
* 69 117
= 12677 1081
refl 12676
law 12679
subst 12678 59 64 12252 12680
= 1 12677
spec 84 17 12262
subst 12682 12676 12665 12683 12680
subst 12673 12676 12674 12681 12684
subst 12673 12674 12528 12675 12685
refl 12670
law 12687
subst 12672 12665 12528 12686 12688
+ 1 12667
= 12668 12690
refl 12666
law 12692
subst 12691 10226 5 5018 12693
subst 12669 12670 12663 12689 12694
spec 10258 1489 10259
subst 12662 12666 12663 12695 12696
subst 12662 12663 12529 12664 12697
= 12153 70
refl 566
law 12700
subst 12699 565 12169 12403 12701
subst 12659 12660 12529 12698 12702
refl 567
law 12704
subst 12658 566 12529 12703 12705
subst 12623 12624 12530 12657 12706
refl 568
law 12708
subst 12622 567 12530 12707 12709
subst 12527 12531 12162 12621 12710
refl 569
law 12712
subst 12526 568 12162 12711 12713
subst 12157 12508 12445 12525 12714
subst 12157 12445 12163 12507 12715
subst 12157 12163 571 12444 12716
gen 12717
gen 12718
gen 12719
mp 575 12151 12720
intro 12721
* 6867 5
* 7489 1
s 12724
= 12723 12725
imp 12726 89
all 12727
imp 12728 89
imp 12729 89
all 12730
imp 12731 89
= 58 383
imp 12733 89
all 12734
spec 8282 198 1592
spec 419 1 1592
mp 419 12736 12737
= 118 132
imp 12739 89
all 12740
imp 12741 89
imp 795 191
imp 8138 12743
spec 11819 17 11820
spec 12744 117 12745
+ 198 5
= 12747 17
spec 584 5 1592
+ 6 17
= 12750 1
+ 51 13
+ 173 5
= 1 12753
= 12753 1
+ 5276 5
= 12756 1
+ 51 18
= 12758 227
refl 11677
law 12760
subst 12759 8 13 10432 12761
+ 5276 1
+ 51 25
= 12763 12764
spec 12207 5 12208
spec 12765 1 12766
subst 12757 11677 12752 12762 12767
= 12753 13
= 173 1
+ 5 51
spec 9550 51 9551
= 1 5304
= 5304 1
+ 5 0
s 12775
= 5312 198
add0 5
law 12778
refl 12776
law 12780
subst 12777 12775 5 12779 12781
addS 5 0
law 12783
subst 12774 12776 6 12782 12784
refl 12771
law 12786
subst 12773 12771 6 12785 12787
subst 12770 12771 10390 12772 12788
refl 7
law 12790
subst 12769 6 10390 12789 12791
subst 12755 12205 12752 12768 12792
subst 12754 7 12752 12793 12791
+ 227 5
spec 12207 1 12208
spec 12206 5 12796
= 12750 42
= 6 1
+ 1 51
spec 15 1 1592
spec 14 51 12801
= 1 12771
= 12771 1
+ 1 0
s 12805
= 12776 198
add0 1
law 12808
refl 12806
law 12810
subst 12807 12805 1 12809 12811
addS 1 0
law 12813
subst 12804 12806 198 12812 12814
refl 12800
law 12816
subst 12803 12800 198 12815 12817
subst 12799 12800 227 12802 12818
refl 12747
law 12820
subst 12798 198 227 12819 12821
subst 12751 12795 12752 12797 12822
subst 12751 12752 7 12794 12823
subst 12751 7 17 1592 12824
mp 12748 12749 12825
intro 12826
mp 586 12746 12827
mp 12742 12828 1592
mp 9572 12738 12829
* 8420 5
s 12074
= 12831 12832
imp 12833 89
all 12834
imp 12835 89
imp 12836 89
all 12837
imp 12838 89
* 6867 1
* 6866 6866
* 6866 12841
s 12842
= 12840 12843
imp 12844 89
all 12845
= 227 6866
imp 12847 89
all 12848
imp 12849 89
spec 510 543 1592
= 227 301
imp 12852 89
all 12853
imp 12854 89
imp 363 12855
imp 9750 12856
spec 427 173 1592
spec 12857 383 12858
mp 9746 12859 9781
mp 1707 12860 1592
mp 12850 12851 12861
* 724 274
s 12863
* 12864 5
s 12059
= 12865 12866
imp 12867 89
all 12868
imp 12869 89
imp 12870 89
all 12871
imp 12872 89
* 300 17
* 300 8419
* 12874 12875
+ 12876 5
* 8420 12877
= 12878 12832
imp 12879 89
all 12880
imp 12881 89
* 298 6866
* 2907 12883
+ 12884 1
spec 12871 12885 1592
* 6867 12885
* 7489 12884
s 12888
= 12887 12889
spec 12880 12884 1592
= 12878 1
* 6867 12884
+ 12893 12840
* 8420 12876
+ 12895 12831
= 12896 1
+ 12893 12843
* 8419 8419
* 8419 12899
s 12900
+ 12895 12901
= 12902 1
* 675 12884
s 12904
+ 12893 12905
* 7427 12876
s 12907
+ 12895 12908
= 12909 1
+ 6867 675
* 12911 12884
s 12912
+ 8420 7427
* 12914 12876
s 12915
* 1 12876
s 12917
= 12916 12918
= 1 7518
= 7518 1
+ 298 173
* 12922 254
s 12923
+ 300 298
* 12925 681
s 12926
= 12927 1
+ 6866 675
s 12929
= 1 12914
+ 8420 1
+ 8419 1
s 12933
= 12932 12934
spec 11 6866 1592
spec 12935 675 12936
refl 12911
law 12938
subst 12931 12911 12930 12937 12939
= 12927 198
* 12925 1
+ 731 467
= 12942 12943
+ 724 5
* 12945 1
+ 9012 59
= 12946 12947
all 12948
spec 80 298 1592
spec 12949 173 12950
spec 12944 254 12951
refl 12924
law 12953
subst 12941 12923 12929 12952 12954
subst 12928 12930 12911 12940 12955
s 5100
= 7518 12957
+ 298 17
s 12959
= 1 12925
addS 298 17
law 12962
refl 12922
law 12964
subst 12961 12922 12960 12963 12965
= 724 198
+ 300 117
= 1 12968
refl 12959
law 12970
subst 12969 12959 132 1592 12971
refl 300
law 12973
subst 12967 132 12959 12972 12974
subst 10401 12960 12922 12966 12975
refl 7489
law 12977
subst 12958 300 12922 12976 12978
subst 12921 12924 12911 12956 12979
subst 12920 7489 12911 12980 12978
refl 12913
law 12982
subst 12919 12911 7489 12981 12983
+ 12893 12904
s 12985
+ 12895 12907
s 12987
= 12988 198
= 1 12915
* 12914 1
* 8420 1
* 7427 1
+ 12992 12993
= 12991 12994
+ 12864 5
* 12996 1
* 12864 1
+ 12998 59
= 12997 12999
all 13000
spec 80 6867 1592
spec 13001 675 13002
spec 12995 12884 13003
refl 12912
law 13005
subst 12990 12912 12985 13004 13006
refl 12986
law 13008
subst 12989 12985 12912 13007 13009
addS 12893 12904
law 13011
subst 12910 12986 12913 13010 13012
subst 12910 12913 12889 12984 13013
+ 12895 198
= 12902 13015
= 1 12907
= 12907 1
* 173 2907
* 254 12883
* 13019 13020
* 681 12875
* 1 13022
= 13023 12900
* 298 12874
= 1 13025
= 13025 1
* 173 5
* 298 13028
* 298 17
* 300 13030
= 13031 731
refl 13029
law 13033
subst 13032 13028 254 1592 13034
+ 12532 1398
+ 3174 13036
+ 5 13037
= 1 13031
= 13031 1
+ 5 3174
* 5278 13041
* 5334 10850
= 13043 1
+ 13041 13036
+ 10850 1
+ 17 12224
= 13046 13047
spec 10133 3174 10134
spec 13048 13036 13049
* 51 13041
* 117 13041
+ 13051 13052
* 51 10850
* 132 10850
+ 13054 13055
= 13056 1
+ 13041 13052
+ 10850 13055
= 13059 13046
= 13055 1
+ 1398 12532
+ 1 6625
= 12192 13063
spec 15 1398 1592
spec 13064 12532 13065
* 117 3174
+ 153 13067
* 132 10845
+ 151 13069
= 13070 1
+ 1398 13067
+ 6625 13069
= 13073 12192
= 13069 1
* 5 512
* 17 4925
= 13077 70
refl 13076
law 13079
subst 13078 512 10845 11247 13080
* 1398 17
* 6625 1
* 17 1553
= 13083 13084
spec 12260 117 12261
spec 13085 17 13086
* 153 17
* 151 117
= 13089 1081
refl 13088
law 13091
subst 13090 153 1398 11575 13092
= 1 13089
* 151 1
* 132 70
= 13095 13096
spec 5225 5 5226
spec 13097 17 13098
subst 13094 13088 13067 13099 13092
subst 13075 13088 13082 13093 13100
subst 13075 13082 13076 13087 13101
subst 13075 13076 12532 13081 13102
refl 13072
law 13104
subst 13074 13067 12532 13103 13105
+ 1 13069
= 13070 13107
refl 13068
law 13109
subst 13108 153 1398 11575 13110
subst 13071 13072 13062 13106 13111
* 132 25
+ 151 1553
= 13113 13114
* 383 8
+ 5221 1498
= 13116 13117
all 13118
spec 74 117 1592
spec 13119 5 13120
spec 13115 3174 13121
subst 13061 13068 13062 13112 13122
subst 13061 13062 13036 13066 13123
refl 13058
law 13125
subst 13060 13052 13036 13124 13126
+ 1 13055
= 13056 13128
= 13054 1
* 51 3174
+ 239 13131
+ 5939 11621
= 13133 1
+ 5 13131
+ 17 11621
= 13136 25
spec 56 3174 1592
refl 13135
law 13139
subst 13137 13131 3174 13138 13140
+ 1 11621
= 13133 13142
refl 13132
law 13144
subst 13143 239 5 11635 13145
subst 13134 13135 13041 13141 13146
spec 11642 3174 11648
subst 13130 13132 13041 13147 13148
refl 13053
law 13150
subst 13129 13051 13041 13149 13151
subst 13057 13058 13045 13127 13152
spec 11742 13041 11743
subst 13044 13053 13045 13153 13154
subst 13044 13045 13038 13050 13155
* 5278 13028
* 5334 13030
= 13158 11740
= 13030 1
* 5276 5
* 5278 17
= 13162 1
+ 239 69
+ 5939 512
= 13165 1
+ 5 69
+ 17 512
= 13168 25
refl 13167
law 13170
subst 13169 69 3174 12433 13171
= 13165 12557
refl 13164
law 13174
subst 13173 239 5 11635 13175
subst 13166 13167 13041 13172 13176
= 11722 11725
spec 10394 17 10395
spec 13178 5 13179
subst 13163 13164 13041 13177 13180
= 13030 1489
refl 13028
law 13183
subst 13182 173 5276 5324 13184
subst 13160 13161 13041 13181 13185
refl 13157
law 13187
subst 13159 13028 13041 13186 13188
* 1 13030
= 13031 13190
subst 13191 298 5278 11221 13034
subst 13040 13157 13042 13189 13192
subst 13040 13042 13038 13156 13193
subst 13039 13029 13038 13194 13034
+ 5 1398
* 5276 13196
+ 17 6625
* 5278 13198
= 13199 1
+ 3174 12532
+ 13196 13201
+ 10845 12631
+ 13198 13203
= 13204 1
+ 1398 13201
+ 5 13206
+ 6625 13203
+ 17 13208
= 13209 25
= 13208 1
+ 3174 13062
+ 6625 12631
+ 10845 13213
= 13214 12224
refl 13212
law 13216
subst 13215 13062 13036 13066 13217
+ 6625 12224
+ 10845 12192
= 13219 13220
+ 936 8
+ 936 1
+ 5 13223
= 13222 13224
all 13225
spec 34 1398 1592
spec 13226 3174 13227
spec 13221 12532 13228
subst 13211 13212 13037 13218 13229
refl 13207
law 13231
subst 13210 13206 13037 13230 13232
+ 13198 1
+ 17 12192
= 13234 13235
spec 10133 1398 10134
spec 13236 13201 13237
subst 13205 13207 13038 13233 13238
* 51 13196
* 17 13196
+ 13240 13241
* 51 13198
* 117 13198
+ 13243 13244
= 13245 1
+ 13196 13241
+ 13198 13244
= 13248 13234
= 13244 1
+ 69 12667
* 117 6625
+ 512 13252
= 13253 1
+ 3174 12667
+ 10845 13252
= 13256 12224
= 13252 1
* 3174 117
spec 12298 117 12299
* 512 132
= 13261 4424
refl 12677
law 13263
subst 13262 69 3174 12433 13264
= 1 13261
spec 12575 117 12576
subst 13266 12677 12667 13267 13264
subst 13258 12677 13259 13265 13268
subst 13258 13259 12532 13260 13269
refl 13255
law 13271
subst 13257 12667 12532 13270 13272
+ 1 13252
= 13253 13274
refl 13251
law 13276
subst 13275 69 3174 12433 13277
subst 13254 13255 13201 13273 13278
* 117 25
+ 512 429
= 13280 13281
spec 11060 5 11061
spec 13282 1398 13283
subst 13250 13251 13201 13279 13284
refl 13247
law 13286
subst 13249 13241 13201 13285 13287
+ 1 13244
= 13245 13289
= 13243 1
+ 239 12335
* 51 6625
+ 5939 13293
= 13294 1
+ 5 12335
+ 17 13293
= 13297 25
spec 56 1398 1592
refl 13296
law 13300
subst 13298 12335 1398 13299 13301
+ 1 13293
= 13294 13303
refl 13292
law 13305
subst 13304 239 5 11635 13306
subst 13295 13296 13196 13302 13307
spec 11642 1398 11648
subst 13291 13292 13196 13308 13309
refl 13242
law 13311
subst 13290 13240 13196 13310 13312
subst 13246 13247 13202 13288 13313
spec 13178 13196 13179
subst 13200 13242 13202 13314 13315
subst 13200 13202 13038 13239 13316
* 5276 2907
* 5278 12874
= 13319 11722
= 12874 1
* 5278 5
* 5334 17
= 13323 1
+ 239 153
+ 5939 151
= 13326 1
+ 5 153
+ 17 151
= 13329 25
refl 13328
law 13331
subst 13330 153 1398 11575 13332
+ 1 151
= 13326 13334
refl 13325
law 13336
subst 13335 239 5 11635 13337
subst 13327 13328 13196 13333 13338
spec 11742 5 11743
subst 13324 13325 13196 13339 13340
= 12874 1489
refl 2907
law 13343
subst 13342 298 5278 11221 13344
subst 13321 13322 13196 13341 13345
refl 13318
law 13347
subst 13320 2907 13196 13346 13348
* 1 12874
= 13025 13350
refl 13019
law 13352
subst 13351 173 5276 5324 13353
subst 13027 13318 13197 13349 13354
subst 13027 13197 13038 13317 13355
subst 13027 13038 13029 13195 13356
subst 13027 13029 6866 13035 13357
subst 13026 13019 6866 13358 13353
* 8419 1
= 13360 12900
= 1 13022
= 13022 1
* 254 298
* 13364 6866
* 681 300
* 13366 8419
* 1 8419
= 13367 13368
= 2451 5100
spec 66 254 1592
spec 13370 298 13371
refl 13365
law 13373
subst 13369 13364 6866 13372 13374
= 1 13367
* 13366 1
* 681 731
= 13377 13378
* 274 5
* 13380 1
* 274 59
= 13381 13382
all 13383
spec 86 254 1592
spec 13384 298 13385
spec 13379 6866 13386
subst 13376 13365 13020 13387 13374
subst 13363 13365 12841 13375 13388
refl 13020
law 13390
subst 13362 13020 12841 13389 13391
refl 12842
law 13393
subst 13361 12841 13020 13392 13394
subst 13024 6866 13019 13359 13395
* 12874 1
* 7427 13397
* 13025 2451
= 13398 13399
* 7473 59
* 301 2532
= 13401 13402
all 13403
* 5853 59
* 1054 70
= 13405 13406
all 13407
all 13408
spec 518 173 1592
spec 13409 254 13410
spec 13404 2907 13411
spec 13400 12883 13412
subst 13018 13021 12842 13396 13413
refl 12904
law 13415
subst 13017 12904 12842 13414 13416
refl 12898
law 13418
subst 13016 12842 12904 13417 13419
subst 12903 12906 12889 13014 13420
+ 12895 1
= 12896 13422
refl 12894
law 13424
subst 13423 12840 12843 1592 13425
subst 12897 12898 12889 13421 13426
+ 12876 1
* 8420 13428
+ 12895 12992
= 13429 13430
* 12864 8
+ 12865 12998
= 13432 13433
all 13434
spec 74 6867 1592
spec 13435 12884 13436
spec 13431 1 13437
subst 12892 12894 12889 13427 13438
mp 12890 12891 13439
intro 13440
mp 12882 12886 13441
intro 13442
mp 12873 1592 13443
intro 13444
gen 13445
mp 12846 12862 13446
intro 13447
dne 13448
mp 12839 1592 13449
intro 13450
gen 13451
mp 12735 12830 13452
intro 13453
dne 13454
mp 12732 1592 13455
intro 13456
gen 13457
mp 541 1592 13458
intro 13459
dne 13460
intro 13461
intro 13462
intro 13463
intro 13464
gen 13465
gen 13466
gen 13467
gen 13468
mp 564 12722 13469
intro 13470
* 4925 69
= 13472 1
* 117 83
* 117 69
* 132 13475
= 13476 1
* 117 11159
* 151 153
= 1 13479
spec 13097 70 13098
refl 514
law 13482
subst 13480 514 13478 13481 13483
= 13476 1553
= 13475 1
* 17 153
= 1 13487
= 13487 1
= 13487 70
refl 11159
law 13491
subst 13490 70 1489 12284 13492
subst 13489 12665 12528 12686 13493
subst 13488 11159 12528 13494 13492
* 17 64
= 13067 1
* 1 69
= 13076 59
refl 13498
law 13500
subst 13499 69 3174 12433 13501
* 1489 5
spec 12276 5 12277
* 70 5
= 13088 1489
refl 13505
law 13507
subst 13506 70 1489 12284 13508
= 1 13088
spec 12259 5 12289
subst 13510 13505 13496 13511 13508
subst 13497 13505 13503 13509 13512
subst 13497 13503 13498 13504 13513
subst 13497 13498 12528 13502 13514
= 13475 429
refl 83
law 13517
subst 13516 59 64 12252 13518
subst 13486 13496 12528 13515 13519
subst 13486 12528 11159 13495 13520
refl 13474
law 13522
subst 13485 83 11159 13521 13523
subst 13477 13478 514 13484 13524
spec 11555 59 11556
subst 13473 13474 514 13525 13526
gen 13527
gen 13528
gen 13529
gen 13530
mp 519 13471 13531
intro 13532
spec 501 1 1592
mp 363 13534 1592
* 173 1
* 17 12158
s 13537
= 13536 13538
imp 13539 89
all 13540
imp 13541 89
s 59
* 6 13543
= 13544 505
spec 13540 13543 1592
s 64
* 198 13547
* 1 1
* 1 13549
s 13550
= 13548 13551
subst 4460 5 198 1592 4468
* 6 5
s 13554
* 7108 13555
= 13556 1
+ 13549 13550
+ 13549 13558
+ 13549 13559
+ 1 13560
+ 1 13561
+ 1 13562
+ 51 13563
+ 51 13564
* 198 198
* 198 13566
s 13567
* 6 6
* 6 13569
s 13570
= 1 13571
= 13571 1
+ 13564 51
+ 503 504
+ 503 13575
+ 503 13576
+ 5 13577
+ 5 13578
+ 5 13579
+ 51 13580
+ 13581 51
= 13582 1
+ 13563 51
+ 51 13584
+ 13580 51
+ 51 13586
= 13587 227
= 13586 1
+ 51 13562
+ 1 13590
spec 11678 13562 11680
+ 13562 51
+ 1 13593
+ 13579 51
+ 5 13595
= 13596 8
= 13595 1
+ 51 13561
+ 1 13599
spec 11678 13561 11680
+ 13561 51
+ 1 13602
+ 13578 51
+ 5 13604
= 13605 8
= 13604 1
+ 51 13560
+ 1 13608
spec 11678 13560 11680
+ 13560 51
+ 1 13611
+ 13577 51
+ 5 13613
= 13614 8
= 13613 1
+ 51 13559
+ 13549 13617
+ 503 227
+ 503 1
+ 51 13620
= 13619 13621
+ 12158 8
+ 12158 1
+ 5 13624
= 13623 13625
all 13626
spec 34 13549 1592
spec 13627 51 13628
spec 13622 13559 13629
+ 13559 51
+ 13549 13631
+ 13576 51
+ 503 13633
= 13634 13620
= 13633 1
+ 51 13558
+ 13549 13637
spec 13622 13558 13629
+ 13558 51
+ 13549 13640
+ 13575 51
+ 503 13642
= 13643 13620
= 13642 1
+ 51 13550
+ 13549 13646
spec 13622 13550 13629
+ 13550 51
+ 13549 13649
+ 504 51
+ 503 13651
= 13652 13620
+ 504 1
+ 1 504
= 13654 13655
spec 15 13550 1592
spec 13656 51 13657
refl 13650
law 13659
subst 13653 13649 13646 13658 13660
+ 13575 1
+ 503 13654
= 13662 13663
+ 12158 5
+ 13665 1
= 13666 13623
all 13667
spec 23 13549 1592
spec 13668 13550 13669
spec 13664 51 13670
subst 13645 13650 13647 13661 13671
subst 13645 13647 13637 13648 13672
refl 13641
law 13674
subst 13644 13640 13637 13673 13675
+ 13576 1
+ 503 13662
= 13677 13678
spec 13668 13558 13669
spec 13679 51 13680
subst 13636 13641 13638 13676 13681
subst 13636 13638 13617 13639 13682
refl 13632
law 13684
subst 13635 13631 13617 13683 13685
+ 13577 1
+ 503 13677
= 13687 13688
spec 13668 13559 13669
spec 13689 51 13690
subst 13616 13632 13618 13686 13691
subst 13616 13618 13608 13630 13692
refl 13612
law 13694
subst 13615 13611 13608 13693 13695
+ 13578 1
+ 5 13687
= 13697 13698
spec 22 13560 10175
spec 13699 51 13700
subst 13607 13612 13609 13696 13701
subst 13607 13609 13599 13610 13702
refl 13603
law 13704
subst 13606 13602 13599 13703 13705
+ 13579 1
+ 5 13697
= 13707 13708
spec 22 13561 10175
spec 13709 51 13710
subst 13598 13603 13600 13706 13711
subst 13598 13600 13590 13601 13712
refl 13594
law 13714
subst 13597 13593 13590 13713 13715
+ 13580 1
+ 5 13707
= 13717 13718
spec 22 13562 10175
spec 13719 51 13720
subst 13589 13594 13591 13716 13721
subst 13589 13591 13564 13592 13722
refl 13585
law 13724
subst 13588 13584 13564 13723 13725
+ 13581 1
+ 51 13717
= 13727 13728
spec 12207 13563 12208
spec 13729 51 13730
subst 13583 13585 13565 13726 13731
s 13564
= 1 13582
+ 13564 0
s 13735
+ 13581 0
s 13737
= 13738 198
add0 13564
law 13740
refl 13736
law 13742
subst 13739 13735 13564 13741 13743
addS 13564 0
law 13745
subst 13583 13736 13733 13744 13746
refl 13574
law 13748
subst 13734 13574 13733 13747 13749
= 13571 198
= 13570 1
+ 1 13549
+ 1 13753
+ 51 13754
* 227 13755
+ 5 503
+ 5 13757
+ 51 13758
* 10390 13759
= 13760 1
+ 1 13559
+ 13755 13762
+ 5 13576
+ 13759 13764
= 13765 1
+ 13754 13762
+ 51 13767
+ 13758 13764
+ 51 13769
= 13770 227
= 13769 1
+ 13753 13762
+ 1 13773
+ 13757 13764
+ 5 13775
= 13776 8
= 13775 1
+ 13549 13762
+ 1 13779
+ 503 13764
+ 5 13781
= 13782 8
+ 503 8
+ 5 13620
= 13784 13785
spec 13627 1 13628
spec 13786 13559 13787
refl 13780
law 13789
subst 13783 13779 13561 13788 13790
+ 13757 1
= 13792 13785
spec 22 13549 10175
spec 13793 13762 13794
subst 13778 13780 13562 13791 13795
refl 13774
law 13797
subst 13777 13773 13562 13796 13798
+ 13758 1
+ 5 13792
= 13800 13801
spec 22 13753 10175
spec 13802 13762 13803
subst 13772 13774 13563 13799 13804
refl 13768
law 13806
subst 13771 13767 13563 13805 13807
+ 13759 1
+ 51 13800
= 13809 13810
spec 12207 13754 12208
spec 13811 13762 13812
subst 13766 13768 13564 13808 13813
* 51 13755
* 1 13755
+ 13815 13816
* 51 13759
* 5 13759
+ 13818 13819
= 13820 1
+ 13755 13816
+ 13759 13819
= 13823 13809
= 13819 1
* 1 13754
+ 52 13826
* 5 13758
+ 10226 13828
= 13829 1
+ 1 13826
+ 5 13828
= 13832 8
= 13828 1
* 1 13753
+ 13549 13835
* 5 13757
+ 503 13837
= 13838 13620
* 5 8
+ 503 59
= 13840 13841
spec 73 1 10279
spec 13842 13549 13843
refl 13836
law 13845
subst 13839 13835 13558 13844 13846
spec 13842 13753 13843
subst 13834 13836 13559 13847 13848
refl 13831
law 13850
subst 13833 13826 13559 13849 13851
+ 1 13828
= 13829 13853
refl 13827
law 13855
subst 13854 52 1 10287 13856
subst 13830 13831 13762 13852 13857
spec 10294 13754 10295
subst 13825 13827 13762 13858 13859
refl 13822
law 13861
subst 13824 13816 13762 13860 13862
+ 1 13819
= 13820 13864
= 13818 1
* 51 13754
+ 12332 13867
* 51 13758
+ 12332 13869
= 13870 1
+ 51 13867
+ 51 13869
= 13873 227
= 13869 1
* 51 13753
+ 55 13876
* 51 13757
+ 239 13878
= 13879 1
+ 1 13876
+ 5 13878
= 13882 8
= 13878 1
* 51 13549
+ 55 13885
* 51 503
+ 239 13887
= 13888 1
+ 1 13885
+ 5 13887
= 13891 8
spec 56 13549 1592
refl 13890
law 13894
subst 13892 13885 13549 13893 13895
+ 1 13887
= 13888 13897
refl 13886
law 13899
subst 13898 55 1 10775 13900
subst 13889 13890 13753 13896 13901
spec 11646 1 11647
spec 11645 13549 13903
subst 13884 13886 13753 13902 13904
refl 13881
law 13906
subst 13883 13876 13753 13905 13907
+ 1 13878
= 13879 13909
refl 13877
law 13911
subst 13910 55 1 10775 13912
subst 13880 13881 13754 13908 13913
spec 11645 13753 13903
subst 13875 13877 13754 13914 13915
refl 13872
law 13917
subst 13874 13867 13754 13916 13918
+ 1 13869
= 13870 13920
refl 13868
law 13922
subst 13921 12332 51 12347 13923
subst 13871 13872 13755 13919 13924
spec 12354 13754 12355
subst 13866 13868 13755 13925 13926
refl 13817
law 13928
subst 13865 13815 13755 13927 13929
subst 13821 13822 13763 13863 13930
spec 10394 1 10395
spec 10393 13755 13932
subst 13761 13817 13763 13931 13933
subst 13761 13763 13564 13814 13934
* 227 13566
* 10390 13569
= 13937 10391
= 13569 1
* 227 227
* 10390 10390
= 13941 1
+ 227 13753
spec 12206 13753 12796
* 1 227
+ 12352 13945
* 51 10390
* 5 10390
+ 13947 13948
= 13949 1
+ 227 13945
+ 10390 13948
= 13952 12205
= 13948 1
+ 52 13549
+ 10226 503
+ 1 503
= 13956 13957
refl 13955
law 13959
subst 13958 52 1 10287 13960
spec 10294 1 10295
subst 13954 13955 13753 13961 13962
refl 13951
law 13964
subst 13953 13945 13753 13963 13965
+ 1 13948
= 13949 13967
= 13947 1
+ 12332 239
= 13970 1
+ 51 55
+ 51 239
= 13973 227
refl 13972
law 13975
subst 13974 55 1 10775 13976
+ 1 239
= 13970 13978
refl 12353
law 13980
subst 13979 12332 51 12347 13981
subst 13971 13972 227 13977 13982
spec 12354 1 12355
subst 13969 12353 227 13983 13984
refl 13946
law 13986
subst 13968 12352 227 13985 13987
subst 13950 13951 13943 13966 13988
spec 10393 227 13932
subst 13942 13946 13943 13989 13990
subst 13942 13943 13755 13944 13991
* 227 198
* 10390 6
= 13994 10391
refl 13993
law 13996
subst 13995 198 227 12819 13997
* 1 6
= 13569 13999
refl 13566
law 14001
subst 14000 198 227 12819 14002
subst 13939 13993 13940 13998 14003
subst 13939 13940 13755 13992 14004
refl 13936
law 14006
subst 13938 13566 13755 14005 14007
* 1 13569
= 13570 14009
refl 13567
law 14011
subst 14010 198 227 12819 14012
subst 13752 13936 13756 14008 14013
subst 13752 13756 13564 13935 14014
refl 13568
law 14016
subst 13751 13567 13564 14015 14017
subst 13573 13733 13574 13750 14018
subst 13573 13574 13565 13732 14019
subst 13572 13568 13565 14020 14017
+ 51 227
+ 51 13753
* 14022 14023
+ 51 10390
+ 51 13757
* 14025 14026
= 14027 1
+ 1 13762
+ 51 14029
+ 14023 14030
+ 5 13764
+ 51 14032
+ 14026 14033
= 14034 1
+ 13753 14030
+ 51 14036
+ 13757 14033
+ 51 14038
= 14039 227
= 14038 1
+ 13549 14030
+ 1 14042
+ 503 14033
+ 5 14044
= 14045 8
= 14044 1
+ 13549 14029
+ 51 14048
+ 503 14032
+ 51 14050
= 14051 227
= 14050 1
spec 13786 13762 13787
subst 14053 13780 13562 13791 14054
refl 14049
law 14056
subst 14052 14048 13562 14055 14057
spec 13622 14029 13629
subst 14047 14049 13590 14058 14059
refl 14043
law 14061
subst 14046 14042 13590 14060 14062
spec 13793 14030 13794
subst 14041 14043 13591 14063 14064
subst 14041 13591 13564 13592 14065
refl 14037
law 14067
subst 14040 14036 13564 14066 14068
+ 14026 1
+ 51 13792
= 14070 14071
spec 12207 13753 12208
spec 14072 14030 14073
subst 14035 14037 13565 14069 14074
* 51 14023
* 227 14023
+ 14076 14077
* 51 14026
* 10390 14026
+ 14079 14080
= 14081 1
+ 14023 14077
+ 14026 14080
= 14084 14070
= 14080 1
+ 1 13558
+ 14023 14087
+ 5 13575
+ 14026 14089
= 14090 1
+ 13753 14087
+ 51 14092
+ 13757 14089
+ 51 14094
= 14095 227
= 14094 1
+ 13549 14087
+ 1 14098
+ 503 14089
+ 5 14100
= 14101 8
spec 13786 13558 13787
refl 14099
law 14104
subst 14102 14098 13762 14103 14105
spec 13793 14087 13794
subst 14097 14099 14029 14106 14107
refl 14093
law 14109
subst 14096 14092 14029 14108 14110
spec 14072 14087 14073
subst 14091 14093 14030 14111 14112
* 1 14023
+ 14076 14114
* 5 14026
+ 14079 14116
= 14117 1
+ 14023 14114
+ 14026 14116
= 14120 14070
= 14116 1
+ 52 13835
+ 10226 13837
= 14124 1
+ 1 13835
+ 5 13837
= 14127 8
refl 14126
law 14129
subst 14128 13835 13558 13844 14130
+ 1 13837
= 14124 14132
refl 14123
law 14134
subst 14133 52 1 10287 14135
subst 14125 14126 14087 14131 14136
spec 10294 13753 10295
subst 14122 14123 14087 14137 14138
refl 14119
law 14140
subst 14121 14114 14087 14139 14141
+ 1 14116
= 14117 14143
= 14079 1
+ 12332 13876
+ 12332 13878
= 14147 1
+ 51 13876
+ 51 13878
= 14150 227
refl 14149
law 14152
subst 14151 13876 13753 13905 14153
= 14147 13909
refl 14146
law 14156
subst 14155 12332 51 12347 14157
subst 14148 14149 14023 14154 14158
spec 12354 13753 12355
subst 14145 14146 14023 14159 14160
refl 14115
law 14162
subst 14144 14076 14023 14161 14163
subst 14118 14119 14088 14142 14164
spec 10393 14023 13932
subst 14086 14115 14088 14165 14166
subst 14086 14088 14030 14113 14167
refl 14083
law 14169
subst 14085 14077 14030 14168 14170
+ 1 14080
= 14081 14172
refl 14078
law 14174
subst 14173 14076 14023 14161 14175
subst 14082 14083 14031 14171 14176
* 14025 1
+ 55 10391
= 14178 14179
spec 10394 227 10395
spec 14180 14023 14181
subst 14028 14078 14031 14177 14182
subst 14028 14031 13565 14075 14183
* 198 1
s 14185
* 14022 14186
* 14025 13555
= 14188 14178
= 13555 1
+ 13753 51
+ 13757 51
= 14192 1
+ 51 13549
+ 1 14194
spec 11678 13549 11680
+ 13549 51
+ 1 14197
+ 503 51
+ 5 14199
= 14200 8
= 13620 13957
spec 15 13549 1592
spec 14202 51 14203
refl 14198
law 14205
subst 14201 14197 14194 14204 14206
spec 13793 51 13794
subst 14193 14198 14195 14207 14208
subst 14193 14195 14023 14196 14209
s 13753
= 1 14192
+ 13753 0
s 14213
+ 13757 0
s 14215
= 14216 198
add0 13753
law 14218
refl 14214
law 14220
subst 14217 14213 13753 14219 14221
addS 13753 0
law 14223
subst 14193 14214 14211 14222 14224
refl 14191
law 14226
subst 14212 14191 14211 14225 14227
= 13555 198
= 13554 1
* 227 1
* 10390 5
= 14232 1
+ 55 13549
+ 239 503
= 14235 13957
refl 14234
law 14237
subst 14236 55 1 10775 14238
spec 10393 1 13932
subst 14233 14234 13753 14239 14240
= 13554 64
refl 14185
law 14243
subst 14242 198 227 12819 14244
subst 14230 14231 13753 14241 14245
refl 14186
law 14247
subst 14229 14185 13753 14246 14248
subst 14190 14211 14191 14228 14249
subst 14190 14191 14023 14210 14250
refl 14187
law 14252
subst 14189 14186 14023 14251 14253
* 1 13555
= 13556 14255
s 198
= 7108 1
+ 227 51
+ 10390 51
= 14260 1
+ 51 12800
+ 51 12771
= 14263 227
refl 14262
law 14265
subst 14264 12800 227 12802 14266
spec 12206 51 12796
subst 14261 14262 14022 14267 14268
s 227
= 1 14260
+ 227 0
s 14272
+ 10390 0
s 14274
= 14275 198
add0 227
law 14277
refl 14273
law 14279
subst 14276 14272 227 14278 14280
addS 227 0
law 14282
subst 14261 14273 14270 14281 14283
refl 14259
law 14285
subst 14271 14259 14270 14284 14286
= 7108 198
refl 14257
law 14289
subst 14288 198 227 12819 14290
subst 14258 14270 14259 14287 14291
subst 14258 14259 14022 14269 14292
* 14257 14186
refl 14294
law 14295
subst 14256 14257 14022 14293 14296
subst 13557 14187 14024 14254 14297
subst 13557 14024 13565 14184 14298
subst 13557 13565 13568 14021 14299
subst 13552 198 5 13553 14300
mp 13545 13546 14301
intro 14302
mp 13542 1592 14303
intro 14304
gen 14305
mp 201 13535 14306
intro 14307
dne 14308
intro 14309
gen 14310
mp 511 13533 14311
intro 14312
spec 203 1 1592
mp 363 4347 1592
mp 2170 14315 4357
intro 14316
mp 197 14314 14317
intro 14318
gen 14319
mp 502 14313 14320
intro 14321
imp 489 89
all 14323
= 8804 17
imp 14325 89
all 14326
imp 14327 89
imp 14328 89
imp 776 14329
imp 14330 89
imp 14331 89
all 14332
imp 14333 89
* 198 5
spec 479 14335 1592
spec 14334 17 14336
imp 784 89
all 14338
imp 14339 89
spec 14338 1 1592
imp 8811 784
* 544 1
+ 14343 5
= 14344 254
imp 14345 89
all 14346
imp 14347 89
imp 14348 89
imp 6590 14349
imp 14350 89
imp 14351 6599
all 14352
= 482 681
imp 14354 89
all 14355
imp 14356 89
imp 14357 89
imp 264 14358
imp 14359 89
= 681 266
imp 14361 89
all 14362
imp 14363 89
imp 14364 89
imp 264 14365
imp 14366 89
imp 14360 14367
all 14368
all 14369
spec 493 117 1592
spec 14370 17 14371
spec 14353 5 14372
spec 14342 1 14373
mp 489 14374 1592
mp 273 14341 14375
intro 14376
mp 14340 1592 14377
intro 14378
gen 14379
mp 14324 14337 14380
intro 14381
dne 14382
gen 14383
gen 14384
gen 14385
mp 500 14322 14386
intro 14387
mp 488 1592 8950
intro 14389
dne 14390
mp 264 1592 14391
mp 486 1592 1592
intro 14393
intro 14394
mp 488 1592 14395
intro 14396
dne 14397
spec 627 1 1592
= 383 1
= 1 8963
subst 14401 482 132 1592 8974
subst 14400 482 266 8975 14402
mp 267 14399 14403
intro 14404
mp 629 1592 14405
intro 14406
gen 14407
mp 485 14398 14408
intro 14409
dne 14410
mp 270 14392 14411
intro 14412
intro 14413
gen 14414
gen 14415
gen 14416
gen 14417
mp 494 14388 14418
intro 14419
= 468 173
imp 14421 89
all 14422
imp 14423 89
imp 14424 89
imp 466 14425
imp 14426 89
imp 14427 89
all 14428
imp 14429 89
imp 478 14430
all 14431
= 7 173
imp 14433 89
all 14434
imp 14435 89
+ 13536 5
= 14437 0
imp 14438 89
all 14439
imp 14440 89
imp 14441 89
imp 14436 14442
imp 14443 89
imp 14444 89
all 14445
imp 14446 89
ind 478
+ 58 0
= 14449 0
imp 14450 89
all 14451
imp 14452 89
imp 14453 89
imp 419 14454
imp 14455 89
spec 14445 0 1592
mp 419 1592 12737
* 198 0
+ 14459 0
= 14460 0
spec 14451 0 1592
* 6 0
+ 14463 0
= 14464 1
mul0 198
law 14466
add0 14459
law 14468
subst 14465 14459 0 14467 14469
mp 14461 14462 14470
intro 14471
mp 14453 14458 14472
intro 14473
mp 14456 14457 14474
intro 14475
mp 14447 14448 14476
+ 731 5
= 14478 298
imp 14479 89
all 14480
imp 14481 89
imp 14482 89
imp 11842 14483
imp 14484 89
imp 14485 89
all 14486
imp 14487 89
mp 472 1592 1592
intro 14489
intro 14490
mp 474 1592 14491
intro 14492
dne 14493
+ 9012 5
= 14495 300
imp 14496 89
all 14497
imp 14498 89
imp 14499 89
imp 2189 14500
imp 14501 89
imp 14502 89
all 14503
imp 14504 89
= 6 298
imp 14506 89
= 6805 300
imp 14508 89
all 14509
imp 14510 89
+ 731 173
= 14512 298
imp 14513 89
all 14514
imp 14515 89
imp 14516 89
imp 14511 14517
imp 14518 89
spec 14503 6 1592
imp 12770 89
= 6810 5
imp 14522 89
all 14523
imp 14524 89
imp 14521 14525
imp 3658 14526
spec 215 6 1592
spec 14527 298 14528
mp 8159 14529 1592
mp 14507 14530 1592
mp 14511 1592 14531
+ 467 6
= 14533 173
spec 14514 1 1592
+ 301 173
= 14536 1
s 468
s 8996
= 14539 198
refl 14538
law 14541
subst 14540 468 17 1592 14542
addS 467 5
law 14544
subst 14537 14538 173 14543 14545
mp 14534 14535 14546
intro 14547
mp 14516 14532 14548
intro 14549
mp 14519 14520 14550
intro 14551
mp 14505 1592 14552
intro 14553
+ 731 0
= 14555 298
imp 14556 89
all 14557
imp 14558 89
imp 14559 89
imp 9750 14560
imp 14561 89
spec 14503 0 1592
spec 419 117 1592
mp 9750 1592 14564
* 298 198
+ 14566 0
= 14567 173
spec 14557 198 1592
+ 9431 0
= 14570 1
+ 467 298
= 9276 1
+ 64 1
+ 64 173
= 14574 14575
= 1 300
= 1 173
refl 6
law 14579
subst 14578 6 298 1592 14580
refl 298
law 14582
subst 14577 298 6 14581 14583
+ 58 6
refl 14585
law 14586
subst 14576 6 298 14584 14587
subst 14573 14533 173 14546 14588
mulS 298 1
law 14590
add0 14566
law 14592
subst 14571 14566 14572 14591 14593
subst 14571 14572 173 14589 14594
mp 14568 14569 14595
intro 14596
mp 14559 14565 14597
intro 14598
mp 14562 14563 14599
intro 14600
mp 14505 1592 14601
intro 14602
mp 14507 14554 14603
intro 14604
dne 14605
mp 14505 1592 14606
intro 14607
gen 14608
mp 471 14494 14609
intro 14610
dne 14611
intro 14612
mp 474 1592 9166
intro 14614
dne 14615
mp 466 14613 14616
mp 14488 1592 14617
intro 14618
gen 14619
mp 477 1592 14620
intro 14621
dne 14622
intro 14623
gen 14624
mp 14432 14477 14625
gen 14626
mp 480 14420 14627
intro 14628
= 8 298
imp 14630 89
all 14631
imp 14632 89
imp 14633 448
imp 363 14634
all 14635
imp 14636 452
imp 14637 89
imp 14638 89
imp 363 14639
imp 14640 89
imp 14641 89
all 14642
imp 14643 89
imp 460 14644
all 14645
imp 1397 448
imp 363 14647
all 14648
imp 14649 205
imp 14650 89
imp 14651 89
imp 363 14652
imp 14653 89
imp 14654 89
all 14655
imp 14656 89
ind 460
= 59 173
imp 14659 89
all 14660
imp 14661 89
imp 1397 14662
imp 363 14663
all 14664
imp 107 89
imp 14665 14666
imp 14667 89
imp 14668 89
imp 419 14669
imp 14670 89
spec 14655 198 1592
spec 3356 1 3357
spec 3355 0 14673
mp 363 14674 1592
mp 1397 14675 1592
mp 1393 3347 14676
intro 14677
dne 14678
intro 14679
intro 14680
gen 14681
mp 14665 1592 14682
mp 107 14683 8786
intro 14684
mp 14668 14458 14685
intro 14686
mp 14671 14672 14687
intro 14688
mp 14657 14658 14689
= 8 300
imp 14691 89
all 14692
imp 14693 89
imp 14694 448
imp 363 14695
all 14696
imp 795 89
imp 14697 14698
imp 14699 89
imp 14700 89
imp 363 14701
imp 14702 89
imp 14703 89
all 14704
imp 14705 89
* 5 173
= 227 14707
imp 14708 89
all 14709
imp 14710 89
* 17 298
= 59 14712
imp 14713 89
all 14714
imp 14715 89
imp 14633 14716
imp 363 14717
all 14718
= 118 14707
imp 14720 89
all 14721
imp 14722 89
imp 14723 89
imp 14719 14724
imp 14725 89
imp 14726 89
imp 14711 14727
imp 14728 89
spec 14704 13999 1592
= 227 173
imp 14731 89
all 14732
imp 14733 89
spec 426 6 4470
mp 363 14735 1592
spec 419 5 1592
mp 14734 14736 14737
mp 14711 1592 14738
imp 14578 89
= 70 117
imp 14741 89
all 14742
imp 14743 89
= 70 153
imp 14745 89
all 14746
imp 14747 89
imp 14744 14748
spec 440 1 1592
spec 439 5 14750
spec 14749 173 14751
imp 527 579
imp 363 14753
spec 14754 1 1592
mp 363 14755 1592
spec 442 17 12040
spec 214 173 9524
mp 14633 14758 1592
mp 14740 14759 1592
mp 466 14757 14760
mp 331 14756 14761
mp 448 14752 14762
mp 14716 1592 14763
intro 14764
= 64 14707
spec 14714 5 1592
= 1489 14712
subst 2872 1 173 1592 2944
* 1 298
= 467 14770
spec 66 173 1592
spec 14771 5 14772
subst 14768 173 1 14769 14773
mp 14766 14767 14774
intro 14775
mp 14716 1592 14776
intro 14777
mp 14740 14765 14778
intro 14779
dne 14780
intro 14781
intro 14782
gen 14783
mp 14719 1592 14784
= 8 14707
imp 14786 89
all 14787
imp 14788 89
spec 7948 1 7949
spec 9691 13999 14790
mp 126 14791 1592
spec 369 1 1592
spec 368 6 14793
mp 14734 14794 14737
mp 14789 14792 14795
mp 14723 14785 14796
intro 14797
mp 14726 14739 14798
intro 14799
mp 14729 14730 14800
intro 14801
intro 14802
mp 126 1592 1592
intro 14804
intro 14805
mp 453 1592 14806
intro 14807
dne 14808
mp 126 14803 14809
intro 14810
mp 451 1592 1592
intro 14812
intro 14813
mp 453 1592 14814
intro 14815
dne 14816
mp 451 14811 14817
intro 14818
mp 454 1592 1592
intro 14820
intro 14821
mp 456 1592 14822
intro 14823
dne 14824
mp 454 14819 14825
intro 14826
mp 456 1592 8116
intro 14828
dne 14829
mp 363 14827 14830
intro 14831
mp 457 14832 1592
mp 14706 1592 14833
intro 14834
gen 14835
mp 459 1592 14836
intro 14837
dne 14838
intro 14839
gen 14840
mp 14646 14690 14841
gen 14842
mp 462 14629 14843
intro 14844
+ 5304 1
= 14846 12771
imp 14847 89
all 14848
imp 14849 89
= 5359 18
imp 14851 89
all 14852
imp 14853 89
imp 14854 9689
all 14855
spec 171 5 1592
spec 14856 1 14857
spec 169 51 14858
= 174 12771
imp 14860 89
all 14861
imp 14862 89
= 14846 173
imp 14864 89
all 14865
imp 14866 89
+ 5309 1
= 14868 298
imp 14869 89
all 14870
imp 14871 89
= 14868 5
imp 14873 89
all 14874
imp 14875 89
imp 3658 14876
imp 14872 14877
+ 5346 1
= 14879 17
imp 14880 89
all 14881
imp 14882 89
= 14879 5
imp 14884 89
all 14885
imp 14886 89
imp 113 14887
imp 14883 14888
all 14889
spec 130 12771 1592
spec 14890 6 14891
spec 14878 12800 14892
= 12771 6
imp 12774 14876
spec 115 12771 1592
spec 14895 6 14896
subst 14578 6 10390 12789 14580
subst 12774 10390 6 14898 12772
mp 14894 14897 14899
mp 14867 14893 14900
= 7 12771
imp 14902 89
all 14903
imp 14904 89
= 299 173
imp 14906 89
all 14907
imp 14908 89
imp 191 3658
imp 14909 14910
spec 6051 198 6052
spec 14911 12800 14912
mp 178 14913 1592
= 198 12800
imp 12799 191
spec 115 198 1592
spec 14916 12800 14917
subst 12803 12800 227 12802 12817
subst 12799 227 12800 14919 12819
mp 14915 14918 14920
mp 14905 14914 14921
mp 14863 14901 14922
mp 14850 14859 14923
intro 14924
gen 14925
gen 14926
mp 444 14845 14927
intro 14928
= 1553 512
imp 14930 89
all 14931
imp 14932 89
* 117 64
= 14934 69
spec 14931 64 1592
* 132 3174
= 14937 1
* 429 5
* 4579 17
= 14940 1489
refl 14939
law 14942
subst 14941 429 17 1592 14943
= 1 14940
spec 5220 5 5227
subst 14945 14939 14934 14946 14943
subst 14938 14939 69 14944 14947
mp 14935 14936 14948
intro 14949
mp 14933 1592 14950
intro 14951
gen 14952
mp 432 1592 14953
intro 14954
dne 14955
intro 14956
gen 14957
gen 14958
gen 14959
mp 441 14929 14960
intro 14961
+ 12332 1
= 14963 69
imp 14964 89
all 14965
imp 14966 89
= 227 12332
imp 14968 89
all 14969
imp 14970 89
= 14963 5
imp 14972 89
all 14973
imp 14974 89
imp 14975 363
imp 14971 14976
spec 3356 12332 3357
spec 14977 59 14978
= 51 12332
= 51 1
imp 14981 363
spec 115 51 1592
spec 14982 12332 14983
= 1 12332
refl 12332
law 14986
subst 14985 12332 51 12347 14987
mp 14980 14984 14988
mp 14971 14979 14989
= 14963 153
imp 14991 89
all 14992
imp 14993 89
imp 363 14994
imp 656 14995
= 9761 4579
imp 14997 89
all 14998
imp 14999 89
imp 113 15000
imp 523 15001
all 15002
spec 9776 5 9777
spec 15003 51 15004
spec 14996 1 15005
mp 231 15006 1592
mp 363 15007 1592
mp 14967 14990 15008
intro 15009
intro 15010
gen 15011
gen 15012
mp 428 14962 15013
intro 15014
imp 102 419
spec 180 0 1592
spec 15016 1 15017
mp 102 15018 11824
gen 15019
mp 420 15015 15020
intro 15021
= 51 246
imp 15023 89
all 15024
imp 15025 89
imp 15026 89
imp 244 15027
imp 15028 89
= 51 266
imp 15030 89
all 15031
imp 15032 89
imp 15033 89
imp 264 15034
imp 15035 89
s 332
+ 15037 1
= 15038 280
imp 15039 89
all 15040
imp 15041 89
+ 285 332
= 51 15043
imp 15044 89
all 15045
imp 15046 89
imp 15047 89
imp 15042 15048
imp 15049 89
imp 15036 15050
imp 382 15051
all 15052
all 15053
imp 15029 89
imp 15054 15055
imp 15056 89
imp 15057 89
imp 15029 15058
imp 15059 89
imp 15060 89
all 15061
imp 15062 89
spec 412 51 1592
s 12332
= 222 15065
imp 15066 89
all 15067
imp 15068 89
* 1 15065
+ 15070 51
= 51 15071
imp 15072 89
all 15073
imp 15074 89
imp 15075 89
imp 15069 15076
imp 15077 89
* 173 51
s 15079
= 7 15080
imp 15081 89
all 15082
imp 15083 89
* 1 15080
+ 15085 5
= 51 15086
imp 15087 89
all 15088
imp 15089 89
imp 15090 89
imp 15084 15091
imp 15092 89
s 1398
+ 15094 1
* 278 51
s 15096
= 15095 15097
imp 15098 89
all 15099
imp 15100 89
* 1 15097
+ 15102 1398
= 51 15103
imp 15104 89
all 15105
imp 15106 89
imp 15107 89
imp 15101 15108
imp 15109 89
imp 15093 15110
imp 382 15111
all 15112
all 15113
imp 15078 89
imp 15114 15115
imp 15116 89
imp 15117 89
imp 15078 15118
imp 15119 89
spec 15061 51 1592
+ 221 0
= 15122 15065
spec 15067 0 1592
= 15122 1
+ 51 51
= 1 15065
= 15065 1
= 1 15126
= 15126 1
+ 51 0
s 15131
= 15132 198
add0 51
law 15134
refl 15132
law 15136
subst 15133 15131 51 15135 15137
addS 51 0
law 15139
subst 15130 15132 221 15138 15140
refl 15126
law 15142
subst 15129 15126 221 15141 15143
= 15065 198
refl 15065
law 15146
subst 15145 12332 51 12347 15147
subst 15128 221 15126 15144 15148
subst 15127 15065 15126 15149 15147
+ 15126 0
add0 15126
law 15152
= 15122 12805
refl 15122
law 15155
subst 15154 221 15126 15144 15156
subst 15125 15151 15126 15153 15157
subst 15125 15126 15065 15150 15158
mp 15123 15124 15159
intro 15160
mp 15069 1592 15161
* 0 15065
+ 15163 51
= 51 15164
spec 15073 0 1592
= 1 15164
= 15164 1
+ 0 51
spec 3 51 1592
= 15164 12800
= 15163 1
* 0 15126
spec 49 15126 1592
= 15163 48
refl 15163
law 15176
subst 15175 15065 15126 15149 15177
subst 15172 15173 0 15174 15178
refl 15164
law 15180
subst 15171 15163 0 15179 15181
subst 15168 15169 51 15170 15182
subst 15167 15164 51 15183 15181
mp 15165 15166 15184
intro 15185
mp 15075 15162 15186
intro 15187
mp 15078 1592 15188
mp 15114 1592 8215
mp 15078 15190 15188
intro 15191
mp 15117 15189 15192
intro 15193
mp 15120 15121 15194
intro 15195
mp 15063 15064 15196
intro 15197
gen 15198
mp 415 15022 15199
intro 15200
+ 153 1
= 15202 17
imp 15203 89
all 15204
imp 15205 89
= 118 153
imp 15207 89
all 15208
imp 15209 89
= 133 151
imp 15211 89
all 15212
imp 15213 89
= 152 5
imp 15215 89
all 15216
imp 15217 89
imp 15218 795
imp 15214 15219
spec 7948 70 7949
spec 15220 5 15221
= 133 4579
imp 15223 89
all 15224
imp 15225 89
imp 363 15226
spec 369 17 1592
spec 15227 1 15228
spec 2173 1 2174
mp 102 15230 11824
subst 196 0 1 1592 2179
mp 196 1592 15232
intro 15233
mp 2171 15231 15234
mp 363 15229 15235
mp 15210 15222 15236
= 153 1
imp 15238 15218
spec 115 70 1592
spec 15239 5 15240
mp 371 15241 1592
mp 15206 15237 15242
intro 15243
* 17 0
mul0 17
law 15246
= 153 429
refl 70
law 15249
subst 15248 1 0 1592 15250
subst 15238 15245 0 15247 15251
= 1 153
subst 15253 70 5 1592 15250
subst 3399 70 0 15252 15254
mp 237 1592 15255
intro 15256
mp 197 15244 15257
mp 122 1592 15258
intro 15259
gen 15260
mp 373 1592 15261
intro 15262
dne 15263
intro 15264
intro 15265
gen 15266
gen 15267
mp 378 15201 15268
intro 15269
+ 10229 1
= 15271 69
imp 15272 89
all 15273
imp 15274 89
= 25 10229
imp 15276 89
all 15277
imp 15278 89
= 118 11047
imp 15280 89
all 15281
imp 15282 89
+ 11047 1
= 15284 5
imp 15285 89
all 15286
imp 15287 89
imp 15288 126
imp 15283 15289
spec 9692 10226 9693
spec 15290 59 15291
= 5 10226
spec 9531 10226 9532
= 1 10229
refl 10226
law 15296
subst 15295 10226 5 5018 15297
mp 15293 15294 15298
mp 15279 15292 15299
= 15284 153
imp 15301 89
all 15302
imp 15303 89
imp 363 15304
imp 11864 15305
= 152 4579
imp 15307 89
all 15308
imp 15309 89
imp 113 15310
imp 9742 15311
all 15312
= 1278 117
imp 15314 89
all 15315
imp 15316 89
* 383 17
+ 15318 1
= 15319 153
imp 15320 89
all 15321
imp 15322 89
imp 113 15323
imp 15317 15324
all 15325
all 15326
spec 162 5 1592
spec 15327 5 15328
spec 15313 51 15329
spec 15306 1 15330
mp 8151 15331 8153
mp 363 15332 1592
mp 15275 15300 15333
intro 15334
gen 15335
gen 15336
mp 370 15270 15337
intro 15338
mp 350 1592 1592
intro 15340
intro 15341
mp 352 1592 15342
intro 15343
dne 15344
mp 347 1592 1592
intro 15346
intro 15347
mp 349 15345 15348
intro 15349
dne 15350
mp 226 15351 1592
mp 231 15352 1592
intro 15353
intro 15354
intro 15355
gen 15356
gen 15357
gen 15358
mp 359 15339 15359
intro 15360
spec 6051 1 6052
spec 11818 5 15362
spec 7089 1 7090
mp 113 15364 1592
mp 192 15365 1592
mp 191 15363 15366
mp 209 15367 1592
mp 8196 8197 15368
intro 15369
dne 15370
intro 15371
intro 15372
gen 15373
gen 15374
mp 220 15361 15375
intro 15376
mp 197 14314 1592
spec 3668 1 1592
+ 300 5
= 15380 1
= 1 138
refl 140
law 15383
subst 15382 140 17 1592 15384
subst 1524 17 140 15385 2191
= 15380 133
+ 51 5305
+ 117 198
+ 132 6
= 1 15390
= 15390 1
+ 132 10390
= 15393 1
+ 51 5358
= 15395 227
spec 10620 1 10621
refl 5337
law 15398
subst 15396 118 5305 15397 15399
+ 132 227
+ 51 133
= 15401 15402
spec 10632 51 10633
spec 15403 1 15404
subst 15394 5337 15388 15400 15405
= 15390 133
refl 15389
law 15408
subst 15407 198 227 12819 15409
subst 15392 5336 15388 15406 15410
subst 15391 15389 15388 15411 15409
+ 5278 1
+ 5334 5
= 15414 1
+ 5334 1
= 15416 15402
spec 12207 117 12208
spec 15417 1 15418
subst 15415 5337 15388 15400 15419
= 15380 13
refl 299
law 15422
subst 15421 298 5278 11221 15423
subst 15381 15413 15388 15420 15424
subst 15381 15388 15389 15412 15425
subst 15387 198 5 13553 15426
subst 15381 140 17 15386 15427
mp 1357 15379 15428
intro 15429
mp 3670 1592 15430
intro 15431
gen 15432
mp 201 15378 15433
intro 15434
dne 15435
mp 1360 1592 15436
intro 15437
= 117 118
subst 15439 0 1 4357 5057
subst 2243 25 5 1592 15440
mp 37 1592 15441
intro 15442
dne 15443
mp 1360 1592 15444
intro 15445
mp 197 15438 15446
intro 15447
dne 15448
mp 1360 1592 15449
intro 15450
gen 15451
mp 112 1592 15452
intro 15453
dne 15454
intro 15455
intro 15456
gen 15457
gen 15458
mp 216 15377 15459
intro 15460
= 8 173
imp 15462 89
all 15463
imp 15464 89
imp 1375 15465
all 15466
imp 211 15467
all 15468
imp 102 89
imp 15470 1397
all 15471
ind 211
mp 102 1592 11824
intro 15474
dne 15475
intro 15476
gen 15477
mp 15472 15473 15478
= 25 298
imp 15480 89
all 15481
imp 15482 89
spec 180 1 1592
spec 179 17 15484
imp 14698 527
spec 15486 1 1592
= 723 6
imp 15488 89
all 15489
imp 15490 89
imp 795 15491
spec 180 17 1592
spec 15492 1 15493
mp 126 15494 1592
subst 1364 198 5 13553 15495
mp 1360 1592 15496
intro 15497
mp 452 15487 15498
mp 331 15485 15499
subst 14694 198 5 13553 15500
mp 15483 1592 15501
intro 15502
gen 15503
mp 201 15378 15504
intro 15505
dne 15506
mp 15465 1592 15507
intro 15508
spec 102 6 1592
subst 14633 0 1 4357 15510
mp 15465 1592 15511
intro 15512
mp 197 15509 15513
intro 15514
dne 15515
intro 15516
gen 15517
intro 15518
gen 15519
mp 15469 15479 15520
mp 212 15461 15521
intro 15522
= 198 0
imp 15524 89
= 6 198
imp 15526 89
all 15527
imp 15528 89
imp 15525 15529
imp 203 15530
all 15531
imp 1384 89
= 0 198
imp 15534 89
all 15535
imp 15536 89
imp 15533 15537
ind 203
mp 1384 1592 2179
intro 15540
dne 15541
intro 15542
mp 15538 15539 15543
= 198 198
spec 15527 1 1592
refl 198
law 15547
mp 15545 15546 15548
intro 15549
intro 15550
intro 15551
gen 15552
mp 15532 15544 15553
mp 204 15523 15554
intro 15555
mp 191 15363 1592
spec 115 1 1592
spec 114 5 15558
subst 4460 5 1 1592 4468
mp 2872 15559 15560
mp 209 15557 15561
mp 8196 8197 15562
intro 15563
intro 15564
gen 15565
gen 15566
mp 195 15556 15567
intro 15568
nz 1
law 15570
+ 5 198
= 15572 12775
+ 1 6
= 15574 12805
= 6 0
imp 15575 15576
+ 1 173
= 15578 13
= 173 5
imp 15579 15580
all 15581
spec 46 198 1592
spec 15582 0 15583
spec 15577 5 15584
+ 17 6
= 15586 1
= 1 5050
refl 12775
law 15589
subst 15588 12775 5 12779 15590
subst 12755 5 12775 15591 1592
+ 17 10390
= 15593 1
+ 17 227
= 15595 12764
spec 10474 51 10475
spec 15596 1 15597
subst 15594 11677 12752 12762 15598
= 15586 25
refl 15572
law 15601
subst 15600 198 227 12819 15602
subst 15587 11676 12752 15599 15603
subst 15587 12752 7 12794 15604
subst 15587 7 12775 15592 15605
mp 15573 15585 15606
mp 15524 15571 15607
mp 89 1592 15608
intro 15609
gen 15610
mp 184 1592 15611
intro 15612
dne 15613
intro 15614
gen 15615
mp 187 15569 15616
intro 15617
spec 14907 1 1592
+ 298 5
= 15620 198
= 1 140
refl 25
law 15623
subst 15622 25 5 1592 15624
subst 4460 5 25 15625 4468
= 15620 1
+ 51 42
s 25
s 140
= 1 15630
= 15630 1
+ 42 51
+ 5 117
+ 15634 51
= 15635 1
+ 1 5276
spec 11678 17 11680
+ 1 5304
+ 5 5309
= 15640 8
refl 15639
law 15642
subst 15641 5304 5276 5308 15643
+ 15634 1
= 15645 10472
spec 22 17 10175
spec 15646 51 15647
subst 15636 15639 15637 15644 15648
subst 15636 15637 15628 15638 15649
s 42
= 1 15635
+ 42 0
s 15653
+ 15634 0
s 15655
= 15656 198
add0 42
law 15658
refl 15654
law 15660
subst 15657 15653 42 15659 15661
addS 42 0
law 15663
subst 15636 15654 15651 15662 15664
refl 15633
law 15666
subst 15652 15633 15651 15665 15667
= 15630 198
spec 5306 1 5307
refl 15629
law 15671
subst 15669 25 42 15670 15672
subst 15632 15651 15633 15668 15673
subst 15632 15633 15628 15650 15674
subst 15631 15629 15628 15675 15672
+ 5278 5
= 15677 1
+ 51 140
= 15679 227
refl 12764
law 15681
subst 15680 25 42 15670 15682
= 15413 5337
spec 12207 17 12208
spec 15684 1 15685
subst 15678 12764 15628 15683 15686
= 15620 13
refl 174
law 15689
subst 15688 173 5276 5324 15690
subst 15627 12763 15628 15687 15691
subst 15627 15628 15629 15676 15692
subst 15621 25 5 15626 15693
mp 175 15619 15694
intro 15695
mp 14909 1592 15696
intro 15697
gen 15698
mp 112 1592 15699
intro 15700
dne 15701
intro 15702
gen 15703
gen 15704
mp 181 15618 15705
intro 15706
spec 135 1 1592
+ 118 5
= 15709 18
= 5359 118
= 5358 117
imp 15711 15712
= 7639 8
= 7638 5
imp 15714 15715
all 15716
spec 40 118 1592
spec 15717 17 15718
spec 15713 5 15719
+ 5358 17
= 15721 1
+ 1 15634
+ 138 5
= 1 15724
= 15724 1
+ 5271 5
= 15727 1
+ 5 5305
spec 32 117 10490
+ 17 5358
= 15731 25
refl 10472
law 15733
subst 15732 118 5305 15397 15734
+ 5271 1
+ 17 133
= 15736 15737
spec 10133 117 10134
spec 15738 1 15739
subst 15728 10472 15729 15735 15740
subst 15728 15729 15723 15730 15741
= 15724 13
spec 10620 5 10621
refl 164
law 15745
subst 15743 140 15634 15744 15746
subst 15726 15645 15723 15742 15747
subst 15725 164 15723 15748 15746
+ 5305 5
+ 5 132
+ 15751 17
= 15752 1
+ 1 140
+ 5 138
= 15755 8
refl 15754
law 15757
subst 15756 140 15634 15744 15758
+ 15751 1
= 15760 5340
spec 22 117 10175
spec 15761 5 15762
subst 15753 15754 15723 15759 15763
= 15721 42
refl 15709
law 15766
subst 15765 118 5305 15397 15767
subst 15722 15750 15723 15764 15768
subst 15722 15723 164 15749 15769
subst 15722 164 18 1592 15770
mp 15710 15720 15771
mp 119 15708 15772
intro 15773
mp 137 1592 15774
intro 15775
gen 15776
mp 167 1592 15777
intro 15778
dne 15779
intro 15780
gen 15781
gen 15782
gen 15783
mp 172 15707 15784
intro 15785
+ 1161 1
= 15787 151
imp 15788 89
all 15789
imp 15790 89
+ 5122 1
= 15792 1161
imp 15793 89
all 15794
imp 15795 89
+ 1398 1553
+ 1161 15797
= 15798 151
spec 15794 15797 1592
+ 6625 64
+ 5122 15801
= 15802 1081
= 1 10022
refl 638
law 15805
subst 15804 638 132 1592 15806
subst 8965 132 638 15807 8967
* 10022 5
+ 6625 15809
+ 5122 15810
* 10022 1
= 15811 15812
= 1 5358
refl 118
law 15815
subst 15814 118 17 1592 15816
subst 1524 17 118 15817 2191
= 15811 1
+ 1398 936
+ 4001 15820
+ 64 15821
* 638 118
* 10022 5358
= 1 15824
= 15824 1
+ 5 383
* 15827 5305
+ 17 254
* 15829 15751
= 15830 1
+ 64 1398
+ 4001 936
+ 15832 15833
+ 3174 6625
+ 976 6533
+ 15835 15836
= 15837 1
+ 1398 15833
+ 64 15839
+ 6625 15836
+ 3174 15841
= 15842 10884
+ 6625 3977
+ 976 12192
= 15844 15845
spec 13226 4001 13227
spec 15846 936 15847
refl 15840
law 15849
subst 15843 15839 15821 15848 15850
+ 15835 1
+ 3174 12192
= 15852 15853
spec 10994 1398 10995
spec 15854 15833 15855
subst 15838 15840 15822 15851 15856
* 5 5305
* 383 5305
+ 15858 15859
* 17 15751
* 254 15751
+ 15861 15862
= 15863 1
+ 15832 15859
+ 15835 15862
= 15866 15852
= 15862 1
+ 1498 1161
+ 10697 5122
= 15870 1
+ 4001 1161
+ 976 5122
= 15873 3977
spec 10703 117 10704
refl 15872
law 15876
subst 15874 1161 936 15875 15877
+ 1 5122
= 15870 15879
refl 15869
law 15881
subst 15880 1498 4001 10705 15882
subst 15871 15872 15833 15878 15883
* 254 8
+ 10697 3015
= 15885 15886
* 681 8
* 681 5
+ 15889 2451
= 15888 15890
all 15891
spec 74 383 1592
spec 15892 1 15893
spec 15887 117 15894
subst 15868 15869 15833 15884 15895
refl 15865
law 15897
subst 15867 15859 15833 15896 15898
+ 1 15862
= 15863 15900
= 15861 1
+ 59 1398
+ 69 6625
= 15904 13063
refl 15903
law 15906
subst 15905 59 64 12252 15907
spec 10243 1 10244
spec 72 117 15909
subst 15902 15903 15832 15908 15910
refl 15860
law 15912
subst 15901 15858 15832 15911 15913
subst 15864 15865 15834 15899 15914
* 15829 1
+ 70 3015
= 15916 15917
* 140 1
+ 429 59
= 15919 15920
all 15921
spec 80 5 1592
spec 15922 383 15923
spec 15918 5305 15924
subst 15831 15860 15834 15915 15925
subst 15831 15834 15822 15857 15926
* 15827 118
* 15829 5358
= 15929 15916
refl 15928
law 15931
subst 15930 118 5305 15397 15932
* 1 5358
= 15824 15934
spec 10335 5 10336
refl 15823
law 15937
subst 15935 638 15827 15936 15938
subst 15826 15928 15828 15933 15939
subst 15826 15828 15822 15927 15940
subst 15825 15823 15822 15941 15938
+ 4001 1398
+ 64 15943
+ 936 15944
+ 976 6625
+ 3174 15946
+ 6533 15947
= 15948 1
+ 936 15943
+ 64 15950
+ 6533 15946
+ 3174 15952
= 15953 10884
= 15952 1
+ 936 1398
+ 4001 15956
+ 6533 6625
+ 976 15958
= 15959 3977
+ 6533 1
+ 1 6533
= 15961 15962
spec 15 936 1592
spec 15963 1398 15964
refl 15957
law 15966
subst 15960 15956 15820 15965 15967
+ 6533 3977
+ 976 15961
= 15969 15970
+ 6560 8
+ 6560 1
+ 5 15973
= 15972 15974
all 15975
spec 34 936 1592
spec 15976 4001 15977
spec 15971 1398 15978
subst 15955 15957 15821 15968 15979
refl 15951
law 15981
subst 15954 15950 15821 15980 15982
+ 6533 10884
+ 3174 15961
= 15984 15985
spec 15976 64 15977
spec 15986 15943 15987
subst 15949 15951 15822 15983 15988
* 638 1
+ 1398 15990
+ 936 15991
+ 6533 15810
= 15993 15961
= 15810 1
+ 64 4001
+ 1398 15996
+ 3174 976
+ 6625 15998
= 15999 1
+ 1398 4001
+ 64 16001
+ 6625 976
+ 3174 16003
= 16004 10884
spec 13064 4001 13065
refl 16002
law 16007
subst 16005 16001 15943 16006 16008
+ 6625 10884
= 16010 15853
spec 13226 64 13227
spec 16011 4001 16012
subst 16000 16002 15944 16009 16013
= 15810 12192
= 15809 1
* 15827 1
* 15829 5
= 16018 1
+ 59 1498
+ 69 10697
= 16021 1
+ 64 1498
+ 3174 10697
= 16024 10884
refl 16023
law 16026
subst 16025 1498 4001 10705 16027
= 16021 10709
refl 16020
law 16030
subst 16029 59 64 12252 16031
subst 16022 16023 15996 16028 16032
spec 15918 1 15924
subst 16019 16020 15996 16033 16034
= 15809 64
refl 15990
law 16037
subst 16036 638 15827 15936 16038
subst 16016 16017 15996 16035 16039
refl 15991
law 16041
subst 16015 15990 15996 16040 16042
subst 15995 15997 15944 16014 16043
refl 15992
law 16045
subst 15994 15991 15944 16044 16046
+ 1 15810
= 15811 16048
+ 1161 15991
refl 16050
law 16051
subst 16049 1161 936 15875 16052
subst 15819 15992 15945 16047 16053
subst 15819 15945 15822 15989 16054
subst 15819 15822 15823 15942 16055
subst 15813 118 17 15818 16056
subst 15803 638 132 15808 16057
mp 15799 15800 16058
intro 16059
mp 15796 1592 16060
intro 16061
gen 16062
mp 121 1592 16063
intro 16064
dne 16065
mp 15791 1592 16066
intro 16067
gen 16068
mp 136 1592 16069
intro 16070
dne 16071
intro 16072
intro 16073
gen 16074
gen 16075
gen 16076
gen 16077
mp 163 15786 16078
intro 16079
+ 5268 1
= 16081 138
imp 16082 89
all 16083
imp 16084 89
+ 1164 1
= 16086 5268
imp 16087 89
all 16088
imp 16089 89
+ 5268 8
= 16091 138
spec 16088 8 1592
+ 1164 18
= 16094 5305
+ 10022 1
= 16094 16096
= 16094 1
+ 5 5331
+ 1 16099
+ 638 118
+ 10022 5358
= 1 16102
= 16102 1
+ 15827 5305
+ 15829 15751
= 16106 1
+ 1 5331
+ 5 16108
spec 32 5331 10490
+ 383 5305
+ 5 16111
+ 254 15751
+ 17 16113
= 16114 25
= 16113 1
+ 1 5268
+ 5 1164
= 16118 8
spec 10335 117 10336
refl 16117
law 16121
subst 16119 5268 5331 16120 16122
+ 681 8
+ 5 1708
= 16124 16125
all 16126
spec 34 383 1592
spec 16127 1 16128
spec 5296 117 16129
subst 16116 16117 16108 16123 16130
refl 16112
law 16132
subst 16115 16111 16108 16131 16133
+ 15829 1
+ 17 1633
= 16135 16136
spec 10133 383 10134
spec 16137 5305 16138
subst 16107 16112 16109 16134 16139
subst 16107 16109 16100 16110 16140
+ 15827 118
+ 15829 5358
= 16143 16135
refl 16142
law 16145
subst 16144 118 5305 15397 16146
+ 1 5358
= 16102 16148
refl 16101
law 16150
subst 16149 638 15827 15936 16151
subst 16104 16142 16105 16147 16152
subst 16104 16105 16100 16141 16153
subst 16103 16101 16100 16154 16151
+ 5331 13
+ 132 254
+ 16157 10184
= 16158 1
+ 1 15827
+ 117 16160
+ 5 15829
+ 132 16162
= 16163 1
+ 117 15827
+ 1 16165
+ 132 15829
+ 5 16167
= 16168 8
+ 132 25
= 16170 15737
spec 10632 5 10633
spec 16171 383 16172
refl 16166
law 16174
subst 16169 16165 16099 16173 16175
spec 5341 15827 10640
subst 16164 16166 16100 16176 16177
+ 383 13
+ 117 16179
+ 254 10184
+ 132 16181
= 16182 133
= 16181 1
+ 1 638
+ 5 10022
= 16186 8
refl 16185
law 16188
subst 16187 638 15827 15936 16189
spec 5296 5 16129
subst 16184 16185 16160 16190 16191
refl 16180
law 16193
subst 16183 16179 16160 16192 16194
+ 16157 1
+ 132 1633
= 16196 16197
+ 638 1
= 16199 10629
all 16200
spec 23 117 1592
spec 16201 383 16202
spec 16198 13 16203
subst 16159 16180 16161 16195 16204
subst 16159 16161 16100 16178 16205
+ 5331 8
+ 16157 18
= 16208 16196
refl 16207
law 16210
subst 16209 8 13 10432 16211
+ 1 18
= 16094 16213
refl 16091
law 16215
subst 16214 5268 5331 16120 16216
subst 16098 16207 16156 16212 16217
subst 16098 16156 16100 16206 16218
subst 16098 16100 16101 16155 16219
subst 16097 118 17 15818 16220
subst 16095 638 132 15808 16221
mp 16092 16093 16222
intro 16223
mp 16090 1592 16224
intro 16225
gen 16226
mp 121 1592 16227
intro 16228
dne 16229
mp 16085 1592 16230
intro 16231
gen 16232
mp 136 1592 16233
intro 16234
dne 16235
intro 16236
intro 16237
gen 16238
gen 16239
gen 16240
gen 16241
mp 150 16080 16242
intro 16243
= 5339 17
spec 15315 8 1592
+ 383 18
= 16247 1
= 16247 13
= 1 7638
subst 16250 5358 117 1592 7768
refl 117
law 16252
subst 11999 117 5358 16251 16253
+ 1 15751
+ 7638 5
= 1 16256
= 16256 1
+ 7952 5
= 16259 1
+ 5 8998
spec 32 132 10490
+ 17 638
= 16263 25
spec 5285 1 5286
refl 5340
law 16266
subst 16264 133 8998 16265 16267
+ 7952 1
+ 17 1278
= 16269 16270
spec 10133 132 10134
spec 16271 1 16272
subst 16260 5340 16261 16268 16273
subst 16260 16261 16255 16262 16274
= 16256 13
spec 5285 5 5286
refl 5359
law 16278
subst 16276 5358 15751 16277 16279
subst 16258 15760 16255 16275 16280
subst 16257 5359 16255 16281 16279
+ 132 13
+ 383 10184
= 16284 1
+ 5 7638
= 16286 8
refl 16148
law 16288
subst 16287 5358 15751 16277 16289
spec 5297 1 5298
spec 10631 5 16291
subst 16285 16148 16255 16290 16292
= 16247 1278
refl 5339
law 16295
subst 16294 8 13 10432 16296
subst 16248 16283 16255 16293 16297
subst 16248 16255 5359 16282 16298
subst 16249 5358 117 16254 16299
subst 16248 118 17 15818 16300
mp 16245 16246 16301
intro 16302
mp 15317 1592 16303
intro 16304
gen 16305
mp 121 1592 16306
intro 16307
dne 16308
mp 9689 1592 16309
intro 16310
gen 16311
mp 121 1592 16312
intro 16313
dne 16314
intro 16315
intro 16316
gen 16317
gen 16318
gen 16319
mp 131 16244 16320
intro 16321
= 12775 1
spec 111 0 1592
= 5050 1
subst 16325 5 1 1592 12779
mp 16323 16324 16326
intro 16327
intro 16328
gen 16329
gen 16330
mp 116 16322 16331
intro 16332
= 12800 198
spec 105 51 1592
= 1 6
subst 16336 198 227 12819 15548
subst 12804 227 198 16337 12802
mp 16334 16335 16338
intro 16339
gen 16340
mp 108 16333 16341
intro 16342
spec 100 1 1592
spec 3 1 1592
mp 3 16344 16345
intro 16346
gen 16347
mp 103 16343 16348
intro 16349
= 12805 1
spec 95 0 1592
mp 16351 16352 12809
intro 16353
gen 16354
mp 98 16350 16355
intro 16356
spec 90 1 1592
mp 56 16358 10775
intro 16359
gen 16360
mp 93 16357 16361
intro 16362
* 69 198
* 5 198
* 17 16365
= 16364 16366
imp 84 16367
all 16368
* 59 0
* 1 0
* 5 16371
= 16370 16372
ind 84
* 69 0
= 16375 1
* 5 0
= 15245 70
= 1 16377
mul0 1
law 16380
refl 16371
law 16382
subst 16379 16371 0 16381 16383
refl 16377
law 16385
subst 16378 0 16371 16384 16386
= 1 15245
mul0 5
law 16389
subst 16388 16377 0 16390 16386
subst 2170 16377 16372 16387 16391
mul0 59
law 16393
subst 16376 0 16372 16392 16394
mp 16373 16374 16395
* 512 6
= 16397 1
+ 82 69
* 512 5
+ 16400 512
= 16401 1
+ 83 69
+ 13475 512
= 16404 1
+ 59 5
* 17 16406
+ 69 17
* 117 16408
= 16409 429
* 17 6
= 1 16411
mulS 5 1
law 16413
refl 16365
law 16415
subst 16412 16365 16406 16414 16416
refl 16407
law 16418
subst 16410 16406 16365 16417 16419
= 1 16409
+ 69 1
* 117 16422
+ 13475 429
= 16423 16424
spec 11060 59 11061
spec 16425 5 16426
subst 16421 16407 16403 16427 16419
subst 16405 16407 16366 16420 16428
= 16401 12557
refl 16399
law 16431
subst 16430 82 83 1592 16432
subst 16402 16403 16366 16429 16433
mulS 69 1
law 16435
subst 16398 16399 16366 16434 16436
intro 16437
gen 16438
mp 16369 16396 16439
gen 16440
gen 16441
mp 87 16363 16442
intro 16443
+ 117 17
* 16445 5
= 16446 1
* 1 18
* 5 16445
= 16449 1
+ 1489 64
+ 1398 3174
= 16452 1
+ 70 64
+ 153 3174
= 16455 15202
spec 66 1 1592
spec 65 5 16457
refl 16454
law 16459
subst 16456 64 59 16458 16460
+ 1 3174
= 16452 16462
spec 65 17 16457
refl 16451
law 16465
subst 16463 1489 70 16464 16466
subst 16453 16454 77 16461 16467
* 5 118
+ 1398 59
= 16469 16470
spec 73 17 10279
spec 16471 5 16472
subst 16450 16451 77 16468 16473
* 16445 1
* 1 16445
= 16475 16476
spec 66 18 1592
spec 16477 1 16478
subst 16447 16448 77 16474 16479
gen 16480
gen 16481
gen 16482
mp 81 16444 16483
intro 16484
* 17 15572
* 17 198
+ 69 16487
= 16486 16488
imp 72 16489
all 16490
* 5 12805
+ 59 16377
= 16492 16493
ind 72
* 17 12775
= 16496 1
= 69 1
+ 59 0
+ 69 0
= 16500 16422
refl 16499
law 16502
subst 16501 0 16377 16391 16503
= 1 16500
add0 59
law 16506
subst 16505 16499 59 16507 16503
subst 16498 16499 16493 16504 16508
= 16496 70
refl 16492
law 16511
subst 16510 12805 1 12809 16512
subst 16497 59 16493 16509 16513
mp 16494 16495 16514
* 117 15586
= 16516 1
* 17 9
s 18
* 117 16519
= 16520 1
+ 68 17
* 117 18
+ 16523 117
= 16524 1
+ 71 17
+ 512 153
+ 16527 117
= 16528 1
+ 70 17
+ 69 16530
+ 153 117
+ 512 16532
+ 512 1
= 16533 16534
* 117 6
= 1 16536
mulS 17 1
law 16538
refl 16487
law 16540
subst 16537 16487 16530 16539 16541
refl 16531
law 16543
subst 16535 16530 16487 16542 16544
+ 16527 1
+ 512 15202
= 16546 16547
+ 4925 5
+ 16549 1
+ 4925 8
= 16550 16551
all 16552
spec 23 69 1592
spec 16553 70 16554
spec 16548 17 16555
subst 16529 16531 16488 16545 16556
= 16524 5305
refl 16522
law 16559
subst 16558 68 71 1592 16560
subst 16525 16526 16488 16557 16561
mulS 17 8
law 16563
subst 16521 16522 16488 16562 16564
= 16516 429
addS 5 1
law 16567
refl 16486
law 16569
subst 16566 15572 9 16568 16570
subst 16517 16518 16488 16565 16571
intro 16572
gen 16573
mp 16491 16515 16574
gen 16575
gen 16576
mp 75 16485 16577
intro 16578
= 16365 14335
imp 65 16580
all 16581
= 16371 48
ind 65
= 16377 1
* 0 5
= 1 16586
spec 49 1 1592
refl 48
law 16589
subst 16587 48 0 16588 16590
subst 16585 0 48 16591 16381
mp 16583 16584 16592
= 16411 1
= 16408 1
+ 64 5
* 6 17
= 1 16597
spec 62 1 1592
spec 61 5 16599
refl 14335
law 16601
subst 16598 14335 16596 16600 16602
= 16408 42
refl 16406
law 16605
subst 16604 59 64 1592 16606
subst 16595 16596 14335 16603 16607
subst 16594 16406 14335 16608 16414
intro 16609
gen 16610
mp 16582 16593 16611
gen 16612
mp 67 16579 16613
intro 16614
* 6 198
+ 16365 198
= 16616 16617
imp 61 16618
all 16619
+ 16371 0
= 14459 16621
ind 61
= 14463 1
+ 16377 0
= 1 16625
add0 16371
law 16627
refl 16621
law 16629
subst 16626 16621 16371 16628 16630
subst 2170 16371 16621 16631 16384
subst 16624 0 16621 16632 14467
mp 16622 16623 16633
* 173 6
= 16635 1
+ 13028 173
= 16637 1
+ 60 6
+ 69 5
+ 16640 173
= 16641 1
+ 60 5
s 16643
+ 16640 17
s 16645
= 16646 1
+ 16406 1
s 16648
+ 16408 5
s 16650
= 16651 1
+ 16406 198
+ 16408 6
= 16654 15574
refl 16653
law 16656
subst 16655 16406 16365 16417 16657
= 1 16654
addS 16406 1
law 16660
subst 16659 16653 16649 16661 16657
subst 16652 16653 16617 16658 16662
= 16646 198
+ 16640 1
+ 16422 5
= 16665 16666
+ 608 1
+ 16534 5
= 16668 16669
all 16670
spec 29 59 1592
spec 16671 1 16672
spec 16667 5 16673
refl 16644
law 16675
subst 16664 16643 16648 16674 16676
subst 16647 16649 16617 16663 16677
addS 60 5
law 16679
subst 16642 16644 16617 16678 16680
= 16637 15578
subst 16682 58 60 1592 14587
subst 16638 16639 16617 16681 16683
mulS 6 1
law 16685
subst 16636 14585 16617 16684 16686
intro 16687
gen 16688
mp 16620 16634 16689
gen 16690
mp 63 16615 16691
intro 16692
* 51 198
= 16694 198
imp 56 16695
all 16696
* 51 0
= 16698 0
ind 56
mul0 51
law 16701
mp 16699 16700 16702
* 51 6
= 16704 1
+ 55 51
+ 239 51
= 16707 1
+ 55 0
s 16709
+ 239 0
s 16711
= 16712 1
s 55
= 240 198
refl 16714
law 16716
subst 16715 55 1 1592 16717
= 16712 198
add0 55
law 16720
refl 16710
law 16722
subst 16719 16709 55 16721 16723
subst 16713 16714 198 16718 16724
addS 55 0
law 16726
subst 16708 16710 198 16725 16727
mulS 51 1
law 16729
subst 16705 16706 198 16728 16730
intro 16731
gen 16732
mp 16697 16703 16733
mp 57 16693 16734
intro 16735
= 10226 1
+ 16371 1
+ 16377 5
= 16739 1
= 16739 13
refl 16738
law 16742
subst 16741 16371 0 16381 16743
subst 16740 2 1 16345 16744
mulS 1 0
law 16746
subst 16737 16738 1 16745 16747
gen 16748
mp 54 16736 16749
intro 16750
* 0 198
= 16752 0
imp 49 16753
all 16754
* 0 0
= 16756 0
ind 49
mul0 0
law 16759
mp 16757 16758 16760
* 0 6
= 16762 1
+ 48 0
+ 16586 0
= 16765 1
add0 48
law 16767
subst 16766 48 0 1592 16768
mulS 0 1
law 16770
subst 16763 16764 0 16769 16771
intro 16772
gen 16773
mp 16755 16761 16774
mp 50 16751 16775
intro 16776
= 118 25
imp 16778 5742
= 133 8
= 132 5
imp 16780 16781
all 16782
spec 40 17 1592
spec 16783 5 16784
spec 16779 1 16785
= 140 1
= 15634 1
spec 14 5 12801
subst 16788 13 8 16789 1592
subst 16787 42 8 16790 15670
mp 36 16786 16791
intro 16792
gen 16793
gen 16794
gen 16795
mp 47 16777 16796
intro 16797
+ 17 198
= 16799 15572
imp 16800 37
imp 38 16801
all 16802
= 12775 12805
imp 16804 109
ind 38
subst 16325 12805 1 12809 1592
subst 3399 12775 1 16807 15591
intro 16808
mp 16805 16806 16809
= 15629 9
inj 25 8
law 16812
+ 117 6
= 16814 1
subst 16815 15572 9 16568 1592
= 1 16814
addS 17 1
law 16818
refl 16799
law 16820
subst 16817 16799 15629 16819 16821
subst 15632 16799 9 16816 16822
mp 16811 16813 16823
mp 36 1592 16824
intro 16825
intro 16826
gen 16827
mp 16803 16810 16828
gen 16829
gen 16830
mp 41 16798 16831
intro 16832
+ 117 18
= 16834 1
+ 16445 5
= 16836 1
+ 10184 1
+ 17 117
+ 16839 1
= 16840 10911
spec 10133 17 10134
spec 16841 1 16842
= 16836 13
spec 5306 5 5307
refl 19
law 16846
subst 16844 18 10184 16845 16847
subst 16837 16838 31 16843 16848
= 1 16836
+ 16445 1
= 16851 10910
spec 5361 5 5362
spec 16852 1 16853
subst 16850 19 20 16854 16847
subst 16835 19 31 16849 16855
gen 16856
gen 16857
gen 16858
mp 35 16833 16859
intro 16860
+ 17 13
+ 140 17
= 1 16863
spec 5361 1 5362
spec 10132 5 16865
refl 26
law 16867
subst 16864 26 16862 16866 16868
= 16834 118
refl 20
law 16871
subst 16870 8 13 10432 16872
subst 16835 16862 26 16869 16873
subst 16837 20 26 16874 16854
gen 16875
gen 16876
gen 16877
mp 30 16861 16878
intro 16879
+ 18 198
+ 17 15572
= 16881 16882
imp 21 16883
all 16884
+ 8 0
+ 5 12805
= 16886 16887
ind 21
+ 18 0
= 16890 1
= 18 25
= 1 12775
refl 12805
law 16894
subst 16893 12805 1 12809 16895
refl 8
law 16897
subst 16892 1 12805 16896 16898
add0 8
law 16900
subst 16891 8 16887 16899 16901
mp 16888 16889 16902
+ 16445 6
= 16904 1
s 19
s 16836
= 16907 1
s 20
s 16834
= 16910 1
+ 17 9
+ 117 16519
= 16913 118
= 1 15586
subst 16915 15572 9 16568 15602
refl 16912
law 16917
subst 16914 9 15572 16916 16918
= 1 16913
addS 17 8
law 16921
subst 16920 16912 16909 16922 16918
subst 16911 16912 16882 16919 16923
= 16907 198
refl 16906
law 16926
subst 16925 19 20 1592 16927
subst 16908 16909 16882 16924 16928
addS 18 1
law 16930
subst 16905 16906 16882 16929 16931
intro 16932
gen 16933
mp 16885 16903 16934
gen 16935
gen 16936
mp 24 16880 16937
intro 16938
= 15572 12747
imp 14 16940
all 16941
= 12805 2
ind 14
+ 0 5
= 1 16945
refl 2
law 16947
subst 16946 2 1 16345 16948
subst 16323 1 2 16949 12809
mp 16943 16944 16950
= 16519 1
s 13
= 1 12750
spec 11 1 1592
spec 10 5 16955
subst 16954 12747 16953 16956 12821
= 16519 198
refl 9
law 16959
subst 16958 8 13 1592 16960
subst 16952 16953 12747 16957 16961
subst 15587 9 12747 16962 16568
intro 16963
gen 16964
mp 16942 16951 16965
gen 16966
mp 16 16939 16967
intro 16968
+ 6 198
s 15572
= 16970 16971
imp 10 16972
all 16973
+ 198 0
= 16975 12806
ind 10
+ 6 0
= 16978 1
subst 15526 1 12805 16896 15548
add0 198
law 16981
subst 16979 198 12806 16980 16982
mp 16976 16977 16983
+ 173 6
= 16985 1
s 7
s 12753
= 16988 1
s 9
s 16519
= 16991 198
refl 16990
law 16993
subst 16992 9 15572 16916 16994
= 16988 198
refl 16987
law 16997
subst 16996 7 9 1592 16998
subst 16989 16990 16971 16995 16999
addS 6 1
law 17001
subst 16986 16987 16971 17000 17002
intro 17003
gen 17004
mp 16974 16984 17005
gen 17006
mp 12 16969 17007
intro 17008
+ 0 198
= 17010 198
imp 3 17011
all 17012
+ 0 0
= 17014 0
ind 3
add0 0
law 17017
mp 17015 17016 17018
+ 0 6
= 17020 1
s 2
s 16945
= 17023 198
refl 17022
law 17025
subst 17024 2 1 1592 17026
addS 0 1
law 17028
subst 17021 17022 198 17027 17029
intro 17030
gen 17031
mp 17013 17019 17032
mp 4 17009 17033"
run_cmd PadicLogMeta.Checked.install ``target ``certificate `PadicLogReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ PadicLogKernel.Derives .pa [] target :=
  (PadicLogKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : PadicLogKernel.Env) : PadicLogKernel.Holds ρ target :=
  PadicLogKernel.accept_sound verified ρ
theorem paConsistent : ¬ PadicLogKernel.Derives .pa [] .bot := PadicLogKernel.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → (((n1 = 0) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → ((∀ n6 : Nat, ((((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → (((((n1 = 0) → (n2 = 0)) → (((((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n7 * n6) = n1) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n0) → False)) → False) → (((n1 = 0) → False) → (((∀ n7 : Nat, (((n0 * n7) = n6) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → False) → (n2 = 0)) → False)) → False) → ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n1 = 0) → (n3 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((n6 + n7) = n1) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n1) + n7) = (n6 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ n2)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n3 = n2) → ((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n5) → False)) → False)) → ((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n5) → False)) → False) → (n3 = n2)) → False)) → False))))))))))))) :=
  PadicLogKernel.export_negative verified PadicLogKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → (((n1 = 0) → False) → (((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → (∃ n6 : Nat, (((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n2 = 0)) ∧ (((n1 = 0) → (n2 = 0)) ∧ ((∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n7)))))))) ∧ ((n7 * n6) = n1))) ∧ ((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n0)) → (((n1 = 0) → False) → ((∃ n7 : Nat, ((n0 * n7) = n6)) → False)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → False) → (n2 = 0))) → ((((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n1 = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n1)) → (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ ((∃ n7 : Nat, ((n6 + n7) = n1)) ∧ (∃ n7 : Nat, (((Nat.succ n1) + n7) = (n6 * n0)))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ n2))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n7))) + n5)))))))) → (((n3 = n2) → (∃ n6 : Nat, (((Nat.succ n1) + n6) = n5))) ∧ ((∃ n6 : Nat, (((Nat.succ n1) + n6) = n5)) → (n3 = n2))))))))))))))) :=
  PadicLogKernel.export_correct verified PadicLogKernel.emptyEnv em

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
end PadicLogReplay
