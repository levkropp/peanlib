-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact ADECrossReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace ADECrossKernel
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

end ADECrossKernel



namespace ADECrossKernel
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

end ADECrossKernel



namespace ADECrossKernel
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

end ADECrossKernel



namespace ADECrossKernel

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

end ADECrossKernel



namespace ADECrossKernel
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

end ADECrossKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace ADECrossKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``ADECrossKernel.Term.var
  | "z" => some ``ADECrossKernel.Term.zero
  | "s" => some ``ADECrossKernel.Term.succ
  | "+" => some ``ADECrossKernel.Term.add
  | "*" => some ``ADECrossKernel.Term.mul
  | "bot" => some ``ADECrossKernel.Form.bot
  | "=" => some ``ADECrossKernel.Form.eq
  | "in" => some ``ADECrossKernel.Form.mem
  | "imp" => some ``ADECrossKernel.Form.imp
  | "all" => some ``ADECrossKernel.Form.allN
  | "allS" => some ``ADECrossKernel.Form.allS
  | "refl" => some ``ADECrossKernel.Law.refl
  | "inj" => some ``ADECrossKernel.Law.injective
  | "nz" => some ``ADECrossKernel.Law.nonzero
  | "add0" => some ``ADECrossKernel.Law.addZero
  | "addS" => some ``ADECrossKernel.Law.addSucc
  | "mul0" => some ``ADECrossKernel.Law.mulZero
  | "mulS" => some ``ADECrossKernel.Law.mulSucc
  | "?" => some ``ADECrossKernel.Proof.hole
  | "hyp" => some ``ADECrossKernel.Proof.hyp
  | "law" => some ``ADECrossKernel.Proof.law
  | "intro" => some ``ADECrossKernel.Proof.intro
  | "mp" => some ``ADECrossKernel.Proof.app
  | "dne" => some ``ADECrossKernel.Proof.dne
  | "gen" => some ``ADECrossKernel.Proof.genN
  | "genS" => some ``ADECrossKernel.Proof.genS
  | "spec" => some ``ADECrossKernel.Proof.specN
  | "specS" => some ``ADECrossKernel.Proof.specS
  | "subst" => some ``ADECrossKernel.Proof.subst
  | "ind" => some ``ADECrossKernel.Proof.ind
  | "comp" => some ``ADECrossKernel.Proof.comp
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

end ADECrossKernel.Export



namespace ADECrossMeta.Direct
open ADECrossKernel Lean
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
  | term (t : ADECrossKernel.Term)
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

def termM : ADECrossKernel.Term → M Expr
  | .var n => do aM ``ADECrossKernel.Term.var #[← natM n]
  | .zero => cM ``ADECrossKernel.Term.zero
  | .succ x => do aM ``ADECrossKernel.Term.succ #[← termM x]
  | .add x y => do aM ``ADECrossKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``ADECrossKernel.Term.mul #[← termM x,← termM y]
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

end ADECrossMeta.Direct

open ADECrossKernel Lean
namespace ADECrossMeta.Checked
open ADECrossMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (ADECrossKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : ADECrossKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : ADECrossKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end ADECrossMeta.Checked

namespace ADECrossMeta.Checked
open ADECrossKernel Lean Direct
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
end ADECrossMeta.Checked



namespace ADECrossReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : ADECrossKernel.Form :=
  peanis_table% "v n3
v n0
+ 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
+ 3 1
v n1
= 9 10
imp 11 5
all 12
imp 13 5
* 0 3
* 15 10
s 16
+ 17 1
* 0 10
+ 15 19
* 3 10
+ 20 21
= 18 22
imp 23 5
all 24
imp 25 5
s 0
+ 27 1
z
s 29
s 30
s 31
= 28 32
imp 33 5
all 34
imp 35 5
imp 26 36
imp 14 37
imp 8 38
all 39
all 40
all 41
* 31 3
* 43 10
s 44
+ 45 1
* 31 10
+ 43 47
+ 48 21
= 46 49
imp 50 5
all 51
imp 52 5
s 3
+ 54 1
s 32
= 55 56
imp 57 5
all 58
imp 59 5
imp 53 60
imp 14 61
all 62
all 63
* 31 32
* 65 10
s 66
+ 67 1
+ 65 47
* 32 10
+ 69 70
= 68 71
imp 72 5
all 73
imp 74 5
s 10
+ 76 1
s 56
s 78
= 77 79
imp 80 5
all 81
imp 82 5
imp 75 83
all 84
+ 30 1
v n9
= 86 87
imp 88 5
all 89
imp 90 5
v n8
= 86 92
imp 93 5
all 94
imp 95 5
v n7
= 86 97
imp 98 5
all 99
imp 100 5
v n4
= 86 102
imp 103 5
all 104
imp 105 5
= 86 10
imp 107 5
all 108
imp 109 5
v n5
v n6
* 97 112
* 111 113
+ 97 112
* 115 0
* 102 113
+ 116 117
= 114 118
* 92 0
* 3 120
* 102 92
* 122 1
+ 121 123
* 10 120
* 111 92
+ 0 126
* 127 1
+ 125 128
= 124 129
+ 10 3
s 131
+ 132 1
= 133 0
imp 134 5
all 135
imp 136 5
* 87 92
* 138 97
s 139
+ 140 1
* 87 97
+ 138 142
* 92 97
+ 143 144
= 141 145
imp 146 5
all 147
imp 148 5
imp 137 149
imp 130 150
imp 119 151
imp 110 152
imp 106 153
imp 101 154
imp 96 155
imp 91 156
all 157
all 158
all 159
all 160
all 161
all 162
all 163
all 164
all 165
imp 166 5
imp 85 167
imp 168 5
imp 169 5
imp 64 170
imp 171 5
imp 172 5
imp 42 173
imp 174 5"
noncomputable def certificate : ADECrossKernel.Proof :=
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
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
+ 122 17
+ 128 1
+ 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
+ 130 1
= 154 18
imp 155 89
all 156
imp 157 89
imp 158 112
all 159
all 160
all 161
s 17
+ 163 1
= 164 6
imp 165 89
all 166
imp 167 89
imp 103 168
all 169
all 170
= 7 5
imp 172 89
all 173
imp 174 89
imp 175 89
all 176
= 1 0
imp 178 89
s 1
= 5 180
imp 181 89
all 182
imp 183 89
imp 179 184
all 185
imp 103 89
= 8 17
imp 188 89
all 189
imp 190 89
imp 187 191
all 192
all 193
imp 99 89
= 164 5
imp 196 89
all 197
imp 198 89
imp 195 199
imp 103 200
all 201
all 202
= 7 17
imp 204 89
all 205
imp 206 89
imp 187 207
all 208
all 209
imp 199 89
imp 211 191
all 212
all 213
* 107 17
* 215 5
s 216
+ 217 1
+ 215 143
+ 219 69
= 218 220
imp 221 89
all 222
imp 223 89
s 107
+ 225 1
s 51
s 227
= 226 228
imp 229 89
all 230
imp 231 89
imp 224 232
imp 103 233
imp 112 234
all 235
all 236
all 237
* 227 17
* 239 5
s 240
+ 241 1
* 227 5
+ 239 243
+ 244 69
= 242 245
imp 246 89
all 247
imp 248 89
s 228
= 164 250
imp 251 89
all 252
imp 253 89
imp 249 254
imp 103 255
all 256
all 257
* 227 228
* 259 5
s 260
+ 261 1
+ 259 243
* 228 5
+ 263 264
= 262 265
imp 266 89
all 267
imp 268 89
s 250
s 270
= 7 271
imp 272 89
all 273
imp 274 89
imp 269 275
all 276
s 143
+ 278 1
= 279 69
imp 280 89
all 281
imp 282 89
= 226 17
imp 284 89
all 285
imp 286 89
imp 283 287
all 288
all 289
all 290
s 130
+ 292 1
= 293 18
imp 294 89
all 295
imp 296 89
imp 297 287
all 298
all 299
all 300
s 122
+ 302 1
= 303 107
imp 304 89
all 305
imp 306 89
+ 51 1
= 308 17
imp 309 89
all 310
imp 311 89
s 141
+ 313 1
= 314 143
imp 315 89
all 316
imp 317 89
imp 103 318
imp 312 319
imp 307 320
all 321
all 322
all 323
all 324
= 308 5
imp 326 89
all 327
imp 328 89
= 308 69
imp 330 89
all 331
imp 332 89
imp 329 333
imp 312 334
all 335
all 336
v n9
= 308 338
imp 339 89
all 340
imp 341 89
v n8
= 308 343
imp 344 89
all 345
imp 346 89
v n7
= 308 348
imp 349 89
all 350
imp 351 89
= 308 122
imp 353 89
all 354
imp 355 89
v n5
v n6
* 348 358
* 357 359
+ 348 358
* 361 107
* 122 359
+ 362 363
= 360 364
* 343 107
* 17 366
* 122 343
* 368 1
+ 367 369
* 5 366
* 357 343
+ 107 372
* 373 1
+ 371 374
= 370 375
+ 5 17
s 377
+ 378 1
= 379 107
imp 380 89
all 381
imp 382 89
* 338 343
* 384 348
s 385
+ 386 1
* 338 348
+ 384 388
* 343 348
+ 389 390
= 387 391
imp 392 89
all 393
imp 394 89
imp 383 395
imp 376 396
imp 365 397
imp 329 398
imp 356 399
imp 352 400
imp 347 401
imp 342 402
all 403
all 404
all 405
all 406
all 407
all 408
all 409
all 410
all 411
imp 412 89
imp 277 413
imp 414 89
imp 415 89
imp 258 416
imp 417 89
hyp
mp 238 419 419
mp 258 419 419
mp 277 419 419
mp 412 422 419
intro 423
mp 415 421 424
intro 425
mp 418 420 426
intro 427
intro 428
v n10
* 430 338
* 431 343
s 432
+ 433 1
= 434 5
imp 435 89
all 436
imp 437 89
* 343 361
+ 359 439
* 343 358
+ 390 441
+ 442 359
+ 343 348
* 338 444
+ 390 445
= 446 1
* 358 348
* 358 343
* 348 343
+ 449 450
+ 448 451
= 1 391
= 391 1
+ 451 448
* 348 338
* 343 338
+ 456 457
+ 458 450
= 459 1
+ 448 450
+ 449 461
+ 450 1
+ 456 463
+ 456 1
+ 450 465
= 464 466
* 343 430
+ 468 8
+ 468 1
+ 5 470
= 469 471
all 472
spec 34 449 419
spec 473 448 474
spec 467 450 475
+ 450 448
+ 449 477
+ 457 450
+ 456 479
= 480 465
+ 457 1
+ 1 457
= 482 483
spec 15 450 419
spec 484 448 485
refl 478
law 487
subst 481 477 461 486 488
+ 458 1
+ 456 482
= 490 491
+ 468 5
+ 493 1
= 494 469
all 495
spec 23 449 419
spec 496 450 497
spec 492 448 498
subst 460 478 462 489 499
subst 460 462 452 476 500
+ 451 359
+ 458 390
= 503 490
* 343 1
* 1 343
= 505 506
spec 66 348 419
spec 507 358 508
refl 502
law 510
subst 504 359 448 509 511
+ 1 390
= 391 513
= 389 1
+ 450 449
spec 484 449 485
+ 450 441
+ 457 388
= 519 482
* 338 1
* 1 338
= 521 522
spec 66 343 419
spec 523 358 524
refl 518
law 526
subst 520 441 449 525 527
+ 1 388
= 389 529
spec 523 348 524
refl 442
law 532
subst 530 390 450 531 533
subst 515 518 516 528 534
subst 515 516 451 517 535
refl 443
law 537
subst 514 442 451 536 538
subst 454 502 455 512 539
subst 454 455 452 501 540
subst 453 443 452 541 538
+ 448 439
+ 450 445
= 544 463
= 445 1
+ 358 348
* 343 547
+ 348 343
* 338 549
= 550 1
+ 441 390
+ 388 384
= 553 1
+ 449 390
+ 456 384
= 556 465
refl 555
law 558
subst 557 390 450 531 559
+ 1 384
= 553 561
refl 552
law 563
subst 562 441 449 525 564
subst 554 555 451 560 565
+ 348 1
* 338 567
+ 388 521
= 568 569
* 430 8
* 430 5
* 430 1
+ 572 573
= 571 574
all 575
spec 74 343 419
spec 576 358 577
spec 570 348 578
subst 551 552 451 566 579
= 445 521
+ 343 1
+ 1 343
= 582 583
spec 15 348 419
spec 584 358 585
refl 439
law 587
subst 581 361 547 586 588
subst 546 548 451 580 589
refl 543
law 591
subst 545 439 451 590 592
+ 1 445
= 446 594
refl 440
law 596
subst 595 359 448 509 597
subst 447 543 452 593 598
subst 447 452 443 542 599
+ 338 343
* 430 601
+ 384 602
= 7 603
imp 604 89
all 605
imp 606 89
* 343 359
* 390 358
= 1 385
= 385 1
* 358 450
* 338 390
= 1 613
= 613 1
* 343 448
* 338 450
= 617 1
* 358 390
* 348 384
* 348 1
= 620 621
refl 619
law 623
subst 622 390 450 531 624
* 449 348
* 456 1
* 348 521
= 627 628
* 343 5
* 630 1
* 343 59
= 631 632
all 633
spec 86 358 419
spec 634 343 635
spec 629 348 636
* 441 348
* 388 343
= 639 506
refl 638
law 641
subst 640 441 449 525 642
= 1 639
* 388 1
* 338 621
= 645 646
* 572 1
* 430 59
= 648 649
all 650
spec 86 343 419
spec 651 358 652
spec 647 348 653
subst 644 638 616 654 642
subst 618 638 626 643 655
subst 618 626 619 637 656
subst 618 619 612 625 657
= 613 521
refl 608
law 660
subst 659 359 448 509 661
subst 615 616 612 658 662
subst 614 608 612 663 661
* 450 358
* 457 348
= 666 1
* 348 449
* 343 456
= 669 1
* 448 343
* 450 1
* 348 505
= 672 673
spec 634 348 635
spec 674 343 675
* 359 343
* 390 338
= 678 522
refl 677
law 680
subst 679 359 448 509 681
= 1 678
* 390 1
* 343 621
= 684 685
* 338 5
* 687 1
* 338 59
= 688 689
all 690
spec 86 348 419
spec 691 358 692
spec 686 343 693
subst 683 677 668 694 681
subst 670 677 671 682 695
subst 670 671 612 676 696
* 348 441
* 343 388
= 699 505
refl 698
law 701
subst 700 441 449 525 702
* 457 1
* 343 521
= 704 705
spec 691 343 692
spec 706 358 707
subst 667 698 668 703 708
subst 667 668 612 697 709
* 1 348
= 385 711
refl 609
law 713
subst 712 390 450 531 714
subst 611 665 612 710 715
subst 611 612 608 664 716
subst 610 609 608 717 714
* 122 5
* 613 719
s 720
+ 721 1
* 446 719
= 722 723
imp 724 89
all 725
imp 726 89
* 430 384
* 728 5
s 729
+ 730 1
* 603 5
= 731 732
imp 733 89
all 734
imp 735 89
s 728
+ 737 1
= 738 603
imp 739 89
all 740
imp 741 89
imp 736 742
* 107 1
v n11
* 745 431
* 746 5
s 747
+ 748 1
= 749 69
imp 750 89
all 751
imp 752 89
s 746
+ 754 1
= 755 17
imp 756 89
all 757
imp 758 89
imp 753 759
all 760
spec 290 608 419
spec 761 440 762
spec 743 744 763
* 357 17
* 728 765
s 766
+ 767 1
= 768 5
imp 769 89
all 770
imp 771 89
* 744 440
* 440 744
* 719 446
= 775 1
* 107 448
* 1 777
* 107 449
* 1 779
* 107 450
* 1 781
+ 780 782
+ 778 783
= 1 723
= 723 1
* 1 107
* 452 787
+ 450 458
* 5 122
* 789 790
= 791 1
* 448 787
* 451 787
+ 793 794
* 450 790
* 458 790
+ 796 797
= 798 1
+ 778 794
* 122 450
* 5 801
+ 802 797
+ 802 1
= 803 804
= 797 1
* 449 787
* 450 787
+ 807 808
* 456 790
* 457 790
+ 810 811
= 812 1
+ 780 808
* 122 456
* 5 815
+ 816 811
+ 816 1
= 817 818
= 811 1
* 107 343
* 1 821
* 348 822
* 122 338
* 5 824
* 343 825
= 826 1
* 348 821
* 1 828
* 343 824
* 5 830
= 831 59
= 830 1
* 107 348
* 834 343
* 122 505
= 369 836
* 357 5
* 838 1
* 357 59
= 839 840
all 841
spec 86 107 419
spec 842 348 843
spec 837 343 844
* 348 107
* 846 343
* 343 122
* 848 338
= 849 522
spec 507 107 508
refl 847
law 852
subst 850 846 834 851 853
= 1 849
* 848 1
* 122 1
* 343 857
= 856 858
spec 691 107 692
spec 859 343 860
subst 855 847 828 861 853
subst 833 847 835 854 862
subst 833 835 781 845 863
refl 829
law 865
subst 832 828 781 864 866
* 711 821
* 5 343
* 869 1
* 5 505
= 870 871
spec 86 1 419
spec 85 348 873
spec 872 821 874
* 621 821
* 630 824
* 1 824
= 877 878
spec 507 1 508
refl 876
law 881
subst 879 621 711 880 882
= 1 877
spec 691 1 692
spec 633 821 885
subst 884 876 823 886 882
subst 827 876 868 883 887
subst 827 868 829 875 888
subst 827 829 782 867 889
* 343 787
* 348 891
* 338 790
* 343 893
= 894 505
= 893 1
* 1 366
* 338 122
* 5 898
= 899 59
spec 523 107 524
refl 897
law 902
subst 900 366 821 901 903
* 506 107
* 5 338
* 906 1
* 5 521
= 907 908
spec 85 343 873
spec 909 107 910
* 505 107
* 687 122
* 1 122
= 913 914
spec 523 1 524
refl 912
law 917
subst 915 505 506 916 918
= 1 913
spec 651 1 652
spec 690 107 921
subst 920 912 891 922 918
subst 896 912 905 919 923
subst 896 905 897 911 924
subst 896 897 822 904 925
refl 892
law 927
subst 895 891 822 926 928
spec 706 787 707
subst 820 892 823 929 930
subst 820 823 782 890 931
refl 814
law 933
subst 819 808 782 932 934
+ 1 811
= 812 936
= 810 1
* 358 822
* 348 825
= 940 1
* 358 821
* 1 942
* 348 824
* 5 944
= 945 59
= 944 1
* 107 358
* 948 343
* 122 348
* 950 1
* 122 621
= 951 952
spec 842 358 843
spec 953 343 954
* 358 107
* 956 343
* 348 122
* 958 338
= 959 522
= 621 711
spec 66 358 419
spec 961 107 962
refl 957
law 964
subst 960 956 948 963 965
= 1 959
* 958 1
* 348 857
= 968 969
spec 634 107 635
spec 970 343 971
subst 967 957 942 972 965
subst 947 957 949 966 973
subst 947 949 779 955 974
refl 943
law 976
subst 946 942 779 975 977
* 1 358
* 979 821
* 5 348
* 981 1
* 5 621
= 982 983
spec 85 358 873
spec 984 821 985
* 358 1
* 987 821
* 348 5
* 989 824
= 990 878
spec 961 1 962
refl 988
law 993
subst 991 987 979 992 994
= 1 990
* 989 1
* 348 59
= 997 998
spec 634 1 635
spec 999 821 1000
subst 996 988 939 1001 994
subst 941 988 980 995 1002
subst 941 980 943 986 1003
subst 941 943 780 978 1004
* 358 891
* 348 893
= 1007 621
refl 1006
law 1009
subst 1008 891 822 926 1010
spec 629 787 636
subst 938 1006 939 1011 1012
subst 938 939 780 1005 1013
refl 809
law 1015
subst 937 807 780 1014 1016
subst 813 814 783 935 1017
* 458 1
+ 627 704
= 1019 1020
* 493 1
* 468 1
+ 1023 59
= 1022 1024
all 1025
spec 80 449 419
spec 1026 450 1027
spec 1021 787 1028
subst 806 809 783 1018 1029
refl 800
law 1031
subst 805 794 783 1030 1032
+ 1 797
= 798 1034
= 796 1
* 1 834
* 358 1037
* 5 368
* 348 1039
= 1040 1
* 358 834
* 1 1042
* 348 368
* 5 1044
= 1045 59
= 1044 1
* 948 348
spec 953 348 954
* 956 348
* 958 343
= 1051 506
refl 1050
law 1053
subst 1052 956 948 963 1054
= 1 1051
spec 970 348 971
subst 1056 1050 1042 1057 1054
subst 1047 1050 1048 1055 1058
subst 1047 1048 777 1049 1059
refl 1043
law 1061
subst 1046 1042 777 1060 1062
* 979 834
spec 984 834 985
* 987 834
* 989 368
* 1 368
= 1067 1068
refl 1066
law 1070
subst 1069 987 979 992 1071
= 1 1067
spec 999 834 1000
subst 1073 1066 1038 1074 1071
subst 1041 1066 1064 1072 1075
subst 1041 1064 1043 1065 1076
subst 1041 1043 778 1063 1077
* 348 787
* 358 1079
* 343 790
* 348 1081
= 1082 621
= 1081 1
* 1 846
* 5 848
= 1086 59
refl 1085
law 1088
subst 1087 846 834 851 1089
* 711 107
spec 872 107 874
* 621 107
* 630 122
= 1094 914
refl 1093
law 1096
subst 1095 621 711 880 1097
= 1 1094
spec 633 107 885
subst 1099 1093 1079 1100 1097
subst 1084 1093 1091 1098 1101
subst 1084 1091 1085 1092 1102
subst 1084 1085 1037 1090 1103
refl 1080
law 1105
subst 1083 1079 1037 1104 1106
spec 674 787 675
subst 1036 1080 1038 1107 1108
subst 1036 1038 778 1078 1109
refl 795
law 1111
subst 1035 793 778 1110 1112
subst 799 800 784 1033 1113
* 789 1
+ 672 1019
= 1115 1116
+ 457 5
* 1118 1
+ 704 59
= 1119 1120
all 1121
spec 80 448 419
spec 1122 451 1123
spec 1117 787 1124
subst 792 795 784 1114 1125
* 452 744
* 789 719
= 1128 1115
= 857 914
spec 66 107 419
spec 1130 1 1131
refl 1127
law 1133
subst 1129 744 787 1132 1134
* 1 719
= 723 1136
refl 774
law 1138
subst 1137 440 452 599 1139
subst 786 1127 788 1135 1140
subst 786 788 784 1126 1141
subst 785 774 784 1142 1139
* 787 452
* 790 789
= 1145 1
* 787 448
* 787 451
+ 1147 1148
* 790 450
* 790 458
+ 1150 1151
= 1152 1
+ 778 1148
+ 802 1151
= 1155 804
= 1151 1
* 787 449
* 787 450
+ 1158 1159
* 790 456
* 790 457
+ 1161 1162
= 1163 1
+ 780 1159
+ 816 1162
= 1166 818
* 790 1
* 5 857
= 1168 1169
spec 85 107 873
spec 1170 450 1171
refl 1165
law 1173
subst 1167 1159 782 1172 1174
+ 1 1162
= 1163 1176
spec 1170 449 1171
refl 1160
law 1179
subst 1177 1158 780 1178 1180
subst 1164 1165 783 1175 1181
* 790 465
+ 1161 1168
= 1183 1184
* 17 357
* 1186 8
* 1186 5
* 1186 1
+ 1188 1189
= 1187 1190
all 1191
spec 74 787 419
spec 1192 449 1193
spec 1185 450 1194
subst 1157 1160 783 1182 1195
refl 1154
law 1197
subst 1156 1148 783 1196 1198
+ 1 1151
= 1152 1200
spec 1170 448 1171
refl 1149
law 1203
subst 1201 1147 778 1202 1204
subst 1153 1154 784 1199 1205
* 790 463
+ 1150 1168
= 1207 1208
spec 1192 448 1193
spec 1209 451 1210
subst 1146 1149 784 1206 1211
* 787 440
* 790 446
= 1214 1168
refl 1213
law 1216
subst 1215 440 452 599 1217
* 1 446
= 775 1219
refl 773
law 1221
subst 1220 744 787 1132 1222
subst 776 1213 1144 1218 1223
subst 776 1144 784 1212 1224
subst 776 784 774 1143 1225
* 765 603
= 7 1227
imp 1228 89
all 1229
imp 1230 89
* 744 608
* 608 744
= 1 720
= 720 1
* 107 612
* 1 1236
* 719 613
= 1 1238
= 1238 1
* 787 612
spec 1170 612 1171
* 787 608
* 790 613
= 1244 1168
refl 1243
law 1246
subst 1245 608 612 663 1247
* 1 613
= 1238 1249
refl 1232
law 1251
subst 1250 744 787 1132 1252
subst 1240 1243 1241 1248 1253
subst 1240 1241 1237 1242 1254
subst 1239 1232 1237 1255 1252
* 612 787
* 348 457
* 1258 790
= 1259 1
* 358 782
* 122 457
* 5 1262
* 348 1263
= 1264 1
* 358 781
* 1 1266
* 348 1262
* 5 1268
= 1269 59
= 1268 1
* 948 450
spec 953 450 954
* 956 450
* 958 457
* 1 457
= 1275 1276
refl 1274
law 1278
subst 1277 956 948 963 1279
= 1 1275
spec 970 450 971
subst 1281 1274 1266 1282 1279
subst 1271 1274 1272 1280 1283
subst 1271 1272 1236 1273 1284
refl 1267
law 1286
subst 1270 1266 1236 1285 1287
* 979 781
spec 984 781 985
* 987 781
* 989 1262
* 1 1262
= 1292 1293
refl 1291
law 1295
subst 1294 987 979 992 1296
= 1 1292
spec 999 781 1000
subst 1298 1291 1261 1299 1296
subst 1265 1291 1289 1297 1300
subst 1265 1289 1267 1290 1301
subst 1265 1267 1237 1288 1302
* 358 808
* 348 811
= 1305 621
refl 1304
law 1307
subst 1306 808 782 932 1308
* 1258 1
* 348 704
= 1310 1311
spec 634 450 635
spec 1312 787 1313
subst 1260 1304 1261 1309 1314
subst 1260 1261 1237 1303 1315
* 612 744
* 1258 719
= 1318 1310
refl 1317
law 1320
subst 1319 744 787 1132 1321
= 720 1136
refl 1233
law 1324
subst 1323 608 612 663 1325
subst 1235 1317 1257 1322 1326
subst 1235 1257 1237 1316 1327
subst 1235 1237 1232 1256 1328
subst 1234 1233 1232 1329 1325
* 898 390
* 17 1331
+ 1238 1332
s 1333
+ 1334 1
+ 775 1332
= 1335 1336
imp 1337 89
all 1338
imp 1339 89
* 765 728
+ 1341 5
s 1342
+ 1343 1
+ 1227 5
= 1344 1345
imp 1346 89
all 1347
imp 1348 89
s 1341
+ 1350 1
= 1351 1227
imp 1352 89
all 1353
imp 1354 89
imp 1349 1355
* 366 359
* 5 1357
* 956 746
+ 1359 5
s 1360
+ 1361 1
= 1362 18
imp 1363 89
all 1364
imp 1365 89
s 1359
+ 1367 1
= 1368 17
imp 1369 89
all 1370
imp 1371 89
imp 1366 1372
all 1373
spec 300 1232 419
spec 1374 773 1375
spec 1356 1358 1376
* 430 357
* 1378 384
* 107 1379
+ 1341 1380
s 1381
+ 1382 1
= 1383 5
imp 1384 89
all 1385
imp 1386 89
* 17 1357
+ 773 1358
* 107 1331
= 1390 1
+ 1358 773
+ 1332 775
= 1393 1
* 5 1236
+ 782 1395
+ 780 1396
+ 778 1397
= 1 1336
= 1336 1
+ 784 1395
+ 816 1263
+ 802 1402
* 122 1258
* 17 1404
+ 1403 1405
= 1406 1
+ 783 1395
+ 778 1408
+ 1402 1405
+ 802 1410
= 1411 804
+ 1402 1
+ 1263 1
+ 816 1414
= 1413 1415
* 357 468
* 17 1417
+ 1418 5
+ 1419 1
+ 1418 8
= 1420 1421
all 1422
spec 23 780 419
spec 1423 782 1424
spec 1416 1395 1425
refl 1409
law 1427
subst 1412 1408 1397 1426 1428
+ 1403 1
+ 802 1413
= 1430 1431
* 357 457
* 17 1433
+ 1434 5
+ 1435 1
+ 1434 8
= 1436 1437
all 1438
spec 23 778 419
spec 1439 783 1440
spec 1432 1395 1441
subst 1407 1409 1398 1429 1442
+ 784 1358
+ 1403 1332
= 1445 1430
= 1332 70
= 1331 1
* 821 448
* 824 450
= 1450 1
* 107 616
* 122 617
= 1453 857
refl 1452
law 1455
subst 1454 616 612 658 1456
* 824 1
* 122 521
= 1458 1459
spec 842 343 843
spec 1460 448 1461
subst 1451 1452 1236 1457 1462
* 821 359
* 824 390
= 1465 1458
refl 1464
law 1467
subst 1466 359 448 509 1468
* 1 390
= 1331 1470
refl 1357
law 1472
subst 1471 366 821 901 1473
subst 1448 1464 1449 1469 1474
subst 1448 1449 1236 1463 1475
refl 1358
law 1477
subst 1447 1357 1236 1476 1478
refl 1444
law 1480
subst 1446 1358 1395 1479 1481
+ 1 1332
= 1336 1483
refl 1389
law 1485
subst 1484 773 784 1225 1486
subst 1400 1444 1401 1482 1487
subst 1400 1401 1398 1443 1488
subst 1399 1389 1398 1489 1486
+ 1395 784
+ 1405 1403
= 1492 1
+ 1395 783
+ 778 1494
+ 1405 1402
+ 802 1496
= 1497 804
= 1496 1
+ 1395 782
+ 780 1500
+ 1405 1263
+ 816 1502
= 1503 818
+ 1405 1
+ 1 1405
= 1505 1506
spec 15 1395 419
spec 1507 782 1508
refl 1501
law 1510
subst 1504 1500 1396 1509 1511
+ 1405 818
+ 816 1505
= 1513 1514
* 338 430
* 343 1516
* 357 1517
* 107 1518
+ 1519 8
+ 1519 1
+ 5 1521
= 1520 1522
all 1523
spec 34 1395 419
spec 1524 780 1525
spec 1515 782 1526
subst 1499 1501 1397 1512 1527
refl 1495
law 1529
subst 1498 1494 1397 1528 1530
+ 1405 804
+ 802 1505
= 1532 1533
spec 1524 778 1525
spec 1534 783 1535
subst 1493 1495 1398 1531 1536
+ 1395 773
+ 1405 775
= 1539 1505
refl 1538
law 1541
subst 1540 773 784 1225 1542
+ 1 775
= 1393 1544
refl 1392
law 1546
subst 1545 1358 1395 1479 1547
subst 1394 1538 1491 1543 1548
subst 1394 1491 1398 1537 1549
subst 1394 1398 1389 1490 1550
* 1 359
* 368 1552
+ 1553 1388
+ 1553 1392
= 1554 1555
+ 1 1390
+ 1 1393
= 1557 1558
= 1390 1393
imp 1559 1560
* 122 1379
+ 1 1562
= 1563 13
= 1562 5
imp 1564 1565
all 1566
spec 46 1388 419
spec 1567 1392 1568
spec 1561 1553 1569
* 357 338
* 5 390
* 1571 1572
+ 1573 1390
= 1574 1
* 370 359
* 107 898
* 1571 5
+ 1577 1578
* 1579 390
= 1580 1
* 375 359
* 17 898
* 358 338
+ 122 1584
* 1585 5
+ 1583 1586
* 1587 390
= 1588 1
* 744 359
+ 1358 1590
* 505 360
+ 1591 1592
* 719 390
+ 1332 1594
* 687 619
+ 1595 1596
= 1597 1
* 505 364
+ 1591 1599
* 444 122
* 357 390
+ 1601 1602
* 687 1603
+ 1595 1604
= 1605 1
* 122 612
* 1 1607
+ 1608 1395
+ 782 1609
+ 780 1610
+ 778 1611
+ 1573 1393
= 1 1613
= 1613 1
+ 1608 1398
* 357 1258
* 5 1617
+ 1263 1405
+ 816 1619
+ 802 1620
+ 1618 1621
= 1622 1
+ 1608 1397
+ 778 1624
+ 1618 1620
+ 802 1626
= 1627 804
= 1626 1
+ 1608 1396
+ 780 1630
+ 1618 1619
+ 816 1632
= 1633 818
+ 1618 1414
+ 1618 1
+ 1263 1636
= 1635 1637
* 358 1517
* 17 1639
+ 1640 8
+ 1640 1
+ 5 1642
= 1641 1643
all 1644
spec 34 1608 419
spec 1645 782 1646
spec 1638 1395 1647
refl 1631
law 1649
subst 1634 1630 1610 1648 1650
+ 1618 818
+ 816 1636
= 1652 1653
spec 1645 780 1646
spec 1654 1396 1655
subst 1629 1631 1611 1651 1656
refl 1625
law 1658
subst 1628 1624 1611 1657 1659
+ 1618 804
+ 802 1636
= 1661 1662
spec 1645 778 1646
spec 1663 1397 1664
subst 1623 1625 1612 1660 1665
+ 1608 1392
+ 1618 1393
= 1668 1636
refl 1667
law 1670
subst 1669 1392 1398 1550 1671
= 1613 1558
= 1573 1
* 1 448
* 368 1675
* 5 450
* 1571 1677
= 1678 1
* 1 612
* 122 1680
* 5 1258
* 357 1682
= 1683 1
* 914 612
* 5 357
* 1686 1
* 357 1
* 5 1688
= 1687 1689
spec 85 122 873
spec 1690 612 1691
* 857 612
* 838 1258
* 1 1258
= 1694 1695
* 1 357
= 1688 1697
spec 66 122 419
spec 1698 1 1699
refl 1693
law 1701
subst 1696 857 914 1700 1702
= 1 1694
* 358 5
* 1705 1
* 358 59
= 1706 1707
all 1708
spec 86 122 419
spec 1709 1 1710
spec 841 612 1711
subst 1704 1693 1681 1712 1702
subst 1684 1693 1685 1703 1713
subst 1684 1685 1608 1692 1714
* 343 1675
* 122 1716
* 338 1677
* 357 1718
= 1719 1688
= 1718 1
* 1 616
* 5 617
= 1723 59
refl 1722
law 1725
subst 1724 616 612 658 1726
* 506 448
spec 909 448 910
* 505 448
* 687 450
* 1 450
= 1731 1732
refl 1730
law 1734
subst 1733 505 506 916 1735
= 1 1731
spec 690 448 921
subst 1737 1730 1716 1738 1735
subst 1721 1730 1728 1736 1739
subst 1721 1728 1722 1729 1740
subst 1721 1722 1680 1727 1741
refl 1717
law 1743
subst 1720 1716 1680 1742 1744
* 1571 1
* 357 521
= 1746 1747
spec 1709 343 1710
spec 1748 1675 1749
subst 1679 1717 1681 1745 1750
subst 1679 1681 1608 1715 1751
= 1573 1746
= 1572 59
refl 1552
law 1755
subst 1754 359 448 509 1756
refl 1553
law 1758
subst 1753 1552 1675 1757 1759
subst 1674 1676 1608 1752 1760
refl 1555
law 1762
subst 1673 1553 1608 1761 1763
subst 1615 1667 1616 1672 1764
subst 1615 1616 1612 1666 1765
subst 1614 1555 1612 1766 1763
+ 778 1395
+ 782 1608
+ 780 1769
+ 1768 1770
+ 802 1405
+ 1263 1618
+ 816 1773
+ 1772 1774
= 1775 1
+ 1395 1770
+ 778 1777
+ 1405 1774
+ 802 1779
= 1780 804
= 1779 1
+ 1395 1769
+ 780 1783
+ 1405 1773
+ 816 1785
= 1786 818
= 1785 1
+ 1395 1608
+ 782 1789
+ 1405 1618
+ 1263 1791
= 1792 1414
spec 1507 1608 1508
refl 1790
law 1795
subst 1793 1789 1609 1794 1796
+ 1405 1414
+ 1263 1505
= 1798 1799
spec 1524 782 1525
spec 1800 1608 1801
subst 1788 1790 1610 1797 1802
refl 1784
law 1804
subst 1787 1783 1610 1803 1805
spec 1515 1769 1526
subst 1782 1784 1611 1806 1807
refl 1778
law 1809
subst 1781 1777 1611 1808 1810
+ 1772 1
= 1812 1533
spec 1439 1395 1440
spec 1813 1770 1814
subst 1776 1778 1612 1811 1815
+ 1768 1599
+ 1772 1604
= 1818 1812
= 1604 1
* 122 448
+ 834 1821
+ 948 1822
* 506 1823
* 357 450
+ 368 1825
+ 950 1826
* 906 1827
= 1828 1
* 506 948
* 506 1822
+ 1830 1831
* 906 950
* 906 1826
+ 1833 1834
= 1835 1
+ 780 1831
+ 816 1834
= 1838 818
= 1834 1
* 506 834
* 506 1821
+ 1841 1842
* 906 368
* 906 1825
+ 1844 1845
= 1846 1
+ 782 1842
+ 1263 1845
= 1849 1414
= 1845 1
* 343 1821
* 1 1852
* 338 1825
* 5 1854
= 1855 59
= 1854 1
* 122 616
* 357 617
= 1859 1688
refl 1858
law 1861
subst 1860 616 612 658 1862
* 368 448
spec 1748 448 1749
* 848 448
* 338 357
* 1867 450
= 1868 1732
spec 523 122 524
refl 1866
law 1871
subst 1869 848 368 1870 1872
= 1 1868
* 1867 1
* 338 1688
= 1875 1876
spec 651 122 652
spec 1877 448 1878
subst 1874 1866 1852 1879 1872
subst 1857 1866 1864 1873 1880
subst 1857 1864 1858 1865 1881
subst 1857 1858 1607 1863 1882
refl 1853
law 1884
subst 1856 1852 1607 1883 1885
spec 909 1821 910
subst 1851 1853 1608 1886 1887
refl 1848
law 1889
subst 1850 1842 1608 1888 1890
+ 1 1845
= 1846 1892
= 1844 1
* 343 834
* 1 1895
* 338 368
* 5 1897
= 1898 59
= 1897 1
* 107 390
* 122 384
= 1902 857
refl 1901
law 1904
subst 1903 390 450 531 1905
* 821 348
spec 1460 348 1461
* 366 348
* 898 343
= 1910 506
refl 1909
law 1912
subst 1911 366 821 901 1913
= 1 1910
* 898 1
* 338 857
= 1916 1917
spec 651 107 652
spec 1918 348 1919
subst 1915 1909 1895 1920 1913
subst 1900 1909 1907 1914 1921
subst 1900 1907 1901 1908 1922
subst 1900 1901 781 1906 1923
refl 1896
law 1925
subst 1899 1895 781 1924 1926
spec 909 834 910
subst 1894 1896 782 1927 1928
refl 1843
law 1930
subst 1893 1841 782 1929 1931
subst 1847 1848 1769 1891 1932
+ 368 1
* 906 1934
+ 1844 907
= 1935 1936
* 17 430
* 1938 8
* 1938 5
* 1938 1
+ 1940 1941
= 1939 1942
all 1943
spec 74 506 419
spec 1944 834 1945
spec 1937 1821 1946
subst 1840 1843 1769 1933 1947
refl 1837
law 1949
subst 1839 1831 1769 1948 1950
+ 1 1834
= 1835 1952
= 1833 1
* 343 948
* 1 1955
* 338 950
* 5 1957
= 1958 59
= 1957 1
* 107 441
* 122 388
= 1962 857
refl 1961
law 1964
subst 1963 441 449 525 1965
* 821 358
spec 1460 358 1461
* 366 358
* 898 348
= 1970 711
refl 1969
law 1972
subst 1971 366 821 901 1973
= 1 1970
spec 1918 358 1919
subst 1975 1969 1955 1976 1973
subst 1960 1969 1967 1974 1977
subst 1960 1967 1961 1968 1978
subst 1960 1961 779 1966 1979
refl 1956
law 1981
subst 1959 1955 779 1980 1982
spec 909 948 910
subst 1954 1956 780 1983 1984
refl 1832
law 1986
subst 1953 1830 780 1985 1987
subst 1836 1837 1770 1951 1988
+ 950 1
* 906 1990
+ 1833 907
= 1991 1992
spec 1944 948 1945
spec 1993 1822 1994
subst 1829 1832 1770 1989 1995
* 506 364
* 906 1603
= 1998 907
= 1603 1
+ 948 834
+ 2001 1821
+ 950 368
+ 2003 1
+ 950 1934
= 2004 2005
+ 372 5
+ 2007 1
+ 372 8
= 2008 2009
all 2010
spec 23 948 419
spec 2011 834 2012
spec 2006 1821 2013
+ 2001 363
+ 2003 1602
= 2016 2004
= 1602 1688
refl 363
law 2019
subst 2018 359 448 509 2020
refl 2015
law 2022
subst 2017 363 1821 2021 2023
+ 1 1602
= 1603 2025
= 1601 1
* 547 107
* 549 122
= 2029 1
+ 956 846
+ 958 848
= 2032 1
+ 948 846
+ 950 848
= 2035 1990
refl 2034
law 2037
subst 2036 846 834 851 2038
+ 1 848
= 2032 2040
refl 2031
law 2042
subst 2041 956 948 963 2043
subst 2033 2034 2001 2039 2044
* 549 1
+ 621 505
= 2046 2047
+ 343 5
* 2049 1
+ 505 59
= 2050 2051
all 2052
spec 80 358 419
spec 2053 348 2054
spec 2048 107 2055
subst 2030 2031 2001 2045 2056
= 1601 914
refl 362
law 2059
subst 2058 361 547 586 2060
subst 2027 2028 2001 2057 2061
refl 364
law 2063
subst 2026 362 2001 2062 2064
subst 2000 2015 2002 2024 2065
subst 2000 2002 1823 2014 2066
refl 1997
law 2068
subst 1999 364 1823 2067 2069
* 1 1603
= 1604 2071
refl 1599
law 2073
subst 2072 505 506 916 2074
subst 1820 1997 1824 2070 2075
subst 1820 1824 1770 1996 2076
refl 1817
law 2078
subst 1819 1599 1770 2077 2079
+ 1 1604
= 1605 2081
= 1595 1
+ 1395 778
spec 1507 778 1508
+ 1395 1590
+ 1405 1594
= 2087 1505
= 1594 1
* 787 359
* 790 390
= 2091 1168
refl 2090
law 2093
subst 2092 359 448 509 2094
= 1594 1470
refl 1590
law 2097
subst 2096 744 787 1132 2098
subst 2089 2090 1147 2095 2099
subst 2089 1147 778 1202 2100
refl 2086
law 2102
subst 2088 1590 778 2101 2103
+ 1 1594
= 1595 2105
refl 1591
law 2107
subst 2106 1358 1395 1479 2108
subst 2083 2086 2084 2104 2109
subst 2083 2084 1768 2085 2110
refl 1600
law 2112
subst 2082 1591 1768 2111 2113
subst 1606 1817 1771 2080 2114
subst 1606 1771 1612 1816 2115
subst 1606 1612 1555 1767 2116
+ 1595 688
= 1597 2118
refl 1593
law 2120
subst 2119 360 364 419 2121
subst 1598 1600 1555 2117 2122
* 357 612
* 1 2124
+ 2125 1395
+ 778 2126
= 1 1597
+ 1768 2125
* 358 1258
* 5 2130
+ 1772 2131
= 2132 1
+ 1395 2125
+ 778 2134
+ 1405 2131
+ 802 2136
= 2137 804
spec 1507 2125 1508
refl 2135
law 2140
subst 2138 2134 2126 2139 2141
spec 1813 2125 1814
subst 2133 2135 2127 2142 2143
+ 1768 1592
+ 1772 1596
= 2146 1812
= 1596 1
* 357 448
* 506 2149
* 906 612
= 2151 1
* 343 2149
* 1 2153
* 338 612
* 5 2155
= 2156 59
= 2155 1
* 357 616
* 358 617
= 2160 987
refl 2159
law 2162
subst 2161 616 612 658 2163
* 372 448
* 1584 1
* 358 521
= 2166 2167
all 999
spec 86 357 419
spec 2169 343 2170
spec 2168 448 2171
* 343 357
* 2173 448
* 338 358
* 2175 450
= 2176 1732
spec 523 357 524
refl 2174
law 2179
subst 2177 2173 372 2178 2180
= 1 2176
* 2175 1
* 338 987
= 2183 2184
spec 651 357 652
spec 2185 448 2186
subst 2182 2174 2153 2187 2180
subst 2158 2174 2165 2181 2188
subst 2158 2165 2159 2172 2189
subst 2158 2159 2124 2164 2190
refl 2154
law 2192
subst 2157 2153 2124 2191 2193
spec 909 2149 910
subst 2152 2154 2125 2194 2195
* 506 360
* 906 619
= 2198 907
= 619 987
refl 360
law 2201
subst 2200 359 448 509 2202
refl 2197
law 2204
subst 2199 360 2149 2203 2205
* 1 619
= 1596 2207
refl 1592
law 2209
subst 2208 505 506 916 2210
subst 2148 2197 2150 2206 2211
subst 2148 2150 2125 2196 2212
refl 2145
law 2214
subst 2147 1592 2125 2213 2215
+ 1 1596
= 1597 2217
subst 2218 1591 1768 2111 2121
subst 1598 2145 2129 2216 2219
subst 1598 2129 2127 2144 2220
subst 2128 1593 2127 2221 2121
* 1 372
* 5 821
+ 2223 2224
+ 787 2225
* 2226 448
* 5 1584
* 17 824
+ 2228 2229
+ 790 2230
* 2231 450
= 2232 1
* 2225 448
+ 1147 2234
* 2230 450
+ 1150 2236
= 2237 1
+ 778 2234
+ 802 2236
= 2240 804
= 2236 1
* 2223 448
* 2224 448
+ 2243 2244
* 2228 450
* 2229 450
+ 2246 2247
= 2248 1
+ 2125 2244
+ 2131 2247
+ 2131 1
= 2251 2252
= 2247 1
* 5 1449
* 17 1450
= 2256 70
refl 2255
law 2258
subst 2257 1449 1236 1463 2259
* 2229 1
* 17 1458
= 2261 2262
* 143 1
* 107 59
= 2264 2265
all 2266
spec 86 5 419
spec 2267 821 2268
spec 2263 448 2269
subst 2254 2255 1395 2260 2270
refl 2250
law 2272
subst 2253 2244 1395 2271 2273
+ 1 2247
= 2248 2275
= 2246 1
* 1 2165
* 1584 450
* 5 2279
= 2280 59
= 2279 1
subst 2282 2159 2124 2164 2172
refl 2278
law 2284
subst 2281 2165 2124 2283 2285
* 2228 1
* 5 2166
= 2287 2288
spec 85 372 873
spec 2289 448 2290
subst 2277 2278 2125 2286 2291
refl 2245
law 2293
subst 2276 2243 2125 2292 2294
subst 2249 2250 2126 2274 2295
* 2230 1
+ 2287 2261
= 2297 2298
* 348 430
* 17 2300
+ 2301 5
* 2302 1
* 2301 1
+ 2304 59
= 2303 2305
all 2306
spec 80 2223 419
spec 2307 2224 2308
spec 2299 448 2309
subst 2242 2245 2126 2296 2310
refl 2239
law 2312
subst 2241 2234 2126 2311 2313
+ 1 2236
= 2237 2315
refl 2235
law 2317
subst 2316 1147 778 1202 2318
subst 2238 2239 2127 2314 2319
* 2231 1
+ 1168 2297
= 2321 2322
+ 1186 5
* 2324 1
+ 1189 59
= 2325 2326
all 2327
spec 80 787 419
spec 2328 2225 2329
spec 2323 448 2330
subst 2233 2235 2127 2320 2331
* 2226 359
* 2231 390
= 2334 2321
refl 2333
law 2336
subst 2335 359 448 509 2337
= 1588 1470
= 1587 1
+ 787 2223
+ 2224 2341
+ 790 2228
+ 2229 2343
= 2344 1
+ 2224 2223
+ 787 2346
+ 2229 2228
+ 790 2348
+ 790 1
= 2349 2350
+ 2229 1
+ 1 2229
= 2352 2353
spec 15 2224 419
spec 2354 2223 2355
refl 2347
law 2357
subst 2351 2346 2225 2356 2358
+ 2229 2350
+ 790 2352
= 2360 2361
* 357 430
* 107 2363
+ 2364 8
+ 2364 1
+ 5 2366
= 2365 2367
all 2368
spec 34 2224 419
spec 2369 787 2370
spec 2362 2223 2371
subst 2345 2347 2226 2359 2372
+ 2224 374
+ 2229 1586
= 2375 2352
= 1586 1
* 372 1
+ 744 2378
* 1584 5
+ 719 2380
= 2381 1
+ 787 2378
+ 790 2380
= 2384 2350
= 2380 1
* 357 506
* 358 906
= 2388 1
* 1697 343
* 5 358
* 2391 1
* 5 987
= 2392 2393
spec 85 357 873
spec 2394 343 2395
* 1688 343
* 1705 338
= 2398 522
= 987 979
spec 66 357 419
spec 2400 1 2401
refl 2397
law 2403
subst 2399 1688 1697 2402 2404
= 1 2398
spec 2169 1 2170
spec 1708 343 2407
subst 2406 2397 2387 2408 2404
subst 2389 2397 2390 2405 2409
subst 2389 2390 2223 2396 2410
* 357 505
* 358 687
= 2413 987
refl 2412
law 2415
subst 2414 505 506 916 2416
spec 2168 1 2171
subst 2386 2412 2387 2417 2418
subst 2386 2387 2223 2411 2419
refl 2383
law 2421
subst 2385 2378 2223 2420 2422
+ 1 2380
= 2381 2424
refl 2379
law 2426
subst 2425 744 787 1132 2427
subst 2382 2383 2341 2423 2428
* 1585 1
+ 857 2166
= 2430 2431
+ 357 5
* 2433 1
+ 1688 59
= 2434 2435
all 2436
spec 80 107 419
spec 2437 372 2438
spec 2432 1 2439
subst 2377 2379 2341 2429 2440
refl 2374
law 2442
subst 2376 374 2341 2441 2443
+ 1 1586
= 1587 2445
= 1583 70
refl 371
law 2448
subst 2447 366 821 901 2449
refl 375
law 2451
subst 2446 371 2224 2450 2452
subst 2340 2374 2342 2444 2453
subst 2340 2342 2226 2373 2454
refl 1582
law 2456
subst 2339 375 2226 2455 2457
subst 1589 2333 2227 2338 2458
subst 1589 2227 2127 2332 2459
subst 1589 2127 1593 2222 2460
subst 1589 1593 1555 2123 2461
= 1580 1470
refl 1576
law 2464
subst 2463 370 375 419 2465
subst 1581 1582 1555 2462 2466
* 17 1236
+ 1608 2468
= 1 1580
* 17 821
+ 1068 2471
* 2472 448
* 5 1571
* 107 824
+ 2474 2475
* 2476 450
= 2477 1
* 1068 448
* 2471 448
+ 2479 2480
* 2474 450
* 2475 450
+ 2482 2483
= 2484 1
+ 1608 2480
+ 1618 2483
= 2487 1636
= 2483 1
* 17 1449
* 107 1450
= 2491 744
refl 2490
law 2493
subst 2492 1449 1236 1463 2494
* 2475 1
* 107 1458
= 2496 2497
* 719 1
* 122 59
= 2499 2500
all 2501
spec 86 17 419
spec 2502 821 2503
spec 2498 448 2504
subst 2489 2490 2468 2495 2505
refl 2486
law 2507
subst 2488 2480 2468 2506 2508
+ 1 2483
= 2484 2510
= 2482 1
* 1 1864
* 1571 450
* 5 2514
= 2515 59
= 2514 1
subst 2517 1858 1607 1863 1865
refl 2513
law 2519
subst 2516 1864 1607 2518 2520
* 2474 1
* 5 1746
= 2522 2523
spec 85 368 873
spec 2524 448 2525
subst 2512 2513 1608 2521 2526
refl 2481
law 2528
subst 2511 2479 1608 2527 2529
subst 2485 2486 2469 2509 2530
* 2476 1
+ 2522 2496
= 2532 2533
* 358 430
* 17 2535
+ 2536 5
* 2537 1
* 2536 1
+ 2539 59
= 2538 2540
all 2541
spec 80 1068 419
spec 2542 2471 2543
spec 2534 448 2544
subst 2478 2481 2469 2531 2545
* 2472 359
* 2476 390
= 2548 2532
refl 2547
law 2550
subst 2549 359 448 509 2551
= 1579 1
+ 2471 1068
+ 2475 1
+ 1 2475
= 2555 2556
spec 15 2471 419
spec 2557 1068 2558
+ 2471 369
+ 2475 1578
= 2561 2555
= 1578 1
* 122 506
* 357 906
= 2565 1
* 914 343
spec 1690 343 1691
* 857 343
* 838 338
= 2570 522
refl 2569
law 2572
subst 2571 857 914 1700 2573
= 1 2570
spec 841 343 1711
subst 2575 2569 2564 2576 2573
subst 2566 2569 2567 2574 2577
subst 2566 2567 1068 2568 2578
* 357 687
= 2580 1688
refl 836
law 2582
subst 2581 505 506 916 2583
spec 1748 1 1749
subst 2563 836 2564 2584 2585
subst 2563 2564 1068 2579 2586
refl 2560
law 2588
subst 2562 369 1068 2587 2589
+ 1 1578
= 1579 2591
= 1577 744
refl 367
law 2594
subst 2593 366 821 901 2595
refl 370
law 2597
subst 2592 367 2471 2596 2598
subst 2553 2560 2554 2590 2599
subst 2553 2554 2472 2559 2600
subst 2463 370 2472 2601 2465
subst 1581 2547 2473 2552 2602
subst 1581 2473 2469 2546 2603
subst 2470 1576 2469 2604 2465
+ 1608 1388
+ 1618 1390
= 2607 1636
= 1390 744
refl 1388
law 2610
subst 2609 1357 1236 1476 2611
refl 2606
law 2613
subst 2608 1388 2468 2612 2614
= 1574 1557
refl 1554
law 2617
subst 2616 1553 1608 1761 2618
subst 1575 2606 2469 2615 2619
subst 1575 2469 1576 2605 2620
subst 1575 1576 1555 2467 2621
mp 1556 1570 2622
subst 1391 1392 1389 1551 2623
= 7 1562
imp 2625 89
all 2626
imp 2627 89
* 13 1357
+ 1232 1358
= 1 1333
= 1333 1
+ 1237 1395
* 377 1331
= 1 2634
= 2634 1
* 13 1236
* 377 1
+ 59 70
= 2638 2639
spec 80 1 419
spec 79 5 2641
spec 2640 1236 2642
= 2634 2638
refl 2629
law 2645
subst 2644 1357 1236 1476 2646
subst 2636 2637 2633 2643 2647
subst 2635 2629 2633 2648 2646
+ 1237 1358
* 5 1404
+ 2651 1332
+ 2651 1
= 2652 2653
refl 2650
law 2655
subst 2654 1358 1395 1479 2656
= 1333 1483
refl 2630
law 2659
subst 2658 1232 1237 1255 2660
subst 2632 2650 2633 2657 2661
subst 2632 2633 2629 2649 2662
subst 2631 2630 2629 2663 2660
+ 1331 1
= 2665 1331
imp 2666 89
all 2667
imp 2668 89
= 308 1331
imp 2670 89
all 2671
imp 2672 89
+ 17 107
s 2674
+ 2675 1
= 2676 122
imp 2677 89
all 2678
imp 2679 89
= 308 1379
imp 2681 89
all 2682
imp 2683 89
+ 1379 1
= 2685 5
imp 2686 89
all 2687
imp 2688 89
* 2674 1379
s 2690
+ 2691 1
= 2692 719
imp 2693 89
all 2694
imp 2695 89
imp 2689 2696
imp 2684 2697
imp 2680 2698
+ 107 122
s 2700
+ 2701 1
= 2702 357
imp 2703 89
all 2704
imp 2705 89
* 2700 17
s 2707
+ 2708 1
= 2709 838
imp 2710 89
all 2711
imp 2712 89
imp 103 2713
imp 312 2714
imp 2706 2715
all 2716
+ 122 357
s 2718
+ 2719 1
= 2720 107
imp 2721 89
all 2722
imp 2723 89
* 2718 17
s 2725
+ 2726 1
= 2727 143
imp 2728 89
all 2729
imp 2730 89
imp 103 2731
imp 312 2732
imp 2724 2733
all 2734
all 2735
spec 324 13 419
spec 2736 17 2737
spec 2717 1357 2738
spec 2699 1357 2739
mp 383 2740 419
= 308 390
imp 2742 89
all 2743
imp 2744 89
= 308 898
imp 2746 89
all 2747
imp 2748 89
= 308 1378
imp 2750 89
all 2751
imp 2752 89
* 1378 5
= 308 2754
imp 2755 89
all 2756
imp 2757 89
imp 329 2758
imp 2753 2759
spec 336 366 419
spec 2760 359 2761
= 308 430
imp 2763 89
all 2764
imp 2765 89
= 308 572
imp 2767 89
all 2768
imp 2769 89
imp 329 2770
imp 2766 2771
spec 336 343 419
spec 2772 107 2773
mp 342 2774 419
mp 356 2775 419
mp 2749 2762 2776
= 308 687
imp 2778 89
all 2779
imp 2780 89
imp 329 2781
imp 342 2782
spec 336 348 419
spec 2783 358 2784
mp 347 2785 419
mp 352 2786 419
mp 2745 2777 2787
mp 2673 2741 2788
spec 92 1357 419
mp 2669 2789 2790
subst 2628 2629 2630 2664 2791
subst 1387 1388 1389 2624 2792
mp 1340 1377 2793
subst 1231 1232 1233 1330 2794
subst 772 773 774 1226 2795
mp 727 764 2796
subst 607 608 609 718 2797
subst 438 440 443 600 2798
intro 2799
intro 2800
intro 2801
intro 2802
intro 2803
intro 2804
intro 2805
intro 2806
gen 2807
gen 2808
gen 2809
gen 2810
gen 2811
gen 2812
gen 2813
gen 2814
gen 2815
mp 412 429 2816
intro 2817
* 51 51
+ 2819 1
= 2820 69
imp 2821 89
all 2822
imp 2823 89
= 308 2819
imp 2825 89
all 2826
imp 2827 89
= 2820 5
imp 2829 89
all 2830
imp 2831 89
imp 2832 329
imp 2828 2833
imp 103 329
imp 312 2835
all 2836
spec 120 51 419
spec 2837 2819 2838
spec 2834 59 2839
= 51 2819
= 51 1
imp 2842 329
spec 105 51 419
spec 2843 2819 2844
= 1 2819
spec 56 51 419
refl 2819
law 2848
subst 2846 2819 51 2847 2849
mp 2841 2845 2850
mp 2828 2840 2851
= 308 107
imp 2853 89
all 2854
imp 2855 89
= 2820 143
imp 2857 89
all 2858
imp 2859 89
imp 329 2860
imp 2856 2861
* 51 17
+ 2863 1
= 2864 719
imp 2865 89
all 2866
imp 2867 89
imp 103 2868
imp 356 2869
all 2870
= 2864 143
imp 2872 89
all 2873
imp 2874 89
imp 103 2875
imp 2856 2876
all 2877
all 2878
spec 152 51 419
spec 2879 5 2880
spec 2871 51 2881
spec 2862 1 2882
mp 312 2883 419
mp 329 2884 419
mp 2824 2852 2885
intro 2886
intro 2887
gen 2888
gen 2889
mp 337 2818 2890
intro 2891
* 302 17
+ 2893 1
= 2894 143
imp 2895 89
all 2896
imp 2897 89
= 314 2893
imp 2899 89
all 2900
imp 2901 89
* 357 107
s 2903
+ 2904 1
s 357
* 2906 107
= 2905 2907
imp 2908 89
all 2909
imp 2910 89
+ 2907 1
= 2912 5
imp 2913 89
all 2914
imp 2915 89
= 2905 5
imp 2917 89
all 2918
imp 2919 89
imp 2916 2920
imp 2911 2921
* 358 122
s 2923
+ 2924 1
= 2925 17
imp 2926 89
all 2927
imp 2928 89
= 2925 5
imp 2930 89
all 2931
imp 2932 89
imp 103 2933
imp 2929 2934
all 2935
* 225 5
spec 120 278 419
spec 2936 2937 2938
spec 2922 70 2939
+ 141 51
+ 2941 1
= 2942 2893
imp 2943 89
all 2944
imp 2945 89
= 314 2941
imp 2947 89
all 2948
imp 2949 89
+ 2903 51
= 2905 2951
imp 2952 89
all 2953
imp 2954 89
+ 2951 1
= 2956 5
imp 2957 89
all 2958
imp 2959 89
imp 2960 2920
imp 2955 2961
+ 143 51
spec 2936 2963 2938
spec 2962 2937 2964
= 278 2963
= 313 1
imp 2967 2920
spec 105 278 419
spec 2968 2963 2969
* 5 107
+ 51 2971
= 1 2941
= 2941 1
+ 2971 51
* 17 122
+ 2976 1
+ 1 2976
= 2977 2978
spec 15 2971 419
spec 2979 51 2980
+ 1 51
= 2941 2982
spec 1130 5 1131
refl 2963
law 2985
subst 2983 143 2971 2984 2986
subst 2974 2975 2972 2981 2987
subst 2973 2963 2972 2988 2986
s 2971
+ 2976 51
= 1 2991
= 2991 1
+ 2971 0
s 2994
+ 2976 0
s 2996
= 2997 180
add0 2971
law 2999
refl 2995
law 3001
subst 2998 2994 2971 3000 3002
addS 2971 0
law 3004
subst 2993 2995 2990 3003 3005
refl 2975
law 3007
subst 2992 2975 2990 3006 3008
= 313 180
refl 278
law 3011
subst 3010 143 2971 2984 3012
subst 2967 2990 2975 3009 3013
subst 2967 2975 2972 2981 3014
subst 2967 2972 2963 2989 3015
mp 2966 2970 3016
mp 2950 2965 3017
+ 141 17
+ 3019 1
= 3020 2893
imp 3021 89
all 3022
imp 3023 89
= 2942 3019
imp 3025 89
all 3026
imp 3027 89
+ 2903 107
= 2956 3029
imp 3030 89
all 3031
imp 3032 89
+ 3029 1
= 3034 5
imp 3035 89
all 3036
imp 3037 89
imp 3038 2960
imp 3033 3039
+ 2923 51
+ 3041 1
= 3042 17
imp 3043 89
all 3044
imp 3045 89
= 3042 5
imp 3047 89
all 3048
imp 3049 89
imp 103 3050
imp 3046 3051
all 3052
+ 143 5
spec 120 2963 419
spec 3053 3054 3055
spec 3040 2937 3056
= 142 141
imp 3058 89
all 3059
imp 3060 89
+ 2903 1
= 3062 2903
imp 3063 89
all 3064
imp 3065 89
+ 2903 5
= 2956 3067
imp 3068 89
all 3069
imp 3070 89
imp 329 3071
imp 3066 3072
+ 2923 1
= 3074 2923
imp 3075 89
all 3076
imp 3077 89
+ 2923 17
+ 3079 1
+ 2923 5
= 3080 3081
imp 3082 89
all 3083
imp 3084 89
imp 103 3085
imp 3078 3086
all 3087
* 348 357
+ 3089 1
= 3090 107
imp 3091 89
all 3092
imp 3093 89
+ 3089 17
+ 3095 1
= 3096 130
imp 3097 89
all 3098
imp 3099 89
imp 103 3100
imp 3094 3101
all 3102
all 3103
spec 139 143 419
spec 3104 143 3105
spec 3088 51 3106
spec 3073 5 3107
spec 92 143 419
mp 3061 3108 3109
mp 312 3110 419
mp 3028 3057 3111
= 3054 2937
= 3019 1
imp 3114 3038
spec 105 3054 419
spec 3115 2937 3116
+ 5 2971
= 1 2893
= 2893 1
+ 51 107
* 3121 5
+ 51 122
* 3123 17
= 3124 1
* 51 5
+ 3126 143
+ 2863 141
= 3128 1
+ 5 143
+ 17 141
= 3131 25
refl 3130
law 3133
subst 3132 143 2971 2984 3134
+ 1 141
= 3128 3136
spec 56 5 419
refl 3127
law 3139
subst 3137 3126 5 3138 3140
subst 3129 3130 3118 3135 3141
* 3123 1
+ 55 857
= 3143 3144
+ 51 5
* 3146 1
+ 55 59
= 3147 3148
all 3149
spec 80 51 419
spec 3150 107 3151
spec 3145 5 3152
subst 3125 3127 3118 3142 3153
* 1 17
= 2893 3155
= 302 1
+ 107 51
+ 1 122
= 123 3159
spec 15 107 419
spec 3160 51 3161
+ 122 51
= 1 3163
= 3163 1
+ 107 0
s 3166
+ 122 0
s 3168
= 3169 180
add0 107
law 3171
refl 3167
law 3173
subst 3170 3166 107 3172 3174
addS 107 0
law 3176
subst 3165 3167 225 3175 3177
refl 3158
law 3179
subst 3164 3158 225 3178 3180
subst 3157 3158 3121 3162 3181
refl 2937
law 3183
subst 3156 225 3121 3182 3184
subst 3120 3122 3118 3154 3185
subst 3119 2937 3118 3186 3184
+ 2971 5
spec 2979 5 2980
= 3019 42
refl 3054
law 3191
subst 3190 143 2971 2984 3192
subst 3114 3188 3118 3189 3193
subst 3114 3118 2937 3187 3194
mp 3113 3117 3195
mp 3024 3112 3196
mp 2946 3018 3197
mp 2902 2940 3198
+ 2906 1
= 3200 122
imp 3201 89
all 3202
imp 3203 89
= 2912 719
imp 3205 89
all 3206
imp 3207 89
imp 116 3208
imp 3204 3209
s 358
+ 3211 1
= 3212 357
imp 3213 89
all 3214
imp 3215 89
* 3211 17
+ 3217 1
= 3218 838
imp 3219 89
all 3220
imp 3221 89
imp 103 3222
imp 3216 3223
all 3224
s 348
+ 3226 1
= 3227 107
imp 3228 89
all 3229
imp 3230 89
* 3226 17
+ 3232 1
= 3233 143
imp 3234 89
all 3235
imp 3236 89
imp 103 3237
imp 3231 3238
all 3239
all 3240
spec 152 225 419
spec 3241 17 3242
spec 3225 5 3243
spec 3210 1 3244
mp 307 3245 419
mp 103 3246 419
mp 2898 3199 3247
intro 3248
intro 3249
intro 3250
gen 3251
gen 3252
gen 3253
gen 3254
mp 325 2892 3255
intro 3256
+ 225 5
+ 3258 1
= 3259 18
imp 3260 89
all 3261
imp 3262 89
+ 302 5
+ 3264 1
= 3265 130
imp 3266 89
all 3267
imp 3268 89
imp 3269 307
+ 2906 5
+ 3271 1
= 3272 18
imp 3273 89
all 3274
imp 3275 89
= 3200 17
imp 3277 89
all 3278
imp 3279 89
imp 3276 3280
all 3281
spec 161 163 419
spec 3282 5 3283
spec 3270 1 3284
= 3259 292
imp 3286 89
all 3287
imp 3288 89
+ 302 17
+ 3290 1
s 128
= 3291 3292
imp 3293 89
all 3294
imp 3295 89
+ 3292 1
= 3297 5
imp 3298 89
all 3299
imp 3300 89
= 3291 5
imp 3302 89
all 3303
imp 3304 89
imp 3301 3305
imp 3296 3306
+ 2906 107
+ 3308 1
= 3309 17
imp 3310 89
all 3311
imp 3312 89
= 3309 5
imp 3314 89
all 3315
imp 3316 89
imp 103 3317
imp 3313 3318
all 3319
s 25
spec 120 164 419
spec 3320 3321 3322
spec 3307 8 3323
= 164 3321
= 3258 1
imp 3326 3305
spec 105 164 419
spec 3327 3321 3328
s 108
= 226 3330
spec 11 17 419
spec 3331 1 3332
mp 3325 3329 3333
mp 3289 3324 3334
mp 297 3335 419
mp 3263 3285 3336
intro 3337
gen 3338
gen 3339
gen 3340
mp 301 3257 3341
intro 3342
= 25 107
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
imp 116 89
= 7 107
imp 3350 89
all 3351
imp 3352 89
imp 3349 3353
spec 209 5 419
spec 3354 17 3355
= 279 143
imp 3357 89
all 3358
imp 3359 89
spec 176 70 419
+ 69 1
= 3362 143
imp 3363 89
all 3364
imp 3365 89
= 314 215
imp 3367 89
all 3368
imp 3369 89
+ 215 1
= 3371 5
imp 3372 89
all 3373
imp 3374 89
= 314 5
imp 3376 89
all 3377
imp 3378 89
imp 3375 3379
imp 3370 3380
= 2905 17
imp 3382 89
all 3383
imp 3384 89
imp 103 2920
imp 3385 3386
all 3387
s 70
spec 120 3389 419
spec 3388 59 3390
spec 3381 70 3391
mp 283 3392 419
= 108 122
imp 3394 89
all 3395
imp 3396 89
= 3371 719
imp 3398 89
all 3399
imp 3400 89
imp 103 3401
imp 3397 3402
= 123 357
imp 3404 89
all 3405
imp 3406 89
= 142 838
imp 3408 89
all 3409
imp 3410 89
imp 103 3411
imp 3407 3412
all 3413
+ 357 1
= 3415 107
imp 3416 89
all 3417
imp 3418 89
+ 765 1
= 3420 143
imp 3421 89
all 3422
imp 3423 89
imp 103 3424
imp 3419 3425
all 3426
all 3427
spec 152 5 419
spec 3428 17 3429
spec 3414 1 3430
spec 3403 1 3431
mp 3347 3432 419
spec 92 1 419
mp 92 3433 3434
mp 3366 3393 3435
mp 3360 3361 3436
intro 3437
mp 3348 3356 3438
intro 3439
gen 3440
gen 3441
gen 3442
mp 291 3343 3443
intro 3444
= 262 260
imp 3446 89
all 3447
imp 3448 89
* 259 1
spec 176 3450 419
+ 265 1
= 3452 260
imp 3453 89
all 3454
imp 3455 89
* 259 17
s 3457
+ 3458 1
+ 259 239
* 228 17
+ 3460 3461
= 3459 3462
imp 3463 89
all 3464
imp 3465 89
+ 3462 1
= 3467 5
imp 3468 89
all 3469
imp 3470 89
= 3459 5
imp 3472 89
all 3473
imp 3474 89
imp 3471 3475
imp 3466 3476
* 259 107
s 3478
+ 3479 1
= 3480 17
imp 3481 89
all 3482
imp 3483 89
= 3480 5
imp 3485 89
all 3486
imp 3487 89
imp 103 3488
imp 3484 3489
all 3490
* 227 1
+ 259 3492
* 228 1
+ 3493 3494
s 3450
spec 120 3496 419
spec 3491 3495 3497
spec 3477 3450 3498
mp 269 3499 419
+ 271 1
= 3501 5
imp 3502 89
all 3503
imp 275 89
spec 213 1 419
spec 212 271 3506
mp 3505 3507 419
= 3467 3457
imp 3509 89
all 3510
imp 3511 89
* 227 3501
+ 259 3513
* 228 3501
+ 3514 3515
+ 3516 1
* 259 3501
= 3517 3518
+ 271 5
* 227 3520
+ 259 3521
* 228 3520
+ 3522 3523
+ 3524 1
* 259 3520
= 3525 3526
imp 3527 89
spec 3528 1 419
+ 3524 5
= 3530 1
+ 1 1
+ 1 3532
+ 1 3533
+ 1 3534
+ 1 3535
+ 51 3536
+ 51 3537
+ 51 3538
+ 51 3539
+ 51 3540
+ 51 3541
+ 51 3542
+ 51 3543
+ 51 3544
+ 51 3545
+ 51 3546
+ 51 3547
+ 51 3548
+ 51 3549
+ 51 3550
+ 51 3551
+ 51 3552
+ 51 3553
+ 51 3554
+ 51 3555
+ 51 3556
+ 51 3557
+ 51 3558
+ 51 3559
+ 51 3560
+ 51 3561
+ 51 3562
+ 51 3563
+ 51 3564
+ 51 3565
+ 51 3566
+ 51 3567
+ 51 3568
+ 51 3569
+ 51 3570
+ 51 3571
= 1 3526
= 3526 1
+ 51 51
+ 51 3575
+ 51 3576
+ 51 3577
+ 51 3578
+ 51 308
+ 51 3580
+ 51 3581
+ 51 3582
+ 51 3583
* 3579 3584
+ 51 3146
+ 51 3586
+ 51 3587
+ 51 3588
+ 51 3589
* 3579 3590
= 3591 1
+ 51 3535
+ 51 3593
+ 51 3594
+ 51 3595
+ 51 3596
+ 51 3597
+ 51 3598
+ 51 3599
+ 51 3600
+ 51 3601
+ 51 3602
+ 51 3603
+ 51 3604
+ 51 3605
+ 51 3606
+ 51 3607
+ 51 3608
+ 51 3609
+ 51 3610
+ 51 3611
+ 51 3612
+ 51 3613
+ 51 3614
+ 51 3615
+ 51 3616
+ 51 3617
+ 51 3618
+ 51 3619
+ 51 3620
+ 51 3621
+ 3584 3622
+ 5 5
+ 5 3624
+ 5 3625
+ 5 3626
+ 51 3627
+ 51 3628
+ 51 3629
+ 51 3630
+ 51 3631
+ 51 3632
+ 51 3633
+ 51 3634
+ 51 3635
+ 51 3636
+ 51 3637
+ 51 3638
+ 51 3639
+ 51 3640
+ 51 3641
+ 51 3642
+ 51 3643
+ 51 3644
+ 51 3645
+ 51 3646
+ 51 3647
+ 51 3648
+ 51 3649
+ 51 3650
+ 51 3651
+ 51 3652
+ 51 3653
+ 51 3654
+ 51 3655
+ 51 3656
+ 3590 3657
= 3658 1
+ 3583 3622
+ 51 3660
+ 3589 3657
+ 51 3662
= 3663 308
= 3662 1
+ 3582 3622
+ 51 3666
+ 3588 3657
+ 51 3668
= 3669 308
= 3668 1
+ 3581 3622
+ 51 3672
+ 3587 3657
+ 51 3674
= 3675 308
= 3674 1
+ 3580 3622
+ 51 3678
+ 3586 3657
+ 51 3680
= 3681 308
= 3680 1
+ 308 3622
+ 51 3684
+ 3146 3657
+ 51 3686
= 3687 308
= 3686 1
+ 1 3622
+ 51 3690
+ 5 3657
+ 51 3692
= 3693 308
= 3692 1
+ 1 3621
+ 51 3696
+ 5 3656
+ 51 3698
= 3699 308
= 3698 1
+ 1 3620
+ 51 3702
+ 5 3655
+ 51 3704
= 3705 308
= 3704 1
+ 1 3619
+ 51 3708
+ 5 3654
+ 51 3710
= 3711 308
= 3710 1
+ 1 3618
+ 51 3714
+ 5 3653
+ 51 3716
= 3717 308
= 3716 1
+ 1 3617
+ 51 3720
+ 5 3652
+ 51 3722
= 3723 308
= 3722 1
+ 1 3616
+ 51 3726
+ 5 3651
+ 51 3728
= 3729 308
= 3728 1
+ 1 3615
+ 51 3732
+ 5 3650
+ 51 3734
= 3735 308
= 3734 1
+ 1 3614
+ 51 3738
+ 5 3649
+ 51 3740
= 3741 308
= 3740 1
+ 1 3613
+ 51 3744
+ 5 3648
+ 51 3746
= 3747 308
= 3746 1
+ 1 3612
+ 51 3750
+ 5 3647
+ 51 3752
= 3753 308
= 3752 1
+ 1 3611
+ 51 3756
+ 5 3646
+ 51 3758
= 3759 308
= 3758 1
+ 1 3610
+ 51 3762
+ 5 3645
+ 51 3764
= 3765 308
= 3764 1
+ 1 3609
+ 51 3768
+ 5 3644
+ 51 3770
= 3771 308
= 3770 1
+ 1 3608
+ 51 3774
+ 5 3643
+ 51 3776
= 3777 308
= 3776 1
+ 1 3607
+ 51 3780
+ 5 3642
+ 51 3782
= 3783 308
= 3782 1
+ 1 3606
+ 51 3786
+ 5 3641
+ 51 3788
= 3789 308
= 3788 1
+ 1 3605
+ 51 3792
+ 5 3640
+ 51 3794
= 3795 308
= 3794 1
+ 1 3604
+ 51 3798
+ 5 3639
+ 51 3800
= 3801 308
= 3800 1
+ 1 3603
+ 51 3804
+ 5 3638
+ 51 3806
= 3807 308
= 3806 1
+ 1 3602
+ 51 3810
+ 5 3637
+ 51 3812
= 3813 308
= 3812 1
+ 1 3601
+ 51 3816
+ 5 3636
+ 51 3818
= 3819 308
= 3818 1
+ 1 3600
+ 51 3822
+ 5 3635
+ 51 3824
= 3825 308
= 3824 1
+ 1 3599
+ 51 3828
+ 5 3634
+ 51 3830
= 3831 308
= 3830 1
+ 1 3598
+ 51 3834
+ 5 3633
+ 51 3836
= 3837 308
= 3836 1
+ 1 3597
+ 51 3840
+ 5 3632
+ 51 3842
= 3843 308
= 3842 1
+ 1 3596
+ 51 3846
+ 5 3631
+ 51 3848
= 3849 308
= 3848 1
+ 1 3595
+ 51 3852
+ 5 3630
+ 51 3854
= 3855 308
= 3854 1
+ 1 3594
+ 51 3858
+ 5 3629
+ 51 3860
= 3861 308
= 3860 1
+ 1 3593
+ 51 3864
+ 5 3628
+ 51 3866
= 3867 308
+ 5 308
+ 51 8
= 3869 3870
spec 34 1 419
spec 33 51 3872
spec 3871 3535 3873
refl 3865
law 3875
subst 3868 3864 3537 3874 3876
spec 3871 3593 3873
subst 3863 3865 3538 3877 3878
refl 3859
law 3880
subst 3862 3858 3538 3879 3881
spec 3871 3594 3873
subst 3857 3859 3539 3882 3883
refl 3853
law 3885
subst 3856 3852 3539 3884 3886
spec 3871 3595 3873
subst 3851 3853 3540 3887 3888
refl 3847
law 3890
subst 3850 3846 3540 3889 3891
spec 3871 3596 3873
subst 3845 3847 3541 3892 3893
refl 3841
law 3895
subst 3844 3840 3541 3894 3896
spec 3871 3597 3873
subst 3839 3841 3542 3897 3898
refl 3835
law 3900
subst 3838 3834 3542 3899 3901
spec 3871 3598 3873
subst 3833 3835 3543 3902 3903
refl 3829
law 3905
subst 3832 3828 3543 3904 3906
spec 3871 3599 3873
subst 3827 3829 3544 3907 3908
refl 3823
law 3910
subst 3826 3822 3544 3909 3911
spec 3871 3600 3873
subst 3821 3823 3545 3912 3913
refl 3817
law 3915
subst 3820 3816 3545 3914 3916
spec 3871 3601 3873
subst 3815 3817 3546 3917 3918
refl 3811
law 3920
subst 3814 3810 3546 3919 3921
spec 3871 3602 3873
subst 3809 3811 3547 3922 3923
refl 3805
law 3925
subst 3808 3804 3547 3924 3926
spec 3871 3603 3873
subst 3803 3805 3548 3927 3928
refl 3799
law 3930
subst 3802 3798 3548 3929 3931
spec 3871 3604 3873
subst 3797 3799 3549 3932 3933
refl 3793
law 3935
subst 3796 3792 3549 3934 3936
spec 3871 3605 3873
subst 3791 3793 3550 3937 3938
refl 3787
law 3940
subst 3790 3786 3550 3939 3941
spec 3871 3606 3873
subst 3785 3787 3551 3942 3943
refl 3781
law 3945
subst 3784 3780 3551 3944 3946
spec 3871 3607 3873
subst 3779 3781 3552 3947 3948
refl 3775
law 3950
subst 3778 3774 3552 3949 3951
spec 3871 3608 3873
subst 3773 3775 3553 3952 3953
refl 3769
law 3955
subst 3772 3768 3553 3954 3956
spec 3871 3609 3873
subst 3767 3769 3554 3957 3958
refl 3763
law 3960
subst 3766 3762 3554 3959 3961
spec 3871 3610 3873
subst 3761 3763 3555 3962 3963
refl 3757
law 3965
subst 3760 3756 3555 3964 3966
spec 3871 3611 3873
subst 3755 3757 3556 3967 3968
refl 3751
law 3970
subst 3754 3750 3556 3969 3971
spec 3871 3612 3873
subst 3749 3751 3557 3972 3973
refl 3745
law 3975
subst 3748 3744 3557 3974 3976
spec 3871 3613 3873
subst 3743 3745 3558 3977 3978
refl 3739
law 3980
subst 3742 3738 3558 3979 3981
spec 3871 3614 3873
subst 3737 3739 3559 3982 3983
refl 3733
law 3985
subst 3736 3732 3559 3984 3986
spec 3871 3615 3873
subst 3731 3733 3560 3987 3988
refl 3727
law 3990
subst 3730 3726 3560 3989 3991
spec 3871 3616 3873
subst 3725 3727 3561 3992 3993
refl 3721
law 3995
subst 3724 3720 3561 3994 3996
spec 3871 3617 3873
subst 3719 3721 3562 3997 3998
refl 3715
law 4000
subst 3718 3714 3562 3999 4001
spec 3871 3618 3873
subst 3713 3715 3563 4002 4003
refl 3709
law 4005
subst 3712 3708 3563 4004 4006
spec 3871 3619 3873
subst 3707 3709 3564 4007 4008
refl 3703
law 4010
subst 3706 3702 3564 4009 4011
spec 3871 3620 3873
subst 3701 3703 3565 4012 4013
refl 3697
law 4015
subst 3700 3696 3565 4014 4016
spec 3871 3621 3873
subst 3695 3697 3566 4017 4018
refl 3691
law 4020
subst 3694 3690 3566 4019 4021
+ 3146 1
= 4023 3870
all 4024
spec 23 51 419
spec 4025 1 4026
spec 4024 3622 4027
subst 3689 3691 3567 4022 4028
refl 3685
law 4030
subst 3688 3684 3567 4029 4031
+ 3586 1
+ 51 4023
= 4033 4034
spec 4025 308 4026
spec 4035 3622 4036
subst 3683 3685 3568 4032 4037
refl 3679
law 4039
subst 3682 3678 3568 4038 4040
+ 3587 1
+ 51 4033
= 4042 4043
spec 4025 3580 4026
spec 4044 3622 4045
subst 3677 3679 3569 4041 4046
refl 3673
law 4048
subst 3676 3672 3569 4047 4049
+ 3588 1
+ 51 4042
= 4051 4052
spec 4025 3581 4026
spec 4053 3622 4054
subst 3671 3673 3570 4050 4055
refl 3667
law 4057
subst 3670 3666 3570 4056 4058
+ 3589 1
+ 51 4051
= 4060 4061
spec 4025 3582 4026
spec 4062 3622 4063
subst 3665 3667 3571 4059 4064
refl 3661
law 4066
subst 3664 3660 3571 4065 4067
+ 3590 1
+ 51 4060
= 4069 4070
spec 4025 3583 4026
spec 4071 3622 4072
subst 3659 3661 3572 4068 4073
* 51 3584
* 3578 3584
+ 4075 4076
* 51 3590
* 3578 3590
+ 4078 4079
= 4080 1
+ 3584 4076
+ 3590 4079
= 4083 4069
= 4079 1
+ 51 3534
+ 51 4086
+ 51 4087
+ 51 4088
+ 51 4089
+ 51 4090
+ 51 4091
+ 51 4092
+ 51 4093
+ 51 4094
+ 51 4095
+ 51 4096
+ 51 4097
+ 51 4098
+ 51 4099
+ 51 4100
+ 51 4101
+ 51 4102
+ 51 4103
+ 51 4104
+ 51 4105
+ 51 4106
+ 51 4107
+ 51 4108
+ 3584 4109
+ 51 3626
+ 51 4111
+ 51 4112
+ 51 4113
+ 51 4114
+ 51 4115
+ 51 4116
+ 51 4117
+ 51 4118
+ 51 4119
+ 51 4120
+ 51 4121
+ 51 4122
+ 51 4123
+ 51 4124
+ 51 4125
+ 51 4126
+ 51 4127
+ 51 4128
+ 51 4129
+ 51 4130
+ 51 4131
+ 51 4132
+ 51 4133
+ 3590 4134
= 4135 1
+ 3583 4109
+ 51 4137
+ 3589 4134
+ 51 4139
= 4140 308
= 4139 1
+ 3582 4109
+ 51 4143
+ 3588 4134
+ 51 4145
= 4146 308
= 4145 1
+ 3581 4109
+ 51 4149
+ 3587 4134
+ 51 4151
= 4152 308
= 4151 1
+ 3580 4109
+ 51 4155
+ 3586 4134
+ 51 4157
= 4158 308
= 4157 1
+ 308 4109
+ 51 4161
+ 3146 4134
+ 51 4163
= 4164 308
= 4163 1
+ 1 4109
+ 51 4167
+ 5 4134
+ 51 4169
= 4170 308
= 4169 1
+ 1 4108
+ 51 4173
+ 5 4133
+ 51 4175
= 4176 308
= 4175 1
+ 1 4107
+ 51 4179
+ 5 4132
+ 51 4181
= 4182 308
= 4181 1
+ 1 4106
+ 51 4185
+ 5 4131
+ 51 4187
= 4188 308
= 4187 1
+ 1 4105
+ 51 4191
+ 5 4130
+ 51 4193
= 4194 308
= 4193 1
+ 1 4104
+ 51 4197
+ 5 4129
+ 51 4199
= 4200 308
= 4199 1
+ 1 4103
+ 51 4203
+ 5 4128
+ 51 4205
= 4206 308
= 4205 1
+ 1 4102
+ 51 4209
+ 5 4127
+ 51 4211
= 4212 308
= 4211 1
+ 1 4101
+ 51 4215
+ 5 4126
+ 51 4217
= 4218 308
= 4217 1
+ 1 4100
+ 51 4221
+ 5 4125
+ 51 4223
= 4224 308
= 4223 1
+ 1 4099
+ 51 4227
+ 5 4124
+ 51 4229
= 4230 308
= 4229 1
+ 1 4098
+ 51 4233
+ 5 4123
+ 51 4235
= 4236 308
= 4235 1
+ 1 4097
+ 51 4239
+ 5 4122
+ 51 4241
= 4242 308
= 4241 1
+ 1 4096
+ 51 4245
+ 5 4121
+ 51 4247
= 4248 308
= 4247 1
+ 1 4095
+ 51 4251
+ 5 4120
+ 51 4253
= 4254 308
= 4253 1
+ 1 4094
+ 51 4257
+ 5 4119
+ 51 4259
= 4260 308
= 4259 1
+ 1 4093
+ 51 4263
+ 5 4118
+ 51 4265
= 4266 308
= 4265 1
+ 1 4092
+ 51 4269
+ 5 4117
+ 51 4271
= 4272 308
= 4271 1
+ 1 4091
+ 51 4275
+ 5 4116
+ 51 4277
= 4278 308
= 4277 1
+ 1 4090
+ 51 4281
+ 5 4115
+ 51 4283
= 4284 308
= 4283 1
+ 1 4089
+ 51 4287
+ 5 4114
+ 51 4289
= 4290 308
= 4289 1
+ 1 4088
+ 51 4293
+ 5 4113
+ 51 4295
= 4296 308
= 4295 1
+ 1 4087
+ 51 4299
+ 5 4112
+ 51 4301
= 4302 308
= 4301 1
+ 1 4086
+ 51 4305
+ 5 4111
+ 51 4307
= 4308 308
spec 3871 3534 3873
refl 4306
law 4311
subst 4309 4305 3593 4310 4312
spec 3871 4086 3873
subst 4304 4306 3594 4313 4314
refl 4300
law 4316
subst 4303 4299 3594 4315 4317
spec 3871 4087 3873
subst 4298 4300 3595 4318 4319
refl 4294
law 4321
subst 4297 4293 3595 4320 4322
spec 3871 4088 3873
subst 4292 4294 3596 4323 4324
refl 4288
law 4326
subst 4291 4287 3596 4325 4327
spec 3871 4089 3873
subst 4286 4288 3597 4328 4329
refl 4282
law 4331
subst 4285 4281 3597 4330 4332
spec 3871 4090 3873
subst 4280 4282 3598 4333 4334
refl 4276
law 4336
subst 4279 4275 3598 4335 4337
spec 3871 4091 3873
subst 4274 4276 3599 4338 4339
refl 4270
law 4341
subst 4273 4269 3599 4340 4342
spec 3871 4092 3873
subst 4268 4270 3600 4343 4344
refl 4264
law 4346
subst 4267 4263 3600 4345 4347
spec 3871 4093 3873
subst 4262 4264 3601 4348 4349
refl 4258
law 4351
subst 4261 4257 3601 4350 4352
spec 3871 4094 3873
subst 4256 4258 3602 4353 4354
refl 4252
law 4356
subst 4255 4251 3602 4355 4357
spec 3871 4095 3873
subst 4250 4252 3603 4358 4359
refl 4246
law 4361
subst 4249 4245 3603 4360 4362
spec 3871 4096 3873
subst 4244 4246 3604 4363 4364
refl 4240
law 4366
subst 4243 4239 3604 4365 4367
spec 3871 4097 3873
subst 4238 4240 3605 4368 4369
refl 4234
law 4371
subst 4237 4233 3605 4370 4372
spec 3871 4098 3873
subst 4232 4234 3606 4373 4374
refl 4228
law 4376
subst 4231 4227 3606 4375 4377
spec 3871 4099 3873
subst 4226 4228 3607 4378 4379
refl 4222
law 4381
subst 4225 4221 3607 4380 4382
spec 3871 4100 3873
subst 4220 4222 3608 4383 4384
refl 4216
law 4386
subst 4219 4215 3608 4385 4387
spec 3871 4101 3873
subst 4214 4216 3609 4388 4389
refl 4210
law 4391
subst 4213 4209 3609 4390 4392
spec 3871 4102 3873
subst 4208 4210 3610 4393 4394
refl 4204
law 4396
subst 4207 4203 3610 4395 4397
spec 3871 4103 3873
subst 4202 4204 3611 4398 4399
refl 4198
law 4401
subst 4201 4197 3611 4400 4402
spec 3871 4104 3873
subst 4196 4198 3612 4403 4404
refl 4192
law 4406
subst 4195 4191 3612 4405 4407
spec 3871 4105 3873
subst 4190 4192 3613 4408 4409
refl 4186
law 4411
subst 4189 4185 3613 4410 4412
spec 3871 4106 3873
subst 4184 4186 3614 4413 4414
refl 4180
law 4416
subst 4183 4179 3614 4415 4417
spec 3871 4107 3873
subst 4178 4180 3615 4418 4419
refl 4174
law 4421
subst 4177 4173 3615 4420 4422
spec 3871 4108 3873
subst 4172 4174 3616 4423 4424
refl 4168
law 4426
subst 4171 4167 3616 4425 4427
spec 4024 4109 4027
subst 4166 4168 3617 4428 4429
refl 4162
law 4431
subst 4165 4161 3617 4430 4432
spec 4035 4109 4036
subst 4160 4162 3618 4433 4434
refl 4156
law 4436
subst 4159 4155 3618 4435 4437
spec 4044 4109 4045
subst 4154 4156 3619 4438 4439
refl 4150
law 4441
subst 4153 4149 3619 4440 4442
spec 4053 4109 4054
subst 4148 4150 3620 4443 4444
refl 4144
law 4446
subst 4147 4143 3620 4445 4447
spec 4062 4109 4063
subst 4142 4144 3621 4448 4449
refl 4138
law 4451
subst 4141 4137 3621 4450 4452
spec 4071 4109 4072
subst 4136 4138 3622 4453 4454
* 3577 3584
+ 4075 4456
* 3577 3590
+ 4078 4458
= 4459 1
+ 3584 4456
+ 3590 4458
= 4462 4069
= 4458 1
+ 51 3533
+ 51 4465
+ 51 4466
+ 51 4467
+ 51 4468
+ 51 4469
+ 51 4470
+ 51 4471
+ 51 4472
+ 51 4473
+ 51 4474
+ 51 4475
+ 51 4476
+ 51 4477
+ 51 4478
+ 51 4479
+ 51 4480
+ 51 4481
+ 3584 4482
+ 51 3625
+ 51 4484
+ 51 4485
+ 51 4486
+ 51 4487
+ 51 4488
+ 51 4489
+ 51 4490
+ 51 4491
+ 51 4492
+ 51 4493
+ 51 4494
+ 51 4495
+ 51 4496
+ 51 4497
+ 51 4498
+ 51 4499
+ 51 4500
+ 3590 4501
= 4502 1
+ 3583 4482
+ 51 4504
+ 3589 4501
+ 51 4506
= 4507 308
= 4506 1
+ 3582 4482
+ 51 4510
+ 3588 4501
+ 51 4512
= 4513 308
= 4512 1
+ 3581 4482
+ 51 4516
+ 3587 4501
+ 51 4518
= 4519 308
= 4518 1
+ 3580 4482
+ 51 4522
+ 3586 4501
+ 51 4524
= 4525 308
= 4524 1
+ 308 4482
+ 51 4528
+ 3146 4501
+ 51 4530
= 4531 308
= 4530 1
+ 1 4482
+ 51 4534
+ 5 4501
+ 51 4536
= 4537 308
= 4536 1
+ 1 4481
+ 51 4540
+ 5 4500
+ 51 4542
= 4543 308
= 4542 1
+ 1 4480
+ 51 4546
+ 5 4499
+ 51 4548
= 4549 308
= 4548 1
+ 1 4479
+ 51 4552
+ 5 4498
+ 51 4554
= 4555 308
= 4554 1
+ 1 4478
+ 51 4558
+ 5 4497
+ 51 4560
= 4561 308
= 4560 1
+ 1 4477
+ 51 4564
+ 5 4496
+ 51 4566
= 4567 308
= 4566 1
+ 1 4476
+ 51 4570
+ 5 4495
+ 51 4572
= 4573 308
= 4572 1
+ 1 4475
+ 51 4576
+ 5 4494
+ 51 4578
= 4579 308
= 4578 1
+ 1 4474
+ 51 4582
+ 5 4493
+ 51 4584
= 4585 308
= 4584 1
+ 1 4473
+ 51 4588
+ 5 4492
+ 51 4590
= 4591 308
= 4590 1
+ 1 4472
+ 51 4594
+ 5 4491
+ 51 4596
= 4597 308
= 4596 1
+ 1 4471
+ 51 4600
+ 5 4490
+ 51 4602
= 4603 308
= 4602 1
+ 1 4470
+ 51 4606
+ 5 4489
+ 51 4608
= 4609 308
= 4608 1
+ 1 4469
+ 51 4612
+ 5 4488
+ 51 4614
= 4615 308
= 4614 1
+ 1 4468
+ 51 4618
+ 5 4487
+ 51 4620
= 4621 308
= 4620 1
+ 1 4467
+ 51 4624
+ 5 4486
+ 51 4626
= 4627 308
= 4626 1
+ 1 4466
+ 51 4630
+ 5 4485
+ 51 4632
= 4633 308
= 4632 1
+ 1 4465
+ 51 4636
+ 5 4484
+ 51 4638
= 4639 308
spec 3871 3533 3873
refl 4637
law 4642
subst 4640 4636 4086 4641 4643
spec 3871 4465 3873
subst 4635 4637 4087 4644 4645
refl 4631
law 4647
subst 4634 4630 4087 4646 4648
spec 3871 4466 3873
subst 4629 4631 4088 4649 4650
refl 4625
law 4652
subst 4628 4624 4088 4651 4653
spec 3871 4467 3873
subst 4623 4625 4089 4654 4655
refl 4619
law 4657
subst 4622 4618 4089 4656 4658
spec 3871 4468 3873
subst 4617 4619 4090 4659 4660
refl 4613
law 4662
subst 4616 4612 4090 4661 4663
spec 3871 4469 3873
subst 4611 4613 4091 4664 4665
refl 4607
law 4667
subst 4610 4606 4091 4666 4668
spec 3871 4470 3873
subst 4605 4607 4092 4669 4670
refl 4601
law 4672
subst 4604 4600 4092 4671 4673
spec 3871 4471 3873
subst 4599 4601 4093 4674 4675
refl 4595
law 4677
subst 4598 4594 4093 4676 4678
spec 3871 4472 3873
subst 4593 4595 4094 4679 4680
refl 4589
law 4682
subst 4592 4588 4094 4681 4683
spec 3871 4473 3873
subst 4587 4589 4095 4684 4685
refl 4583
law 4687
subst 4586 4582 4095 4686 4688
spec 3871 4474 3873
subst 4581 4583 4096 4689 4690
refl 4577
law 4692
subst 4580 4576 4096 4691 4693
spec 3871 4475 3873
subst 4575 4577 4097 4694 4695
refl 4571
law 4697
subst 4574 4570 4097 4696 4698
spec 3871 4476 3873
subst 4569 4571 4098 4699 4700
refl 4565
law 4702
subst 4568 4564 4098 4701 4703
spec 3871 4477 3873
subst 4563 4565 4099 4704 4705
refl 4559
law 4707
subst 4562 4558 4099 4706 4708
spec 3871 4478 3873
subst 4557 4559 4100 4709 4710
refl 4553
law 4712
subst 4556 4552 4100 4711 4713
spec 3871 4479 3873
subst 4551 4553 4101 4714 4715
refl 4547
law 4717
subst 4550 4546 4101 4716 4718
spec 3871 4480 3873
subst 4545 4547 4102 4719 4720
refl 4541
law 4722
subst 4544 4540 4102 4721 4723
spec 3871 4481 3873
subst 4539 4541 4103 4724 4725
refl 4535
law 4727
subst 4538 4534 4103 4726 4728
spec 4024 4482 4027
subst 4533 4535 4104 4729 4730
refl 4529
law 4732
subst 4532 4528 4104 4731 4733
spec 4035 4482 4036
subst 4527 4529 4105 4734 4735
refl 4523
law 4737
subst 4526 4522 4105 4736 4738
spec 4044 4482 4045
subst 4521 4523 4106 4739 4740
refl 4517
law 4742
subst 4520 4516 4106 4741 4743
spec 4053 4482 4054
subst 4515 4517 4107 4744 4745
refl 4511
law 4747
subst 4514 4510 4107 4746 4748
spec 4062 4482 4063
subst 4509 4511 4108 4749 4750
refl 4505
law 4752
subst 4508 4504 4108 4751 4753
spec 4071 4482 4072
subst 4503 4505 4109 4754 4755
* 3576 3584
+ 4075 4757
* 3576 3590
+ 4078 4759
= 4760 1
+ 3584 4757
+ 3590 4759
= 4763 4069
= 4759 1
+ 51 3532
+ 51 4766
+ 51 4767
+ 51 4768
+ 51 4769
+ 51 4770
+ 51 4771
+ 51 4772
+ 51 4773
+ 51 4774
+ 51 4775
+ 51 4776
+ 3584 4777
+ 51 3624
+ 51 4779
+ 51 4780
+ 51 4781
+ 51 4782
+ 51 4783
+ 51 4784
+ 51 4785
+ 51 4786
+ 51 4787
+ 51 4788
+ 51 4789
+ 3590 4790
= 4791 1
+ 3583 4777
+ 51 4793
+ 3589 4790
+ 51 4795
= 4796 308
= 4795 1
+ 3582 4777
+ 51 4799
+ 3588 4790
+ 51 4801
= 4802 308
= 4801 1
+ 3581 4777
+ 51 4805
+ 3587 4790
+ 51 4807
= 4808 308
= 4807 1
+ 3580 4777
+ 51 4811
+ 3586 4790
+ 51 4813
= 4814 308
= 4813 1
+ 308 4777
+ 51 4817
+ 3146 4790
+ 51 4819
= 4820 308
= 4819 1
+ 1 4777
+ 51 4823
+ 5 4790
+ 51 4825
= 4826 308
= 4825 1
+ 1 4776
+ 51 4829
+ 5 4789
+ 51 4831
= 4832 308
= 4831 1
+ 1 4775
+ 51 4835
+ 5 4788
+ 51 4837
= 4838 308
= 4837 1
+ 1 4774
+ 51 4841
+ 5 4787
+ 51 4843
= 4844 308
= 4843 1
+ 1 4773
+ 51 4847
+ 5 4786
+ 51 4849
= 4850 308
= 4849 1
+ 1 4772
+ 51 4853
+ 5 4785
+ 51 4855
= 4856 308
= 4855 1
+ 1 4771
+ 51 4859
+ 5 4784
+ 51 4861
= 4862 308
= 4861 1
+ 1 4770
+ 51 4865
+ 5 4783
+ 51 4867
= 4868 308
= 4867 1
+ 1 4769
+ 51 4871
+ 5 4782
+ 51 4873
= 4874 308
= 4873 1
+ 1 4768
+ 51 4877
+ 5 4781
+ 51 4879
= 4880 308
= 4879 1
+ 1 4767
+ 51 4883
+ 5 4780
+ 51 4885
= 4886 308
= 4885 1
+ 1 4766
+ 51 4889
+ 5 4779
+ 51 4891
= 4892 308
spec 3871 3532 3873
refl 4890
law 4895
subst 4893 4889 4465 4894 4896
spec 3871 4766 3873
subst 4888 4890 4466 4897 4898
refl 4884
law 4900
subst 4887 4883 4466 4899 4901
spec 3871 4767 3873
subst 4882 4884 4467 4902 4903
refl 4878
law 4905
subst 4881 4877 4467 4904 4906
spec 3871 4768 3873
subst 4876 4878 4468 4907 4908
refl 4872
law 4910
subst 4875 4871 4468 4909 4911
spec 3871 4769 3873
subst 4870 4872 4469 4912 4913
refl 4866
law 4915
subst 4869 4865 4469 4914 4916
spec 3871 4770 3873
subst 4864 4866 4470 4917 4918
refl 4860
law 4920
subst 4863 4859 4470 4919 4921
spec 3871 4771 3873
subst 4858 4860 4471 4922 4923
refl 4854
law 4925
subst 4857 4853 4471 4924 4926
spec 3871 4772 3873
subst 4852 4854 4472 4927 4928
refl 4848
law 4930
subst 4851 4847 4472 4929 4931
spec 3871 4773 3873
subst 4846 4848 4473 4932 4933
refl 4842
law 4935
subst 4845 4841 4473 4934 4936
spec 3871 4774 3873
subst 4840 4842 4474 4937 4938
refl 4836
law 4940
subst 4839 4835 4474 4939 4941
spec 3871 4775 3873
subst 4834 4836 4475 4942 4943
refl 4830
law 4945
subst 4833 4829 4475 4944 4946
spec 3871 4776 3873
subst 4828 4830 4476 4947 4948
refl 4824
law 4950
subst 4827 4823 4476 4949 4951
spec 4024 4777 4027
subst 4822 4824 4477 4952 4953
refl 4818
law 4955
subst 4821 4817 4477 4954 4956
spec 4035 4777 4036
subst 4816 4818 4478 4957 4958
refl 4812
law 4960
subst 4815 4811 4478 4959 4961
spec 4044 4777 4045
subst 4810 4812 4479 4962 4963
refl 4806
law 4965
subst 4809 4805 4479 4964 4966
spec 4053 4777 4054
subst 4804 4806 4480 4967 4968
refl 4800
law 4970
subst 4803 4799 4480 4969 4971
spec 4062 4777 4063
subst 4798 4800 4481 4972 4973
refl 4794
law 4975
subst 4797 4793 4481 4974 4976
spec 4071 4777 4072
subst 4792 4794 4482 4977 4978
* 3575 3584
+ 4075 4980
* 3575 3590
+ 4078 4982
= 4983 1
+ 3584 4980
+ 3590 4982
= 4986 4069
= 4982 1
+ 3584 3584
+ 3590 3590
= 4990 1
+ 3583 3584
+ 51 4992
+ 3589 3590
+ 51 4994
= 4995 308
= 4994 1
+ 3582 3584
+ 51 4998
+ 3588 3590
+ 51 5000
= 5001 308
= 5000 1
+ 3581 3584
+ 51 5004
+ 3587 3590
+ 51 5006
= 5007 308
= 5006 1
+ 3580 3584
+ 51 5010
+ 3586 3590
+ 51 5012
= 5013 308
= 5012 1
+ 308 3584
+ 51 5016
+ 3146 3590
+ 51 5018
= 5019 308
= 5018 1
+ 1 3584
+ 51 5022
+ 5 3590
+ 51 5024
= 5025 308
= 5024 1
+ 1 3583
+ 51 5028
+ 5 3589
+ 51 5030
= 5031 308
= 5030 1
+ 1 3582
+ 51 5034
+ 5 3588
+ 51 5036
= 5037 308
= 5036 1
+ 1 3581
+ 51 5040
+ 5 3587
+ 51 5042
= 5043 308
= 5042 1
+ 1 3580
+ 51 5046
+ 5 3586
+ 51 5048
= 5049 308
= 5048 1
+ 1 308
+ 51 5052
+ 5 3146
+ 51 5054
= 5055 308
spec 3871 1 3873
refl 5053
law 5058
subst 5056 5052 4766 5057 5059
spec 3871 308 3873
subst 5051 5053 4767 5060 5061
refl 5047
law 5063
subst 5050 5046 4767 5062 5064
spec 3871 3580 3873
subst 5045 5047 4768 5065 5066
refl 5041
law 5068
subst 5044 5040 4768 5067 5069
spec 3871 3581 3873
subst 5039 5041 4769 5070 5071
refl 5035
law 5073
subst 5038 5034 4769 5072 5074
spec 3871 3582 3873
subst 5033 5035 4770 5075 5076
refl 5029
law 5078
subst 5032 5028 4770 5077 5079
spec 3871 3583 3873
subst 5027 5029 4771 5080 5081
refl 5023
law 5083
subst 5026 5022 4771 5082 5084
spec 4024 3584 4027
subst 5021 5023 4772 5085 5086
refl 5017
law 5088
subst 5020 5016 4772 5087 5089
spec 4035 3584 4036
subst 5015 5017 4773 5090 5091
refl 5011
law 5093
subst 5014 5010 4773 5092 5094
spec 4044 3584 4045
subst 5009 5011 4774 5095 5096
refl 5005
law 5098
subst 5008 5004 4774 5097 5099
spec 4053 3584 4054
subst 5003 5005 4775 5100 5101
refl 4999
law 5103
subst 5002 4998 4775 5102 5104
spec 4062 3584 4063
subst 4997 4999 4776 5105 5106
refl 4993
law 5108
subst 4996 4992 4776 5107 5109
spec 4071 3584 4072
subst 4991 4993 4777 5110 5111
+ 4075 4075
+ 4078 4078
= 5114 1
+ 3584 4075
+ 3590 4078
= 5117 4069
= 4078 1
* 51 3583
+ 2819 5120
* 51 3589
+ 2819 5122
= 5123 1
+ 51 5120
+ 51 5122
= 5126 308
= 5122 1
* 51 3582
+ 2819 5129
* 51 3588
+ 2819 5131
= 5132 1
+ 51 5129
+ 51 5131
= 5135 308
= 5131 1
* 51 3581
+ 2819 5138
* 51 3587
+ 2819 5140
= 5141 1
+ 51 5138
+ 51 5140
= 5144 308
= 5140 1
* 51 3580
+ 2819 5147
* 51 3586
+ 2819 5149
= 5150 1
+ 51 5147
+ 51 5149
= 5153 308
= 5149 1
* 51 308
+ 2819 5156
* 51 3146
+ 2819 5158
= 5159 1
+ 51 5156
+ 51 5158
= 5162 308
= 5158 1
+ 2819 55
+ 2819 3126
= 5166 1
+ 51 55
+ 51 3126
= 5169 308
spec 56 1 419
refl 5168
law 5172
subst 5170 55 1 5171 5173
+ 1 3126
= 5166 5175
refl 5165
law 5177
subst 5176 2819 51 2847 5178
subst 5167 5168 308 5174 5179
= 5156 5165
* 51 8
+ 3126 55
= 5182 5183
all 5184
spec 74 51 419
spec 5185 51 5186
spec 5181 1 5187
subst 5164 5165 308 5180 5188
refl 5161
law 5190
subst 5163 5156 308 5189 5191
+ 1 5158
= 5159 5193
refl 5157
law 5195
subst 5194 2819 51 2847 5196
subst 5160 5161 3580 5192 5197
spec 5181 308 5187
subst 5155 5157 3580 5198 5199
refl 5152
law 5201
subst 5154 5147 3580 5200 5202
+ 1 5149
= 5150 5204
refl 5148
law 5206
subst 5205 2819 51 2847 5207
subst 5151 5152 3581 5203 5208
spec 5181 3580 5187
subst 5146 5148 3581 5209 5210
refl 5143
law 5212
subst 5145 5138 3581 5211 5213
+ 1 5140
= 5141 5215
refl 5139
law 5217
subst 5216 2819 51 2847 5218
subst 5142 5143 3582 5214 5219
spec 5181 3581 5187
subst 5137 5139 3582 5220 5221
refl 5134
law 5223
subst 5136 5129 3582 5222 5224
+ 1 5131
= 5132 5226
refl 5130
law 5228
subst 5227 2819 51 2847 5229
subst 5133 5134 3583 5225 5230
spec 5181 3582 5187
subst 5128 5130 3583 5231 5232
refl 5125
law 5234
subst 5127 5120 3583 5233 5235
+ 1 5122
= 5123 5237
refl 5121
law 5239
subst 5238 2819 51 2847 5240
subst 5124 5125 3584 5236 5241
spec 5181 3583 5187
subst 5119 5121 3584 5242 5243
refl 5116
law 5245
subst 5118 4075 3584 5244 5246
+ 1 4078
= 5114 5248
refl 5113
law 5250
subst 5249 4075 3584 5244 5251
subst 5115 5116 4989 5247 5252
* 3575 1
+ 55 55
= 5254 5255
spec 3150 51 3151
spec 5256 3584 5257
subst 4988 5113 4989 5253 5258
subst 4988 4989 4777 5112 5259
refl 4985
law 5261
subst 4987 4980 4777 5260 5262
+ 1 4982
= 4983 5264
refl 4981
law 5266
subst 5265 4075 3584 5244 5267
subst 4984 4985 4778 5263 5268
* 3576 1
+ 55 5254
= 5270 5271
spec 3150 3575 3151
spec 5272 3584 5273
subst 4765 4981 4778 5269 5274
subst 4765 4778 4482 4979 5275
refl 4762
law 5277
subst 4764 4757 4482 5276 5278
+ 1 4759
= 4760 5280
refl 4758
law 5282
subst 5281 4075 3584 5244 5283
subst 4761 4762 4483 5279 5284
* 3577 1
+ 55 5270
= 5286 5287
spec 3150 3576 3151
spec 5288 3584 5289
subst 4464 4758 4483 5285 5290
subst 4464 4483 4109 4756 5291
refl 4461
law 5293
subst 4463 4456 4109 5292 5294
+ 1 4458
= 4459 5296
refl 4457
law 5298
subst 5297 4075 3584 5244 5299
subst 4460 4461 4110 5295 5300
* 3578 1
+ 55 5286
= 5302 5303
spec 3150 3577 3151
spec 5304 3584 5305
subst 4085 4457 4110 5301 5306
subst 4085 4110 3622 4455 5307
refl 4082
law 5309
subst 4084 4076 3622 5308 5310
+ 1 4079
= 4080 5312
refl 4077
law 5314
subst 5313 4075 3584 5244 5315
subst 4081 4082 3623 5311 5316
* 3579 1
+ 55 5302
= 5318 5319
spec 3150 3578 3151
spec 5320 3584 5321
subst 3592 4077 3623 5317 5322
subst 3592 3623 3572 4074 5323
* 3579 3501
* 3579 3520
= 5326 5318
= 3520 1
+ 3579 1
+ 3579 5
= 5330 1
+ 3578 1
+ 51 5332
+ 3578 5
+ 51 5334
= 5335 308
= 5334 1
+ 3577 1
+ 51 5338
+ 3577 5
+ 51 5340
= 5341 308
= 5340 1
+ 3576 1
+ 51 5344
+ 3576 5
+ 51 5346
= 5347 308
= 5346 1
+ 3575 1
+ 51 5350
+ 3575 5
+ 51 5352
= 5353 308
= 5350 3580
spec 4025 51 4026
spec 5355 1 5356
refl 5351
law 5358
subst 5354 5350 3580 5357 5359
= 5344 5351
spec 4025 3575 4026
spec 5361 1 5362
subst 5349 5351 3581 5360 5363
refl 5345
law 5365
subst 5348 5344 3581 5364 5366
= 5338 5345
spec 4025 3576 4026
spec 5368 1 5369
subst 5343 5345 3582 5367 5370
refl 5339
law 5372
subst 5342 5338 3582 5371 5373
= 5332 5339
spec 4025 3577 4026
spec 5375 1 5376
subst 5337 5339 3583 5374 5377
refl 5333
law 5379
subst 5336 5332 3583 5378 5380
= 5329 5333
spec 4025 3578 4026
spec 5382 1 5383
subst 5331 5333 3584 5381 5384
= 3520 13
= 271 1
+ 3578 51
= 5388 1
+ 3577 51
+ 51 5390
= 5391 308
= 5390 1
+ 3576 51
+ 51 5394
= 5395 308
= 5394 1
+ 3575 51
+ 51 5398
= 5399 308
spec 5355 51 5356
refl 5399
law 5402
subst 5400 5398 3576 5401 5403
spec 5361 51 5362
subst 5397 5399 3577 5404 5405
refl 5395
law 5407
subst 5396 5394 3577 5406 5408
spec 5368 51 5369
subst 5393 5395 3578 5409 5410
refl 5391
law 5412
subst 5392 5390 3578 5411 5413
spec 5375 51 5376
subst 5389 5391 3579 5414 5415
s 3578
= 1 5388
+ 3578 0
s 5419
= 5420 180
add0 3578
law 5422
refl 5420
law 5424
subst 5421 5419 3578 5423 5425
addS 3578 0
law 5427
subst 5389 5420 5417 5426 5428
refl 5388
law 5430
subst 5418 5388 5417 5429 5431
= 271 180
= 270 1
s 3577
= 1 5390
+ 3577 0
s 5437
= 5438 180
add0 3577
law 5440
refl 5438
law 5442
subst 5439 5437 3577 5441 5443
addS 3577 0
law 5445
subst 5393 5438 5435 5444 5446
refl 5390
law 5448
subst 5436 5390 5435 5447 5449
= 270 180
= 250 1
s 3576
= 1 5394
+ 3576 0
s 5455
= 5456 180
add0 3576
law 5458
refl 5456
law 5460
subst 5457 5455 3576 5459 5461
addS 3576 0
law 5463
subst 5397 5456 5453 5462 5464
refl 5394
law 5466
subst 5454 5394 5453 5465 5467
= 250 180
= 228 1
s 3575
= 1 5398
= 5398 1
+ 3575 0
s 5474
= 5475 180
add0 3575
law 5477
refl 5475
law 5479
subst 5476 5474 3575 5478 5480
addS 3575 0
law 5482
subst 5473 5475 5471 5481 5483
refl 5398
law 5485
subst 5472 5398 5471 5484 5486
= 228 180
= 1 3575
= 3575 1
+ 51 0
s 5491
= 5492 180
add0 51
law 5494
refl 5492
law 5496
subst 5493 5491 51 5495 5497
addS 51 0
law 5499
subst 5490 5492 227 5498 5500
refl 3575
law 5502
subst 5489 3575 227 5501 5503
refl 228
law 5505
subst 5488 227 3575 5504 5506
subst 5470 5471 5398 5487 5507
subst 5470 5398 3576 5401 5508
refl 250
law 5510
subst 5469 228 3576 5509 5511
subst 5452 5453 5394 5468 5512
subst 5452 5394 3577 5406 5513
refl 270
law 5515
subst 5451 250 3577 5514 5516
subst 5434 5435 5390 5450 5517
subst 5434 5390 3578 5411 5518
refl 271
law 5520
subst 5433 270 3578 5519 5521
subst 5387 5417 5388 5432 5522
subst 5387 5388 3579 5416 5523
refl 3501
law 5525
subst 5386 271 3579 5524 5526
subst 5328 5329 3584 5385 5527
refl 5325
law 5529
subst 5327 3501 3584 5528 5530
* 1 3520
= 3526 5532
= 259 1
* 3575 3576
= 5535 1
+ 3576 3576
= 5537 1
+ 3575 3576
+ 51 5539
= 5540 308
spec 5355 3576 5356
refl 5540
law 5543
subst 5541 5539 3578 5542 5544
spec 5361 3576 5362
subst 5538 5540 3579 5545 5546
* 51 3576
+ 5548 5548
= 5549 1
+ 3576 5548
= 5551 5344
= 5548 1
* 51 3575
+ 2819 5554
= 5555 1
+ 51 5554
= 5557 308
= 5554 1
+ 2819 2819
= 5560 1
+ 51 2819
= 5562 308
refl 5562
law 5564
subst 5563 2819 51 2847 5565
+ 1 2819
= 5560 5567
refl 5560
law 5569
subst 5568 2819 51 2847 5570
subst 5561 5562 3575 5566 5571
spec 5181 51 5187
subst 5559 5560 3575 5572 5573
refl 5557
law 5575
subst 5558 5554 3575 5574 5576
+ 1 5554
= 5555 5578
refl 5555
law 5580
subst 5579 2819 51 2847 5581
subst 5556 5557 3576 5577 5582
spec 5181 3575 5187
subst 5553 5555 3576 5583 5584
refl 5551
law 5586
subst 5552 5548 3576 5585 5587
+ 1 5548
= 5549 5589
refl 5549
law 5591
subst 5590 5548 3576 5585 5592
subst 5550 5551 5537 5588 5593
spec 5256 3576 5257
subst 5536 5549 5537 5594 5595
subst 5536 5537 3579 5547 5596
* 3575 228
= 5598 5254
refl 5598
law 5600
subst 5599 228 3576 5509 5601
* 1 228
= 259 5603
refl 259
law 5605
subst 5604 227 3575 5504 5606
subst 5534 5598 5535 5602 5607
subst 5534 5535 3579 5597 5608
refl 3518
law 5610
subst 5533 259 3579 5609 5611
subst 3574 5325 3585 5531 5612
subst 3574 3585 3572 5324 5613
subst 3573 3518 3572 5614 5611
+ 51 3622
+ 51 5616
+ 51 5617
+ 51 5618
+ 51 5619
+ 51 5620
+ 5621 1
+ 51 3657
+ 51 5623
+ 51 5624
+ 51 5625
+ 51 5626
+ 51 5627
+ 5628 5
= 5629 1
+ 5620 1
+ 51 5631
+ 5627 5
+ 51 5633
= 5634 308
= 5633 1
+ 5619 1
+ 51 5637
+ 5626 5
+ 51 5639
= 5640 308
= 5639 1
+ 5618 1
+ 51 5643
+ 5625 5
+ 51 5645
= 5646 308
= 5645 1
+ 5617 1
+ 51 5649
+ 5624 5
+ 51 5651
= 5652 308
= 5651 1
+ 5616 1
+ 51 5655
+ 5623 5
+ 51 5657
= 5658 308
= 5657 1
+ 3622 1
+ 51 5661
+ 3657 5
+ 51 5663
= 5664 308
= 5663 1
+ 3621 1
+ 51 5667
+ 3656 5
+ 51 5669
= 5670 308
= 5669 1
+ 3620 1
+ 51 5673
+ 3655 5
+ 51 5675
= 5676 308
= 5675 1
+ 3619 1
+ 51 5679
+ 3654 5
+ 51 5681
= 5682 308
= 5681 1
+ 3618 1
+ 51 5685
+ 3653 5
+ 51 5687
= 5688 308
= 5687 1
+ 3617 1
+ 51 5691
+ 3652 5
+ 51 5693
= 5694 308
= 5693 1
+ 3616 1
+ 51 5697
+ 3651 5
+ 51 5699
= 5700 308
= 5699 1
+ 3615 1
+ 51 5703
+ 3650 5
+ 51 5705
= 5706 308
= 5705 1
+ 3614 1
+ 51 5709
+ 3649 5
+ 51 5711
= 5712 308
= 5711 1
+ 3613 1
+ 51 5715
+ 3648 5
+ 51 5717
= 5718 308
= 5717 1
+ 3612 1
+ 51 5721
+ 3647 5
+ 51 5723
= 5724 308
= 5723 1
+ 3611 1
+ 51 5727
+ 3646 5
+ 51 5729
= 5730 308
= 5729 1
+ 3610 1
+ 51 5733
+ 3645 5
+ 51 5735
= 5736 308
= 5735 1
+ 3609 1
+ 51 5739
+ 3644 5
+ 51 5741
= 5742 308
= 5741 1
+ 3608 1
+ 51 5745
+ 3643 5
+ 51 5747
= 5748 308
= 5747 1
+ 3607 1
+ 51 5751
+ 3642 5
+ 51 5753
= 5754 308
= 5753 1
+ 3606 1
+ 51 5757
+ 3641 5
+ 51 5759
= 5760 308
= 5759 1
+ 3605 1
+ 51 5763
+ 3640 5
+ 51 5765
= 5766 308
= 5765 1
+ 3604 1
+ 51 5769
+ 3639 5
+ 51 5771
= 5772 308
= 5771 1
+ 3603 1
+ 51 5775
+ 3638 5
+ 51 5777
= 5778 308
= 5777 1
+ 3602 1
+ 51 5781
+ 3637 5
+ 51 5783
= 5784 308
= 5783 1
+ 3601 1
+ 51 5787
+ 3636 5
+ 51 5789
= 5790 308
= 5789 1
+ 3600 1
+ 51 5793
+ 3635 5
+ 51 5795
= 5796 308
= 5795 1
+ 3599 1
+ 51 5799
+ 3634 5
+ 51 5801
= 5802 308
= 5801 1
+ 3598 1
+ 51 5805
+ 3633 5
+ 51 5807
= 5808 308
= 5807 1
+ 3597 1
+ 51 5811
+ 3632 5
+ 51 5813
= 5814 308
= 5813 1
+ 3596 1
+ 51 5817
+ 3631 5
+ 51 5819
= 5820 308
= 5819 1
+ 3595 1
+ 51 5823
+ 3630 5
+ 51 5825
= 5826 308
= 5825 1
+ 3594 1
+ 51 5829
+ 3629 5
+ 51 5831
= 5832 308
= 5831 1
+ 3593 1
+ 51 5835
+ 3628 5
+ 51 5837
= 5838 308
= 5837 1
+ 3535 1
+ 51 5841
+ 3627 5
+ 51 5843
= 5844 308
= 5843 1
+ 3534 1
+ 1 5847
+ 3626 5
+ 5 5849
= 5850 8
= 5849 1
+ 3533 1
+ 1 5853
+ 3625 5
+ 5 5855
= 5856 8
= 5855 1
+ 3532 1
+ 1 5859
+ 3624 5
+ 5 5861
= 5862 8
+ 3624 1
+ 5 8
= 5864 5865
spec 23 1 419
spec 22 1 5867
spec 5866 1 5868
refl 5860
law 5870
subst 5863 5859 3533 5869 5871
+ 3625 1
+ 5 5864
= 5873 5874
spec 22 3532 5867
spec 5875 1 5876
subst 5858 5860 3534 5872 5877
refl 5854
law 5879
subst 5857 5853 3534 5878 5880
+ 3626 1
+ 5 5873
= 5882 5883
spec 22 3533 5867
spec 5884 1 5885
subst 5852 5854 3535 5881 5886
refl 5848
law 5888
subst 5851 5847 3535 5887 5889
+ 3627 1
+ 5 5882
= 5891 5892
spec 22 3534 5867
spec 5893 1 5894
subst 5846 5848 3536 5890 5895
refl 5842
law 5897
subst 5845 5841 3536 5896 5898
+ 3628 1
+ 51 5891
= 5900 5901
spec 4025 3535 4026
spec 5902 1 5903
subst 5840 5842 3537 5899 5904
refl 5836
law 5906
subst 5839 5835 3537 5905 5907
+ 3629 1
+ 51 5900
= 5909 5910
spec 4025 3593 4026
spec 5911 1 5912
subst 5834 5836 3538 5908 5913
refl 5830
law 5915
subst 5833 5829 3538 5914 5916
+ 3630 1
+ 51 5909
= 5918 5919
spec 4025 3594 4026
spec 5920 1 5921
subst 5828 5830 3539 5917 5922
refl 5824
law 5924
subst 5827 5823 3539 5923 5925
+ 3631 1
+ 51 5918
= 5927 5928
spec 4025 3595 4026
spec 5929 1 5930
subst 5822 5824 3540 5926 5931
refl 5818
law 5933
subst 5821 5817 3540 5932 5934
+ 3632 1
+ 51 5927
= 5936 5937
spec 4025 3596 4026
spec 5938 1 5939
subst 5816 5818 3541 5935 5940
refl 5812
law 5942
subst 5815 5811 3541 5941 5943
+ 3633 1
+ 51 5936
= 5945 5946
spec 4025 3597 4026
spec 5947 1 5948
subst 5810 5812 3542 5944 5949
refl 5806
law 5951
subst 5809 5805 3542 5950 5952
+ 3634 1
+ 51 5945
= 5954 5955
spec 4025 3598 4026
spec 5956 1 5957
subst 5804 5806 3543 5953 5958
refl 5800
law 5960
subst 5803 5799 3543 5959 5961
+ 3635 1
+ 51 5954
= 5963 5964
spec 4025 3599 4026
spec 5965 1 5966
subst 5798 5800 3544 5962 5967
refl 5794
law 5969
subst 5797 5793 3544 5968 5970
+ 3636 1
+ 51 5963
= 5972 5973
spec 4025 3600 4026
spec 5974 1 5975
subst 5792 5794 3545 5971 5976
refl 5788
law 5978
subst 5791 5787 3545 5977 5979
+ 3637 1
+ 51 5972
= 5981 5982
spec 4025 3601 4026
spec 5983 1 5984
subst 5786 5788 3546 5980 5985
refl 5782
law 5987
subst 5785 5781 3546 5986 5988
+ 3638 1
+ 51 5981
= 5990 5991
spec 4025 3602 4026
spec 5992 1 5993
subst 5780 5782 3547 5989 5994
refl 5776
law 5996
subst 5779 5775 3547 5995 5997
+ 3639 1
+ 51 5990
= 5999 6000
spec 4025 3603 4026
spec 6001 1 6002
subst 5774 5776 3548 5998 6003
refl 5770
law 6005
subst 5773 5769 3548 6004 6006
+ 3640 1
+ 51 5999
= 6008 6009
spec 4025 3604 4026
spec 6010 1 6011
subst 5768 5770 3549 6007 6012
refl 5764
law 6014
subst 5767 5763 3549 6013 6015
+ 3641 1
+ 51 6008
= 6017 6018
spec 4025 3605 4026
spec 6019 1 6020
subst 5762 5764 3550 6016 6021
refl 5758
law 6023
subst 5761 5757 3550 6022 6024
+ 3642 1
+ 51 6017
= 6026 6027
spec 4025 3606 4026
spec 6028 1 6029
subst 5756 5758 3551 6025 6030
refl 5752
law 6032
subst 5755 5751 3551 6031 6033
+ 3643 1
+ 51 6026
= 6035 6036
spec 4025 3607 4026
spec 6037 1 6038
subst 5750 5752 3552 6034 6039
refl 5746
law 6041
subst 5749 5745 3552 6040 6042
+ 3644 1
+ 51 6035
= 6044 6045
spec 4025 3608 4026
spec 6046 1 6047
subst 5744 5746 3553 6043 6048
refl 5740
law 6050
subst 5743 5739 3553 6049 6051
+ 3645 1
+ 51 6044
= 6053 6054
spec 4025 3609 4026
spec 6055 1 6056
subst 5738 5740 3554 6052 6057
refl 5734
law 6059
subst 5737 5733 3554 6058 6060
+ 3646 1
+ 51 6053
= 6062 6063
spec 4025 3610 4026
spec 6064 1 6065
subst 5732 5734 3555 6061 6066
refl 5728
law 6068
subst 5731 5727 3555 6067 6069
+ 3647 1
+ 51 6062
= 6071 6072
spec 4025 3611 4026
spec 6073 1 6074
subst 5726 5728 3556 6070 6075
refl 5722
law 6077
subst 5725 5721 3556 6076 6078
+ 3648 1
+ 51 6071
= 6080 6081
spec 4025 3612 4026
spec 6082 1 6083
subst 5720 5722 3557 6079 6084
refl 5716
law 6086
subst 5719 5715 3557 6085 6087
+ 3649 1
+ 51 6080
= 6089 6090
spec 4025 3613 4026
spec 6091 1 6092
subst 5714 5716 3558 6088 6093
refl 5710
law 6095
subst 5713 5709 3558 6094 6096
+ 3650 1
+ 51 6089
= 6098 6099
spec 4025 3614 4026
spec 6100 1 6101
subst 5708 5710 3559 6097 6102
refl 5704
law 6104
subst 5707 5703 3559 6103 6105
+ 3651 1
+ 51 6098
= 6107 6108
spec 4025 3615 4026
spec 6109 1 6110
subst 5702 5704 3560 6106 6111
refl 5698
law 6113
subst 5701 5697 3560 6112 6114
+ 3652 1
+ 51 6107
= 6116 6117
spec 4025 3616 4026
spec 6118 1 6119
subst 5696 5698 3561 6115 6120
refl 5692
law 6122
subst 5695 5691 3561 6121 6123
+ 3653 1
+ 51 6116
= 6125 6126
spec 4025 3617 4026
spec 6127 1 6128
subst 5690 5692 3562 6124 6129
refl 5686
law 6131
subst 5689 5685 3562 6130 6132
+ 3654 1
+ 51 6125
= 6134 6135
spec 4025 3618 4026
spec 6136 1 6137
subst 5684 5686 3563 6133 6138
refl 5680
law 6140
subst 5683 5679 3563 6139 6141
+ 3655 1
+ 51 6134
= 6143 6144
spec 4025 3619 4026
spec 6145 1 6146
subst 5678 5680 3564 6142 6147
refl 5674
law 6149
subst 5677 5673 3564 6148 6150
+ 3656 1
+ 51 6143
= 6152 6153
spec 4025 3620 4026
spec 6154 1 6155
subst 5672 5674 3565 6151 6156
refl 5668
law 6158
subst 5671 5667 3565 6157 6159
+ 3657 1
+ 51 6152
= 6161 6162
spec 4025 3621 4026
spec 6163 1 6164
subst 5666 5668 3566 6160 6165
refl 5662
law 6167
subst 5665 5661 3566 6166 6168
+ 5623 1
+ 51 6161
= 6170 6171
spec 4025 3622 4026
spec 6172 1 6173
subst 5660 5662 3567 6169 6174
refl 5656
law 6176
subst 5659 5655 3567 6175 6177
+ 5624 1
+ 51 6170
= 6179 6180
spec 4025 5616 4026
spec 6181 1 6182
subst 5654 5656 3568 6178 6183
refl 5650
law 6185
subst 5653 5649 3568 6184 6186
+ 5625 1
+ 51 6179
= 6188 6189
spec 4025 5617 4026
spec 6190 1 6191
subst 5648 5650 3569 6187 6192
refl 5644
law 6194
subst 5647 5643 3569 6193 6195
+ 5626 1
+ 51 6188
= 6197 6198
spec 4025 5618 4026
spec 6199 1 6200
subst 5642 5644 3570 6196 6201
refl 5638
law 6203
subst 5641 5637 3570 6202 6204
+ 5627 1
+ 51 6197
= 6206 6207
spec 4025 5619 4026
spec 6208 1 6209
subst 5636 5638 3571 6205 6210
refl 5632
law 6212
subst 5635 5631 3571 6211 6213
+ 5628 1
+ 51 6206
= 6215 6216
spec 4025 5620 4026
spec 6217 1 6218
subst 5630 5632 3572 6214 6219
= 3530 13
= 3524 1
+ 51 4777
+ 51 6223
+ 51 6224
+ 51 6225
+ 51 6226
+ 51 6227
+ 6228 4482
+ 51 4790
+ 51 6230
+ 51 6231
+ 51 6232
+ 51 6233
+ 51 6234
+ 6235 4501
= 6236 1
+ 6227 4482
+ 51 6238
+ 6234 4501
+ 51 6240
= 6241 308
= 6240 1
+ 6226 4482
+ 51 6244
+ 6233 4501
+ 51 6246
= 6247 308
= 6246 1
+ 6225 4482
+ 51 6250
+ 6232 4501
+ 51 6252
= 6253 308
= 6252 1
+ 6224 4482
+ 51 6256
+ 6231 4501
+ 51 6258
= 6259 308
= 6258 1
+ 6223 4482
+ 51 6262
+ 6230 4501
+ 51 6264
= 6265 308
= 6264 1
+ 4777 4482
+ 51 6268
+ 4790 4501
+ 51 6270
= 6271 308
= 6270 1
+ 4776 4482
+ 51 6274
+ 4789 4501
+ 51 6276
= 6277 308
= 6276 1
+ 4775 4482
+ 51 6280
+ 4788 4501
+ 51 6282
= 6283 308
= 6282 1
+ 4774 4482
+ 51 6286
+ 4787 4501
+ 51 6288
= 6289 308
= 6288 1
+ 4773 4482
+ 51 6292
+ 4786 4501
+ 51 6294
= 6295 308
= 6294 1
+ 4772 4482
+ 51 6298
+ 4785 4501
+ 51 6300
= 6301 308
= 6300 1
+ 4771 4482
+ 51 6304
+ 4784 4501
+ 51 6306
= 6307 308
= 6306 1
+ 4770 4482
+ 51 6310
+ 4783 4501
+ 51 6312
= 6313 308
= 6312 1
+ 4769 4482
+ 51 6316
+ 4782 4501
+ 51 6318
= 6319 308
= 6318 1
+ 4768 4482
+ 51 6322
+ 4781 4501
+ 51 6324
= 6325 308
= 6324 1
+ 4767 4482
+ 51 6328
+ 4780 4501
+ 51 6330
= 6331 308
= 6330 1
+ 4766 4482
+ 51 6334
+ 4779 4501
+ 51 6336
= 6337 308
= 6336 1
+ 3532 4482
+ 51 6340
+ 3624 4501
+ 51 6342
= 6343 308
= 6342 1
+ 1 4534
+ 5 4536
= 6347 8
refl 6346
law 6349
subst 6348 4534 4103 4726 6350
spec 5866 4482 5868
subst 6345 6346 4203 6351 6352
subst 6345 4203 3610 4395 6353
refl 6341
law 6355
subst 6344 6340 3610 6354 6356
+ 4779 1
+ 51 5864
= 6358 6359
spec 4025 3532 4026
spec 6360 4482 6361
subst 6339 6341 3611 6357 6362
refl 6335
law 6364
subst 6338 6334 3611 6363 6365
+ 4780 1
+ 51 6358
= 6367 6368
spec 4025 4766 4026
spec 6369 4482 6370
subst 6333 6335 3612 6366 6371
refl 6329
law 6373
subst 6332 6328 3612 6372 6374
+ 4781 1
+ 51 6367
= 6376 6377
spec 4025 4767 4026
spec 6378 4482 6379
subst 6327 6329 3613 6375 6380
refl 6323
law 6382
subst 6326 6322 3613 6381 6383
+ 4782 1
+ 51 6376
= 6385 6386
spec 4025 4768 4026
spec 6387 4482 6388
subst 6321 6323 3614 6384 6389
refl 6317
law 6391
subst 6320 6316 3614 6390 6392
+ 4783 1
+ 51 6385
= 6394 6395
spec 4025 4769 4026
spec 6396 4482 6397
subst 6315 6317 3615 6393 6398
refl 6311
law 6400
subst 6314 6310 3615 6399 6401
+ 4784 1
+ 51 6394
= 6403 6404
spec 4025 4770 4026
spec 6405 4482 6406
subst 6309 6311 3616 6402 6407
refl 6305
law 6409
subst 6308 6304 3616 6408 6410
+ 4785 1
+ 51 6403
= 6412 6413
spec 4025 4771 4026
spec 6414 4482 6415
subst 6303 6305 3617 6411 6416
refl 6299
law 6418
subst 6302 6298 3617 6417 6419
+ 4786 1
+ 51 6412
= 6421 6422
spec 4025 4772 4026
spec 6423 4482 6424
subst 6297 6299 3618 6420 6425
refl 6293
law 6427
subst 6296 6292 3618 6426 6428
+ 4787 1
+ 51 6421
= 6430 6431
spec 4025 4773 4026
spec 6432 4482 6433
subst 6291 6293 3619 6429 6434
refl 6287
law 6436
subst 6290 6286 3619 6435 6437
+ 4788 1
+ 51 6430
= 6439 6440
spec 4025 4774 4026
spec 6441 4482 6442
subst 6285 6287 3620 6438 6443
refl 6281
law 6445
subst 6284 6280 3620 6444 6446
+ 4789 1
+ 51 6439
= 6448 6449
spec 4025 4775 4026
spec 6450 4482 6451
subst 6279 6281 3621 6447 6452
refl 6275
law 6454
subst 6278 6274 3621 6453 6455
+ 4790 1
+ 51 6448
= 6457 6458
spec 4025 4776 4026
spec 6459 4482 6460
subst 6273 6275 3622 6456 6461
refl 6269
law 6463
subst 6272 6268 3622 6462 6464
+ 6230 1
+ 51 6457
= 6466 6467
spec 4025 4777 4026
spec 6468 4482 6469
subst 6267 6269 5616 6465 6470
refl 6263
law 6472
subst 6266 6262 5616 6471 6473
+ 6231 1
+ 51 6466
= 6475 6476
spec 4025 6223 4026
spec 6477 4482 6478
subst 6261 6263 5617 6474 6479
refl 6257
law 6481
subst 6260 6256 5617 6480 6482
+ 6232 1
+ 51 6475
= 6484 6485
spec 4025 6224 4026
spec 6486 4482 6487
subst 6255 6257 5618 6483 6488
refl 6251
law 6490
subst 6254 6250 5618 6489 6491
+ 6233 1
+ 51 6484
= 6493 6494
spec 4025 6225 4026
spec 6495 4482 6496
subst 6249 6251 5619 6492 6497
refl 6245
law 6499
subst 6248 6244 5619 6498 6500
+ 6234 1
+ 51 6493
= 6502 6503
spec 4025 6226 4026
spec 6504 4482 6505
subst 6243 6245 5620 6501 6506
refl 6239
law 6508
subst 6242 6238 5620 6507 6509
+ 6235 1
+ 51 6502
= 6511 6512
spec 4025 6227 4026
spec 6513 4482 6514
subst 6237 6239 5621 6510 6515
+ 6228 3515
+ 6235 3523
= 6518 6511
= 3523 1
* 3576 3501
* 3576 3520
= 6522 5270
refl 6521
law 6524
subst 6523 3501 3584 5528 6525
= 3523 5532
refl 3515
law 6528
subst 6527 228 3576 5509 6529
subst 6520 6521 4757 6526 6530
subst 6520 4757 4482 5276 6531
refl 6517
law 6533
subst 6519 3515 4482 6532 6534
+ 1 3523
= 3524 6536
= 3522 1
+ 3579 4777
+ 3579 4790
= 6540 1
+ 3578 4777
+ 51 6542
+ 3578 4790
+ 51 6544
= 6545 308
= 6544 1
+ 3577 4777
+ 51 6548
+ 3577 4790
+ 51 6550
= 6551 308
= 6550 1
+ 3576 4777
+ 51 6554
+ 3576 4790
+ 51 6556
= 6557 308
= 6556 1
+ 3575 4777
+ 51 6560
+ 3575 4790
+ 51 6562
= 6563 308
spec 5355 4777 5356
refl 6561
law 6566
subst 6564 6560 6224 6565 6567
spec 5361 4777 5362
subst 6559 6561 6225 6568 6569
refl 6555
law 6571
subst 6558 6554 6225 6570 6572
spec 5368 4777 5369
subst 6553 6555 6226 6573 6574
refl 6549
law 6576
subst 6552 6548 6226 6575 6577
spec 5375 4777 5376
subst 6547 6549 6227 6578 6579
refl 6543
law 6581
subst 6546 6542 6227 6580 6582
spec 5382 4777 5383
subst 6541 6543 6228 6583 6584
+ 3579 3513
+ 3579 3521
= 6587 5329
= 3521 1
* 3575 3501
* 3575 3520
= 6591 5254
refl 6590
law 6593
subst 6592 3501 3584 5528 6594
= 3521 5532
refl 3513
law 6597
subst 6596 227 3575 5504 6598
subst 6589 6590 4980 6595 6599
subst 6589 4980 4777 5260 6600
refl 6586
law 6602
subst 6588 3513 4777 6601 6603
+ 1 3521
= 3522 6605
refl 3514
law 6607
subst 6606 259 3579 5609 6608
subst 6538 6586 6539 6604 6609
subst 6538 6539 6228 6585 6610
refl 3516
law 6612
subst 6537 3514 6228 6611 6613
subst 6222 6517 6229 6535 6614
subst 6222 6229 5621 6516 6615
refl 3517
law 6617
subst 6221 3516 5621 6616 6618
subst 3531 5622 3572 6220 6619
subst 3531 3572 3518 5615 6620
mp 3519 3529 6621
intro 6622
subst 3456 3501 5 419 6623
mp 3512 419 6624
intro 6625
gen 6626
mp 3504 3508 6627
intro 6628
dne 6629
mp 3456 3500 6630
mp 3449 3451 6631
intro 6632
dne 6633
intro 6634
gen 6635
mp 277 3445 6636
intro 6637
= 242 240
imp 6639 89
all 6640
imp 6641 89
* 243 1
spec 176 6643 419
+ 245 1
= 6645 240
imp 6646 89
all 6647
imp 6648 89
* 227 107
* 6650 17
s 6651
+ 6652 1
+ 6650 239
+ 6654 215
= 6653 6655
imp 6656 89
all 6657
imp 6658 89
+ 6655 1
= 6660 5
imp 6661 89
all 6662
imp 6663 89
= 6653 5
imp 6665 89
all 6666
imp 6667 89
imp 6664 6668
imp 6659 6669
* 227 122
* 6671 107
s 6672
+ 6673 1
= 6674 17
imp 6675 89
all 6676
imp 6677 89
= 6674 5
imp 6679 89
all 6680
imp 6681 89
imp 103 6682
imp 6678 6683
all 6684
+ 243 3492
+ 6686 59
s 6643
spec 120 6688 419
spec 6685 6687 6689
spec 6670 6643 6690
mp 249 6691 419
+ 250 1
= 6693 17
imp 6694 89
all 6695
imp 254 89
= 226 5
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
= 8 107
imp 6703 89
all 6704
imp 6705 89
imp 6702 6706
spec 213 5 419
spec 6707 250 6708
mp 6697 6709 419
= 6660 6651
imp 6711 89
all 6712
imp 6713 89
= 6693 107
imp 6715 89
all 6716
imp 6717 89
= 6693 122
imp 6719 89
all 6720
imp 6721 89
= 123 5
imp 6723 89
all 6724
imp 6725 89
= 6693 5
imp 6727 89
all 6728
imp 6729 89
imp 6726 6730
imp 6722 6731
imp 6696 89
imp 103 6730
imp 6733 6734
all 6735
spec 120 250 419
spec 6736 17 6737
spec 6732 5 6738
= 226 250
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
= 303 5
imp 6745 89
all 6746
imp 6747 89
imp 6748 89
= 8 122
imp 6750 89
all 6751
imp 6752 89
imp 6749 6753
spec 213 17 419
spec 6754 250 6755
mp 6744 6756 419
mp 6718 6739 6757
mp 112 6758 419
+ 6671 6650
* 122 107
+ 6760 6761
+ 6762 1
= 6763 6672
imp 6764 89
all 6765
imp 6766 89
+ 243 6671
+ 6768 790
+ 6769 1
* 243 122
= 6770 6771
imp 6772 89
all 6773
imp 6774 89
+ 250 5
+ 250 107
* 227 6777
+ 6778 243
* 6777 5
+ 6779 6780
+ 6781 1
* 6778 5
= 6782 6783
imp 6784 89
all 6785
imp 6786 89
* 227 6776
* 227 6693
+ 6788 6789
* 6776 6693
+ 6790 6791
+ 6792 6687
* 6788 6693
= 6793 6794
+ 250 17
* 227 6796
+ 6797 6788
* 6796 6776
+ 6798 6799
+ 6800 1
* 6797 6776
= 6801 6802
imp 6803 89
spec 6804 6687 419
+ 6800 245
= 6806 1
+ 5 3627
+ 5 6808
+ 5 6809
+ 64 6810
+ 64 6811
+ 1 6812
+ 1 6813
+ 1 6814
+ 1 6815
+ 1 6816
+ 1 6817
+ 1 6818
+ 1 6819
+ 51 6820
+ 51 6821
+ 51 6822
+ 51 6823
+ 51 6824
+ 51 6825
+ 51 6826
+ 51 6827
+ 51 6828
+ 51 6829
+ 51 6830
+ 51 6831
+ 51 6832
+ 51 6833
+ 51 6834
+ 51 6835
+ 51 6836
+ 51 6837
+ 51 6838
+ 51 6839
+ 51 6840
+ 51 6841
+ 51 6842
+ 51 6843
+ 51 6844
+ 51 6845
+ 51 6846
+ 51 6847
+ 51 6848
+ 51 6849
+ 51 6850
+ 51 6851
= 1 6802
= 6802 1
* 4786 3582
+ 17 17
+ 51 6856
+ 51 6857
+ 51 6858
+ 51 6859
+ 51 6860
+ 51 6861
+ 51 6862
+ 51 6863
* 6864 3588
= 6865 1
+ 51 6819
+ 51 6867
+ 51 6868
+ 51 6869
+ 51 6870
+ 51 6871
+ 51 6872
+ 51 6873
+ 51 6874
+ 51 6875
+ 51 6876
+ 51 6877
+ 51 6878
+ 51 6879
+ 51 6880
+ 51 6881
+ 51 6882
+ 51 6883
+ 51 6884
+ 51 6885
+ 51 6886
+ 51 6887
+ 51 6888
+ 51 6889
+ 51 6890
+ 51 6891
+ 51 6892
+ 51 6893
+ 3582 6894
* 5 17
+ 17 6856
+ 17 6897
+ 17 6898
+ 17 6899
+ 17 6900
+ 17 6901
+ 6896 6902
+ 6896 6903
+ 5 6904
+ 5 6905
+ 5 6906
+ 5 6907
+ 5 6908
+ 5 6909
+ 5 6910
+ 51 6911
+ 51 6912
+ 51 6913
+ 51 6914
+ 51 6915
+ 51 6916
+ 51 6917
+ 51 6918
+ 51 6919
+ 51 6920
+ 51 6921
+ 51 6922
+ 51 6923
+ 51 6924
+ 51 6925
+ 51 6926
+ 51 6927
+ 51 6928
+ 51 6929
+ 51 6930
+ 51 6931
+ 51 6932
+ 51 6933
+ 51 6934
+ 51 6935
+ 51 6936
+ 51 6937
+ 51 6938
+ 3588 6939
= 6940 1
+ 3581 6894
+ 51 6942
+ 3587 6939
+ 51 6944
= 6945 308
= 6944 1
+ 3580 6894
+ 51 6948
+ 3586 6939
+ 51 6950
= 6951 308
= 6950 1
+ 308 6894
+ 51 6954
+ 3146 6939
+ 51 6956
= 6957 308
= 6956 1
+ 1 6894
+ 51 6960
+ 5 6939
+ 51 6962
= 6963 308
= 6962 1
+ 1 6893
+ 51 6966
+ 5 6938
+ 51 6968
= 6969 308
= 6968 1
+ 1 6892
+ 51 6972
+ 5 6937
+ 51 6974
= 6975 308
= 6974 1
+ 1 6891
+ 51 6978
+ 5 6936
+ 51 6980
= 6981 308
= 6980 1
+ 1 6890
+ 51 6984
+ 5 6935
+ 51 6986
= 6987 308
= 6986 1
+ 1 6889
+ 51 6990
+ 5 6934
+ 51 6992
= 6993 308
= 6992 1
+ 1 6888
+ 51 6996
+ 5 6933
+ 51 6998
= 6999 308
= 6998 1
+ 1 6887
+ 51 7002
+ 5 6932
+ 51 7004
= 7005 308
= 7004 1
+ 1 6886
+ 51 7008
+ 5 6931
+ 51 7010
= 7011 308
= 7010 1
+ 1 6885
+ 51 7014
+ 5 6930
+ 51 7016
= 7017 308
= 7016 1
+ 1 6884
+ 51 7020
+ 5 6929
+ 51 7022
= 7023 308
= 7022 1
+ 1 6883
+ 51 7026
+ 5 6928
+ 51 7028
= 7029 308
= 7028 1
+ 1 6882
+ 51 7032
+ 5 6927
+ 51 7034
= 7035 308
= 7034 1
+ 1 6881
+ 51 7038
+ 5 6926
+ 51 7040
= 7041 308
= 7040 1
+ 1 6880
+ 51 7044
+ 5 6925
+ 51 7046
= 7047 308
= 7046 1
+ 1 6879
+ 51 7050
+ 5 6924
+ 51 7052
= 7053 308
= 7052 1
+ 1 6878
+ 51 7056
+ 5 6923
+ 51 7058
= 7059 308
= 7058 1
+ 1 6877
+ 51 7062
+ 5 6922
+ 51 7064
= 7065 308
= 7064 1
+ 1 6876
+ 51 7068
+ 5 6921
+ 51 7070
= 7071 308
= 7070 1
+ 1 6875
+ 51 7074
+ 5 6920
+ 51 7076
= 7077 308
= 7076 1
+ 1 6874
+ 51 7080
+ 5 6919
+ 51 7082
= 7083 308
= 7082 1
+ 1 6873
+ 51 7086
+ 5 6918
+ 51 7088
= 7089 308
= 7088 1
+ 1 6872
+ 51 7092
+ 5 6917
+ 51 7094
= 7095 308
= 7094 1
+ 1 6871
+ 51 7098
+ 5 6916
+ 51 7100
= 7101 308
= 7100 1
+ 1 6870
+ 51 7104
+ 5 6915
+ 51 7106
= 7107 308
= 7106 1
+ 1 6869
+ 51 7110
+ 5 6914
+ 51 7112
= 7113 308
= 7112 1
+ 1 6868
+ 51 7116
+ 5 6913
+ 51 7118
= 7119 308
= 7118 1
+ 1 6867
+ 51 7122
+ 5 6912
+ 51 7124
= 7125 308
spec 3871 6819 3873
refl 7123
law 7128
subst 7126 7122 6821 7127 7129
spec 3871 6867 3873
subst 7121 7123 6822 7130 7131
refl 7117
law 7133
subst 7120 7116 6822 7132 7134
spec 3871 6868 3873
subst 7115 7117 6823 7135 7136
refl 7111
law 7138
subst 7114 7110 6823 7137 7139
spec 3871 6869 3873
subst 7109 7111 6824 7140 7141
refl 7105
law 7143
subst 7108 7104 6824 7142 7144
spec 3871 6870 3873
subst 7103 7105 6825 7145 7146
refl 7099
law 7148
subst 7102 7098 6825 7147 7149
spec 3871 6871 3873
subst 7097 7099 6826 7150 7151
refl 7093
law 7153
subst 7096 7092 6826 7152 7154
spec 3871 6872 3873
subst 7091 7093 6827 7155 7156
refl 7087
law 7158
subst 7090 7086 6827 7157 7159
spec 3871 6873 3873
subst 7085 7087 6828 7160 7161
refl 7081
law 7163
subst 7084 7080 6828 7162 7164
spec 3871 6874 3873
subst 7079 7081 6829 7165 7166
refl 7075
law 7168
subst 7078 7074 6829 7167 7169
spec 3871 6875 3873
subst 7073 7075 6830 7170 7171
refl 7069
law 7173
subst 7072 7068 6830 7172 7174
spec 3871 6876 3873
subst 7067 7069 6831 7175 7176
refl 7063
law 7178
subst 7066 7062 6831 7177 7179
spec 3871 6877 3873
subst 7061 7063 6832 7180 7181
refl 7057
law 7183
subst 7060 7056 6832 7182 7184
spec 3871 6878 3873
subst 7055 7057 6833 7185 7186
refl 7051
law 7188
subst 7054 7050 6833 7187 7189
spec 3871 6879 3873
subst 7049 7051 6834 7190 7191
refl 7045
law 7193
subst 7048 7044 6834 7192 7194
spec 3871 6880 3873
subst 7043 7045 6835 7195 7196
refl 7039
law 7198
subst 7042 7038 6835 7197 7199
spec 3871 6881 3873
subst 7037 7039 6836 7200 7201
refl 7033
law 7203
subst 7036 7032 6836 7202 7204
spec 3871 6882 3873
subst 7031 7033 6837 7205 7206
refl 7027
law 7208
subst 7030 7026 6837 7207 7209
spec 3871 6883 3873
subst 7025 7027 6838 7210 7211
refl 7021
law 7213
subst 7024 7020 6838 7212 7214
spec 3871 6884 3873
subst 7019 7021 6839 7215 7216
refl 7015
law 7218
subst 7018 7014 6839 7217 7219
spec 3871 6885 3873
subst 7013 7015 6840 7220 7221
refl 7009
law 7223
subst 7012 7008 6840 7222 7224
spec 3871 6886 3873
subst 7007 7009 6841 7225 7226
refl 7003
law 7228
subst 7006 7002 6841 7227 7229
spec 3871 6887 3873
subst 7001 7003 6842 7230 7231
refl 6997
law 7233
subst 7000 6996 6842 7232 7234
spec 3871 6888 3873
subst 6995 6997 6843 7235 7236
refl 6991
law 7238
subst 6994 6990 6843 7237 7239
spec 3871 6889 3873
subst 6989 6991 6844 7240 7241
refl 6985
law 7243
subst 6988 6984 6844 7242 7244
spec 3871 6890 3873
subst 6983 6985 6845 7245 7246
refl 6979
law 7248
subst 6982 6978 6845 7247 7249
spec 3871 6891 3873
subst 6977 6979 6846 7250 7251
refl 6973
law 7253
subst 6976 6972 6846 7252 7254
spec 3871 6892 3873
subst 6971 6973 6847 7255 7256
refl 6967
law 7258
subst 6970 6966 6847 7257 7259
spec 3871 6893 3873
subst 6965 6967 6848 7260 7261
refl 6961
law 7263
subst 6964 6960 6848 7262 7264
spec 4024 6894 4027
subst 6959 6961 6849 7265 7266
refl 6955
law 7268
subst 6958 6954 6849 7267 7269
spec 4035 6894 4036
subst 6953 6955 6850 7270 7271
refl 6949
law 7273
subst 6952 6948 6850 7272 7274
spec 4044 6894 4045
subst 6947 6949 6851 7275 7276
refl 6943
law 7278
subst 6946 6942 6851 7277 7279
spec 4053 6894 4054
subst 6941 6943 6852 7280 7281
* 4785 3582
+ 5129 7283
* 6863 3588
+ 5131 7285
= 7286 1
+ 3582 7283
+ 3588 7285
= 7289 4051
= 7285 1
+ 51 6818
+ 51 7292
+ 51 7293
+ 51 7294
+ 51 7295
+ 51 7296
+ 51 7297
+ 51 7298
+ 51 7299
+ 51 7300
+ 51 7301
+ 51 7302
+ 51 7303
+ 51 7304
+ 51 7305
+ 51 7306
+ 51 7307
+ 51 7308
+ 51 7309
+ 51 7310
+ 51 7311
+ 51 7312
+ 51 7313
+ 51 7314
+ 3582 7315
+ 51 6910
+ 51 7317
+ 51 7318
+ 51 7319
+ 51 7320
+ 51 7321
+ 51 7322
+ 51 7323
+ 51 7324
+ 51 7325
+ 51 7326
+ 51 7327
+ 51 7328
+ 51 7329
+ 51 7330
+ 51 7331
+ 51 7332
+ 51 7333
+ 51 7334
+ 51 7335
+ 51 7336
+ 51 7337
+ 51 7338
+ 51 7339
+ 3588 7340
= 7341 1
+ 3581 7315
+ 51 7343
+ 3587 7340
+ 51 7345
= 7346 308
= 7345 1
+ 3580 7315
+ 51 7349
+ 3586 7340
+ 51 7351
= 7352 308
= 7351 1
+ 308 7315
+ 51 7355
+ 3146 7340
+ 51 7357
= 7358 308
= 7357 1
+ 1 7315
+ 51 7361
+ 5 7340
+ 51 7363
= 7364 308
= 7363 1
+ 1 7314
+ 51 7367
+ 5 7339
+ 51 7369
= 7370 308
= 7369 1
+ 1 7313
+ 51 7373
+ 5 7338
+ 51 7375
= 7376 308
= 7375 1
+ 1 7312
+ 51 7379
+ 5 7337
+ 51 7381
= 7382 308
= 7381 1
+ 1 7311
+ 51 7385
+ 5 7336
+ 51 7387
= 7388 308
= 7387 1
+ 1 7310
+ 51 7391
+ 5 7335
+ 51 7393
= 7394 308
= 7393 1
+ 1 7309
+ 51 7397
+ 5 7334
+ 51 7399
= 7400 308
= 7399 1
+ 1 7308
+ 51 7403
+ 5 7333
+ 51 7405
= 7406 308
= 7405 1
+ 1 7307
+ 51 7409
+ 5 7332
+ 51 7411
= 7412 308
= 7411 1
+ 1 7306
+ 51 7415
+ 5 7331
+ 51 7417
= 7418 308
= 7417 1
+ 1 7305
+ 51 7421
+ 5 7330
+ 51 7423
= 7424 308
= 7423 1
+ 1 7304
+ 51 7427
+ 5 7329
+ 51 7429
= 7430 308
= 7429 1
+ 1 7303
+ 51 7433
+ 5 7328
+ 51 7435
= 7436 308
= 7435 1
+ 1 7302
+ 51 7439
+ 5 7327
+ 51 7441
= 7442 308
= 7441 1
+ 1 7301
+ 51 7445
+ 5 7326
+ 51 7447
= 7448 308
= 7447 1
+ 1 7300
+ 51 7451
+ 5 7325
+ 51 7453
= 7454 308
= 7453 1
+ 1 7299
+ 51 7457
+ 5 7324
+ 51 7459
= 7460 308
= 7459 1
+ 1 7298
+ 51 7463
+ 5 7323
+ 51 7465
= 7466 308
= 7465 1
+ 1 7297
+ 51 7469
+ 5 7322
+ 51 7471
= 7472 308
= 7471 1
+ 1 7296
+ 51 7475
+ 5 7321
+ 51 7477
= 7478 308
= 7477 1
+ 1 7295
+ 51 7481
+ 5 7320
+ 51 7483
= 7484 308
= 7483 1
+ 1 7294
+ 51 7487
+ 5 7319
+ 51 7489
= 7490 308
= 7489 1
+ 1 7293
+ 51 7493
+ 5 7318
+ 51 7495
= 7496 308
= 7495 1
+ 1 7292
+ 51 7499
+ 5 7317
+ 51 7501
= 7502 308
spec 3871 6818 3873
refl 7500
law 7505
subst 7503 7499 6867 7504 7506
spec 3871 7292 3873
subst 7498 7500 6868 7507 7508
refl 7494
law 7510
subst 7497 7493 6868 7509 7511
spec 3871 7293 3873
subst 7492 7494 6869 7512 7513
refl 7488
law 7515
subst 7491 7487 6869 7514 7516
spec 3871 7294 3873
subst 7486 7488 6870 7517 7518
refl 7482
law 7520
subst 7485 7481 6870 7519 7521
spec 3871 7295 3873
subst 7480 7482 6871 7522 7523
refl 7476
law 7525
subst 7479 7475 6871 7524 7526
spec 3871 7296 3873
subst 7474 7476 6872 7527 7528
refl 7470
law 7530
subst 7473 7469 6872 7529 7531
spec 3871 7297 3873
subst 7468 7470 6873 7532 7533
refl 7464
law 7535
subst 7467 7463 6873 7534 7536
spec 3871 7298 3873
subst 7462 7464 6874 7537 7538
refl 7458
law 7540
subst 7461 7457 6874 7539 7541
spec 3871 7299 3873
subst 7456 7458 6875 7542 7543
refl 7452
law 7545
subst 7455 7451 6875 7544 7546
spec 3871 7300 3873
subst 7450 7452 6876 7547 7548
refl 7446
law 7550
subst 7449 7445 6876 7549 7551
spec 3871 7301 3873
subst 7444 7446 6877 7552 7553
refl 7440
law 7555
subst 7443 7439 6877 7554 7556
spec 3871 7302 3873
subst 7438 7440 6878 7557 7558
refl 7434
law 7560
subst 7437 7433 6878 7559 7561
spec 3871 7303 3873
subst 7432 7434 6879 7562 7563
refl 7428
law 7565
subst 7431 7427 6879 7564 7566
spec 3871 7304 3873
subst 7426 7428 6880 7567 7568
refl 7422
law 7570
subst 7425 7421 6880 7569 7571
spec 3871 7305 3873
subst 7420 7422 6881 7572 7573
refl 7416
law 7575
subst 7419 7415 6881 7574 7576
spec 3871 7306 3873
subst 7414 7416 6882 7577 7578
refl 7410
law 7580
subst 7413 7409 6882 7579 7581
spec 3871 7307 3873
subst 7408 7410 6883 7582 7583
refl 7404
law 7585
subst 7407 7403 6883 7584 7586
spec 3871 7308 3873
subst 7402 7404 6884 7587 7588
refl 7398
law 7590
subst 7401 7397 6884 7589 7591
spec 3871 7309 3873
subst 7396 7398 6885 7592 7593
refl 7392
law 7595
subst 7395 7391 6885 7594 7596
spec 3871 7310 3873
subst 7390 7392 6886 7597 7598
refl 7386
law 7600
subst 7389 7385 6886 7599 7601
spec 3871 7311 3873
subst 7384 7386 6887 7602 7603
refl 7380
law 7605
subst 7383 7379 6887 7604 7606
spec 3871 7312 3873
subst 7378 7380 6888 7607 7608
refl 7374
law 7610
subst 7377 7373 6888 7609 7611
spec 3871 7313 3873
subst 7372 7374 6889 7612 7613
refl 7368
law 7615
subst 7371 7367 6889 7614 7616
spec 3871 7314 3873
subst 7366 7368 6890 7617 7618
refl 7362
law 7620
subst 7365 7361 6890 7619 7621
spec 4024 7315 4027
subst 7360 7362 6891 7622 7623
refl 7356
law 7625
subst 7359 7355 6891 7624 7626
spec 4035 7315 4036
subst 7354 7356 6892 7627 7628
refl 7350
law 7630
subst 7353 7349 6892 7629 7631
spec 4044 7315 4045
subst 7348 7350 6893 7632 7633
refl 7344
law 7635
subst 7347 7343 6893 7634 7636
spec 4053 7315 4054
subst 7342 7344 6894 7637 7638
* 4784 3582
+ 5129 7640
* 6862 3588
+ 5131 7642
= 7643 1
+ 3582 7640
+ 3588 7642
= 7646 4051
= 7642 1
+ 51 6817
+ 51 7649
+ 51 7650
+ 51 7651
+ 51 7652
+ 51 7653
+ 51 7654
+ 51 7655
+ 51 7656
+ 51 7657
+ 51 7658
+ 51 7659
+ 51 7660
+ 51 7661
+ 51 7662
+ 51 7663
+ 51 7664
+ 51 7665
+ 51 7666
+ 51 7667
+ 3582 7668
+ 51 6909
+ 51 7670
+ 51 7671
+ 51 7672
+ 51 7673
+ 51 7674
+ 51 7675
+ 51 7676
+ 51 7677
+ 51 7678
+ 51 7679
+ 51 7680
+ 51 7681
+ 51 7682
+ 51 7683
+ 51 7684
+ 51 7685
+ 51 7686
+ 51 7687
+ 51 7688
+ 3588 7689
= 7690 1
+ 3581 7668
+ 51 7692
+ 3587 7689
+ 51 7694
= 7695 308
= 7694 1
+ 3580 7668
+ 51 7698
+ 3586 7689
+ 51 7700
= 7701 308
= 7700 1
+ 308 7668
+ 51 7704
+ 3146 7689
+ 51 7706
= 7707 308
= 7706 1
+ 1 7668
+ 51 7710
+ 5 7689
+ 51 7712
= 7713 308
= 7712 1
+ 1 7667
+ 51 7716
+ 5 7688
+ 51 7718
= 7719 308
= 7718 1
+ 1 7666
+ 51 7722
+ 5 7687
+ 51 7724
= 7725 308
= 7724 1
+ 1 7665
+ 51 7728
+ 5 7686
+ 51 7730
= 7731 308
= 7730 1
+ 1 7664
+ 51 7734
+ 5 7685
+ 51 7736
= 7737 308
= 7736 1
+ 1 7663
+ 51 7740
+ 5 7684
+ 51 7742
= 7743 308
= 7742 1
+ 1 7662
+ 51 7746
+ 5 7683
+ 51 7748
= 7749 308
= 7748 1
+ 1 7661
+ 51 7752
+ 5 7682
+ 51 7754
= 7755 308
= 7754 1
+ 1 7660
+ 51 7758
+ 5 7681
+ 51 7760
= 7761 308
= 7760 1
+ 1 7659
+ 51 7764
+ 5 7680
+ 51 7766
= 7767 308
= 7766 1
+ 1 7658
+ 51 7770
+ 5 7679
+ 51 7772
= 7773 308
= 7772 1
+ 1 7657
+ 51 7776
+ 5 7678
+ 51 7778
= 7779 308
= 7778 1
+ 1 7656
+ 51 7782
+ 5 7677
+ 51 7784
= 7785 308
= 7784 1
+ 1 7655
+ 51 7788
+ 5 7676
+ 51 7790
= 7791 308
= 7790 1
+ 1 7654
+ 51 7794
+ 5 7675
+ 51 7796
= 7797 308
= 7796 1
+ 1 7653
+ 51 7800
+ 5 7674
+ 51 7802
= 7803 308
= 7802 1
+ 1 7652
+ 51 7806
+ 5 7673
+ 51 7808
= 7809 308
= 7808 1
+ 1 7651
+ 51 7812
+ 5 7672
+ 51 7814
= 7815 308
= 7814 1
+ 1 7650
+ 51 7818
+ 5 7671
+ 51 7820
= 7821 308
= 7820 1
+ 1 7649
+ 51 7824
+ 5 7670
+ 51 7826
= 7827 308
spec 3871 6817 3873
refl 7825
law 7830
subst 7828 7824 7292 7829 7831
spec 3871 7649 3873
subst 7823 7825 7293 7832 7833
refl 7819
law 7835
subst 7822 7818 7293 7834 7836
spec 3871 7650 3873
subst 7817 7819 7294 7837 7838
refl 7813
law 7840
subst 7816 7812 7294 7839 7841
spec 3871 7651 3873
subst 7811 7813 7295 7842 7843
refl 7807
law 7845
subst 7810 7806 7295 7844 7846
spec 3871 7652 3873
subst 7805 7807 7296 7847 7848
refl 7801
law 7850
subst 7804 7800 7296 7849 7851
spec 3871 7653 3873
subst 7799 7801 7297 7852 7853
refl 7795
law 7855
subst 7798 7794 7297 7854 7856
spec 3871 7654 3873
subst 7793 7795 7298 7857 7858
refl 7789
law 7860
subst 7792 7788 7298 7859 7861
spec 3871 7655 3873
subst 7787 7789 7299 7862 7863
refl 7783
law 7865
subst 7786 7782 7299 7864 7866
spec 3871 7656 3873
subst 7781 7783 7300 7867 7868
refl 7777
law 7870
subst 7780 7776 7300 7869 7871
spec 3871 7657 3873
subst 7775 7777 7301 7872 7873
refl 7771
law 7875
subst 7774 7770 7301 7874 7876
spec 3871 7658 3873
subst 7769 7771 7302 7877 7878
refl 7765
law 7880
subst 7768 7764 7302 7879 7881
spec 3871 7659 3873
subst 7763 7765 7303 7882 7883
refl 7759
law 7885
subst 7762 7758 7303 7884 7886
spec 3871 7660 3873
subst 7757 7759 7304 7887 7888
refl 7753
law 7890
subst 7756 7752 7304 7889 7891
spec 3871 7661 3873
subst 7751 7753 7305 7892 7893
refl 7747
law 7895
subst 7750 7746 7305 7894 7896
spec 3871 7662 3873
subst 7745 7747 7306 7897 7898
refl 7741
law 7900
subst 7744 7740 7306 7899 7901
spec 3871 7663 3873
subst 7739 7741 7307 7902 7903
refl 7735
law 7905
subst 7738 7734 7307 7904 7906
spec 3871 7664 3873
subst 7733 7735 7308 7907 7908
refl 7729
law 7910
subst 7732 7728 7308 7909 7911
spec 3871 7665 3873
subst 7727 7729 7309 7912 7913
refl 7723
law 7915
subst 7726 7722 7309 7914 7916
spec 3871 7666 3873
subst 7721 7723 7310 7917 7918
refl 7717
law 7920
subst 7720 7716 7310 7919 7921
spec 3871 7667 3873
subst 7715 7717 7311 7922 7923
refl 7711
law 7925
subst 7714 7710 7311 7924 7926
spec 4024 7668 4027
subst 7709 7711 7312 7927 7928
refl 7705
law 7930
subst 7708 7704 7312 7929 7931
spec 4035 7668 4036
subst 7703 7705 7313 7932 7933
refl 7699
law 7935
subst 7702 7698 7313 7934 7936
spec 4044 7668 4045
subst 7697 7699 7314 7937 7938
refl 7693
law 7940
subst 7696 7692 7314 7939 7941
spec 4053 7668 4054
subst 7691 7693 7315 7942 7943
* 4783 3582
+ 5129 7945
* 6861 3588
+ 5131 7947
= 7948 1
+ 3582 7945
+ 3588 7947
= 7951 4051
= 7947 1
+ 51 6816
+ 51 7954
+ 51 7955
+ 51 7956
+ 51 7957
+ 51 7958
+ 51 7959
+ 51 7960
+ 51 7961
+ 51 7962
+ 51 7963
+ 51 7964
+ 51 7965
+ 51 7966
+ 51 7967
+ 51 7968
+ 3582 7969
+ 51 6908
+ 51 7971
+ 51 7972
+ 51 7973
+ 51 7974
+ 51 7975
+ 51 7976
+ 51 7977
+ 51 7978
+ 51 7979
+ 51 7980
+ 51 7981
+ 51 7982
+ 51 7983
+ 51 7984
+ 51 7985
+ 3588 7986
= 7987 1
+ 3581 7969
+ 51 7989
+ 3587 7986
+ 51 7991
= 7992 308
= 7991 1
+ 3580 7969
+ 51 7995
+ 3586 7986
+ 51 7997
= 7998 308
= 7997 1
+ 308 7969
+ 51 8001
+ 3146 7986
+ 51 8003
= 8004 308
= 8003 1
+ 1 7969
+ 51 8007
+ 5 7986
+ 51 8009
= 8010 308
= 8009 1
+ 1 7968
+ 51 8013
+ 5 7985
+ 51 8015
= 8016 308
= 8015 1
+ 1 7967
+ 51 8019
+ 5 7984
+ 51 8021
= 8022 308
= 8021 1
+ 1 7966
+ 51 8025
+ 5 7983
+ 51 8027
= 8028 308
= 8027 1
+ 1 7965
+ 51 8031
+ 5 7982
+ 51 8033
= 8034 308
= 8033 1
+ 1 7964
+ 51 8037
+ 5 7981
+ 51 8039
= 8040 308
= 8039 1
+ 1 7963
+ 51 8043
+ 5 7980
+ 51 8045
= 8046 308
= 8045 1
+ 1 7962
+ 51 8049
+ 5 7979
+ 51 8051
= 8052 308
= 8051 1
+ 1 7961
+ 51 8055
+ 5 7978
+ 51 8057
= 8058 308
= 8057 1
+ 1 7960
+ 51 8061
+ 5 7977
+ 51 8063
= 8064 308
= 8063 1
+ 1 7959
+ 51 8067
+ 5 7976
+ 51 8069
= 8070 308
= 8069 1
+ 1 7958
+ 51 8073
+ 5 7975
+ 51 8075
= 8076 308
= 8075 1
+ 1 7957
+ 51 8079
+ 5 7974
+ 51 8081
= 8082 308
= 8081 1
+ 1 7956
+ 51 8085
+ 5 7973
+ 51 8087
= 8088 308
= 8087 1
+ 1 7955
+ 51 8091
+ 5 7972
+ 51 8093
= 8094 308
= 8093 1
+ 1 7954
+ 51 8097
+ 5 7971
+ 51 8099
= 8100 308
spec 3871 6816 3873
refl 8098
law 8103
subst 8101 8097 7649 8102 8104
spec 3871 7954 3873
subst 8096 8098 7650 8105 8106
refl 8092
law 8108
subst 8095 8091 7650 8107 8109
spec 3871 7955 3873
subst 8090 8092 7651 8110 8111
refl 8086
law 8113
subst 8089 8085 7651 8112 8114
spec 3871 7956 3873
subst 8084 8086 7652 8115 8116
refl 8080
law 8118
subst 8083 8079 7652 8117 8119
spec 3871 7957 3873
subst 8078 8080 7653 8120 8121
refl 8074
law 8123
subst 8077 8073 7653 8122 8124
spec 3871 7958 3873
subst 8072 8074 7654 8125 8126
refl 8068
law 8128
subst 8071 8067 7654 8127 8129
spec 3871 7959 3873
subst 8066 8068 7655 8130 8131
refl 8062
law 8133
subst 8065 8061 7655 8132 8134
spec 3871 7960 3873
subst 8060 8062 7656 8135 8136
refl 8056
law 8138
subst 8059 8055 7656 8137 8139
spec 3871 7961 3873
subst 8054 8056 7657 8140 8141
refl 8050
law 8143
subst 8053 8049 7657 8142 8144
spec 3871 7962 3873
subst 8048 8050 7658 8145 8146
refl 8044
law 8148
subst 8047 8043 7658 8147 8149
spec 3871 7963 3873
subst 8042 8044 7659 8150 8151
refl 8038
law 8153
subst 8041 8037 7659 8152 8154
spec 3871 7964 3873
subst 8036 8038 7660 8155 8156
refl 8032
law 8158
subst 8035 8031 7660 8157 8159
spec 3871 7965 3873
subst 8030 8032 7661 8160 8161
refl 8026
law 8163
subst 8029 8025 7661 8162 8164
spec 3871 7966 3873
subst 8024 8026 7662 8165 8166
refl 8020
law 8168
subst 8023 8019 7662 8167 8169
spec 3871 7967 3873
subst 8018 8020 7663 8170 8171
refl 8014
law 8173
subst 8017 8013 7663 8172 8174
spec 3871 7968 3873
subst 8012 8014 7664 8175 8176
refl 8008
law 8178
subst 8011 8007 7664 8177 8179
spec 4024 7969 4027
subst 8006 8008 7665 8180 8181
refl 8002
law 8183
subst 8005 8001 7665 8182 8184
spec 4035 7969 4036
subst 8000 8002 7666 8185 8186
refl 7996
law 8188
subst 7999 7995 7666 8187 8189
spec 4044 7969 4045
subst 7994 7996 7667 8190 8191
refl 7990
law 8193
subst 7993 7989 7667 8192 8194
spec 4053 7969 4054
subst 7988 7990 7668 8195 8196
* 4782 3582
+ 5129 8198
* 6860 3588
+ 5131 8200
= 8201 1
+ 3582 8198
+ 3588 8200
= 8204 4051
= 8200 1
+ 51 6815
+ 51 8207
+ 51 8208
+ 51 8209
+ 51 8210
+ 51 8211
+ 51 8212
+ 51 8213
+ 51 8214
+ 51 8215
+ 51 8216
+ 51 8217
+ 3582 8218
+ 51 6907
+ 51 8220
+ 51 8221
+ 51 8222
+ 51 8223
+ 51 8224
+ 51 8225
+ 51 8226
+ 51 8227
+ 51 8228
+ 51 8229
+ 51 8230
+ 3588 8231
= 8232 1
+ 3581 8218
+ 51 8234
+ 3587 8231
+ 51 8236
= 8237 308
= 8236 1
+ 3580 8218
+ 51 8240
+ 3586 8231
+ 51 8242
= 8243 308
= 8242 1
+ 308 8218
+ 51 8246
+ 3146 8231
+ 51 8248
= 8249 308
= 8248 1
+ 1 8218
+ 51 8252
+ 5 8231
+ 51 8254
= 8255 308
= 8254 1
+ 1 8217
+ 51 8258
+ 5 8230
+ 51 8260
= 8261 308
= 8260 1
+ 1 8216
+ 51 8264
+ 5 8229
+ 51 8266
= 8267 308
= 8266 1
+ 1 8215
+ 51 8270
+ 5 8228
+ 51 8272
= 8273 308
= 8272 1
+ 1 8214
+ 51 8276
+ 5 8227
+ 51 8278
= 8279 308
= 8278 1
+ 1 8213
+ 51 8282
+ 5 8226
+ 51 8284
= 8285 308
= 8284 1
+ 1 8212
+ 51 8288
+ 5 8225
+ 51 8290
= 8291 308
= 8290 1
+ 1 8211
+ 51 8294
+ 5 8224
+ 51 8296
= 8297 308
= 8296 1
+ 1 8210
+ 51 8300
+ 5 8223
+ 51 8302
= 8303 308
= 8302 1
+ 1 8209
+ 51 8306
+ 5 8222
+ 51 8308
= 8309 308
= 8308 1
+ 1 8208
+ 51 8312
+ 5 8221
+ 51 8314
= 8315 308
= 8314 1
+ 1 8207
+ 51 8318
+ 5 8220
+ 51 8320
= 8321 308
spec 3871 6815 3873
refl 8319
law 8324
subst 8322 8318 7954 8323 8325
spec 3871 8207 3873
subst 8317 8319 7955 8326 8327
refl 8313
law 8329
subst 8316 8312 7955 8328 8330
spec 3871 8208 3873
subst 8311 8313 7956 8331 8332
refl 8307
law 8334
subst 8310 8306 7956 8333 8335
spec 3871 8209 3873
subst 8305 8307 7957 8336 8337
refl 8301
law 8339
subst 8304 8300 7957 8338 8340
spec 3871 8210 3873
subst 8299 8301 7958 8341 8342
refl 8295
law 8344
subst 8298 8294 7958 8343 8345
spec 3871 8211 3873
subst 8293 8295 7959 8346 8347
refl 8289
law 8349
subst 8292 8288 7959 8348 8350
spec 3871 8212 3873
subst 8287 8289 7960 8351 8352
refl 8283
law 8354
subst 8286 8282 7960 8353 8355
spec 3871 8213 3873
subst 8281 8283 7961 8356 8357
refl 8277
law 8359
subst 8280 8276 7961 8358 8360
spec 3871 8214 3873
subst 8275 8277 7962 8361 8362
refl 8271
law 8364
subst 8274 8270 7962 8363 8365
spec 3871 8215 3873
subst 8269 8271 7963 8366 8367
refl 8265
law 8369
subst 8268 8264 7963 8368 8370
spec 3871 8216 3873
subst 8263 8265 7964 8371 8372
refl 8259
law 8374
subst 8262 8258 7964 8373 8375
spec 3871 8217 3873
subst 8257 8259 7965 8376 8377
refl 8253
law 8379
subst 8256 8252 7965 8378 8380
spec 4024 8218 4027
subst 8251 8253 7966 8381 8382
refl 8247
law 8384
subst 8250 8246 7966 8383 8385
spec 4035 8218 4036
subst 8245 8247 7967 8386 8387
refl 8241
law 8389
subst 8244 8240 7967 8388 8390
spec 4044 8218 4045
subst 8239 8241 7968 8391 8392
refl 8235
law 8394
subst 8238 8234 7968 8393 8395
spec 4053 8218 4054
subst 8233 8235 7969 8396 8397
* 4781 3582
+ 5129 8399
* 6859 3588
+ 5131 8401
= 8402 1
+ 3582 8399
+ 3588 8401
= 8405 4051
= 8401 1
+ 51 6814
+ 51 8408
+ 51 8409
+ 51 8410
+ 51 8411
+ 51 8412
+ 51 8413
+ 51 8414
+ 3582 8415
+ 51 6906
+ 51 8417
+ 51 8418
+ 51 8419
+ 51 8420
+ 51 8421
+ 51 8422
+ 51 8423
+ 3588 8424
= 8425 1
+ 3581 8415
+ 51 8427
+ 3587 8424
+ 51 8429
= 8430 308
= 8429 1
+ 3580 8415
+ 51 8433
+ 3586 8424
+ 51 8435
= 8436 308
= 8435 1
+ 308 8415
+ 51 8439
+ 3146 8424
+ 51 8441
= 8442 308
= 8441 1
+ 1 8415
+ 51 8445
+ 5 8424
+ 51 8447
= 8448 308
= 8447 1
+ 1 8414
+ 51 8451
+ 5 8423
+ 51 8453
= 8454 308
= 8453 1
+ 1 8413
+ 51 8457
+ 5 8422
+ 51 8459
= 8460 308
= 8459 1
+ 1 8412
+ 51 8463
+ 5 8421
+ 51 8465
= 8466 308
= 8465 1
+ 1 8411
+ 51 8469
+ 5 8420
+ 51 8471
= 8472 308
= 8471 1
+ 1 8410
+ 51 8475
+ 5 8419
+ 51 8477
= 8478 308
= 8477 1
+ 1 8409
+ 51 8481
+ 5 8418
+ 51 8483
= 8484 308
= 8483 1
+ 1 8408
+ 51 8487
+ 5 8417
+ 51 8489
= 8490 308
spec 3871 6814 3873
refl 8488
law 8493
subst 8491 8487 8207 8492 8494
spec 3871 8408 3873
subst 8486 8488 8208 8495 8496
refl 8482
law 8498
subst 8485 8481 8208 8497 8499
spec 3871 8409 3873
subst 8480 8482 8209 8500 8501
refl 8476
law 8503
subst 8479 8475 8209 8502 8504
spec 3871 8410 3873
subst 8474 8476 8210 8505 8506
refl 8470
law 8508
subst 8473 8469 8210 8507 8509
spec 3871 8411 3873
subst 8468 8470 8211 8510 8511
refl 8464
law 8513
subst 8467 8463 8211 8512 8514
spec 3871 8412 3873
subst 8462 8464 8212 8515 8516
refl 8458
law 8518
subst 8461 8457 8212 8517 8519
spec 3871 8413 3873
subst 8456 8458 8213 8520 8521
refl 8452
law 8523
subst 8455 8451 8213 8522 8524
spec 3871 8414 3873
subst 8450 8452 8214 8525 8526
refl 8446
law 8528
subst 8449 8445 8214 8527 8529
spec 4024 8415 4027
subst 8444 8446 8215 8530 8531
refl 8440
law 8533
subst 8443 8439 8215 8532 8534
spec 4035 8415 4036
subst 8438 8440 8216 8535 8536
refl 8434
law 8538
subst 8437 8433 8216 8537 8539
spec 4044 8415 4045
subst 8432 8434 8217 8540 8541
refl 8428
law 8543
subst 8431 8427 8217 8542 8544
spec 4053 8415 4054
subst 8426 8428 8218 8545 8546
* 4780 3582
+ 5129 8548
* 6858 3588
+ 5131 8550
= 8551 1
+ 3582 8548
+ 3588 8550
= 8554 4051
= 8550 1
+ 51 6813
+ 51 8557
+ 51 8558
+ 51 8559
+ 3582 8560
+ 51 6905
+ 51 8562
+ 51 8563
+ 51 8564
+ 3588 8565
= 8566 1
+ 3581 8560
+ 51 8568
+ 3587 8565
+ 51 8570
= 8571 308
= 8570 1
+ 3580 8560
+ 51 8574
+ 3586 8565
+ 51 8576
= 8577 308
= 8576 1
+ 308 8560
+ 51 8580
+ 3146 8565
+ 51 8582
= 8583 308
= 8582 1
+ 1 8560
+ 51 8586
+ 5 8565
+ 51 8588
= 8589 308
= 8588 1
+ 1 8559
+ 51 8592
+ 5 8564
+ 51 8594
= 8595 308
= 8594 1
+ 1 8558
+ 51 8598
+ 5 8563
+ 51 8600
= 8601 308
= 8600 1
+ 1 8557
+ 51 8604
+ 5 8562
+ 51 8606
= 8607 308
spec 3871 6813 3873
refl 8605
law 8610
subst 8608 8604 8408 8609 8611
spec 3871 8557 3873
subst 8603 8605 8409 8612 8613
refl 8599
law 8615
subst 8602 8598 8409 8614 8616
spec 3871 8558 3873
subst 8597 8599 8410 8617 8618
refl 8593
law 8620
subst 8596 8592 8410 8619 8621
spec 3871 8559 3873
subst 8591 8593 8411 8622 8623
refl 8587
law 8625
subst 8590 8586 8411 8624 8626
spec 4024 8560 4027
subst 8585 8587 8412 8627 8628
refl 8581
law 8630
subst 8584 8580 8412 8629 8631
spec 4035 8560 4036
subst 8579 8581 8413 8632 8633
refl 8575
law 8635
subst 8578 8574 8413 8634 8636
spec 4044 8560 4045
subst 8573 8575 8414 8637 8638
refl 8569
law 8640
subst 8572 8568 8414 8639 8641
spec 4053 8560 4054
subst 8567 8569 8415 8642 8643
* 4779 3582
+ 5129 8645
* 6857 3588
+ 5131 8647
= 8648 1
+ 3582 8645
+ 3588 8647
= 8651 4051
= 8647 1
+ 3582 6812
+ 3588 6904
= 8655 1
+ 3581 6812
+ 51 8657
+ 3587 6904
+ 51 8659
= 8660 308
= 8659 1
+ 3580 6812
+ 51 8663
+ 3586 6904
+ 51 8665
= 8666 308
= 8665 1
+ 308 6812
+ 51 8669
+ 3146 6904
+ 51 8671
= 8672 308
spec 4024 6812 4027
refl 8670
law 8675
subst 8673 8669 8557 8674 8676
spec 4035 6812 4036
subst 8668 8670 8558 8677 8678
refl 8664
law 8680
subst 8667 8663 8558 8679 8681
spec 4044 6812 4045
subst 8662 8664 8559 8682 8683
refl 8658
law 8685
subst 8661 8657 8559 8684 8686
spec 4053 6812 4054
subst 8656 8658 8560 8687 8688
* 3624 3582
+ 5129 8690
* 6856 3588
+ 5131 8692
= 8693 1
+ 3582 8690
+ 3588 8692
= 8696 4051
= 8692 1
+ 64 3626
+ 8699 8699
+ 6896 6898
+ 8701 8701
= 8702 1
+ 3626 8699
+ 64 8704
+ 6898 8701
+ 6896 8706
+ 6896 1
= 8707 8708
= 8706 1
+ 64 6809
+ 5 8711
+ 17 8708
+ 6896 25
= 8713 8714
+ 107 8
+ 5 108
= 8716 8717
all 8718
spec 34 5 419
spec 8719 64 8720
spec 8715 6809 8721
+ 3625 8699
+ 5 8723
+ 6897 8701
+ 17 8725
= 8726 25
= 8725 1
+ 64 6808
+ 5 8729
spec 8715 6808 8721
+ 3624 8699
+ 5 8732
+ 6856 8701
+ 17 8734
= 8735 25
= 8734 1
+ 64 3627
+ 5 8738
spec 8715 3627 8721
+ 5 8699
+ 5 8741
+ 17 8701
+ 17 8743
= 8744 25
spec 8715 3626 8721
refl 8742
law 8747
subst 8745 8741 8738 8746 8748
+ 6856 1
+ 17 25
= 8750 8751
= 154 8716
all 8753
spec 23 5 419
spec 8754 5 8755
spec 8752 8699 8756
subst 8737 8742 8739 8749 8757
subst 8737 8739 8729 8740 8758
refl 8733
law 8760
subst 8736 8732 8729 8759 8761
+ 6897 1
+ 17 8750
= 8763 8764
spec 8754 3624 8755
spec 8765 8699 8766
subst 8728 8733 8730 8762 8767
subst 8728 8730 8711 8731 8768
refl 8724
law 8770
subst 8727 8723 8711 8769 8771
+ 6898 1
+ 17 8763
= 8773 8774
spec 8754 3625 8755
spec 8775 8699 8776
subst 8710 8724 8712 8772 8777
subst 8710 8712 6811 8722 8778
refl 8705
law 8780
subst 8709 8704 6811 8779 8781
+ 8701 1
+ 6896 8773
= 8783 8784
* 17 107
+ 8786 5
+ 8787 1
+ 8786 8
= 8788 8789
all 8790
spec 23 64 419
spec 8791 3626 8792
spec 8785 8699 8793
subst 8703 8705 6812 8782 8794
* 5 3582
+ 8796 8796
* 17 3588
+ 8798 8798
= 8799 1
+ 8699 8796
+ 8701 8798
= 8802 8783
= 8798 1
+ 64 3625
+ 5 8805
spec 8715 3625 8721
* 5 51
* 5 3581
+ 8808 8809
* 17 51
* 17 3587
+ 8811 8812
= 8813 1
+ 5 8809
+ 17 8812
= 8816 25
= 8812 1
+ 64 3624
+ 5 8819
spec 8715 3624 8721
* 5 3580
+ 8808 8822
* 17 3586
+ 8811 8824
= 8825 1
+ 5 8822
+ 17 8824
= 8828 25
= 8824 1
+ 64 5
+ 5 8831
spec 8715 5 8721
* 5 308
+ 8808 8834
* 17 3146
+ 8811 8836
= 8837 1
+ 5 8834
+ 17 8836
= 8840 25
= 8836 1
+ 5 64
= 25 42
spec 15 5 419
spec 8844 64 8845
+ 8808 59
+ 8811 69
= 8848 1
+ 5 59
+ 17 69
= 8851 25
= 70 3155
spec 66 5 419
spec 8853 1 8854
refl 8850
law 8856
subst 8852 59 64 8855 8857
+ 1 69
= 8848 8859
spec 53 5 419
refl 8847
law 8862
subst 8860 8808 5 8861 8863
subst 8849 8850 8843 8858 8864
* 17 308
+ 8811 70
= 8866 8867
* 107 8
+ 143 744
= 8869 8870
all 8871
spec 74 5 419
spec 8872 51 8873
spec 8868 1 8874
subst 8842 8847 8843 8865 8875
subst 8842 8843 8831 8846 8876
refl 8839
law 8878
subst 8841 8834 8831 8877 8879
+ 1 8836
= 8837 8881
refl 8835
law 8883
subst 8882 8808 5 8861 8884
subst 8838 8839 8832 8880 8885
spec 8868 308 8874
subst 8830 8835 8832 8886 8887
subst 8830 8832 8819 8833 8888
refl 8827
law 8890
subst 8829 8822 8819 8889 8891
+ 1 8824
= 8825 8893
refl 8823
law 8895
subst 8894 8808 5 8861 8896
subst 8826 8827 8820 8892 8897
spec 8868 3580 8874
subst 8818 8823 8820 8898 8899
subst 8818 8820 8805 8821 8900
refl 8815
law 8902
subst 8817 8809 8805 8901 8903
+ 1 8812
= 8813 8905
refl 8810
law 8907
subst 8906 8808 5 8861 8908
subst 8814 8815 8806 8904 8909
spec 8868 3581 8874
subst 8804 8810 8806 8910 8911
subst 8804 8806 8699 8807 8912
refl 8801
law 8914
subst 8803 8796 8699 8913 8915
+ 1 8798
= 8799 8917
refl 8797
law 8919
subst 8918 8796 8699 8913 8920
subst 8800 8801 8700 8916 8921
* 6856 1
+ 70 70
= 8923 8924
* 130 1
+ 744 59
= 8926 8927
all 8928
spec 80 5 419
spec 8929 5 8930
spec 8925 3582 8931
subst 8698 8797 8700 8922 8932
subst 8698 8700 6812 8795 8933
refl 8695
law 8935
subst 8697 8690 6812 8934 8936
+ 1 8692
= 8693 8938
refl 8691
law 8940
subst 8939 5129 3582 5222 8941
subst 8694 8695 8654 8937 8942
* 6857 1
+ 55 8923
= 8944 8945
spec 3150 3624 3151
spec 8946 3582 8947
subst 8653 8691 8654 8943 8948
subst 8653 8654 8560 8689 8949
refl 8650
law 8951
subst 8652 8645 8560 8950 8952
+ 1 8647
= 8648 8954
refl 8646
law 8956
subst 8955 5129 3582 5222 8957
subst 8649 8650 8561 8953 8958
* 6858 1
+ 55 8944
= 8960 8961
spec 3150 4779 3151
spec 8962 3582 8963
subst 8556 8646 8561 8959 8964
subst 8556 8561 8415 8644 8965
refl 8553
law 8967
subst 8555 8548 8415 8966 8968
+ 1 8550
= 8551 8970
refl 8549
law 8972
subst 8971 5129 3582 5222 8973
subst 8552 8553 8416 8969 8974
* 6859 1
+ 55 8960
= 8976 8977
spec 3150 4780 3151
spec 8978 3582 8979
subst 8407 8549 8416 8975 8980
subst 8407 8416 8218 8547 8981
refl 8404
law 8983
subst 8406 8399 8218 8982 8984
+ 1 8401
= 8402 8986
refl 8400
law 8988
subst 8987 5129 3582 5222 8989
subst 8403 8404 8219 8985 8990
* 6860 1
+ 55 8976
= 8992 8993
spec 3150 4781 3151
spec 8994 3582 8995
subst 8206 8400 8219 8991 8996
subst 8206 8219 7969 8398 8997
refl 8203
law 8999
subst 8205 8198 7969 8998 9000
+ 1 8200
= 8201 9002
refl 8199
law 9004
subst 9003 5129 3582 5222 9005
subst 8202 8203 7970 9001 9006
* 6861 1
+ 55 8992
= 9008 9009
spec 3150 4782 3151
spec 9010 3582 9011
subst 7953 8199 7970 9007 9012
subst 7953 7970 7668 8197 9013
refl 7950
law 9015
subst 7952 7945 7668 9014 9016
+ 1 7947
= 7948 9018
refl 7946
law 9020
subst 9019 5129 3582 5222 9021
subst 7949 7950 7669 9017 9022
* 6862 1
+ 55 9008
= 9024 9025
spec 3150 4783 3151
spec 9026 3582 9027
subst 7648 7946 7669 9023 9028
subst 7648 7669 7315 7944 9029
refl 7645
law 9031
subst 7647 7640 7315 9030 9032
+ 1 7642
= 7643 9034
refl 7641
law 9036
subst 9035 5129 3582 5222 9037
subst 7644 7645 7316 9033 9038
* 6863 1
+ 55 9024
= 9040 9041
spec 3150 4784 3151
spec 9042 3582 9043
subst 7291 7641 7316 9039 9044
subst 7291 7316 6894 7639 9045
refl 7288
law 9047
subst 7290 7283 6894 9046 9048
+ 1 7285
= 7286 9050
refl 7284
law 9052
subst 9051 5129 3582 5222 9053
subst 7287 7288 6895 9049 9054
* 6864 1
+ 55 9040
= 9056 9057
spec 3150 4785 3151
spec 9058 3582 9059
subst 6866 7284 6895 9055 9060
subst 6866 6895 6852 7282 9061
* 4786 6693
* 6864 6776
= 9064 9056
= 6776 1
= 6776 13
refl 6693
law 9068
subst 9067 250 3577 5514 9069
subst 9066 5338 3582 5371 9070
refl 9063
law 9072
subst 9065 6693 3582 9071 9073
* 1 6776
= 6802 9075
= 6797 1
* 3575 3588
+ 51 17
+ 51 9079
+ 51 9080
+ 51 9081
* 3575 9082
= 9083 1
+ 3588 3588
+ 9082 9082
= 9086 1
+ 3587 3588
+ 51 9088
+ 9081 9082
+ 51 9090
= 9091 308
= 9090 1
+ 3586 3588
+ 51 9094
+ 9080 9082
+ 51 9096
= 9097 308
= 9096 1
+ 3146 3588
+ 51 9100
+ 9079 9082
+ 51 9102
= 9103 308
= 9102 1
+ 17 9082
+ 51 9106
= 9107 308
= 9106 1
+ 17 9081
+ 51 9110
= 9111 308
= 9110 1
+ 17 9080
+ 51 9114
= 9115 308
= 9114 1
+ 17 9079
+ 51 9118
= 9119 308
+ 17 308
+ 51 25
= 9121 9122
spec 8719 51 8720
spec 9123 5 9124
refl 5055
law 9126
subst 9120 5054 4779 9125 9127
spec 9123 3146 9124
subst 9117 5055 4780 9128 9129
refl 5049
law 9131
subst 9116 5048 4780 9130 9132
spec 9123 3586 9124
subst 9113 5049 4781 9133 9134
refl 5043
law 9136
subst 9112 5042 4781 9135 9137
spec 9123 3587 9124
subst 9109 5043 4782 9138 9139
refl 5037
law 9141
subst 9108 5036 4782 9140 9142
+ 9079 1
= 9144 9122
spec 4025 5 4026
spec 9145 3588 9146
subst 9105 5037 4783 9143 9147
refl 9101
law 9149
subst 9104 9100 4783 9148 9150
+ 9080 1
+ 51 9144
= 9152 9153
spec 4025 3146 4026
spec 9154 3588 9155
subst 9099 9101 4784 9151 9156
refl 9095
law 9158
subst 9098 9094 4784 9157 9159
+ 9081 1
+ 51 9152
= 9161 9162
spec 4025 3586 4026
spec 9163 3588 9164
subst 9093 9095 4785 9160 9165
refl 9089
law 9167
subst 9092 9088 4785 9166 9168
+ 9082 1
+ 51 9161
= 9170 9171
spec 4025 3587 4026
spec 9172 3588 9173
subst 9087 9089 4786 9169 9174
+ 5131 5131
* 51 9082
+ 9177 9177
= 9178 1
+ 3588 5131
+ 9082 9177
= 9181 9170
= 9177 1
* 51 9081
+ 2819 9184
= 9185 1
+ 51 9184
= 9187 308
= 9184 1
* 51 9080
+ 2819 9190
= 9191 1
+ 51 9190
= 9193 308
= 9190 1
* 51 9079
+ 2819 9196
= 9197 1
+ 51 9196
= 9199 308
= 9196 1
+ 2819 2863
= 9202 1
+ 51 2863
= 9204 308
refl 5169
law 9206
subst 9205 3126 5 3138 9207
+ 1 2863
= 9202 9209
refl 5166
law 9211
subst 9210 2819 51 2847 9212
subst 9203 5169 3146 9208 9213
spec 5181 5 5187
subst 9201 5166 3146 9214 9215
refl 5162
law 9217
subst 9200 5158 3146 9216 9218
+ 1 9196
= 9197 9220
refl 5159
law 9222
subst 9221 2819 51 2847 9223
subst 9198 5162 3586 9219 9224
spec 5181 3146 5187
subst 9195 5159 3586 9225 9226
refl 5153
law 9228
subst 9194 5149 3586 9227 9229
+ 1 9190
= 9191 9231
refl 5150
law 9233
subst 9232 2819 51 2847 9234
subst 9192 5153 3587 9230 9235
spec 5181 3586 5187
subst 9189 5150 3587 9236 9237
refl 5144
law 9239
subst 9188 5140 3587 9238 9240
+ 1 9184
= 9185 9242
refl 5141
law 9244
subst 9243 2819 51 2847 9245
subst 9186 5144 3588 9241 9246
spec 5181 3587 5187
subst 9183 5141 3588 9247 9248
refl 9180
law 9250
subst 9182 5131 3588 9249 9251
+ 1 9177
= 9178 9253
refl 9176
law 9255
subst 9254 5131 3588 9249 9256
subst 9179 9180 9085 9252 9257
spec 5256 3588 5257
subst 9084 9176 9085 9258 9259
subst 9084 9085 4786 9175 9260
* 3575 6776
* 3575 6796
= 9263 5254
= 6796 1
+ 3577 17
= 9266 1
+ 3576 17
+ 51 9268
= 9269 308
= 9268 1
+ 3575 17
+ 51 9272
= 9273 308
spec 5355 5 5356
refl 5353
law 9276
subst 9274 5352 3586 9275 9277
spec 5361 5 5362
subst 9271 5353 3587 9278 9279
refl 5347
law 9281
subst 9270 5346 3587 9280 9282
spec 5368 5 5369
subst 9267 5347 3588 9283 9284
= 6796 42
refl 6776
law 9287
subst 9286 250 3577 5514 9288
subst 9265 5340 3588 9285 9289
refl 9262
law 9291
subst 9264 6776 3588 9290 9292
* 1 6796
= 6797 9294
refl 6788
law 9296
subst 9295 227 3575 5504 9297
subst 9077 9262 9078 9293 9298
subst 9077 9078 4786 9261 9299
refl 6794
law 9301
subst 9076 6788 4786 9300 9302
subst 6854 9063 6855 9074 9303
subst 6854 6855 6852 9062 9304
subst 6853 6794 6852 9305 9302
+ 1 8729
+ 1 9307
+ 1 9308
+ 1 9309
+ 1 9310
+ 1 9311
+ 51 9312
+ 51 9313
+ 51 9314
+ 51 9315
+ 51 9316
+ 51 9317
+ 51 9318
+ 51 9319
+ 51 9320
+ 51 9321
+ 51 9322
+ 51 9323
+ 51 9324
+ 51 9325
+ 51 9326
+ 51 9327
+ 51 9328
+ 51 9329
+ 51 9330
+ 51 9331
+ 51 9332
+ 51 9333
+ 51 9334
+ 51 9335
+ 51 9336
+ 51 9337
+ 51 9338
+ 51 9339
+ 51 9340
+ 51 9341
+ 51 9342
+ 51 9343
+ 1 8819
+ 1 9345
+ 9344 9346
+ 6896 6900
+ 5 9348
+ 5 9349
+ 5 9350
+ 5 9351
+ 5 9352
+ 5 9353
+ 51 9354
+ 51 9355
+ 51 9356
+ 51 9357
+ 51 9358
+ 51 9359
+ 51 9360
+ 51 9361
+ 51 9362
+ 51 9363
+ 51 9364
+ 51 9365
+ 51 9366
+ 51 9367
+ 51 9368
+ 51 9369
+ 51 9370
+ 51 9371
+ 51 9372
+ 51 9373
+ 51 9374
+ 51 9375
+ 51 9376
+ 51 9377
+ 51 9378
+ 51 9379
+ 51 9380
+ 51 9381
+ 51 9382
+ 51 9383
+ 51 9384
+ 51 9385
+ 6896 6856
+ 5 9387
+ 5 9388
+ 9386 9389
= 9390 1
+ 9343 9346
+ 51 9392
+ 9385 9389
+ 51 9394
= 9395 308
= 9394 1
+ 9342 9346
+ 51 9398
+ 9384 9389
+ 51 9400
= 9401 308
= 9400 1
+ 9341 9346
+ 51 9404
+ 9383 9389
+ 51 9406
= 9407 308
= 9406 1
+ 9340 9346
+ 51 9410
+ 9382 9389
+ 51 9412
= 9413 308
= 9412 1
+ 9339 9346
+ 51 9416
+ 9381 9389
+ 51 9418
= 9419 308
= 9418 1
+ 9338 9346
+ 51 9422
+ 9380 9389
+ 51 9424
= 9425 308
= 9424 1
+ 9337 9346
+ 51 9428
+ 9379 9389
+ 51 9430
= 9431 308
= 9430 1
+ 9336 9346
+ 51 9434
+ 9378 9389
+ 51 9436
= 9437 308
= 9436 1
+ 9335 9346
+ 51 9440
+ 9377 9389
+ 51 9442
= 9443 308
= 9442 1
+ 9334 9346
+ 51 9446
+ 9376 9389
+ 51 9448
= 9449 308
= 9448 1
+ 9333 9346
+ 51 9452
+ 9375 9389
+ 51 9454
= 9455 308
= 9454 1
+ 9332 9346
+ 51 9458
+ 9374 9389
+ 51 9460
= 9461 308
= 9460 1
+ 9331 9346
+ 51 9464
+ 9373 9389
+ 51 9466
= 9467 308
= 9466 1
+ 9330 9346
+ 51 9470
+ 9372 9389
+ 51 9472
= 9473 308
= 9472 1
+ 9329 9346
+ 51 9476
+ 9371 9389
+ 51 9478
= 9479 308
= 9478 1
+ 9328 9346
+ 51 9482
+ 9370 9389
+ 51 9484
= 9485 308
= 9484 1
+ 9327 9346
+ 51 9488
+ 9369 9389
+ 51 9490
= 9491 308
= 9490 1
+ 9326 9346
+ 51 9494
+ 9368 9389
+ 51 9496
= 9497 308
= 9496 1
+ 9325 9346
+ 51 9500
+ 9367 9389
+ 51 9502
= 9503 308
= 9502 1
+ 9324 9346
+ 51 9506
+ 9366 9389
+ 51 9508
= 9509 308
= 9508 1
+ 9323 9346
+ 51 9512
+ 9365 9389
+ 51 9514
= 9515 308
= 9514 1
+ 9322 9346
+ 51 9518
+ 9364 9389
+ 51 9520
= 9521 308
= 9520 1
+ 9321 9346
+ 51 9524
+ 9363 9389
+ 51 9526
= 9527 308
= 9526 1
+ 9320 9346
+ 51 9530
+ 9362 9389
+ 51 9532
= 9533 308
= 9532 1
+ 9319 9346
+ 51 9536
+ 9361 9389
+ 51 9538
= 9539 308
= 9538 1
+ 9318 9346
+ 51 9542
+ 9360 9389
+ 51 9544
= 9545 308
= 9544 1
+ 9317 9346
+ 51 9548
+ 9359 9389
+ 51 9550
= 9551 308
= 9550 1
+ 9316 9346
+ 51 9554
+ 9358 9389
+ 51 9556
= 9557 308
= 9556 1
+ 9315 9346
+ 51 9560
+ 9357 9389
+ 51 9562
= 9563 308
= 9562 1
+ 9314 9346
+ 51 9566
+ 9356 9389
+ 51 9568
= 9569 308
= 9568 1
+ 9313 9346
+ 51 9572
+ 9355 9389
+ 51 9574
= 9575 308
= 9574 1
+ 9312 9346
+ 51 9578
+ 9354 9389
+ 51 9580
= 9581 308
= 9580 1
+ 9311 9346
+ 1 9584
+ 9353 9389
+ 5 9586
= 9587 8
= 9586 1
+ 9310 9346
+ 1 9590
+ 9352 9389
+ 5 9592
= 9593 8
= 9592 1
+ 9309 9346
+ 1 9596
+ 9351 9389
+ 5 9598
= 9599 8
= 9598 1
+ 9308 9346
+ 1 9602
+ 9350 9389
+ 5 9604
= 9605 8
= 9604 1
+ 9307 9346
+ 1 9608
+ 9349 9389
+ 5 9610
= 9611 8
= 9610 1
+ 8729 9346
+ 1 9614
+ 9348 9389
+ 5 9616
= 9617 8
= 9616 1
+ 1 6811
+ 1 9620
+ 64 9621
+ 5 6903
+ 5 9623
+ 6896 9624
= 9625 1
+ 64 9620
+ 1 9627
+ 6896 9623
+ 5 9629
= 9630 8
+ 6896 8
+ 5 8708
= 9632 9633
+ 8786 1
+ 5 9635
= 8789 9636
all 9637
spec 34 64 419
spec 9638 1 9639
spec 9634 6811 9640
refl 9628
law 9642
subst 9631 9627 6813 9641 9643
spec 9634 9620 9640
subst 9626 9628 6814 9644 9645
+ 6808 9346
+ 64 9647
+ 6900 9389
+ 6896 9649
= 9650 8708
= 9649 1
+ 1 8711
+ 1 9653
+ 5 9654
+ 6896 6901
+ 5 9656
+ 5 9657
+ 17 9658
= 9659 1
+ 5 9653
+ 1 9661
+ 17 9657
+ 5 9663
= 9664 8
= 9663 1
+ 1 8712
+ 17 9656
+ 5 9668
= 9669 8
refl 9667
law 9671
subst 9670 8712 6811 8722 9672
spec 8719 1 8720
spec 32 8711 9674
subst 9666 9667 9620 9673 9675
refl 9662
law 9677
subst 9665 9661 9620 9676 9678
spec 32 9653 9674
subst 9660 9662 9621 9679 9680
+ 3627 9346
+ 5 9682
+ 6899 9389
+ 17 9684
= 9685 25
= 9684 1
+ 5 9308
+ 17 9350
= 9689 1
+ 5 9307
+ 1 9691
+ 17 9349
+ 5 9693
= 9694 8
= 9693 1
+ 1 8730
+ 17 9348
+ 5 9698
= 9699 8
refl 9697
law 9701
subst 9700 8730 8711 8731 9702
spec 32 8729 9674
subst 9696 9697 9653 9703 9704
refl 9692
law 9706
subst 9695 9691 9653 9705 9707
spec 32 9307 9674
subst 9690 9692 9654 9708 9709
+ 3626 9346
+ 5 9711
+ 6898 9389
+ 17 9713
= 9714 25
= 9713 1
+ 1 8738
+ 1 9717
+ 5 9718
+ 6896 6899
+ 5 9720
+ 5 9721
+ 17 9722
= 9723 1
+ 5 9717
+ 1 9725
+ 17 9721
+ 5 9727
= 9728 8
= 9727 1
+ 1 8739
+ 17 9720
+ 5 9732
= 9733 8
refl 9731
law 9735
subst 9734 8739 8729 8740 9736
spec 32 8738 9674
subst 9730 9731 9307 9737 9738
refl 9726
law 9740
subst 9729 9725 9307 9739 9741
spec 32 9717 9674
subst 9724 9726 9308 9742 9743
+ 3625 9346
+ 5 9745
+ 6897 9389
+ 17 9747
= 9748 25
= 9747 1
+ 1 8699
+ 1 9751
+ 5 9752
+ 5 8701
+ 5 9754
+ 17 9755
= 9756 1
+ 5 9751
+ 1 9758
+ 17 9754
+ 5 9760
= 9761 8
= 9760 1
+ 1 8741
+ 5 8743
= 9765 8
refl 9764
law 9767
subst 9766 8741 8738 8746 9768
spec 32 8699 9674
subst 9763 9764 9717 9769 9770
refl 9759
law 9772
subst 9762 9758 9717 9771 9773
spec 32 9751 9674
subst 9757 9759 9718 9774 9775
+ 3624 9346
+ 5 9777
+ 6856 9389
+ 17 9779
= 9780 25
= 9779 1
+ 1 8805
+ 1 9783
+ 5 9784
+ 6896 6897
+ 5 9786
+ 5 9787
+ 17 9788
= 9789 1
+ 5 9783
+ 1 9791
+ 17 9787
+ 5 9793
= 9794 8
= 9793 1
+ 1 8806
+ 17 9786
+ 5 9798
= 9799 8
refl 9797
law 9801
subst 9800 8806 8699 8807 9802
spec 32 8805 9674
subst 9796 9797 9751 9803 9804
refl 9792
law 9806
subst 9795 9791 9751 9805 9807
spec 32 9783 9674
subst 9790 9792 9752 9808 9809
+ 5 9346
+ 5 9811
+ 17 9389
+ 17 9813
= 9814 25
= 9813 1
+ 5 9345
+ 1 9817
+ 17 9388
+ 5 9819
= 9820 8
= 9819 1
+ 1 8820
+ 17 9387
+ 5 9824
= 9825 8
refl 9823
law 9827
subst 9826 8820 8805 8821 9828
spec 32 8819 9674
subst 9822 9823 9783 9829 9830
refl 9818
law 9832
subst 9821 9817 9783 9831 9833
spec 32 9345 9674
subst 9816 9818 9784 9834 9835
refl 9812
law 9837
subst 9815 9811 9784 9836 9838
spec 8752 9346 8756
subst 9782 9812 9785 9839 9840
subst 9782 9785 9752 9810 9841
refl 9778
law 9843
subst 9781 9777 9752 9842 9844
spec 8765 9346 8766
subst 9750 9778 9753 9845 9846
subst 9750 9753 9718 9776 9847
refl 9746
law 9849
subst 9749 9745 9718 9848 9850
spec 8775 9346 8776
subst 9716 9746 9719 9851 9852
subst 9716 9719 9308 9744 9853
refl 9712
law 9855
subst 9715 9711 9308 9854 9856
+ 6899 1
+ 17 8773
= 9858 9859
spec 8754 3626 8755
spec 9860 9346 9861
subst 9687 9712 9688 9857 9862
subst 9687 9688 9654 9710 9863
refl 9683
law 9865
subst 9686 9682 9654 9864 9866
+ 6900 1
+ 17 9858
= 9868 9869
spec 8754 3627 8755
spec 9870 9346 9871
subst 9652 9683 9655 9867 9872
subst 9652 9655 9621 9681 9873
refl 9648
law 9875
subst 9651 9647 9621 9874 9876
+ 9348 1
+ 6896 9868
= 9878 9879
spec 8791 6808 8792
spec 9880 9346 9881
subst 9619 9648 9622 9877 9882
subst 9619 9622 6814 9646 9883
refl 9615
law 9885
subst 9618 9614 6814 9884 9886
+ 9349 1
+ 5 9878
= 9888 9889
spec 22 8729 5867
spec 9890 9346 9891
subst 9613 9615 6815 9887 9892
refl 9609
law 9894
subst 9612 9608 6815 9893 9895
+ 9350 1
+ 5 9888
= 9897 9898
spec 22 9307 5867
spec 9899 9346 9900
subst 9607 9609 6816 9896 9901
refl 9603
law 9903
subst 9606 9602 6816 9902 9904
+ 9351 1
+ 5 9897
= 9906 9907
spec 22 9308 5867
spec 9908 9346 9909
subst 9601 9603 6817 9905 9910
refl 9597
law 9912
subst 9600 9596 6817 9911 9913
+ 9352 1
+ 5 9906
= 9915 9916
spec 22 9309 5867
spec 9917 9346 9918
subst 9595 9597 6818 9914 9919
refl 9591
law 9921
subst 9594 9590 6818 9920 9922
+ 9353 1
+ 5 9915
= 9924 9925
spec 22 9310 5867
spec 9926 9346 9927
subst 9589 9591 6819 9923 9928
refl 9585
law 9930
subst 9588 9584 6819 9929 9931
+ 9354 1
+ 5 9924
= 9933 9934
spec 22 9311 5867
spec 9935 9346 9936
subst 9583 9585 6820 9932 9937
refl 9579
law 9939
subst 9582 9578 6820 9938 9940
+ 9355 1
+ 51 9933
= 9942 9943
spec 4025 9312 4026
spec 9944 9346 9945
subst 9577 9579 6821 9941 9946
refl 9573
law 9948
subst 9576 9572 6821 9947 9949
+ 9356 1
+ 51 9942
= 9951 9952
spec 4025 9313 4026
spec 9953 9346 9954
subst 9571 9573 6822 9950 9955
refl 9567
law 9957
subst 9570 9566 6822 9956 9958
+ 9357 1
+ 51 9951
= 9960 9961
spec 4025 9314 4026
spec 9962 9346 9963
subst 9565 9567 6823 9959 9964
refl 9561
law 9966
subst 9564 9560 6823 9965 9967
+ 9358 1
+ 51 9960
= 9969 9970
spec 4025 9315 4026
spec 9971 9346 9972
subst 9559 9561 6824 9968 9973
refl 9555
law 9975
subst 9558 9554 6824 9974 9976
+ 9359 1
+ 51 9969
= 9978 9979
spec 4025 9316 4026
spec 9980 9346 9981
subst 9553 9555 6825 9977 9982
refl 9549
law 9984
subst 9552 9548 6825 9983 9985
+ 9360 1
+ 51 9978
= 9987 9988
spec 4025 9317 4026
spec 9989 9346 9990
subst 9547 9549 6826 9986 9991
refl 9543
law 9993
subst 9546 9542 6826 9992 9994
+ 9361 1
+ 51 9987
= 9996 9997
spec 4025 9318 4026
spec 9998 9346 9999
subst 9541 9543 6827 9995 10000
refl 9537
law 10002
subst 9540 9536 6827 10001 10003
+ 9362 1
+ 51 9996
= 10005 10006
spec 4025 9319 4026
spec 10007 9346 10008
subst 9535 9537 6828 10004 10009
refl 9531
law 10011
subst 9534 9530 6828 10010 10012
+ 9363 1
+ 51 10005
= 10014 10015
spec 4025 9320 4026
spec 10016 9346 10017
subst 9529 9531 6829 10013 10018
refl 9525
law 10020
subst 9528 9524 6829 10019 10021
+ 9364 1
+ 51 10014
= 10023 10024
spec 4025 9321 4026
spec 10025 9346 10026
subst 9523 9525 6830 10022 10027
refl 9519
law 10029
subst 9522 9518 6830 10028 10030
+ 9365 1
+ 51 10023
= 10032 10033
spec 4025 9322 4026
spec 10034 9346 10035
subst 9517 9519 6831 10031 10036
refl 9513
law 10038
subst 9516 9512 6831 10037 10039
+ 9366 1
+ 51 10032
= 10041 10042
spec 4025 9323 4026
spec 10043 9346 10044
subst 9511 9513 6832 10040 10045
refl 9507
law 10047
subst 9510 9506 6832 10046 10048
+ 9367 1
+ 51 10041
= 10050 10051
spec 4025 9324 4026
spec 10052 9346 10053
subst 9505 9507 6833 10049 10054
refl 9501
law 10056
subst 9504 9500 6833 10055 10057
+ 9368 1
+ 51 10050
= 10059 10060
spec 4025 9325 4026
spec 10061 9346 10062
subst 9499 9501 6834 10058 10063
refl 9495
law 10065
subst 9498 9494 6834 10064 10066
+ 9369 1
+ 51 10059
= 10068 10069
spec 4025 9326 4026
spec 10070 9346 10071
subst 9493 9495 6835 10067 10072
refl 9489
law 10074
subst 9492 9488 6835 10073 10075
+ 9370 1
+ 51 10068
= 10077 10078
spec 4025 9327 4026
spec 10079 9346 10080
subst 9487 9489 6836 10076 10081
refl 9483
law 10083
subst 9486 9482 6836 10082 10084
+ 9371 1
+ 51 10077
= 10086 10087
spec 4025 9328 4026
spec 10088 9346 10089
subst 9481 9483 6837 10085 10090
refl 9477
law 10092
subst 9480 9476 6837 10091 10093
+ 9372 1
+ 51 10086
= 10095 10096
spec 4025 9329 4026
spec 10097 9346 10098
subst 9475 9477 6838 10094 10099
refl 9471
law 10101
subst 9474 9470 6838 10100 10102
+ 9373 1
+ 51 10095
= 10104 10105
spec 4025 9330 4026
spec 10106 9346 10107
subst 9469 9471 6839 10103 10108
refl 9465
law 10110
subst 9468 9464 6839 10109 10111
+ 9374 1
+ 51 10104
= 10113 10114
spec 4025 9331 4026
spec 10115 9346 10116
subst 9463 9465 6840 10112 10117
refl 9459
law 10119
subst 9462 9458 6840 10118 10120
+ 9375 1
+ 51 10113
= 10122 10123
spec 4025 9332 4026
spec 10124 9346 10125
subst 9457 9459 6841 10121 10126
refl 9453
law 10128
subst 9456 9452 6841 10127 10129
+ 9376 1
+ 51 10122
= 10131 10132
spec 4025 9333 4026
spec 10133 9346 10134
subst 9451 9453 6842 10130 10135
refl 9447
law 10137
subst 9450 9446 6842 10136 10138
+ 9377 1
+ 51 10131
= 10140 10141
spec 4025 9334 4026
spec 10142 9346 10143
subst 9445 9447 6843 10139 10144
refl 9441
law 10146
subst 9444 9440 6843 10145 10147
+ 9378 1
+ 51 10140
= 10149 10150
spec 4025 9335 4026
spec 10151 9346 10152
subst 9439 9441 6844 10148 10153
refl 9435
law 10155
subst 9438 9434 6844 10154 10156
+ 9379 1
+ 51 10149
= 10158 10159
spec 4025 9336 4026
spec 10160 9346 10161
subst 9433 9435 6845 10157 10162
refl 9429
law 10164
subst 9432 9428 6845 10163 10165
+ 9380 1
+ 51 10158
= 10167 10168
spec 4025 9337 4026
spec 10169 9346 10170
subst 9427 9429 6846 10166 10171
refl 9423
law 10173
subst 9426 9422 6846 10172 10174
+ 9381 1
+ 51 10167
= 10176 10177
spec 4025 9338 4026
spec 10178 9346 10179
subst 9421 9423 6847 10175 10180
refl 9417
law 10182
subst 9420 9416 6847 10181 10183
+ 9382 1
+ 51 10176
= 10185 10186
spec 4025 9339 4026
spec 10187 9346 10188
subst 9415 9417 6848 10184 10189
refl 9411
law 10191
subst 9414 9410 6848 10190 10192
+ 9383 1
+ 51 10185
= 10194 10195
spec 4025 9340 4026
spec 10196 9346 10197
subst 9409 9411 6849 10193 10198
refl 9405
law 10200
subst 9408 9404 6849 10199 10201
+ 9384 1
+ 51 10194
= 10203 10204
spec 4025 9341 4026
spec 10205 9346 10206
subst 9403 9405 6850 10202 10207
refl 9399
law 10209
subst 9402 9398 6850 10208 10210
+ 9385 1
+ 51 10203
= 10212 10213
spec 4025 9342 4026
spec 10214 9346 10215
subst 9397 9399 6851 10211 10216
refl 9393
law 10218
subst 9396 9392 6851 10217 10219
+ 9386 1
+ 51 10212
= 10221 10222
spec 4025 9343 4026
spec 10223 9346 10224
subst 9391 9393 6852 10220 10225
+ 9344 6687
+ 9386 245
= 10228 10221
= 245 1
+ 1 3624
+ 1 10231
+ 10232 64
+ 5 6856
+ 5 10234
+ 10235 6896
= 10236 1
+ 10231 64
+ 1 10238
+ 10234 6896
+ 5 10240
= 10241 8
= 10240 1
+ 3624 64
+ 1 10244
+ 6856 6896
+ 5 10246
= 10247 8
= 10246 1
+ 5 8843
+ 17 6896
+ 17 10251
= 10252 25
refl 10250
law 10254
subst 10253 8843 8831 8846 10255
spec 8752 64 8756
subst 10249 10250 8832 10256 10257
subst 10249 8832 8819 8833 10258
refl 10245
law 10260
subst 10248 10244 8819 10259 10261
+ 10234 1
+ 5 8750
= 10263 10264
spec 22 3624 5867
spec 10265 64 10266
subst 10243 10245 9345 10262 10267
refl 10239
law 10269
subst 10242 10238 9345 10268 10270
+ 10235 1
+ 5 10263
= 10272 10273
spec 22 10231 5867
spec 10274 64 10275
subst 10237 10239 9346 10271 10276
+ 10232 59
+ 10235 69
= 10279 10272
refl 10278
law 10281
subst 10280 59 64 8855 10282
= 245 8859
= 244 1
+ 3624 3532
+ 6856 3624
= 10287 1
+ 1 13
+ 5 10289
+ 5 377
+ 17 10291
= 10292 1
+ 5 13
+ 1 10294
+ 17 377
+ 5 10296
= 10297 8
spec 32 5 9674
refl 10295
law 10300
subst 10298 10294 10231 10299 10301
spec 32 13 9674
subst 10293 10295 10232 10302 10303
+ 5 3532
+ 5 10305
+ 17 3624
+ 17 10307
= 10308 25
= 10307 1
+ 1 8
+ 5 18
= 10312 8
spec 8844 1 8845
refl 10311
law 10315
subst 10313 8 13 10314 10316
spec 32 1 9674
subst 10310 10311 10289 10317 10318
refl 10306
law 10320
subst 10309 10305 10289 10319 10321
spec 8752 3532 8756
subst 10288 10306 10290 10322 10323
subst 10288 10290 10232 10304 10324
+ 3624 3492
+ 6856 243
= 10327 8750
= 243 1
* 3575 5
= 10330 1
+ 3126 3126
= 10332 1
+ 1 55
+ 5 3126
= 10335 8
refl 10334
law 10337
subst 10336 55 1 5171 10338
= 10332 5175
refl 5255
law 10341
subst 10340 55 1 5171 10342
subst 10333 10334 3532 10339 10343
spec 5256 1 5257
subst 10331 5255 3532 10344 10345
= 243 64
refl 3492
law 10348
subst 10347 227 3575 5504 10349
subst 10329 5254 3532 10346 10350
refl 10326
law 10352
subst 10328 3492 3532 10351 10353
+ 1 243
= 244 10355
= 239 1
* 3575 17
= 10358 1
+ 2863 2863
= 10360 1
+ 17 2863
= 10362 25
refl 10335
law 10364
subst 10363 3126 5 3138 10365
= 10360 9209
refl 10332
law 10368
subst 10367 3126 5 3138 10369
subst 10361 10335 3624 10366 10370
spec 5256 5 5257
subst 10359 10332 3624 10371 10372
= 239 3155
refl 243
law 10375
subst 10374 227 3575 5504 10376
subst 10357 10330 3624 10373 10377
refl 6686
law 10379
subst 10356 243 3624 10378 10380
subst 10285 10326 10286 10354 10381
subst 10285 10286 10232 10325 10382
refl 6687
law 10384
subst 10284 6686 10232 10383 10385
subst 10230 10278 10233 10283 10386
subst 10230 10233 9346 10277 10387
refl 10227
law 10389
subst 10229 6687 9346 10388 10390
+ 1 245
= 6806 10392
= 6800 1
+ 51 10232
+ 51 10395
+ 51 10396
+ 51 10397
+ 51 10398
+ 51 10399
+ 51 10400
+ 51 10401
+ 51 10402
+ 51 10403
+ 51 10404
+ 51 10405
+ 51 10406
+ 51 10407
+ 51 10408
+ 51 10409
+ 1 9752
+ 1 10411
+ 51 10412
+ 51 10413
+ 51 10414
+ 51 10415
+ 51 10416
+ 51 10417
+ 51 10418
+ 51 10419
+ 51 10420
+ 51 10421
+ 51 10422
+ 51 10423
+ 51 10424
+ 51 10425
+ 51 10426
+ 51 10427
+ 10410 10428
+ 51 10235
+ 51 10430
+ 51 10431
+ 51 10432
+ 51 10433
+ 51 10434
+ 51 10435
+ 51 10436
+ 51 10437
+ 51 10438
+ 51 10439
+ 51 10440
+ 51 10441
+ 51 10442
+ 51 10443
+ 51 10444
+ 5 9755
+ 5 10446
+ 51 10447
+ 51 10448
+ 51 10449
+ 51 10450
+ 51 10451
+ 51 10452
+ 51 10453
+ 51 10454
+ 51 10455
+ 51 10456
+ 51 10457
+ 51 10458
+ 51 10459
+ 51 10460
+ 51 10461
+ 51 10462
+ 10445 10463
= 10464 1
+ 10409 10428
+ 51 10466
+ 10444 10463
+ 51 10468
= 10469 308
= 10468 1
+ 10408 10428
+ 51 10472
+ 10443 10463
+ 51 10474
= 10475 308
= 10474 1
+ 10407 10428
+ 51 10478
+ 10442 10463
+ 51 10480
= 10481 308
= 10480 1
+ 10406 10428
+ 51 10484
+ 10441 10463
+ 51 10486
= 10487 308
= 10486 1
+ 10405 10428
+ 51 10490
+ 10440 10463
+ 51 10492
= 10493 308
= 10492 1
+ 10404 10428
+ 51 10496
+ 10439 10463
+ 51 10498
= 10499 308
= 10498 1
+ 10403 10428
+ 51 10502
+ 10438 10463
+ 51 10504
= 10505 308
= 10504 1
+ 10402 10428
+ 51 10508
+ 10437 10463
+ 51 10510
= 10511 308
= 10510 1
+ 10401 10428
+ 51 10514
+ 10436 10463
+ 51 10516
= 10517 308
= 10516 1
+ 10400 10428
+ 51 10520
+ 10435 10463
+ 51 10522
= 10523 308
= 10522 1
+ 10399 10428
+ 51 10526
+ 10434 10463
+ 51 10528
= 10529 308
= 10528 1
+ 10398 10428
+ 51 10532
+ 10433 10463
+ 51 10534
= 10535 308
= 10534 1
+ 10397 10428
+ 51 10538
+ 10432 10463
+ 51 10540
= 10541 308
= 10540 1
+ 10396 10428
+ 51 10544
+ 10431 10463
+ 51 10546
= 10547 308
= 10546 1
+ 10395 10428
+ 51 10550
+ 10430 10463
+ 51 10552
= 10553 308
= 10552 1
+ 10232 10428
+ 51 10556
+ 10235 10463
+ 51 10558
= 10559 308
= 10558 1
+ 51 9311
+ 51 10562
+ 51 10563
+ 51 10564
+ 51 10565
+ 51 10566
+ 51 10567
+ 51 10568
+ 51 10569
+ 51 10570
+ 51 10571
+ 51 10572
+ 51 10573
+ 51 10574
+ 51 10575
+ 51 10576
+ 1 10577
+ 51 9353
+ 51 10579
+ 51 10580
+ 51 10581
+ 51 10582
+ 51 10583
+ 51 10584
+ 51 10585
+ 51 10586
+ 51 10587
+ 51 10588
+ 51 10589
+ 51 10590
+ 51 10591
+ 51 10592
+ 51 10593
+ 5 10594
= 10595 1
+ 1 10576
+ 51 10597
+ 5 10593
+ 51 10599
= 10600 308
= 10599 1
+ 1 10575
+ 51 10603
+ 5 10592
+ 51 10605
= 10606 308
= 10605 1
+ 1 10574
+ 51 10609
+ 5 10591
+ 51 10611
= 10612 308
= 10611 1
+ 1 10573
+ 51 10615
+ 5 10590
+ 51 10617
= 10618 308
= 10617 1
+ 1 10572
+ 51 10621
+ 5 10589
+ 51 10623
= 10624 308
= 10623 1
+ 1 10571
+ 51 10627
+ 5 10588
+ 51 10629
= 10630 308
= 10629 1
+ 1 10570
+ 51 10633
+ 5 10587
+ 51 10635
= 10636 308
= 10635 1
+ 1 10569
+ 51 10639
+ 5 10586
+ 51 10641
= 10642 308
= 10641 1
+ 1 10568
+ 51 10645
+ 5 10585
+ 51 10647
= 10648 308
= 10647 1
+ 1 10567
+ 51 10651
+ 5 10584
+ 51 10653
= 10654 308
= 10653 1
+ 1 10566
+ 51 10657
+ 5 10583
+ 51 10659
= 10660 308
= 10659 1
+ 1 10565
+ 51 10663
+ 5 10582
+ 51 10665
= 10666 308
= 10665 1
+ 1 10564
+ 51 10669
+ 5 10581
+ 51 10671
= 10672 308
= 10671 1
+ 1 10563
+ 51 10675
+ 5 10580
+ 51 10677
= 10678 308
= 10677 1
+ 1 10562
+ 51 10681
+ 5 10579
+ 51 10683
= 10684 308
spec 3871 9311 3873
refl 10682
law 10687
subst 10685 10681 9313 10686 10688
spec 3871 10562 3873
subst 10680 10682 9314 10689 10690
refl 10676
law 10692
subst 10679 10675 9314 10691 10693
spec 3871 10563 3873
subst 10674 10676 9315 10694 10695
refl 10670
law 10697
subst 10673 10669 9315 10696 10698
spec 3871 10564 3873
subst 10668 10670 9316 10699 10700
refl 10664
law 10702
subst 10667 10663 9316 10701 10703
spec 3871 10565 3873
subst 10662 10664 9317 10704 10705
refl 10658
law 10707
subst 10661 10657 9317 10706 10708
spec 3871 10566 3873
subst 10656 10658 9318 10709 10710
refl 10652
law 10712
subst 10655 10651 9318 10711 10713
spec 3871 10567 3873
subst 10650 10652 9319 10714 10715
refl 10646
law 10717
subst 10649 10645 9319 10716 10718
spec 3871 10568 3873
subst 10644 10646 9320 10719 10720
refl 10640
law 10722
subst 10643 10639 9320 10721 10723
spec 3871 10569 3873
subst 10638 10640 9321 10724 10725
refl 10634
law 10727
subst 10637 10633 9321 10726 10728
spec 3871 10570 3873
subst 10632 10634 9322 10729 10730
refl 10628
law 10732
subst 10631 10627 9322 10731 10733
spec 3871 10571 3873
subst 10626 10628 9323 10734 10735
refl 10622
law 10737
subst 10625 10621 9323 10736 10738
spec 3871 10572 3873
subst 10620 10622 9324 10739 10740
refl 10616
law 10742
subst 10619 10615 9324 10741 10743
spec 3871 10573 3873
subst 10614 10616 9325 10744 10745
refl 10610
law 10747
subst 10613 10609 9325 10746 10748
spec 3871 10574 3873
subst 10608 10610 9326 10749 10750
refl 10604
law 10752
subst 10607 10603 9326 10751 10753
spec 3871 10575 3873
subst 10602 10604 9327 10754 10755
refl 10598
law 10757
subst 10601 10597 9327 10756 10758
spec 3871 10576 3873
subst 10596 10598 9328 10759 10760
+ 10231 10428
+ 1 10762
+ 10234 10463
+ 5 10764
= 10765 8
= 10764 1
+ 51 9310
+ 51 10768
+ 51 10769
+ 51 10770
+ 51 10771
+ 51 10772
+ 51 10773
+ 51 10774
+ 51 10775
+ 51 10776
+ 51 10777
+ 51 10778
+ 51 10779
+ 51 10780
+ 51 10781
+ 51 10782
+ 1 10783
+ 51 9352
+ 51 10785
+ 51 10786
+ 51 10787
+ 51 10788
+ 51 10789
+ 51 10790
+ 51 10791
+ 51 10792
+ 51 10793
+ 51 10794
+ 51 10795
+ 51 10796
+ 51 10797
+ 51 10798
+ 51 10799
+ 5 10800
= 10801 1
+ 1 10782
+ 51 10803
+ 5 10799
+ 51 10805
= 10806 308
= 10805 1
+ 1 10781
+ 51 10809
+ 5 10798
+ 51 10811
= 10812 308
= 10811 1
+ 1 10780
+ 51 10815
+ 5 10797
+ 51 10817
= 10818 308
= 10817 1
+ 1 10779
+ 51 10821
+ 5 10796
+ 51 10823
= 10824 308
= 10823 1
+ 1 10778
+ 51 10827
+ 5 10795
+ 51 10829
= 10830 308
= 10829 1
+ 1 10777
+ 51 10833
+ 5 10794
+ 51 10835
= 10836 308
= 10835 1
+ 1 10776
+ 51 10839
+ 5 10793
+ 51 10841
= 10842 308
= 10841 1
+ 1 10775
+ 51 10845
+ 5 10792
+ 51 10847
= 10848 308
= 10847 1
+ 1 10774
+ 51 10851
+ 5 10791
+ 51 10853
= 10854 308
= 10853 1
+ 1 10773
+ 51 10857
+ 5 10790
+ 51 10859
= 10860 308
= 10859 1
+ 1 10772
+ 51 10863
+ 5 10789
+ 51 10865
= 10866 308
= 10865 1
+ 1 10771
+ 51 10869
+ 5 10788
+ 51 10871
= 10872 308
= 10871 1
+ 1 10770
+ 51 10875
+ 5 10787
+ 51 10877
= 10878 308
= 10877 1
+ 1 10769
+ 51 10881
+ 5 10786
+ 51 10883
= 10884 308
= 10883 1
+ 1 10768
+ 51 10887
+ 5 10785
+ 51 10889
= 10890 308
spec 3871 9310 3873
refl 10888
law 10893
subst 10891 10887 10562 10892 10894
spec 3871 10768 3873
subst 10886 10888 10563 10895 10896
refl 10882
law 10898
subst 10885 10881 10563 10897 10899
spec 3871 10769 3873
subst 10880 10882 10564 10900 10901
refl 10876
law 10903
subst 10879 10875 10564 10902 10904
spec 3871 10770 3873
subst 10874 10876 10565 10905 10906
refl 10870
law 10908
subst 10873 10869 10565 10907 10909
spec 3871 10771 3873
subst 10868 10870 10566 10910 10911
refl 10864
law 10913
subst 10867 10863 10566 10912 10914
spec 3871 10772 3873
subst 10862 10864 10567 10915 10916
refl 10858
law 10918
subst 10861 10857 10567 10917 10919
spec 3871 10773 3873
subst 10856 10858 10568 10920 10921
refl 10852
law 10923
subst 10855 10851 10568 10922 10924
spec 3871 10774 3873
subst 10850 10852 10569 10925 10926
refl 10846
law 10928
subst 10849 10845 10569 10927 10929
spec 3871 10775 3873
subst 10844 10846 10570 10930 10931
refl 10840
law 10933
subst 10843 10839 10570 10932 10934
spec 3871 10776 3873
subst 10838 10840 10571 10935 10936
refl 10834
law 10938
subst 10837 10833 10571 10937 10939
spec 3871 10777 3873
subst 10832 10834 10572 10940 10941
refl 10828
law 10943
subst 10831 10827 10572 10942 10944
spec 3871 10778 3873
subst 10826 10828 10573 10945 10946
refl 10822
law 10948
subst 10825 10821 10573 10947 10949
spec 3871 10779 3873
subst 10820 10822 10574 10950 10951
refl 10816
law 10953
subst 10819 10815 10574 10952 10954
spec 3871 10780 3873
subst 10814 10816 10575 10955 10956
refl 10810
law 10958
subst 10813 10809 10575 10957 10959
spec 3871 10781 3873
subst 10808 10810 10576 10960 10961
refl 10804
law 10963
subst 10807 10803 10576 10962 10964
spec 3871 10782 3873
subst 10802 10804 10577 10965 10966
+ 3624 10428
+ 1 10968
+ 6856 10463
+ 5 10970
= 10971 8
= 10970 1
+ 1 9718
+ 1 10974
+ 51 10975
+ 51 10976
+ 51 10977
+ 51 10978
+ 51 10979
+ 51 10980
+ 51 10981
+ 51 10982
+ 51 10983
+ 51 10984
+ 51 10985
+ 51 10986
+ 51 10987
+ 51 10988
+ 51 10989
+ 51 10990
+ 5 10991
+ 5 9722
+ 5 10993
+ 51 10994
+ 51 10995
+ 51 10996
+ 51 10997
+ 51 10998
+ 51 10999
+ 51 11000
+ 51 11001
+ 51 11002
+ 51 11003
+ 51 11004
+ 51 11005
+ 51 11006
+ 51 11007
+ 51 11008
+ 51 11009
+ 17 11010
= 11011 1
+ 5 10990
+ 51 11013
+ 17 11009
+ 51 11015
= 11016 308
= 11015 1
+ 5 10989
+ 51 11019
+ 17 11008
+ 51 11021
= 11022 308
= 11021 1
+ 5 10988
+ 51 11025
+ 17 11007
+ 51 11027
= 11028 308
= 11027 1
+ 5 10987
+ 51 11031
+ 17 11006
+ 51 11033
= 11034 308
= 11033 1
+ 5 10986
+ 51 11037
+ 17 11005
+ 51 11039
= 11040 308
= 11039 1
+ 5 10985
+ 51 11043
+ 17 11004
+ 51 11045
= 11046 308
= 11045 1
+ 5 10984
+ 51 11049
+ 17 11003
+ 51 11051
= 11052 308
= 11051 1
+ 5 10983
+ 51 11055
+ 17 11002
+ 51 11057
= 11058 308
= 11057 1
+ 5 10982
+ 51 11061
+ 17 11001
+ 51 11063
= 11064 308
= 11063 1
+ 5 10981
+ 51 11067
+ 17 11000
+ 51 11069
= 11070 308
= 11069 1
+ 5 10980
+ 51 11073
+ 17 10999
+ 51 11075
= 11076 308
= 11075 1
+ 5 10979
+ 51 11079
+ 17 10998
+ 51 11081
= 11082 308
= 11081 1
+ 5 10978
+ 51 11085
+ 17 10997
+ 51 11087
= 11088 308
= 11087 1
+ 5 10977
+ 51 11091
+ 17 10996
+ 51 11093
= 11094 308
= 11093 1
+ 5 10976
+ 51 11097
+ 17 10995
+ 51 11099
= 11100 308
= 11099 1
+ 5 10975
+ 51 11103
+ 17 10994
+ 51 11105
= 11106 308
= 11105 1
+ 5 10974
+ 1 11109
+ 17 10993
+ 5 11111
= 11112 8
= 11111 1
+ 1 9719
+ 5 9723
= 11116 8
refl 11115
law 11118
subst 11117 9719 9308 9744 11119
spec 32 9718 9674
subst 11114 11115 9309 11120 11121
refl 11110
law 11123
subst 11113 11109 9309 11122 11124
spec 32 10974 9674
subst 11108 11110 9310 11125 11126
refl 11104
law 11128
subst 11107 11103 9310 11127 11129
spec 9123 10975 9124
subst 11102 11104 10768 11130 11131
refl 11098
law 11133
subst 11101 11097 10768 11132 11134
spec 9123 10976 9124
subst 11096 11098 10769 11135 11136
refl 11092
law 11138
subst 11095 11091 10769 11137 11139
spec 9123 10977 9124
subst 11090 11092 10770 11140 11141
refl 11086
law 11143
subst 11089 11085 10770 11142 11144
spec 9123 10978 9124
subst 11084 11086 10771 11145 11146
refl 11080
law 11148
subst 11083 11079 10771 11147 11149
spec 9123 10979 9124
subst 11078 11080 10772 11150 11151
refl 11074
law 11153
subst 11077 11073 10772 11152 11154
spec 9123 10980 9124
subst 11072 11074 10773 11155 11156
refl 11068
law 11158
subst 11071 11067 10773 11157 11159
spec 9123 10981 9124
subst 11066 11068 10774 11160 11161
refl 11062
law 11163
subst 11065 11061 10774 11162 11164
spec 9123 10982 9124
subst 11060 11062 10775 11165 11166
refl 11056
law 11168
subst 11059 11055 10775 11167 11169
spec 9123 10983 9124
subst 11054 11056 10776 11170 11171
refl 11050
law 11173
subst 11053 11049 10776 11172 11174
spec 9123 10984 9124
subst 11048 11050 10777 11175 11176
refl 11044
law 11178
subst 11047 11043 10777 11177 11179
spec 9123 10985 9124
subst 11042 11044 10778 11180 11181
refl 11038
law 11183
subst 11041 11037 10778 11182 11184
spec 9123 10986 9124
subst 11036 11038 10779 11185 11186
refl 11032
law 11188
subst 11035 11031 10779 11187 11189
spec 9123 10987 9124
subst 11030 11032 10780 11190 11191
refl 11026
law 11193
subst 11029 11025 10780 11192 11194
spec 9123 10988 9124
subst 11024 11026 10781 11195 11196
refl 11020
law 11198
subst 11023 11019 10781 11197 11199
spec 9123 10989 9124
subst 11018 11020 10782 11200 11201
refl 11014
law 11203
subst 11017 11013 10782 11202 11204
spec 9123 10990 9124
subst 11012 11014 10783 11205 11206
+ 5 10428
+ 5 11208
+ 17 10463
+ 17 11210
= 11211 25
= 11210 1
+ 5 10427
+ 51 11214
+ 17 10462
+ 51 11216
= 11217 308
= 11216 1
+ 5 10426
+ 51 11220
+ 17 10461
+ 51 11222
= 11223 308
= 11222 1
+ 5 10425
+ 51 11226
+ 17 10460
+ 51 11228
= 11229 308
= 11228 1
+ 5 10424
+ 51 11232
+ 17 10459
+ 51 11234
= 11235 308
= 11234 1
+ 5 10423
+ 51 11238
+ 17 10458
+ 51 11240
= 11241 308
= 11240 1
+ 5 10422
+ 51 11244
+ 17 10457
+ 51 11246
= 11247 308
= 11246 1
+ 5 10421
+ 51 11250
+ 17 10456
+ 51 11252
= 11253 308
= 11252 1
+ 5 10420
+ 51 11256
+ 17 10455
+ 51 11258
= 11259 308
= 11258 1
+ 5 10419
+ 51 11262
+ 17 10454
+ 51 11264
= 11265 308
= 11264 1
+ 5 10418
+ 51 11268
+ 17 10453
+ 51 11270
= 11271 308
= 11270 1
+ 5 10417
+ 51 11274
+ 17 10452
+ 51 11276
= 11277 308
= 11276 1
+ 5 10416
+ 51 11280
+ 17 10451
+ 51 11282
= 11283 308
= 11282 1
+ 5 10415
+ 51 11286
+ 17 10450
+ 51 11288
= 11289 308
= 11288 1
+ 5 10414
+ 51 11292
+ 17 10449
+ 51 11294
= 11295 308
= 11294 1
+ 5 10413
+ 51 11298
+ 17 10448
+ 51 11300
= 11301 308
= 11300 1
+ 5 10412
+ 51 11304
+ 17 10447
+ 51 11306
= 11307 308
= 11306 1
+ 5 10411
+ 1 11310
+ 17 10446
+ 5 11312
= 11313 8
= 11312 1
+ 1 9753
+ 5 9756
= 11317 8
refl 11316
law 11319
subst 11318 9753 9718 9776 11320
spec 32 9752 9674
subst 11315 11316 10974 11321 11322
refl 11311
law 11324
subst 11314 11310 10974 11323 11325
spec 32 10411 9674
subst 11309 11311 10975 11326 11327
refl 11305
law 11329
subst 11308 11304 10975 11328 11330
spec 9123 10412 9124
subst 11303 11305 10976 11331 11332
refl 11299
law 11334
subst 11302 11298 10976 11333 11335
spec 9123 10413 9124
subst 11297 11299 10977 11336 11337
refl 11293
law 11339
subst 11296 11292 10977 11338 11340
spec 9123 10414 9124
subst 11291 11293 10978 11341 11342
refl 11287
law 11344
subst 11290 11286 10978 11343 11345
spec 9123 10415 9124
subst 11285 11287 10979 11346 11347
refl 11281
law 11349
subst 11284 11280 10979 11348 11350
spec 9123 10416 9124
subst 11279 11281 10980 11351 11352
refl 11275
law 11354
subst 11278 11274 10980 11353 11355
spec 9123 10417 9124
subst 11273 11275 10981 11356 11357
refl 11269
law 11359
subst 11272 11268 10981 11358 11360
spec 9123 10418 9124
subst 11267 11269 10982 11361 11362
refl 11263
law 11364
subst 11266 11262 10982 11363 11365
spec 9123 10419 9124
subst 11261 11263 10983 11366 11367
refl 11257
law 11369
subst 11260 11256 10983 11368 11370
spec 9123 10420 9124
subst 11255 11257 10984 11371 11372
refl 11251
law 11374
subst 11254 11250 10984 11373 11375
spec 9123 10421 9124
subst 11249 11251 10985 11376 11377
refl 11245
law 11379
subst 11248 11244 10985 11378 11380
spec 9123 10422 9124
subst 11243 11245 10986 11381 11382
refl 11239
law 11384
subst 11242 11238 10986 11383 11385
spec 9123 10423 9124
subst 11237 11239 10987 11386 11387
refl 11233
law 11389
subst 11236 11232 10987 11388 11390
spec 9123 10424 9124
subst 11231 11233 10988 11391 11392
refl 11227
law 11394
subst 11230 11226 10988 11393 11395
spec 9123 10425 9124
subst 11225 11227 10989 11396 11397
refl 11221
law 11399
subst 11224 11220 10989 11398 11400
spec 9123 10426 9124
subst 11219 11221 10990 11401 11402
refl 11215
law 11404
subst 11218 11214 10990 11403 11405
spec 9123 10427 9124
subst 11213 11215 10991 11406 11407
refl 11209
law 11409
subst 11212 11208 10991 11408 11410
spec 8752 10428 8756
subst 10973 11209 10992 11411 11412
subst 10973 10992 10783 11207 11413
refl 10969
law 11415
subst 10972 10968 10783 11414 11416
spec 10265 10428 10266
subst 10767 10969 10784 11417 11418
subst 10767 10784 10577 10967 11419
refl 10763
law 11421
subst 10766 10762 10577 11420 11422
spec 10274 10428 10275
subst 10561 10763 10578 11423 11424
subst 10561 10578 9328 10761 11425
refl 10557
law 11427
subst 10560 10556 9328 11426 11428
+ 10430 1
+ 51 10272
= 11430 11431
spec 4025 10232 4026
spec 11432 10428 11433
subst 10555 10557 9329 11429 11434
refl 10551
law 11436
subst 10554 10550 9329 11435 11437
+ 10431 1
+ 51 11430
= 11439 11440
spec 4025 10395 4026
spec 11441 10428 11442
subst 10549 10551 9330 11438 11443
refl 10545
law 11445
subst 10548 10544 9330 11444 11446
+ 10432 1
+ 51 11439
= 11448 11449
spec 4025 10396 4026
spec 11450 10428 11451
subst 10543 10545 9331 11447 11452
refl 10539
law 11454
subst 10542 10538 9331 11453 11455
+ 10433 1
+ 51 11448
= 11457 11458
spec 4025 10397 4026
spec 11459 10428 11460
subst 10537 10539 9332 11456 11461
refl 10533
law 11463
subst 10536 10532 9332 11462 11464
+ 10434 1
+ 51 11457
= 11466 11467
spec 4025 10398 4026
spec 11468 10428 11469
subst 10531 10533 9333 11465 11470
refl 10527
law 11472
subst 10530 10526 9333 11471 11473
+ 10435 1
+ 51 11466
= 11475 11476
spec 4025 10399 4026
spec 11477 10428 11478
subst 10525 10527 9334 11474 11479
refl 10521
law 11481
subst 10524 10520 9334 11480 11482
+ 10436 1
+ 51 11475
= 11484 11485
spec 4025 10400 4026
spec 11486 10428 11487
subst 10519 10521 9335 11483 11488
refl 10515
law 11490
subst 10518 10514 9335 11489 11491
+ 10437 1
+ 51 11484
= 11493 11494
spec 4025 10401 4026
spec 11495 10428 11496
subst 10513 10515 9336 11492 11497
refl 10509
law 11499
subst 10512 10508 9336 11498 11500
+ 10438 1
+ 51 11493
= 11502 11503
spec 4025 10402 4026
spec 11504 10428 11505
subst 10507 10509 9337 11501 11506
refl 10503
law 11508
subst 10506 10502 9337 11507 11509
+ 10439 1
+ 51 11502
= 11511 11512
spec 4025 10403 4026
spec 11513 10428 11514
subst 10501 10503 9338 11510 11515
refl 10497
law 11517
subst 10500 10496 9338 11516 11518
+ 10440 1
+ 51 11511
= 11520 11521
spec 4025 10404 4026
spec 11522 10428 11523
subst 10495 10497 9339 11519 11524
refl 10491
law 11526
subst 10494 10490 9339 11525 11527
+ 10441 1
+ 51 11520
= 11529 11530
spec 4025 10405 4026
spec 11531 10428 11532
subst 10489 10491 9340 11528 11533
refl 10485
law 11535
subst 10488 10484 9340 11534 11536
+ 10442 1
+ 51 11529
= 11538 11539
spec 4025 10406 4026
spec 11540 10428 11541
subst 10483 10485 9341 11537 11542
refl 10479
law 11544
subst 10482 10478 9341 11543 11545
+ 10443 1
+ 51 11538
= 11547 11548
spec 4025 10407 4026
spec 11549 10428 11550
subst 10477 10479 9342 11546 11551
refl 10473
law 11553
subst 10476 10472 9342 11552 11554
+ 10444 1
+ 51 11547
= 11556 11557
spec 4025 10408 4026
spec 11558 10428 11559
subst 10471 10473 9343 11555 11560
refl 10467
law 11562
subst 10470 10466 9343 11561 11563
+ 10445 1
+ 51 11556
= 11565 11566
spec 4025 10409 4026
spec 11567 10428 11568
subst 10465 10467 9344 11564 11569
+ 10410 6791
+ 10445 6799
= 11572 11565
= 6799 1
* 3588 3582
* 9082 3588
= 11576 1
+ 51 10411
+ 51 11578
+ 51 11579
+ 51 11580
+ 51 11581
+ 51 11582
+ 51 11583
+ 51 11584
+ 51 11585
+ 51 11586
+ 51 11587
+ 51 11588
+ 3582 11589
+ 51 10446
+ 51 11591
+ 51 11592
+ 51 11593
+ 51 11594
+ 51 11595
+ 51 11596
+ 51 11597
+ 51 11598
+ 51 11599
+ 51 11600
+ 51 11601
+ 3588 11602
= 11603 1
+ 3581 11589
+ 51 11605
+ 3587 11602
+ 51 11607
= 11608 308
= 11607 1
+ 3580 11589
+ 51 11611
+ 3586 11602
+ 51 11613
= 11614 308
= 11613 1
+ 308 11589
+ 51 11617
+ 3146 11602
+ 51 11619
= 11620 308
= 11619 1
+ 1 11589
+ 51 11623
+ 5 11602
+ 51 11625
= 11626 308
= 11625 1
+ 1 11588
+ 51 11629
+ 5 11601
+ 51 11631
= 11632 308
= 11631 1
+ 1 11587
+ 51 11635
+ 5 11600
+ 51 11637
= 11638 308
= 11637 1
+ 1 11586
+ 51 11641
+ 5 11599
+ 51 11643
= 11644 308
= 11643 1
+ 1 11585
+ 51 11647
+ 5 11598
+ 51 11649
= 11650 308
= 11649 1
+ 1 11584
+ 51 11653
+ 5 11597
+ 51 11655
= 11656 308
= 11655 1
+ 1 11583
+ 51 11659
+ 5 11596
+ 51 11661
= 11662 308
= 11661 1
+ 1 11582
+ 51 11665
+ 5 11595
+ 51 11667
= 11668 308
= 11667 1
+ 1 11581
+ 51 11671
+ 5 11594
+ 51 11673
= 11674 308
= 11673 1
+ 1 11580
+ 51 11677
+ 5 11593
+ 51 11679
= 11680 308
= 11679 1
+ 1 11579
+ 51 11683
+ 5 11592
+ 51 11685
= 11686 308
= 11685 1
+ 1 11578
+ 51 11689
+ 5 11591
+ 51 11691
= 11692 308
spec 3871 10411 3873
refl 11690
law 11695
subst 11693 11689 10413 11694 11696
spec 3871 11578 3873
subst 11688 11690 10414 11697 11698
refl 11684
law 11700
subst 11687 11683 10414 11699 11701
spec 3871 11579 3873
subst 11682 11684 10415 11702 11703
refl 11678
law 11705
subst 11681 11677 10415 11704 11706
spec 3871 11580 3873
subst 11676 11678 10416 11707 11708
refl 11672
law 11710
subst 11675 11671 10416 11709 11711
spec 3871 11581 3873
subst 11670 11672 10417 11712 11713
refl 11666
law 11715
subst 11669 11665 10417 11714 11716
spec 3871 11582 3873
subst 11664 11666 10418 11717 11718
refl 11660
law 11720
subst 11663 11659 10418 11719 11721
spec 3871 11583 3873
subst 11658 11660 10419 11722 11723
refl 11654
law 11725
subst 11657 11653 10419 11724 11726
spec 3871 11584 3873
subst 11652 11654 10420 11727 11728
refl 11648
law 11730
subst 11651 11647 10420 11729 11731
spec 3871 11585 3873
subst 11646 11648 10421 11732 11733
refl 11642
law 11735
subst 11645 11641 10421 11734 11736
spec 3871 11586 3873
subst 11640 11642 10422 11737 11738
refl 11636
law 11740
subst 11639 11635 10422 11739 11741
spec 3871 11587 3873
subst 11634 11636 10423 11742 11743
refl 11630
law 11745
subst 11633 11629 10423 11744 11746
spec 3871 11588 3873
subst 11628 11630 10424 11747 11748
refl 11624
law 11750
subst 11627 11623 10424 11749 11751
spec 4024 11589 4027
subst 11622 11624 10425 11752 11753
refl 11618
law 11755
subst 11621 11617 10425 11754 11756
spec 4035 11589 4036
subst 11616 11618 10426 11757 11758
refl 11612
law 11760
subst 11615 11611 10426 11759 11761
spec 4044 11589 4045
subst 11610 11612 10427 11762 11763
refl 11606
law 11765
subst 11609 11605 10427 11764 11766
spec 4053 11589 4054
subst 11604 11606 10428 11767 11768
* 3587 3582
+ 5129 11770
* 9081 3588
+ 5131 11772
= 11773 1
+ 3582 11770
+ 3588 11772
= 11776 4051
= 11772 1
+ 51 9752
+ 51 11779
+ 51 11780
+ 51 11781
+ 51 11782
+ 51 11783
+ 51 11784
+ 51 11785
+ 3582 11786
+ 51 9755
+ 51 11788
+ 51 11789
+ 51 11790
+ 51 11791
+ 51 11792
+ 51 11793
+ 51 11794
+ 3588 11795
= 11796 1
+ 3581 11786
+ 51 11798
+ 3587 11795
+ 51 11800
= 11801 308
= 11800 1
+ 3580 11786
+ 51 11804
+ 3586 11795
+ 51 11806
= 11807 308
= 11806 1
+ 308 11786
+ 51 11810
+ 3146 11795
+ 51 11812
= 11813 308
= 11812 1
+ 1 11786
+ 51 11816
+ 5 11795
+ 51 11818
= 11819 308
= 11818 1
+ 1 11785
+ 51 11822
+ 5 11794
+ 51 11824
= 11825 308
= 11824 1
+ 1 11784
+ 51 11828
+ 5 11793
+ 51 11830
= 11831 308
= 11830 1
+ 1 11783
+ 51 11834
+ 5 11792
+ 51 11836
= 11837 308
= 11836 1
+ 1 11782
+ 51 11840
+ 5 11791
+ 51 11842
= 11843 308
= 11842 1
+ 1 11781
+ 51 11846
+ 5 11790
+ 51 11848
= 11849 308
= 11848 1
+ 1 11780
+ 51 11852
+ 5 11789
+ 51 11854
= 11855 308
= 11854 1
+ 1 11779
+ 51 11858
+ 5 11788
+ 51 11860
= 11861 308
spec 3871 9752 3873
refl 11859
law 11864
subst 11862 11858 11578 11863 11865
spec 3871 11779 3873
subst 11857 11859 11579 11866 11867
refl 11853
law 11869
subst 11856 11852 11579 11868 11870
spec 3871 11780 3873
subst 11851 11853 11580 11871 11872
refl 11847
law 11874
subst 11850 11846 11580 11873 11875
spec 3871 11781 3873
subst 11845 11847 11581 11876 11877
refl 11841
law 11879
subst 11844 11840 11581 11878 11880
spec 3871 11782 3873
subst 11839 11841 11582 11881 11882
refl 11835
law 11884
subst 11838 11834 11582 11883 11885
spec 3871 11783 3873
subst 11833 11835 11583 11886 11887
refl 11829
law 11889
subst 11832 11828 11583 11888 11890
spec 3871 11784 3873
subst 11827 11829 11584 11891 11892
refl 11823
law 11894
subst 11826 11822 11584 11893 11895
spec 3871 11785 3873
subst 11821 11823 11585 11896 11897
refl 11817
law 11899
subst 11820 11816 11585 11898 11900
spec 4024 11786 4027
subst 11815 11817 11586 11901 11902
refl 11811
law 11904
subst 11814 11810 11586 11903 11905
spec 4035 11786 4036
subst 11809 11811 11587 11906 11907
refl 11805
law 11909
subst 11808 11804 11587 11908 11910
spec 4044 11786 4045
subst 11803 11805 11588 11911 11912
refl 11799
law 11914
subst 11802 11798 11588 11913 11915
spec 4053 11786 4054
subst 11797 11799 11589 11916 11917
* 3586 3582
+ 5129 11919
* 9080 3588
+ 5131 11921
= 11922 1
+ 3582 11919
+ 3588 11921
= 11925 4051
= 11921 1
+ 51 9751
+ 51 11928
+ 51 11929
+ 51 11930
+ 3582 11931
+ 51 9754
+ 51 11933
+ 51 11934
+ 51 11935
+ 3588 11936
= 11937 1
+ 3581 11931
+ 51 11939
+ 3587 11936
+ 51 11941
= 11942 308
= 11941 1
+ 3580 11931
+ 51 11945
+ 3586 11936
+ 51 11947
= 11948 308
= 11947 1
+ 308 11931
+ 51 11951
+ 3146 11936
+ 51 11953
= 11954 308
= 11953 1
+ 1 11931
+ 51 11957
+ 5 11936
+ 51 11959
= 11960 308
= 11959 1
+ 1 11930
+ 51 11963
+ 5 11935
+ 51 11965
= 11966 308
= 11965 1
+ 1 11929
+ 51 11969
+ 5 11934
+ 51 11971
= 11972 308
= 11971 1
+ 1 11928
+ 51 11975
+ 5 11933
+ 51 11977
= 11978 308
spec 3871 9751 3873
refl 11976
law 11981
subst 11979 11975 11779 11980 11982
spec 3871 11928 3873
subst 11974 11976 11780 11983 11984
refl 11970
law 11986
subst 11973 11969 11780 11985 11987
spec 3871 11929 3873
subst 11968 11970 11781 11988 11989
refl 11964
law 11991
subst 11967 11963 11781 11990 11992
spec 3871 11930 3873
subst 11962 11964 11782 11993 11994
refl 11958
law 11996
subst 11961 11957 11782 11995 11997
spec 4024 11931 4027
subst 11956 11958 11783 11998 11999
refl 11952
law 12001
subst 11955 11951 11783 12000 12002
spec 4035 11931 4036
subst 11950 11952 11784 12003 12004
refl 11946
law 12006
subst 11949 11945 11784 12005 12007
spec 4044 11931 4045
subst 11944 11946 11785 12008 12009
refl 11940
law 12011
subst 11943 11939 11785 12010 12012
spec 4053 11931 4054
subst 11938 11940 11786 12013 12014
* 3146 3582
+ 5129 12016
* 9079 3588
+ 5131 12018
= 12019 1
+ 3582 12016
+ 3588 12018
= 12022 4051
= 12018 1
+ 3582 8699
+ 3588 8701
= 12026 1
+ 3581 8699
+ 51 12028
+ 3587 8701
+ 51 12030
= 12031 308
= 12030 1
+ 3580 8699
+ 51 12034
+ 3586 8701
+ 51 12036
= 12037 308
= 12036 1
+ 308 8699
+ 51 12040
+ 3146 8701
+ 51 12042
= 12043 308
spec 4024 8699 4027
refl 12041
law 12046
subst 12044 12040 11928 12045 12047
spec 4035 8699 4036
subst 12039 12041 11929 12048 12049
refl 12035
law 12051
subst 12038 12034 11929 12050 12052
spec 4044 8699 4045
subst 12033 12035 11930 12053 12054
refl 12029
law 12056
subst 12032 12028 11930 12055 12057
spec 4053 8699 4054
subst 12027 12029 11931 12058 12059
+ 5129 8796
+ 5131 8798
= 12062 1
+ 3582 8796
+ 3588 8798
= 12065 4051
refl 12064
law 12067
subst 12066 8796 8699 8913 12068
= 12062 8917
refl 12061
law 12071
subst 12070 5129 3582 5222 12072
subst 12063 12064 12025 12069 12073
* 9079 1
+ 55 70
= 12075 12076
spec 3150 5 3151
spec 12077 3582 12078
subst 12024 12061 12025 12074 12079
subst 12024 12025 11931 12060 12080
refl 12021
law 12082
subst 12023 12016 11931 12081 12083
+ 1 12018
= 12019 12085
refl 12017
law 12087
subst 12086 5129 3582 5222 12088
subst 12020 12021 11932 12084 12089
* 9080 1
+ 55 12075
= 12091 12092
spec 3150 3146 3151
spec 12093 3582 12094
subst 11927 12017 11932 12090 12095
subst 11927 11932 11786 12015 12096
refl 11924
law 12098
subst 11926 11919 11786 12097 12099
+ 1 11921
= 11922 12101
refl 11920
law 12103
subst 12102 5129 3582 5222 12104
subst 11923 11924 11787 12100 12105
* 9081 1
+ 55 12091
= 12107 12108
spec 3150 3586 3151
spec 12109 3582 12110
subst 11778 11920 11787 12106 12111
subst 11778 11787 11589 11918 12112
refl 11775
law 12114
subst 11777 11770 11589 12113 12115
+ 1 11772
= 11773 12117
refl 11771
law 12119
subst 12118 5129 3582 5222 12120
subst 11774 11775 11590 12116 12121
* 9082 1
+ 55 12107
= 12123 12124
spec 3150 3587 3151
spec 12125 3582 12126
subst 11577 11771 11590 12122 12127
subst 11577 11590 10428 11769 12128
* 3588 6693
* 9082 6776
= 12131 12123
refl 12130
law 12133
subst 12132 6693 3582 9071 12134
= 6799 9075
refl 6791
law 12137
subst 12136 6776 3588 9290 12138
subst 11574 12130 11575 12135 12139
subst 11574 11575 10428 12129 12140
refl 11571
law 12142
subst 11573 6791 10428 12141 12143
+ 1 6799
= 6800 12145
= 6798 1
+ 4786 4773
+ 6864 4786
= 12149 1
+ 4785 4773
+ 51 12151
+ 6863 4786
+ 51 12153
= 12154 308
= 12153 1
+ 4784 4773
+ 51 12157
+ 6862 4786
+ 51 12159
= 12160 308
= 12159 1
+ 4783 4773
+ 51 12163
+ 6861 4786
+ 51 12165
= 12166 308
= 12165 1
+ 4782 4773
+ 51 12169
+ 6860 4786
+ 51 12171
= 12172 308
= 12171 1
+ 4781 4773
+ 51 12175
+ 6859 4786
+ 51 12177
= 12178 308
= 12177 1
+ 4780 4773
+ 51 12181
+ 6858 4786
+ 51 12183
= 12184 308
= 12183 1
+ 4779 4773
+ 51 12187
+ 6857 4786
+ 51 12189
= 12190 308
= 12189 1
+ 3624 4773
+ 51 12193
+ 6856 4786
+ 51 12195
= 12196 308
= 12195 1
+ 51 10289
+ 51 12199
+ 51 12200
+ 51 12201
+ 51 12202
+ 51 12203
+ 51 12204
+ 51 12205
+ 5 12206
+ 51 10291
+ 51 12208
+ 51 12209
+ 51 12210
+ 51 12211
+ 51 12212
+ 51 12213
+ 51 12214
+ 17 12215
= 12216 1
+ 5 12205
+ 51 12218
+ 17 12214
+ 51 12220
= 12221 308
= 12220 1
+ 5 12204
+ 51 12224
+ 17 12213
+ 51 12226
= 12227 308
= 12226 1
+ 5 12203
+ 51 12230
+ 17 12212
+ 51 12232
= 12233 308
= 12232 1
+ 5 12202
+ 51 12236
+ 17 12211
+ 51 12238
= 12239 308
= 12238 1
+ 5 12201
+ 51 12242
+ 17 12210
+ 51 12244
= 12245 308
= 12244 1
+ 5 12200
+ 51 12248
+ 17 12209
+ 51 12250
= 12251 308
= 12250 1
+ 5 12199
+ 51 12254
+ 17 12208
+ 51 12256
= 12257 308
= 12256 1
+ 51 10290
+ 51 10292
= 12261 308
refl 12260
law 12263
subst 12262 10290 10232 10304 12264
spec 9123 10289 9124
subst 12259 12260 10395 12265 12266
refl 12255
law 12268
subst 12258 12254 10395 12267 12269
spec 9123 12199 9124
subst 12253 12255 10396 12270 12271
refl 12249
law 12273
subst 12252 12248 10396 12272 12274
spec 9123 12200 9124
subst 12247 12249 10397 12275 12276
refl 12243
law 12278
subst 12246 12242 10397 12277 12279
spec 9123 12201 9124
subst 12241 12243 10398 12280 12281
refl 12237
law 12283
subst 12240 12236 10398 12282 12284
spec 9123 12202 9124
subst 12235 12237 10399 12285 12286
refl 12231
law 12288
subst 12234 12230 10399 12287 12289
spec 9123 12203 9124
subst 12229 12231 10400 12290 12291
refl 12225
law 12293
subst 12228 12224 10400 12292 12294
spec 9123 12204 9124
subst 12223 12225 10401 12295 12296
refl 12219
law 12298
subst 12222 12218 10401 12297 12299
spec 9123 12205 9124
subst 12217 12219 10402 12300 12301
+ 5 4773
+ 5 12303
+ 17 4786
+ 17 12305
= 12306 25
= 12305 1
+ 5 4772
+ 51 12309
+ 17 4785
+ 51 12311
= 12312 308
= 12311 1
+ 5 4771
+ 51 12315
+ 17 4784
+ 51 12317
= 12318 308
= 12317 1
+ 5 4770
+ 51 12321
+ 17 4783
+ 51 12323
= 12324 308
= 12323 1
+ 5 4769
+ 51 12327
+ 17 4782
+ 51 12329
= 12330 308
= 12329 1
+ 5 4768
+ 51 12333
+ 17 4781
+ 51 12335
= 12336 308
= 12335 1
+ 5 4767
+ 51 12339
+ 17 4780
+ 51 12341
= 12342 308
= 12341 1
+ 5 4766
+ 51 12345
+ 17 4779
+ 51 12347
= 12348 308
= 12347 1
+ 51 10305
+ 51 10307
= 12352 308
refl 12351
law 12354
subst 12353 10305 10289 10319 12355
spec 9123 3532 9124
subst 12350 12351 12199 12356 12357
refl 12346
law 12359
subst 12349 12345 12199 12358 12360
spec 9123 4766 9124
subst 12344 12346 12200 12361 12362
refl 12340
law 12364
subst 12343 12339 12200 12363 12365
spec 9123 4767 9124
subst 12338 12340 12201 12366 12367
refl 12334
law 12369
subst 12337 12333 12201 12368 12370
spec 9123 4768 9124
subst 12332 12334 12202 12371 12372
refl 12328
law 12374
subst 12331 12327 12202 12373 12375
spec 9123 4769 9124
subst 12326 12328 12203 12376 12377
refl 12322
law 12379
subst 12325 12321 12203 12378 12380
spec 9123 4770 9124
subst 12320 12322 12204 12381 12382
refl 12316
law 12384
subst 12319 12315 12204 12383 12385
spec 9123 4771 9124
subst 12314 12316 12205 12386 12387
refl 12310
law 12389
subst 12313 12309 12205 12388 12390
spec 9123 4772 9124
subst 12308 12310 12206 12391 12392
refl 12304
law 12394
subst 12307 12303 12206 12393 12395
spec 8752 4773 8756
subst 12198 12304 12207 12396 12397
subst 12198 12207 10402 12302 12398
refl 12194
law 12400
subst 12197 12193 10402 12399 12401
+ 6857 1
+ 51 8750
= 12403 12404
spec 4025 3624 4026
spec 12405 4773 12406
subst 12192 12194 10403 12402 12407
refl 12188
law 12409
subst 12191 12187 10403 12408 12410
+ 6858 1
+ 51 12403
= 12412 12413
spec 4025 4779 4026
spec 12414 4773 12415
subst 12186 12188 10404 12411 12416
refl 12182
law 12418
subst 12185 12181 10404 12417 12419
+ 6859 1
+ 51 12412
= 12421 12422
spec 4025 4780 4026
spec 12423 4773 12424
subst 12180 12182 10405 12420 12425
refl 12176
law 12427
subst 12179 12175 10405 12426 12428
+ 6860 1
+ 51 12421
= 12430 12431
spec 4025 4781 4026
spec 12432 4773 12433
subst 12174 12176 10406 12429 12434
refl 12170
law 12436
subst 12173 12169 10406 12435 12437
+ 6861 1
+ 51 12430
= 12439 12440
spec 4025 4782 4026
spec 12441 4773 12442
subst 12168 12170 10407 12438 12443
refl 12164
law 12445
subst 12167 12163 10407 12444 12446
+ 6862 1
+ 51 12439
= 12448 12449
spec 4025 4783 4026
spec 12450 4773 12451
subst 12162 12164 10408 12447 12452
refl 12158
law 12454
subst 12161 12157 10408 12453 12455
+ 6863 1
+ 51 12448
= 12457 12458
spec 4025 4784 4026
spec 12459 4773 12460
subst 12156 12158 10409 12456 12461
refl 12152
law 12463
subst 12155 12151 10409 12462 12464
+ 6864 1
+ 51 12457
= 12466 12467
spec 4025 4785 4026
spec 12468 4773 12469
subst 12150 12152 10410 12465 12470
+ 4786 6789
+ 6864 6788
= 12473 12466
= 6788 1
* 3575 3582
= 9078 1
+ 3582 3582
= 9085 1
+ 3581 3582
+ 51 12480
= 9089 308
= 9088 1
+ 3580 3582
+ 51 12484
= 9095 308
= 9094 1
+ 308 3582
+ 51 12488
= 9101 308
= 9100 1
spec 4024 3582 4027
subst 12491 5035 4770 5075 12492
refl 12489
law 12494
subst 12490 12488 4770 12493 12495
spec 4035 3582 4036
subst 12487 12489 4771 12496 12497
refl 12485
law 12499
subst 12486 12484 4771 12498 12500
spec 4044 3582 4045
subst 12483 12485 4772 12501 12502
refl 12481
law 12504
subst 12482 12480 4772 12503 12505
spec 4053 3582 4054
subst 12479 12481 4773 12506 12507
+ 5129 5129
= 9176 1
+ 3582 5129
= 9180 4051
refl 12511
law 12513
subst 12512 5129 3582 5222 12514
= 9176 5226
refl 12509
law 12517
subst 12516 5129 3582 5222 12518
subst 12510 12511 12478 12515 12519
spec 5256 3582 5257
subst 12477 12509 12478 12520 12521
subst 12477 12478 4773 12508 12522
* 3575 6693
= 9262 5254
refl 12524
law 12526
subst 12525 6693 3582 9071 12527
= 6788 9075
refl 6789
law 12530
subst 12529 227 3575 5504 12531
subst 12475 12524 12476 12528 12532
subst 12475 12476 4773 12523 12533
refl 12472
law 12535
subst 12474 6789 4773 12534 12536
+ 1 6788
= 6798 12538
refl 6790
law 12540
subst 12539 6788 4786 9300 12541
subst 12147 12472 12148 12537 12542
subst 12147 12148 10410 12471 12543
refl 6792
law 12545
subst 12146 6790 10410 12544 12546
subst 10394 11571 10429 12144 12547
subst 10394 10429 9344 11570 12548
refl 6793
law 12550
subst 10393 6792 9344 12549 12551
subst 6807 10227 9347 10391 12552
subst 6807 9347 6852 10226 12553
subst 6807 6852 6794 9306 12554
mp 6795 6805 12555
intro 12556
subst 6787 6693 17 419 12557
subst 6775 6776 107 419 12558
mp 6767 419 12559
intro 12560
gen 12561
mp 6696 6759 12562
intro 12563
dne 12564
mp 6714 419 12565
intro 12566
gen 12567
mp 6696 6710 12568
intro 12569
dne 12570
mp 6649 6692 12571
mp 6642 6644 12572
intro 12573
dne 12574
intro 12575
intro 12576
gen 12577
gen 12578
mp 258 6638 12579
intro 12580
= 218 216
imp 12582 89
all 12583
imp 12584 89
spec 176 82 419
+ 220 1
= 12587 216
imp 12588 89
all 12589
imp 12590 89
* 6761 17
s 12592
+ 12593 1
+ 6761 141
+ 12595 215
= 12594 12596
imp 12597 89
all 12598
imp 12599 89
+ 12596 1
= 12601 5
imp 12602 89
all 12603
imp 12604 89
= 12594 5
imp 12606 89
all 12607
imp 12608 89
imp 12605 12609
imp 12600 12610
* 357 122
* 12612 107
s 12613
+ 12614 1
= 12615 17
imp 12616 89
all 12617
imp 12618 89
= 12615 5
imp 12620 89
all 12621
imp 12622 89
imp 103 12623
imp 12619 12624
all 12625
+ 71 59
s 82
spec 120 12628 419
spec 12626 12627 12629
spec 12611 82 12630
mp 224 12631 419
+ 228 1
= 12633 107
imp 12634 89
all 12635
imp 232 89
spec 6754 228 6755
mp 12637 12638 419
= 12601 12592
imp 12640 89
all 12641
imp 12642 89
= 12633 122
imp 12644 89
all 12645
imp 12646 89
= 12633 357
imp 12648 89
all 12649
imp 12650 89
= 3415 5
imp 12652 89
all 12653
imp 12654 89
= 12633 5
imp 12656 89
all 12657
imp 12658 89
imp 12655 12659
imp 12651 12660
= 12633 17
imp 12662 89
all 12663
imp 12664 89
imp 103 12659
imp 12665 12666
all 12667
spec 120 228 419
spec 12668 107 12669
spec 12661 17 12670
= 303 228
imp 12672 89
all 12673
imp 12674 89
imp 12675 89
= 3200 5
imp 12677 89
all 12678
imp 12679 89
imp 12680 89
= 8 357
imp 12682 89
all 12683
imp 12684 89
imp 12681 12685
spec 213 107 419
spec 12686 228 12687
mp 12676 12688 419
mp 12647 12671 12689
mp 127 12690 419
+ 12612 2903
+ 12692 6761
+ 12693 1
= 12694 12613
imp 12695 89
all 12696
imp 12697 89
= 3415 122
imp 12699 89
all 12700
imp 12701 89
= 12633 358
imp 12703 89
all 12704
imp 12705 89
+ 358 1
= 12707 5
imp 12708 89
all 12709
imp 12710 89
imp 12711 12659
imp 12706 12712
spec 12668 122 12669
spec 12713 107 12714
= 3200 228
imp 12716 89
all 12717
imp 12718 89
imp 12719 89
= 3212 5
imp 12721 89
all 12722
imp 12723 89
imp 12724 89
= 8 358
imp 12726 89
all 12727
imp 12728 89
imp 12725 12729
spec 213 122 419
spec 12730 228 12731
mp 12720 12732 419
mp 12651 12715 12733
mp 12702 12734 419
mp 12647 12671 12735
mp 127 12736 419
* 358 357
+ 12738 2923
+ 12739 12612
+ 12740 1
* 12738 122
= 12741 12742
imp 12743 89
all 12744
imp 12745 89
+ 2391 1686
+ 12747 12738
+ 12748 1
* 2391 357
= 12749 12750
imp 12751 89
all 12752
imp 12753 89
+ 228 17
+ 228 122
* 12756 5
* 12756 357
+ 12757 12758
+ 12759 1686
+ 12760 1
* 12757 357
= 12761 12762
imp 12763 89
all 12764
imp 12765 89
+ 228 5
+ 228 107
* 12756 12768
+ 12769 12757
* 12768 5
+ 12770 12771
+ 12772 1
* 12769 5
= 12773 12774
imp 12775 89
all 12776
imp 12777 89
* 12755 12767
* 12755 12633
+ 12779 12780
* 12767 12633
+ 12781 12782
* 228 19
* 227 12627
+ 12784 12785
+ 12786 82
+ 12783 12787
* 12779 12633
= 12788 12789
* 12768 12755
* 12768 12767
+ 12791 12792
+ 12793 12779
+ 12794 1
* 12791 12767
= 12795 12796
imp 12797 89
spec 12798 12787 419
+ 107 17
+ 12800 5
* 228 12801
* 227 220
+ 12802 12803
+ 12804 216
+ 12794 12805
= 12806 1
* 1 6896
+ 17 6902
+ 6896 12809
+ 6896 12810
+ 6896 12811
+ 5 12812
+ 5 12813
+ 5 12814
+ 5 12815
+ 5 12816
+ 5 12817
+ 5 12818
+ 5 12819
+ 5 12820
+ 3155 12821
+ 3155 12822
+ 3155 12823
+ 12808 12824
+ 64 12825
+ 64 12826
+ 64 12827
+ 1 12828
+ 1 12829
+ 1 12830
+ 1 12831
+ 1 12832
+ 1 12833
+ 1 12834
+ 1 12835
+ 1 12836
+ 51 12837
+ 51 12838
+ 51 12839
+ 51 12840
+ 51 12841
+ 51 12842
+ 51 12843
+ 51 12844
+ 51 12845
+ 51 12846
+ 51 12847
+ 51 12848
+ 51 12849
+ 51 12850
+ 51 12851
+ 51 12852
+ 51 12853
+ 51 12854
+ 51 12855
+ 51 12856
+ 51 12857
+ 51 12858
+ 51 12859
+ 51 12860
+ 51 12861
+ 51 12862
+ 51 12863
= 1 12796
= 12796 1
+ 5 9788
+ 51 12867
+ 51 12868
+ 51 12869
+ 51 12870
+ 51 12871
+ 51 12872
+ 51 12873
+ 51 12874
+ 51 12875
* 12876 3581
+ 107 107
+ 107 12878
+ 8786 12879
+ 17 12880
+ 17 12881
+ 17 12882
+ 51 12883
+ 51 12884
+ 51 12885
+ 51 12886
+ 51 12887
+ 51 12888
+ 51 12889
+ 51 12890
+ 51 12891
* 12892 3587
= 12893 1
+ 51 12836
+ 51 12895
+ 51 12896
+ 51 12897
+ 51 12898
+ 51 12899
+ 51 12900
+ 51 12901
+ 51 12902
+ 51 12903
+ 51 12904
+ 51 12905
+ 51 12906
+ 51 12907
+ 51 12908
+ 51 12909
+ 51 12910
+ 51 12911
+ 51 12912
+ 51 12913
+ 51 12914
+ 51 12915
+ 51 12916
+ 51 12917
+ 3581 12918
* 5 8786
+ 107 12879
+ 107 12921
+ 107 12922
+ 107 12923
+ 107 12924
+ 107 12925
+ 8786 12926
+ 8786 12927
+ 8786 12928
+ 17 12929
+ 17 12930
+ 17 12931
+ 17 12932
+ 17 12933
+ 17 12934
+ 17 12935
+ 17 12936
+ 17 12937
+ 2971 12938
+ 2971 12939
+ 2971 12940
+ 12920 12941
+ 6896 12942
+ 6896 12943
+ 6896 12944
+ 5 12945
+ 5 12946
+ 5 12947
+ 5 12948
+ 5 12949
+ 5 12950
+ 5 12951
+ 5 12952
+ 51 12953
+ 51 12954
+ 51 12955
+ 51 12956
+ 51 12957
+ 51 12958
+ 51 12959
+ 51 12960
+ 51 12961
+ 51 12962
+ 51 12963
+ 51 12964
+ 51 12965
+ 51 12966
+ 51 12967
+ 51 12968
+ 51 12969
+ 51 12970
+ 51 12971
+ 51 12972
+ 51 12973
+ 51 12974
+ 51 12975
+ 51 12976
+ 3587 12977
= 12978 1
+ 3580 12918
+ 51 12980
+ 3586 12977
+ 51 12982
= 12983 308
= 12982 1
+ 308 12918
+ 51 12986
+ 3146 12977
+ 51 12988
= 12989 308
= 12988 1
+ 1 12918
+ 51 12992
+ 5 12977
+ 51 12994
= 12995 308
= 12994 1
+ 1 12917
+ 51 12998
+ 5 12976
+ 51 13000
= 13001 308
= 13000 1
+ 1 12916
+ 51 13004
+ 5 12975
+ 51 13006
= 13007 308
= 13006 1
+ 1 12915
+ 51 13010
+ 5 12974
+ 51 13012
= 13013 308
= 13012 1
+ 1 12914
+ 51 13016
+ 5 12973
+ 51 13018
= 13019 308
= 13018 1
+ 1 12913
+ 51 13022
+ 5 12972
+ 51 13024
= 13025 308
= 13024 1
+ 1 12912
+ 51 13028
+ 5 12971
+ 51 13030
= 13031 308
= 13030 1
+ 1 12911
+ 51 13034
+ 5 12970
+ 51 13036
= 13037 308
= 13036 1
+ 1 12910
+ 51 13040
+ 5 12969
+ 51 13042
= 13043 308
= 13042 1
+ 1 12909
+ 51 13046
+ 5 12968
+ 51 13048
= 13049 308
= 13048 1
+ 1 12908
+ 51 13052
+ 5 12967
+ 51 13054
= 13055 308
= 13054 1
+ 1 12907
+ 51 13058
+ 5 12966
+ 51 13060
= 13061 308
= 13060 1
+ 1 12906
+ 51 13064
+ 5 12965
+ 51 13066
= 13067 308
= 13066 1
+ 1 12905
+ 51 13070
+ 5 12964
+ 51 13072
= 13073 308
= 13072 1
+ 1 12904
+ 51 13076
+ 5 12963
+ 51 13078
= 13079 308
= 13078 1
+ 1 12903
+ 51 13082
+ 5 12962
+ 51 13084
= 13085 308
= 13084 1
+ 1 12902
+ 51 13088
+ 5 12961
+ 51 13090
= 13091 308
= 13090 1
+ 1 12901
+ 51 13094
+ 5 12960
+ 51 13096
= 13097 308
= 13096 1
+ 1 12900
+ 51 13100
+ 5 12959
+ 51 13102
= 13103 308
= 13102 1
+ 1 12899
+ 51 13106
+ 5 12958
+ 51 13108
= 13109 308
= 13108 1
+ 1 12898
+ 51 13112
+ 5 12957
+ 51 13114
= 13115 308
= 13114 1
+ 1 12897
+ 51 13118
+ 5 12956
+ 51 13120
= 13121 308
= 13120 1
+ 1 12896
+ 51 13124
+ 5 12955
+ 51 13126
= 13127 308
= 13126 1
+ 1 12895
+ 51 13130
+ 5 12954
+ 51 13132
= 13133 308
spec 3871 12836 3873
refl 13131
law 13136
subst 13134 13130 12838 13135 13137
spec 3871 12895 3873
subst 13129 13131 12839 13138 13139
refl 13125
law 13141
subst 13128 13124 12839 13140 13142
spec 3871 12896 3873
subst 13123 13125 12840 13143 13144
refl 13119
law 13146
subst 13122 13118 12840 13145 13147
spec 3871 12897 3873
subst 13117 13119 12841 13148 13149
refl 13113
law 13151
subst 13116 13112 12841 13150 13152
spec 3871 12898 3873
subst 13111 13113 12842 13153 13154
refl 13107
law 13156
subst 13110 13106 12842 13155 13157
spec 3871 12899 3873
subst 13105 13107 12843 13158 13159
refl 13101
law 13161
subst 13104 13100 12843 13160 13162
spec 3871 12900 3873
subst 13099 13101 12844 13163 13164
refl 13095
law 13166
subst 13098 13094 12844 13165 13167
spec 3871 12901 3873
subst 13093 13095 12845 13168 13169
refl 13089
law 13171
subst 13092 13088 12845 13170 13172
spec 3871 12902 3873
subst 13087 13089 12846 13173 13174
refl 13083
law 13176
subst 13086 13082 12846 13175 13177
spec 3871 12903 3873
subst 13081 13083 12847 13178 13179
refl 13077
law 13181
subst 13080 13076 12847 13180 13182
spec 3871 12904 3873
subst 13075 13077 12848 13183 13184
refl 13071
law 13186
subst 13074 13070 12848 13185 13187
spec 3871 12905 3873
subst 13069 13071 12849 13188 13189
refl 13065
law 13191
subst 13068 13064 12849 13190 13192
spec 3871 12906 3873
subst 13063 13065 12850 13193 13194
refl 13059
law 13196
subst 13062 13058 12850 13195 13197
spec 3871 12907 3873
subst 13057 13059 12851 13198 13199
refl 13053
law 13201
subst 13056 13052 12851 13200 13202
spec 3871 12908 3873
subst 13051 13053 12852 13203 13204
refl 13047
law 13206
subst 13050 13046 12852 13205 13207
spec 3871 12909 3873
subst 13045 13047 12853 13208 13209
refl 13041
law 13211
subst 13044 13040 12853 13210 13212
spec 3871 12910 3873
subst 13039 13041 12854 13213 13214
refl 13035
law 13216
subst 13038 13034 12854 13215 13217
spec 3871 12911 3873
subst 13033 13035 12855 13218 13219
refl 13029
law 13221
subst 13032 13028 12855 13220 13222
spec 3871 12912 3873
subst 13027 13029 12856 13223 13224
refl 13023
law 13226
subst 13026 13022 12856 13225 13227
spec 3871 12913 3873
subst 13021 13023 12857 13228 13229
refl 13017
law 13231
subst 13020 13016 12857 13230 13232
spec 3871 12914 3873
subst 13015 13017 12858 13233 13234
refl 13011
law 13236
subst 13014 13010 12858 13235 13237
spec 3871 12915 3873
subst 13009 13011 12859 13238 13239
refl 13005
law 13241
subst 13008 13004 12859 13240 13242
spec 3871 12916 3873
subst 13003 13005 12860 13243 13244
refl 12999
law 13246
subst 13002 12998 12860 13245 13247
spec 3871 12917 3873
subst 12997 12999 12861 13248 13249
refl 12993
law 13251
subst 12996 12992 12861 13250 13252
spec 4024 12918 4027
subst 12991 12993 12862 13253 13254
refl 12987
law 13256
subst 12990 12986 12862 13255 13257
spec 4035 12918 4036
subst 12985 12987 12863 13258 13259
refl 12981
law 13261
subst 12984 12980 12863 13260 13262
spec 4044 12918 4045
subst 12979 12981 12864 13263 13264
* 12875 3581
+ 5138 13266
* 12891 3587
+ 5140 13268
= 13269 1
+ 3581 13266
+ 3587 13268
= 13272 4042
= 13268 1
+ 51 12835
+ 51 13275
+ 51 13276
+ 51 13277
+ 51 13278
+ 51 13279
+ 51 13280
+ 51 13281
+ 51 13282
+ 51 13283
+ 51 13284
+ 51 13285
+ 51 13286
+ 51 13287
+ 51 13288
+ 51 13289
+ 51 13290
+ 51 13291
+ 51 13292
+ 51 13293
+ 51 13294
+ 3581 13295
+ 51 12952
+ 51 13297
+ 51 13298
+ 51 13299
+ 51 13300
+ 51 13301
+ 51 13302
+ 51 13303
+ 51 13304
+ 51 13305
+ 51 13306
+ 51 13307
+ 51 13308
+ 51 13309
+ 51 13310
+ 51 13311
+ 51 13312
+ 51 13313
+ 51 13314
+ 51 13315
+ 51 13316
+ 3587 13317
= 13318 1
+ 3580 13295
+ 51 13320
+ 3586 13317
+ 51 13322
= 13323 308
= 13322 1
+ 308 13295
+ 51 13326
+ 3146 13317
+ 51 13328
= 13329 308
= 13328 1
+ 1 13295
+ 51 13332
+ 5 13317
+ 51 13334
= 13335 308
= 13334 1
+ 1 13294
+ 51 13338
+ 5 13316
+ 51 13340
= 13341 308
= 13340 1
+ 1 13293
+ 51 13344
+ 5 13315
+ 51 13346
= 13347 308
= 13346 1
+ 1 13292
+ 51 13350
+ 5 13314
+ 51 13352
= 13353 308
= 13352 1
+ 1 13291
+ 51 13356
+ 5 13313
+ 51 13358
= 13359 308
= 13358 1
+ 1 13290
+ 51 13362
+ 5 13312
+ 51 13364
= 13365 308
= 13364 1
+ 1 13289
+ 51 13368
+ 5 13311
+ 51 13370
= 13371 308
= 13370 1
+ 1 13288
+ 51 13374
+ 5 13310
+ 51 13376
= 13377 308
= 13376 1
+ 1 13287
+ 51 13380
+ 5 13309
+ 51 13382
= 13383 308
= 13382 1
+ 1 13286
+ 51 13386
+ 5 13308
+ 51 13388
= 13389 308
= 13388 1
+ 1 13285
+ 51 13392
+ 5 13307
+ 51 13394
= 13395 308
= 13394 1
+ 1 13284
+ 51 13398
+ 5 13306
+ 51 13400
= 13401 308
= 13400 1
+ 1 13283
+ 51 13404
+ 5 13305
+ 51 13406
= 13407 308
= 13406 1
+ 1 13282
+ 51 13410
+ 5 13304
+ 51 13412
= 13413 308
= 13412 1
+ 1 13281
+ 51 13416
+ 5 13303
+ 51 13418
= 13419 308
= 13418 1
+ 1 13280
+ 51 13422
+ 5 13302
+ 51 13424
= 13425 308
= 13424 1
+ 1 13279
+ 51 13428
+ 5 13301
+ 51 13430
= 13431 308
= 13430 1
+ 1 13278
+ 51 13434
+ 5 13300
+ 51 13436
= 13437 308
= 13436 1
+ 1 13277
+ 51 13440
+ 5 13299
+ 51 13442
= 13443 308
= 13442 1
+ 1 13276
+ 51 13446
+ 5 13298
+ 51 13448
= 13449 308
= 13448 1
+ 1 13275
+ 51 13452
+ 5 13297
+ 51 13454
= 13455 308
spec 3871 12835 3873
refl 13453
law 13458
subst 13456 13452 12895 13457 13459
spec 3871 13275 3873
subst 13451 13453 12896 13460 13461
refl 13447
law 13463
subst 13450 13446 12896 13462 13464
spec 3871 13276 3873
subst 13445 13447 12897 13465 13466
refl 13441
law 13468
subst 13444 13440 12897 13467 13469
spec 3871 13277 3873
subst 13439 13441 12898 13470 13471
refl 13435
law 13473
subst 13438 13434 12898 13472 13474
spec 3871 13278 3873
subst 13433 13435 12899 13475 13476
refl 13429
law 13478
subst 13432 13428 12899 13477 13479
spec 3871 13279 3873
subst 13427 13429 12900 13480 13481
refl 13423
law 13483
subst 13426 13422 12900 13482 13484
spec 3871 13280 3873
subst 13421 13423 12901 13485 13486
refl 13417
law 13488
subst 13420 13416 12901 13487 13489
spec 3871 13281 3873
subst 13415 13417 12902 13490 13491
refl 13411
law 13493
subst 13414 13410 12902 13492 13494
spec 3871 13282 3873
subst 13409 13411 12903 13495 13496
refl 13405
law 13498
subst 13408 13404 12903 13497 13499
spec 3871 13283 3873
subst 13403 13405 12904 13500 13501
refl 13399
law 13503
subst 13402 13398 12904 13502 13504
spec 3871 13284 3873
subst 13397 13399 12905 13505 13506
refl 13393
law 13508
subst 13396 13392 12905 13507 13509
spec 3871 13285 3873
subst 13391 13393 12906 13510 13511
refl 13387
law 13513
subst 13390 13386 12906 13512 13514
spec 3871 13286 3873
subst 13385 13387 12907 13515 13516
refl 13381
law 13518
subst 13384 13380 12907 13517 13519
spec 3871 13287 3873
subst 13379 13381 12908 13520 13521
refl 13375
law 13523
subst 13378 13374 12908 13522 13524
spec 3871 13288 3873
subst 13373 13375 12909 13525 13526
refl 13369
law 13528
subst 13372 13368 12909 13527 13529
spec 3871 13289 3873
subst 13367 13369 12910 13530 13531
refl 13363
law 13533
subst 13366 13362 12910 13532 13534
spec 3871 13290 3873
subst 13361 13363 12911 13535 13536
refl 13357
law 13538
subst 13360 13356 12911 13537 13539
spec 3871 13291 3873
subst 13355 13357 12912 13540 13541
refl 13351
law 13543
subst 13354 13350 12912 13542 13544
spec 3871 13292 3873
subst 13349 13351 12913 13545 13546
refl 13345
law 13548
subst 13348 13344 12913 13547 13549
spec 3871 13293 3873
subst 13343 13345 12914 13550 13551
refl 13339
law 13553
subst 13342 13338 12914 13552 13554
spec 3871 13294 3873
subst 13337 13339 12915 13555 13556
refl 13333
law 13558
subst 13336 13332 12915 13557 13559
spec 4024 13295 4027
subst 13331 13333 12916 13560 13561
refl 13327
law 13563
subst 13330 13326 12916 13562 13564
spec 4035 13295 4036
subst 13325 13327 12917 13565 13566
refl 13321
law 13568
subst 13324 13320 12917 13567 13569
spec 4044 13295 4045
subst 13319 13321 12918 13570 13571
* 12874 3581
+ 5138 13573
* 12890 3587
+ 5140 13575
= 13576 1
+ 3581 13573
+ 3587 13575
= 13579 4042
= 13575 1
+ 51 12834
+ 51 13582
+ 51 13583
+ 51 13584
+ 51 13585
+ 51 13586
+ 51 13587
+ 51 13588
+ 51 13589
+ 51 13590
+ 51 13591
+ 51 13592
+ 51 13593
+ 51 13594
+ 51 13595
+ 51 13596
+ 51 13597
+ 51 13598
+ 3581 13599
+ 51 12951
+ 51 13601
+ 51 13602
+ 51 13603
+ 51 13604
+ 51 13605
+ 51 13606
+ 51 13607
+ 51 13608
+ 51 13609
+ 51 13610
+ 51 13611
+ 51 13612
+ 51 13613
+ 51 13614
+ 51 13615
+ 51 13616
+ 51 13617
+ 3587 13618
= 13619 1
+ 3580 13599
+ 51 13621
+ 3586 13618
+ 51 13623
= 13624 308
= 13623 1
+ 308 13599
+ 51 13627
+ 3146 13618
+ 51 13629
= 13630 308
= 13629 1
+ 1 13599
+ 51 13633
+ 5 13618
+ 51 13635
= 13636 308
= 13635 1
+ 1 13598
+ 51 13639
+ 5 13617
+ 51 13641
= 13642 308
= 13641 1
+ 1 13597
+ 51 13645
+ 5 13616
+ 51 13647
= 13648 308
= 13647 1
+ 1 13596
+ 51 13651
+ 5 13615
+ 51 13653
= 13654 308
= 13653 1
+ 1 13595
+ 51 13657
+ 5 13614
+ 51 13659
= 13660 308
= 13659 1
+ 1 13594
+ 51 13663
+ 5 13613
+ 51 13665
= 13666 308
= 13665 1
+ 1 13593
+ 51 13669
+ 5 13612
+ 51 13671
= 13672 308
= 13671 1
+ 1 13592
+ 51 13675
+ 5 13611
+ 51 13677
= 13678 308
= 13677 1
+ 1 13591
+ 51 13681
+ 5 13610
+ 51 13683
= 13684 308
= 13683 1
+ 1 13590
+ 51 13687
+ 5 13609
+ 51 13689
= 13690 308
= 13689 1
+ 1 13589
+ 51 13693
+ 5 13608
+ 51 13695
= 13696 308
= 13695 1
+ 1 13588
+ 51 13699
+ 5 13607
+ 51 13701
= 13702 308
= 13701 1
+ 1 13587
+ 51 13705
+ 5 13606
+ 51 13707
= 13708 308
= 13707 1
+ 1 13586
+ 51 13711
+ 5 13605
+ 51 13713
= 13714 308
= 13713 1
+ 1 13585
+ 51 13717
+ 5 13604
+ 51 13719
= 13720 308
= 13719 1
+ 1 13584
+ 51 13723
+ 5 13603
+ 51 13725
= 13726 308
= 13725 1
+ 1 13583
+ 51 13729
+ 5 13602
+ 51 13731
= 13732 308
= 13731 1
+ 1 13582
+ 51 13735
+ 5 13601
+ 51 13737
= 13738 308
spec 3871 12834 3873
refl 13736
law 13741
subst 13739 13735 13275 13740 13742
spec 3871 13582 3873
subst 13734 13736 13276 13743 13744
refl 13730
law 13746
subst 13733 13729 13276 13745 13747
spec 3871 13583 3873
subst 13728 13730 13277 13748 13749
refl 13724
law 13751
subst 13727 13723 13277 13750 13752
spec 3871 13584 3873
subst 13722 13724 13278 13753 13754
refl 13718
law 13756
subst 13721 13717 13278 13755 13757
spec 3871 13585 3873
subst 13716 13718 13279 13758 13759
refl 13712
law 13761
subst 13715 13711 13279 13760 13762
spec 3871 13586 3873
subst 13710 13712 13280 13763 13764
refl 13706
law 13766
subst 13709 13705 13280 13765 13767
spec 3871 13587 3873
subst 13704 13706 13281 13768 13769
refl 13700
law 13771
subst 13703 13699 13281 13770 13772
spec 3871 13588 3873
subst 13698 13700 13282 13773 13774
refl 13694
law 13776
subst 13697 13693 13282 13775 13777
spec 3871 13589 3873
subst 13692 13694 13283 13778 13779
refl 13688
law 13781
subst 13691 13687 13283 13780 13782
spec 3871 13590 3873
subst 13686 13688 13284 13783 13784
refl 13682
law 13786
subst 13685 13681 13284 13785 13787
spec 3871 13591 3873
subst 13680 13682 13285 13788 13789
refl 13676
law 13791
subst 13679 13675 13285 13790 13792
spec 3871 13592 3873
subst 13674 13676 13286 13793 13794
refl 13670
law 13796
subst 13673 13669 13286 13795 13797
spec 3871 13593 3873
subst 13668 13670 13287 13798 13799
refl 13664
law 13801
subst 13667 13663 13287 13800 13802
spec 3871 13594 3873
subst 13662 13664 13288 13803 13804
refl 13658
law 13806
subst 13661 13657 13288 13805 13807
spec 3871 13595 3873
subst 13656 13658 13289 13808 13809
refl 13652
law 13811
subst 13655 13651 13289 13810 13812
spec 3871 13596 3873
subst 13650 13652 13290 13813 13814
refl 13646
law 13816
subst 13649 13645 13290 13815 13817
spec 3871 13597 3873
subst 13644 13646 13291 13818 13819
refl 13640
law 13821
subst 13643 13639 13291 13820 13822
spec 3871 13598 3873
subst 13638 13640 13292 13823 13824
refl 13634
law 13826
subst 13637 13633 13292 13825 13827
spec 4024 13599 4027
subst 13632 13634 13293 13828 13829
refl 13628
law 13831
subst 13631 13627 13293 13830 13832
spec 4035 13599 4036
subst 13626 13628 13294 13833 13834
refl 13622
law 13836
subst 13625 13621 13294 13835 13837
spec 4044 13599 4045
subst 13620 13622 13295 13838 13839
* 12873 3581
+ 5138 13841
* 12889 3587
+ 5140 13843
= 13844 1
+ 3581 13841
+ 3587 13843
= 13847 4042
= 13843 1
+ 51 12833
+ 51 13850
+ 51 13851
+ 51 13852
+ 51 13853
+ 51 13854
+ 51 13855
+ 51 13856
+ 51 13857
+ 51 13858
+ 51 13859
+ 51 13860
+ 51 13861
+ 51 13862
+ 51 13863
+ 3581 13864
+ 51 12950
+ 51 13866
+ 51 13867
+ 51 13868
+ 51 13869
+ 51 13870
+ 51 13871
+ 51 13872
+ 51 13873
+ 51 13874
+ 51 13875
+ 51 13876
+ 51 13877
+ 51 13878
+ 51 13879
+ 3587 13880
= 13881 1
+ 3580 13864
+ 51 13883
+ 3586 13880
+ 51 13885
= 13886 308
= 13885 1
+ 308 13864
+ 51 13889
+ 3146 13880
+ 51 13891
= 13892 308
= 13891 1
+ 1 13864
+ 51 13895
+ 5 13880
+ 51 13897
= 13898 308
= 13897 1
+ 1 13863
+ 51 13901
+ 5 13879
+ 51 13903
= 13904 308
= 13903 1
+ 1 13862
+ 51 13907
+ 5 13878
+ 51 13909
= 13910 308
= 13909 1
+ 1 13861
+ 51 13913
+ 5 13877
+ 51 13915
= 13916 308
= 13915 1
+ 1 13860
+ 51 13919
+ 5 13876
+ 51 13921
= 13922 308
= 13921 1
+ 1 13859
+ 51 13925
+ 5 13875
+ 51 13927
= 13928 308
= 13927 1
+ 1 13858
+ 51 13931
+ 5 13874
+ 51 13933
= 13934 308
= 13933 1
+ 1 13857
+ 51 13937
+ 5 13873
+ 51 13939
= 13940 308
= 13939 1
+ 1 13856
+ 51 13943
+ 5 13872
+ 51 13945
= 13946 308
= 13945 1
+ 1 13855
+ 51 13949
+ 5 13871
+ 51 13951
= 13952 308
= 13951 1
+ 1 13854
+ 51 13955
+ 5 13870
+ 51 13957
= 13958 308
= 13957 1
+ 1 13853
+ 51 13961
+ 5 13869
+ 51 13963
= 13964 308
= 13963 1
+ 1 13852
+ 51 13967
+ 5 13868
+ 51 13969
= 13970 308
= 13969 1
+ 1 13851
+ 51 13973
+ 5 13867
+ 51 13975
= 13976 308
= 13975 1
+ 1 13850
+ 51 13979
+ 5 13866
+ 51 13981
= 13982 308
spec 3871 12833 3873
refl 13980
law 13985
subst 13983 13979 13582 13984 13986
spec 3871 13850 3873
subst 13978 13980 13583 13987 13988
refl 13974
law 13990
subst 13977 13973 13583 13989 13991
spec 3871 13851 3873
subst 13972 13974 13584 13992 13993
refl 13968
law 13995
subst 13971 13967 13584 13994 13996
spec 3871 13852 3873
subst 13966 13968 13585 13997 13998
refl 13962
law 14000
subst 13965 13961 13585 13999 14001
spec 3871 13853 3873
subst 13960 13962 13586 14002 14003
refl 13956
law 14005
subst 13959 13955 13586 14004 14006
spec 3871 13854 3873
subst 13954 13956 13587 14007 14008
refl 13950
law 14010
subst 13953 13949 13587 14009 14011
spec 3871 13855 3873
subst 13948 13950 13588 14012 14013
refl 13944
law 14015
subst 13947 13943 13588 14014 14016
spec 3871 13856 3873
subst 13942 13944 13589 14017 14018
refl 13938
law 14020
subst 13941 13937 13589 14019 14021
spec 3871 13857 3873
subst 13936 13938 13590 14022 14023
refl 13932
law 14025
subst 13935 13931 13590 14024 14026
spec 3871 13858 3873
subst 13930 13932 13591 14027 14028
refl 13926
law 14030
subst 13929 13925 13591 14029 14031
spec 3871 13859 3873
subst 13924 13926 13592 14032 14033
refl 13920
law 14035
subst 13923 13919 13592 14034 14036
spec 3871 13860 3873
subst 13918 13920 13593 14037 14038
refl 13914
law 14040
subst 13917 13913 13593 14039 14041
spec 3871 13861 3873
subst 13912 13914 13594 14042 14043
refl 13908
law 14045
subst 13911 13907 13594 14044 14046
spec 3871 13862 3873
subst 13906 13908 13595 14047 14048
refl 13902
law 14050
subst 13905 13901 13595 14049 14051
spec 3871 13863 3873
subst 13900 13902 13596 14052 14053
refl 13896
law 14055
subst 13899 13895 13596 14054 14056
spec 4024 13864 4027
subst 13894 13896 13597 14057 14058
refl 13890
law 14060
subst 13893 13889 13597 14059 14061
spec 4035 13864 4036
subst 13888 13890 13598 14062 14063
refl 13884
law 14065
subst 13887 13883 13598 14064 14066
spec 4044 13864 4045
subst 13882 13884 13599 14067 14068
* 12872 3581
+ 5138 14070
* 12888 3587
+ 5140 14072
= 14073 1
+ 3581 14070
+ 3587 14072
= 14076 4042
= 14072 1
+ 51 12832
+ 51 14079
+ 51 14080
+ 51 14081
+ 51 14082
+ 51 14083
+ 51 14084
+ 51 14085
+ 51 14086
+ 51 14087
+ 51 14088
+ 51 14089
+ 3581 14090
+ 51 12949
+ 51 14092
+ 51 14093
+ 51 14094
+ 51 14095
+ 51 14096
+ 51 14097
+ 51 14098
+ 51 14099
+ 51 14100
+ 51 14101
+ 51 14102
+ 3587 14103
= 14104 1
+ 3580 14090
+ 51 14106
+ 3586 14103
+ 51 14108
= 14109 308
= 14108 1
+ 308 14090
+ 51 14112
+ 3146 14103
+ 51 14114
= 14115 308
= 14114 1
+ 1 14090
+ 51 14118
+ 5 14103
+ 51 14120
= 14121 308
= 14120 1
+ 1 14089
+ 51 14124
+ 5 14102
+ 51 14126
= 14127 308
= 14126 1
+ 1 14088
+ 51 14130
+ 5 14101
+ 51 14132
= 14133 308
= 14132 1
+ 1 14087
+ 51 14136
+ 5 14100
+ 51 14138
= 14139 308
= 14138 1
+ 1 14086
+ 51 14142
+ 5 14099
+ 51 14144
= 14145 308
= 14144 1
+ 1 14085
+ 51 14148
+ 5 14098
+ 51 14150
= 14151 308
= 14150 1
+ 1 14084
+ 51 14154
+ 5 14097
+ 51 14156
= 14157 308
= 14156 1
+ 1 14083
+ 51 14160
+ 5 14096
+ 51 14162
= 14163 308
= 14162 1
+ 1 14082
+ 51 14166
+ 5 14095
+ 51 14168
= 14169 308
= 14168 1
+ 1 14081
+ 51 14172
+ 5 14094
+ 51 14174
= 14175 308
= 14174 1
+ 1 14080
+ 51 14178
+ 5 14093
+ 51 14180
= 14181 308
= 14180 1
+ 1 14079
+ 51 14184
+ 5 14092
+ 51 14186
= 14187 308
spec 3871 12832 3873
refl 14185
law 14190
subst 14188 14184 13850 14189 14191
spec 3871 14079 3873
subst 14183 14185 13851 14192 14193
refl 14179
law 14195
subst 14182 14178 13851 14194 14196
spec 3871 14080 3873
subst 14177 14179 13852 14197 14198
refl 14173
law 14200
subst 14176 14172 13852 14199 14201
spec 3871 14081 3873
subst 14171 14173 13853 14202 14203
refl 14167
law 14205
subst 14170 14166 13853 14204 14206
spec 3871 14082 3873
subst 14165 14167 13854 14207 14208
refl 14161
law 14210
subst 14164 14160 13854 14209 14211
spec 3871 14083 3873
subst 14159 14161 13855 14212 14213
refl 14155
law 14215
subst 14158 14154 13855 14214 14216
spec 3871 14084 3873
subst 14153 14155 13856 14217 14218
refl 14149
law 14220
subst 14152 14148 13856 14219 14221
spec 3871 14085 3873
subst 14147 14149 13857 14222 14223
refl 14143
law 14225
subst 14146 14142 13857 14224 14226
spec 3871 14086 3873
subst 14141 14143 13858 14227 14228
refl 14137
law 14230
subst 14140 14136 13858 14229 14231
spec 3871 14087 3873
subst 14135 14137 13859 14232 14233
refl 14131
law 14235
subst 14134 14130 13859 14234 14236
spec 3871 14088 3873
subst 14129 14131 13860 14237 14238
refl 14125
law 14240
subst 14128 14124 13860 14239 14241
spec 3871 14089 3873
subst 14123 14125 13861 14242 14243
refl 14119
law 14245
subst 14122 14118 13861 14244 14246
spec 4024 14090 4027
subst 14117 14119 13862 14247 14248
refl 14113
law 14250
subst 14116 14112 13862 14249 14251
spec 4035 14090 4036
subst 14111 14113 13863 14252 14253
refl 14107
law 14255
subst 14110 14106 13863 14254 14256
spec 4044 14090 4045
subst 14105 14107 13864 14257 14258
* 12871 3581
+ 5138 14260
* 12887 3587
+ 5140 14262
= 14263 1
+ 3581 14260
+ 3587 14262
= 14266 4042
= 14262 1
+ 51 12831
+ 51 14269
+ 51 14270
+ 51 14271
+ 51 14272
+ 51 14273
+ 51 14274
+ 51 14275
+ 51 14276
+ 3581 14277
+ 51 12948
+ 51 14279
+ 51 14280
+ 51 14281
+ 51 14282
+ 51 14283
+ 51 14284
+ 51 14285
+ 51 14286
+ 3587 14287
= 14288 1
+ 3580 14277
+ 51 14290
+ 3586 14287
+ 51 14292
= 14293 308
= 14292 1
+ 308 14277
+ 51 14296
+ 3146 14287
+ 51 14298
= 14299 308
= 14298 1
+ 1 14277
+ 51 14302
+ 5 14287
+ 51 14304
= 14305 308
= 14304 1
+ 1 14276
+ 51 14308
+ 5 14286
+ 51 14310
= 14311 308
= 14310 1
+ 1 14275
+ 51 14314
+ 5 14285
+ 51 14316
= 14317 308
= 14316 1
+ 1 14274
+ 51 14320
+ 5 14284
+ 51 14322
= 14323 308
= 14322 1
+ 1 14273
+ 51 14326
+ 5 14283
+ 51 14328
= 14329 308
= 14328 1
+ 1 14272
+ 51 14332
+ 5 14282
+ 51 14334
= 14335 308
= 14334 1
+ 1 14271
+ 51 14338
+ 5 14281
+ 51 14340
= 14341 308
= 14340 1
+ 1 14270
+ 51 14344
+ 5 14280
+ 51 14346
= 14347 308
= 14346 1
+ 1 14269
+ 51 14350
+ 5 14279
+ 51 14352
= 14353 308
spec 3871 12831 3873
refl 14351
law 14356
subst 14354 14350 14079 14355 14357
spec 3871 14269 3873
subst 14349 14351 14080 14358 14359
refl 14345
law 14361
subst 14348 14344 14080 14360 14362
spec 3871 14270 3873
subst 14343 14345 14081 14363 14364
refl 14339
law 14366
subst 14342 14338 14081 14365 14367
spec 3871 14271 3873
subst 14337 14339 14082 14368 14369
refl 14333
law 14371
subst 14336 14332 14082 14370 14372
spec 3871 14272 3873
subst 14331 14333 14083 14373 14374
refl 14327
law 14376
subst 14330 14326 14083 14375 14377
spec 3871 14273 3873
subst 14325 14327 14084 14378 14379
refl 14321
law 14381
subst 14324 14320 14084 14380 14382
spec 3871 14274 3873
subst 14319 14321 14085 14383 14384
refl 14315
law 14386
subst 14318 14314 14085 14385 14387
spec 3871 14275 3873
subst 14313 14315 14086 14388 14389
refl 14309
law 14391
subst 14312 14308 14086 14390 14392
spec 3871 14276 3873
subst 14307 14309 14087 14393 14394
refl 14303
law 14396
subst 14306 14302 14087 14395 14397
spec 4024 14277 4027
subst 14301 14303 14088 14398 14399
refl 14297
law 14401
subst 14300 14296 14088 14400 14402
spec 4035 14277 4036
subst 14295 14297 14089 14403 14404
refl 14291
law 14406
subst 14294 14290 14089 14405 14407
spec 4044 14277 4045
subst 14289 14291 14090 14408 14409
* 12870 3581
+ 5138 14411
* 12886 3587
+ 5140 14413
= 14414 1
+ 3581 14411
+ 3587 14413
= 14417 4042
= 14413 1
+ 51 12830
+ 51 14420
+ 51 14421
+ 51 14422
+ 51 14423
+ 51 14424
+ 3581 14425
+ 51 12947
+ 51 14427
+ 51 14428
+ 51 14429
+ 51 14430
+ 51 14431
+ 3587 14432
= 14433 1
+ 3580 14425
+ 51 14435
+ 3586 14432
+ 51 14437
= 14438 308
= 14437 1
+ 308 14425
+ 51 14441
+ 3146 14432
+ 51 14443
= 14444 308
= 14443 1
+ 1 14425
+ 51 14447
+ 5 14432
+ 51 14449
= 14450 308
= 14449 1
+ 1 14424
+ 51 14453
+ 5 14431
+ 51 14455
= 14456 308
= 14455 1
+ 1 14423
+ 51 14459
+ 5 14430
+ 51 14461
= 14462 308
= 14461 1
+ 1 14422
+ 51 14465
+ 5 14429
+ 51 14467
= 14468 308
= 14467 1
+ 1 14421
+ 51 14471
+ 5 14428
+ 51 14473
= 14474 308
= 14473 1
+ 1 14420
+ 51 14477
+ 5 14427
+ 51 14479
= 14480 308
spec 3871 12830 3873
refl 14478
law 14483
subst 14481 14477 14269 14482 14484
spec 3871 14420 3873
subst 14476 14478 14270 14485 14486
refl 14472
law 14488
subst 14475 14471 14270 14487 14489
spec 3871 14421 3873
subst 14470 14472 14271 14490 14491
refl 14466
law 14493
subst 14469 14465 14271 14492 14494
spec 3871 14422 3873
subst 14464 14466 14272 14495 14496
refl 14460
law 14498
subst 14463 14459 14272 14497 14499
spec 3871 14423 3873
subst 14458 14460 14273 14500 14501
refl 14454
law 14503
subst 14457 14453 14273 14502 14504
spec 3871 14424 3873
subst 14452 14454 14274 14505 14506
refl 14448
law 14508
subst 14451 14447 14274 14507 14509
spec 4024 14425 4027
subst 14446 14448 14275 14510 14511
refl 14442
law 14513
subst 14445 14441 14275 14512 14514
spec 4035 14425 4036
subst 14440 14442 14276 14515 14516
refl 14436
law 14518
subst 14439 14435 14276 14517 14519
spec 4044 14425 4045
subst 14434 14436 14277 14520 14521
* 12869 3581
+ 5138 14523
* 12885 3587
+ 5140 14525
= 14526 1
+ 3581 14523
+ 3587 14525
= 14529 4042
= 14525 1
+ 51 12829
+ 51 14532
+ 51 14533
+ 3581 14534
+ 51 12946
+ 51 14536
+ 51 14537
+ 3587 14538
= 14539 1
+ 3580 14534
+ 51 14541
+ 3586 14538
+ 51 14543
= 14544 308
= 14543 1
+ 308 14534
+ 51 14547
+ 3146 14538
+ 51 14549
= 14550 308
= 14549 1
+ 1 14534
+ 51 14553
+ 5 14538
+ 51 14555
= 14556 308
= 14555 1
+ 1 14533
+ 51 14559
+ 5 14537
+ 51 14561
= 14562 308
= 14561 1
+ 1 14532
+ 51 14565
+ 5 14536
+ 51 14567
= 14568 308
spec 3871 12829 3873
refl 14566
law 14571
subst 14569 14565 14420 14570 14572
spec 3871 14532 3873
subst 14564 14566 14421 14573 14574
refl 14560
law 14576
subst 14563 14559 14421 14575 14577
spec 3871 14533 3873
subst 14558 14560 14422 14578 14579
refl 14554
law 14581
subst 14557 14553 14422 14580 14582
spec 4024 14534 4027
subst 14552 14554 14423 14583 14584
refl 14548
law 14586
subst 14551 14547 14423 14585 14587
spec 4035 14534 4036
subst 14546 14548 14424 14588 14589
refl 14542
law 14591
subst 14545 14541 14424 14590 14592
spec 4044 14534 4045
subst 14540 14542 14425 14593 14594
* 12868 3581
+ 5138 14596
* 12884 3587
+ 5140 14598
= 14599 1
+ 3581 14596
+ 3587 14598
= 14602 4042
= 14598 1
+ 3581 12828
+ 3587 12945
= 14606 1
+ 3580 12828
+ 51 14608
+ 3586 12945
+ 51 14610
= 14611 308
= 14610 1
+ 308 12828
+ 51 14614
+ 3146 12945
+ 51 14616
= 14617 308
spec 4024 12828 4027
refl 14615
law 14620
subst 14618 14614 14532 14619 14621
spec 4035 12828 4036
subst 14613 14615 14533 14622 14623
refl 14609
law 14625
subst 14612 14608 14533 14624 14626
spec 4044 12828 4045
subst 14607 14609 14534 14627 14628
* 12867 3581
+ 5138 14630
* 12883 3587
+ 5140 14632
= 14633 1
+ 3581 14630
+ 3587 14632
= 14636 4042
= 14632 1
+ 3155 12818
+ 3155 14639
+ 3155 14640
+ 12808 14641
+ 64 14642
+ 64 14643
+ 8805 14644
+ 2971 12935
+ 2971 14646
+ 2971 14647
+ 12920 14648
+ 6896 14649
+ 6896 14650
+ 9786 14651
= 14652 1
+ 3625 14644
+ 64 14654
+ 6897 14651
+ 6896 14656
= 14657 8708
= 14656 1
+ 3155 12820
+ 3155 14660
+ 3155 14661
+ 12808 14662
+ 64 14663
+ 64 14664
+ 5 14665
+ 2971 12937
+ 2971 14667
+ 2971 14668
+ 12920 14669
+ 6896 14670
+ 6896 14671
+ 17 14672
= 14673 1
+ 5 14664
+ 64 14675
+ 17 14671
+ 6896 14677
= 14678 8708
= 14677 1
+ 5 14663
+ 64 14681
+ 17 14670
+ 6896 14683
= 14684 8708
= 14683 1
+ 5 14662
+ 12808 14687
+ 17 14669
+ 12920 14689
+ 12920 1
= 14690 14691
= 14689 1
+ 5 14661
+ 3155 14694
+ 17 14668
+ 2971 14696
+ 2971 1
= 14697 14698
= 14696 1
+ 5 14660
+ 3155 14701
+ 17 14667
+ 2971 14703
= 14704 14698
+ 17 14698
+ 2971 25
= 14706 14707
spec 8719 3155 8720
spec 14708 12820 14709
refl 14702
law 14711
subst 14705 14701 12822 14710 14712
spec 14708 14660 14709
subst 14700 14702 12823 14713 14714
refl 14695
law 14716
subst 14699 14694 12823 14715 14717
spec 14708 14661 14709
subst 14693 14695 12824 14718 14719
refl 14688
law 14721
subst 14692 14687 12824 14720 14722
+ 17 14691
+ 12920 25
= 14724 14725
spec 8719 12808 8720
spec 14726 14662 14727
subst 14686 14688 12825 14723 14728
refl 14682
law 14730
subst 14685 14681 12825 14729 14731
spec 8715 14663 8721
subst 14680 14682 12826 14732 14733
refl 14676
law 14735
subst 14679 14675 12826 14734 14736
spec 8715 14664 8721
subst 14674 14676 12827 14737 14738
+ 3624 14644
+ 5 14740
+ 6856 14651
+ 17 14742
= 14743 25
= 14742 1
+ 3155 12819
+ 3155 14746
+ 3155 14747
+ 12808 14748
+ 64 14749
+ 64 14750
+ 5 14751
+ 2971 12936
+ 2971 14753
+ 2971 14754
+ 12920 14755
+ 6896 14756
+ 6896 14757
+ 17 14758
= 14759 1
+ 5 14750
+ 64 14761
+ 17 14757
+ 6896 14763
= 14764 8708
= 14763 1
+ 5 14749
+ 64 14767
+ 17 14756
+ 6896 14769
= 14770 8708
= 14769 1
+ 5 14748
+ 12808 14773
+ 17 14755
+ 12920 14775
= 14776 14691
= 14775 1
+ 5 14747
+ 3155 14779
+ 17 14754
+ 2971 14781
= 14782 14698
= 14781 1
+ 5 14746
+ 3155 14785
+ 17 14753
+ 2971 14787
= 14788 14698
spec 14708 12819 14709
refl 14786
law 14791
subst 14789 14785 14660 14790 14792
spec 14708 14746 14709
subst 14784 14786 14661 14793 14794
refl 14780
law 14796
subst 14783 14779 14661 14795 14797
spec 14708 14747 14709
subst 14778 14780 14662 14798 14799
refl 14774
law 14801
subst 14777 14773 14662 14800 14802
spec 14726 14748 14727
subst 14772 14774 14663 14803 14804
refl 14768
law 14806
subst 14771 14767 14663 14805 14807
spec 8715 14749 8721
subst 14766 14768 14664 14808 14809
refl 14762
law 14811
subst 14765 14761 14664 14810 14812
spec 8715 14750 8721
subst 14760 14762 14665 14813 14814
+ 5 14644
+ 5 14816
+ 17 14651
+ 17 14818
= 14819 25
= 14818 1
+ 5 14643
+ 64 14822
+ 17 14650
+ 6896 14824
= 14825 8708
= 14824 1
+ 5 14642
+ 64 14828
+ 17 14649
+ 6896 14830
= 14831 8708
= 14830 1
+ 5 14641
+ 12808 14834
+ 17 14648
+ 12920 14836
= 14837 14691
= 14836 1
+ 5 14640
+ 3155 14840
+ 17 14647
+ 2971 14842
= 14843 14698
= 14842 1
+ 5 14639
+ 3155 14846
+ 17 14646
+ 2971 14848
= 14849 14698
spec 14708 12818 14709
refl 14847
law 14852
subst 14850 14846 14746 14851 14853
spec 14708 14639 14709
subst 14845 14847 14747 14854 14855
refl 14841
law 14857
subst 14844 14840 14747 14856 14858
spec 14708 14640 14709
subst 14839 14841 14748 14859 14860
refl 14835
law 14862
subst 14838 14834 14748 14861 14863
spec 14726 14641 14727
subst 14833 14835 14749 14864 14865
refl 14829
law 14867
subst 14832 14828 14749 14866 14868
spec 8715 14642 8721
subst 14827 14829 14750 14869 14870
refl 14823
law 14872
subst 14826 14822 14750 14871 14873
spec 8715 14643 8721
subst 14821 14823 14751 14874 14875
refl 14817
law 14877
subst 14820 14816 14751 14876 14878
spec 8752 14644 8756
subst 14745 14817 14752 14879 14880
subst 14745 14752 14665 14815 14881
refl 14741
law 14883
subst 14744 14740 14665 14882 14884
spec 8765 14644 8766
subst 14659 14741 14666 14885 14886
subst 14659 14666 12827 14739 14887
refl 14655
law 14889
subst 14658 14654 12827 14888 14890
+ 9786 1
+ 6896 8763
= 14892 14893
spec 8791 3625 8792
spec 14894 14644 14895
subst 14653 14655 12828 14891 14896
* 9788 3581
+ 8809 14898
* 12882 3587
+ 8812 14900
= 14901 1
+ 8805 14898
+ 9786 14900
= 14904 14892
= 14900 1
+ 3155 12815
+ 3155 14907
+ 3155 14908
+ 12808 14909
+ 64 14910
+ 8805 14911
+ 2971 12932
+ 2971 14913
+ 2971 14914
+ 12920 14915
+ 6896 14916
+ 9786 14917
= 14918 1
+ 3625 14911
+ 64 14920
+ 6897 14917
+ 6896 14922
= 14923 8708
= 14922 1
+ 3155 12817
+ 3155 14926
+ 3155 14927
+ 12808 14928
+ 64 14929
+ 5 14930
+ 2971 12934
+ 2971 14932
+ 2971 14933
+ 12920 14934
+ 6896 14935
+ 17 14936
= 14937 1
+ 5 14929
+ 64 14939
+ 17 14935
+ 6896 14941
= 14942 8708
= 14941 1
+ 5 14928
+ 12808 14945
+ 17 14934
+ 12920 14947
= 14948 14691
= 14947 1
+ 5 14927
+ 3155 14951
+ 17 14933
+ 2971 14953
= 14954 14698
= 14953 1
+ 5 14926
+ 3155 14957
+ 17 14932
+ 2971 14959
= 14960 14698
spec 14708 12817 14709
refl 14958
law 14963
subst 14961 14957 14639 14962 14964
spec 14708 14926 14709
subst 14956 14958 14640 14965 14966
refl 14952
law 14968
subst 14955 14951 14640 14967 14969
spec 14708 14927 14709
subst 14950 14952 14641 14970 14971
refl 14946
law 14973
subst 14949 14945 14641 14972 14974
spec 14726 14928 14727
subst 14944 14946 14642 14975 14976
refl 14940
law 14978
subst 14943 14939 14642 14977 14979
spec 8715 14929 8721
subst 14938 14940 14643 14980 14981
+ 3624 14911
+ 5 14983
+ 6856 14917
+ 17 14985
= 14986 25
= 14985 1
+ 3155 12816
+ 3155 14989
+ 3155 14990
+ 12808 14991
+ 64 14992
+ 5 14993
+ 2971 12933
+ 2971 14995
+ 2971 14996
+ 12920 14997
+ 6896 14998
+ 17 14999
= 15000 1
+ 5 14992
+ 64 15002
+ 17 14998
+ 6896 15004
= 15005 8708
= 15004 1
+ 5 14991
+ 12808 15008
+ 17 14997
+ 12920 15010
= 15011 14691
= 15010 1
+ 5 14990
+ 3155 15014
+ 17 14996
+ 2971 15016
= 15017 14698
= 15016 1
+ 5 14989
+ 3155 15020
+ 17 14995
+ 2971 15022
= 15023 14698
spec 14708 12816 14709
refl 15021
law 15026
subst 15024 15020 14926 15025 15027
spec 14708 14989 14709
subst 15019 15021 14927 15028 15029
refl 15015
law 15031
subst 15018 15014 14927 15030 15032
spec 14708 14990 14709
subst 15013 15015 14928 15033 15034
refl 15009
law 15036
subst 15012 15008 14928 15035 15037
spec 14726 14991 14727
subst 15007 15009 14929 15038 15039
refl 15003
law 15041
subst 15006 15002 14929 15040 15042
spec 8715 14992 8721
subst 15001 15003 14930 15043 15044
+ 5 14911
+ 5 15046
+ 17 14917
+ 17 15048
= 15049 25
= 15048 1
+ 5 14910
+ 64 15052
+ 17 14916
+ 6896 15054
= 15055 8708
= 15054 1
+ 5 14909
+ 12808 15058
+ 17 14915
+ 12920 15060
= 15061 14691
= 15060 1
+ 5 14908
+ 3155 15064
+ 17 14914
+ 2971 15066
= 15067 14698
= 15066 1
+ 5 14907
+ 3155 15070
+ 17 14913
+ 2971 15072
= 15073 14698
spec 14708 12815 14709
refl 15071
law 15076
subst 15074 15070 14989 15075 15077
spec 14708 14907 14709
subst 15069 15071 14990 15078 15079
refl 15065
law 15081
subst 15068 15064 14990 15080 15082
spec 14708 14908 14709
subst 15063 15065 14991 15083 15084
refl 15059
law 15086
subst 15062 15058 14991 15085 15087
spec 14726 14909 14727
subst 15057 15059 14992 15088 15089
refl 15053
law 15091
subst 15056 15052 14992 15090 15092
spec 8715 14910 8721
subst 15051 15053 14993 15093 15094
refl 15047
law 15096
subst 15050 15046 14993 15095 15097
spec 8752 14911 8756
subst 14988 15047 14994 15098 15099
subst 14988 14994 14930 15045 15100
refl 14984
law 15102
subst 14987 14983 14930 15101 15103
spec 8765 14911 8766
subst 14925 14984 14931 15104 15105
subst 14925 14931 14643 14982 15106
refl 14921
law 15108
subst 14924 14920 14643 15107 15109
spec 14894 14911 14895
subst 14919 14921 14644 15110 15111
* 9787 3581
+ 8809 15113
* 12881 3587
+ 8812 15115
= 15116 1
+ 8805 15113
+ 9786 15115
= 15119 14892
= 15115 1
+ 3155 12812
+ 3155 15122
+ 3155 15123
+ 12808 15124
+ 8805 15125
+ 2971 12929
+ 2971 15127
+ 2971 15128
+ 12920 15129
+ 9786 15130
= 15131 1
+ 3625 15125
+ 64 15133
+ 6897 15130
+ 6896 15135
= 15136 8708
= 15135 1
+ 3155 12814
+ 3155 15139
+ 3155 15140
+ 12808 15141
+ 5 15142
+ 2971 12931
+ 2971 15144
+ 2971 15145
+ 12920 15146
+ 17 15147
= 15148 1
+ 5 15141
+ 12808 15150
+ 17 15146
+ 12920 15152
= 15153 14691
= 15152 1
+ 5 15140
+ 3155 15156
+ 17 15145
+ 2971 15158
= 15159 14698
= 15158 1
+ 5 15139
+ 3155 15162
+ 17 15144
+ 2971 15164
= 15165 14698
spec 14708 12814 14709
refl 15163
law 15168
subst 15166 15162 14907 15167 15169
spec 14708 15139 14709
subst 15161 15163 14908 15170 15171
refl 15157
law 15173
subst 15160 15156 14908 15172 15174
spec 14708 15140 14709
subst 15155 15157 14909 15175 15176
refl 15151
law 15178
subst 15154 15150 14909 15177 15179
spec 14726 15141 14727
subst 15149 15151 14910 15180 15181
+ 3624 15125
+ 5 15183
+ 6856 15130
+ 17 15185
= 15186 25
= 15185 1
+ 3155 12813
+ 3155 15189
+ 3155 15190
+ 12808 15191
+ 5 15192
+ 2971 12930
+ 2971 15194
+ 2971 15195
+ 12920 15196
+ 17 15197
= 15198 1
+ 5 15191
+ 12808 15200
+ 17 15196
+ 12920 15202
= 15203 14691
= 15202 1
+ 5 15190
+ 3155 15206
+ 17 15195
+ 2971 15208
= 15209 14698
= 15208 1
+ 5 15189
+ 3155 15212
+ 17 15194
+ 2971 15214
= 15215 14698
spec 14708 12813 14709
refl 15213
law 15218
subst 15216 15212 15139 15217 15219
spec 14708 15189 14709
subst 15211 15213 15140 15220 15221
refl 15207
law 15223
subst 15210 15206 15140 15222 15224
spec 14708 15190 14709
subst 15205 15207 15141 15225 15226
refl 15201
law 15228
subst 15204 15200 15141 15227 15229
spec 14726 15191 14727
subst 15199 15201 15142 15230 15231
+ 5 15125
+ 5 15233
+ 17 15130
+ 17 15235
= 15236 25
= 15235 1
+ 5 15124
+ 12808 15239
+ 17 15129
+ 12920 15241
= 15242 14691
= 15241 1
+ 5 15123
+ 3155 15245
+ 17 15128
+ 2971 15247
= 15248 14698
= 15247 1
+ 5 15122
+ 3155 15251
+ 17 15127
+ 2971 15253
= 15254 14698
spec 14708 12812 14709
refl 15252
law 15257
subst 15255 15251 15189 15256 15258
spec 14708 15122 14709
subst 15250 15252 15190 15259 15260
refl 15246
law 15262
subst 15249 15245 15190 15261 15263
spec 14708 15123 14709
subst 15244 15246 15191 15264 15265
refl 15240
law 15267
subst 15243 15239 15191 15266 15268
spec 14726 15124 14727
subst 15238 15240 15192 15269 15270
refl 15234
law 15272
subst 15237 15233 15192 15271 15273
spec 8752 15125 8756
subst 15188 15234 15193 15274 15275
subst 15188 15193 15142 15232 15276
refl 15184
law 15278
subst 15187 15183 15142 15277 15279
spec 8765 15125 8766
subst 15138 15184 15143 15280 15281
subst 15138 15143 14910 15182 15282
refl 15134
law 15284
subst 15137 15133 14910 15283 15285
spec 14894 15125 14895
subst 15132 15134 14911 15286 15287
* 9786 3581
+ 8809 15289
* 12880 3587
+ 8812 15291
= 15292 1
+ 8805 15289
+ 9786 15291
= 15295 14892
= 15291 1
+ 6896 6896
+ 6896 15298
+ 12808 15299
+ 3155 12809
+ 3155 15301
+ 3155 15302
+ 15300 15303
+ 8786 8786
+ 8786 15305
+ 12920 15306
+ 2971 12926
+ 2971 15308
+ 2971 15309
+ 15307 15310
= 15311 1
+ 15299 15303
+ 12808 15313
+ 15306 15310
+ 12920 15315
= 15316 14691
= 15315 1
+ 3155 12811
+ 3155 15319
+ 3155 15320
+ 6896 15321
+ 2971 12928
+ 2971 15323
+ 2971 15324
+ 8786 15325
= 15326 1
+ 6896 15320
+ 3155 15328
+ 8786 15324
+ 2971 15330
= 15331 14698
= 15330 1
+ 6896 15319
+ 3155 15334
+ 8786 15323
+ 2971 15336
= 15337 14698
+ 8786 14698
+ 2971 9635
= 15339 15340
* 107 122
+ 15342 8
+ 15342 1
+ 5 15344
= 15343 15345
all 15346
spec 34 6896 419
spec 15347 3155 15348
spec 15341 12811 15349
refl 15335
law 15351
subst 15338 15334 15122 15350 15352
spec 15341 15319 15349
subst 15333 15335 15123 15353 15354
refl 15329
law 15356
subst 15332 15328 15123 15355 15357
spec 15341 15320 15349
subst 15327 15329 15124 15358 15359
+ 15298 15303
+ 6896 15361
+ 15305 15310
+ 8786 15363
= 15364 9635
= 15363 1
+ 3155 12810
+ 3155 15367
+ 3155 15368
+ 6896 15369
+ 2971 12927
+ 2971 15371
+ 2971 15372
+ 8786 15373
= 15374 1
+ 6896 15368
+ 3155 15376
+ 8786 15372
+ 2971 15378
= 15379 14698
= 15378 1
+ 6896 15367
+ 3155 15382
+ 8786 15371
+ 2971 15384
= 15385 14698
spec 15341 12810 15349
refl 15383
law 15388
subst 15386 15382 15319 15387 15389
spec 15341 15367 15349
subst 15381 15383 15320 15390 15391
refl 15377
law 15393
subst 15380 15376 15320 15392 15394
spec 15341 15368 15349
subst 15375 15377 15321 15395 15396
+ 6896 15303
+ 6896 15398
+ 8786 15310
+ 8786 15400
= 15401 9635
= 15400 1
+ 6896 15302
+ 3155 15404
+ 8786 15309
+ 2971 15406
= 15407 14698
= 15406 1
+ 6896 15301
+ 3155 15410
+ 8786 15308
+ 2971 15412
= 15413 14698
spec 15341 12809 15349
refl 15411
law 15416
subst 15414 15410 15367 15415 15417
spec 15341 15301 15349
subst 15409 15411 15368 15418 15419
refl 15405
law 15421
subst 15408 15404 15368 15420 15422
spec 15341 15302 15349
subst 15403 15405 15369 15423 15424
refl 15399
law 15426
subst 15402 15398 15369 15425 15427
+ 15305 1
+ 8786 9635
= 15429 15430
+ 15342 5
+ 15432 1
= 15433 15343
all 15434
spec 23 6896 419
spec 15435 6896 15436
spec 15431 15303 15437
subst 15366 15399 15370 15428 15438
subst 15366 15370 15321 15397 15439
refl 15362
law 15441
subst 15365 15361 15321 15440 15442
+ 15306 1
+ 8786 15429
= 15444 15445
spec 15435 15298 15436
spec 15446 15303 15447
subst 15318 15362 15322 15443 15448
subst 15318 15322 15124 15360 15449
refl 15314
law 15451
subst 15317 15313 15124 15450 15452
+ 15307 1
+ 12920 15444
= 15454 15455
* 17 15342
+ 15457 5
+ 15458 1
+ 15457 8
= 15459 15460
all 15461
spec 23 12808 419
spec 15462 15299 15463
spec 15456 15303 15464
subst 15312 15314 15125 15453 15465
* 6896 3581
* 6897 3581
+ 15467 15468
* 8786 3587
* 12879 3587
+ 15470 15471
= 15472 1
+ 15300 15468
+ 15307 15471
= 15475 15454
= 15471 1
+ 3155 6897
+ 3155 6900
+ 3155 15479
+ 15478 15480
+ 2971 12879
+ 2971 12923
+ 2971 15483
+ 15482 15484
= 15485 1
+ 6897 15480
+ 3155 15487
+ 12879 15484
+ 2971 15489
= 15490 14698
= 15489 1
+ 3155 6902
+ 3155 15493
+ 17 15494
+ 2971 12925
+ 2971 15496
+ 107 15497
= 15498 1
+ 17 15493
+ 3155 15500
+ 107 15496
+ 2971 15502
= 15503 14698
+ 107 14698
+ 2971 108
= 15505 15506
+ 122 8
+ 5 123
= 15508 15509
all 15510
spec 34 17 419
spec 15511 3155 15512
spec 15507 6902 15513
refl 15501
law 15515
subst 15504 15500 15301 15514 15516
spec 15507 15493 15513
subst 15499 15501 15302 15517 15518
+ 6856 15480
+ 17 15520
+ 12878 15484
+ 107 15522
= 15523 108
= 15522 1
+ 3155 6901
+ 3155 15526
+ 17 15527
+ 2971 12924
+ 2971 15529
+ 107 15530
= 15531 1
+ 17 15526
+ 3155 15533
+ 107 15529
+ 2971 15535
= 15536 14698
spec 15507 6901 15513
refl 15534
law 15539
subst 15537 15533 15493 15538 15540
spec 15507 15526 15513
subst 15532 15534 15494 15541 15542
+ 17 15480
+ 17 15544
+ 107 15484
+ 107 15546
= 15547 108
= 15546 1
+ 17 15479
+ 3155 15550
+ 107 15483
+ 2971 15552
= 15553 14698
spec 15507 6900 15513
refl 15551
law 15556
subst 15554 15550 15526 15555 15557
spec 15507 15479 15513
subst 15549 15551 15527 15558 15559
refl 15545
law 15561
subst 15548 15544 15527 15560 15562
+ 12878 1
+ 107 108
= 15564 15565
+ 122 5
+ 15567 1
= 15568 15508
all 15569
spec 23 17 419
spec 15570 17 15571
spec 15566 15480 15572
subst 15525 15545 15528 15563 15573
subst 15525 15528 15494 15543 15574
refl 15521
law 15576
subst 15524 15520 15494 15575 15577
+ 12879 1
+ 107 15564
= 15579 15580
spec 15570 6856 15571
spec 15581 15480 15582
subst 15492 15521 15495 15578 15583
subst 15492 15495 15302 15519 15584
refl 15488
law 15586
subst 15491 15487 15302 15585 15587
+ 15482 1
+ 2971 15579
= 15589 15590
+ 2976 5
+ 15592 1
+ 2976 8
= 15593 15594
all 15595
spec 23 3155 419
spec 15596 6897 15597
spec 15591 15480 15598
subst 15486 15488 15303 15588 15599
* 17 3581
* 6856 3581
+ 15601 15602
* 107 3587
* 12878 3587
+ 15604 15605
= 15606 1
+ 15478 15602
+ 15482 15605
= 15609 15589
= 15605 1
+ 15478 15478
+ 15482 15482
= 15613 1
+ 6897 15478
+ 3155 15615
+ 12879 15482
+ 2971 15617
= 15618 14698
= 15617 1
+ 3155 6899
+ 17 15621
spec 15507 6899 15513
+ 6856 15478
+ 17 15624
+ 12878 15482
+ 107 15626
= 15627 108
= 15626 1
+ 3155 6898
+ 17 15630
spec 15507 6898 15513
+ 17 15478
+ 17 15633
+ 107 15482
+ 107 15635
= 15636 108
spec 15507 6897 15513
refl 15634
law 15639
subst 15637 15633 15630 15638 15640
spec 15566 15478 15572
subst 15629 15634 15631 15641 15642
subst 15629 15631 15621 15632 15643
refl 15625
law 15645
subst 15628 15624 15621 15644 15646
spec 15581 15478 15582
subst 15620 15625 15622 15647 15648
subst 15620 15622 15479 15623 15649
refl 15616
law 15651
subst 15619 15615 15479 15650 15652
spec 15591 15478 15598
subst 15614 15616 15480 15653 15654
+ 15601 15601
+ 15604 15604
= 15657 1
+ 15478 15601
+ 15482 15604
= 15660 15589
= 15604 1
+ 3155 6856
+ 17 15663
spec 15507 6856 15513
* 17 3580
+ 8811 15666
* 107 51
* 107 3586
+ 15668 15669
= 15670 1
+ 17 15666
+ 107 15669
= 15673 108
= 15669 1
+ 3155 17
+ 17 15676
spec 15507 17 15513
+ 8811 8866
* 107 3146
+ 15668 15680
= 15681 1
+ 17 8866
+ 107 15680
= 15684 108
= 15680 1
+ 17 3155
+ 1 107
= 108 15688
spec 15 17 419
spec 15689 3155 15690
+ 15668 143
= 15692 1
+ 17 70
+ 107 143
= 15695 108
= 744 787
spec 66 17 419
spec 15697 1 15698
refl 15694
law 15700
subst 15696 70 3155 15699 15701
+ 1 143
= 15692 15703
spec 53 17 419
refl 8867
law 15706
subst 15704 8811 17 15705 15707
subst 15693 15694 15687 15702 15708
* 107 308
+ 15668 744
= 15710 15711
* 122 8
+ 719 857
= 15713 15714
all 15715
spec 74 17 419
spec 15716 51 15717
spec 15712 1 15718
subst 15686 8867 15687 15709 15719
subst 15686 15687 15676 15691 15720
refl 15683
law 15722
subst 15685 8866 15676 15721 15723
+ 1 15680
= 15681 15725
refl 15679
law 15727
subst 15726 8811 17 15705 15728
subst 15682 15683 15677 15724 15729
spec 15712 308 15718
subst 15675 15679 15677 15730 15731
subst 15675 15677 15663 15678 15732
refl 15672
law 15734
subst 15674 15666 15663 15733 15735
+ 1 15669
= 15670 15737
refl 15667
law 15739
subst 15738 8811 17 15705 15740
subst 15671 15672 15664 15736 15741
spec 15712 3580 15718
subst 15662 15667 15664 15742 15743
subst 15662 15664 15478 15665 15744
refl 15659
law 15746
subst 15661 15601 15478 15745 15747
+ 1 15604
= 15657 15749
refl 15656
law 15751
subst 15750 15601 15478 15745 15752
subst 15658 15659 15612 15748 15753
* 12878 1
+ 744 744
= 15755 15756
* 15567 1
+ 857 59
= 15758 15759
all 15760
spec 80 17 419
spec 15761 17 15762
spec 15757 3581 15763
subst 15611 15656 15612 15754 15764
subst 15611 15612 15480 15655 15765
refl 15608
law 15767
subst 15610 15602 15480 15766 15768
+ 1 15605
= 15606 15770
refl 15603
law 15772
subst 15771 15601 15478 15745 15773
subst 15607 15608 15481 15769 15774
* 12879 1
+ 744 15755
= 15776 15777
spec 15761 6856 15762
spec 15778 3581 15779
subst 15477 15603 15481 15775 15780
subst 15477 15481 15303 15600 15781
refl 15474
law 15783
subst 15476 15468 15303 15782 15784
+ 1 15471
= 15472 15786
= 15470 1
+ 12808 15298
+ 6896 15789
+ 8786 14691
+ 12920 9635
= 15791 15792
spec 15347 12808 15348
spec 15793 15298 15794
* 6896 51
* 6896 3580
+ 15796 15797
* 8786 51
* 8786 3586
+ 15799 15800
= 15801 1
+ 6896 15797
+ 8786 15800
= 15804 9635
= 15800 1
+ 12808 6896
+ 6896 15807
spec 15793 6896 15794
* 6896 308
+ 15796 15810
* 8786 3146
+ 15799 15812
= 15813 1
+ 6896 15810
+ 8786 15812
= 15816 9635
= 15812 1
+ 6896 12808
+ 1 8786
= 9635 15820
spec 15 6896 419
spec 15821 12808 15822
* 6896 1
+ 15796 15824
* 8786 5
+ 15799 15826
= 15827 1
+ 6896 15824
+ 8786 15826
= 15830 9635
= 15826 1
* 5 3155
* 17 2971
= 15834 1
* 64 17
* 5 70
= 15824 15837
spec 85 5 873
spec 15838 17 15839
* 59 17
* 69 107
= 15842 787
refl 15841
law 15844
subst 15843 59 64 8855 15845
= 1 15842
spec 2267 1 2268
spec 84 17 15848
subst 15847 15841 15833 15849 15845
subst 15835 15841 15836 15846 15850
subst 15835 15836 12808 15840 15851
* 17 143
= 15853 70
refl 15837
law 15855
subst 15854 70 3155 15699 15856
* 8786 1
* 17 744
= 15858 15859
spec 2267 17 2268
spec 15860 1 15861
subst 15832 15837 15833 15857 15862
subst 15832 15833 12808 15852 15863
refl 15829
law 15865
subst 15831 15824 12808 15864 15866
+ 1 15826
= 15827 15868
spec 53 6896 419
refl 15825
law 15871
subst 15869 15796 6896 15870 15872
subst 15828 15829 15819 15867 15873
* 8786 308
+ 15799 15858
= 15875 15876
* 15342 8
* 15342 5
* 15342 1
+ 15879 15880
= 15878 15881
all 15882
spec 74 6896 419
spec 15883 51 15884
spec 15877 1 15885
subst 15818 15825 15819 15874 15886
subst 15818 15819 15807 15823 15887
refl 15815
law 15889
subst 15817 15810 15807 15888 15890
+ 1 15812
= 15813 15892
refl 15811
law 15894
subst 15893 15796 6896 15870 15895
subst 15814 15815 15808 15891 15896
spec 15877 308 15885
subst 15806 15811 15808 15897 15898
subst 15806 15808 15789 15809 15899
refl 15803
law 15901
subst 15805 15797 15789 15900 15902
+ 1 15800
= 15801 15904
refl 15798
law 15906
subst 15905 15796 6896 15870 15907
subst 15802 15803 15790 15903 15908
spec 15877 3580 15885
subst 15788 15798 15790 15909 15910
subst 15788 15790 15300 15795 15911
refl 15469
law 15913
subst 15787 15467 15300 15912 15914
subst 15473 15474 15304 15785 15915
* 12880 1
+ 15858 15776
= 15917 15918
* 15432 1
+ 15880 59
= 15920 15921
all 15922
spec 80 6896 419
spec 15923 6897 15924
spec 15919 3581 15925
subst 15297 15469 15304 15916 15926
subst 15297 15304 15125 15466 15927
refl 15294
law 15929
subst 15296 15289 15125 15928 15930
+ 1 15291
= 15292 15932
refl 15290
law 15934
subst 15933 8809 8805 8901 15935
subst 15293 15294 15126 15931 15936
* 12881 1
+ 70 15917
= 15938 15939
spec 8929 9786 8930
spec 15940 3581 15941
subst 15121 15290 15126 15937 15942
subst 15121 15126 14911 15288 15943
refl 15118
law 15945
subst 15120 15113 14911 15944 15946
+ 1 15115
= 15116 15948
refl 15114
law 15950
subst 15949 8809 8805 8901 15951
subst 15117 15118 14912 15947 15952
* 12882 1
+ 70 15938
= 15954 15955
spec 8929 9787 8930
spec 15956 3581 15957
subst 14906 15114 14912 15953 15958
subst 14906 14912 14644 15112 15959
refl 14903
law 15961
subst 14905 14898 14644 15960 15962
+ 1 14900
= 14901 15964
refl 14899
law 15966
subst 15965 8809 8805 8901 15967
subst 14902 14903 14645 15963 15968
* 12883 1
+ 70 15954
= 15970 15971
spec 8929 9788 8930
spec 15972 3581 15973
subst 14638 14899 14645 15969 15974
subst 14638 14645 12828 14897 15975
refl 14635
law 15977
subst 14637 14630 12828 15976 15978
+ 1 14632
= 14633 15980
refl 14631
law 15982
subst 15981 5138 3581 5211 15983
subst 14634 14635 14605 15979 15984
* 12884 1
+ 55 15970
= 15986 15987
spec 3150 12867 3151
spec 15988 3581 15989
subst 14604 14631 14605 15985 15990
subst 14604 14605 14534 14629 15991
refl 14601
law 15993
subst 14603 14596 14534 15992 15994
+ 1 14598
= 14599 15996
refl 14597
law 15998
subst 15997 5138 3581 5211 15999
subst 14600 14601 14535 15995 16000
* 12885 1
+ 55 15986
= 16002 16003
spec 3150 12868 3151
spec 16004 3581 16005
subst 14531 14597 14535 16001 16006
subst 14531 14535 14425 14595 16007
refl 14528
law 16009
subst 14530 14523 14425 16008 16010
+ 1 14525
= 14526 16012
refl 14524
law 16014
subst 16013 5138 3581 5211 16015
subst 14527 14528 14426 16011 16016
* 12886 1
+ 55 16002
= 16018 16019
spec 3150 12869 3151
spec 16020 3581 16021
subst 14419 14524 14426 16017 16022
subst 14419 14426 14277 14522 16023
refl 14416
law 16025
subst 14418 14411 14277 16024 16026
+ 1 14413
= 14414 16028
refl 14412
law 16030
subst 16029 5138 3581 5211 16031
subst 14415 14416 14278 16027 16032
* 12887 1
+ 55 16018
= 16034 16035
spec 3150 12870 3151
spec 16036 3581 16037
subst 14268 14412 14278 16033 16038
subst 14268 14278 14090 14410 16039
refl 14265
law 16041
subst 14267 14260 14090 16040 16042
+ 1 14262
= 14263 16044
refl 14261
law 16046
subst 16045 5138 3581 5211 16047
subst 14264 14265 14091 16043 16048
* 12888 1
+ 55 16034
= 16050 16051
spec 3150 12871 3151
spec 16052 3581 16053
subst 14078 14261 14091 16049 16054
subst 14078 14091 13864 14259 16055
refl 14075
law 16057
subst 14077 14070 13864 16056 16058
+ 1 14072
= 14073 16060
refl 14071
law 16062
subst 16061 5138 3581 5211 16063
subst 14074 14075 13865 16059 16064
* 12889 1
+ 55 16050
= 16066 16067
spec 3150 12872 3151
spec 16068 3581 16069
subst 13849 14071 13865 16065 16070
subst 13849 13865 13599 14069 16071
refl 13846
law 16073
subst 13848 13841 13599 16072 16074
+ 1 13843
= 13844 16076
refl 13842
law 16078
subst 16077 5138 3581 5211 16079
subst 13845 13846 13600 16075 16080
* 12890 1
+ 55 16066
= 16082 16083
spec 3150 12873 3151
spec 16084 3581 16085
subst 13581 13842 13600 16081 16086
subst 13581 13600 13295 13840 16087
refl 13578
law 16089
subst 13580 13573 13295 16088 16090
+ 1 13575
= 13576 16092
refl 13574
law 16094
subst 16093 5138 3581 5211 16095
subst 13577 13578 13296 16091 16096
* 12891 1
+ 55 16082
= 16098 16099
spec 3150 12874 3151
spec 16100 3581 16101
subst 13274 13574 13296 16097 16102
subst 13274 13296 12918 13572 16103
refl 13271
law 16105
subst 13273 13266 12918 16104 16106
+ 1 13268
= 13269 16108
refl 13267
law 16110
subst 16109 5138 3581 5211 16111
subst 13270 13271 12919 16107 16112
* 12892 1
+ 55 16098
= 16114 16115
spec 3150 12875 3151
spec 16116 3581 16117
subst 12894 13267 12919 16113 16118
subst 12894 12919 12864 13265 16119
* 12876 12633
* 12892 12767
= 16122 16114
= 12767 1
= 12767 13
refl 12633
law 16126
subst 16125 228 3576 5509 16127
subst 16124 5344 3581 5364 16128
refl 16121
law 16130
subst 16123 12633 3581 16129 16131
* 1 12767
= 12796 16133
= 12791 1
* 9081 3587
+ 51 3121
+ 51 16137
* 16138 9081
= 16139 1
+ 51 9788
+ 51 16141
+ 51 16142
+ 51 16143
+ 51 16144
+ 51 16145
+ 3587 16146
+ 51 12882
+ 51 16148
+ 51 16149
+ 51 16150
+ 51 16151
+ 51 16152
+ 9081 16153
= 16154 1
+ 3586 16146
+ 51 16156
+ 9080 16153
+ 51 16158
= 16159 308
= 16158 1
+ 3146 16146
+ 51 16162
+ 9079 16153
+ 51 16164
= 16165 308
= 16164 1
+ 5 16146
+ 51 16168
+ 17 16153
+ 51 16170
= 16171 308
= 16170 1
+ 5 16145
+ 51 16174
+ 17 16152
+ 51 16176
= 16177 308
= 16176 1
+ 5 16144
+ 51 16180
+ 17 16151
+ 51 16182
= 16183 308
= 16182 1
+ 5 16143
+ 51 16186
+ 17 16150
+ 51 16188
= 16189 308
= 16188 1
+ 5 16142
+ 51 16192
+ 17 16149
+ 51 16194
= 16195 308
= 16194 1
+ 5 16141
+ 51 16198
+ 17 16148
+ 51 16200
= 16201 308
spec 9123 9788 9124
refl 16199
law 16204
subst 16202 16198 12868 16203 16205
spec 9123 16141 9124
subst 16197 16199 12869 16206 16207
refl 16193
law 16209
subst 16196 16192 12869 16208 16210
spec 9123 16142 9124
subst 16191 16193 12870 16211 16212
refl 16187
law 16214
subst 16190 16186 12870 16213 16215
spec 9123 16143 9124
subst 16185 16187 12871 16216 16217
refl 16181
law 16219
subst 16184 16180 12871 16218 16220
spec 9123 16144 9124
subst 16179 16181 12872 16221 16222
refl 16175
law 16224
subst 16178 16174 12872 16223 16225
spec 9123 16145 9124
subst 16173 16175 12873 16226 16227
refl 16169
law 16229
subst 16172 16168 12873 16228 16230
spec 9145 16146 9146
subst 16167 16169 12874 16231 16232
refl 16163
law 16234
subst 16166 16162 12874 16233 16235
spec 9154 16146 9155
subst 16161 16163 12875 16236 16237
refl 16157
law 16239
subst 16160 16156 12875 16238 16240
spec 9163 16146 9164
subst 16155 16157 12876 16241 16242
* 9080 3587
+ 5140 16244
* 16137 9081
+ 9184 16246
= 16247 1
+ 3587 16244
+ 9081 16246
= 16250 9161
= 16246 1
+ 51 9787
+ 51 16253
+ 51 16254
+ 3587 16255
+ 51 12881
+ 51 16257
+ 51 16258
+ 9081 16259
= 16260 1
+ 3586 16255
+ 51 16262
+ 9080 16259
+ 51 16264
= 16265 308
= 16264 1
+ 3146 16255
+ 51 16268
+ 9079 16259
+ 51 16270
= 16271 308
= 16270 1
+ 5 16255
+ 51 16274
+ 17 16259
+ 51 16276
= 16277 308
= 16276 1
+ 5 16254
+ 51 16280
+ 17 16258
+ 51 16282
= 16283 308
= 16282 1
+ 5 16253
+ 51 16286
+ 17 16257
+ 51 16288
= 16289 308
spec 9123 9787 9124
refl 16287
law 16292
subst 16290 16286 16141 16291 16293
spec 9123 16253 9124
subst 16285 16287 16142 16294 16295
refl 16281
law 16297
subst 16284 16280 16142 16296 16298
spec 9123 16254 9124
subst 16279 16281 16143 16299 16300
refl 16275
law 16302
subst 16278 16274 16143 16301 16303
spec 9145 16255 9146
subst 16273 16275 16144 16304 16305
refl 16269
law 16307
subst 16272 16268 16144 16306 16308
spec 9154 16255 9155
subst 16267 16269 16145 16309 16310
refl 16263
law 16312
subst 16266 16262 16145 16311 16313
spec 9163 16255 9164
subst 16261 16263 16146 16314 16315
* 9079 3587
+ 5140 16317
* 3121 9081
+ 9184 16319
= 16320 1
+ 3587 16317
+ 9081 16319
= 16323 9161
= 16319 1
+ 3587 9786
+ 9081 12880
= 16327 1
+ 3586 9786
+ 51 16329
+ 9080 12880
+ 51 16331
= 16332 308
= 16331 1
+ 3146 9786
+ 51 16335
+ 9079 12880
+ 51 16337
= 16338 308
spec 9145 9786 9146
refl 16336
law 16341
subst 16339 16335 16253 16340 16342
spec 9154 9786 9155
subst 16334 16336 16254 16343 16344
refl 16330
law 16346
subst 16333 16329 16254 16345 16347
spec 9163 9786 9164
subst 16328 16330 16255 16348 16349
+ 5140 8812
* 107 9081
+ 9184 16352
= 16353 1
+ 3587 8812
+ 9081 16352
= 16356 9161
= 16352 1
+ 107 9635
+ 8786 108
= 16359 16360
spec 15511 6896 15512
spec 16361 6856 16362
* 107 9080
+ 15668 16364
= 16365 1
+ 107 16364
= 16367 108
= 16364 1
+ 6896 17
+ 17 16370
spec 16361 17 16362
* 107 9079
+ 15668 16373
= 16374 1
+ 107 16373
= 16376 108
= 16373 1
spec 15689 6896 15690
+ 15668 215
= 16380 1
+ 107 215
= 16382 108
spec 15697 5 15698
refl 8851
law 16385
subst 16383 69 6896 16384 16386
+ 1 215
= 16380 16388
refl 8848
law 16390
subst 16389 8811 17 15705 16391
subst 16381 8851 10251 16387 16392
spec 15712 5 15718
subst 16378 8848 10251 16393 16394
subst 16378 10251 16370 16379 16395
refl 8840
law 16397
subst 16377 8836 16370 16396 16398
+ 1 16373
= 16374 16400
refl 8837
law 16402
subst 16401 8811 17 15705 16403
subst 16375 8840 16371 16399 16404
spec 15712 3146 15718
subst 16369 8837 16371 16405 16406
subst 16369 16371 9387 16372 16407
refl 8828
law 16409
subst 16368 8824 9387 16408 16410
+ 1 16364
= 16365 16412
refl 8825
law 16414
subst 16413 8811 17 15705 16415
subst 16366 8828 9824 16411 16416
spec 15712 3586 15718
subst 16358 8825 9824 16417 16418
subst 16358 9824 9786 16363 16419
refl 16355
law 16421
subst 16357 8812 9786 16420 16422
+ 1 16352
= 16353 16424
refl 16351
law 16426
subst 16425 5140 3587 9238 16427
subst 16354 16355 16326 16423 16428
* 3121 1
+ 55 744
= 16430 16431
spec 3150 17 3151
spec 16432 3587 16433
subst 16325 16351 16326 16429 16434
subst 16325 16326 16255 16350 16435
refl 16322
law 16437
subst 16324 16317 16255 16436 16438
+ 1 16319
= 16320 16440
refl 16318
law 16442
subst 16441 5140 3587 9238 16443
subst 16321 16322 16256 16439 16444
* 16137 1
+ 55 16430
= 16446 16447
spec 3150 9079 3151
spec 16448 3587 16449
subst 16252 16318 16256 16445 16450
subst 16252 16256 16146 16316 16451
refl 16249
law 16453
subst 16251 16244 16146 16452 16454
+ 1 16246
= 16247 16456
refl 16245
law 16458
subst 16457 5140 3587 9238 16459
subst 16248 16249 16147 16455 16460
* 16138 1
+ 55 16446
= 16462 16463
spec 3150 9080 3151
spec 16464 3587 16465
subst 16140 16245 16147 16461 16466
subst 16140 16147 12876 16243 16467
* 9081 12767
* 16138 12755
= 16470 16462
= 12755 1
= 12755 42
refl 12767
law 16474
subst 16473 228 3576 5509 16475
subst 16472 5346 3587 9280 16476
refl 16469
law 16478
subst 16471 12767 3587 16477 16479
* 1 12755
= 12791 16481
= 12768 1
+ 3576 107
= 16484 1
+ 3575 107
+ 51 16486
= 16487 308
spec 5355 17 5356
refl 9273
law 16490
subst 16488 9272 9080 16489 16491
spec 5361 17 5362
subst 16485 9273 9081 16492 16493
= 12768 15688
refl 12755
law 16496
subst 16495 228 3576 5509 16497
subst 16483 9268 9081 16494 16498
refl 12779
law 16500
subst 16482 12755 9081 16499 16501
subst 16135 16469 16136 16480 16502
subst 16135 16136 12876 16468 16503
refl 12789
law 16505
subst 16134 12779 12876 16504 16506
subst 12866 16121 12877 16132 16507
subst 12866 12877 12864 16120 16508
subst 12865 12789 12864 16509 16506
+ 3155 9354
+ 64 16511
+ 1 16512
+ 1 16513
+ 1 16514
+ 1 16515
+ 1 16516
+ 1 16517
+ 51 16518
+ 51 16519
+ 51 16520
+ 51 16521
+ 51 16522
+ 51 16523
+ 51 16524
+ 51 16525
+ 51 16526
+ 51 16527
+ 51 16528
+ 51 16529
+ 51 16530
+ 51 16531
+ 51 16532
+ 51 16533
+ 51 16534
+ 51 16535
+ 51 16536
+ 51 16537
+ 51 16538
+ 51 16539
+ 51 16540
+ 51 16541
+ 51 16542
+ 51 16543
+ 51 16544
+ 6896 9786
+ 5 16546
+ 5 16547
+ 5 16548
+ 3155 16549
+ 3155 16550
+ 12808 16551
+ 64 16552
+ 64 16553
+ 1 16554
+ 1 16555
+ 1 16556
+ 16545 16557
+ 8786 12923
+ 17 16559
+ 17 16560
+ 17 16561
+ 17 16562
+ 17 16563
+ 17 16564
+ 2971 16565
+ 6896 16566
+ 5 16567
+ 5 16568
+ 5 16569
+ 5 16570
+ 5 16571
+ 5 16572
+ 51 16573
+ 51 16574
+ 51 16575
+ 51 16576
+ 51 16577
+ 51 16578
+ 51 16579
+ 51 16580
+ 51 16581
+ 51 16582
+ 51 16583
+ 51 16584
+ 51 16585
+ 51 16586
+ 51 16587
+ 51 16588
+ 51 16589
+ 51 16590
+ 51 16591
+ 51 16592
+ 51 16593
+ 51 16594
+ 51 16595
+ 51 16596
+ 51 16597
+ 51 16598
+ 51 16599
+ 8786 12880
+ 17 16601
+ 17 16602
+ 17 16603
+ 2971 16604
+ 2971 16605
+ 12920 16606
+ 6896 16607
+ 6896 16608
+ 5 16609
+ 5 16610
+ 5 16611
+ 16600 16612
= 16613 1
+ 16544 16557
+ 51 16615
+ 16599 16612
+ 51 16617
= 16618 308
= 16617 1
+ 16543 16557
+ 51 16621
+ 16598 16612
+ 51 16623
= 16624 308
= 16623 1
+ 16542 16557
+ 51 16627
+ 16597 16612
+ 51 16629
= 16630 308
= 16629 1
+ 16541 16557
+ 51 16633
+ 16596 16612
+ 51 16635
= 16636 308
= 16635 1
+ 16540 16557
+ 51 16639
+ 16595 16612
+ 51 16641
= 16642 308
= 16641 1
+ 16539 16557
+ 51 16645
+ 16594 16612
+ 51 16647
= 16648 308
= 16647 1
+ 16538 16557
+ 51 16651
+ 16593 16612
+ 51 16653
= 16654 308
= 16653 1
+ 16537 16557
+ 51 16657
+ 16592 16612
+ 51 16659
= 16660 308
= 16659 1
+ 16536 16557
+ 51 16663
+ 16591 16612
+ 51 16665
= 16666 308
= 16665 1
+ 16535 16557
+ 51 16669
+ 16590 16612
+ 51 16671
= 16672 308
= 16671 1
+ 16534 16557
+ 51 16675
+ 16589 16612
+ 51 16677
= 16678 308
= 16677 1
+ 16533 16557
+ 51 16681
+ 16588 16612
+ 51 16683
= 16684 308
= 16683 1
+ 16532 16557
+ 51 16687
+ 16587 16612
+ 51 16689
= 16690 308
= 16689 1
+ 16531 16557
+ 51 16693
+ 16586 16612
+ 51 16695
= 16696 308
= 16695 1
+ 16530 16557
+ 51 16699
+ 16585 16612
+ 51 16701
= 16702 308
= 16701 1
+ 16529 16557
+ 51 16705
+ 16584 16612
+ 51 16707
= 16708 308
= 16707 1
+ 16528 16557
+ 51 16711
+ 16583 16612
+ 51 16713
= 16714 308
= 16713 1
+ 16527 16557
+ 51 16717
+ 16582 16612
+ 51 16719
= 16720 308
= 16719 1
+ 16526 16557
+ 51 16723
+ 16581 16612
+ 51 16725
= 16726 308
= 16725 1
+ 16525 16557
+ 51 16729
+ 16580 16612
+ 51 16731
= 16732 308
= 16731 1
+ 16524 16557
+ 51 16735
+ 16579 16612
+ 51 16737
= 16738 308
= 16737 1
+ 16523 16557
+ 51 16741
+ 16578 16612
+ 51 16743
= 16744 308
= 16743 1
+ 16522 16557
+ 51 16747
+ 16577 16612
+ 51 16749
= 16750 308
= 16749 1
+ 16521 16557
+ 51 16753
+ 16576 16612
+ 51 16755
= 16756 308
= 16755 1
+ 16520 16557
+ 51 16759
+ 16575 16612
+ 51 16761
= 16762 308
= 16761 1
+ 16519 16557
+ 51 16765
+ 16574 16612
+ 51 16767
= 16768 308
= 16767 1
+ 16518 16557
+ 51 16771
+ 16573 16612
+ 51 16773
= 16774 308
= 16773 1
+ 16517 16557
+ 1 16777
+ 16572 16612
+ 5 16779
= 16780 8
= 16779 1
+ 16516 16557
+ 1 16783
+ 16571 16612
+ 5 16785
= 16786 8
= 16785 1
+ 16515 16557
+ 1 16789
+ 16570 16612
+ 5 16791
= 16792 8
= 16791 1
+ 16514 16557
+ 1 16795
+ 16569 16612
+ 5 16797
= 16798 8
= 16797 1
+ 16513 16557
+ 1 16801
+ 16568 16612
+ 5 16803
= 16804 8
= 16803 1
+ 16512 16557
+ 1 16807
+ 16567 16612
+ 5 16809
= 16810 8
= 16809 1
+ 1 12827
+ 1 16813
+ 1 16814
+ 64 16815
+ 5 12944
+ 5 16817
+ 5 16818
+ 6896 16819
= 16820 1
+ 64 16814
+ 1 16822
+ 6896 16818
+ 5 16824
= 16825 8
= 16824 1
+ 64 16813
+ 1 16828
+ 6896 16817
+ 5 16830
= 16831 8
spec 9634 12827 9640
refl 16829
law 16834
subst 16832 16828 12829 16833 16835
spec 9634 16813 9640
subst 16827 16829 12830 16836 16837
refl 16823
law 16839
subst 16826 16822 12830 16838 16840
spec 9634 16814 9640
subst 16821 16823 12831 16841 16842
+ 16511 16557
+ 64 16844
+ 16566 16612
+ 6896 16846
= 16847 8708
= 16846 1
+ 12808 12823
+ 64 16850
+ 64 16851
+ 1 16852
+ 1 16853
+ 1 16854
+ 3155 16855
+ 12920 12940
+ 6896 16857
+ 6896 16858
+ 5 16859
+ 5 16860
+ 5 16861
+ 2971 16862
= 16863 1
+ 3155 16854
+ 1 16865
+ 2971 16861
+ 5 16867
= 16868 8
= 16867 1
+ 3155 16853
+ 1 16871
+ 2971 16860
+ 5 16873
= 16874 8
= 16873 1
+ 3155 16852
+ 1 16877
+ 2971 16859
+ 5 16879
= 16880 8
= 16879 1
+ 3155 16851
+ 64 16883
+ 2971 16858
+ 6896 16885
= 16886 8708
= 16885 1
+ 3155 16850
+ 64 16889
+ 2971 16857
+ 6896 16891
= 16892 8708
+ 2971 14691
+ 12920 14698
= 16894 16895
+ 5 2977
= 15594 16897
all 16898
spec 34 3155 419
spec 16899 12808 16900
spec 16896 12823 16901
refl 16890
law 16903
subst 16893 16889 12825 16902 16904
+ 2971 8708
+ 6896 14698
= 16906 16907
spec 16899 64 16900
spec 16908 16850 16909
subst 16888 16890 12826 16905 16910
refl 16884
law 16912
subst 16887 16883 12826 16911 16913
spec 16908 16851 16909
subst 16882 16884 12827 16914 16915
refl 16878
law 16917
subst 16881 16877 12827 16916 16918
+ 2971 8
+ 5 14698
= 16920 16921
spec 16899 1 16900
spec 16922 16852 16923
subst 16876 16878 16813 16919 16924
refl 16872
law 16926
subst 16875 16871 16813 16925 16927
spec 16922 16853 16923
subst 16870 16872 16814 16928 16929
refl 16866
law 16931
subst 16869 16865 16814 16930 16932
spec 16922 16854 16923
subst 16864 16866 16815 16933 16934
+ 9354 16557
+ 3155 16936
+ 16565 16612
+ 2971 16938
= 16939 14698
= 16938 1
+ 12808 14661
+ 64 16942
+ 64 16943
+ 1 16944
+ 1 16945
+ 1 16946
+ 5 16947
+ 12920 14668
+ 6896 16949
+ 6896 16950
+ 5 16951
+ 5 16952
+ 5 16953
+ 17 16954
= 16955 1
+ 5 16946
+ 1 16957
+ 17 16953
+ 5 16959
= 16960 8
= 16959 1
+ 5 16945
+ 1 16963
+ 17 16952
+ 5 16965
= 16966 8
= 16965 1
+ 5 16944
+ 1 16969
+ 17 16951
+ 5 16971
= 16972 8
= 16971 1
+ 5 16943
+ 64 16975
+ 17 16950
+ 6896 16977
= 16978 8708
= 16977 1
+ 5 16942
+ 64 16981
+ 17 16949
+ 6896 16983
= 16984 8708
= 16983 1
+ 12808 14694
+ 12920 14696
= 16988 14691
refl 16987
law 16990
subst 16989 14694 12823 14715 16991
spec 14726 14661 14727
subst 16986 16987 16850 16992 16993
refl 16982
law 16995
subst 16985 16981 16850 16994 16996
spec 8715 16942 8721
subst 16980 16982 16851 16997 16998
refl 16976
law 17000
subst 16979 16975 16851 16999 17001
spec 8715 16943 8721
subst 16974 16976 16852 17002 17003
refl 16970
law 17005
subst 16973 16969 16852 17004 17006
spec 32 16944 9674
subst 16968 16970 16853 17007 17008
refl 16964
law 17010
subst 16967 16963 16853 17009 17011
spec 32 16945 9674
subst 16962 16964 16854 17012 17013
refl 16958
law 17015
subst 16961 16957 16854 17014 17016
spec 32 16946 9674
subst 16956 16958 16855 17017 17018
+ 9353 16557
+ 5 17020
+ 16564 16612
+ 17 17022
= 17023 25
= 17022 1
+ 12808 14747
+ 64 17026
+ 64 17027
+ 1 17028
+ 1 17029
+ 1 17030
+ 5 17031
+ 12920 14754
+ 6896 17033
+ 6896 17034
+ 5 17035
+ 5 17036
+ 5 17037
+ 17 17038
= 17039 1
+ 5 17030
+ 1 17041
+ 17 17037
+ 5 17043
= 17044 8
= 17043 1
+ 5 17029
+ 1 17047
+ 17 17036
+ 5 17049
= 17050 8
= 17049 1
+ 5 17028
+ 1 17053
+ 17 17035
+ 5 17055
= 17056 8
= 17055 1
+ 5 17027
+ 64 17059
+ 17 17034
+ 6896 17061
= 17062 8708
= 17061 1
+ 5 17026
+ 64 17065
+ 17 17033
+ 6896 17067
= 17068 8708
= 17067 1
+ 12808 14779
+ 12920 14781
= 17072 14691
refl 17071
law 17074
subst 17073 14779 14661 14795 17075
spec 14726 14747 14727
subst 17070 17071 16942 17076 17077
refl 17066
law 17079
subst 17069 17065 16942 17078 17080
spec 8715 17026 8721
subst 17064 17066 16943 17081 17082
refl 17060
law 17084
subst 17063 17059 16943 17083 17085
spec 8715 17027 8721
subst 17058 17060 16944 17086 17087
refl 17054
law 17089
subst 17057 17053 16944 17088 17090
spec 32 17028 9674
subst 17052 17054 16945 17091 17092
refl 17048
law 17094
subst 17051 17047 16945 17093 17095
spec 32 17029 9674
subst 17046 17048 16946 17096 17097
refl 17042
law 17099
subst 17045 17041 16946 17098 17100
spec 32 17030 9674
subst 17040 17042 16947 17101 17102
+ 9352 16557
+ 5 17104
+ 16563 16612
+ 17 17106
= 17107 25
= 17106 1
+ 12808 14640
+ 64 17110
+ 64 17111
+ 1 17112
+ 1 17113
+ 1 17114
+ 5 17115
+ 12920 14647
+ 6896 17117
+ 6896 17118
+ 5 17119
+ 5 17120
+ 5 17121
+ 17 17122
= 17123 1
+ 5 17114
+ 1 17125
+ 17 17121
+ 5 17127
= 17128 8
= 17127 1
+ 5 17113
+ 1 17131
+ 17 17120
+ 5 17133
= 17134 8
= 17133 1
+ 5 17112
+ 1 17137
+ 17 17119
+ 5 17139
= 17140 8
= 17139 1
+ 5 17111
+ 64 17143
+ 17 17118
+ 6896 17145
= 17146 8708
= 17145 1
+ 5 17110
+ 64 17149
+ 17 17117
+ 6896 17151
= 17152 8708
= 17151 1
+ 12808 14840
+ 12920 14842
= 17156 14691
refl 17155
law 17158
subst 17157 14840 14747 14856 17159
spec 14726 14640 14727
subst 17154 17155 17026 17160 17161
refl 17150
law 17163
subst 17153 17149 17026 17162 17164
spec 8715 17110 8721
subst 17148 17150 17027 17165 17166
refl 17144
law 17168
subst 17147 17143 17027 17167 17169
spec 8715 17111 8721
subst 17142 17144 17028 17170 17171
refl 17138
law 17173
subst 17141 17137 17028 17172 17174
spec 32 17112 9674
subst 17136 17138 17029 17175 17176
refl 17132
law 17178
subst 17135 17131 17029 17177 17179
spec 32 17113 9674
subst 17130 17132 17030 17180 17181
refl 17126
law 17183
subst 17129 17125 17030 17182 17184
spec 32 17114 9674
subst 17124 17126 17031 17185 17186
+ 9351 16557
+ 5 17188
+ 16562 16612
+ 17 17190
= 17191 25
= 17190 1
+ 12808 14927
+ 64 17194
+ 64 17195
+ 1 17196
+ 1 17197
+ 1 17198
+ 5 17199
+ 12920 14933
+ 6896 17201
+ 6896 17202
+ 5 17203
+ 5 17204
+ 5 17205
+ 17 17206
= 17207 1
+ 5 17198
+ 1 17209
+ 17 17205
+ 5 17211
= 17212 8
= 17211 1
+ 5 17197
+ 1 17215
+ 17 17204
+ 5 17217
= 17218 8
= 17217 1
+ 5 17196
+ 1 17221
+ 17 17203
+ 5 17223
= 17224 8
= 17223 1
+ 5 17195
+ 64 17227
+ 17 17202
+ 6896 17229
= 17230 8708
= 17229 1
+ 5 17194
+ 64 17233
+ 17 17201
+ 6896 17235
= 17236 8708
= 17235 1
+ 12808 14951
+ 12920 14953
= 17240 14691
refl 17239
law 17242
subst 17241 14951 14640 14967 17243
spec 14726 14927 14727
subst 17238 17239 17110 17244 17245
refl 17234
law 17247
subst 17237 17233 17110 17246 17248
spec 8715 17194 8721
subst 17232 17234 17111 17249 17250
refl 17228
law 17252
subst 17231 17227 17111 17251 17253
spec 8715 17195 8721
subst 17226 17228 17112 17254 17255
refl 17222
law 17257
subst 17225 17221 17112 17256 17258
spec 32 17196 9674
subst 17220 17222 17113 17259 17260
refl 17216
law 17262
subst 17219 17215 17113 17261 17263
spec 32 17197 9674
subst 17214 17216 17114 17264 17265
refl 17210
law 17267
subst 17213 17209 17114 17266 17268
spec 32 17198 9674
subst 17208 17210 17115 17269 17270
+ 9350 16557
+ 5 17272
+ 16561 16612
+ 17 17274
= 17275 25
= 17274 1
+ 12808 14990
+ 64 17278
+ 64 17279
+ 1 17280
+ 1 17281
+ 1 17282
+ 5 17283
+ 12920 14996
+ 6896 17285
+ 6896 17286
+ 5 17287
+ 5 17288
+ 5 17289
+ 17 17290
= 17291 1
+ 5 17282
+ 1 17293
+ 17 17289
+ 5 17295
= 17296 8
= 17295 1
+ 5 17281
+ 1 17299
+ 17 17288
+ 5 17301
= 17302 8
= 17301 1
+ 5 17280
+ 1 17305
+ 17 17287
+ 5 17307
= 17308 8
= 17307 1
+ 5 17279
+ 64 17311
+ 17 17286
+ 6896 17313
= 17314 8708
= 17313 1
+ 5 17278
+ 64 17317
+ 17 17285
+ 6896 17319
= 17320 8708
= 17319 1
+ 12808 15014
+ 12920 15016
= 17324 14691
refl 17323
law 17326
subst 17325 15014 14927 15030 17327
spec 14726 14990 14727
subst 17322 17323 17194 17328 17329
refl 17318
law 17331
subst 17321 17317 17194 17330 17332
spec 8715 17278 8721
subst 17316 17318 17195 17333 17334
refl 17312
law 17336
subst 17315 17311 17195 17335 17337
spec 8715 17279 8721
subst 17310 17312 17196 17338 17339
refl 17306
law 17341
subst 17309 17305 17196 17340 17342
spec 32 17280 9674
subst 17304 17306 17197 17343 17344
refl 17300
law 17346
subst 17303 17299 17197 17345 17347
spec 32 17281 9674
subst 17298 17300 17198 17348 17349
refl 17294
law 17351
subst 17297 17293 17198 17350 17352
spec 32 17282 9674
subst 17292 17294 17199 17353 17354
+ 9349 16557
+ 5 17356
+ 16560 16612
+ 17 17358
= 17359 25
= 17358 1
+ 12808 14908
+ 64 17362
+ 64 17363
+ 1 17364
+ 1 17365
+ 1 17366
+ 5 17367
+ 12920 14914
+ 6896 17369
+ 6896 17370
+ 5 17371
+ 5 17372
+ 5 17373
+ 17 17374
= 17375 1
+ 5 17366
+ 1 17377
+ 17 17373
+ 5 17379
= 17380 8
= 17379 1
+ 5 17365
+ 1 17383
+ 17 17372
+ 5 17385
= 17386 8
= 17385 1
+ 5 17364
+ 1 17389
+ 17 17371
+ 5 17391
= 17392 8
= 17391 1
+ 5 17363
+ 64 17395
+ 17 17370
+ 6896 17397
= 17398 8708
= 17397 1
+ 5 17362
+ 64 17401
+ 17 17369
+ 6896 17403
= 17404 8708
= 17403 1
+ 12808 15064
+ 12920 15066
= 17408 14691
refl 17407
law 17410
subst 17409 15064 14990 15080 17411
spec 14726 14908 14727
subst 17406 17407 17278 17412 17413
refl 17402
law 17415
subst 17405 17401 17278 17414 17416
spec 8715 17362 8721
subst 17400 17402 17279 17417 17418
refl 17396
law 17420
subst 17399 17395 17279 17419 17421
spec 8715 17363 8721
subst 17394 17396 17280 17422 17423
refl 17390
law 17425
subst 17393 17389 17280 17424 17426
spec 32 17364 9674
subst 17388 17390 17281 17427 17428
refl 17384
law 17430
subst 17387 17383 17281 17429 17431
spec 32 17365 9674
subst 17382 17384 17282 17432 17433
refl 17378
law 17435
subst 17381 17377 17282 17434 17436
spec 32 17366 9674
subst 17376 17378 17283 17437 17438
+ 9348 16557
+ 5 17440
+ 16559 16612
+ 17 17442
= 17443 25
= 17442 1
+ 5 12811
+ 5 17446
+ 5 17447
+ 3155 17448
+ 3155 17449
+ 12808 17450
+ 64 17451
+ 64 17452
+ 1 17453
+ 1 17454
+ 1 17455
+ 6896 17456
+ 17 12928
+ 17 17458
+ 17 17459
+ 2971 17460
+ 2971 17461
+ 12920 17462
+ 6896 17463
+ 6896 17464
+ 5 17465
+ 5 17466
+ 5 17467
+ 8786 17468
= 17469 1
+ 6896 17455
+ 1 17471
+ 8786 17467
+ 5 17473
= 17474 8
= 17473 1
+ 6896 17454
+ 1 17477
+ 8786 17466
+ 5 17479
= 17480 8
= 17479 1
+ 6896 17453
+ 1 17483
+ 8786 17465
+ 5 17485
= 17486 8
= 17485 1
+ 6896 17452
+ 64 17489
+ 8786 17464
+ 6896 17491
= 17492 8708
= 17491 1
+ 6896 17451
+ 64 17495
+ 8786 17463
+ 6896 17497
= 17498 8708
= 17497 1
+ 6896 17450
+ 12808 17501
+ 8786 17462
+ 12920 17503
= 17504 14691
= 17503 1
+ 6896 17449
+ 3155 17507
+ 8786 17461
+ 2971 17509
= 17510 14698
= 17509 1
+ 6896 17448
+ 3155 17513
+ 8786 17460
+ 2971 17515
= 17516 14698
= 17515 1
+ 6896 17447
+ 5 17519
+ 8786 17459
+ 17 17521
= 17522 25
= 17521 1
+ 6896 17446
+ 5 17525
+ 8786 17458
+ 17 17527
= 17528 25
+ 8786 25
+ 17 9635
= 17530 17531
spec 15347 5 15348
spec 17532 12811 17533
refl 17526
law 17535
subst 17529 17525 12813 17534 17536
spec 17532 17446 17533
subst 17524 17526 12814 17537 17538
refl 17520
law 17540
subst 17523 17519 12814 17539 17541
spec 17532 17447 17533
subst 17518 17520 12815 17542 17543
refl 17514
law 17545
subst 17517 17513 12815 17544 17546
spec 15341 17448 15349
subst 17512 17514 14907 17547 17548
refl 17508
law 17550
subst 17511 17507 14907 17549 17551
spec 15341 17449 15349
subst 17506 17508 14908 17552 17553
refl 17502
law 17555
subst 17505 17501 14908 17554 17556
spec 15793 17450 15794
subst 17500 17502 17362 17557 17558
refl 17496
law 17560
subst 17499 17495 17362 17559 17561
+ 8786 8708
+ 6896 9635
= 17563 17564
spec 15347 64 15348
spec 17565 17451 17566
subst 17494 17496 17363 17562 17567
refl 17490
law 17569
subst 17493 17489 17363 17568 17570
spec 17565 17452 17566
subst 17488 17490 17364 17571 17572
refl 17484
law 17574
subst 17487 17483 17364 17573 17575
spec 15347 1 15348
spec 9637 17453 17577
subst 17482 17484 17365 17576 17578
refl 17478
law 17580
subst 17481 17477 17365 17579 17581
spec 9637 17454 17577
subst 17476 17478 17366 17582 17583
refl 17472
law 17585
subst 17475 17471 17366 17584 17586
spec 9637 17455 17577
subst 17470 17472 17367 17587 17588
+ 6900 16557
+ 6896 17590
+ 12923 16612
+ 8786 17592
= 17593 9635
= 17592 1
+ 3155 6907
+ 3155 17596
+ 12808 17597
+ 64 17598
+ 64 17599
+ 1 17600
+ 1 17601
+ 1 17602
+ 17 17603
+ 8786 12925
+ 8786 17605
+ 17 17606
+ 17 17607
+ 17 17608
+ 2971 17609
+ 2971 17610
+ 12920 17611
+ 6896 17612
+ 6896 17613
+ 5 17614
+ 5 17615
+ 5 17616
+ 107 17617
= 17618 1
+ 17 17602
+ 1 17620
+ 107 17616
+ 5 17622
= 17623 8
= 17622 1
+ 17 17601
+ 1 17626
+ 107 17615
+ 5 17628
= 17629 8
= 17628 1
+ 17 17600
+ 1 17632
+ 107 17614
+ 5 17634
= 17635 8
= 17634 1
+ 17 17599
+ 64 17638
+ 107 17613
+ 6896 17640
= 17641 8708
= 17640 1
+ 17 17598
+ 64 17644
+ 107 17612
+ 6896 17646
= 17647 8708
= 17646 1
+ 17 17597
+ 12808 17650
+ 107 17611
+ 12920 17652
= 17653 14691
= 17652 1
+ 17 17596
+ 3155 17656
+ 107 17610
+ 2971 17658
= 17659 14698
= 17658 1
+ 17 6907
+ 3155 17662
+ 107 17609
+ 2971 17664
= 17665 14698
= 17664 1
+ 17 6906
+ 5 17668
+ 107 17608
+ 17 17670
= 17671 25
= 17670 1
+ 17 6905
+ 5 17674
+ 107 17607
+ 17 17676
= 17677 25
= 17676 1
+ 17 6904
+ 5 17680
+ 107 17606
+ 17 17682
= 17683 25
= 17682 1
+ 17 6903
+ 6896 17686
+ 107 17605
+ 8786 17688
= 17689 9635
spec 16361 6902 16362
refl 17687
law 17692
subst 17690 17686 12810 17691 17693
spec 16361 6903 16362
subst 17685 17687 12811 17694 17695
refl 17681
law 17697
subst 17684 17680 12811 17696 17698
+ 107 25
+ 17 108
= 17700 17701
spec 15511 5 15512
spec 17702 6904 17703
subst 17679 17681 17446 17699 17704
refl 17675
law 17706
subst 17678 17674 17446 17705 17707
spec 17702 6905 17703
subst 17673 17675 17447 17708 17709
refl 17669
law 17711
subst 17672 17668 17447 17710 17712
spec 17702 6906 17703
subst 17667 17669 17448 17713 17714
refl 17663
law 17716
subst 17666 17662 17448 17715 17717
spec 15507 6907 15513
subst 17661 17663 17449 17718 17719
refl 17657
law 17721
subst 17660 17656 17449 17720 17722
spec 15507 17596 15513
subst 17655 17657 17450 17723 17724
refl 17651
law 17726
subst 17654 17650 17450 17725 17727
+ 107 14691
+ 12920 108
= 17729 17730
spec 15511 12808 15512
spec 17731 17597 17732
subst 17649 17651 17451 17728 17733
refl 17645
law 17735
subst 17648 17644 17451 17734 17736
+ 107 8708
+ 6896 108
= 17738 17739
spec 15511 64 15512
spec 17740 17598 17741
subst 17643 17645 17452 17737 17742
refl 17639
law 17744
subst 17642 17638 17452 17743 17745
spec 17740 17599 17741
subst 17637 17639 17453 17746 17747
refl 17633
law 17749
subst 17636 17632 17453 17748 17750
spec 15511 1 15512
spec 8718 17600 17752
subst 17631 17633 17454 17751 17753
refl 17627
law 17755
subst 17630 17626 17454 17754 17756
spec 8718 17601 17752
subst 17625 17627 17455 17757 17758
refl 17621
law 17760
subst 17624 17620 17455 17759 17761
spec 8718 17602 17752
subst 17619 17621 17456 17762 17763
+ 6899 16557
+ 17 17765
+ 12922 16612
+ 107 17767
= 17768 108
= 17767 1
+ 6896 9656
+ 5 17771
+ 5 17772
+ 5 17773
+ 3155 17774
+ 3155 17775
+ 12808 17776
+ 64 17777
+ 64 17778
+ 1 17779
+ 1 17780
+ 1 17781
+ 17 17782
+ 8786 12924
+ 8786 17784
+ 17 17785
+ 17 17786
+ 17 17787
+ 2971 17788
+ 2971 17789
+ 12920 17790
+ 6896 17791
+ 6896 17792
+ 5 17793
+ 5 17794
+ 5 17795
+ 107 17796
= 17797 1
+ 17 17781
+ 1 17799
+ 107 17795
+ 5 17801
= 17802 8
= 17801 1
+ 17 17780
+ 1 17805
+ 107 17794
+ 5 17807
= 17808 8
= 17807 1
+ 17 17779
+ 1 17811
+ 107 17793
+ 5 17813
= 17814 8
= 17813 1
+ 17 17778
+ 64 17817
+ 107 17792
+ 6896 17819
= 17820 8708
= 17819 1
+ 17 17777
+ 64 17823
+ 107 17791
+ 6896 17825
= 17826 8708
= 17825 1
+ 17 17776
+ 12808 17829
+ 107 17790
+ 12920 17831
= 17832 14691
= 17831 1
+ 17 17775
+ 3155 17835
+ 107 17789
+ 2971 17837
= 17838 14698
= 17837 1
+ 17 17774
+ 3155 17841
+ 107 17788
+ 2971 17843
= 17844 14698
= 17843 1
+ 17 17773
+ 5 17847
+ 107 17787
+ 17 17849
= 17850 25
= 17849 1
+ 17 17772
+ 5 17853
+ 107 17786
+ 17 17855
= 17856 25
= 17855 1
+ 17 17771
+ 5 17859
+ 107 17785
+ 17 17861
= 17862 25
= 17861 1
+ 6896 9668
+ 107 17784
+ 8786 17866
= 17867 9635
spec 16361 6901 16362
refl 17865
law 17870
subst 17868 9668 6903 17869 17871
spec 16361 9656 16362
subst 17864 17865 6904 17872 17873
refl 17860
law 17875
subst 17863 17859 6904 17874 17876
spec 17702 17771 17703
subst 17858 17860 6905 17877 17878
refl 17854
law 17880
subst 17857 17853 6905 17879 17881
spec 17702 17772 17703
subst 17852 17854 6906 17882 17883
refl 17848
law 17885
subst 17851 17847 6906 17884 17886
spec 17702 17773 17703
subst 17846 17848 6907 17887 17888
refl 17842
law 17890
subst 17845 17841 6907 17889 17891
spec 15507 17774 15513
subst 17840 17842 17596 17892 17893
refl 17836
law 17895
subst 17839 17835 17596 17894 17896
spec 15507 17775 15513
subst 17834 17836 17597 17897 17898
refl 17830
law 17900
subst 17833 17829 17597 17899 17901
spec 17731 17776 17732
subst 17828 17830 17598 17902 17903
refl 17824
law 17905
subst 17827 17823 17598 17904 17906
spec 17740 17777 17741
subst 17822 17824 17599 17907 17908
refl 17818
law 17910
subst 17821 17817 17599 17909 17911
spec 17740 17778 17741
subst 17816 17818 17600 17912 17913
refl 17812
law 17915
subst 17815 17811 17600 17914 17916
spec 8718 17779 17752
subst 17810 17812 17601 17917 17918
refl 17806
law 17920
subst 17809 17805 17601 17919 17921
spec 8718 17780 17752
subst 17804 17806 17602 17922 17923
refl 17800
law 17925
subst 17803 17799 17602 17924 17926
spec 8718 17781 17752
subst 17798 17800 17603 17927 17928
+ 6898 16557
+ 17 17930
+ 12921 16612
+ 107 17932
= 17933 108
= 17932 1
+ 6896 9348
+ 5 17936
+ 5 17937
+ 5 17938
+ 3155 17939
+ 3155 17940
+ 12808 17941
+ 64 17942
+ 64 17943
+ 1 17944
+ 1 17945
+ 1 17946
+ 17 17947
+ 8786 16559
+ 17 17949
+ 17 17950
+ 17 17951
+ 2971 17952
+ 2971 17953
+ 12920 17954
+ 6896 17955
+ 6896 17956
+ 5 17957
+ 5 17958
+ 5 17959
+ 107 17960
= 17961 1
+ 17 17946
+ 1 17963
+ 107 17959
+ 5 17965
= 17966 8
= 17965 1
+ 17 17945
+ 1 17969
+ 107 17958
+ 5 17971
= 17972 8
= 17971 1
+ 17 17944
+ 1 17975
+ 107 17957
+ 5 17977
= 17978 8
= 17977 1
+ 17 17943
+ 64 17981
+ 107 17956
+ 6896 17983
= 17984 8708
= 17983 1
+ 17 17942
+ 64 17987
+ 107 17955
+ 6896 17989
= 17990 8708
= 17989 1
+ 17 17941
+ 12808 17993
+ 107 17954
+ 12920 17995
= 17996 14691
= 17995 1
+ 17 17940
+ 3155 17999
+ 107 17953
+ 2971 18001
= 18002 14698
= 18001 1
+ 17 17939
+ 3155 18005
+ 107 17952
+ 2971 18007
= 18008 14698
= 18007 1
+ 17 17938
+ 5 18011
+ 107 17951
+ 17 18013
= 18014 25
= 18013 1
+ 17 17937
+ 5 18017
+ 107 17950
+ 17 18019
= 18020 25
= 18019 1
+ 17 17936
+ 5 18023
+ 107 17949
+ 17 18025
= 18026 25
= 18025 1
+ 6896 9698
+ 107 16559
+ 8786 18030
= 18031 9635
spec 16361 6900 16362
refl 18029
law 18034
subst 18032 9698 9656 18033 18035
spec 16361 9348 16362
subst 18028 18029 17771 18036 18037
refl 18024
law 18039
subst 18027 18023 17771 18038 18040
spec 17702 17936 17703
subst 18022 18024 17772 18041 18042
refl 18018
law 18044
subst 18021 18017 17772 18043 18045
spec 17702 17937 17703
subst 18016 18018 17773 18046 18047
refl 18012
law 18049
subst 18015 18011 17773 18048 18050
spec 17702 17938 17703
subst 18010 18012 17774 18051 18052
refl 18006
law 18054
subst 18009 18005 17774 18053 18055
spec 15507 17939 15513
subst 18004 18006 17775 18056 18057
refl 18000
law 18059
subst 18003 17999 17775 18058 18060
spec 15507 17940 15513
subst 17998 18000 17776 18061 18062
refl 17994
law 18064
subst 17997 17993 17776 18063 18065
spec 17731 17941 17732
subst 17992 17994 17777 18066 18067
refl 17988
law 18069
subst 17991 17987 17777 18068 18070
spec 17740 17942 17741
subst 17986 17988 17778 18071 18072
refl 17982
law 18074
subst 17985 17981 17778 18073 18075
spec 17740 17943 17741
subst 17980 17982 17779 18076 18077
refl 17976
law 18079
subst 17979 17975 17779 18078 18080
spec 8718 17944 17752
subst 17974 17976 17780 18081 18082
refl 17970
law 18084
subst 17973 17969 17780 18083 18085
spec 8718 17945 17752
subst 17968 17970 17781 18086 18087
refl 17964
law 18089
subst 17967 17963 17781 18088 18090
spec 8718 17946 17752
subst 17962 17964 17782 18091 18092
+ 6897 16557
+ 17 18094
+ 12879 16612
+ 107 18096
= 18097 108
= 18096 1
+ 6896 9720
+ 5 18100
+ 5 18101
+ 5 18102
+ 3155 18103
+ 3155 18104
+ 12808 18105
+ 64 18106
+ 64 18107
+ 1 18108
+ 1 18109
+ 1 18110
+ 17 18111
+ 8786 12922
+ 8786 18113
+ 17 18114
+ 17 18115
+ 17 18116
+ 2971 18117
+ 2971 18118
+ 12920 18119
+ 6896 18120
+ 6896 18121
+ 5 18122
+ 5 18123
+ 5 18124
+ 107 18125
= 18126 1
+ 17 18110
+ 1 18128
+ 107 18124
+ 5 18130
= 18131 8
= 18130 1
+ 17 18109
+ 1 18134
+ 107 18123
+ 5 18136
= 18137 8
= 18136 1
+ 17 18108
+ 1 18140
+ 107 18122
+ 5 18142
= 18143 8
= 18142 1
+ 17 18107
+ 64 18146
+ 107 18121
+ 6896 18148
= 18149 8708
= 18148 1
+ 17 18106
+ 64 18152
+ 107 18120
+ 6896 18154
= 18155 8708
= 18154 1
+ 17 18105
+ 12808 18158
+ 107 18119
+ 12920 18160
= 18161 14691
= 18160 1
+ 17 18104
+ 3155 18164
+ 107 18118
+ 2971 18166
= 18167 14698
= 18166 1
+ 17 18103
+ 3155 18170
+ 107 18117
+ 2971 18172
= 18173 14698
= 18172 1
+ 17 18102
+ 5 18176
+ 107 18116
+ 17 18178
= 18179 25
= 18178 1
+ 17 18101
+ 5 18182
+ 107 18115
+ 17 18184
= 18185 25
= 18184 1
+ 17 18100
+ 5 18188
+ 107 18114
+ 17 18190
= 18191 25
= 18190 1
+ 6896 9732
+ 107 18113
+ 8786 18195
= 18196 9635
spec 16361 6899 16362
refl 18194
law 18199
subst 18197 9732 9348 18198 18200
spec 16361 9720 16362
subst 18193 18194 17936 18201 18202
refl 18189
law 18204
subst 18192 18188 17936 18203 18205
spec 17702 18100 17703
subst 18187 18189 17937 18206 18207
refl 18183
law 18209
subst 18186 18182 17937 18208 18210
spec 17702 18101 17703
subst 18181 18183 17938 18211 18212
refl 18177
law 18214
subst 18180 18176 17938 18213 18215
spec 17702 18102 17703
subst 18175 18177 17939 18216 18217
refl 18171
law 18219
subst 18174 18170 17939 18218 18220
spec 15507 18103 15513
subst 18169 18171 17940 18221 18222
refl 18165
law 18224
subst 18168 18164 17940 18223 18225
spec 15507 18104 15513
subst 18163 18165 17941 18226 18227
refl 18159
law 18229
subst 18162 18158 17941 18228 18230
spec 17731 18105 17732
subst 18157 18159 17942 18231 18232
refl 18153
law 18234
subst 18156 18152 17942 18233 18235
spec 17740 18106 17741
subst 18151 18153 17943 18236 18237
refl 18147
law 18239
subst 18150 18146 17943 18238 18240
spec 17740 18107 17741
subst 18145 18147 17944 18241 18242
refl 18141
law 18244
subst 18144 18140 17944 18243 18245
spec 8718 18108 17752
subst 18139 18141 17945 18246 18247
refl 18135
law 18249
subst 18138 18134 17945 18248 18250
spec 8718 18109 17752
subst 18133 18135 17946 18251 18252
refl 18129
law 18254
subst 18132 18128 17946 18253 18255
spec 8718 18110 17752
subst 18127 18129 17947 18256 18257
+ 6856 16557
+ 17 18259
+ 12878 16612
+ 107 18261
= 18262 108
= 18261 1
+ 6896 8701
+ 5 18265
+ 5 18266
+ 5 18267
+ 3155 18268
+ 3155 18269
+ 12808 18270
+ 64 18271
+ 64 18272
+ 1 18273
+ 1 18274
+ 1 18275
+ 17 18276
+ 8786 12921
+ 8786 18278
+ 17 18279
+ 17 18280
+ 17 18281
+ 2971 18282
+ 2971 18283
+ 12920 18284
+ 6896 18285
+ 6896 18286
+ 5 18287
+ 5 18288
+ 5 18289
+ 107 18290
= 18291 1
+ 17 18275
+ 1 18293
+ 107 18289
+ 5 18295
= 18296 8
= 18295 1
+ 17 18274
+ 1 18299
+ 107 18288
+ 5 18301
= 18302 8
= 18301 1
+ 17 18273
+ 1 18305
+ 107 18287
+ 5 18307
= 18308 8
= 18307 1
+ 17 18272
+ 64 18311
+ 107 18286
+ 6896 18313
= 18314 8708
= 18313 1
+ 17 18271
+ 64 18317
+ 107 18285
+ 6896 18319
= 18320 8708
= 18319 1
+ 17 18270
+ 12808 18323
+ 107 18284
+ 12920 18325
= 18326 14691
= 18325 1
+ 17 18269
+ 3155 18329
+ 107 18283
+ 2971 18331
= 18332 14698
= 18331 1
+ 17 18268
+ 3155 18335
+ 107 18282
+ 2971 18337
= 18338 14698
= 18337 1
+ 17 18267
+ 5 18341
+ 107 18281
+ 17 18343
= 18344 25
= 18343 1
+ 17 18266
+ 5 18347
+ 107 18280
+ 17 18349
= 18350 25
= 18349 1
+ 17 18265
+ 5 18353
+ 107 18279
+ 17 18355
= 18356 25
= 18355 1
+ 6896 8743
+ 107 18278
+ 8786 18360
= 18361 9635
spec 16361 6898 16362
refl 18359
law 18364
subst 18362 8743 9720 18363 18365
spec 16361 8701 16362
subst 18358 18359 18100 18366 18367
refl 18354
law 18369
subst 18357 18353 18100 18368 18370
spec 17702 18265 17703
subst 18352 18354 18101 18371 18372
refl 18348
law 18374
subst 18351 18347 18101 18373 18375
spec 17702 18266 17703
subst 18346 18348 18102 18376 18377
refl 18342
law 18379
subst 18345 18341 18102 18378 18380
spec 17702 18267 17703
subst 18340 18342 18103 18381 18382
refl 18336
law 18384
subst 18339 18335 18103 18383 18385
spec 15507 18268 15513
subst 18334 18336 18104 18386 18387
refl 18330
law 18389
subst 18333 18329 18104 18388 18390
spec 15507 18269 15513
subst 18328 18330 18105 18391 18392
refl 18324
law 18394
subst 18327 18323 18105 18393 18395
spec 17731 18270 17732
subst 18322 18324 18106 18396 18397
refl 18318
law 18399
subst 18321 18317 18106 18398 18400
spec 17740 18271 17741
subst 18316 18318 18107 18401 18402
refl 18312
law 18404
subst 18315 18311 18107 18403 18405
spec 17740 18272 17741
subst 18310 18312 18108 18406 18407
refl 18306
law 18409
subst 18309 18305 18108 18408 18410
spec 8718 18273 17752
subst 18304 18306 18109 18411 18412
refl 18300
law 18414
subst 18303 18299 18109 18413 18415
spec 8718 18274 17752
subst 18298 18300 18110 18416 18417
refl 18294
law 18419
subst 18297 18293 18110 18418 18420
spec 8718 18275 17752
subst 18292 18294 18111 18421 18422
+ 17 16557
+ 17 18424
+ 107 16612
+ 107 18426
= 18427 108
= 18426 1
+ 17 16556
+ 1 18430
+ 107 16611
+ 5 18432
= 18433 8
= 18432 1
+ 17 16555
+ 1 18436
+ 107 16610
+ 5 18438
= 18439 8
= 18438 1
+ 17 16554
+ 1 18442
+ 107 16609
+ 5 18444
= 18445 8
= 18444 1
+ 17 16553
+ 64 18448
+ 107 16608
+ 6896 18450
= 18451 8708
= 18450 1
+ 17 16552
+ 64 18454
+ 107 16607
+ 6896 18456
= 18457 8708
= 18456 1
+ 17 16551
+ 12808 18460
+ 107 16606
+ 12920 18462
= 18463 14691
= 18462 1
+ 17 16550
+ 3155 18466
+ 107 16605
+ 2971 18468
= 18469 14698
= 18468 1
+ 17 16549
+ 3155 18472
+ 107 16604
+ 2971 18474
= 18475 14698
= 18474 1
+ 17 16548
+ 5 18478
+ 107 16603
+ 17 18480
= 18481 25
= 18480 1
+ 17 16547
+ 5 18484
+ 107 16602
+ 17 18486
= 18487 25
= 18486 1
+ 17 16546
+ 5 18490
+ 107 16601
+ 17 18492
= 18493 25
= 18492 1
+ 6896 9798
+ 107 12880
+ 8786 18497
= 18498 9635
spec 16361 6897 16362
refl 18496
law 18501
subst 18499 9798 8701 18500 18502
spec 16361 9786 16362
subst 18495 18496 18265 18503 18504
refl 18491
law 18506
subst 18494 18490 18265 18505 18507
spec 17702 16546 17703
subst 18489 18491 18266 18508 18509
refl 18485
law 18511
subst 18488 18484 18266 18510 18512
spec 17702 16547 17703
subst 18483 18485 18267 18513 18514
refl 18479
law 18516
subst 18482 18478 18267 18515 18517
spec 17702 16548 17703
subst 18477 18479 18268 18518 18519
refl 18473
law 18521
subst 18476 18472 18268 18520 18522
spec 15507 16549 15513
subst 18471 18473 18269 18523 18524
refl 18467
law 18526
subst 18470 18466 18269 18525 18527
spec 15507 16550 15513
subst 18465 18467 18270 18528 18529
refl 18461
law 18531
subst 18464 18460 18270 18530 18532
spec 17731 16551 17732
subst 18459 18461 18271 18533 18534
refl 18455
law 18536
subst 18458 18454 18271 18535 18537
spec 17740 16552 17741
subst 18453 18455 18272 18538 18539
refl 18449
law 18541
subst 18452 18448 18272 18540 18542
spec 17740 16553 17741
subst 18447 18449 18273 18543 18544
refl 18443
law 18546
subst 18446 18442 18273 18545 18547
spec 8718 16554 17752
subst 18441 18443 18274 18548 18549
refl 18437
law 18551
subst 18440 18436 18274 18550 18552
spec 8718 16555 17752
subst 18435 18437 18275 18553 18554
refl 18431
law 18556
subst 18434 18430 18275 18555 18557
spec 8718 16556 17752
subst 18429 18431 18276 18558 18559
refl 18425
law 18561
subst 18428 18424 18276 18560 18562
spec 15566 16557 15572
subst 18264 18425 18277 18563 18564
subst 18264 18277 18111 18423 18565
refl 18260
law 18567
subst 18263 18259 18111 18566 18568
spec 15581 16557 15582
subst 18099 18260 18112 18569 18570
subst 18099 18112 17947 18258 18571
refl 18095
law 18573
subst 18098 18094 17947 18572 18574
+ 12921 1
+ 107 15579
= 18576 18577
spec 15570 6897 15571
spec 18578 16557 18579
subst 17935 18095 17948 18575 18580
subst 17935 17948 17782 18093 18581
refl 17931
law 18583
subst 17934 17930 17782 18582 18584
+ 12922 1
+ 107 18576
= 18586 18587
spec 15570 6898 15571
spec 18588 16557 18589
subst 17770 17931 17783 18585 18590
subst 17770 17783 17603 17929 18591
refl 17766
law 18593
subst 17769 17765 17603 18592 18594
+ 12923 1
+ 107 18586
= 18596 18597
spec 15570 6899 15571
spec 18598 16557 18599
subst 17595 17766 17604 18595 18600
subst 17595 17604 17456 17764 18601
refl 17591
law 18603
subst 17594 17590 17456 18602 18604
+ 16559 1
+ 8786 18596
= 18606 18607
spec 15435 6900 15436
spec 18608 16557 18609
subst 17445 17591 17457 18605 18610
subst 17445 17457 17367 17589 18611
refl 17441
law 18613
subst 17444 17440 17367 18612 18614
+ 16560 1
+ 17 18606
= 18616 18617
spec 8754 9348 8755
spec 18618 16557 18619
subst 17361 17441 17368 18615 18620
subst 17361 17368 17283 17439 18621
refl 17357
law 18623
subst 17360 17356 17283 18622 18624
+ 16561 1
+ 17 18616
= 18626 18627
spec 8754 9349 8755
spec 18628 16557 18629
subst 17277 17357 17284 18625 18630
subst 17277 17284 17199 17355 18631
refl 17273
law 18633
subst 17276 17272 17199 18632 18634
+ 16562 1
+ 17 18626
= 18636 18637
spec 8754 9350 8755
spec 18638 16557 18639
subst 17193 17273 17200 18635 18640
subst 17193 17200 17115 17271 18641
refl 17189
law 18643
subst 17192 17188 17115 18642 18644
+ 16563 1
+ 17 18636
= 18646 18647
spec 8754 9351 8755
spec 18648 16557 18649
subst 17109 17189 17116 18645 18650
subst 17109 17116 17031 17187 18651
refl 17105
law 18653
subst 17108 17104 17031 18652 18654
+ 16564 1
+ 17 18646
= 18656 18657
spec 8754 9352 8755
spec 18658 16557 18659
subst 17025 17105 17032 18655 18660
subst 17025 17032 16947 17103 18661
refl 17021
law 18663
subst 17024 17020 16947 18662 18664
+ 16565 1
+ 17 18656
= 18666 18667
spec 8754 9353 8755
spec 18668 16557 18669
subst 16941 17021 16948 18665 18670
subst 16941 16948 16855 17019 18671
refl 16937
law 18673
subst 16940 16936 16855 18672 18674
+ 16566 1
+ 2971 18666
= 18676 18677
spec 15596 9354 15597
spec 18678 16557 18679
subst 16849 16937 16856 18675 18680
subst 16849 16856 16815 16935 18681
refl 16845
law 18683
subst 16848 16844 16815 18682 18684
+ 16567 1
+ 6896 18676
= 18686 18687
spec 8791 16511 8792
spec 18688 16557 18689
subst 16812 16845 16816 18685 18690
subst 16812 16816 12831 16843 18691
refl 16808
law 18693
subst 16811 16807 12831 18692 18694
+ 16568 1
+ 5 18686
= 18696 18697
spec 22 16512 5867
spec 18698 16557 18699
subst 16806 16808 12832 18695 18700
refl 16802
law 18702
subst 16805 16801 12832 18701 18703
+ 16569 1
+ 5 18696
= 18705 18706
spec 22 16513 5867
spec 18707 16557 18708
subst 16800 16802 12833 18704 18709
refl 16796
law 18711
subst 16799 16795 12833 18710 18712
+ 16570 1
+ 5 18705
= 18714 18715
spec 22 16514 5867
spec 18716 16557 18717
subst 16794 16796 12834 18713 18718
refl 16790
law 18720
subst 16793 16789 12834 18719 18721
+ 16571 1
+ 5 18714
= 18723 18724
spec 22 16515 5867
spec 18725 16557 18726
subst 16788 16790 12835 18722 18727
refl 16784
law 18729
subst 16787 16783 12835 18728 18730
+ 16572 1
+ 5 18723
= 18732 18733
spec 22 16516 5867
spec 18734 16557 18735
subst 16782 16784 12836 18731 18736
refl 16778
law 18738
subst 16781 16777 12836 18737 18739
+ 16573 1
+ 5 18732
= 18741 18742
spec 22 16517 5867
spec 18743 16557 18744
subst 16776 16778 12837 18740 18745
refl 16772
law 18747
subst 16775 16771 12837 18746 18748
+ 16574 1
+ 51 18741
= 18750 18751
spec 4025 16518 4026
spec 18752 16557 18753
subst 16770 16772 12838 18749 18754
refl 16766
law 18756
subst 16769 16765 12838 18755 18757
+ 16575 1
+ 51 18750
= 18759 18760
spec 4025 16519 4026
spec 18761 16557 18762
subst 16764 16766 12839 18758 18763
refl 16760
law 18765
subst 16763 16759 12839 18764 18766
+ 16576 1
+ 51 18759
= 18768 18769
spec 4025 16520 4026
spec 18770 16557 18771
subst 16758 16760 12840 18767 18772
refl 16754
law 18774
subst 16757 16753 12840 18773 18775
+ 16577 1
+ 51 18768
= 18777 18778
spec 4025 16521 4026
spec 18779 16557 18780
subst 16752 16754 12841 18776 18781
refl 16748
law 18783
subst 16751 16747 12841 18782 18784
+ 16578 1
+ 51 18777
= 18786 18787
spec 4025 16522 4026
spec 18788 16557 18789
subst 16746 16748 12842 18785 18790
refl 16742
law 18792
subst 16745 16741 12842 18791 18793
+ 16579 1
+ 51 18786
= 18795 18796
spec 4025 16523 4026
spec 18797 16557 18798
subst 16740 16742 12843 18794 18799
refl 16736
law 18801
subst 16739 16735 12843 18800 18802
+ 16580 1
+ 51 18795
= 18804 18805
spec 4025 16524 4026
spec 18806 16557 18807
subst 16734 16736 12844 18803 18808
refl 16730
law 18810
subst 16733 16729 12844 18809 18811
+ 16581 1
+ 51 18804
= 18813 18814
spec 4025 16525 4026
spec 18815 16557 18816
subst 16728 16730 12845 18812 18817
refl 16724
law 18819
subst 16727 16723 12845 18818 18820
+ 16582 1
+ 51 18813
= 18822 18823
spec 4025 16526 4026
spec 18824 16557 18825
subst 16722 16724 12846 18821 18826
refl 16718
law 18828
subst 16721 16717 12846 18827 18829
+ 16583 1
+ 51 18822
= 18831 18832
spec 4025 16527 4026
spec 18833 16557 18834
subst 16716 16718 12847 18830 18835
refl 16712
law 18837
subst 16715 16711 12847 18836 18838
+ 16584 1
+ 51 18831
= 18840 18841
spec 4025 16528 4026
spec 18842 16557 18843
subst 16710 16712 12848 18839 18844
refl 16706
law 18846
subst 16709 16705 12848 18845 18847
+ 16585 1
+ 51 18840
= 18849 18850
spec 4025 16529 4026
spec 18851 16557 18852
subst 16704 16706 12849 18848 18853
refl 16700
law 18855
subst 16703 16699 12849 18854 18856
+ 16586 1
+ 51 18849
= 18858 18859
spec 4025 16530 4026
spec 18860 16557 18861
subst 16698 16700 12850 18857 18862
refl 16694
law 18864
subst 16697 16693 12850 18863 18865
+ 16587 1
+ 51 18858
= 18867 18868
spec 4025 16531 4026
spec 18869 16557 18870
subst 16692 16694 12851 18866 18871
refl 16688
law 18873
subst 16691 16687 12851 18872 18874
+ 16588 1
+ 51 18867
= 18876 18877
spec 4025 16532 4026
spec 18878 16557 18879
subst 16686 16688 12852 18875 18880
refl 16682
law 18882
subst 16685 16681 12852 18881 18883
+ 16589 1
+ 51 18876
= 18885 18886
spec 4025 16533 4026
spec 18887 16557 18888
subst 16680 16682 12853 18884 18889
refl 16676
law 18891
subst 16679 16675 12853 18890 18892
+ 16590 1
+ 51 18885
= 18894 18895
spec 4025 16534 4026
spec 18896 16557 18897
subst 16674 16676 12854 18893 18898
refl 16670
law 18900
subst 16673 16669 12854 18899 18901
+ 16591 1
+ 51 18894
= 18903 18904
spec 4025 16535 4026
spec 18905 16557 18906
subst 16668 16670 12855 18902 18907
refl 16664
law 18909
subst 16667 16663 12855 18908 18910
+ 16592 1
+ 51 18903
= 18912 18913
spec 4025 16536 4026
spec 18914 16557 18915
subst 16662 16664 12856 18911 18916
refl 16658
law 18918
subst 16661 16657 12856 18917 18919
+ 16593 1
+ 51 18912
= 18921 18922
spec 4025 16537 4026
spec 18923 16557 18924
subst 16656 16658 12857 18920 18925
refl 16652
law 18927
subst 16655 16651 12857 18926 18928
+ 16594 1
+ 51 18921
= 18930 18931
spec 4025 16538 4026
spec 18932 16557 18933
subst 16650 16652 12858 18929 18934
refl 16646
law 18936
subst 16649 16645 12858 18935 18937
+ 16595 1
+ 51 18930
= 18939 18940
spec 4025 16539 4026
spec 18941 16557 18942
subst 16644 16646 12859 18938 18943
refl 16640
law 18945
subst 16643 16639 12859 18944 18946
+ 16596 1
+ 51 18939
= 18948 18949
spec 4025 16540 4026
spec 18950 16557 18951
subst 16638 16640 12860 18947 18952
refl 16634
law 18954
subst 16637 16633 12860 18953 18955
+ 16597 1
+ 51 18948
= 18957 18958
spec 4025 16541 4026
spec 18959 16557 18960
subst 16632 16634 12861 18956 18961
refl 16628
law 18963
subst 16631 16627 12861 18962 18964
+ 16598 1
+ 51 18957
= 18966 18967
spec 4025 16542 4026
spec 18968 16557 18969
subst 16626 16628 12862 18965 18970
refl 16622
law 18972
subst 16625 16621 12862 18971 18973
+ 16599 1
+ 51 18966
= 18975 18976
spec 4025 16543 4026
spec 18977 16557 18978
subst 16620 16622 12863 18974 18979
refl 16616
law 18981
subst 16619 16615 12863 18980 18982
+ 16600 1
+ 51 18975
= 18984 18985
spec 4025 16544 4026
spec 18986 16557 18987
subst 16614 16616 12864 18983 18988
+ 16545 12787
+ 16600 12805
= 18991 18984
= 12805 1
+ 64 16551
+ 64 18994
+ 1 18995
+ 1 18996
+ 1 18997
+ 18998 12808
+ 6896 16606
+ 6896 19000
+ 5 19001
+ 5 19002
+ 5 19003
+ 19004 12920
= 19005 1
+ 18997 12808
+ 1 19007
+ 19003 12920
+ 5 19009
= 19010 8
= 19009 1
+ 18996 12808
+ 1 19013
+ 19002 12920
+ 5 19015
= 19016 8
= 19015 1
+ 18995 12808
+ 1 19019
+ 19001 12920
+ 5 19021
= 19022 8
= 19021 1
+ 18994 12808
+ 64 19025
+ 19000 12920
+ 6896 19027
= 19028 8708
= 19027 1
+ 16551 12808
+ 64 19031
+ 16606 12920
+ 6896 19033
= 19034 8708
= 19033 1
+ 12808 16550
+ 3155 19037
spec 16896 16550 16901
+ 16550 12808
+ 3155 19040
+ 16605 12920
+ 2971 19042
= 19043 14698
= 19042 1
+ 12808 16549
+ 3155 19046
spec 16896 16549 16901
+ 16549 12808
+ 3155 19049
+ 16604 12920
+ 2971 19051
= 19052 14698
= 19051 1
+ 12808 16548
+ 5 19055
spec 14726 16548 14727
+ 16548 12808
+ 5 19058
+ 16603 12920
+ 17 19060
= 19061 25
= 19060 1
+ 12808 16547
+ 5 19064
spec 14726 16547 14727
+ 16547 12808
+ 5 19067
+ 16602 12920
+ 17 19069
= 19070 25
= 19069 1
+ 12808 16546
+ 5 19073
spec 14726 16546 14727
+ 16546 12808
+ 5 19076
+ 16601 12920
+ 17 19078
= 19079 25
= 19078 1
+ 12808 9786
+ 6896 19082
spec 15793 9786 15794
+ 9786 12808
+ 6896 19085
+ 12880 12920
+ 8786 19087
= 19088 9635
= 19087 1
+ 12808 6897
+ 6896 19091
spec 15793 6897 15794
+ 6897 12808
+ 6896 19094
+ 12879 12920
+ 8786 19096
= 19097 9635
= 19096 1
+ 12808 6856
+ 17 19100
spec 17731 6856 17732
+ 6856 12808
+ 17 19103
+ 12878 12920
+ 107 19105
= 19106 108
= 19105 1
+ 12808 17
+ 17 19109
spec 17731 17 17732
+ 17 12808
+ 17 19112
+ 107 12920
+ 107 19114
= 19115 108
spec 15689 12808 15690
refl 19113
law 19118
subst 19116 19112 19109 19117 19119
spec 15566 12808 15572
subst 19108 19113 19110 19120 19121
subst 19108 19110 19100 19111 19122
refl 19104
law 19124
subst 19107 19103 19100 19123 19125
spec 15581 12808 15582
subst 19099 19104 19101 19126 19127
subst 19099 19101 19091 19102 19128
refl 19095
law 19130
subst 19098 19094 19091 19129 19131
+ 12880 1
+ 8786 15579
= 19133 19134
spec 15435 6897 15436
spec 19135 12808 19136
subst 19090 19095 19092 19132 19137
subst 19090 19092 19082 19093 19138
refl 19086
law 19140
subst 19089 19085 19082 19139 19141
+ 16601 1
+ 8786 19133
= 19143 19144
spec 15435 9786 15436
spec 19145 12808 19146
subst 19081 19086 19083 19142 19147
subst 19081 19083 19073 19084 19148
refl 19077
law 19150
subst 19080 19076 19073 19149 19151
+ 16602 1
+ 17 19143
= 19153 19154
spec 8754 16546 8755
spec 19155 12808 19156
subst 19072 19077 19074 19152 19157
subst 19072 19074 19064 19075 19158
refl 19068
law 19160
subst 19071 19067 19064 19159 19161
+ 16603 1
+ 17 19153
= 19163 19164
spec 8754 16547 8755
spec 19165 12808 19166
subst 19063 19068 19065 19162 19167
subst 19063 19065 19055 19066 19168
refl 19059
law 19170
subst 19062 19058 19055 19169 19171
+ 16604 1
+ 17 19163
= 19173 19174
spec 8754 16548 8755
spec 19175 12808 19176
subst 19054 19059 19056 19172 19177
subst 19054 19056 19046 19057 19178
refl 19050
law 19180
subst 19053 19049 19046 19179 19181
+ 16605 1
+ 2971 19173
= 19183 19184
spec 15596 16549 15597
spec 19185 12808 19186
subst 19045 19050 19047 19182 19187
subst 19045 19047 19037 19048 19188
refl 19041
law 19190
subst 19044 19040 19037 19189 19191
+ 16606 1
+ 2971 19183
= 19193 19194
spec 15596 16550 15597
spec 19195 12808 19196
subst 19036 19041 19038 19192 19197
subst 19036 19038 16552 19039 19198
refl 19032
law 19200
subst 19035 19031 16552 19199 19201
+ 19000 1
+ 6896 19193
= 19203 19204
spec 8791 16551 8792
spec 19205 12808 19206
subst 19030 19032 16553 19202 19207
refl 19026
law 19209
subst 19029 19025 16553 19208 19210
+ 19001 1
+ 6896 19203
= 19212 19213
spec 8791 18994 8792
spec 19214 12808 19215
subst 19024 19026 16554 19211 19216
refl 19020
law 19218
subst 19023 19019 16554 19217 19219
+ 19002 1
+ 5 19212
= 19221 19222
spec 22 18995 5867
spec 19223 12808 19224
subst 19018 19020 16555 19220 19225
refl 19014
law 19227
subst 19017 19013 16555 19226 19228
+ 19003 1
+ 5 19221
= 19230 19231
spec 22 18996 5867
spec 19232 12808 19233
subst 19012 19014 16556 19229 19234
refl 19008
law 19236
subst 19011 19007 16556 19235 19237
+ 19004 1
+ 5 19230
= 19239 19240
spec 22 18997 5867
spec 19241 12808 19242
subst 19006 19008 16557 19238 19243
+ 18998 82
+ 19004 216
= 19246 19239
= 216 1
= 216 64
refl 82
law 19250
subst 19249 69 6896 16384 19251
subst 19248 15824 12808 15864 19252
refl 19245
law 19254
subst 19247 82 12808 19253 19255
+ 1 216
= 12805 19257
= 12804 1
+ 5 6897
+ 5 19260
+ 5 19261
+ 1 19262
+ 1 19263
+ 1 19264
+ 3155 15298
+ 3155 19266
+ 64 19267
+ 64 19268
+ 19265 19269
+ 17 12879
+ 17 19271
+ 17 19272
+ 5 19273
+ 5 19274
+ 5 19275
+ 2971 15305
+ 2971 19277
+ 6896 19278
+ 6896 19279
+ 19276 19280
= 19281 1
+ 19264 19269
+ 1 19283
+ 19275 19280
+ 5 19285
= 19286 8
= 19285 1
+ 19263 19269
+ 1 19289
+ 19274 19280
+ 5 19291
= 19292 8
= 19291 1
+ 19262 19269
+ 1 19295
+ 19273 19280
+ 5 19297
= 19298 8
= 19297 1
+ 3155 16548
+ 3155 19301
+ 64 19302
+ 64 19303
+ 5 19304
+ 2971 16603
+ 2971 19306
+ 6896 19307
+ 6896 19308
+ 17 19309
= 19310 1
+ 5 19303
+ 64 19312
+ 17 19308
+ 6896 19314
= 19315 8708
= 19314 1
+ 5 19302
+ 64 19318
+ 17 19307
+ 6896 19320
= 19321 8708
= 19320 1
+ 5 19301
+ 3155 19324
+ 17 19306
+ 2971 19326
= 19327 14698
spec 14708 16548 14709
refl 19325
law 19330
subst 19328 19324 16550 19329 19331
spec 14708 19301 14709
subst 19323 19325 16551 19332 19333
refl 19319
law 19335
subst 19322 19318 16551 19334 19336
spec 8715 19302 8721
subst 19317 19319 18994 19337 19338
refl 19313
law 19340
subst 19316 19312 18994 19339 19341
spec 8715 19303 8721
subst 19311 19313 18995 19342 19343
+ 19261 19269
+ 5 19345
+ 19272 19280
+ 17 19347
= 19348 25
= 19347 1
+ 3155 16547
+ 3155 19351
+ 64 19352
+ 64 19353
+ 5 19354
+ 2971 16602
+ 2971 19356
+ 6896 19357
+ 6896 19358
+ 17 19359
= 19360 1
+ 5 19353
+ 64 19362
+ 17 19358
+ 6896 19364
= 19365 8708
= 19364 1
+ 5 19352
+ 64 19368
+ 17 19357
+ 6896 19370
= 19371 8708
= 19370 1
+ 5 19351
+ 3155 19374
+ 17 19356
+ 2971 19376
= 19377 14698
spec 14708 16547 14709
refl 19375
law 19380
subst 19378 19374 19301 19379 19381
spec 14708 19351 14709
subst 19373 19375 19302 19382 19383
refl 19369
law 19385
subst 19372 19368 19302 19384 19386
spec 8715 19352 8721
subst 19367 19369 19303 19387 19388
refl 19363
law 19390
subst 19366 19362 19303 19389 19391
spec 8715 19353 8721
subst 19361 19363 19304 19392 19393
+ 19260 19269
+ 5 19395
+ 19271 19280
+ 17 19397
= 19398 25
= 19397 1
+ 3155 16546
+ 3155 19401
+ 64 19402
+ 64 19403
+ 5 19404
+ 2971 16601
+ 2971 19406
+ 6896 19407
+ 6896 19408
+ 17 19409
= 19410 1
+ 5 19403
+ 64 19412
+ 17 19408
+ 6896 19414
= 19415 8708
= 19414 1
+ 5 19402
+ 64 19418
+ 17 19407
+ 6896 19420
= 19421 8708
= 19420 1
+ 5 19401
+ 3155 19424
+ 17 19406
+ 2971 19426
= 19427 14698
spec 14708 16546 14709
refl 19425
law 19430
subst 19428 19424 19351 19429 19431
spec 14708 19401 14709
subst 19423 19425 19352 19432 19433
refl 19419
law 19435
subst 19422 19418 19352 19434 19436
spec 8715 19402 8721
subst 19417 19419 19353 19437 19438
refl 19413
law 19440
subst 19416 19412 19353 19439 19441
spec 8715 19403 8721
subst 19411 19413 19354 19442 19443
+ 6897 19269
+ 5 19445
+ 12879 19280
+ 17 19447
= 19448 25
= 19447 1
+ 6896 9387
+ 3155 19451
+ 3155 19452
+ 64 19453
+ 64 19454
+ 17 19455
+ 8786 12878
+ 8786 19457
+ 2971 19458
+ 2971 19459
+ 6896 19460
+ 6896 19461
+ 107 19462
= 19463 1
+ 17 19454
+ 64 19465
+ 107 19461
+ 6896 19467
= 19468 8708
= 19467 1
+ 17 19453
+ 64 19471
+ 107 19460
+ 6896 19473
= 19474 8708
= 19473 1
+ 17 19452
+ 3155 19477
+ 107 19459
+ 2971 19479
= 19480 14698
= 19479 1
+ 17 19451
+ 3155 19483
+ 107 19458
+ 2971 19485
= 19486 14698
= 19485 1
+ 6896 9824
+ 107 19457
+ 8786 19490
= 19491 9635
refl 19489
law 19493
subst 19492 9824 9786 16363 19494
spec 16361 9387 16362
subst 19488 19489 16546 19495 19496
refl 19484
law 19498
subst 19487 19483 16546 19497 19499
spec 15507 19451 15513
subst 19482 19484 19401 19500 19501
refl 19478
law 19503
subst 19481 19477 19401 19502 19504
spec 15507 19452 15513
subst 19476 19478 19402 19505 19506
refl 19472
law 19508
subst 19475 19471 19402 19507 19509
spec 17740 19453 17741
subst 19470 19472 19403 19510 19511
refl 19466
law 19513
subst 19469 19465 19403 19512 19514
spec 17740 19454 17741
subst 19464 19466 19404 19515 19516
+ 6856 19269
+ 17 19518
+ 12878 19280
+ 107 19520
= 19521 108
= 19520 1
+ 6896 16370
+ 3155 19524
+ 3155 19525
+ 64 19526
+ 64 19527
+ 17 19528
+ 8786 107
+ 8786 19530
+ 2971 19531
+ 2971 19532
+ 6896 19533
+ 6896 19534
+ 107 19535
= 19536 1
+ 17 19527
+ 64 19538
+ 107 19534
+ 6896 19540
= 19541 8708
= 19540 1
+ 17 19526
+ 64 19544
+ 107 19533
+ 6896 19546
= 19547 8708
= 19546 1
+ 17 19525
+ 3155 19550
+ 107 19532
+ 2971 19552
= 19553 14698
= 19552 1
+ 17 19524
+ 3155 19556
+ 107 19531
+ 2971 19558
= 19559 14698
= 19558 1
+ 6896 16371
+ 107 19530
+ 8786 19563
= 19564 9635
refl 19562
law 19566
subst 19565 16371 9387 16372 19567
spec 16361 16370 16362
subst 19561 19562 19451 19568 19569
refl 19557
law 19571
subst 19560 19556 19451 19570 19572
spec 15507 19524 15513
subst 19555 19557 19452 19573 19574
refl 19551
law 19576
subst 19554 19550 19452 19575 19577
spec 15507 19525 15513
subst 19549 19551 19453 19578 19579
refl 19545
law 19581
subst 19548 19544 19453 19580 19582
spec 17740 19526 17741
subst 19543 19545 19454 19583 19584
refl 19539
law 19586
subst 19542 19538 19454 19585 19587
spec 17740 19527 17741
subst 19537 19539 19455 19588 19589
+ 17 19269
+ 17 19591
+ 107 19280
+ 107 19593
= 19594 108
= 19593 1
+ 17 19268
+ 64 19597
+ 107 19279
+ 6896 19599
= 19600 8708
= 19599 1
+ 17 19267
+ 64 19603
+ 107 19278
+ 6896 19605
= 19606 8708
= 19605 1
+ 17 19266
+ 3155 19609
+ 107 19277
+ 2971 19611
= 19612 14698
= 19611 1
+ 17 15298
+ 3155 19615
+ 107 15305
+ 2971 19617
= 19618 14698
= 19617 1
+ 6896 10251
+ 107 8786
+ 8786 19622
= 19623 9635
refl 19621
law 19625
subst 19624 10251 16370 16379 19626
spec 16361 6896 16362
subst 19620 19621 19524 19627 19628
refl 19616
law 19630
subst 19619 19615 19524 19629 19631
spec 15507 15298 15513
subst 19614 19616 19525 19632 19633
refl 19610
law 19635
subst 19613 19609 19525 19634 19636
spec 15507 19266 15513
subst 19608 19610 19526 19637 19638
refl 19604
law 19640
subst 19607 19603 19526 19639 19641
spec 17740 19267 17741
subst 19602 19604 19527 19642 19643
refl 19598
law 19645
subst 19601 19597 19527 19644 19646
spec 17740 19268 17741
subst 19596 19598 19528 19647 19648
refl 19592
law 19650
subst 19595 19591 19528 19649 19651
spec 15566 19269 15572
subst 19523 19592 19529 19652 19653
subst 19523 19529 19455 19590 19654
refl 19519
law 19656
subst 19522 19518 19455 19655 19657
spec 15581 19269 15582
subst 19450 19519 19456 19658 19659
subst 19450 19456 19404 19517 19660
refl 19446
law 19662
subst 19449 19445 19404 19661 19663
+ 19271 1
+ 17 15579
= 19665 19666
spec 8754 6897 8755
spec 19667 19269 19668
subst 19400 19446 19405 19664 19669
subst 19400 19405 19354 19444 19670
refl 19396
law 19672
subst 19399 19395 19354 19671 19673
+ 19272 1
+ 17 19665
= 19675 19676
spec 8754 19260 8755
spec 19677 19269 19678
subst 19350 19396 19355 19674 19679
subst 19350 19355 19304 19394 19680
refl 19346
law 19682
subst 19349 19345 19304 19681 19683
+ 19273 1
+ 17 19675
= 19685 19686
spec 8754 19261 8755
spec 19687 19269 19688
subst 19300 19346 19305 19684 19689
subst 19300 19305 18995 19344 19690
refl 19296
law 19692
subst 19299 19295 18995 19691 19693
+ 19274 1
+ 5 19685
= 19695 19696
spec 22 19262 5867
spec 19697 19269 19698
subst 19294 19296 18996 19694 19699
refl 19290
law 19701
subst 19293 19289 18996 19700 19702
+ 19275 1
+ 5 19695
= 19704 19705
spec 22 19263 5867
spec 19706 19269 19707
subst 19288 19290 18997 19703 19708
refl 19284
law 19710
subst 19287 19283 18997 19709 19711
+ 19276 1
+ 5 19704
= 19713 19714
spec 22 19264 5867
spec 19715 19269 19716
subst 19282 19284 18998 19712 19717
+ 19265 12785
+ 19276 12803
= 19720 19713
= 12803 1
+ 3155 6896
+ 64 19723
* 3575 19724
+ 2971 8786
+ 6896 19726
* 3575 19727
= 19728 1
+ 19724 19724
+ 19727 19727
= 19731 1
+ 19723 19724
+ 64 19733
+ 19726 19727
+ 6896 19735
= 19736 8708
= 19735 1
+ 64 19266
+ 3155 19739
spec 16908 19266 16909
+ 6896 19724
+ 3155 19742
+ 8786 19727
+ 2971 19744
= 19745 14698
= 19744 1
+ 6896 19723
+ 64 19748
+ 8786 19726
+ 6896 19750
= 19751 8708
spec 15341 6896 15349
refl 19749
law 19754
subst 19752 19748 19266 19753 19755
spec 17565 19723 17566
subst 19747 19749 19739 19756 19757
refl 19743
law 19759
subst 19746 19742 19739 19758 19760
+ 19726 1
= 19762 15340
spec 15596 6896 15597
spec 19763 19724 19764
subst 19738 19743 19740 19761 19765
subst 19738 19740 19268 19741 19766
refl 19734
law 19768
subst 19737 19733 19268 19767 19769
+ 19727 1
+ 6896 19762
= 19771 19772
spec 8791 19723 8792
spec 19773 19724 19774
subst 19732 19734 19269 19770 19775
* 51 19724
+ 19777 19777
* 51 19727
+ 19779 19779
= 19780 1
+ 19724 19777
+ 19727 19779
= 19783 19771
= 19779 1
* 51 64
* 51 19723
+ 19786 19787
* 51 6896
* 51 19726
+ 19789 19790
= 19791 1
+ 64 19787
+ 6896 19790
= 19794 8708
= 19790 1
* 51 3155
+ 19797 19789
* 51 2971
* 51 8786
+ 19799 19800
= 19801 1
+ 3155 19789
+ 2971 19800
= 19804 14698
spec 56 6896 419
refl 19803
law 19807
subst 19805 19789 6896 19806 19808
+ 1 19800
= 19801 19810
spec 56 3155 419
refl 19798
law 19813
subst 19811 19797 3155 19812 19814
subst 19802 19803 19723 19809 19815
* 51 14698
+ 19799 55
= 19817 19818
spec 5185 3155 5186
spec 19819 6896 19820
subst 19796 19798 19723 19816 19821
refl 19793
law 19823
subst 19795 19787 19723 19822 19824
+ 1 19790
= 19791 19826
spec 56 64 419
refl 19788
law 19829
subst 19827 19786 64 19828 19830
subst 19792 19793 19724 19825 19831
* 51 8708
+ 19789 55
= 19833 19834
spec 5185 64 5186
spec 19835 19723 19836
subst 19785 19788 19724 19832 19837
refl 19782
law 19839
subst 19784 19777 19724 19838 19840
+ 1 19779
= 19780 19842
refl 19778
law 19844
subst 19843 19777 19724 19838 19845
subst 19781 19782 19730 19841 19846
spec 5256 19724 5257
subst 19729 19778 19730 19847 19848
subst 19729 19730 19269 19776 19849
* 3575 12627
* 3575 220
= 19852 5254
= 220 1
+ 19723 64
+ 19726 6896
= 19856 1
+ 64 6896
+ 3155 19858
spec 16908 6896 16909
+ 6896 64
+ 3155 19861
+ 8786 6896
+ 2971 19863
= 19864 14698
spec 15821 64 15822
refl 19862
law 19867
subst 19865 19861 19858 19866 19868
spec 19763 64 19764
subst 19857 19862 19859 19869 19870
subst 19857 19859 19724 19860 19871
+ 19723 59
+ 19726 69
= 19874 19762
refl 19873
law 19876
subst 19875 59 64 8855 19877
= 220 8859
= 219 1
+ 6896 3155
spec 15821 3155 15822
+ 6896 70
+ 8786 143
= 19884 9635
refl 19883
law 19886
subst 19885 70 3155 15699 19887
= 219 15703
refl 71
law 19890
subst 19889 69 6896 16384 19891
subst 19880 19883 19881 19888 19892
subst 19880 19881 19723 19882 19893
refl 12627
law 19895
subst 19879 71 19723 19894 19896
subst 19854 19873 19855 19878 19897
subst 19854 19855 19724 19872 19898
refl 19851
law 19900
subst 19853 12627 19724 19899 19901
* 1 220
= 12803 19903
refl 12785
law 19905
subst 19904 227 3575 5504 19906
subst 19722 19851 19725 19902 19907
subst 19722 19725 19269 19850 19908
refl 19719
law 19910
subst 19721 12785 19269 19909 19911
+ 1 12803
= 12804 19913
= 12802 1
+ 1 377
* 3576 19916
+ 5 2674
* 3576 19918
= 19919 1
+ 1 10235
+ 1 19921
+ 19916 19922
+ 17 12878
+ 17 19924
+ 5 19925
+ 5 19926
+ 19918 19927
= 19928 1
+ 377 19922
+ 1 19930
+ 2674 19927
+ 5 19932
= 19933 8
= 19932 1
+ 1 19261
+ 1 19936
+ 5 19937
+ 5 19272
+ 5 19939
+ 17 19940
= 19941 1
+ 5 19936
+ 1 19943
+ 17 19939
+ 5 19945
= 19946 8
spec 32 19261 9674
refl 19944
law 19949
subst 19947 19943 19263 19948 19950
spec 32 19936 9674
subst 19942 19944 19264 19951 19952
+ 17 19922
+ 5 19954
+ 107 19927
+ 17 19956
= 19957 25
= 19956 1
+ 17 19921
+ 1 19960
+ 107 19926
+ 5 19962
= 19963 8
= 19962 1
+ 17 10235
+ 1 19966
+ 107 19925
+ 5 19968
= 19969 8
= 19968 1
+ 17 10234
+ 5 19972
+ 107 19924
+ 17 19974
= 19975 25
spec 17702 6856 17703
refl 19973
law 19978
subst 19976 19972 19260 19977 19979
spec 17702 10234 17703
subst 19971 19973 19261 19980 19981
refl 19967
law 19983
subst 19970 19966 19261 19982 19984
spec 8718 10235 17752
subst 19965 19967 19936 19985 19986
refl 19961
law 19988
subst 19964 19960 19936 19987 19989
spec 8718 19921 17752
subst 19959 19961 19937 19990 19991
refl 19955
law 19993
subst 19958 19954 19937 19992 19994
+ 2674 1
= 19996 17701
spec 8754 17 8755
spec 19997 19922 19998
subst 19935 19955 19938 19995 19999
subst 19935 19938 19264 19953 20000
refl 19931
law 20002
subst 19934 19930 19264 20001 20003
+ 19918 1
+ 5 19996
= 20005 20006
spec 22 377 5867
spec 20007 19922 20008
subst 19929 19931 19265 20004 20009
* 51 19916
* 3575 19916
+ 20011 20012
* 51 19918
* 3575 19918
+ 20014 20015
= 20016 1
+ 19916 20012
+ 19918 20015
= 20019 20005
= 20015 1
+ 19916 19916
+ 19918 19918
= 20023 1
+ 377 19916
+ 1 20025
+ 2674 19918
+ 5 20027
= 20028 8
= 20027 1
+ 1 10234
+ 5 20031
spec 32 10234 9674
+ 17 19916
+ 5 20034
+ 107 19918
+ 17 20036
= 20037 25
= 20036 1
+ 1 10296
+ 107 2674
+ 5 20041
= 20042 8
spec 17702 17 17703
refl 20040
law 20045
subst 20043 10296 10234 20044 20046
spec 8718 377 17752
subst 20039 20040 20031 20047 20048
refl 20035
law 20050
subst 20038 20034 20031 20049 20051
spec 19997 19916 19998
subst 20030 20035 20032 20052 20053
subst 20030 20032 19921 20033 20054
refl 20026
law 20056
subst 20029 20025 19921 20055 20057
spec 20007 19916 20008
subst 20024 20026 19922 20058 20059
+ 20011 20011
+ 20014 20014
= 20062 1
+ 19916 20011
+ 19918 20014
= 20065 20005
= 20014 1
* 51 377
+ 55 20068
* 51 2674
+ 3126 20070
= 20071 1
+ 1 20068
+ 5 20070
= 20074 8
= 20070 1
+ 3126 2863
* 51 107
+ 2863 20078
= 20079 1
+ 5 2863
+ 17 20078
= 20082 25
spec 56 17 419
refl 20081
law 20085
subst 20083 2863 17 20084 20086
+ 1 20078
= 20079 20088
refl 20077
law 20090
subst 20089 3126 5 3138 20091
subst 20080 20081 377 20087 20092
* 51 25
+ 2863 55
= 20094 20095
spec 5185 5 5186
spec 20096 17 20097
subst 20076 20077 377 20093 20098
refl 20073
law 20100
subst 20075 20068 377 20099 20101
+ 1 20070
= 20071 20103
refl 20069
law 20105
subst 20104 55 1 5171 20106
subst 20072 20073 19916 20102 20107
spec 5185 1 5186
spec 5184 377 20109
subst 20067 20069 19916 20108 20110
refl 20064
law 20112
subst 20066 20011 19916 20111 20113
+ 1 20014
= 20062 20115
refl 20061
law 20117
subst 20116 20011 19916 20111 20118
subst 20063 20064 20022 20114 20119
spec 5256 19916 5257
subst 20021 20061 20022 20120 20121
subst 20021 20022 19922 20060 20122
refl 20018
law 20124
subst 20020 20012 19922 20123 20125
+ 1 20015
= 20016 20127
refl 20013
law 20129
subst 20128 20011 19916 20111 20130
subst 20017 20018 19923 20126 20131
spec 5272 19916 5273
subst 19920 20013 19923 20132 20133
subst 19920 19923 19265 20010 20134
* 3576 19
* 3576 12801
= 20137 5270
= 12801 1
+ 377 1
+ 2674 5
= 20141 1
+ 5 42
spec 32 17 9674
+ 17 130
= 20145 25
spec 15689 1 15690
refl 31
law 20148
subst 20146 25 42 20147 20149
spec 19997 1 19998
subst 20142 31 20143 20150 20151
subst 20142 20143 19916 20144 20152
= 12801 13
spec 15689 5 15690
refl 19
law 20156
subst 20154 18 377 20155 20157
subst 20139 20140 19916 20153 20158
refl 20136
law 20160
subst 20138 19 19916 20159 20161
* 1 12801
= 12802 20163
refl 12784
law 20165
subst 20164 228 3576 5509 20166
subst 19915 20136 19917 20162 20167
subst 19915 19917 19265 20135 20168
refl 12786
law 20170
subst 19914 12784 19265 20169 20171
subst 19259 19719 19270 19912 20172
subst 19259 19270 18998 19718 20173
refl 12787
law 20175
subst 19258 12786 18998 20174 20176
subst 18993 19245 18999 19256 20177
subst 18993 18999 16557 19244 20178
refl 18990
law 20180
subst 18992 12787 16557 20179 20181
+ 1 12805
= 12806 20183
= 12794 1
+ 3155 9351
+ 1 20186
+ 1 20187
+ 1 20188
+ 51 20189
+ 51 20190
+ 51 20191
+ 51 20192
+ 51 20193
+ 51 20194
+ 51 20195
+ 51 20196
+ 51 20197
+ 51 20198
+ 51 20199
+ 51 20200
+ 51 20201
+ 51 20202
+ 51 20203
+ 51 20204
+ 51 20205
+ 51 20206
+ 1 9784
+ 51 20208
+ 51 20209
+ 51 20210
+ 51 20211
+ 51 20212
+ 51 20213
+ 51 20214
+ 51 20215
+ 51 20216
+ 20207 20217
+ 2971 16562
+ 5 20219
+ 5 20220
+ 5 20221
+ 51 20222
+ 51 20223
+ 51 20224
+ 51 20225
+ 51 20226
+ 51 20227
+ 51 20228
+ 51 20229
+ 51 20230
+ 51 20231
+ 51 20232
+ 51 20233
+ 51 20234
+ 51 20235
+ 51 20236
+ 51 20237
+ 51 20238
+ 51 20239
+ 20240 12876
= 20241 1
+ 20206 20217
+ 51 20243
+ 20239 12876
+ 51 20245
= 20246 308
= 20245 1
+ 20205 20217
+ 51 20249
+ 20238 12876
+ 51 20251
= 20252 308
= 20251 1
+ 20204 20217
+ 51 20255
+ 20237 12876
+ 51 20257
= 20258 308
= 20257 1
+ 20203 20217
+ 51 20261
+ 20236 12876
+ 51 20263
= 20264 308
= 20263 1
+ 20202 20217
+ 51 20267
+ 20235 12876
+ 51 20269
= 20270 308
= 20269 1
+ 20201 20217
+ 51 20273
+ 20234 12876
+ 51 20275
= 20276 308
= 20275 1
+ 20200 20217
+ 51 20279
+ 20233 12876
+ 51 20281
= 20282 308
= 20281 1
+ 20199 20217
+ 51 20285
+ 20232 12876
+ 51 20287
= 20288 308
= 20287 1
+ 20198 20217
+ 51 20291
+ 20231 12876
+ 51 20293
= 20294 308
= 20293 1
+ 20197 20217
+ 51 20297
+ 20230 12876
+ 51 20299
= 20300 308
= 20299 1
+ 20196 20217
+ 51 20303
+ 20229 12876
+ 51 20305
= 20306 308
= 20305 1
+ 20195 20217
+ 51 20309
+ 20228 12876
+ 51 20311
= 20312 308
= 20311 1
+ 20194 20217
+ 51 20315
+ 20227 12876
+ 51 20317
= 20318 308
= 20317 1
+ 20193 20217
+ 51 20321
+ 20226 12876
+ 51 20323
= 20324 308
= 20323 1
+ 20192 20217
+ 51 20327
+ 20225 12876
+ 51 20329
= 20330 308
= 20329 1
+ 20191 20217
+ 51 20333
+ 20224 12876
+ 51 20335
= 20336 308
= 20335 1
+ 20190 20217
+ 51 20339
+ 20223 12876
+ 51 20341
= 20342 308
= 20341 1
+ 20189 20217
+ 51 20345
+ 20222 12876
+ 51 20347
= 20348 308
= 20347 1
+ 51 16517
+ 51 20351
+ 51 20352
+ 51 20353
+ 51 20354
+ 51 20355
+ 51 20356
+ 51 20357
+ 51 20358
+ 1 20359
+ 51 16572
+ 51 20361
+ 51 20362
+ 51 20363
+ 51 20364
+ 51 20365
+ 51 20366
+ 51 20367
+ 51 20368
+ 5 20369
= 20370 1
+ 1 20358
+ 51 20372
+ 5 20368
+ 51 20374
= 20375 308
= 20374 1
+ 1 20357
+ 51 20378
+ 5 20367
+ 51 20380
= 20381 308
= 20380 1
+ 1 20356
+ 51 20384
+ 5 20366
+ 51 20386
= 20387 308
= 20386 1
+ 1 20355
+ 51 20390
+ 5 20365
+ 51 20392
= 20393 308
= 20392 1
+ 1 20354
+ 51 20396
+ 5 20364
+ 51 20398
= 20399 308
= 20398 1
+ 1 20353
+ 51 20402
+ 5 20363
+ 51 20404
= 20405 308
= 20404 1
+ 1 20352
+ 51 20408
+ 5 20362
+ 51 20410
= 20411 308
= 20410 1
+ 1 20351
+ 51 20414
+ 5 20361
+ 51 20416
= 20417 308
spec 3871 16517 3873
refl 20415
law 20420
subst 20418 20414 16519 20419 20421
spec 3871 20351 3873
subst 20413 20415 16520 20422 20423
refl 20409
law 20425
subst 20412 20408 16520 20424 20426
spec 3871 20352 3873
subst 20407 20409 16521 20427 20428
refl 20403
law 20430
subst 20406 20402 16521 20429 20431
spec 3871 20353 3873
subst 20401 20403 16522 20432 20433
refl 20397
law 20435
subst 20400 20396 16522 20434 20436
spec 3871 20354 3873
subst 20395 20397 16523 20437 20438
refl 20391
law 20440
subst 20394 20390 16523 20439 20441
spec 3871 20355 3873
subst 20389 20391 16524 20442 20443
refl 20385
law 20445
subst 20388 20384 16524 20444 20446
spec 3871 20356 3873
subst 20383 20385 16525 20447 20448
refl 20379
law 20450
subst 20382 20378 16525 20449 20451
spec 3871 20357 3873
subst 20377 20379 16526 20452 20453
refl 20373
law 20455
subst 20376 20372 16526 20454 20456
spec 3871 20358 3873
subst 20371 20373 16527 20457 20458
+ 20188 20217
+ 1 20460
+ 20221 12876
+ 5 20462
= 20463 8
= 20462 1
+ 51 16516
+ 51 20466
+ 51 20467
+ 51 20468
+ 51 20469
+ 51 20470
+ 51 20471
+ 51 20472
+ 51 20473
+ 1 20474
+ 51 16571
+ 51 20476
+ 51 20477
+ 51 20478
+ 51 20479
+ 51 20480
+ 51 20481
+ 51 20482
+ 51 20483
+ 5 20484
= 20485 1
+ 1 20473
+ 51 20487
+ 5 20483
+ 51 20489
= 20490 308
= 20489 1
+ 1 20472
+ 51 20493
+ 5 20482
+ 51 20495
= 20496 308
= 20495 1
+ 1 20471
+ 51 20499
+ 5 20481
+ 51 20501
= 20502 308
= 20501 1
+ 1 20470
+ 51 20505
+ 5 20480
+ 51 20507
= 20508 308
= 20507 1
+ 1 20469
+ 51 20511
+ 5 20479
+ 51 20513
= 20514 308
= 20513 1
+ 1 20468
+ 51 20517
+ 5 20478
+ 51 20519
= 20520 308
= 20519 1
+ 1 20467
+ 51 20523
+ 5 20477
+ 51 20525
= 20526 308
= 20525 1
+ 1 20466
+ 51 20529
+ 5 20476
+ 51 20531
= 20532 308
spec 3871 16516 3873
refl 20530
law 20535
subst 20533 20529 20351 20534 20536
spec 3871 20466 3873
subst 20528 20530 20352 20537 20538
refl 20524
law 20540
subst 20527 20523 20352 20539 20541
spec 3871 20467 3873
subst 20522 20524 20353 20542 20543
refl 20518
law 20545
subst 20521 20517 20353 20544 20546
spec 3871 20468 3873
subst 20516 20518 20354 20547 20548
refl 20512
law 20550
subst 20515 20511 20354 20549 20551
spec 3871 20469 3873
subst 20510 20512 20355 20552 20553
refl 20506
law 20555
subst 20509 20505 20355 20554 20556
spec 3871 20470 3873
subst 20504 20506 20356 20557 20558
refl 20500
law 20560
subst 20503 20499 20356 20559 20561
spec 3871 20471 3873
subst 20498 20500 20357 20562 20563
refl 20494
law 20565
subst 20497 20493 20357 20564 20566
spec 3871 20472 3873
subst 20492 20494 20358 20567 20568
refl 20488
law 20570
subst 20491 20487 20358 20569 20571
spec 3871 20473 3873
subst 20486 20488 20359 20572 20573
+ 20187 20217
+ 1 20575
+ 20220 12876
+ 5 20577
= 20578 8
= 20577 1
+ 51 16515
+ 51 20581
+ 51 20582
+ 51 20583
+ 51 20584
+ 51 20585
+ 51 20586
+ 51 20587
+ 51 20588
+ 1 20589
+ 51 16570
+ 51 20591
+ 51 20592
+ 51 20593
+ 51 20594
+ 51 20595
+ 51 20596
+ 51 20597
+ 51 20598
+ 5 20599
= 20600 1
+ 1 20588
+ 51 20602
+ 5 20598
+ 51 20604
= 20605 308
= 20604 1
+ 1 20587
+ 51 20608
+ 5 20597
+ 51 20610
= 20611 308
= 20610 1
+ 1 20586
+ 51 20614
+ 5 20596
+ 51 20616
= 20617 308
= 20616 1
+ 1 20585
+ 51 20620
+ 5 20595
+ 51 20622
= 20623 308
= 20622 1
+ 1 20584
+ 51 20626
+ 5 20594
+ 51 20628
= 20629 308
= 20628 1
+ 1 20583
+ 51 20632
+ 5 20593
+ 51 20634
= 20635 308
= 20634 1
+ 1 20582
+ 51 20638
+ 5 20592
+ 51 20640
= 20641 308
= 20640 1
+ 1 20581
+ 51 20644
+ 5 20591
+ 51 20646
= 20647 308
spec 3871 16515 3873
refl 20645
law 20650
subst 20648 20644 20466 20649 20651
spec 3871 20581 3873
subst 20643 20645 20467 20652 20653
refl 20639
law 20655
subst 20642 20638 20467 20654 20656
spec 3871 20582 3873
subst 20637 20639 20468 20657 20658
refl 20633
law 20660
subst 20636 20632 20468 20659 20661
spec 3871 20583 3873
subst 20631 20633 20469 20662 20663
refl 20627
law 20665
subst 20630 20626 20469 20664 20666
spec 3871 20584 3873
subst 20625 20627 20470 20667 20668
refl 20621
law 20670
subst 20624 20620 20470 20669 20671
spec 3871 20585 3873
subst 20619 20621 20471 20672 20673
refl 20615
law 20675
subst 20618 20614 20471 20674 20676
spec 3871 20586 3873
subst 20613 20615 20472 20677 20678
refl 20609
law 20680
subst 20612 20608 20472 20679 20681
spec 3871 20587 3873
subst 20607 20609 20473 20682 20683
refl 20603
law 20685
subst 20606 20602 20473 20684 20686
spec 3871 20588 3873
subst 20601 20603 20474 20687 20688
+ 20186 20217
+ 1 20690
+ 20219 12876
+ 5 20692
= 20693 8
= 20692 1
+ 64 9354
+ 1 20696
+ 1 20697
+ 1 20698
+ 51 20699
+ 51 20700
+ 51 20701
+ 51 20702
+ 51 20703
+ 51 20704
+ 51 20705
+ 51 20706
+ 51 20707
+ 3155 20708
+ 6896 16565
+ 5 20710
+ 5 20711
+ 5 20712
+ 51 20713
+ 51 20714
+ 51 20715
+ 51 20716
+ 51 20717
+ 51 20718
+ 51 20719
+ 51 20720
+ 51 20721
+ 2971 20722
= 20723 1
+ 3155 20707
+ 51 20725
+ 2971 20721
+ 51 20727
= 20728 308
= 20727 1
+ 3155 20706
+ 51 20731
+ 2971 20720
+ 51 20733
= 20734 308
= 20733 1
+ 3155 20705
+ 51 20737
+ 2971 20719
+ 51 20739
= 20740 308
= 20739 1
+ 3155 20704
+ 51 20743
+ 2971 20718
+ 51 20745
= 20746 308
= 20745 1
+ 3155 20703
+ 51 20749
+ 2971 20717
+ 51 20751
= 20752 308
= 20751 1
+ 3155 20702
+ 51 20755
+ 2971 20716
+ 51 20757
= 20758 308
= 20757 1
+ 3155 20701
+ 51 20761
+ 2971 20715
+ 51 20763
= 20764 308
= 20763 1
+ 3155 20700
+ 51 20767
+ 2971 20714
+ 51 20769
= 20770 308
= 20769 1
+ 3155 20699
+ 51 20773
+ 2971 20713
+ 51 20775
= 20776 308
= 20775 1
+ 3155 20698
+ 1 20779
+ 2971 20712
+ 5 20781
= 20782 8
= 20781 1
+ 3155 20697
+ 1 20785
+ 2971 20711
+ 5 20787
= 20788 8
= 20787 1
+ 3155 20696
+ 1 20791
+ 2971 20710
+ 5 20793
= 20794 8
spec 16908 9354 16909
refl 20792
law 20797
subst 20795 20791 16512 20796 20798
spec 16922 20696 16923
subst 20790 20792 16513 20799 20800
refl 20786
law 20802
subst 20789 20785 16513 20801 20803
spec 16922 20697 16923
subst 20784 20786 16514 20804 20805
refl 20780
law 20807
subst 20783 20779 16514 20806 20808
spec 16922 20698 16923
subst 20778 20780 16515 20809 20810
refl 20774
law 20812
subst 20777 20773 16515 20811 20813
+ 2971 308
+ 51 14698
= 20815 20816
spec 16899 51 16900
spec 20817 20699 20818
subst 20772 20774 20581 20814 20819
refl 20768
law 20821
subst 20771 20767 20581 20820 20822
spec 20817 20700 20818
subst 20766 20768 20582 20823 20824
refl 20762
law 20826
subst 20765 20761 20582 20825 20827
spec 20817 20701 20818
subst 20760 20762 20583 20828 20829
refl 20756
law 20831
subst 20759 20755 20583 20830 20832
spec 20817 20702 20818
subst 20754 20756 20584 20833 20834
refl 20750
law 20836
subst 20753 20749 20584 20835 20837
spec 20817 20703 20818
subst 20748 20750 20585 20838 20839
refl 20744
law 20841
subst 20747 20743 20585 20840 20842
spec 20817 20704 20818
subst 20742 20744 20586 20843 20844
refl 20738
law 20846
subst 20741 20737 20586 20845 20847
spec 20817 20705 20818
subst 20736 20738 20587 20848 20849
refl 20732
law 20851
subst 20735 20731 20587 20850 20852
spec 20817 20706 20818
subst 20730 20732 20588 20853 20854
refl 20726
law 20856
subst 20729 20725 20588 20855 20857
spec 20817 20707 20818
subst 20724 20726 20589 20858 20859
+ 9351 20217
+ 3155 20861
+ 16562 12876
+ 2971 20863
= 20864 14698
= 20863 1
+ 64 9353
+ 1 20867
+ 1 20868
+ 1 20869
+ 51 20870
+ 51 20871
+ 51 20872
+ 51 20873
+ 51 20874
+ 51 20875
+ 51 20876
+ 51 20877
+ 51 20878
+ 5 20879
+ 6896 16564
+ 5 20881
+ 5 20882
+ 5 20883
+ 51 20884
+ 51 20885
+ 51 20886
+ 51 20887
+ 51 20888
+ 51 20889
+ 51 20890
+ 51 20891
+ 51 20892
+ 17 20893
= 20894 1
+ 5 20878
+ 51 20896
+ 17 20892
+ 51 20898
= 20899 308
= 20898 1
+ 5 20877
+ 51 20902
+ 17 20891
+ 51 20904
= 20905 308
= 20904 1
+ 5 20876
+ 51 20908
+ 17 20890
+ 51 20910
= 20911 308
= 20910 1
+ 5 20875
+ 51 20914
+ 17 20889
+ 51 20916
= 20917 308
= 20916 1
+ 5 20874
+ 51 20920
+ 17 20888
+ 51 20922
= 20923 308
= 20922 1
+ 5 20873
+ 51 20926
+ 17 20887
+ 51 20928
= 20929 308
= 20928 1
+ 5 20872
+ 51 20932
+ 17 20886
+ 51 20934
= 20935 308
= 20934 1
+ 5 20871
+ 51 20938
+ 17 20885
+ 51 20940
= 20941 308
= 20940 1
+ 5 20870
+ 51 20944
+ 17 20884
+ 51 20946
= 20947 308
= 20946 1
+ 5 20869
+ 1 20950
+ 17 20883
+ 5 20952
= 20953 8
= 20952 1
+ 5 20868
+ 1 20956
+ 17 20882
+ 5 20958
= 20959 8
= 20958 1
+ 5 20867
+ 1 20962
+ 17 20881
+ 5 20964
= 20965 8
spec 8715 9353 8721
refl 20963
law 20968
subst 20966 20962 20696 20967 20969
spec 32 20867 9674
subst 20961 20963 20697 20970 20971
refl 20957
law 20973
subst 20960 20956 20697 20972 20974
spec 32 20868 9674
subst 20955 20957 20698 20975 20976
refl 20951
law 20978
subst 20954 20950 20698 20977 20979
spec 32 20869 9674
subst 20949 20951 20699 20980 20981
refl 20945
law 20983
subst 20948 20944 20699 20982 20984
spec 9123 20870 9124
subst 20943 20945 20700 20985 20986
refl 20939
law 20988
subst 20942 20938 20700 20987 20989
spec 9123 20871 9124
subst 20937 20939 20701 20990 20991
refl 20933
law 20993
subst 20936 20932 20701 20992 20994
spec 9123 20872 9124
subst 20931 20933 20702 20995 20996
refl 20927
law 20998
subst 20930 20926 20702 20997 20999
spec 9123 20873 9124
subst 20925 20927 20703 21000 21001
refl 20921
law 21003
subst 20924 20920 20703 21002 21004
spec 9123 20874 9124
subst 20919 20921 20704 21005 21006
refl 20915
law 21008
subst 20918 20914 20704 21007 21009
spec 9123 20875 9124
subst 20913 20915 20705 21010 21011
refl 20909
law 21013
subst 20912 20908 20705 21012 21014
spec 9123 20876 9124
subst 20907 20909 20706 21015 21016
refl 20903
law 21018
subst 20906 20902 20706 21017 21019
spec 9123 20877 9124
subst 20901 20903 20707 21020 21021
refl 20897
law 21023
subst 20900 20896 20707 21022 21024
spec 9123 20878 9124
subst 20895 20897 20708 21025 21026
+ 9350 20217
+ 5 21028
+ 16561 12876
+ 17 21030
= 21031 25
= 21030 1
+ 64 9352
+ 1 21034
+ 1 21035
+ 1 21036
+ 51 21037
+ 51 21038
+ 51 21039
+ 51 21040
+ 51 21041
+ 51 21042
+ 51 21043
+ 51 21044
+ 51 21045
+ 5 21046
+ 6896 16563
+ 5 21048
+ 5 21049
+ 5 21050
+ 51 21051
+ 51 21052
+ 51 21053
+ 51 21054
+ 51 21055
+ 51 21056
+ 51 21057
+ 51 21058
+ 51 21059
+ 17 21060
= 21061 1
+ 5 21045
+ 51 21063
+ 17 21059
+ 51 21065
= 21066 308
= 21065 1
+ 5 21044
+ 51 21069
+ 17 21058
+ 51 21071
= 21072 308
= 21071 1
+ 5 21043
+ 51 21075
+ 17 21057
+ 51 21077
= 21078 308
= 21077 1
+ 5 21042
+ 51 21081
+ 17 21056
+ 51 21083
= 21084 308
= 21083 1
+ 5 21041
+ 51 21087
+ 17 21055
+ 51 21089
= 21090 308
= 21089 1
+ 5 21040
+ 51 21093
+ 17 21054
+ 51 21095
= 21096 308
= 21095 1
+ 5 21039
+ 51 21099
+ 17 21053
+ 51 21101
= 21102 308
= 21101 1
+ 5 21038
+ 51 21105
+ 17 21052
+ 51 21107
= 21108 308
= 21107 1
+ 5 21037
+ 51 21111
+ 17 21051
+ 51 21113
= 21114 308
= 21113 1
+ 5 21036
+ 1 21117
+ 17 21050
+ 5 21119
= 21120 8
= 21119 1
+ 5 21035
+ 1 21123
+ 17 21049
+ 5 21125
= 21126 8
= 21125 1
+ 5 21034
+ 1 21129
+ 17 21048
+ 5 21131
= 21132 8
spec 8715 9352 8721
refl 21130
law 21135
subst 21133 21129 20867 21134 21136
spec 32 21034 9674
subst 21128 21130 20868 21137 21138
refl 21124
law 21140
subst 21127 21123 20868 21139 21141
spec 32 21035 9674
subst 21122 21124 20869 21142 21143
refl 21118
law 21145
subst 21121 21117 20869 21144 21146
spec 32 21036 9674
subst 21116 21118 20870 21147 21148
refl 21112
law 21150
subst 21115 21111 20870 21149 21151
spec 9123 21037 9124
subst 21110 21112 20871 21152 21153
refl 21106
law 21155
subst 21109 21105 20871 21154 21156
spec 9123 21038 9124
subst 21104 21106 20872 21157 21158
refl 21100
law 21160
subst 21103 21099 20872 21159 21161
spec 9123 21039 9124
subst 21098 21100 20873 21162 21163
refl 21094
law 21165
subst 21097 21093 20873 21164 21166
spec 9123 21040 9124
subst 21092 21094 20874 21167 21168
refl 21088
law 21170
subst 21091 21087 20874 21169 21171
spec 9123 21041 9124
subst 21086 21088 20875 21172 21173
refl 21082
law 21175
subst 21085 21081 20875 21174 21176
spec 9123 21042 9124
subst 21080 21082 20876 21177 21178
refl 21076
law 21180
subst 21079 21075 20876 21179 21181
spec 9123 21043 9124
subst 21074 21076 20877 21182 21183
refl 21070
law 21185
subst 21073 21069 20877 21184 21186
spec 9123 21044 9124
subst 21068 21070 20878 21187 21188
refl 21064
law 21190
subst 21067 21063 20878 21189 21191
spec 9123 21045 9124
subst 21062 21064 20879 21192 21193
+ 9349 20217
+ 5 21195
+ 16560 12876
+ 17 21197
= 21198 25
= 21197 1
+ 64 9351
+ 1 21201
+ 1 21202
+ 1 21203
+ 51 21204
+ 51 21205
+ 51 21206
+ 51 21207
+ 51 21208
+ 51 21209
+ 51 21210
+ 51 21211
+ 51 21212
+ 5 21213
+ 6896 16562
+ 5 21215
+ 5 21216
+ 5 21217
+ 51 21218
+ 51 21219
+ 51 21220
+ 51 21221
+ 51 21222
+ 51 21223
+ 51 21224
+ 51 21225
+ 51 21226
+ 17 21227
= 21228 1
+ 5 21212
+ 51 21230
+ 17 21226
+ 51 21232
= 21233 308
= 21232 1
+ 5 21211
+ 51 21236
+ 17 21225
+ 51 21238
= 21239 308
= 21238 1
+ 5 21210
+ 51 21242
+ 17 21224
+ 51 21244
= 21245 308
= 21244 1
+ 5 21209
+ 51 21248
+ 17 21223
+ 51 21250
= 21251 308
= 21250 1
+ 5 21208
+ 51 21254
+ 17 21222
+ 51 21256
= 21257 308
= 21256 1
+ 5 21207
+ 51 21260
+ 17 21221
+ 51 21262
= 21263 308
= 21262 1
+ 5 21206
+ 51 21266
+ 17 21220
+ 51 21268
= 21269 308
= 21268 1
+ 5 21205
+ 51 21272
+ 17 21219
+ 51 21274
= 21275 308
= 21274 1
+ 5 21204
+ 51 21278
+ 17 21218
+ 51 21280
= 21281 308
= 21280 1
+ 5 21203
+ 1 21284
+ 17 21217
+ 5 21286
= 21287 8
= 21286 1
+ 5 21202
+ 1 21290
+ 17 21216
+ 5 21292
= 21293 8
= 21292 1
+ 5 21201
+ 1 21296
+ 17 21215
+ 5 21298
= 21299 8
spec 8715 9351 8721
refl 21297
law 21302
subst 21300 21296 21034 21301 21303
spec 32 21201 9674
subst 21295 21297 21035 21304 21305
refl 21291
law 21307
subst 21294 21290 21035 21306 21308
spec 32 21202 9674
subst 21289 21291 21036 21309 21310
refl 21285
law 21312
subst 21288 21284 21036 21311 21313
spec 32 21203 9674
subst 21283 21285 21037 21314 21315
refl 21279
law 21317
subst 21282 21278 21037 21316 21318
spec 9123 21204 9124
subst 21277 21279 21038 21319 21320
refl 21273
law 21322
subst 21276 21272 21038 21321 21323
spec 9123 21205 9124
subst 21271 21273 21039 21324 21325
refl 21267
law 21327
subst 21270 21266 21039 21326 21328
spec 9123 21206 9124
subst 21265 21267 21040 21329 21330
refl 21261
law 21332
subst 21264 21260 21040 21331 21333
spec 9123 21207 9124
subst 21259 21261 21041 21334 21335
refl 21255
law 21337
subst 21258 21254 21041 21336 21338
spec 9123 21208 9124
subst 21253 21255 21042 21339 21340
refl 21249
law 21342
subst 21252 21248 21042 21341 21343
spec 9123 21209 9124
subst 21247 21249 21043 21344 21345
refl 21243
law 21347
subst 21246 21242 21043 21346 21348
spec 9123 21210 9124
subst 21241 21243 21044 21349 21350
refl 21237
law 21352
subst 21240 21236 21044 21351 21353
spec 9123 21211 9124
subst 21235 21237 21045 21354 21355
refl 21231
law 21357
subst 21234 21230 21045 21356 21358
spec 9123 21212 9124
subst 21229 21231 21046 21359 21360
+ 9348 20217
+ 5 21362
+ 16559 12876
+ 17 21364
= 21365 25
= 21364 1
+ 5 6900
+ 5 21368
+ 5 21369
+ 64 21370
+ 1 21371
+ 1 21372
+ 1 21373
+ 51 21374
+ 51 21375
+ 51 21376
+ 51 21377
+ 51 21378
+ 51 21379
+ 51 21380
+ 51 21381
+ 51 21382
+ 6896 21383
+ 17 12923
+ 17 21385
+ 17 21386
+ 6896 21387
+ 5 21388
+ 5 21389
+ 5 21390
+ 51 21391
+ 51 21392
+ 51 21393
+ 51 21394
+ 51 21395
+ 51 21396
+ 51 21397
+ 51 21398
+ 51 21399
+ 8786 21400
= 21401 1
+ 6896 21382
+ 51 21403
+ 8786 21399
+ 51 21405
= 21406 308
= 21405 1
+ 6896 21381
+ 51 21409
+ 8786 21398
+ 51 21411
= 21412 308
= 21411 1
+ 6896 21380
+ 51 21415
+ 8786 21397
+ 51 21417
= 21418 308
= 21417 1
+ 6896 21379
+ 51 21421
+ 8786 21396
+ 51 21423
= 21424 308
= 21423 1
+ 6896 21378
+ 51 21427
+ 8786 21395
+ 51 21429
= 21430 308
= 21429 1
+ 6896 21377
+ 51 21433
+ 8786 21394
+ 51 21435
= 21436 308
= 21435 1
+ 6896 21376
+ 51 21439
+ 8786 21393
+ 51 21441
= 21442 308
= 21441 1
+ 6896 21375
+ 51 21445
+ 8786 21392
+ 51 21447
= 21448 308
= 21447 1
+ 6896 21374
+ 51 21451
+ 8786 21391
+ 51 21453
= 21454 308
= 21453 1
+ 6896 21373
+ 1 21457
+ 8786 21390
+ 5 21459
= 21460 8
= 21459 1
+ 6896 21372
+ 1 21463
+ 8786 21389
+ 5 21465
= 21466 8
= 21465 1
+ 6896 21371
+ 1 21469
+ 8786 21388
+ 5 21471
= 21472 8
= 21471 1
+ 6896 21370
+ 64 21475
+ 8786 21387
+ 6896 21477
= 21478 8708
= 21477 1
+ 6896 21369
+ 5 21481
+ 8786 21386
+ 17 21483
= 21484 25
= 21483 1
+ 6896 21368
+ 5 21487
+ 8786 21385
+ 17 21489
= 21490 25
spec 17532 6900 17533
refl 21488
law 21493
subst 21491 21487 9349 21492 21494
spec 17532 21368 17533
subst 21486 21488 9350 21495 21496
refl 21482
law 21498
subst 21485 21481 9350 21497 21499
spec 17532 21369 17533
subst 21480 21482 9351 21500 21501
refl 21476
law 21503
subst 21479 21475 9351 21502 21504
spec 17565 21370 17566
subst 21474 21476 21201 21505 21506
refl 21470
law 21508
subst 21473 21469 21201 21507 21509
spec 9637 21371 17577
subst 21468 21470 21202 21510 21511
refl 21464
law 21513
subst 21467 21463 21202 21512 21514
spec 9637 21372 17577
subst 21462 21464 21203 21515 21516
refl 21458
law 21518
subst 21461 21457 21203 21517 21519
spec 9637 21373 17577
subst 21456 21458 21204 21520 21521
refl 21452
law 21523
subst 21455 21451 21204 21522 21524
+ 8786 308
+ 51 9635
= 21526 21527
spec 15347 51 15348
spec 21528 21374 21529
subst 21450 21452 21205 21525 21530
refl 21446
law 21532
subst 21449 21445 21205 21531 21533
spec 21528 21375 21529
subst 21444 21446 21206 21534 21535
refl 21440
law 21537
subst 21443 21439 21206 21536 21538
spec 21528 21376 21529
subst 21438 21440 21207 21539 21540
refl 21434
law 21542
subst 21437 21433 21207 21541 21543
spec 21528 21377 21529
subst 21432 21434 21208 21544 21545
refl 21428
law 21547
subst 21431 21427 21208 21546 21548
spec 21528 21378 21529
subst 21426 21428 21209 21549 21550
refl 21422
law 21552
subst 21425 21421 21209 21551 21553
spec 21528 21379 21529
subst 21420 21422 21210 21554 21555
refl 21416
law 21557
subst 21419 21415 21210 21556 21558
spec 21528 21380 21529
subst 21414 21416 21211 21559 21560
refl 21410
law 21562
subst 21413 21409 21211 21561 21563
spec 21528 21381 21529
subst 21408 21410 21212 21564 21565
refl 21404
law 21567
subst 21407 21403 21212 21566 21568
spec 21528 21382 21529
subst 21402 21404 21213 21569 21570
+ 6900 20217
+ 6896 21572
+ 12923 12876
+ 8786 21574
= 21575 9635
= 21574 1
+ 5 6899
+ 5 21578
+ 5 21579
+ 64 21580
+ 1 21581
+ 1 21582
+ 1 21583
+ 51 21584
+ 51 21585
+ 51 21586
+ 51 21587
+ 51 21588
+ 51 21589
+ 51 21590
+ 51 21591
+ 51 21592
+ 17 21593
+ 17 12922
+ 17 21595
+ 17 21596
+ 6896 21597
+ 5 21598
+ 5 21599
+ 5 21600
+ 51 21601
+ 51 21602
+ 51 21603
+ 51 21604
+ 51 21605
+ 51 21606
+ 51 21607
+ 51 21608
+ 51 21609
+ 107 21610
= 21611 1
+ 17 21592
+ 51 21613
+ 107 21609
+ 51 21615
= 21616 308
= 21615 1
+ 17 21591
+ 51 21619
+ 107 21608
+ 51 21621
= 21622 308
= 21621 1
+ 17 21590
+ 51 21625
+ 107 21607
+ 51 21627
= 21628 308
= 21627 1
+ 17 21589
+ 51 21631
+ 107 21606
+ 51 21633
= 21634 308
= 21633 1
+ 17 21588
+ 51 21637
+ 107 21605
+ 51 21639
= 21640 308
= 21639 1
+ 17 21587
+ 51 21643
+ 107 21604
+ 51 21645
= 21646 308
= 21645 1
+ 17 21586
+ 51 21649
+ 107 21603
+ 51 21651
= 21652 308
= 21651 1
+ 17 21585
+ 51 21655
+ 107 21602
+ 51 21657
= 21658 308
= 21657 1
+ 17 21584
+ 51 21661
+ 107 21601
+ 51 21663
= 21664 308
= 21663 1
+ 17 21583
+ 1 21667
+ 107 21600
+ 5 21669
= 21670 8
= 21669 1
+ 17 21582
+ 1 21673
+ 107 21599
+ 5 21675
= 21676 8
= 21675 1
+ 17 21581
+ 1 21679
+ 107 21598
+ 5 21681
= 21682 8
= 21681 1
+ 17 21580
+ 64 21685
+ 107 21597
+ 6896 21687
= 21688 8708
= 21687 1
+ 17 21579
+ 5 21691
+ 107 21596
+ 17 21693
= 21694 25
= 21693 1
+ 17 21578
+ 5 21697
+ 107 21595
+ 17 21699
= 21700 25
spec 17702 6899 17703
refl 21698
law 21703
subst 21701 21697 21368 21702 21704
spec 17702 21578 17703
subst 21696 21698 21369 21705 21706
refl 21692
law 21708
subst 21695 21691 21369 21707 21709
spec 17702 21579 17703
subst 21690 21692 21370 21710 21711
refl 21686
law 21713
subst 21689 21685 21370 21712 21714
spec 17740 21580 17741
subst 21684 21686 21371 21715 21716
refl 21680
law 21718
subst 21683 21679 21371 21717 21719
spec 8718 21581 17752
subst 21678 21680 21372 21720 21721
refl 21674
law 21723
subst 21677 21673 21372 21722 21724
spec 8718 21582 17752
subst 21672 21674 21373 21725 21726
refl 21668
law 21728
subst 21671 21667 21373 21727 21729
spec 8718 21583 17752
subst 21666 21668 21374 21730 21731
refl 21662
law 21733
subst 21665 21661 21374 21732 21734
+ 107 308
+ 51 108
= 21736 21737
spec 15511 51 15512
spec 21738 21584 21739
subst 21660 21662 21375 21735 21740
refl 21656
law 21742
subst 21659 21655 21375 21741 21743
spec 21738 21585 21739
subst 21654 21656 21376 21744 21745
refl 21650
law 21747
subst 21653 21649 21376 21746 21748
spec 21738 21586 21739
subst 21648 21650 21377 21749 21750
refl 21644
law 21752
subst 21647 21643 21377 21751 21753
spec 21738 21587 21739
subst 21642 21644 21378 21754 21755
refl 21638
law 21757
subst 21641 21637 21378 21756 21758
spec 21738 21588 21739
subst 21636 21638 21379 21759 21760
refl 21632
law 21762
subst 21635 21631 21379 21761 21763
spec 21738 21589 21739
subst 21630 21632 21380 21764 21765
refl 21626
law 21767
subst 21629 21625 21380 21766 21768
spec 21738 21590 21739
subst 21624 21626 21381 21769 21770
refl 21620
law 21772
subst 21623 21619 21381 21771 21773
spec 21738 21591 21739
subst 21618 21620 21382 21774 21775
refl 21614
law 21777
subst 21617 21613 21382 21776 21778
spec 21738 21592 21739
subst 21612 21614 21383 21779 21780
+ 6899 20217
+ 17 21782
+ 12922 12876
+ 107 21784
= 21785 108
= 21784 1
+ 5 6898
+ 5 21788
+ 5 21789
+ 64 21790
+ 1 21791
+ 1 21792
+ 1 21793
+ 51 21794
+ 51 21795
+ 51 21796
+ 51 21797
+ 51 21798
+ 51 21799
+ 51 21800
+ 51 21801
+ 51 21802
+ 17 21803
+ 17 12921
+ 17 21805
+ 17 21806
+ 6896 21807
+ 5 21808
+ 5 21809
+ 5 21810
+ 51 21811
+ 51 21812
+ 51 21813
+ 51 21814
+ 51 21815
+ 51 21816
+ 51 21817
+ 51 21818
+ 51 21819
+ 107 21820
= 21821 1
+ 17 21802
+ 51 21823
+ 107 21819
+ 51 21825
= 21826 308
= 21825 1
+ 17 21801
+ 51 21829
+ 107 21818
+ 51 21831
= 21832 308
= 21831 1
+ 17 21800
+ 51 21835
+ 107 21817
+ 51 21837
= 21838 308
= 21837 1
+ 17 21799
+ 51 21841
+ 107 21816
+ 51 21843
= 21844 308
= 21843 1
+ 17 21798
+ 51 21847
+ 107 21815
+ 51 21849
= 21850 308
= 21849 1
+ 17 21797
+ 51 21853
+ 107 21814
+ 51 21855
= 21856 308
= 21855 1
+ 17 21796
+ 51 21859
+ 107 21813
+ 51 21861
= 21862 308
= 21861 1
+ 17 21795
+ 51 21865
+ 107 21812
+ 51 21867
= 21868 308
= 21867 1
+ 17 21794
+ 51 21871
+ 107 21811
+ 51 21873
= 21874 308
= 21873 1
+ 17 21793
+ 1 21877
+ 107 21810
+ 5 21879
= 21880 8
= 21879 1
+ 17 21792
+ 1 21883
+ 107 21809
+ 5 21885
= 21886 8
= 21885 1
+ 17 21791
+ 1 21889
+ 107 21808
+ 5 21891
= 21892 8
= 21891 1
+ 17 21790
+ 64 21895
+ 107 21807
+ 6896 21897
= 21898 8708
= 21897 1
+ 17 21789
+ 5 21901
+ 107 21806
+ 17 21903
= 21904 25
= 21903 1
+ 17 21788
+ 5 21907
+ 107 21805
+ 17 21909
= 21910 25
spec 17702 6898 17703
refl 21908
law 21913
subst 21911 21907 21578 21912 21914
spec 17702 21788 17703
subst 21906 21908 21579 21915 21916
refl 21902
law 21918
subst 21905 21901 21579 21917 21919
spec 17702 21789 17703
subst 21900 21902 21580 21920 21921
refl 21896
law 21923
subst 21899 21895 21580 21922 21924
spec 17740 21790 17741
subst 21894 21896 21581 21925 21926
refl 21890
law 21928
subst 21893 21889 21581 21927 21929
spec 8718 21791 17752
subst 21888 21890 21582 21930 21931
refl 21884
law 21933
subst 21887 21883 21582 21932 21934
spec 8718 21792 17752
subst 21882 21884 21583 21935 21936
refl 21878
law 21938
subst 21881 21877 21583 21937 21939
spec 8718 21793 17752
subst 21876 21878 21584 21940 21941
refl 21872
law 21943
subst 21875 21871 21584 21942 21944
spec 21738 21794 21739
subst 21870 21872 21585 21945 21946
refl 21866
law 21948
subst 21869 21865 21585 21947 21949
spec 21738 21795 21739
subst 21864 21866 21586 21950 21951
refl 21860
law 21953
subst 21863 21859 21586 21952 21954
spec 21738 21796 21739
subst 21858 21860 21587 21955 21956
refl 21854
law 21958
subst 21857 21853 21587 21957 21959
spec 21738 21797 21739
subst 21852 21854 21588 21960 21961
refl 21848
law 21963
subst 21851 21847 21588 21962 21964
spec 21738 21798 21739
subst 21846 21848 21589 21965 21966
refl 21842
law 21968
subst 21845 21841 21589 21967 21969
spec 21738 21799 21739
subst 21840 21842 21590 21970 21971
refl 21836
law 21973
subst 21839 21835 21590 21972 21974
spec 21738 21800 21739
subst 21834 21836 21591 21975 21976
refl 21830
law 21978
subst 21833 21829 21591 21977 21979
spec 21738 21801 21739
subst 21828 21830 21592 21980 21981
refl 21824
law 21983
subst 21827 21823 21592 21982 21984
spec 21738 21802 21739
subst 21822 21824 21593 21985 21986
+ 6898 20217
+ 17 21988
+ 12921 12876
+ 107 21990
= 21991 108
= 21990 1
+ 64 19262
+ 1 21994
+ 1 21995
+ 1 21996
+ 51 21997
+ 51 21998
+ 51 21999
+ 51 22000
+ 51 22001
+ 51 22002
+ 51 22003
+ 51 22004
+ 51 22005
+ 17 22006
+ 6896 19273
+ 5 22008
+ 5 22009
+ 5 22010
+ 51 22011
+ 51 22012
+ 51 22013
+ 51 22014
+ 51 22015
+ 51 22016
+ 51 22017
+ 51 22018
+ 51 22019
+ 107 22020
= 22021 1
+ 17 22005
+ 51 22023
+ 107 22019
+ 51 22025
= 22026 308
= 22025 1
+ 17 22004
+ 51 22029
+ 107 22018
+ 51 22031
= 22032 308
= 22031 1
+ 17 22003
+ 51 22035
+ 107 22017
+ 51 22037
= 22038 308
= 22037 1
+ 17 22002
+ 51 22041
+ 107 22016
+ 51 22043
= 22044 308
= 22043 1
+ 17 22001
+ 51 22047
+ 107 22015
+ 51 22049
= 22050 308
= 22049 1
+ 17 22000
+ 51 22053
+ 107 22014
+ 51 22055
= 22056 308
= 22055 1
+ 17 21999
+ 51 22059
+ 107 22013
+ 51 22061
= 22062 308
= 22061 1
+ 17 21998
+ 51 22065
+ 107 22012
+ 51 22067
= 22068 308
= 22067 1
+ 17 21997
+ 51 22071
+ 107 22011
+ 51 22073
= 22074 308
= 22073 1
+ 17 21996
+ 1 22077
+ 107 22010
+ 5 22079
= 22080 8
= 22079 1
+ 17 21995
+ 1 22083
+ 107 22009
+ 5 22085
= 22086 8
= 22085 1
+ 17 21994
+ 1 22089
+ 107 22008
+ 5 22091
= 22092 8
= 22091 1
+ 17 19262
+ 64 22095
+ 107 19273
+ 6896 22097
= 22098 8708
= 22097 1
+ 17 19261
+ 5 22101
+ 107 19272
+ 17 22103
= 22104 25
= 22103 1
+ 17 19260
+ 5 22107
+ 107 19271
+ 17 22109
= 22110 25
spec 17702 6897 17703
refl 22108
law 22113
subst 22111 22107 21788 22112 22114
spec 17702 19260 17703
subst 22106 22108 21789 22115 22116
refl 22102
law 22118
subst 22105 22101 21789 22117 22119
spec 17702 19261 17703
subst 22100 22102 21790 22120 22121
refl 22096
law 22123
subst 22099 22095 21790 22122 22124
spec 17740 19262 17741
subst 22094 22096 21791 22125 22126
refl 22090
law 22128
subst 22093 22089 21791 22127 22129
spec 8718 21994 17752
subst 22088 22090 21792 22130 22131
refl 22084
law 22133
subst 22087 22083 21792 22132 22134
spec 8718 21995 17752
subst 22082 22084 21793 22135 22136
refl 22078
law 22138
subst 22081 22077 21793 22137 22139
spec 8718 21996 17752
subst 22076 22078 21794 22140 22141
refl 22072
law 22143
subst 22075 22071 21794 22142 22144
spec 21738 21997 21739
subst 22070 22072 21795 22145 22146
refl 22066
law 22148
subst 22069 22065 21795 22147 22149
spec 21738 21998 21739
subst 22064 22066 21796 22150 22151
refl 22060
law 22153
subst 22063 22059 21796 22152 22154
spec 21738 21999 21739
subst 22058 22060 21797 22155 22156
refl 22054
law 22158
subst 22057 22053 21797 22157 22159
spec 21738 22000 21739
subst 22052 22054 21798 22160 22161
refl 22048
law 22163
subst 22051 22047 21798 22162 22164
spec 21738 22001 21739
subst 22046 22048 21799 22165 22166
refl 22042
law 22168
subst 22045 22041 21799 22167 22169
spec 21738 22002 21739
subst 22040 22042 21800 22170 22171
refl 22036
law 22173
subst 22039 22035 21800 22172 22174
spec 21738 22003 21739
subst 22034 22036 21801 22175 22176
refl 22030
law 22178
subst 22033 22029 21801 22177 22179
spec 21738 22004 21739
subst 22028 22030 21802 22180 22181
refl 22024
law 22183
subst 22027 22023 21802 22182 22184
spec 21738 22005 21739
subst 22022 22024 21803 22185 22186
+ 6897 20217
+ 17 22188
+ 12879 12876
+ 107 22190
= 22191 108
= 22190 1
+ 5 10235
+ 64 22194
+ 1 22195
+ 1 22196
+ 1 22197
+ 51 22198
+ 51 22199
+ 51 22200
+ 51 22201
+ 51 22202
+ 51 22203
+ 51 22204
+ 51 22205
+ 51 22206
+ 17 22207
+ 17 19925
+ 6896 22209
+ 5 22210
+ 5 22211
+ 5 22212
+ 51 22213
+ 51 22214
+ 51 22215
+ 51 22216
+ 51 22217
+ 51 22218
+ 51 22219
+ 51 22220
+ 51 22221
+ 107 22222
= 22223 1
+ 17 22206
+ 51 22225
+ 107 22221
+ 51 22227
= 22228 308
= 22227 1
+ 17 22205
+ 51 22231
+ 107 22220
+ 51 22233
= 22234 308
= 22233 1
+ 17 22204
+ 51 22237
+ 107 22219
+ 51 22239
= 22240 308
= 22239 1
+ 17 22203
+ 51 22243
+ 107 22218
+ 51 22245
= 22246 308
= 22245 1
+ 17 22202
+ 51 22249
+ 107 22217
+ 51 22251
= 22252 308
= 22251 1
+ 17 22201
+ 51 22255
+ 107 22216
+ 51 22257
= 22258 308
= 22257 1
+ 17 22200
+ 51 22261
+ 107 22215
+ 51 22263
= 22264 308
= 22263 1
+ 17 22199
+ 51 22267
+ 107 22214
+ 51 22269
= 22270 308
= 22269 1
+ 17 22198
+ 51 22273
+ 107 22213
+ 51 22275
= 22276 308
= 22275 1
+ 17 22197
+ 1 22279
+ 107 22212
+ 5 22281
= 22282 8
= 22281 1
+ 17 22196
+ 1 22285
+ 107 22211
+ 5 22287
= 22288 8
= 22287 1
+ 17 22195
+ 1 22291
+ 107 22210
+ 5 22293
= 22294 8
= 22293 1
+ 17 22194
+ 64 22297
+ 107 22209
+ 6896 22299
= 22300 8708
= 22299 1
+ 5 19966
+ 17 19968
= 22304 25
refl 22303
law 22306
subst 22305 19966 19261 19982 22307
spec 17702 10235 17703
subst 22302 22303 19262 22308 22309
refl 22298
law 22311
subst 22301 22297 19262 22310 22312
spec 17740 22194 17741
subst 22296 22298 21994 22313 22314
refl 22292
law 22316
subst 22295 22291 21994 22315 22317
spec 8718 22195 17752
subst 22290 22292 21995 22318 22319
refl 22286
law 22321
subst 22289 22285 21995 22320 22322
spec 8718 22196 17752
subst 22284 22286 21996 22323 22324
refl 22280
law 22326
subst 22283 22279 21996 22325 22327
spec 8718 22197 17752
subst 22278 22280 21997 22328 22329
refl 22274
law 22331
subst 22277 22273 21997 22330 22332
spec 21738 22198 21739
subst 22272 22274 21998 22333 22334
refl 22268
law 22336
subst 22271 22267 21998 22335 22337
spec 21738 22199 21739
subst 22266 22268 21999 22338 22339
refl 22262
law 22341
subst 22265 22261 21999 22340 22342
spec 21738 22200 21739
subst 22260 22262 22000 22343 22344
refl 22256
law 22346
subst 22259 22255 22000 22345 22347
spec 21738 22201 21739
subst 22254 22256 22001 22348 22349
refl 22250
law 22351
subst 22253 22249 22001 22350 22352
spec 21738 22202 21739
subst 22248 22250 22002 22353 22354
refl 22244
law 22356
subst 22247 22243 22002 22355 22357
spec 21738 22203 21739
subst 22242 22244 22003 22358 22359
refl 22238
law 22361
subst 22241 22237 22003 22360 22362
spec 21738 22204 21739
subst 22236 22238 22004 22363 22364
refl 22232
law 22366
subst 22235 22231 22004 22365 22367
spec 21738 22205 21739
subst 22230 22232 22005 22368 22369
refl 22226
law 22371
subst 22229 22225 22005 22370 22372
spec 21738 22206 21739
subst 22224 22226 22006 22373 22374
+ 6856 20217
+ 17 22376
+ 12878 12876
+ 107 22378
= 22379 108
= 22378 1
+ 5 10291
+ 64 22382
+ 1 22383
+ 1 22384
+ 1 22385
+ 51 22386
+ 51 22387
+ 51 22388
+ 51 22389
+ 51 22390
+ 51 22391
+ 51 22392
+ 51 22393
+ 51 22394
+ 17 22395
+ 17 2674
+ 17 22397
+ 6896 22398
+ 5 22399
+ 5 22400
+ 5 22401
+ 51 22402
+ 51 22403
+ 51 22404
+ 51 22405
+ 51 22406
+ 51 22407
+ 51 22408
+ 51 22409
+ 51 22410
+ 107 22411
= 22412 1
+ 17 22394
+ 51 22414
+ 107 22410
+ 51 22416
= 22417 308
= 22416 1
+ 17 22393
+ 51 22420
+ 107 22409
+ 51 22422
= 22423 308
= 22422 1
+ 17 22392
+ 51 22426
+ 107 22408
+ 51 22428
= 22429 308
= 22428 1
+ 17 22391
+ 51 22432
+ 107 22407
+ 51 22434
= 22435 308
= 22434 1
+ 17 22390
+ 51 22438
+ 107 22406
+ 51 22440
= 22441 308
= 22440 1
+ 17 22389
+ 51 22444
+ 107 22405
+ 51 22446
= 22447 308
= 22446 1
+ 17 22388
+ 51 22450
+ 107 22404
+ 51 22452
= 22453 308
= 22452 1
+ 17 22387
+ 51 22456
+ 107 22403
+ 51 22458
= 22459 308
= 22458 1
+ 17 22386
+ 51 22462
+ 107 22402
+ 51 22464
= 22465 308
= 22464 1
+ 17 22385
+ 1 22468
+ 107 22401
+ 5 22470
= 22471 8
= 22470 1
+ 17 22384
+ 1 22474
+ 107 22400
+ 5 22476
= 22477 8
= 22476 1
+ 17 22383
+ 1 22480
+ 107 22399
+ 5 22482
= 22483 8
= 22482 1
+ 17 22382
+ 64 22486
+ 107 22398
+ 6896 22488
= 22489 8708
= 22488 1
+ 5 10292
+ 107 22397
+ 17 22493
= 22494 25
= 22493 1
+ 17 20041
= 22497 25
refl 10297
law 22499
subst 22498 10296 10234 20044 22500
spec 17702 377 17703
subst 22496 10297 10235 22501 22502
refl 22492
law 22504
subst 22495 10292 10235 22503 22505
spec 17702 10291 17703
subst 22491 22492 22194 22506 22507
refl 22487
law 22509
subst 22490 22486 22194 22508 22510
spec 17740 22382 17741
subst 22485 22487 22195 22511 22512
refl 22481
law 22514
subst 22484 22480 22195 22513 22515
spec 8718 22383 17752
subst 22479 22481 22196 22516 22517
refl 22475
law 22519
subst 22478 22474 22196 22518 22520
spec 8718 22384 17752
subst 22473 22475 22197 22521 22522
refl 22469
law 22524
subst 22472 22468 22197 22523 22525
spec 8718 22385 17752
subst 22467 22469 22198 22526 22527
refl 22463
law 22529
subst 22466 22462 22198 22528 22530
spec 21738 22386 21739
subst 22461 22463 22199 22531 22532
refl 22457
law 22534
subst 22460 22456 22199 22533 22535
spec 21738 22387 21739
subst 22455 22457 22200 22536 22537
refl 22451
law 22539
subst 22454 22450 22200 22538 22540
spec 21738 22388 21739
subst 22449 22451 22201 22541 22542
refl 22445
law 22544
subst 22448 22444 22201 22543 22545
spec 21738 22389 21739
subst 22443 22445 22202 22546 22547
refl 22439
law 22549
subst 22442 22438 22202 22548 22550
spec 21738 22390 21739
subst 22437 22439 22203 22551 22552
refl 22433
law 22554
subst 22436 22432 22203 22553 22555
spec 21738 22391 21739
subst 22431 22433 22204 22556 22557
refl 22427
law 22559
subst 22430 22426 22204 22558 22560
spec 21738 22392 21739
subst 22425 22427 22205 22561 22562
refl 22421
law 22564
subst 22424 22420 22205 22563 22565
spec 21738 22393 21739
subst 22419 22421 22206 22566 22567
refl 22415
law 22569
subst 22418 22414 22206 22568 22570
spec 21738 22394 21739
subst 22413 22415 22207 22571 22572
+ 17 20217
+ 17 22574
+ 107 12876
+ 107 22576
= 22577 108
= 22576 1
+ 17 20216
+ 51 22580
+ 107 12875
+ 51 22582
= 22583 308
= 22582 1
+ 17 20215
+ 51 22586
+ 107 12874
+ 51 22588
= 22589 308
= 22588 1
+ 17 20214
+ 51 22592
+ 107 12873
+ 51 22594
= 22595 308
= 22594 1
+ 17 20213
+ 51 22598
+ 107 12872
+ 51 22600
= 22601 308
= 22600 1
+ 17 20212
+ 51 22604
+ 107 12871
+ 51 22606
= 22607 308
= 22606 1
+ 17 20211
+ 51 22610
+ 107 12870
+ 51 22612
= 22613 308
= 22612 1
+ 17 20210
+ 51 22616
+ 107 12869
+ 51 22618
= 22619 308
= 22618 1
+ 17 20209
+ 51 22622
+ 107 12868
+ 51 22624
= 22625 308
= 22624 1
+ 17 20208
+ 51 22628
+ 107 12867
+ 51 22630
= 22631 308
= 22630 1
+ 17 9784
+ 1 22634
+ 107 9788
+ 5 22636
= 22637 8
= 22636 1
+ 17 9783
+ 1 22640
+ 107 9787
+ 5 22642
= 22643 8
= 22642 1
+ 17 8805
+ 1 22646
+ 107 9786
+ 5 22648
= 22649 8
= 22648 1
+ 17 3625
+ 64 22652
+ 107 6897
+ 6896 22654
= 22655 8708
= 22654 1
+ 5 10307
+ 107 6856
+ 17 22659
= 22660 25
= 22659 1
+ 17 12800
= 22663 25
refl 10312
law 22665
subst 22664 18 377 20155 22666
spec 17702 5 17703
subst 22662 10312 10291 22667 22668
refl 22658
law 22670
subst 22661 10307 10291 22669 22671
spec 17702 3624 17703
subst 22657 22658 22382 22672 22673
refl 22653
law 22675
subst 22656 22652 22382 22674 22676
spec 17740 3625 17741
subst 22651 22653 22383 22677 22678
refl 22647
law 22680
subst 22650 22646 22383 22679 22681
spec 8718 8805 17752
subst 22645 22647 22384 22682 22683
refl 22641
law 22685
subst 22644 22640 22384 22684 22686
spec 8718 9783 17752
subst 22639 22641 22385 22687 22688
refl 22635
law 22690
subst 22638 22634 22385 22689 22691
spec 8718 9784 17752
subst 22633 22635 22386 22692 22693
refl 22629
law 22695
subst 22632 22628 22386 22694 22696
spec 21738 20208 21739
subst 22627 22629 22387 22697 22698
refl 22623
law 22700
subst 22626 22622 22387 22699 22701
spec 21738 20209 21739
subst 22621 22623 22388 22702 22703
refl 22617
law 22705
subst 22620 22616 22388 22704 22706
spec 21738 20210 21739
subst 22615 22617 22389 22707 22708
refl 22611
law 22710
subst 22614 22610 22389 22709 22711
spec 21738 20211 21739
subst 22609 22611 22390 22712 22713
refl 22605
law 22715
subst 22608 22604 22390 22714 22716
spec 21738 20212 21739
subst 22603 22605 22391 22717 22718
refl 22599
law 22720
subst 22602 22598 22391 22719 22721
spec 21738 20213 21739
subst 22597 22599 22392 22722 22723
refl 22593
law 22725
subst 22596 22592 22392 22724 22726
spec 21738 20214 21739
subst 22591 22593 22393 22727 22728
refl 22587
law 22730
subst 22590 22586 22393 22729 22731
spec 21738 20215 21739
subst 22585 22587 22394 22732 22733
refl 22581
law 22735
subst 22584 22580 22394 22734 22736
spec 21738 20216 21739
subst 22579 22581 22395 22737 22738
refl 22575
law 22740
subst 22578 22574 22395 22739 22741
spec 15566 20217 15572
subst 22381 22575 22396 22742 22743
subst 22381 22396 22207 22573 22744
refl 22377
law 22746
subst 22380 22376 22207 22745 22747
spec 15581 20217 15582
subst 22193 22377 22208 22748 22749
subst 22193 22208 22006 22375 22750
refl 22189
law 22752
subst 22192 22188 22006 22751 22753
spec 18578 20217 18579
subst 21993 22189 22007 22754 22755
subst 21993 22007 21803 22187 22756
refl 21989
law 22758
subst 21992 21988 21803 22757 22759
spec 18588 20217 18589
subst 21787 21989 21804 22760 22761
subst 21787 21804 21593 21987 22762
refl 21783
law 22764
subst 21786 21782 21593 22763 22765
spec 18598 20217 18599
subst 21577 21783 21594 22766 22767
subst 21577 21594 21383 21781 22768
refl 21573
law 22770
subst 21576 21572 21383 22769 22771
spec 18608 20217 18609
subst 21367 21573 21384 22772 22773
subst 21367 21384 21213 21571 22774
refl 21363
law 22776
subst 21366 21362 21213 22775 22777
spec 18618 20217 18619
subst 21200 21363 21214 22778 22779
subst 21200 21214 21046 21361 22780
refl 21196
law 22782
subst 21199 21195 21046 22781 22783
spec 18628 20217 18629
subst 21033 21196 21047 22784 22785
subst 21033 21047 20879 21194 22786
refl 21029
law 22788
subst 21032 21028 20879 22787 22789
spec 18638 20217 18639
subst 20866 21029 20880 22790 22791
subst 20866 20880 20708 21027 22792
refl 20862
law 22794
subst 20865 20861 20708 22793 22795
+ 20219 1
+ 2971 18636
= 22797 22798
spec 15596 9351 15597
spec 22799 20217 22800
subst 20695 20862 20709 22796 22801
subst 20695 20709 20589 20860 22802
refl 20691
law 22804
subst 20694 20690 20589 22803 22805
+ 20220 1
+ 5 22797
= 22807 22808
spec 22 20186 5867
spec 22809 20217 22810
subst 20580 20691 20590 22806 22811
subst 20580 20590 20474 20689 22812
refl 20576
law 22814
subst 20579 20575 20474 22813 22815
+ 20221 1
+ 5 22807
= 22817 22818
spec 22 20187 5867
spec 22819 20217 22820
subst 20465 20576 20475 22816 22821
subst 20465 20475 20359 20574 22822
refl 20461
law 22824
subst 20464 20460 20359 22823 22825
+ 20222 1
+ 5 22817
= 22827 22828
spec 22 20188 5867
spec 22829 20217 22830
subst 20350 20461 20360 22826 22831
subst 20350 20360 16527 20459 22832
refl 20346
law 22834
subst 20349 20345 16527 22833 22835
+ 20223 1
+ 51 22827
= 22837 22838
spec 4025 20189 4026
spec 22839 20217 22840
subst 20344 20346 16528 22836 22841
refl 20340
law 22843
subst 20343 20339 16528 22842 22844
+ 20224 1
+ 51 22837
= 22846 22847
spec 4025 20190 4026
spec 22848 20217 22849
subst 20338 20340 16529 22845 22850
refl 20334
law 22852
subst 20337 20333 16529 22851 22853
+ 20225 1
+ 51 22846
= 22855 22856
spec 4025 20191 4026
spec 22857 20217 22858
subst 20332 20334 16530 22854 22859
refl 20328
law 22861
subst 20331 20327 16530 22860 22862
+ 20226 1
+ 51 22855
= 22864 22865
spec 4025 20192 4026
spec 22866 20217 22867
subst 20326 20328 16531 22863 22868
refl 20322
law 22870
subst 20325 20321 16531 22869 22871
+ 20227 1
+ 51 22864
= 22873 22874
spec 4025 20193 4026
spec 22875 20217 22876
subst 20320 20322 16532 22872 22877
refl 20316
law 22879
subst 20319 20315 16532 22878 22880
+ 20228 1
+ 51 22873
= 22882 22883
spec 4025 20194 4026
spec 22884 20217 22885
subst 20314 20316 16533 22881 22886
refl 20310
law 22888
subst 20313 20309 16533 22887 22889
+ 20229 1
+ 51 22882
= 22891 22892
spec 4025 20195 4026
spec 22893 20217 22894
subst 20308 20310 16534 22890 22895
refl 20304
law 22897
subst 20307 20303 16534 22896 22898
+ 20230 1
+ 51 22891
= 22900 22901
spec 4025 20196 4026
spec 22902 20217 22903
subst 20302 20304 16535 22899 22904
refl 20298
law 22906
subst 20301 20297 16535 22905 22907
+ 20231 1
+ 51 22900
= 22909 22910
spec 4025 20197 4026
spec 22911 20217 22912
subst 20296 20298 16536 22908 22913
refl 20292
law 22915
subst 20295 20291 16536 22914 22916
+ 20232 1
+ 51 22909
= 22918 22919
spec 4025 20198 4026
spec 22920 20217 22921
subst 20290 20292 16537 22917 22922
refl 20286
law 22924
subst 20289 20285 16537 22923 22925
+ 20233 1
+ 51 22918
= 22927 22928
spec 4025 20199 4026
spec 22929 20217 22930
subst 20284 20286 16538 22926 22931
refl 20280
law 22933
subst 20283 20279 16538 22932 22934
+ 20234 1
+ 51 22927
= 22936 22937
spec 4025 20200 4026
spec 22938 20217 22939
subst 20278 20280 16539 22935 22940
refl 20274
law 22942
subst 20277 20273 16539 22941 22943
+ 20235 1
+ 51 22936
= 22945 22946
spec 4025 20201 4026
spec 22947 20217 22948
subst 20272 20274 16540 22944 22949
refl 20268
law 22951
subst 20271 20267 16540 22950 22952
+ 20236 1
+ 51 22945
= 22954 22955
spec 4025 20202 4026
spec 22956 20217 22957
subst 20266 20268 16541 22953 22958
refl 20262
law 22960
subst 20265 20261 16541 22959 22961
+ 20237 1
+ 51 22954
= 22963 22964
spec 4025 20203 4026
spec 22965 20217 22966
subst 20260 20262 16542 22962 22967
refl 20256
law 22969
subst 20259 20255 16542 22968 22970
+ 20238 1
+ 51 22963
= 22972 22973
spec 4025 20204 4026
spec 22974 20217 22975
subst 20254 20256 16543 22971 22976
refl 20250
law 22978
subst 20253 20249 16543 22977 22979
+ 20239 1
+ 51 22972
= 22981 22982
spec 4025 20205 4026
spec 22983 20217 22984
subst 20248 20250 16544 22980 22985
refl 20244
law 22987
subst 20247 20243 16544 22986 22988
+ 20240 1
+ 51 22981
= 22990 22991
spec 4025 20206 4026
spec 22992 20217 22993
subst 20242 20244 16545 22989 22994
+ 20207 12782
+ 20240 12779
= 22997 22990
= 12779 1
* 3587 3581
= 16136 1
+ 51 9784
+ 51 23002
+ 51 23003
+ 51 23004
+ 51 23005
+ 51 23006
+ 3581 23007
= 16147 1
+ 3580 23007
+ 51 23010
= 16157 308
= 16156 1
+ 308 23007
+ 51 23014
= 16163 308
= 16162 1
+ 1 23007
+ 51 23018
= 16169 308
= 16168 1
+ 1 23006
+ 51 23022
= 16175 308
= 16174 1
+ 1 23005
+ 51 23026
= 16181 308
= 16180 1
+ 1 23004
+ 51 23030
= 16187 308
= 16186 1
+ 1 23003
+ 51 23034
= 16193 308
= 16192 1
+ 1 23002
+ 51 23038
= 16199 308
spec 3871 9784 3873
refl 23039
law 23042
subst 23040 23038 20209 23041 23043
spec 3871 23002 3873
subst 23037 23039 20210 23044 23045
refl 23035
law 23047
subst 23036 23034 20210 23046 23048
spec 3871 23003 3873
subst 23033 23035 20211 23049 23050
refl 23031
law 23052
subst 23032 23030 20211 23051 23053
spec 3871 23004 3873
subst 23029 23031 20212 23054 23055
refl 23027
law 23057
subst 23028 23026 20212 23056 23058
spec 3871 23005 3873
subst 23025 23027 20213 23059 23060
refl 23023
law 23062
subst 23024 23022 20213 23061 23063
spec 3871 23006 3873
subst 23021 23023 20214 23064 23065
refl 23019
law 23067
subst 23020 23018 20214 23066 23068
spec 4024 23007 4027
subst 23017 23019 20215 23069 23070
refl 23015
law 23072
subst 23016 23014 20215 23071 23073
spec 4035 23007 4036
subst 23013 23015 20216 23074 23075
refl 23011
law 23077
subst 23012 23010 20216 23076 23078
spec 4044 23007 4045
subst 23009 23011 20217 23079 23080
* 3586 3581
+ 5138 23082
= 16245 1
+ 3581 23082
= 16249 4042
= 16244 1
+ 51 9783
+ 51 23088
+ 51 23089
+ 3581 23090
= 16256 1
+ 3580 23090
+ 51 23093
= 16263 308
= 16262 1
+ 308 23090
+ 51 23097
= 16269 308
= 16268 1
+ 1 23090
+ 51 23101
= 16275 308
= 16274 1
+ 1 23089
+ 51 23105
= 16281 308
= 16280 1
+ 1 23088
+ 51 23109
= 16287 308
spec 3871 9783 3873
refl 23110
law 23113
subst 23111 23109 23002 23112 23114
spec 3871 23088 3873
subst 23108 23110 23003 23115 23116
refl 23106
law 23118
subst 23107 23105 23003 23117 23119
spec 3871 23089 3873
subst 23104 23106 23004 23120 23121
refl 23102
law 23123
subst 23103 23101 23004 23122 23124
spec 4024 23090 4027
subst 23100 23102 23005 23125 23126
refl 23098
law 23128
subst 23099 23097 23005 23127 23129
spec 4035 23090 4036
subst 23096 23098 23006 23130 23131
refl 23094
law 23133
subst 23095 23093 23006 23132 23134
spec 4044 23090 4045
subst 23092 23094 23007 23135 23136
* 3146 3581
+ 5138 23138
= 16318 1
+ 3581 23138
= 16322 4042
= 16317 1
+ 3581 8805
= 16326 1
+ 3580 8805
+ 51 23146
= 16330 308
= 16329 1
+ 308 8805
+ 51 23150
= 16336 308
spec 4024 8805 4027
refl 23151
law 23154
subst 23152 23150 23088 23153 23155
spec 4035 8805 4036
subst 23149 23151 23089 23156 23157
refl 23147
law 23159
subst 23148 23146 23089 23158 23160
spec 4044 8805 4045
subst 23145 23147 23090 23161 23162
+ 5138 8809
= 16351 1
+ 3581 8809
= 16355 4042
refl 23166
law 23168
subst 23167 8809 8805 8901 23169
= 16351 8905
refl 23164
law 23172
subst 23171 5138 3581 5211 23173
subst 23165 23166 23144 23170 23174
spec 12077 3581 12078
subst 23143 23164 23144 23175 23176
subst 23143 23144 23090 23163 23177
refl 23141
law 23179
subst 23142 23138 23090 23178 23180
+ 1 16317
= 16318 23182
refl 23139
law 23184
subst 23183 5138 3581 5211 23185
subst 23140 23141 23091 23181 23186
spec 12093 3581 12094
subst 23087 23139 23091 23187 23188
subst 23087 23091 23007 23137 23189
refl 23085
law 23191
subst 23086 23082 23007 23190 23192
+ 1 16244
= 16245 23194
refl 23083
law 23196
subst 23195 5138 3581 5211 23197
subst 23084 23085 23008 23193 23198
spec 12109 3581 12110
subst 23001 23083 23008 23199 23200
subst 23001 23008 20217 23081 23201
* 3587 12633
= 16469 12107
refl 23203
law 23205
subst 23204 12633 3581 16129 23206
= 12779 16133
refl 12782
law 23209
subst 23208 12767 3587 16477 23210
subst 22999 23203 23000 23207 23211
subst 22999 23000 20217 23202 23212
refl 22996
law 23214
subst 22998 12782 20217 23213 23215
+ 1 12779
= 12794 23217
= 12793 1
+ 1 15478
+ 1 23220
+ 1 23221
+ 51 23222
+ 51 23223
+ 51 23224
+ 51 23225
+ 51 23226
+ 51 23227
+ 51 23228
+ 51 23229
+ 51 23230
+ 12876 23231
+ 5 15482
+ 5 23233
+ 5 23234
+ 51 23235
+ 51 23236
+ 51 23237
+ 51 23238
+ 51 23239
+ 51 23240
+ 51 23241
+ 51 23242
+ 51 23243
+ 12892 23244
= 23245 1
+ 12875 23231
+ 51 23247
+ 12891 23244
+ 51 23249
= 23250 308
= 23249 1
+ 12874 23231
+ 51 23253
+ 12890 23244
+ 51 23255
= 23256 308
= 23255 1
+ 12873 23231
+ 51 23259
+ 12889 23244
+ 51 23261
= 23262 308
= 23261 1
+ 12872 23231
+ 51 23265
+ 12888 23244
+ 51 23267
= 23268 308
= 23267 1
+ 12871 23231
+ 51 23271
+ 12887 23244
+ 51 23273
= 23274 308
= 23273 1
+ 12870 23231
+ 51 23277
+ 12886 23244
+ 51 23279
= 23280 308
= 23279 1
+ 12869 23231
+ 51 23283
+ 12885 23244
+ 51 23285
= 23286 308
= 23285 1
+ 12868 23231
+ 51 23289
+ 12884 23244
+ 51 23291
= 23292 308
= 23291 1
+ 12867 23231
+ 51 23295
+ 12883 23244
+ 51 23297
= 23298 308
= 23297 1
+ 3155 9350
+ 1 23301
+ 1 23302
+ 1 23303
+ 51 23304
+ 51 23305
+ 51 23306
+ 51 23307
+ 51 23308
+ 51 23309
+ 51 23310
+ 51 23311
+ 51 23312
+ 5 23313
+ 2971 16561
+ 5 23315
+ 5 23316
+ 5 23317
+ 51 23318
+ 51 23319
+ 51 23320
+ 51 23321
+ 51 23322
+ 51 23323
+ 51 23324
+ 51 23325
+ 51 23326
+ 17 23327
= 23328 1
+ 5 23312
+ 51 23330
+ 17 23326
+ 51 23332
= 23333 308
= 23332 1
+ 5 23311
+ 51 23336
+ 17 23325
+ 51 23338
= 23339 308
= 23338 1
+ 5 23310
+ 51 23342
+ 17 23324
+ 51 23344
= 23345 308
= 23344 1
+ 5 23309
+ 51 23348
+ 17 23323
+ 51 23350
= 23351 308
= 23350 1
+ 5 23308
+ 51 23354
+ 17 23322
+ 51 23356
= 23357 308
= 23356 1
+ 5 23307
+ 51 23360
+ 17 23321
+ 51 23362
= 23363 308
= 23362 1
+ 5 23306
+ 51 23366
+ 17 23320
+ 51 23368
= 23369 308
= 23368 1
+ 5 23305
+ 51 23372
+ 17 23319
+ 51 23374
= 23375 308
= 23374 1
+ 5 23304
+ 51 23378
+ 17 23318
+ 51 23380
= 23381 308
= 23380 1
+ 5 23303
+ 1 23384
+ 17 23317
+ 5 23386
= 23387 8
= 23386 1
+ 5 23302
+ 1 23390
+ 17 23316
+ 5 23392
= 23393 8
= 23392 1
+ 5 23301
+ 1 23396
+ 17 23315
+ 5 23398
= 23399 8
spec 14708 9350 14709
refl 23397
law 23402
subst 23400 23396 20186 23401 23403
spec 32 23301 9674
subst 23395 23397 20187 23404 23405
refl 23391
law 23407
subst 23394 23390 20187 23406 23408
spec 32 23302 9674
subst 23389 23391 20188 23409 23410
refl 23385
law 23412
subst 23388 23384 20188 23411 23413
spec 32 23303 9674
subst 23383 23385 20189 23414 23415
refl 23379
law 23417
subst 23382 23378 20189 23416 23418
spec 9123 23304 9124
subst 23377 23379 20190 23419 23420
refl 23373
law 23422
subst 23376 23372 20190 23421 23423
spec 9123 23305 9124
subst 23371 23373 20191 23424 23425
refl 23367
law 23427
subst 23370 23366 20191 23426 23428
spec 9123 23306 9124
subst 23365 23367 20192 23429 23430
refl 23361
law 23432
subst 23364 23360 20192 23431 23433
spec 9123 23307 9124
subst 23359 23361 20193 23434 23435
refl 23355
law 23437
subst 23358 23354 20193 23436 23438
spec 9123 23308 9124
subst 23353 23355 20194 23439 23440
refl 23349
law 23442
subst 23352 23348 20194 23441 23443
spec 9123 23309 9124
subst 23347 23349 20195 23444 23445
refl 23343
law 23447
subst 23346 23342 20195 23446 23448
spec 9123 23310 9124
subst 23341 23343 20196 23449 23450
refl 23337
law 23452
subst 23340 23336 20196 23451 23453
spec 9123 23311 9124
subst 23335 23337 20197 23454 23455
refl 23331
law 23457
subst 23334 23330 20197 23456 23458
spec 9123 23312 9124
subst 23329 23331 20198 23459 23460
+ 9788 23231
+ 5 23462
+ 12882 23244
+ 17 23464
= 23465 25
= 23464 1
+ 3155 9349
+ 1 23468
+ 1 23469
+ 1 23470
+ 51 23471
+ 51 23472
+ 51 23473
+ 51 23474
+ 51 23475
+ 51 23476
+ 51 23477
+ 51 23478
+ 51 23479
+ 5 23480
+ 2971 16560
+ 5 23482
+ 5 23483
+ 5 23484
+ 51 23485
+ 51 23486
+ 51 23487
+ 51 23488
+ 51 23489
+ 51 23490
+ 51 23491
+ 51 23492
+ 51 23493
+ 17 23494
= 23495 1
+ 5 23479
+ 51 23497
+ 17 23493
+ 51 23499
= 23500 308
= 23499 1
+ 5 23478
+ 51 23503
+ 17 23492
+ 51 23505
= 23506 308
= 23505 1
+ 5 23477
+ 51 23509
+ 17 23491
+ 51 23511
= 23512 308
= 23511 1
+ 5 23476
+ 51 23515
+ 17 23490
+ 51 23517
= 23518 308
= 23517 1
+ 5 23475
+ 51 23521
+ 17 23489
+ 51 23523
= 23524 308
= 23523 1
+ 5 23474
+ 51 23527
+ 17 23488
+ 51 23529
= 23530 308
= 23529 1
+ 5 23473
+ 51 23533
+ 17 23487
+ 51 23535
= 23536 308
= 23535 1
+ 5 23472
+ 51 23539
+ 17 23486
+ 51 23541
= 23542 308
= 23541 1
+ 5 23471
+ 51 23545
+ 17 23485
+ 51 23547
= 23548 308
= 23547 1
+ 5 23470
+ 1 23551
+ 17 23484
+ 5 23553
= 23554 8
= 23553 1
+ 5 23469
+ 1 23557
+ 17 23483
+ 5 23559
= 23560 8
= 23559 1
+ 5 23468
+ 1 23563
+ 17 23482
+ 5 23565
= 23566 8
spec 14708 9349 14709
refl 23564
law 23569
subst 23567 23563 23301 23568 23570
spec 32 23468 9674
subst 23562 23564 23302 23571 23572
refl 23558
law 23574
subst 23561 23557 23302 23573 23575
spec 32 23469 9674
subst 23556 23558 23303 23576 23577
refl 23552
law 23579
subst 23555 23551 23303 23578 23580
spec 32 23470 9674
subst 23550 23552 23304 23581 23582
refl 23546
law 23584
subst 23549 23545 23304 23583 23585
spec 9123 23471 9124
subst 23544 23546 23305 23586 23587
refl 23540
law 23589
subst 23543 23539 23305 23588 23590
spec 9123 23472 9124
subst 23538 23540 23306 23591 23592
refl 23534
law 23594
subst 23537 23533 23306 23593 23595
spec 9123 23473 9124
subst 23532 23534 23307 23596 23597
refl 23528
law 23599
subst 23531 23527 23307 23598 23600
spec 9123 23474 9124
subst 23526 23528 23308 23601 23602
refl 23522
law 23604
subst 23525 23521 23308 23603 23605
spec 9123 23475 9124
subst 23520 23522 23309 23606 23607
refl 23516
law 23609
subst 23519 23515 23309 23608 23610
spec 9123 23476 9124
subst 23514 23516 23310 23611 23612
refl 23510
law 23614
subst 23513 23509 23310 23613 23615
spec 9123 23477 9124
subst 23508 23510 23311 23616 23617
refl 23504
law 23619
subst 23507 23503 23311 23618 23620
spec 9123 23478 9124
subst 23502 23504 23312 23621 23622
refl 23498
law 23624
subst 23501 23497 23312 23623 23625
spec 9123 23479 9124
subst 23496 23498 23313 23626 23627
+ 9787 23231
+ 5 23629
+ 12881 23244
+ 17 23631
= 23632 25
= 23631 1
+ 3155 9348
+ 1 23635
+ 1 23636
+ 1 23637
+ 51 23638
+ 51 23639
+ 51 23640
+ 51 23641
+ 51 23642
+ 51 23643
+ 51 23644
+ 51 23645
+ 51 23646
+ 5 23647
+ 2971 16559
+ 5 23649
+ 5 23650
+ 5 23651
+ 51 23652
+ 51 23653
+ 51 23654
+ 51 23655
+ 51 23656
+ 51 23657
+ 51 23658
+ 51 23659
+ 51 23660
+ 17 23661
= 23662 1
+ 5 23646
+ 51 23664
+ 17 23660
+ 51 23666
= 23667 308
= 23666 1
+ 5 23645
+ 51 23670
+ 17 23659
+ 51 23672
= 23673 308
= 23672 1
+ 5 23644
+ 51 23676
+ 17 23658
+ 51 23678
= 23679 308
= 23678 1
+ 5 23643
+ 51 23682
+ 17 23657
+ 51 23684
= 23685 308
= 23684 1
+ 5 23642
+ 51 23688
+ 17 23656
+ 51 23690
= 23691 308
= 23690 1
+ 5 23641
+ 51 23694
+ 17 23655
+ 51 23696
= 23697 308
= 23696 1
+ 5 23640
+ 51 23700
+ 17 23654
+ 51 23702
= 23703 308
= 23702 1
+ 5 23639
+ 51 23706
+ 17 23653
+ 51 23708
= 23709 308
= 23708 1
+ 5 23638
+ 51 23712
+ 17 23652
+ 51 23714
= 23715 308
= 23714 1
+ 5 23637
+ 1 23718
+ 17 23651
+ 5 23720
= 23721 8
= 23720 1
+ 5 23636
+ 1 23724
+ 17 23650
+ 5 23726
= 23727 8
= 23726 1
+ 5 23635
+ 1 23730
+ 17 23649
+ 5 23732
= 23733 8
spec 14708 9348 14709
refl 23731
law 23736
subst 23734 23730 23468 23735 23737
spec 32 23635 9674
subst 23729 23731 23469 23738 23739
refl 23725
law 23741
subst 23728 23724 23469 23740 23742
spec 32 23636 9674
subst 23723 23725 23470 23743 23744
refl 23719
law 23746
subst 23722 23718 23470 23745 23747
spec 32 23637 9674
subst 23717 23719 23471 23748 23749
refl 23713
law 23751
subst 23716 23712 23471 23750 23752
spec 9123 23638 9124
subst 23711 23713 23472 23753 23754
refl 23707
law 23756
subst 23710 23706 23472 23755 23757
spec 9123 23639 9124
subst 23705 23707 23473 23758 23759
refl 23701
law 23761
subst 23704 23700 23473 23760 23762
spec 9123 23640 9124
subst 23699 23701 23474 23763 23764
refl 23695
law 23766
subst 23698 23694 23474 23765 23767
spec 9123 23641 9124
subst 23693 23695 23475 23768 23769
refl 23689
law 23771
subst 23692 23688 23475 23770 23772
spec 9123 23642 9124
subst 23687 23689 23476 23773 23774
refl 23683
law 23776
subst 23686 23682 23476 23775 23777
spec 9123 23643 9124
subst 23681 23683 23477 23778 23779
refl 23677
law 23781
subst 23680 23676 23477 23780 23782
spec 9123 23644 9124
subst 23675 23677 23478 23783 23784
refl 23671
law 23786
subst 23674 23670 23478 23785 23787
spec 9123 23645 9124
subst 23669 23671 23479 23788 23789
refl 23665
law 23791
subst 23668 23664 23479 23790 23792
spec 9123 23646 9124
subst 23663 23665 23480 23793 23794
+ 9786 23231
+ 5 23796
+ 12880 23244
+ 17 23798
= 23799 25
= 23798 1
+ 1 15479
+ 1 23802
+ 1 23803
+ 51 23804
+ 51 23805
+ 51 23806
+ 51 23807
+ 51 23808
+ 51 23809
+ 51 23810
+ 51 23811
+ 51 23812
+ 6896 23813
+ 5 15483
+ 5 23815
+ 5 23816
+ 51 23817
+ 51 23818
+ 51 23819
+ 51 23820
+ 51 23821
+ 51 23822
+ 51 23823
+ 51 23824
+ 51 23825
+ 8786 23826
= 23827 1
+ 6896 23812
+ 51 23829
+ 8786 23825
+ 51 23831
= 23832 308
= 23831 1
+ 6896 23811
+ 51 23835
+ 8786 23824
+ 51 23837
= 23838 308
= 23837 1
+ 6896 23810
+ 51 23841
+ 8786 23823
+ 51 23843
= 23844 308
= 23843 1
+ 6896 23809
+ 51 23847
+ 8786 23822
+ 51 23849
= 23850 308
= 23849 1
+ 6896 23808
+ 51 23853
+ 8786 23821
+ 51 23855
= 23856 308
= 23855 1
+ 6896 23807
+ 51 23859
+ 8786 23820
+ 51 23861
= 23862 308
= 23861 1
+ 6896 23806
+ 51 23865
+ 8786 23819
+ 51 23867
= 23868 308
= 23867 1
+ 6896 23805
+ 51 23871
+ 8786 23818
+ 51 23873
= 23874 308
= 23873 1
+ 6896 23804
+ 51 23877
+ 8786 23817
+ 51 23879
= 23880 308
= 23879 1
+ 6896 23803
+ 1 23883
+ 8786 23816
+ 5 23885
= 23886 8
= 23885 1
+ 6896 23802
+ 1 23889
+ 8786 23815
+ 5 23891
= 23892 8
= 23891 1
+ 6896 15479
+ 1 23895
+ 8786 15483
+ 5 23897
= 23898 8
spec 15341 6900 15349
refl 23896
law 23901
subst 23899 23895 23635 23900 23902
spec 9637 15479 17577
subst 23894 23896 23636 23903 23904
refl 23890
law 23906
subst 23893 23889 23636 23905 23907
spec 9637 23802 17577
subst 23888 23890 23637 23908 23909
refl 23884
law 23911
subst 23887 23883 23637 23910 23912
spec 9637 23803 17577
subst 23882 23884 23638 23913 23914
refl 23878
law 23916
subst 23881 23877 23638 23915 23917
spec 21528 23804 21529
subst 23876 23878 23639 23918 23919
refl 23872
law 23921
subst 23875 23871 23639 23920 23922
spec 21528 23805 21529
subst 23870 23872 23640 23923 23924
refl 23866
law 23926
subst 23869 23865 23640 23925 23927
spec 21528 23806 21529
subst 23864 23866 23641 23928 23929
refl 23860
law 23931
subst 23863 23859 23641 23930 23932
spec 21528 23807 21529
subst 23858 23860 23642 23933 23934
refl 23854
law 23936
subst 23857 23853 23642 23935 23937
spec 21528 23808 21529
subst 23852 23854 23643 23938 23939
refl 23848
law 23941
subst 23851 23847 23643 23940 23942
spec 21528 23809 21529
subst 23846 23848 23644 23943 23944
refl 23842
law 23946
subst 23845 23841 23644 23945 23947
spec 21528 23810 21529
subst 23840 23842 23645 23948 23949
refl 23836
law 23951
subst 23839 23835 23645 23950 23952
spec 21528 23811 21529
subst 23834 23836 23646 23953 23954
refl 23830
law 23956
subst 23833 23829 23646 23955 23957
spec 21528 23812 21529
subst 23828 23830 23647 23958 23959
+ 6897 23231
+ 6896 23961
+ 12879 23244
+ 8786 23963
= 23964 9635
= 23963 1
+ 1 15621
+ 1 23967
+ 1 23968
+ 51 23969
+ 51 23970
+ 51 23971
+ 51 23972
+ 51 23973
+ 51 23974
+ 51 23975
+ 51 23976
+ 51 23977
+ 17 23978
+ 2971 12922
+ 5 23980
+ 5 23981
+ 5 23982
+ 51 23983
+ 51 23984
+ 51 23985
+ 51 23986
+ 51 23987
+ 51 23988
+ 51 23989
+ 51 23990
+ 51 23991
+ 107 23992
= 23993 1
+ 17 23977
+ 51 23995
+ 107 23991
+ 51 23997
= 23998 308
= 23997 1
+ 17 23976
+ 51 24001
+ 107 23990
+ 51 24003
= 24004 308
= 24003 1
+ 17 23975
+ 51 24007
+ 107 23989
+ 51 24009
= 24010 308
= 24009 1
+ 17 23974
+ 51 24013
+ 107 23988
+ 51 24015
= 24016 308
= 24015 1
+ 17 23973
+ 51 24019
+ 107 23987
+ 51 24021
= 24022 308
= 24021 1
+ 17 23972
+ 51 24025
+ 107 23986
+ 51 24027
= 24028 308
= 24027 1
+ 17 23971
+ 51 24031
+ 107 23985
+ 51 24033
= 24034 308
= 24033 1
+ 17 23970
+ 51 24037
+ 107 23984
+ 51 24039
= 24040 308
= 24039 1
+ 17 23969
+ 51 24043
+ 107 23983
+ 51 24045
= 24046 308
= 24045 1
+ 17 23968
+ 1 24049
+ 107 23982
+ 5 24051
= 24052 8
= 24051 1
+ 17 23967
+ 1 24055
+ 107 23981
+ 5 24057
= 24058 8
= 24057 1
+ 1 15622
+ 107 23980
+ 5 24062
= 24063 8
refl 24061
law 24065
subst 24064 15622 15479 15623 24066
spec 8718 15621 17752
subst 24060 24061 23802 24067 24068
refl 24056
law 24070
subst 24059 24055 23802 24069 24071
spec 8718 23967 17752
subst 24054 24056 23803 24072 24073
refl 24050
law 24075
subst 24053 24049 23803 24074 24076
spec 8718 23968 17752
subst 24048 24050 23804 24077 24078
refl 24044
law 24080
subst 24047 24043 23804 24079 24081
spec 21738 23969 21739
subst 24042 24044 23805 24082 24083
refl 24038
law 24085
subst 24041 24037 23805 24084 24086
spec 21738 23970 21739
subst 24036 24038 23806 24087 24088
refl 24032
law 24090
subst 24035 24031 23806 24089 24091
spec 21738 23971 21739
subst 24030 24032 23807 24092 24093
refl 24026
law 24095
subst 24029 24025 23807 24094 24096
spec 21738 23972 21739
subst 24024 24026 23808 24097 24098
refl 24020
law 24100
subst 24023 24019 23808 24099 24101
spec 21738 23973 21739
subst 24018 24020 23809 24102 24103
refl 24014
law 24105
subst 24017 24013 23809 24104 24106
spec 21738 23974 21739
subst 24012 24014 23810 24107 24108
refl 24008
law 24110
subst 24011 24007 23810 24109 24111
spec 21738 23975 21739
subst 24006 24008 23811 24112 24113
refl 24002
law 24115
subst 24005 24001 23811 24114 24116
spec 21738 23976 21739
subst 24000 24002 23812 24117 24118
refl 23996
law 24120
subst 23999 23995 23812 24119 24121
spec 21738 23977 21739
subst 23994 23996 23813 24122 24123
+ 6856 23231
+ 17 24125
+ 12878 23244
+ 107 24127
= 24128 108
= 24127 1
+ 1 15630
+ 1 24131
+ 1 24132
+ 51 24133
+ 51 24134
+ 51 24135
+ 51 24136
+ 51 24137
+ 51 24138
+ 51 24139
+ 51 24140
+ 51 24141
+ 17 24142
+ 2971 12921
+ 5 24144
+ 5 24145
+ 5 24146
+ 51 24147
+ 51 24148
+ 51 24149
+ 51 24150
+ 51 24151
+ 51 24152
+ 51 24153
+ 51 24154
+ 51 24155
+ 107 24156
= 24157 1
+ 17 24141
+ 51 24159
+ 107 24155
+ 51 24161
= 24162 308
= 24161 1
+ 17 24140
+ 51 24165
+ 107 24154
+ 51 24167
= 24168 308
= 24167 1
+ 17 24139
+ 51 24171
+ 107 24153
+ 51 24173
= 24174 308
= 24173 1
+ 17 24138
+ 51 24177
+ 107 24152
+ 51 24179
= 24180 308
= 24179 1
+ 17 24137
+ 51 24183
+ 107 24151
+ 51 24185
= 24186 308
= 24185 1
+ 17 24136
+ 51 24189
+ 107 24150
+ 51 24191
= 24192 308
= 24191 1
+ 17 24135
+ 51 24195
+ 107 24149
+ 51 24197
= 24198 308
= 24197 1
+ 17 24134
+ 51 24201
+ 107 24148
+ 51 24203
= 24204 308
= 24203 1
+ 17 24133
+ 51 24207
+ 107 24147
+ 51 24209
= 24210 308
= 24209 1
+ 17 24132
+ 1 24213
+ 107 24146
+ 5 24215
= 24216 8
= 24215 1
+ 17 24131
+ 1 24219
+ 107 24145
+ 5 24221
= 24222 8
= 24221 1
+ 1 15631
+ 107 24144
+ 5 24226
= 24227 8
refl 24225
law 24229
subst 24228 15631 15621 15632 24230
spec 8718 15630 17752
subst 24224 24225 23967 24231 24232
refl 24220
law 24234
subst 24223 24219 23967 24233 24235
spec 8718 24131 17752
subst 24218 24220 23968 24236 24237
refl 24214
law 24239
subst 24217 24213 23968 24238 24240
spec 8718 24132 17752
subst 24212 24214 23969 24241 24242
refl 24208
law 24244
subst 24211 24207 23969 24243 24245
spec 21738 24133 21739
subst 24206 24208 23970 24246 24247
refl 24202
law 24249
subst 24205 24201 23970 24248 24250
spec 21738 24134 21739
subst 24200 24202 23971 24251 24252
refl 24196
law 24254
subst 24199 24195 23971 24253 24255
spec 21738 24135 21739
subst 24194 24196 23972 24256 24257
refl 24190
law 24259
subst 24193 24189 23972 24258 24260
spec 21738 24136 21739
subst 24188 24190 23973 24261 24262
refl 24184
law 24264
subst 24187 24183 23973 24263 24265
spec 21738 24137 21739
subst 24182 24184 23974 24266 24267
refl 24178
law 24269
subst 24181 24177 23974 24268 24270
spec 21738 24138 21739
subst 24176 24178 23975 24271 24272
refl 24172
law 24274
subst 24175 24171 23975 24273 24275
spec 21738 24139 21739
subst 24170 24172 23976 24276 24277
refl 24166
law 24279
subst 24169 24165 23976 24278 24280
spec 21738 24140 21739
subst 24164 24166 23977 24281 24282
refl 24160
law 24284
subst 24163 24159 23977 24283 24285
spec 21738 24141 21739
subst 24158 24160 23978 24286 24287
+ 17 23231
+ 17 24289
+ 107 23244
+ 107 24291
= 24292 108
= 24291 1
+ 17 23230
+ 51 24295
+ 107 23243
+ 51 24297
= 24298 308
= 24297 1
+ 17 23229
+ 51 24301
+ 107 23242
+ 51 24303
= 24304 308
= 24303 1
+ 17 23228
+ 51 24307
+ 107 23241
+ 51 24309
= 24310 308
= 24309 1
+ 17 23227
+ 51 24313
+ 107 23240
+ 51 24315
= 24316 308
= 24315 1
+ 17 23226
+ 51 24319
+ 107 23239
+ 51 24321
= 24322 308
= 24321 1
+ 17 23225
+ 51 24325
+ 107 23238
+ 51 24327
= 24328 308
= 24327 1
+ 17 23224
+ 51 24331
+ 107 23237
+ 51 24333
= 24334 308
= 24333 1
+ 17 23223
+ 51 24337
+ 107 23236
+ 51 24339
= 24340 308
= 24339 1
+ 17 23222
+ 51 24343
+ 107 23235
+ 51 24345
= 24346 308
= 24345 1
+ 17 23221
+ 1 24349
+ 107 23234
+ 5 24351
= 24352 8
= 24351 1
+ 17 23220
+ 1 24355
+ 107 23233
+ 5 24357
= 24358 8
= 24357 1
+ 1 15633
+ 5 15635
= 24362 8
refl 24361
law 24364
subst 24363 15633 15630 15638 24365
spec 8718 15478 17752
subst 24360 24361 24131 24366 24367
refl 24356
law 24369
subst 24359 24355 24131 24368 24370
spec 8718 23220 17752
subst 24354 24356 24132 24371 24372
refl 24350
law 24374
subst 24353 24349 24132 24373 24375
spec 8718 23221 17752
subst 24348 24350 24133 24376 24377
refl 24344
law 24379
subst 24347 24343 24133 24378 24380
spec 21738 23222 21739
subst 24342 24344 24134 24381 24382
refl 24338
law 24384
subst 24341 24337 24134 24383 24385
spec 21738 23223 21739
subst 24336 24338 24135 24386 24387
refl 24332
law 24389
subst 24335 24331 24135 24388 24390
spec 21738 23224 21739
subst 24330 24332 24136 24391 24392
refl 24326
law 24394
subst 24329 24325 24136 24393 24395
spec 21738 23225 21739
subst 24324 24326 24137 24396 24397
refl 24320
law 24399
subst 24323 24319 24137 24398 24400
spec 21738 23226 21739
subst 24318 24320 24138 24401 24402
refl 24314
law 24404
subst 24317 24313 24138 24403 24405
spec 21738 23227 21739
subst 24312 24314 24139 24406 24407
refl 24308
law 24409
subst 24311 24307 24139 24408 24410
spec 21738 23228 21739
subst 24306 24308 24140 24411 24412
refl 24302
law 24414
subst 24305 24301 24140 24413 24415
spec 21738 23229 21739
subst 24300 24302 24141 24416 24417
refl 24296
law 24419
subst 24299 24295 24141 24418 24420
spec 21738 23230 21739
subst 24294 24296 24142 24421 24422
refl 24290
law 24424
subst 24293 24289 24142 24423 24425
spec 15566 23231 15572
subst 24130 24290 24143 24426 24427
subst 24130 24143 23978 24288 24428
refl 24126
law 24430
subst 24129 24125 23978 24429 24431
spec 15581 23231 15582
subst 23966 24126 23979 24432 24433
subst 23966 23979 23813 24124 24434
refl 23962
law 24436
subst 23965 23961 23813 24435 24437
spec 19135 23231 19136
subst 23801 23962 23814 24438 24439
subst 23801 23814 23647 23960 24440
refl 23797
law 24442
subst 23800 23796 23647 24441 24443
+ 12881 1
+ 17 19133
= 24445 24446
spec 8754 9786 8755
spec 24447 23231 24448
subst 23634 23797 23648 24444 24449
subst 23634 23648 23480 23795 24450
refl 23630
law 24452
subst 23633 23629 23480 24451 24453
+ 12882 1
+ 17 24445
= 24455 24456
spec 8754 9787 8755
spec 24457 23231 24458
subst 23467 23630 23481 24454 24459
subst 23467 23481 23313 23628 24460
refl 23463
law 24462
subst 23466 23462 23313 24461 24463
+ 12883 1
+ 17 24455
= 24465 24466
spec 8754 9788 8755
spec 24467 23231 24468
subst 23300 23463 23314 24464 24469
subst 23300 23314 20198 23461 24470
refl 23296
law 24472
subst 23299 23295 20198 24471 24473
+ 12884 1
+ 51 24465
= 24475 24476
spec 4025 12867 4026
spec 24477 23231 24478
subst 23294 23296 20199 24474 24479
refl 23290
law 24481
subst 23293 23289 20199 24480 24482
+ 12885 1
+ 51 24475
= 24484 24485
spec 4025 12868 4026
spec 24486 23231 24487
subst 23288 23290 20200 24483 24488
refl 23284
law 24490
subst 23287 23283 20200 24489 24491
+ 12886 1
+ 51 24484
= 24493 24494
spec 4025 12869 4026
spec 24495 23231 24496
subst 23282 23284 20201 24492 24497
refl 23278
law 24499
subst 23281 23277 20201 24498 24500
+ 12887 1
+ 51 24493
= 24502 24503
spec 4025 12870 4026
spec 24504 23231 24505
subst 23276 23278 20202 24501 24506
refl 23272
law 24508
subst 23275 23271 20202 24507 24509
+ 12888 1
+ 51 24502
= 24511 24512
spec 4025 12871 4026
spec 24513 23231 24514
subst 23270 23272 20203 24510 24515
refl 23266
law 24517
subst 23269 23265 20203 24516 24518
+ 12889 1
+ 51 24511
= 24520 24521
spec 4025 12872 4026
spec 24522 23231 24523
subst 23264 23266 20204 24519 24524
refl 23260
law 24526
subst 23263 23259 20204 24525 24527
+ 12890 1
+ 51 24520
= 24529 24530
spec 4025 12873 4026
spec 24531 23231 24532
subst 23258 23260 20205 24528 24533
refl 23254
law 24535
subst 23257 23253 20205 24534 24536
+ 12891 1
+ 51 24529
= 24538 24539
spec 4025 12874 4026
spec 24540 23231 24541
subst 23252 23254 20206 24537 24542
refl 23248
law 24544
subst 23251 23247 20206 24543 24545
+ 12892 1
+ 51 24538
= 24547 24548
spec 4025 12875 4026
spec 24549 23231 24550
subst 23246 23248 20207 24546 24551
+ 12876 12780
+ 12892 12792
= 24554 24547
= 12792 1
* 9081 3581
* 16138 3587
= 24558 1
+ 51 23221
+ 51 24560
+ 51 24561
+ 51 24562
+ 51 24563
+ 51 24564
+ 3581 24565
+ 51 23234
+ 51 24567
+ 51 24568
+ 51 24569
+ 51 24570
+ 51 24571
+ 3587 24572
= 24573 1
+ 3580 24565
+ 51 24575
+ 3586 24572
+ 51 24577
= 24578 308
= 24577 1
+ 308 24565
+ 51 24581
+ 3146 24572
+ 51 24583
= 24584 308
= 24583 1
+ 1 24565
+ 51 24587
+ 5 24572
+ 51 24589
= 24590 308
= 24589 1
+ 1 24564
+ 51 24593
+ 5 24571
+ 51 24595
= 24596 308
= 24595 1
+ 1 24563
+ 51 24599
+ 5 24570
+ 51 24601
= 24602 308
= 24601 1
+ 1 24562
+ 51 24605
+ 5 24569
+ 51 24607
= 24608 308
= 24607 1
+ 1 24561
+ 51 24611
+ 5 24568
+ 51 24613
= 24614 308
= 24613 1
+ 1 24560
+ 51 24617
+ 5 24567
+ 51 24619
= 24620 308
spec 3871 23221 3873
refl 24618
law 24623
subst 24621 24617 23223 24622 24624
spec 3871 24560 3873
subst 24616 24618 23224 24625 24626
refl 24612
law 24628
subst 24615 24611 23224 24627 24629
spec 3871 24561 3873
subst 24610 24612 23225 24630 24631
refl 24606
law 24633
subst 24609 24605 23225 24632 24634
spec 3871 24562 3873
subst 24604 24606 23226 24635 24636
refl 24600
law 24638
subst 24603 24599 23226 24637 24639
spec 3871 24563 3873
subst 24598 24600 23227 24640 24641
refl 24594
law 24643
subst 24597 24593 23227 24642 24644
spec 3871 24564 3873
subst 24592 24594 23228 24645 24646
refl 24588
law 24648
subst 24591 24587 23228 24647 24649
spec 4024 24565 4027
subst 24586 24588 23229 24650 24651
refl 24582
law 24653
subst 24585 24581 23229 24652 24654
spec 4035 24565 4036
subst 24580 24582 23230 24655 24656
refl 24576
law 24658
subst 24579 24575 23230 24657 24659
spec 4044 24565 4045
subst 24574 24576 23231 24660 24661
* 9080 3581
+ 5138 24663
* 16137 3587
+ 5140 24665
= 24666 1
+ 3581 24663
+ 3587 24665
= 24669 4042
= 24665 1
+ 51 23220
+ 51 24672
+ 51 24673
+ 3581 24674
+ 51 23233
+ 51 24676
+ 51 24677
+ 3587 24678
= 24679 1
+ 3580 24674
+ 51 24681
+ 3586 24678
+ 51 24683
= 24684 308
= 24683 1
+ 308 24674
+ 51 24687
+ 3146 24678
+ 51 24689
= 24690 308
= 24689 1
+ 1 24674
+ 51 24693
+ 5 24678
+ 51 24695
= 24696 308
= 24695 1
+ 1 24673
+ 51 24699
+ 5 24677
+ 51 24701
= 24702 308
= 24701 1
+ 1 24672
+ 51 24705
+ 5 24676
+ 51 24707
= 24708 308
spec 3871 23220 3873
refl 24706
law 24711
subst 24709 24705 24560 24710 24712
spec 3871 24672 3873
subst 24704 24706 24561 24713 24714
refl 24700
law 24716
subst 24703 24699 24561 24715 24717
spec 3871 24673 3873
subst 24698 24700 24562 24718 24719
refl 24694
law 24721
subst 24697 24693 24562 24720 24722
spec 4024 24674 4027
subst 24692 24694 24563 24723 24724
refl 24688
law 24726
subst 24691 24687 24563 24725 24727
spec 4035 24674 4036
subst 24686 24688 24564 24728 24729
refl 24682
law 24731
subst 24685 24681 24564 24730 24732
spec 4044 24674 4045
subst 24680 24682 24565 24733 24734
* 9079 3581
+ 5138 24736
* 3121 3587
+ 5140 24738
= 24739 1
+ 3581 24736
+ 3587 24738
= 24742 4042
= 24738 1
+ 3581 15478
+ 3587 15482
= 24746 1
+ 3580 15478
+ 51 24748
+ 3586 15482
+ 51 24750
= 24751 308
= 24750 1
+ 308 15478
+ 51 24754
+ 3146 15482
+ 51 24756
= 24757 308
spec 4024 15478 4027
refl 24755
law 24760
subst 24758 24754 24672 24759 24761
spec 4035 15478 4036
subst 24753 24755 24673 24762 24763
refl 24749
law 24765
subst 24752 24748 24673 24764 24766
spec 4044 15478 4045
subst 24747 24749 24674 24767 24768
+ 5138 15601
+ 5140 15604
= 24771 1
+ 3581 15601
+ 3587 15604
= 24774 4042
refl 24773
law 24776
subst 24775 15601 15478 15745 24777
= 24771 15749
refl 24770
law 24780
subst 24779 5138 3581 5211 24781
subst 24772 24773 24745 24778 24782
spec 16432 3581 16433
subst 24744 24770 24745 24783 24784
subst 24744 24745 24674 24769 24785
refl 24741
law 24787
subst 24743 24736 24674 24786 24788
+ 1 24738
= 24739 24790
refl 24737
law 24792
subst 24791 5138 3581 5211 24793
subst 24740 24741 24675 24789 24794
spec 16448 3581 16449
subst 24671 24737 24675 24795 24796
subst 24671 24675 24565 24735 24797
refl 24668
law 24799
subst 24670 24663 24565 24798 24800
+ 1 24665
= 24666 24802
refl 24664
law 24804
subst 24803 5138 3581 5211 24805
subst 24667 24668 24566 24801 24806
spec 16464 3581 16465
subst 24559 24664 24566 24807 24808
subst 24559 24566 23231 24662 24809
* 9081 12633
* 16138 12767
= 24812 16462
refl 24811
law 24814
subst 24813 12633 3581 16129 24815
= 12792 16133
refl 12780
law 24818
subst 24817 12755 9081 16499 24819
subst 24556 24811 24557 24816 24820
subst 24556 24557 23231 24810 24821
refl 24553
law 24823
subst 24555 12780 23231 24822 24824
+ 1 12792
= 12793 24826
refl 12781
law 24828
subst 24827 12779 12876 16504 24829
subst 23219 24553 23232 24825 24830
subst 23219 23232 20207 24552 24831
refl 12783
law 24833
subst 23218 12781 20207 24832 24834
subst 20185 22996 20218 23216 24835
subst 20185 20218 16545 22995 24836
refl 12788
law 24838
subst 20184 12783 16545 24837 24839
subst 12807 18990 16558 20182 24840
subst 12807 16558 12864 18989 24841
subst 12807 12864 12789 16510 24842
mp 12790 12799 24843
intro 24844
subst 12778 12633 107 419 24845
subst 12766 12767 122 419 24846
subst 12754 12755 357 419 24847
mp 12746 419 24848
intro 24849
gen 24850
mp 12636 12737 24851
intro 24852
dne 24853
mp 12698 419 24854
intro 24855
gen 24856
mp 12636 12691 24857
intro 24858
dne 24859
mp 12643 419 24860
intro 24861
gen 24862
mp 12636 12639 24863
intro 24864
dne 24865
mp 12591 12632 24866
mp 12585 12586 24867
intro 24868
dne 24869
intro 24870
intro 24871
intro 24872
gen 24873
gen 24874
gen 24875
mp 238 12581 24876
intro 24877
imp 191 89
spec 209 1 419
spec 208 5 24880
mp 24879 24881 419
mp 199 419 24882
intro 24883
dne 24884
intro 24885
gen 24886
gen 24887
mp 214 24878 24888
intro 24889
= 1 5
imp 24891 89
spec 202 1 419
spec 201 5 24893
imp 3349 6706
spec 193 5 419
spec 24895 1 24896
mp 187 24897 419
mp 191 24894 24898
= 17 1
imp 24900 116
spec 105 5 419
spec 24901 1 24902
refl 1
law 24904
subst 24891 1 5 419 24905
mp 99 24903 24906
mp 103 419 24907
intro 24908
mp 24892 24899 24909
intro 24910
gen 24911
gen 24912
mp 210 24890 24913
intro 24914
spec 185 1 419
mp 179 24916 419
spec 305 1 419
= 3264 1
= 1 107
= 1 128
refl 130
law 24922
subst 24921 130 17 419 24923
refl 17
law 24925
subst 24920 17 130 24924 24926
= 3264 123
= 1 17
refl 5
law 24930
subst 24929 5 180 419 24931
+ 51 15688
+ 107 180
+ 122 6
= 1 24935
= 24935 1
+ 122 3146
= 24938 1
+ 51 15567
= 24940 308
spec 3160 1 3161
refl 21737
law 24943
subst 24941 108 15688 24942 24944
+ 122 308
+ 51 123
= 24946 24947
+ 357 8
+ 5 3415
= 24949 24950
all 24951
spec 34 107 419
spec 24952 51 24953
spec 24948 1 24954
subst 24939 21737 24933 24945 24955
= 24935 123
= 6 1
spec 15 1 419
spec 14 51 24959
+ 5 51
= 1 24961
= 24961 1
+ 1 0
s 24964
+ 5 0
s 24966
= 24967 180
add0 1
law 24969
refl 24965
law 24971
subst 24968 24964 1 24970 24972
addS 1 0
law 24974
subst 24963 24965 180 24973 24975
refl 2982
law 24977
subst 24962 2982 180 24976 24978
subst 24958 2982 308 24960 24979
refl 24934
law 24981
subst 24957 180 308 24980 24982
subst 24937 21736 24933 24956 24983
subst 24936 24934 24933 24984 24982
+ 3121 1
+ 3123 5
= 24987 1
+ 3123 1
= 24989 24947
spec 4025 107 4026
spec 24990 1 24991
subst 24988 21737 24933 24945 24992
= 3264 13
refl 226
law 24995
subst 24994 225 3121 3182 24996
subst 24919 24986 24933 24993 24997
subst 24919 24933 24934 24985 24998
subst 24928 180 5 24932 24999
subst 24919 130 17 24927 25000
mp 284 24918 25001
intro 25002
mp 307 419 25003
intro 25004
gen 25005
mp 183 24917 25006
intro 25007
dne 25008
mp 287 419 25009
intro 25010
= 107 1
= 107 108
subst 24891 1 0 419 24905
= 1 3166
+ 17 0
add0 17
law 25017
refl 25016
law 25019
subst 25015 25016 17 25018 25020
subst 25013 0 1 25014 25021
subst 25012 25 5 419 25022
mp 37 419 25023
intro 25024
dne 25025
mp 287 419 25026
intro 25027
mp 179 25011 25028
intro 25029
dne 25030
mp 287 419 25031
intro 25032
gen 25033
mp 102 419 25034
intro 25035
dne 25036
intro 25037
intro 25038
gen 25039
gen 25040
mp 203 24915 25041
intro 25042
= 8 163
imp 25044 89
all 25045
imp 25046 89
imp 211 25047
all 25048
imp 193 25049
all 25050
imp 97 89
= 8 0
imp 25053 89
all 25054
imp 25055 89
imp 25052 25056
all 25057
ind 193
spec 97 1 419
mp 97 419 25060
intro 25061
dne 25062
intro 25063
gen 25064
mp 25058 25059 25065
= 25 225
imp 25067 89
all 25068
imp 25069 89
= 8 302
imp 25071 89
all 25072
imp 25073 89
spec 170 1 419
spec 169 17 25075
imp 6726 89
imp 25077 6753
spec 25078 1 419
= 303 6
imp 25080 89
all 25081
imp 25082 89
imp 6726 25083
spec 170 17 419
spec 25084 1 25085
mp 116 25086 419
subst 6748 180 5 24932 25087
mp 287 419 25088
intro 25089
mp 3349 25079 25090
mp 6706 25076 25091
subst 25074 180 5 24932 25092
mp 25070 419 25093
intro 25094
gen 25095
mp 183 24917 25096
intro 25097
dne 25098
mp 25047 419 25099
intro 25100
= 8 225
imp 25102 89
all 25103
imp 25104 89
spec 97 6 419
subst 25105 0 1 25014 25106
mp 25047 419 25107
intro 25108
mp 179 25101 25109
intro 25110
dne 25111
intro 25112
gen 25113
intro 25114
gen 25115
mp 25051 25066 25116
mp 194 25043 25117
intro 25118
= 180 0
imp 25120 89
= 6 180
imp 25122 89
all 25123
imp 25124 89
imp 25121 25125
imp 185 25126
all 25127
= 0 0
imp 25129 89
= 0 180
imp 25131 89
all 25132
imp 25133 89
imp 25130 25134
ind 185
refl 0
law 25137
mp 25129 419 25138
intro 25139
dne 25140
intro 25141
mp 25135 25136 25142
= 180 180
spec 25123 1 419
refl 180
law 25146
mp 25144 25145 25147
intro 25148
intro 25149
intro 25150
gen 25151
mp 25128 25143 25152
mp 186 25119 25153
intro 25154
nz 1
law 25156
+ 5 180
= 25158 24966
+ 1 6
= 25160 24964
= 6 0
imp 25161 25162
+ 1 163
= 25164 13
= 163 5
imp 25165 25166
all 25167
spec 46 180 419
spec 25168 0 25169
spec 25163 5 25170
+ 17 6
= 25172 1
+ 163 5
= 25174 1
= 1 25016
add0 5
law 25177
refl 24966
law 25179
subst 25176 24966 5 25178 25180
subst 25175 5 24966 25181 419
+ 51 13
= 1 25174
+ 9079 5
= 25185 1
+ 51 18
= 25187 308
refl 3870
law 25189
subst 25188 8 13 10314 25190
spec 9145 1 9146
subst 25186 3870 25183 25191 25192
= 25174 13
= 163 1
spec 8844 51 8845
+ 17 51
= 1 25197
= 25197 1
s 25016
= 25200 180
refl 24967
law 25202
subst 25201 24966 5 25178 25203
addS 5 0
law 25205
subst 25199 24967 6 25204 25206
refl 24961
law 25208
subst 25198 24961 6 25207 25209
subst 25195 24961 3146 25196 25210
refl 7
law 25212
subst 25194 6 3146 25211 25213
subst 25175 4023 25183 25193 25214
subst 25184 7 25183 25215 25213
+ 17 3146
= 25217 1
spec 9123 1 9124
subst 25218 3870 25183 25191 25219
= 25172 25
refl 25158
law 25222
subst 25221 180 308 24980 25223
subst 25173 3869 25183 25220 25224
subst 25173 25183 7 25216 25225
subst 25173 7 24966 25182 25226
mp 25159 25171 25227
mp 25120 25157 25228
mp 89 419 25229
intro 25230
gen 25231
mp 174 419 25232
intro 25233
dne 25234
intro 25235
gen 25236
mp 177 25155 25237
intro 25238
= 226 163
imp 25240 89
all 25241
imp 25242 89
spec 25241 1 419
= 3258 180
= 1 130
refl 25
law 25247
subst 25246 25 5 419 25248
subst 24929 5 25 25249 24931
+ 51 42
= 1 292
= 292 1
+ 42 51
+ 5 107
+ 25255 51
= 25256 1
+ 1 9079
spec 3871 17 3873
+ 1 25197
+ 5 3158
= 25261 8
spec 15689 51 15690
refl 25260
law 25264
subst 25262 25197 9079 25263 25265
+ 25255 1
= 25267 8717
spec 22 17 5867
spec 25268 51 25269
subst 25257 25260 25258 25266 25270
subst 25257 25258 25251 25259 25271
s 42
= 1 25256
+ 42 0
s 25275
+ 25255 0
s 25277
= 25278 180
add0 42
law 25280
refl 25276
law 25282
subst 25279 25275 42 25281 25283
addS 42 0
law 25285
subst 25257 25276 25273 25284 25286
refl 25254
law 25288
subst 25274 25254 25273 25287 25289
= 292 180
refl 3321
law 25292
subst 25291 25 42 20147 25293
subst 25253 25273 25254 25290 25294
subst 25253 25254 25251 25272 25295
subst 25252 3321 25251 25296 25293
+ 3121 5
= 25298 1
+ 51 130
= 25300 308
refl 9122
law 25302
subst 25301 25 42 20147 25303
= 24986 21737
spec 4025 17 4026
spec 25305 1 25306
subst 25299 9122 25251 25304 25307
= 3258 13
= 225 1
= 1 3158
= 3158 1
= 3167 180
refl 25200
law 25314
subst 25313 25016 17 25018 25315
addS 17 0
law 25317
subst 25312 25200 163 25316 25318
refl 25197
law 25320
subst 25311 25197 163 25319 25321
subst 25310 25197 9079 25263 25322
refl 164
law 25324
subst 25309 163 9079 25323 25325
subst 3326 9144 25251 25308 25326
subst 3326 25251 3321 25297 25327
subst 25245 25 5 25250 25328
mp 165 25244 25329
intro 25330
mp 25243 419 25331
intro 25332
gen 25333
mp 102 419 25334
intro 25335
dne 25336
intro 25337
gen 25338
gen 25339
mp 171 25239 25340
intro 25341
spec 125 1 419
+ 108 5
= 25344 18
= 15568 108
= 15567 107
imp 25346 25347
+ 357 17
+ 25349 1
= 25350 8
= 25349 5
imp 25351 25352
all 25353
spec 40 108 419
spec 25354 17 25355
spec 25348 5 25356
+ 15567 17
= 25358 1
+ 1 25255
+ 128 5
= 1 25361
= 25361 1
+ 17 122
+ 25364 5
= 25365 1
+ 5 15688
spec 32 107 9674
+ 17 15567
= 25369 25
refl 8717
law 25371
subst 25370 108 15688 24942 25372
+ 25364 1
+ 17 123
= 25374 25375
spec 8754 107 8755
spec 25376 1 25377
subst 25366 8717 25367 25373 25378
subst 25366 25367 25360 25368 25379
= 25361 13
spec 3160 5 3161
refl 154
law 25383
subst 25381 130 25255 25382 25384
subst 25363 25267 25360 25380 25385
subst 25362 154 25360 25386 25384
+ 15688 5
+ 5 122
+ 25389 17
= 25390 1
+ 1 130
+ 5 128
= 25393 8
refl 25392
law 25395
subst 25394 130 25255 25382 25396
+ 25389 1
= 25398 15509
spec 22 107 5867
spec 25399 5 25400
subst 25391 25392 25360 25397 25401
= 25358 42
refl 25344
law 25404
subst 25403 108 15688 24942 25405
subst 25359 25388 25360 25402 25406
subst 25359 25360 154 25387 25407
subst 25359 154 18 419 25408
mp 25345 25357 25409
mp 109 25343 25410
intro 25411
mp 127 419 25412
intro 25413
gen 25414
mp 157 419 25415
intro 25416
dne 25417
intro 25418
gen 25419
gen 25420
gen 25421
mp 162 25342 25422
intro 25423
= 3062 141
imp 25425 89
all 25426
imp 25427 89
= 3074 2903
imp 25429 89
all 25430
imp 25431 89
+ 2971 857
+ 2903 25433
= 25434 141
spec 25430 25433 419
+ 2976 64
+ 2923 25437
= 25438 787
= 1 357
+ 358 17
= 1 25441
refl 2433
law 25443
subst 25442 2433 122 419 25444
refl 122
law 25446
subst 25440 122 2433 25445 25447
* 25441 5
+ 2976 25449
+ 2923 25450
* 25441 1
= 25451 25452
= 1 15567
refl 108
law 25455
subst 25454 108 17 419 25456
subst 24920 17 108 25457 24926
= 25451 1
* 107 357
+ 2971 25460
+ 1697 25461
+ 64 25462
* 2433 108
* 25441 15567
= 1 25465
= 25465 1
+ 5 357
* 25468 15688
+ 17 358
* 25470 25389
= 25471 1
+ 64 2971
+ 1697 25460
+ 25473 25474
+ 6896 2976
* 122 358
+ 2391 25477
+ 25476 25478
= 25479 1
+ 2971 25474
+ 64 25481
+ 2976 25478
+ 6896 25483
= 25484 8708
+ 2391 1
+ 2976 25486
+ 2391 2977
= 25487 25488
+ 25460 8
+ 25460 1
+ 5 25491
= 25490 25492
all 25493
spec 34 2971 419
spec 25494 1697 25495
spec 25489 25460 25496
refl 25482
law 25498
subst 25485 25481 25462 25497 25499
+ 25476 1
+ 6896 2977
= 25501 25502
spec 8791 2971 8792
spec 25503 25474 25504
subst 25480 25482 25463 25500 25505
* 5 15688
* 357 15688
+ 25507 25508
* 17 25389
* 358 25389
+ 25510 25511
= 25512 1
+ 25473 25508
+ 25476 25511
= 25515 25501
= 25511 1
+ 1688 2903
+ 1705 2923
= 25519 1
+ 1697 2903
+ 2391 2923
= 25522 25486
spec 2400 107 2401
refl 25521
law 25525
subst 25523 2903 25460 25524 25526
+ 1 2923
= 25519 25528
refl 25518
law 25530
subst 25529 1688 1697 2402 25531
subst 25520 25521 25474 25527 25532
* 358 8
+ 1705 987
= 25534 25535
* 348 8
+ 989 621
= 25537 25538
all 25539
spec 74 357 419
spec 25540 1 25541
spec 25536 107 25542
subst 25517 25518 25474 25533 25543
refl 25514
law 25545
subst 25516 25508 25474 25544 25546
+ 1 25511
= 25512 25548
= 25510 1
+ 59 2971
+ 69 2976
= 25552 2978
refl 25551
law 25554
subst 25553 59 64 8855 25555
spec 8872 1 8873
spec 72 107 25557
subst 25550 25551 25473 25556 25558
refl 25509
law 25560
subst 25549 25507 25473 25559 25561
subst 25513 25514 25475 25547 25562
* 25470 1
+ 70 987
= 25564 25565
spec 8929 357 8930
spec 25566 15688 25567
subst 25472 25509 25475 25563 25568
subst 25472 25475 25463 25506 25569
* 25468 108
* 25470 15567
= 25572 25564
refl 25571
law 25574
subst 25573 108 15688 24942 25575
* 1 15567
= 25465 25577
+ 1 358
= 12707 25579
spec 15 357 419
spec 25580 5 25581
refl 25464
law 25583
subst 25578 2433 25468 25582 25584
subst 25467 25571 25469 25576 25585
subst 25467 25469 25463 25570 25586
subst 25466 25464 25463 25587 25584
+ 1697 2971
+ 64 25589
+ 25460 25590
+ 2391 2976
+ 6896 25592
+ 25477 25593
= 25594 1
+ 25460 25589
+ 64 25596
+ 25477 25592
+ 6896 25598
= 25599 8708
= 25598 1
+ 25460 2971
+ 1697 25602
+ 25477 2976
+ 2391 25604
= 25605 25486
+ 25477 1
+ 1 25477
= 25607 25608
spec 15 25460 419
spec 25609 2971 25610
refl 25603
law 25612
subst 25606 25602 25461 25611 25613
+ 25477 25486
+ 2391 25607
= 25615 25616
* 357 348
+ 25618 8
+ 25618 1
+ 5 25620
= 25619 25621
all 25622
spec 34 25460 419
spec 25623 1697 25624
spec 25617 2971 25625
subst 25601 25603 25462 25614 25626
refl 25597
law 25628
subst 25600 25596 25462 25627 25629
+ 25477 8708
+ 6896 25607
= 25631 25632
spec 25623 64 25624
spec 25633 25589 25634
subst 25595 25597 25463 25630 25635
+ 2971 2434
+ 25460 25637
+ 25477 25450
= 25639 25607
= 25450 1
+ 64 1697
+ 2971 25642
+ 6896 2391
+ 2976 25644
= 25645 1
+ 2971 1697
+ 64 25647
+ 2976 2391
+ 6896 25649
= 25650 8708
spec 2979 1697 2980
refl 25648
law 25653
subst 25651 25647 25589 25652 25654
+ 2976 8708
= 25656 25502
spec 25494 64 25495
spec 25657 1697 25658
subst 25646 25648 25590 25655 25659
= 25450 2977
= 25449 1
* 25468 1
* 25470 5
= 25664 1
+ 59 1688
+ 69 1705
= 25667 1
+ 64 1688
+ 6896 1705
= 25670 8708
refl 25669
law 25672
subst 25671 1688 1697 2402 25673
+ 1 1705
= 25667 25675
refl 25666
law 25677
subst 25676 59 64 8855 25678
subst 25668 25669 25642 25674 25679
spec 25566 1 25567
subst 25665 25666 25642 25680 25681
= 25449 64
refl 2434
law 25684
subst 25683 2433 25468 25582 25685
subst 25662 25663 25642 25682 25686
refl 25637
law 25688
subst 25661 2434 25642 25687 25689
subst 25641 25643 25590 25660 25690
refl 25638
law 25692
subst 25640 25637 25590 25691 25693
+ 1 25450
= 25451 25695
+ 2903 25637
refl 25697
law 25698
subst 25696 2903 25460 25524 25699
subst 25459 25638 25591 25694 25700
subst 25459 25591 25463 25636 25701
subst 25459 25463 25464 25588 25702
subst 25453 108 17 25458 25703
subst 25439 2433 122 25448 25704
mp 25435 25436 25705
intro 25706
mp 25432 419 25707
intro 25708
gen 25709
mp 111 419 25710
intro 25711
dne 25712
mp 25428 419 25713
intro 25714
gen 25715
mp 126 419 25716
intro 25717
dne 25718
intro 25719
intro 25720
gen 25721
gen 25722
gen 25723
gen 25724
mp 153 25424 25725
intro 25726
+ 357 107
+ 25728 1
= 25729 128
imp 25730 89
all 25731
imp 25732 89
+ 358 122
+ 25734 1
= 25735 25728
imp 25736 89
all 25737
imp 25738 89
+ 25728 8
= 25740 128
spec 25737 8 419
+ 25734 18
= 25743 15688
+ 25441 1
= 25743 25745
= 25743 1
+ 107 357
+ 5 25748
+ 1 25749
+ 2433 108
+ 25441 15567
= 1 25752
= 25752 1
+ 25468 15688
+ 25470 25389
= 25756 1
+ 1 25748
+ 5 25758
spec 32 25748 9674
+ 357 15688
+ 5 25761
+ 358 25389
+ 17 25763
= 25764 25
= 25763 1
+ 1 25728
+ 5 25734
= 25768 8
spec 25580 107 25581
refl 25767
law 25771
subst 25769 25728 25748 25770 25772
+ 358 8
+ 5 12707
= 25774 25775
+ 348 8
+ 5 567
= 25777 25778
all 25779
spec 34 357 419
spec 25780 1 25781
spec 25776 107 25782
subst 25766 25767 25758 25773 25783
refl 25762
law 25785
subst 25765 25761 25758 25784 25786
+ 25470 1
+ 17 12707
= 25788 25789
spec 8754 357 8755
spec 25790 15688 25791
subst 25757 25762 25759 25787 25792
subst 25757 25759 25750 25760 25793
+ 25468 108
+ 25470 15567
= 25796 25788
refl 25795
law 25798
subst 25797 108 15688 24942 25799
+ 1 15567
= 25752 25801
refl 25751
law 25803
subst 25802 2433 25468 25582 25804
subst 25754 25795 25755 25800 25805
subst 25754 25755 25750 25794 25806
subst 25753 25751 25750 25807 25804
+ 25748 13
+ 122 358
+ 25810 377
= 25811 1
+ 1 25468
+ 107 25813
+ 5 25470
+ 122 25815
= 25816 1
+ 107 25468
+ 1 25818
+ 122 25470
+ 5 25820
= 25821 8
+ 122 25
= 25823 25375
spec 24952 5 24953
spec 25824 357 25825
refl 25819
law 25827
subst 25822 25818 25749 25826 25828
spec 24952 1 24953
spec 15510 25468 25830
subst 25817 25819 25750 25829 25831
+ 357 13
+ 107 25833
+ 358 377
+ 122 25835
= 25836 123
= 25835 1
+ 1 2433
+ 5 25441
= 25840 8
refl 25839
law 25842
subst 25841 2433 25468 25582 25843
spec 25776 5 25782
subst 25838 25839 25813 25844 25845
refl 25834
law 25847
subst 25837 25833 25813 25846 25848
+ 25810 1
+ 122 12707
= 25850 25851
+ 2433 1
= 25853 24949
all 25854
spec 23 107 419
spec 25855 357 25856
spec 25852 13 25857
subst 25812 25834 25814 25849 25858
subst 25812 25814 25750 25832 25859
+ 25748 8
+ 25810 18
= 25862 25850
refl 25861
law 25864
subst 25863 8 13 10314 25865
+ 1 18
= 25743 25867
refl 25740
law 25869
subst 25868 25728 25748 25770 25870
subst 25747 25861 25809 25866 25871
subst 25747 25809 25750 25860 25872
subst 25747 25750 25751 25808 25873
subst 25746 108 17 25458 25874
subst 25744 2433 122 25448 25875
mp 25741 25742 25876
intro 25877
mp 25739 419 25878
intro 25879
gen 25880
mp 111 419 25881
intro 25882
dne 25883
mp 25733 419 25884
intro 25885
gen 25886
mp 126 419 25887
intro 25888
dne 25889
intro 25890
intro 25891
gen 25892
gen 25893
gen 25894
gen 25895
mp 140 25727 25896
intro 25897
= 123 17
imp 25899 89
all 25900
imp 25901 89
= 15508 17
spec 3417 8 419
+ 357 18
= 25905 1
= 25905 13
= 1 122
= 1 25349
refl 15567
law 25910
subst 25909 15567 107 419 25911
refl 107
law 25913
subst 25908 107 15567 25912 25914
+ 1 25389
+ 25349 5
= 1 25917
= 25917 1
+ 17 357
+ 25920 5
= 25921 1
+ 5 3159
spec 32 122 9674
+ 17 2433
= 25925 25
+ 1 357
= 3415 25927
spec 15 122 419
spec 25928 1 25929
refl 15509
law 25931
subst 25926 123 3159 25930 25932
+ 25920 1
+ 17 3415
= 25934 25935
spec 8754 122 8755
spec 25936 1 25937
subst 25922 15509 25923 25933 25938
subst 25922 25923 25916 25924 25939
= 25917 13
spec 25928 5 25929
refl 15568
law 25943
subst 25941 15567 25389 25942 25944
subst 25919 25398 25916 25940 25945
subst 25918 15568 25916 25946 25944
+ 122 13
+ 357 377
= 25949 1
+ 5 25349
= 25951 8
refl 25801
law 25953
subst 25952 15567 25389 25942 25954
all 25776
spec 34 122 419
spec 25956 1 25957
spec 24951 5 25958
subst 25950 25801 25916 25955 25959
= 25905 3415
refl 15508
law 25962
subst 25961 8 13 10314 25963
subst 25906 25948 25916 25960 25964
subst 25906 25916 15568 25947 25965
subst 25907 15567 107 25915 25966
subst 25906 108 17 25458 25967
mp 25903 25904 25968
intro 25969
mp 3419 419 25970
intro 25971
gen 25972
mp 111 419 25973
intro 25974
dne 25975
mp 25902 419 25976
intro 25977
gen 25978
mp 111 419 25979
intro 25980
dne 25981
intro 25982
intro 25983
gen 25984
gen 25985
gen 25986
mp 121 25898 25987
intro 25988
= 24966 1
spec 101 0 419
= 25016 1
subst 25992 5 1 419 25178
mp 25990 25991 25993
intro 25994
intro 25995
gen 25996
gen 25997
mp 106 25989 25998
intro 25999
spec 95 1 419
spec 3 1 419
mp 3 26001 26002
intro 26003
gen 26004
mp 98 26000 26005
intro 26006
= 24964 1
spec 90 0 419
mp 26008 26009 24970
intro 26010
gen 26011
mp 93 26007 26012
intro 26013
* 69 180
* 5 180
* 17 26016
= 26015 26017
imp 84 26018
all 26019
* 59 0
* 1 0
* 5 26022
= 26021 26023
ind 84
* 69 0
= 26026 1
= 0 1
* 5 0
* 17 0
= 26030 70
= 1 26029
mul0 1
law 26033
refl 26022
law 26035
subst 26032 26022 0 26034 26036
refl 26029
law 26038
subst 26031 0 26022 26037 26039
= 1 26030
mul0 5
law 26042
subst 26041 26029 0 26043 26039
subst 26028 26029 26023 26040 26044
mul0 59
law 26046
subst 26027 0 26023 26045 26047
mp 26024 26025 26048
* 215 6
= 26050 1
+ 82 69
+ 216 215
= 26053 1
+ 83 69
* 107 69
+ 26056 215
= 26057 1
+ 59 5
* 17 26059
+ 69 17
* 107 26061
= 26062 744
* 17 6
= 1 26064
mulS 5 1
law 26066
refl 26016
law 26068
subst 26065 26016 26059 26067 26069
refl 26060
law 26071
subst 26063 26059 26016 26070 26072
= 1 26062
* 107 3362
+ 26056 744
= 26075 26076
spec 15716 59 15717
spec 26077 5 26078
subst 26074 26060 26055 26079 26072
subst 26058 26060 26017 26073 26080
= 26053 16388
refl 26052
law 26083
subst 26082 82 83 419 26084
subst 26054 26055 26017 26081 26085
mulS 69 1
law 26087
subst 26051 26052 26017 26086 26088
intro 26089
gen 26090
mp 26020 26049 26091
gen 26092
gen 26093
mp 87 26014 26094
intro 26095
* 12800 5
= 26097 1
* 1 18
* 5 12800
= 26100 1
+ 3155 64
+ 2971 6896
= 26103 1
+ 70 64
+ 143 6896
+ 143 1
= 26106 26107
spec 66 1 419
spec 65 5 26109
refl 26105
law 26111
subst 26108 64 59 26110 26112
+ 1 6896
= 26103 26114
spec 65 17 26109
refl 26102
law 26117
subst 26115 3155 70 26116 26118
subst 26104 26105 77 26113 26119
* 5 108
+ 2971 59
= 26121 26122
spec 74 1 419
spec 73 17 26124
spec 26123 5 26125
subst 26101 26102 77 26120 26126
* 12800 1
* 1 12800
= 26128 26129
spec 66 18 419
spec 26130 1 26131
subst 26098 26099 77 26127 26132
gen 26133
gen 26134
gen 26135
mp 81 26096 26136
intro 26137
* 17 25158
* 17 180
+ 69 26140
= 26139 26141
imp 72 26142
all 26143
* 5 24964
+ 59 26029
= 26145 26146
ind 72
* 17 24966
= 26149 1
= 69 1
+ 59 0
+ 69 0
= 26153 3362
refl 26152
law 26155
subst 26154 0 26029 26044 26156
= 1 26153
add0 59
law 26159
subst 26158 26152 59 26160 26156
subst 26151 26152 26146 26157 26161
= 26149 70
refl 26145
law 26164
subst 26163 24964 1 24970 26165
subst 26150 59 26146 26162 26166
mp 26147 26148 26167
* 107 25172
= 26169 1
* 17 9
s 18
* 107 26172
= 26173 1
+ 68 17
* 107 18
+ 26176 107
= 26177 1
+ 71 17
+ 219 107
= 26180 1
+ 70 17
+ 69 26182
+ 143 107
+ 215 26184
= 26185 3371
* 107 6
= 1 26187
mulS 17 1
law 26189
refl 26140
law 26191
subst 26188 26140 26182 26190 26192
refl 26183
law 26194
subst 26186 26182 26140 26193 26195
+ 219 1
+ 215 26107
= 26197 26198
+ 6761 5
+ 26200 1
+ 6761 8
= 26201 26202
all 26203
spec 23 69 419
spec 26204 70 26205
spec 26199 17 26206
subst 26181 26183 26141 26196 26207
= 26177 15688
refl 26175
law 26210
subst 26209 68 71 419 26211
subst 26178 26179 26141 26208 26212
mulS 17 8
law 26214
subst 26174 26175 26141 26213 26215
= 26169 744
addS 5 1
law 26218
refl 26139
law 26220
subst 26217 25158 9 26219 26221
subst 26170 26171 26141 26216 26222
intro 26223
gen 26224
mp 26144 26168 26225
gen 26226
gen 26227
mp 75 26138 26228
intro 26229
* 180 5
= 26016 26231
imp 65 26232
all 26233
= 26022 48
ind 65
= 26029 1
* 0 5
= 1 26238
spec 49 1 419
refl 48
law 26241
subst 26239 48 0 26240 26242
subst 26237 0 48 26243 26034
mp 26235 26236 26244
= 26064 1
= 26061 1
* 6 17
= 1 26248
spec 62 1 419
spec 61 5 26250
refl 26231
law 26252
subst 26249 26231 8831 26251 26253
= 26061 42
refl 26059
law 26256
subst 26255 59 64 419 26257
subst 26247 8831 26231 26254 26258
subst 26246 26059 26231 26259 26067
intro 26260
gen 26261
mp 26234 26245 26262
gen 26263
mp 67 26230 26264
intro 26265
* 6 180
+ 26016 180
= 26267 26268
imp 61 26269
all 26270
* 180 0
+ 26022 0
= 26272 26273
ind 61
* 6 0
= 26276 1
+ 26029 0
= 1 26278
add0 26022
law 26280
refl 26273
law 26282
subst 26279 26273 26022 26281 26283
subst 26028 26022 26273 26284 26037
mul0 180
law 26286
subst 26277 0 26273 26285 26287
mp 26274 26275 26288
* 163 6
= 26290 1
+ 58 6
* 163 5
+ 26293 163
= 26294 1
+ 60 6
+ 69 5
+ 26297 163
= 26298 1
+ 60 5
s 26300
+ 26297 17
s 26302
= 26303 1
+ 26059 1
s 26305
+ 26061 5
s 26307
= 26308 1
+ 26059 180
+ 26061 6
= 26311 25160
refl 26310
law 26313
subst 26312 26059 26016 26070 26314
= 1 26311
addS 26059 1
law 26317
subst 26316 26310 26306 26318 26314
subst 26309 26310 26268 26315 26319
= 26303 180
+ 26297 1
+ 3362 5
= 26322 26323
+ 215 5
+ 26325 1
+ 3371 5
= 26326 26327
all 26328
spec 29 59 419
spec 26329 1 26330
spec 26324 5 26331
refl 26301
law 26333
subst 26321 26300 26305 26332 26334
subst 26304 26306 26268 26320 26335
addS 60 5
law 26337
subst 26299 26301 26268 26336 26338
= 26294 25164
refl 26292
law 26341
subst 26340 58 60 419 26342
subst 26295 26296 26268 26339 26343
mulS 6 1
law 26345
subst 26291 26292 26268 26344 26346
intro 26347
gen 26348
mp 26271 26289 26349
gen 26350
mp 63 26266 26351
intro 26352
* 51 180
= 26354 180
imp 56 26355
all 26356
* 51 0
= 26358 0
ind 56
mul0 51
law 26361
mp 26359 26360 26362
* 51 6
= 26364 1
+ 55 51
+ 3126 51
= 26367 1
+ 55 0
s 26369
+ 3126 0
s 26371
= 26372 1
s 55
s 3126
= 26375 180
refl 26374
law 26377
subst 26376 55 1 419 26378
= 26372 180
add0 55
law 26381
refl 26370
law 26383
subst 26380 26369 55 26382 26384
subst 26373 26374 180 26379 26385
addS 55 0
law 26387
subst 26368 26370 180 26386 26388
mulS 51 1
law 26390
subst 26365 26366 180 26389 26391
intro 26392
gen 26393
mp 26357 26363 26394
mp 57 26353 26395
intro 26396
= 8808 1
+ 26022 1
+ 26029 5
= 26400 1
= 26400 13
refl 26399
law 26403
subst 26402 26022 0 26034 26404
subst 26401 2 1 26002 26405
mulS 1 0
law 26407
subst 26398 26399 1 26406 26408
gen 26409
mp 54 26397 26410
intro 26411
* 0 180
= 26413 0
imp 49 26414
all 26415
* 0 0
= 26417 0
ind 49
mul0 0
law 26420
mp 26418 26419 26421
* 0 6
= 26423 1
+ 48 0
+ 26238 0
= 26426 1
add0 48
law 26428
subst 26427 48 0 419 26429
mulS 0 1
law 26431
subst 26424 26425 0 26430 26432
intro 26433
gen 26434
mp 26416 26422 26435
mp 50 26412 26436
intro 26437
= 108 25
= 107 17
imp 26439 26440
= 123 8
= 122 5
imp 26442 26443
all 26444
spec 40 17 419
spec 26445 5 26446
spec 26441 1 26447
= 130 1
= 25255 1
spec 14 5 24959
subst 26450 13 8 26451 419
subst 26449 42 8 26452 20147
mp 36 26448 26453
intro 26454
gen 26455
gen 26456
gen 26457
mp 47 26438 26458
intro 26459
+ 17 180
= 26461 25158
imp 26462 37
imp 38 26463
all 26464
= 24966 24964
imp 26466 99
ind 38
subst 25992 24964 1 24970 419
subst 24900 24966 1 26469 25181
intro 26470
mp 26467 26468 26471
= 3321 9
inj 25 8
law 26474
+ 107 6
= 26476 1
subst 26477 25158 9 26219 419
= 1 26476
addS 17 1
law 26480
refl 26461
law 26482
subst 26479 26461 3321 26481 26483
subst 25253 26461 9 26478 26484
mp 26473 26475 26485
mp 36 419 26486
intro 26487
intro 26488
gen 26489
mp 26465 26472 26490
gen 26491
gen 26492
mp 41 26460 26493
intro 26494
+ 107 18
= 26496 1
subst 20139 20140 31 20151 20158
= 1 12801
+ 12800 1
= 26500 17700
spec 15570 5 15571
spec 26501 1 26502
subst 26499 19 20 26503 20157
subst 26497 19 31 26498 26504
gen 26505
gen 26506
gen 26507
mp 35 26495 26508
intro 26509
+ 17 13
+ 130 17
= 1 26512
spec 15570 1 15571
spec 8753 5 26514
refl 26
law 26516
subst 26513 26 26511 26515 26517
= 26496 108
refl 20
law 26520
subst 26519 8 13 10314 26521
subst 26497 26511 26 26518 26522
subst 20139 20 26 26523 26503
gen 26524
gen 26525
gen 26526
mp 30 26510 26527
intro 26528
+ 18 180
+ 17 25158
= 26530 26531
imp 21 26532
all 26533
+ 8 0
+ 5 24964
= 26535 26536
ind 21
+ 18 0
= 26539 1
= 18 25
= 1 24966
refl 24964
law 26543
subst 26542 24964 1 24970 26544
refl 8
law 26546
subst 26541 1 24964 26545 26547
add0 8
law 26549
subst 26540 8 26536 26548 26550
mp 26537 26538 26551
+ 12800 6
= 26553 1
s 19
s 12801
= 26556 1
s 20
s 26496
= 26559 1
+ 17 9
+ 107 26172
= 26562 108
= 1 25172
subst 26564 25158 9 26219 25223
refl 26561
law 26566
subst 26563 9 25158 26565 26567
= 1 26562
addS 17 8
law 26570
subst 26569 26561 26558 26571 26567
subst 26560 26561 26531 26568 26572
= 26556 180
refl 26555
law 26575
subst 26574 19 20 419 26576
subst 26557 26558 26531 26573 26577
addS 18 1
law 26579
subst 26554 26555 26531 26578 26580
intro 26581
gen 26582
mp 26534 26552 26583
gen 26584
gen 26585
mp 24 26529 26586
intro 26587
+ 180 5
= 25158 26589
imp 14 26590
all 26591
= 24964 2
ind 14
+ 0 5
= 1 26595
refl 2
law 26597
subst 26596 2 1 26002 26598
subst 25990 1 2 26599 24970
mp 26593 26594 26600
= 26172 1
s 13
+ 6 17
= 1 26604
spec 11 1 419
spec 10 5 26606
refl 26589
law 26608
subst 26605 26589 26603 26607 26609
= 26172 180
refl 9
law 26612
subst 26611 8 13 419 26613
subst 26602 26603 26589 26610 26614
subst 25173 9 26589 26615 26219
intro 26616
gen 26617
mp 26592 26601 26618
gen 26619
mp 16 26588 26620
intro 26621
+ 6 180
s 25158
= 26623 26624
imp 10 26625
all 26626
+ 180 0
= 26628 24965
ind 10
+ 6 0
= 26631 1
subst 25122 1 24964 26545 25147
add0 180
law 26634
subst 26632 180 24965 26633 26635
mp 26629 26630 26636
+ 163 6
= 26638 1
s 7
s 25174
= 26641 1
s 9
s 26172
= 26644 180
refl 26643
law 26646
subst 26645 9 25158 26565 26647
= 26641 180
refl 26640
law 26650
subst 26649 7 9 419 26651
subst 26642 26643 26624 26648 26652
addS 6 1
law 26654
subst 26639 26640 26624 26653 26655
intro 26656
gen 26657
mp 26627 26637 26658
gen 26659
mp 12 26622 26660
intro 26661
+ 0 180
= 26663 180
imp 3 26664
all 26665
+ 0 0
= 26667 0
ind 3
add0 0
law 26670
mp 26668 26669 26671
+ 0 6
= 26673 1
s 2
s 26595
= 26676 180
refl 26675
law 26678
subst 26677 2 1 419 26679
addS 0 1
law 26681
subst 26674 26675 180 26680 26682
intro 26683
gen 26684
mp 26666 26672 26685
mp 4 26662 26686"
run_cmd ADECrossMeta.Checked.install ``target ``certificate `ADECrossReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ ADECrossKernel.Derives .pa [] target :=
  (ADECrossKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : ADECrossKernel.Env) : ADECrossKernel.Holds ρ target :=
  ADECrossKernel.accept_sound verified ρ
theorem paConsistent : ¬ ADECrossKernel.Derives .pa [] .bot := ADECrossKernel.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ ((n0 * n1) * n2)) + n3) = (((n0 * n1) + (n0 * n2)) + (n1 * n2))) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) * n1)) + n2) = ((((Nat.succ (Nat.succ 0)) * n0) + ((Nat.succ (Nat.succ 0)) * n1)) + (n0 * n1))) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (((Nat.succ (Nat.succ 0)) * (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) + n1) = ((((Nat.succ (Nat.succ 0)) * (Nat.succ (Nat.succ (Nat.succ 0)))) + ((Nat.succ (Nat.succ 0)) * n0)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n0))) → False)) → False) → ((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n0) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n1) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n2) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n5) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n8) → False)) → False) → (((n3 * (n1 * n2)) = (((n1 + n2) * n5) + (n4 * (n1 * n2)))) → ((((n6 * (n0 * n5)) + ((n4 * n0) * n8)) = ((n7 * (n0 * n5)) + ((n5 + (n3 * n0)) * n8))) → (((∀ n9 : Nat, ((((Nat.succ (n8 + n7)) + n9) = n6) → False)) → False) → ((∀ n9 : Nat, ((((Nat.succ ((n0 * n1) * n2)) + n9) = (((n0 * n1) + (n0 * n2)) + (n1 * n2))) → False)) → False)))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) :=
  ADECrossKernel.export_negative verified ADECrossKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 + n3) = n1)) → ((∃ n3 : Nat, ((n1 + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ ((n0 * n1) * n2)) + n3) = (((n0 * n1) + (n0 * n2)) + (n1 * n2)))) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ (Nat.succ (Nat.succ 0))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) * n1)) + n2) = ((((Nat.succ (Nat.succ 0)) * n0) + ((Nat.succ (Nat.succ 0)) * n1)) + (n0 * n1)))) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (((Nat.succ (Nat.succ 0)) * (Nat.succ (Nat.succ (Nat.succ 0)))) * n0)) + n1) = ((((Nat.succ (Nat.succ 0)) * (Nat.succ (Nat.succ (Nat.succ 0)))) + ((Nat.succ (Nat.succ 0)) * n0)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n0)))) → (∃ n1 : Nat, (((Nat.succ n0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n0)) → ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n1)) → ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n2)) → ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n5)) → ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n8)) → (((n3 * (n1 * n2)) = (((n1 + n2) * n5) + (n4 * (n1 * n2)))) → ((((n6 * (n0 * n5)) + ((n4 * n0) * n8)) = ((n7 * (n0 * n5)) + ((n5 + (n3 * n0)) * n8))) → ((∃ n9 : Nat, (((Nat.succ (n8 + n7)) + n9) = n6)) → (∃ n9 : Nat, (((Nat.succ ((n0 * n1) * n2)) + n9) = (((n0 * n1) + (n0 * n2)) + (n1 * n2)))))))))))))))))))))))) :=
  ADECrossKernel.export_correct verified ADECrossKernel.emptyEnv em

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
end ADECrossReplay
