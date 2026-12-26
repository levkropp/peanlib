-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact LLClosedBaseReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace LLClosedBaseKernel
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

end LLClosedBaseKernel



namespace LLClosedBaseKernel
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

end LLClosedBaseKernel



namespace LLClosedBaseKernel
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

end LLClosedBaseKernel



namespace LLClosedBaseKernel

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

end LLClosedBaseKernel



namespace LLClosedBaseKernel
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

end LLClosedBaseKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace LLClosedBaseKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``LLClosedBaseKernel.Term.var
  | "z" => some ``LLClosedBaseKernel.Term.zero
  | "s" => some ``LLClosedBaseKernel.Term.succ
  | "+" => some ``LLClosedBaseKernel.Term.add
  | "*" => some ``LLClosedBaseKernel.Term.mul
  | "bot" => some ``LLClosedBaseKernel.Form.bot
  | "=" => some ``LLClosedBaseKernel.Form.eq
  | "in" => some ``LLClosedBaseKernel.Form.mem
  | "imp" => some ``LLClosedBaseKernel.Form.imp
  | "all" => some ``LLClosedBaseKernel.Form.allN
  | "allS" => some ``LLClosedBaseKernel.Form.allS
  | "refl" => some ``LLClosedBaseKernel.Law.refl
  | "inj" => some ``LLClosedBaseKernel.Law.injective
  | "nz" => some ``LLClosedBaseKernel.Law.nonzero
  | "add0" => some ``LLClosedBaseKernel.Law.addZero
  | "addS" => some ``LLClosedBaseKernel.Law.addSucc
  | "mul0" => some ``LLClosedBaseKernel.Law.mulZero
  | "mulS" => some ``LLClosedBaseKernel.Law.mulSucc
  | "?" => some ``LLClosedBaseKernel.Proof.hole
  | "hyp" => some ``LLClosedBaseKernel.Proof.hyp
  | "law" => some ``LLClosedBaseKernel.Proof.law
  | "intro" => some ``LLClosedBaseKernel.Proof.intro
  | "mp" => some ``LLClosedBaseKernel.Proof.app
  | "dne" => some ``LLClosedBaseKernel.Proof.dne
  | "gen" => some ``LLClosedBaseKernel.Proof.genN
  | "genS" => some ``LLClosedBaseKernel.Proof.genS
  | "spec" => some ``LLClosedBaseKernel.Proof.specN
  | "specS" => some ``LLClosedBaseKernel.Proof.specS
  | "subst" => some ``LLClosedBaseKernel.Proof.subst
  | "ind" => some ``LLClosedBaseKernel.Proof.ind
  | "comp" => some ``LLClosedBaseKernel.Proof.comp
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

end LLClosedBaseKernel.Export



namespace LLClosedBaseMeta.Direct
open LLClosedBaseKernel Lean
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
  | term (t : LLClosedBaseKernel.Term)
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

def termM : LLClosedBaseKernel.Term → M Expr
  | .var n => do aM ``LLClosedBaseKernel.Term.var #[← natM n]
  | .zero => cM ``LLClosedBaseKernel.Term.zero
  | .succ x => do aM ``LLClosedBaseKernel.Term.succ #[← termM x]
  | .add x y => do aM ``LLClosedBaseKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``LLClosedBaseKernel.Term.mul #[← termM x,← termM y]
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

end LLClosedBaseMeta.Direct

open LLClosedBaseKernel Lean
namespace LLClosedBaseMeta.Checked
open LLClosedBaseMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (LLClosedBaseKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : LLClosedBaseKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : LLClosedBaseKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end LLClosedBaseMeta.Checked

namespace LLClosedBaseMeta.Checked
open LLClosedBaseKernel Lean Direct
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
end LLClosedBaseMeta.Checked



namespace LLClosedBaseReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : LLClosedBaseKernel.Form :=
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
s 2
+ 27 3
= 28 5
imp 29 7
all 30
imp 31 7
* 5 3
v n5
= 33 34
imp 35 7
all 36
imp 37 7
= 4 34
imp 39 7
all 40
imp 41 7
v n3
+ 2 43
v n4
= 44 45
imp 42 46
+ 34 3
= 48 2
imp 49 7
all 50
imp 51 7
= 43 0
imp 52 53
imp 54 7
imp 47 55
imp 56 7
* 1 11
s 58
= 4 59
imp 60 7
all 61
imp 62 7
v n2
* 3 59
+ 65 1
= 64 66
imp 67 7
all 68
imp 69 7
imp 70 7
imp 63 71
imp 72 7
s 64
+ 74 3
= 75 13
imp 76 7
all 77
imp 78 7
s 11
+ 80 3
* 74 43
s 82
= 81 83
imp 84 7
all 85
imp 86 7
* 3 83
+ 88 11
= 45 89
imp 90 7
all 91
imp 92 7
imp 93 7
imp 87 94
imp 95 7
* 11 2
s 97
+ 98 3
s 74
* 100 43
s 101
= 99 102
imp 103 7
all 104
imp 105 7
* 3 102
+ 107 97
= 45 108
imp 109 7
all 110
imp 111 7
imp 112 7
imp 106 113
imp 114 7
imp 96 115
imp 79 116
all 117
all 118
s 45
+ 120 3
s 34
* 122 11
s 123
= 121 124
imp 125 7
all 126
imp 127 7
* 3 124
+ 129 45
= 64 130
imp 131 7
all 132
imp 133 7
imp 134 7
imp 128 135
imp 136 7
imp 137 7
imp 119 138
imp 139 7
imp 140 7
imp 73 141
imp 142 7
imp 143 7
all 144
imp 145 7
imp 146 7
all 147
imp 148 7
= 13 0
s 27
= 64 151
imp 150 152
+ 1 3
v n8
= 154 155
imp 156 7
all 157
imp 158 7
s 43
+ 160 3
= 161 155
imp 162 7
all 163
imp 164 7
* 155 3
+ 166 43
= 167 151
imp 168 7
all 169
imp 170 7
imp 171 7
imp 165 172
imp 173 7
imp 159 174
imp 175 7
imp 153 176
imp 177 7
= 161 59
imp 179 7
all 180
imp 181 7
+ 65 43
= 64 183
imp 184 7
all 185
imp 186 7
imp 187 7
imp 182 188
imp 189 7
= 75 155
imp 191 7
all 192
imp 193 7
v n10
= 195 0
* 11 11
v n9
+ 197 198
= 3 199
imp 196 200
v n11
= 154 202
imp 203 7
all 204
imp 205 7
= 81 202
imp 207 7
all 208
imp 209 7
* 202 3
+ 211 11
* 64 64
+ 213 195
= 212 214
imp 215 7
all 216
imp 217 7
imp 218 7
imp 210 219
imp 220 7
imp 206 221
imp 222 7
imp 201 223
imp 224 7
s 160
* 226 45
s 227
= 81 228
imp 229 7
all 230
imp 231 7
* 3 228
+ 233 11
= 34 234
imp 235 7
all 236
imp 237 7
imp 238 7
imp 232 239
imp 240 7
imp 241 7
imp 225 242
imp 243 7
imp 244 7
all 245
imp 246 7
imp 96 247
imp 194 248
all 249
all 250
s 5
* 252 11
s 253
= 154 254
imp 255 7
all 256
imp 257 7
* 3 254
+ 259 0
= 64 260
imp 261 7
all 262
imp 263 7
imp 264 7
imp 258 265
imp 266 7
imp 267 7
imp 251 268
imp 269 7
imp 270 7
imp 190 271
imp 272 7
imp 273 7
imp 178 274
imp 275 7
imp 276 7
all 277
imp 278 7
imp 279 7
all 280
imp 281 7
imp 282 7
all 283
imp 284 7
s 3
= 34 286
* 1 43
s 288
= 4 289
imp 290 7
all 291
imp 292 7
* 3 289
+ 294 1
= 45 295
imp 296 7
all 297
imp 298 7
imp 299 7
imp 293 300
imp 301 7
= 154 59
imp 303 7
all 304
imp 305 7
+ 65 0
= 64 307
imp 308 7
all 309
imp 310 7
imp 311 7
imp 306 312
imp 313 7
+ 122 3
* 151 202
= 315 316
imp 317 7
all 318
imp 319 7
* 122 155
s 321
= 121 322
imp 323 7
all 324
imp 325 7
* 3 322
+ 327 45
= 198 328
imp 329 7
all 330
imp 331 7
imp 332 7
imp 326 333
imp 334 7
* 122 5
s 336
= 161 337
imp 338 7
all 339
imp 340 7
* 3 337
+ 342 43
= 13 343
imp 344 7
all 345
imp 346 7
imp 347 7
imp 341 348
imp 349 7
s 122
* 351 155
s 352
= 75 353
imp 354 7
all 355
imp 356 7
* 3 353
+ 358 64
= 198 359
imp 360 7
all 361
imp 362 7
imp 363 7
imp 357 364
imp 365 7
* 351 5
s 367
= 81 368
imp 369 7
all 370
imp 371 7
* 3 368
+ 373 11
= 13 374
imp 375 7
all 376
imp 377 7
imp 378 7
imp 372 379
imp 380 7
v n15
= 75 382
imp 383 7
all 384
imp 385 7
= 81 382
imp 387 7
all 388
imp 389 7
imp 390 7
imp 386 391
imp 392 7
* 2 34
* 27 45
+ 394 395
v n16
* 397 11
+ 396 398
* 397 3
+ 43 400
= 399 401
imp 402 7
all 403
imp 404 7
imp 405 7
all 406
imp 407 7
* 2 45
+ 34 409
+ 410 398
+ 64 400
= 411 412
imp 413 7
all 414
imp 415 7
imp 416 7
all 417
imp 418 7
imp 419 7
imp 408 420
imp 421 7
imp 422 7
imp 393 423
imp 424 7
imp 381 425
imp 366 426
imp 350 427
imp 335 428
imp 320 429
all 430
all 431
all 432
all 433
all 434
* 151 5
s 436
* 437 43
s 438
= 4 439
imp 440 7
all 441
imp 442 7
* 3 439
+ 444 1
= 45 445
imp 446 7
all 447
imp 448 7
imp 449 7
imp 443 450
imp 451 7
* 437 11
s 453
= 154 454
imp 455 7
all 456
imp 457 7
* 3 454
+ 459 0
= 64 460
imp 461 7
all 462
imp 463 7
imp 464 7
imp 458 465
imp 466 7
imp 467 7
imp 452 468
imp 469 7
imp 470 7
imp 435 471
imp 472 7
imp 473 7
imp 314 474
imp 475 7
imp 476 7
imp 302 477
imp 478 7
imp 479 7
all 480
imp 481 7
imp 482 7
all 483
imp 484 7
imp 485 7
all 486
imp 487 7
imp 488 7
all 489
imp 490 7
* 2 202
= 315 492
imp 493 7
all 494
imp 495 7
imp 496 429
all 497
all 498
all 499
all 500
all 501
* 2 5
s 503
* 504 43
s 505
= 315 506
imp 507 7
all 508
imp 509 7
* 3 506
+ 511 34
= 45 512
imp 513 7
all 514
imp 515 7
imp 516 7
imp 510 517
imp 518 7
* 504 11
s 520
= 154 521
imp 522 7
all 523
imp 524 7
* 3 521
+ 526 0
= 64 527
imp 528 7
all 529
imp 530 7
imp 531 7
imp 525 532
imp 533 7
imp 534 7
imp 519 535
imp 536 7
imp 537 7
imp 502 538
imp 539 7
imp 540 7
imp 314 541
imp 542 7
imp 543 7
imp 302 544
imp 545 7
imp 546 7
all 547
imp 548 7
imp 549 7
all 550
imp 551 7
imp 552 7
all 553
imp 554 7
imp 555 7
all 556
imp 557 7
imp 558 7
imp 491 559
imp 560 7
imp 287 561
imp 285 562
imp 149 563
imp 57 564
imp 42 565
imp 38 566
imp 32 567
imp 26 568
all 569
all 570
all 571
all 572
all 573
all 574
v n14
= 315 576
imp 577 7
all 578
imp 579 7
imp 580 429
all 581
all 582
all 583
all 584
all 585
s 155
+ 587 3
s 198
* 589 43
s 590
= 588 591
imp 592 7
all 593
imp 594 7
* 3 591
+ 596 155
= 45 597
imp 598 7
all 599
imp 600 7
imp 601 7
imp 595 602
imp 603 7
s 13
+ 605 3
* 589 11
s 607
= 606 608
imp 609 7
all 610
imp 611 7
* 3 608
+ 613 13
= 64 614
imp 615 7
all 616
imp 617 7
imp 618 7
imp 612 619
imp 620 7
imp 621 7
imp 604 622
imp 623 7
imp 624 7
imp 586 625
imp 626 7
imp 627 7
imp 314 628
imp 629 7
imp 630 7
imp 302 631
imp 632 7
imp 633 7
all 634
imp 635 7
imp 636 7
all 637
imp 638 7
imp 639 7
all 640
imp 641 7
imp 642 7
all 643
imp 644 7
+ 252 3
= 646 591
imp 647 7
all 648
imp 649 7
+ 596 5
= 45 651
imp 652 7
all 653
imp 654 7
imp 655 7
imp 650 656
imp 657 7
= 315 608
imp 659 7
all 660
imp 661 7
+ 613 34
= 64 663
imp 664 7
all 665
imp 666 7
imp 667 7
imp 662 668
imp 669 7
imp 670 7
imp 658 671
imp 672 7
imp 673 7
imp 586 674
imp 675 7
imp 676 7
imp 314 677
imp 678 7
imp 679 7
imp 302 680
imp 681 7
imp 682 7
all 683
imp 684 7
imp 685 7
all 686
imp 687 7
imp 688 7
all 689
imp 690 7
imp 691 7
all 692
imp 693 7
= 43 11
= 64 3
imp 696 7
imp 695 697
imp 698 7
imp 694 699
imp 645 700
all 701
all 702
all 703
all 704
all 705
all 706
v n12
= 708 0
= 198 1
imp 709 710
v n13
= 154 712
imp 713 7
all 714
imp 715 7
s 195
+ 717 3
= 718 712
imp 719 7
all 720
imp 721 7
* 712 3
+ 723 195
= 724 1
imp 725 7
all 726
imp 727 7
imp 728 7
imp 722 729
imp 730 7
imp 716 731
imp 732 7
imp 711 733
imp 734 7
= 155 2
imp 709 736
+ 589 3
= 738 712
imp 739 7
all 740
imp 741 7
+ 723 198
= 743 2
imp 744 7
all 745
imp 746 7
imp 747 7
imp 742 748
imp 749 7
imp 716 750
imp 751 7
imp 737 752
imp 753 7
= 13 27
imp 709 755
= 588 712
imp 757 7
all 758
imp 759 7
+ 723 155
= 761 27
imp 762 7
all 763
imp 764 7
imp 765 7
imp 760 766
imp 767 7
imp 716 768
imp 769 7
imp 756 770
imp 771 7
* 202 155
= 5 773
imp 709 774
= 606 712
imp 776 7
all 777
imp 778 7
+ 723 13
* 708 198
= 780 781
imp 782 7
all 783
imp 784 7
imp 785 7
imp 779 786
imp 787 7
imp 716 788
imp 789 7
imp 775 790
imp 791 7
* 13 195
= 34 793
imp 709 794
= 646 712
imp 796 7
all 797
imp 798 7
+ 723 5
* 155 202
= 800 801
imp 802 7
all 803
imp 804 7
imp 805 7
imp 799 806
imp 807 7
imp 716 808
imp 809 7
imp 795 810
imp 811 7
* 34 198
= 45 813
imp 709 814
= 315 712
imp 816 7
all 817
imp 818 7
+ 723 34
* 5 195
= 820 821
imp 822 7
all 823
imp 824 7
imp 825 7
imp 819 826
imp 827 7
imp 716 828
imp 829 7
imp 815 830
imp 831 7
+ 5 45
= 11 833
imp 709 834
= 75 712
imp 836 7
all 837
imp 838 7
+ 723 64
+ 13 34
= 840 841
imp 842 7
all 843
imp 844 7
imp 845 7
imp 839 846
imp 847 7
imp 716 848
imp 849 7
imp 835 850
imp 851 7
* 202 198
= 43 853
imp 709 854
= 121 712
imp 856 7
all 857
imp 858 7
+ 723 45
* 708 195
= 860 861
imp 862 7
all 863
imp 864 7
imp 865 7
imp 859 866
imp 867 7
imp 716 868
imp 869 7
imp 855 870
imp 871 7
* 195 155
= 64 873
imp 709 874
= 161 712
imp 876 7
all 877
imp 878 7
+ 723 43
= 880 853
imp 881 7
all 882
imp 883 7
imp 884 7
imp 879 885
imp 886 7
imp 716 887
imp 888 7
imp 875 889
imp 890 7
+ 43 64
= 3 892
imp 709 893
= 81 712
imp 895 7
all 896
imp 897 7
+ 723 11
+ 45 43
= 899 900
imp 901 7
all 902
imp 903 7
imp 904 7
imp 898 905
imp 906 7
imp 716 907
imp 908 7
imp 894 909
imp 910 7
* 2 712
* 27 708
+ 912 913
* 576 11
+ 914 915
* 576 3
+ 43 917
= 916 918
imp 919 7
all 920
imp 921 7
imp 922 7
all 923
imp 924 7
* 2 708
+ 712 926
+ 927 915
+ 64 917
= 928 929
imp 930 7
all 931
imp 932 7
imp 933 7
all 934
imp 935 7
imp 936 7
imp 925 937
imp 938 7
imp 911 939
imp 891 940
imp 872 941
imp 852 942
imp 832 943
imp 812 944
imp 792 945
imp 772 946
imp 754 947
imp 735 948
all 949
all 950
all 951
all 952
all 953
all 954
all 955
all 956
all 957
all 958
all 959
all 960
all 961
= 154 64
imp 963 7
all 964
imp 965 7
= 11 0
= 3 11
imp 967 968
= 81 64
imp 970 7
all 971
imp 972 7
* 64 3
+ 974 11
= 975 64
imp 976 7
all 977
imp 978 7
imp 979 7
imp 973 980
imp 981 7
imp 966 982
imp 983 7
imp 969 984
imp 985 7
= 3 0
imp 986 987
imp 966 988
all 989
all 990
imp 991 7
imp 962 992
imp 993 7
imp 994 7
imp 707 995
imp 996 7
imp 997 7
imp 575 998
imp 999 7
imp 997 1000
imp 575 1001"
noncomputable def certificate : LLClosedBaseKernel.Proof :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n3
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n4
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
+ 1 3
v n1
* 1 24
s 25
= 23 26
imp 27 9
all 28
imp 29 9
v n2
* 3 26
+ 32 0
= 31 33
imp 34 9
all 35
imp 36 9
imp 37 9
imp 30 38
imp 39 9
v n5
s 41
+ 42 3
v n14
= 43 44
imp 45 9
all 46
imp 47 9
s 13
+ 49 3
v n8
* 42 51
s 52
= 50 53
imp 54 9
all 55
imp 56 9
v n9
* 3 53
+ 59 13
= 58 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 57 65
imp 66 9
s 5
+ 68 3
v n6
* 42 70
s 71
= 69 72
imp 73 9
all 74
imp 75 9
v n7
* 3 72
+ 78 5
= 77 79
imp 80 9
all 81
imp 82 9
imp 83 9
imp 76 84
imp 85 9
s 31
+ 87 3
s 42
* 89 51
s 90
= 88 91
imp 92 9
all 93
imp 94 9
* 3 91
+ 96 31
= 58 97
imp 98 9
all 99
imp 100 9
imp 101 9
imp 95 102
imp 103 9
s 24
+ 105 3
* 89 70
s 107
= 106 108
imp 109 9
all 110
imp 111 9
* 3 108
+ 113 24
= 77 114
imp 115 9
all 116
imp 117 9
imp 118 9
imp 112 119
imp 120 9
v n15
= 88 122
imp 123 9
all 124
imp 125 9
= 106 122
imp 127 9
all 128
imp 129 9
imp 130 9
imp 126 131
imp 132 9
* 2 41
s 2
* 135 13
+ 134 136
v n16
* 138 24
+ 137 139
* 138 3
+ 5 141
= 140 142
imp 143 9
all 144
imp 145 9
imp 146 9
all 147
imp 148 9
* 2 13
+ 41 150
+ 151 139
+ 31 141
= 152 153
imp 154 9
all 155
imp 156 9
imp 157 9
all 158
imp 159 9
imp 160 9
imp 149 161
imp 162 9
imp 163 9
imp 133 164
imp 165 9
imp 121 166
imp 104 167
imp 86 168
imp 67 169
imp 48 170
all 171
all 172
all 173
all 174
all 175
s 51
+ 177 3
s 58
* 179 5
s 180
= 178 181
imp 182 9
all 183
imp 184 9
* 3 181
+ 186 51
= 13 187
imp 188 9
all 189
imp 190 9
imp 191 9
imp 185 192
imp 193 9
s 77
+ 195 3
* 179 24
s 197
= 196 198
imp 199 9
all 200
imp 201 9
* 3 198
+ 203 77
= 31 204
imp 205 9
all 206
imp 207 9
imp 208 9
imp 202 209
imp 210 9
imp 211 9
imp 194 212
imp 213 9
imp 214 9
imp 176 215
imp 216 9
imp 217 9
imp 40 218
imp 219 9
imp 220 9
imp 22 221
imp 222 9
imp 223 9
all 224
imp 225 9
imp 226 9
all 227
imp 228 9
imp 229 9
all 230
imp 231 9
imp 232 9
all 233
imp 234 9
s 70
+ 236 3
= 237 181
imp 238 9
all 239
imp 240 9
+ 186 70
= 13 242
imp 243 9
all 244
imp 245 9
imp 246 9
imp 241 247
imp 248 9
= 43 198
imp 250 9
all 251
imp 252 9
+ 203 41
= 31 254
imp 255 9
all 256
imp 257 9
imp 258 9
imp 253 259
imp 260 9
imp 261 9
imp 249 262
imp 263 9
imp 264 9
imp 176 265
imp 266 9
imp 267 9
imp 40 268
imp 269 9
imp 270 9
imp 22 271
imp 272 9
imp 273 9
all 274
imp 275 9
imp 276 9
all 277
imp 278 9
imp 279 9
all 280
imp 281 9
imp 282 9
all 283
imp 284 9
= 5 24
= 31 3
imp 287 9
imp 286 288
imp 289 9
imp 285 290
imp 235 291
all 292
all 293
all 294
all 295
all 296
all 297
v n12
= 299 0
= 58 1
imp 300 301
v n13
= 23 303
imp 304 9
all 305
imp 306 9
v n10
s 308
+ 309 3
= 310 303
imp 311 9
all 312
imp 313 9
* 303 3
+ 315 308
= 316 1
imp 317 9
all 318
imp 319 9
imp 320 9
imp 314 321
imp 322 9
imp 307 323
imp 324 9
imp 302 325
imp 326 9
= 51 2
imp 300 328
+ 179 3
= 330 303
imp 331 9
all 332
imp 333 9
+ 315 58
= 335 2
imp 336 9
all 337
imp 338 9
imp 339 9
imp 334 340
imp 341 9
imp 307 342
imp 343 9
imp 329 344
imp 345 9
= 77 135
imp 300 347
= 178 303
imp 349 9
all 350
imp 351 9
+ 315 51
= 353 135
imp 354 9
all 355
imp 356 9
imp 357 9
imp 352 358
imp 359 9
imp 307 360
imp 361 9
imp 348 362
imp 363 9
v n11
* 365 51
= 70 366
imp 300 367
= 196 303
imp 369 9
all 370
imp 371 9
+ 315 77
* 299 58
= 373 374
imp 375 9
all 376
imp 377 9
imp 378 9
imp 372 379
imp 380 9
imp 307 381
imp 382 9
imp 368 383
imp 384 9
* 77 308
= 41 386
imp 300 387
= 237 303
imp 389 9
all 390
imp 391 9
+ 315 70
* 51 365
= 393 394
imp 395 9
all 396
imp 397 9
imp 398 9
imp 392 399
imp 400 9
imp 307 401
imp 402 9
imp 388 403
imp 404 9
* 41 58
= 13 406
imp 300 407
= 43 303
imp 409 9
all 410
imp 411 9
+ 315 41
* 70 308
= 413 414
imp 415 9
all 416
imp 417 9
imp 418 9
imp 412 419
imp 420 9
imp 307 421
imp 422 9
imp 408 423
imp 424 9
+ 70 13
= 24 426
imp 300 427
= 88 303
imp 429 9
all 430
imp 431 9
+ 315 31
+ 77 41
= 433 434
imp 435 9
all 436
imp 437 9
imp 438 9
imp 432 439
imp 440 9
imp 307 441
imp 442 9
imp 428 443
imp 444 9
* 365 58
= 5 446
imp 300 447
= 50 303
imp 449 9
all 450
imp 451 9
+ 315 13
* 299 308
= 453 454
imp 455 9
all 456
imp 457 9
imp 458 9
imp 452 459
imp 460 9
imp 307 461
imp 462 9
imp 448 463
imp 464 9
* 308 51
= 31 466
imp 300 467
= 69 303
imp 469 9
all 470
imp 471 9
+ 315 5
= 473 446
imp 474 9
all 475
imp 476 9
imp 477 9
imp 472 478
imp 479 9
imp 307 480
imp 481 9
imp 468 482
imp 483 9
+ 5 31
= 3 485
imp 300 486
= 106 303
imp 488 9
all 489
imp 490 9
+ 315 24
+ 13 5
= 492 493
imp 494 9
all 495
imp 496 9
imp 497 9
imp 491 498
imp 499 9
imp 307 500
imp 501 9
imp 487 502
imp 503 9
* 2 303
* 135 299
+ 505 506
* 44 24
+ 507 508
* 44 3
+ 5 510
= 509 511
imp 512 9
all 513
imp 514 9
imp 515 9
all 516
imp 517 9
* 2 299
+ 303 519
+ 520 508
+ 31 510
= 521 522
imp 523 9
all 524
imp 525 9
imp 526 9
all 527
imp 528 9
imp 529 9
imp 518 530
imp 531 9
imp 504 532
imp 484 533
imp 465 534
imp 445 535
imp 425 536
imp 405 537
imp 385 538
imp 364 539
imp 346 540
imp 327 541
all 542
all 543
all 544
all 545
all 546
all 547
all 548
all 549
all 550
all 551
all 552
all 553
all 554
= 23 31
imp 556 9
all 557
imp 558 9
= 24 0
= 3 24
imp 560 561
= 106 31
imp 563 9
all 564
imp 565 9
* 31 3
+ 567 24
= 568 31
imp 569 9
all 570
imp 571 9
imp 572 9
imp 566 573
imp 574 9
imp 559 575
imp 576 9
imp 562 577
imp 578 9
= 3 0
imp 579 580
imp 559 581
all 582
all 583
imp 584 9
imp 555 585
imp 586 9
imp 587 9
imp 298 588
imp 589 9
= 4 70
imp 591 9
all 592
imp 593 9
* 24 3
= 595 77
imp 596 9
all 597
imp 598 9
= 3 1
imp 600 9
= 3 70
imp 601 602
imp 599 603
all 604
imp 605 9
imp 594 606
imp 607 9
+ 135 3
= 609 70
imp 610 9
all 611
imp 612 9
* 70 3
= 614 41
imp 615 9
all 616
imp 617 9
= 4 41
imp 619 9
all 620
imp 621 9
+ 2 5
= 623 13
imp 622 624
+ 41 3
= 626 2
imp 627 9
all 628
imp 629 9
= 5 0
imp 630 631
imp 632 9
imp 625 633
imp 634 9
= 4 26
imp 636 9
all 637
imp 638 9
+ 32 1
= 31 640
imp 641 9
all 642
imp 643 9
imp 644 9
imp 639 645
imp 646 9
= 88 77
imp 648 9
all 649
imp 650 9
* 87 5
s 652
= 106 653
imp 654 9
all 655
imp 656 9
* 3 653
+ 658 24
= 13 659
imp 660 9
all 661
imp 662 9
imp 663 9
imp 657 664
imp 665 9
* 24 2
s 667
+ 668 3
s 87
* 670 5
s 671
= 669 672
imp 673 9
all 674
imp 675 9
* 3 672
+ 677 667
= 13 678
imp 679 9
all 680
imp 681 9
imp 682 9
imp 676 683
imp 684 9
imp 666 685
imp 651 686
all 687
all 688
* 42 24
s 690
= 50 691
imp 692 9
all 693
imp 694 9
* 3 691
+ 696 13
= 31 697
imp 698 9
all 699
imp 700 9
imp 701 9
imp 695 702
imp 703 9
imp 704 9
imp 689 705
imp 706 9
imp 707 9
imp 647 708
imp 709 9
imp 710 9
all 711
imp 712 9
imp 713 9
all 714
imp 715 9
= 77 0
s 135
= 31 718
imp 717 719
= 23 51
imp 721 9
all 722
imp 723 9
= 69 51
imp 725 9
all 726
imp 727 9
* 51 3
+ 729 5
= 730 718
imp 731 9
all 732
imp 733 9
imp 734 9
imp 728 735
imp 736 9
imp 724 737
imp 738 9
imp 720 739
imp 740 9
= 69 26
imp 742 9
all 743
imp 744 9
+ 32 5
= 31 746
imp 747 9
all 748
imp 749 9
imp 750 9
imp 745 751
imp 752 9
= 88 51
imp 754 9
all 755
imp 756 9
= 308 0
* 24 24
+ 759 58
= 3 760
imp 758 761
= 23 365
imp 763 9
all 764
imp 765 9
= 106 365
imp 767 9
all 768
imp 769 9
* 365 3
+ 771 24
* 31 31
+ 773 308
= 772 774
imp 775 9
all 776
imp 777 9
imp 778 9
imp 770 779
imp 780 9
imp 766 781
imp 782 9
imp 762 783
imp 784 9
s 68
* 786 13
s 787
= 106 788
imp 789 9
all 790
imp 791 9
* 3 788
+ 793 24
= 41 794
imp 795 9
all 796
imp 797 9
imp 798 9
imp 792 799
imp 800 9
imp 801 9
imp 785 802
imp 803 9
imp 804 9
all 805
imp 806 9
imp 666 807
imp 757 808
all 809
all 810
* 236 24
s 812
= 23 813
imp 814 9
all 815
imp 816 9
* 3 813
+ 818 0
= 31 819
imp 820 9
all 821
imp 822 9
imp 823 9
imp 817 824
imp 825 9
imp 826 9
imp 811 827
imp 828 9
imp 829 9
imp 753 830
imp 831 9
imp 832 9
imp 741 833
imp 834 9
imp 835 9
all 836
imp 837 9
imp 838 9
all 839
imp 840 9
imp 841 9
all 842
imp 843 9
s 3
= 41 845
* 718 365
= 43 847
imp 848 9
all 849
imp 850 9
imp 851 170
all 852
all 853
all 854
all 855
all 856
* 718 70
s 858
* 859 5
s 860
= 4 861
imp 862 9
all 863
imp 864 9
* 3 861
+ 866 1
= 13 867
imp 868 9
all 869
imp 870 9
imp 871 9
imp 865 872
imp 873 9
* 859 24
s 875
= 23 876
imp 877 9
all 878
imp 879 9
* 3 876
+ 881 0
= 31 882
imp 883 9
all 884
imp 885 9
imp 886 9
imp 880 887
imp 888 9
imp 889 9
imp 874 890
imp 891 9
imp 892 9
imp 857 893
imp 894 9
imp 895 9
imp 40 896
imp 897 9
imp 898 9
imp 22 899
imp 900 9
imp 901 9
all 902
imp 903 9
imp 904 9
all 905
imp 906 9
imp 907 9
all 908
imp 909 9
imp 910 9
all 911
imp 912 9
* 2 365
= 43 914
imp 915 9
all 916
imp 917 9
imp 918 170
all 919
all 920
all 921
all 922
all 923
* 2 70
s 925
* 926 5
s 927
= 43 928
imp 929 9
all 930
imp 931 9
* 3 928
+ 933 41
= 13 934
imp 935 9
all 936
imp 937 9
imp 938 9
imp 932 939
imp 940 9
* 926 24
s 942
= 23 943
imp 944 9
all 945
imp 946 9
* 3 943
+ 948 0
= 31 949
imp 950 9
all 951
imp 952 9
imp 953 9
imp 947 954
imp 955 9
imp 956 9
imp 941 957
imp 958 9
imp 959 9
imp 924 960
imp 961 9
imp 962 9
imp 40 963
imp 964 9
imp 965 9
imp 22 966
imp 967 9
imp 968 9
all 969
imp 970 9
imp 971 9
all 972
imp 973 9
imp 974 9
all 975
imp 976 9
imp 977 9
all 978
imp 979 9
imp 980 9
imp 913 981
imp 982 9
imp 846 983
imp 844 984
imp 716 985
imp 635 986
imp 622 987
imp 618 988
imp 613 989
imp 608 990
all 991
all 992
all 993
all 994
all 995
all 996
hyp
mp 997 998 998
mp 590 999 998
intro 1000
intro 1001
intro 1002"
run_cmd LLClosedBaseMeta.Checked.install ``target ``certificate `LLClosedBaseReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ LLClosedBaseKernel.Derives .pa [] target :=
  (LLClosedBaseKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : LLClosedBaseKernel.Env) : LLClosedBaseKernel.Holds ρ target :=
  LLClosedBaseKernel.accept_sound verified ρ
theorem paConsistent : ¬ LLClosedBaseKernel.Derives .pa [] .bot := LLClosedBaseKernel.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n0 * n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((n1 = 0) → (n6 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n1) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n1) → False)) → False) → (((∀ n9 : Nat, ((((n1 * n9) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + n6)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((((((n1 = 0) → (n11 = ((n10 * n10) + n2))) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n1) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n1) → False)) → False) → (((∀ n12 : Nat, ((((n1 * n12) + n11) = ((n10 * n10) + n2)) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n0 = (Nat.succ n5)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n10) + n15) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)) → False)) → False) → False)) → False) → ((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n0) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, ((((((Nat.succ (Nat.succ 0)) * n11) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n12)) + (n0 * n15)) = (n13 + (n0 * n16))) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n11 + ((Nat.succ (Nat.succ 0)) * n12)) + (n0 * n15)) = (n14 + (n0 * n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n9))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n10) + n15) = ((Nat.succ (Nat.succ 0)) * n4)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)) → False)) → False) → False)) → False) → ((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n0) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, ((((((Nat.succ (Nat.succ 0)) * n11) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n12)) + (n0 * n15)) = (n13 + (n0 * n16))) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n11 + ((Nat.succ (Nat.succ 0)) * n12)) + (n0 * n15)) = (n14 + (n0 * n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n7))) + n5)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n9))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n10) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)) → False)) → False) → False)) → False) → ((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n0) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, ((((((Nat.succ (Nat.succ 0)) * n11) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n12)) + (n0 * n15)) = (n13 + (n0 * n16))) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n11 + ((Nat.succ (Nat.succ 0)) * n12)) + (n0 * n15)) = (n14 + (n0 * n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n10 : Nat, ((((Nat.succ n2) + n10) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n1) * n7))) + n2)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n3) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n10) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)) → False)) → False) → False)) → False) → ((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n0) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, ((((((Nat.succ (Nat.succ 0)) * n11) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n12)) + (n0 * n15)) = (n13 + (n0 * n16))) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n11 + ((Nat.succ (Nat.succ 0)) * n12)) + (n0 * n15)) = (n14 + (n0 * n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n10 : Nat, ((((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n2 = n4) → ((n3 = n5) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((((n0 = 0) → (n3 = (Nat.succ 0))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n0) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n3) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((n0 * n13) + n3) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n4 = (Nat.succ (Nat.succ 0)))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n0) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n4) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((n0 * n13) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n5 = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n0) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n5) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((n0 * n13) + n5) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n6 = (n1 * n4))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n0) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n6) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((n0 * n13) + n6) = (n1 * n4)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n7 = (n5 * n2))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n0) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n7) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((n0 * n13) + n7) = (n5 * n2)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n8 = (n7 * n3))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n0) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((n0 * n13) + n8) = (n7 * n3)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n11 = (n6 + n8))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n0) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((n0 * n13) + n11) = (n6 + n8)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n9 = (n1 * n3))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n0) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((n0 * n13) + n9) = (n1 * n3)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n10 = (n2 * n4))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n0) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((n0 * n13) + n10) = (n2 * n4)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n12 = (n9 + n10))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n0) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((n0 * n13) + n12) = (n9 + n10)) → False)) → False) → False)) → False)) → False)) → False) → ((((∀ n13 : Nat, (((∀ n14 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) + (n0 * n13)) = (n11 + (n0 * n14))) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, ((((n1 + ((Nat.succ (Nat.succ 0)) * n2)) + (n0 * n13)) = (n12 + (n0 * n14))) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (((((n0 = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((n0 * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = 0))))) → False)) → False) → False)) → False) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0)))) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n0 * n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((n1 = 0) → (n6 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n1) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n1) → False)) → False) → (((∀ n9 : Nat, ((((n1 * n9) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + n6)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((((((n1 = 0) → (n11 = ((n10 * n10) + n2))) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n1) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n1) → False)) → False) → (((∀ n12 : Nat, ((((n1 * n12) + n11) = ((n10 * n10) + n2)) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n0 = (Nat.succ n5)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n10) + n15) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)) → False)) → False) → False)) → False) → ((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n0) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, ((((((Nat.succ (Nat.succ 0)) * n11) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n12)) + (n0 * n15)) = (n13 + (n0 * n16))) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n11 + ((Nat.succ (Nat.succ 0)) * n12)) + (n0 * n15)) = (n14 + (n0 * n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n9))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n10) + n15) = ((Nat.succ (Nat.succ 0)) * n4)) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)) → False)) → False) → False)) → False) → ((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n0) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, ((((((Nat.succ (Nat.succ 0)) * n11) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n12)) + (n0 * n15)) = (n13 + (n0 * n16))) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n11 + ((Nat.succ (Nat.succ 0)) * n12)) + (n0 * n15)) = (n14 + (n0 * n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n7))) + n5)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n9))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n10) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)) → False)) → False) → False)) → False) → ((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n0) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, ((((((Nat.succ (Nat.succ 0)) * n11) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n12)) + (n0 * n15)) = (n13 + (n0 * n16))) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n11 + ((Nat.succ (Nat.succ 0)) * n12)) + (n0 * n15)) = (n14 + (n0 * n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n10 : Nat, ((((Nat.succ n2) + n10) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n1) * n7))) + n2)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n3) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n10) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)) → False)) → False) → False)) → False) → ((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n0) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, ((((((Nat.succ (Nat.succ 0)) * n11) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n12)) + (n0 * n15)) = (n13 + (n0 * n16))) → False)) → False) → False)) → False) → (((∀ n15 : Nat, (((∀ n16 : Nat, ((((n11 + ((Nat.succ (Nat.succ 0)) * n12)) + (n0 * n15)) = (n14 + (n0 * n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → (((((((∀ n10 : Nat, ((((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n2 = n4) → ((n3 = n5) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((((n0 = 0) → (n3 = (Nat.succ 0))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n0) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n3) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((n0 * n13) + n3) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n4 = (Nat.succ (Nat.succ 0)))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n0) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n4) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((n0 * n13) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n5 = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n0) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n5) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((n0 * n13) + n5) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n6 = (n1 * n4))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n0) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n6) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((n0 * n13) + n6) = (n1 * n4)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n7 = (n5 * n2))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n0) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n7) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((n0 * n13) + n7) = (n5 * n2)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n8 = (n7 * n3))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n0) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((n0 * n13) + n8) = (n7 * n3)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n11 = (n6 + n8))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n0) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((n0 * n13) + n11) = (n6 + n8)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n9 = (n1 * n3))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n0) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((n0 * n13) + n9) = (n1 * n3)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n10 = (n2 * n4))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n0) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((n0 * n13) + n10) = (n2 * n4)) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n12 = (n9 + n10))) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n0) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n0) → False)) → False) → (((∀ n13 : Nat, ((((n0 * n13) + n12) = (n9 + n10)) → False)) → False) → False)) → False)) → False)) → False) → ((((∀ n13 : Nat, (((∀ n14 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) + (n0 * n13)) = (n11 + (n0 * n14))) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, ((((n1 + ((Nat.succ (Nat.succ 0)) * n2)) + (n0 * n13)) = (n12 + (n0 * n14))) → False)) → False) → False)) → False) → False)) → False)))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (((((n0 = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((n0 * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = 0))))) → False)) → False) → False)) → False) → False)) → False))) :=
  LLClosedBaseKernel.export_negative verified LLClosedBaseKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n6) = n0)) → ((∃ n6 : Nat, ((n0 * n6) = n1)) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) → (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = (Nat.succ (Nat.succ 0)))) → (n2 = 0))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, ((((n1 = 0) → (n6 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n1)) → ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n1)) ∧ (∃ n9 : Nat, (((n1 * n9) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + n6)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (∃ n11 : Nat, ((((n1 = 0) → (n11 = ((n10 * n10) + n2))) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n1)) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n1)) ∧ (∃ n12 : Nat, (((n1 * n12) + n11) = ((n10 * n10) + n2)))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + 0)))))))))) → ((n0 = (Nat.succ n5)) → ((∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n10) + n15) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4))) → (((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)))) → (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) ∧ (∃ n15 : Nat, (((Nat.succ n14) + n15) = n0))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n11) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n12)) + (n0 * n15)) = (n13 + (n0 * n16))))) ∧ (∃ n15 : Nat, (∃ n16 : Nat, (((n11 + ((Nat.succ (Nat.succ 0)) * n12)) + (n0 * n15)) = (n14 + (n0 * n16))))))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n7))) + (Nat.succ 0))))) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n9))) + 0)))))))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n10) + n15) = ((Nat.succ (Nat.succ 0)) * n4))) → (((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)))) → (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) ∧ (∃ n15 : Nat, (((Nat.succ n14) + n15) = n0))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n11) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n12)) + (n0 * n15)) = (n13 + (n0 * n16))))) ∧ (∃ n15 : Nat, (∃ n16 : Nat, (((n11 + ((Nat.succ (Nat.succ 0)) * n12)) + (n0 * n15)) = (n14 + (n0 * n16))))))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n7))) + n5)))) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n9))) + 0))))))))))))))))))))))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n10) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)))) → (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) ∧ (∃ n15 : Nat, (((Nat.succ n14) + n15) = n0))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n11) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n12)) + (n0 * n15)) = (n13 + (n0 * n16))))) ∧ (∃ n15 : Nat, (∃ n16 : Nat, (((n11 + ((Nat.succ (Nat.succ 0)) * n12)) + (n0 * n15)) = (n14 + (n0 * n16))))))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ n2) + n10) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n1) * n7))) + n2)))) ∧ ((∃ n10 : Nat, (((Nat.succ n3) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n3)))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n10) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)))) → (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) ∧ (∃ n15 : Nat, (((Nat.succ n14) + n15) = n0))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n11) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n12)) + (n0 * n15)) = (n13 + (n0 * n16))))) ∧ (∃ n15 : Nat, (∃ n16 : Nat, (((n11 + ((Nat.succ (Nat.succ 0)) * n12)) + (n0 * n15)) = (n14 + (n0 * n16))))))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n5)))))))))))) → ((n2 = n4) ∧ (n3 = n5)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((((n0 = 0) → (n3 = (Nat.succ 0))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n0)) → ((∃ n13 : Nat, (((Nat.succ n3) + n13) = n0)) ∧ (∃ n13 : Nat, (((n0 * n13) + n3) = (Nat.succ 0)))))) → ((((n0 = 0) → (n4 = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n0)) → ((∃ n13 : Nat, (((Nat.succ n4) + n13) = n0)) ∧ (∃ n13 : Nat, (((n0 * n13) + n4) = (Nat.succ (Nat.succ 0))))))) → ((((n0 = 0) → (n5 = (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n0)) → ((∃ n13 : Nat, (((Nat.succ n5) + n13) = n0)) ∧ (∃ n13 : Nat, (((n0 * n13) + n5) = (Nat.succ (Nat.succ (Nat.succ 0)))))))) → ((((n0 = 0) → (n6 = (n1 * n4))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n0)) → ((∃ n13 : Nat, (((Nat.succ n6) + n13) = n0)) ∧ (∃ n13 : Nat, (((n0 * n13) + n6) = (n1 * n4)))))) → ((((n0 = 0) → (n7 = (n5 * n2))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n0)) → ((∃ n13 : Nat, (((Nat.succ n7) + n13) = n0)) ∧ (∃ n13 : Nat, (((n0 * n13) + n7) = (n5 * n2)))))) → ((((n0 = 0) → (n8 = (n7 * n3))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n0)) → ((∃ n13 : Nat, (((Nat.succ n8) + n13) = n0)) ∧ (∃ n13 : Nat, (((n0 * n13) + n8) = (n7 * n3)))))) → ((((n0 = 0) → (n11 = (n6 + n8))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n0)) → ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) ∧ (∃ n13 : Nat, (((n0 * n13) + n11) = (n6 + n8)))))) → ((((n0 = 0) → (n9 = (n1 * n3))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n0)) → ((∃ n13 : Nat, (((Nat.succ n9) + n13) = n0)) ∧ (∃ n13 : Nat, (((n0 * n13) + n9) = (n1 * n3)))))) → ((((n0 = 0) → (n10 = (n2 * n4))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n0)) → ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n0)) ∧ (∃ n13 : Nat, (((n0 * n13) + n10) = (n2 * n4)))))) → ((((n0 = 0) → (n12 = (n9 + n10))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n0)) → ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n0)) ∧ (∃ n13 : Nat, (((n0 * n13) + n12) = (n9 + n10)))))) → ((∃ n13 : Nat, (∃ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) + (n0 * n13)) = (n11 + (n0 * n14))))) ∧ (∃ n13 : Nat, (∃ n14 : Nat, (((n1 + ((Nat.succ (Nat.succ 0)) * n2)) + (n0 * n13)) = (n12 + (n0 * n14))))))))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((((n0 = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) ∧ (∃ n2 : Nat, (((n0 * n2) + n1) = n0))))) → (n1 = 0))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n6) = n0)) → ((∃ n6 : Nat, ((n0 * n6) = n1)) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) → (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = (Nat.succ (Nat.succ 0)))) → (n2 = 0))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, ((((n1 = 0) → (n6 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n1)) → ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n1)) ∧ (∃ n9 : Nat, (((n1 * n9) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + n6)))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (∃ n11 : Nat, ((((n1 = 0) → (n11 = ((n10 * n10) + n2))) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n1)) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n1)) ∧ (∃ n12 : Nat, (((n1 * n12) + n11) = ((n10 * n10) + n2)))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + 0)))))))))) → ((n0 = (Nat.succ n5)) → ((∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n10) + n15) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4))) → (((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)))) → (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) ∧ (∃ n15 : Nat, (((Nat.succ n14) + n15) = n0))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n11) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n12)) + (n0 * n15)) = (n13 + (n0 * n16))))) ∧ (∃ n15 : Nat, (∃ n16 : Nat, (((n11 + ((Nat.succ (Nat.succ 0)) * n12)) + (n0 * n15)) = (n14 + (n0 * n16))))))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n7))) + (Nat.succ 0))))) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) * n9))) + 0)))))))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n10) + n15) = ((Nat.succ (Nat.succ 0)) * n4))) → (((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)))) → (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) ∧ (∃ n15 : Nat, (((Nat.succ n14) + n15) = n0))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n11) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n12)) + (n0 * n15)) = (n13 + (n0 * n16))))) ∧ (∃ n15 : Nat, (∃ n16 : Nat, (((n11 + ((Nat.succ (Nat.succ 0)) * n12)) + (n0 * n15)) = (n14 + (n0 * n16))))))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n7))) + n5)))) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n4)) * n9))) + 0))))))))))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n10) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)))) → (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) ∧ (∃ n15 : Nat, (((Nat.succ n14) + n15) = n0))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n11) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n12)) + (n0 * n15)) = (n13 + (n0 * n16))))) ∧ (∃ n15 : Nat, (∃ n16 : Nat, (((n11 + ((Nat.succ (Nat.succ 0)) * n12)) + (n0 * n15)) = (n14 + (n0 * n16))))))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ n2) + n10) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n1) * n7))) + n2)))) ∧ ((∃ n10 : Nat, (((Nat.succ n3) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n3)))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n10) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n10) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ n10) * n7))) + n11)))) → (((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ n10) * n9))) + n12)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n7))) + n13)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n14)))) → (((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) ∧ (∃ n15 : Nat, (((Nat.succ n14) + n15) = n0))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n11) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n12)) + (n0 * n15)) = (n13 + (n0 * n16))))) ∧ (∃ n15 : Nat, (∃ n16 : Nat, (((n11 + ((Nat.succ (Nat.succ 0)) * n12)) + (n0 * n15)) = (n14 + (n0 * n16))))))))))))))))) ∧ (((∃ n10 : Nat, (((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n5)))))))))))) → ((n2 = n4) ∧ (n3 = n5)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((((n0 = 0) → (n3 = (Nat.succ 0))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n0)) → ((∃ n13 : Nat, (((Nat.succ n3) + n13) = n0)) ∧ (∃ n13 : Nat, (((n0 * n13) + n3) = (Nat.succ 0)))))) → ((((n0 = 0) → (n4 = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n0)) → ((∃ n13 : Nat, (((Nat.succ n4) + n13) = n0)) ∧ (∃ n13 : Nat, (((n0 * n13) + n4) = (Nat.succ (Nat.succ 0))))))) → ((((n0 = 0) → (n5 = (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n0)) → ((∃ n13 : Nat, (((Nat.succ n5) + n13) = n0)) ∧ (∃ n13 : Nat, (((n0 * n13) + n5) = (Nat.succ (Nat.succ (Nat.succ 0)))))))) → ((((n0 = 0) → (n6 = (n1 * n4))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n0)) → ((∃ n13 : Nat, (((Nat.succ n6) + n13) = n0)) ∧ (∃ n13 : Nat, (((n0 * n13) + n6) = (n1 * n4)))))) → ((((n0 = 0) → (n7 = (n5 * n2))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n0)) → ((∃ n13 : Nat, (((Nat.succ n7) + n13) = n0)) ∧ (∃ n13 : Nat, (((n0 * n13) + n7) = (n5 * n2)))))) → ((((n0 = 0) → (n8 = (n7 * n3))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n0)) → ((∃ n13 : Nat, (((Nat.succ n8) + n13) = n0)) ∧ (∃ n13 : Nat, (((n0 * n13) + n8) = (n7 * n3)))))) → ((((n0 = 0) → (n11 = (n6 + n8))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n0)) → ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) ∧ (∃ n13 : Nat, (((n0 * n13) + n11) = (n6 + n8)))))) → ((((n0 = 0) → (n9 = (n1 * n3))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n0)) → ((∃ n13 : Nat, (((Nat.succ n9) + n13) = n0)) ∧ (∃ n13 : Nat, (((n0 * n13) + n9) = (n1 * n3)))))) → ((((n0 = 0) → (n10 = (n2 * n4))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n0)) → ((∃ n13 : Nat, (((Nat.succ n10) + n13) = n0)) ∧ (∃ n13 : Nat, (((n0 * n13) + n10) = (n2 * n4)))))) → ((((n0 = 0) → (n12 = (n9 + n10))) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n0)) → ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n0)) ∧ (∃ n13 : Nat, (((n0 * n13) + n12) = (n9 + n10)))))) → ((∃ n13 : Nat, (∃ n14 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)) + (n0 * n13)) = (n11 + (n0 * n14))))) ∧ (∃ n13 : Nat, (∃ n14 : Nat, (((n1 + ((Nat.succ (Nat.succ 0)) * n2)) + (n0 * n13)) = (n12 + (n0 * n14))))))))))))))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((((n0 = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)) ∧ (∃ n2 : Nat, (((n0 * n2) + n1) = n0))))) → (n1 = 0)))))))))) :=
  LLClosedBaseKernel.export_correct verified LLClosedBaseKernel.emptyEnv em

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
end LLClosedBaseReplay
