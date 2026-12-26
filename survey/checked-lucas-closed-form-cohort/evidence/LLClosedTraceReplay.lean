-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact LLClosedTraceReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace LLClosedTraceKernel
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

end LLClosedTraceKernel



namespace LLClosedTraceKernel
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

end LLClosedTraceKernel



namespace LLClosedTraceKernel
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

end LLClosedTraceKernel



namespace LLClosedTraceKernel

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

end LLClosedTraceKernel



namespace LLClosedTraceKernel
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

end LLClosedTraceKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace LLClosedTraceKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``LLClosedTraceKernel.Term.var
  | "z" => some ``LLClosedTraceKernel.Term.zero
  | "s" => some ``LLClosedTraceKernel.Term.succ
  | "+" => some ``LLClosedTraceKernel.Term.add
  | "*" => some ``LLClosedTraceKernel.Term.mul
  | "bot" => some ``LLClosedTraceKernel.Form.bot
  | "=" => some ``LLClosedTraceKernel.Form.eq
  | "in" => some ``LLClosedTraceKernel.Form.mem
  | "imp" => some ``LLClosedTraceKernel.Form.imp
  | "all" => some ``LLClosedTraceKernel.Form.allN
  | "allS" => some ``LLClosedTraceKernel.Form.allS
  | "refl" => some ``LLClosedTraceKernel.Law.refl
  | "inj" => some ``LLClosedTraceKernel.Law.injective
  | "nz" => some ``LLClosedTraceKernel.Law.nonzero
  | "add0" => some ``LLClosedTraceKernel.Law.addZero
  | "addS" => some ``LLClosedTraceKernel.Law.addSucc
  | "mul0" => some ``LLClosedTraceKernel.Law.mulZero
  | "mulS" => some ``LLClosedTraceKernel.Law.mulSucc
  | "?" => some ``LLClosedTraceKernel.Proof.hole
  | "hyp" => some ``LLClosedTraceKernel.Proof.hyp
  | "law" => some ``LLClosedTraceKernel.Proof.law
  | "intro" => some ``LLClosedTraceKernel.Proof.intro
  | "mp" => some ``LLClosedTraceKernel.Proof.app
  | "dne" => some ``LLClosedTraceKernel.Proof.dne
  | "gen" => some ``LLClosedTraceKernel.Proof.genN
  | "genS" => some ``LLClosedTraceKernel.Proof.genS
  | "spec" => some ``LLClosedTraceKernel.Proof.specN
  | "specS" => some ``LLClosedTraceKernel.Proof.specS
  | "subst" => some ``LLClosedTraceKernel.Proof.subst
  | "ind" => some ``LLClosedTraceKernel.Proof.ind
  | "comp" => some ``LLClosedTraceKernel.Proof.comp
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

end LLClosedTraceKernel.Export



namespace LLClosedTraceMeta.Direct
open LLClosedTraceKernel Lean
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
  | term (t : LLClosedTraceKernel.Term)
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

def termM : LLClosedTraceKernel.Term → M Expr
  | .var n => do aM ``LLClosedTraceKernel.Term.var #[← natM n]
  | .zero => cM ``LLClosedTraceKernel.Term.zero
  | .succ x => do aM ``LLClosedTraceKernel.Term.succ #[← termM x]
  | .add x y => do aM ``LLClosedTraceKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``LLClosedTraceKernel.Term.mul #[← termM x,← termM y]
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

end LLClosedTraceMeta.Direct

open LLClosedTraceKernel Lean
namespace LLClosedTraceMeta.Checked
open LLClosedTraceMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (LLClosedTraceKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : LLClosedTraceKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : LLClosedTraceKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end LLClosedTraceMeta.Checked

namespace LLClosedTraceMeta.Checked
open LLClosedTraceKernel Lean Direct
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
end LLClosedTraceMeta.Checked



namespace LLClosedTraceReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : LLClosedTraceKernel.Form :=
  peanis_table% "z
s 0
s 1
s 2
v n0
+ 3 4
v n5
* 1 6
s 7
= 5 8
bot
imp 9 10
all 11
imp 12 10
v n6
* 4 8
+ 15 2
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
+ 2 4
v n3
* 1 25
s 26
= 24 27
imp 28 10
all 29
imp 30 10
v n4
* 4 27
+ 33 1
= 32 34
imp 35 10
all 36
imp 37 10
imp 38 10
imp 31 39
imp 40 10
s 3
s 42
+ 43 4
v n1
* 1 45
s 46
= 44 47
imp 48 10
all 49
imp 50 10
v n2
* 4 47
+ 53 42
= 52 54
imp 55 10
all 56
imp 57 10
imp 58 10
imp 51 59
imp 60 10
v n7
s 62
+ 63 4
v n8
= 64 65
imp 66 10
all 67
imp 68 10
s 14
+ 70 4
v n13
* 63 72
s 73
= 71 74
imp 75 10
all 76
imp 77 10
v n14
* 4 74
+ 80 14
= 79 81
imp 82 10
all 83
imp 84 10
imp 85 10
imp 78 86
imp 87 10
s 6
+ 89 4
v n11
* 63 91
s 92
= 90 93
imp 94 10
all 95
imp 96 10
v n12
* 4 93
+ 99 6
= 98 100
imp 101 10
all 102
imp 103 10
imp 104 10
imp 97 105
imp 106 10
s 32
+ 108 4
v n9
* 63 110
s 111
= 109 112
imp 113 10
all 114
imp 115 10
v n10
* 4 112
+ 118 32
= 117 119
imp 120 10
all 121
imp 122 10
imp 123 10
imp 116 124
imp 125 10
s 25
+ 127 4
s 63
* 129 72
s 130
= 128 131
imp 132 10
all 133
imp 134 10
* 4 131
+ 136 25
= 79 137
imp 138 10
all 139
imp 140 10
imp 141 10
imp 135 142
imp 143 10
s 52
+ 145 4
* 129 91
s 147
= 146 148
imp 149 10
all 150
imp 151 10
* 4 148
+ 153 52
= 98 154
imp 155 10
all 156
imp 157 10
imp 158 10
imp 152 159
imp 160 10
s 45
+ 162 4
* 129 110
s 164
= 163 165
imp 166 10
all 167
imp 168 10
* 4 165
+ 170 45
= 117 171
imp 172 10
all 173
imp 174 10
imp 175 10
imp 169 176
imp 177 10
* 6 6
* 32 32
* 3 180
+ 179 181
= 52 182
* 6 32
* 2 184
= 45 185
+ 4 2
* 25 25
= 187 188
imp 189 10
imp 186 190
imp 191 10
imp 192 10
imp 183 193
imp 194 10
imp 178 195
imp 161 196
imp 144 197
imp 126 198
imp 107 199
imp 88 200
imp 69 201
all 202
all 203
all 204
all 205
all 206
all 207
all 208
* 108 110
s 210
= 128 211
imp 212 10
all 213
imp 214 10
* 4 211
+ 216 25
= 117 217
imp 218 10
all 219
imp 220 10
imp 221 10
imp 215 222
imp 223 10
* 108 62
s 225
= 146 226
imp 227 10
all 228
imp 229 10
* 4 226
+ 231 52
= 65 232
imp 233 10
all 234
imp 235 10
imp 236 10
imp 230 237
imp 238 10
* 108 6
s 240
= 163 241
imp 242 10
all 243
imp 244 10
* 4 241
+ 246 45
= 14 247
imp 248 10
all 249
imp 250 10
imp 251 10
imp 245 252
imp 253 10
* 52 52
* 45 45
* 3 256
+ 1 257
= 255 258
* 2 52
= 4 260
imp 261 10
imp 259 262
imp 263 10
imp 254 264
imp 239 265
imp 224 266
all 267
all 268
all 269
imp 209 270
all 271
imp 61 272
imp 41 273
imp 23 274
all 275
all 276
all 277
all 278
all 279
all 280"
noncomputable def certificate : LLClosedTraceKernel.Proof :=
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
s 17
+ 159 1
= 160 6
imp 161 89
all 162
imp 163 89
imp 108 164
all 165
all 166
= 7 5
imp 168 89
all 169
imp 170 89
imp 171 89
all 172
= 1 0
imp 174 89
s 1
= 5 176
imp 177 89
all 178
imp 179 89
imp 175 180
all 181
imp 108 89
= 8 17
imp 184 89
all 185
imp 186 89
imp 183 187
all 188
all 189
imp 104 89
= 160 5
imp 192 89
all 193
imp 194 89
imp 191 195
imp 108 196
all 197
all 198
imp 187 104
imp 108 200
all 201
all 202
= 7 17
imp 204 89
all 205
imp 206 89
imp 183 207
all 208
all 209
s 127
+ 211 1
v n5
s 213
= 212 214
imp 215 89
all 216
imp 217 89
* 211 5
+ 219 112
= 220 213
* 211 1
+ 222 17
= 223 213
imp 224 187
imp 221 225
imp 218 226
all 227
all 228
all 229
all 230
all 231
all 232
s 112
= 160 234
imp 235 89
all 236
imp 237 89
* 234 1
+ 239 17
= 240 127
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 7 234
imp 248 89
all 249
imp 250 89
+ 239 5
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 251 257
imp 258 89
imp 259 104
imp 247 260
all 261
all 262
all 263
all 264
* 159 112
s 266
= 7 267
imp 268 89
all 269
imp 270 89
* 1 267
+ 272 5
= 127 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
* 267 1
+ 281 5
= 282 127
imp 283 89
all 284
imp 285 89
imp 286 89
imp 271 287
imp 288 89
imp 280 289
all 290
all 291
all 292
all 293
* 234 127
s 295
= 160 296
imp 297 89
all 298
imp 299 89
* 1 296
+ 301 17
= 213 302
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
= 7 296
imp 310 89
all 311
imp 312 89
+ 301 5
= 213 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 313 319
imp 320 89
imp 321 104
imp 309 322
all 323
all 324
all 325
all 326
all 327
+ 51 1
= 329 6
imp 330 89
all 331
imp 332 89
all 333
= 252 17
imp 335 89
all 336
imp 337 89
imp 338 89
imp 251 339
imp 340 89
imp 341 89
all 342
imp 343 89
all 344
all 345
imp 289 280
all 347
all 348
all 349
all 350
imp 280 89
all 352
imp 353 89
all 354
all 355
all 356
* 213 213
s 51
s 359
* 127 127
* 360 361
+ 51 362
= 358 363
* 359 213
= 112 365
imp 366 89
imp 364 367
imp 368 89
+ 358 362
= 17 370
* 213 127
* 359 372
= 5 373
+ 1 359
* 112 112
= 375 376
imp 377 89
imp 374 378
imp 379 89
imp 380 89
imp 371 381
imp 382 89
* 17 17
* 5 5
* 360 385
+ 51 386
= 384 387
* 359 17
= 1 389
imp 390 89
imp 388 391
imp 392 89
imp 383 393
imp 369 394
all 395
all 396
all 397
all 398
all 399
all 400
v n7
s 402
+ 403 1
v n8
= 404 405
imp 406 89
all 407
imp 408 89
v n6
s 410
+ 411 1
v n13
* 403 413
s 414
= 412 415
imp 416 89
all 417
imp 418 89
v n14
* 1 415
+ 421 410
= 420 422
imp 423 89
all 424
imp 425 89
imp 426 89
imp 419 427
imp 428 89
+ 214 1
v n11
* 403 431
s 432
= 430 433
imp 434 89
all 435
imp 436 89
v n12
* 1 433
+ 439 213
= 438 440
imp 441 89
all 442
imp 443 89
imp 444 89
imp 437 445
imp 446 89
v n9
* 403 448
s 449
= 212 450
imp 451 89
all 452
imp 453 89
v n10
* 1 450
+ 456 127
= 455 457
imp 458 89
all 459
imp 460 89
imp 461 89
imp 454 462
imp 463 89
+ 234 1
s 403
* 466 413
s 467
= 465 468
imp 469 89
all 470
imp 471 89
* 1 468
+ 473 112
= 420 474
imp 475 89
all 476
imp 477 89
imp 478 89
imp 472 479
imp 480 89
* 466 431
s 482
= 160 483
imp 484 89
all 485
imp 486 89
* 1 483
+ 488 17
= 438 489
imp 490 89
all 491
imp 492 89
imp 493 89
imp 487 494
imp 495 89
* 466 448
s 497
= 7 498
imp 499 89
all 500
imp 501 89
* 1 498
+ 503 5
= 455 504
imp 505 89
all 506
imp 507 89
imp 508 89
imp 502 509
imp 510 89
imp 511 383
imp 496 512
imp 481 513
imp 464 514
imp 447 515
imp 429 516
imp 409 517
all 518
all 519
all 520
all 521
all 522
all 523
all 524
* 211 448
s 526
= 465 527
imp 528 89
all 529
imp 530 89
* 1 527
+ 532 112
= 455 533
imp 534 89
all 535
imp 536 89
imp 537 89
imp 531 538
imp 539 89
* 211 402
s 541
= 160 542
imp 543 89
all 544
imp 545 89
* 1 542
+ 547 17
= 405 548
imp 549 89
all 550
imp 551 89
imp 552 89
imp 546 553
imp 554 89
* 211 213
s 556
= 7 557
imp 558 89
all 559
imp 560 89
* 1 557
+ 562 5
= 410 563
imp 564 89
all 565
imp 566 89
imp 567 89
imp 561 568
imp 569 89
imp 570 393
imp 555 571
imp 540 572
all 573
all 574
all 575
imp 525 576
s 405
= 404 578
imp 579 89
all 580
imp 581 89
imp 582 517
all 583
all 584
all 585
all 586
all 587
all 588
all 589
s 211
* 591 448
s 592
= 465 593
imp 594 89
all 595
imp 596 89
* 1 593
+ 598 112
= 455 599
imp 600 89
all 601
imp 602 89
imp 603 89
imp 597 604
imp 605 89
* 591 402
s 607
= 160 608
imp 609 89
all 610
imp 611 89
* 1 608
+ 613 17
= 405 614
imp 615 89
all 616
imp 617 89
imp 618 89
imp 612 619
imp 620 89
* 591 213
s 622
= 7 623
imp 624 89
all 625
imp 626 89
* 1 623
+ 628 5
= 410 629
imp 630 89
all 631
imp 632 89
imp 633 89
imp 627 634
imp 635 89
imp 636 393
imp 621 637
imp 606 638
all 639
all 640
all 641
imp 590 642
imp 577 643
all 644
= 404 0
imp 646 89
all 647
imp 648 89
* 403 438
s 650
= 412 651
imp 652 89
all 653
imp 654 89
* 1 651
+ 656 410
= 413 657
imp 658 89
all 659
imp 660 89
imp 661 89
imp 655 662
imp 663 89
* 403 455
s 665
= 430 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 213
= 431 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
* 403 405
s 680
= 212 681
imp 682 89
all 683
imp 684 89
* 1 681
+ 686 127
= 448 687
imp 688 89
all 689
imp 690 89
imp 691 89
imp 685 692
imp 693 89
* 466 438
s 695
= 465 696
imp 697 89
all 698
imp 699 89
* 1 696
+ 701 112
= 413 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 700 707
imp 708 89
* 466 455
s 710
= 160 711
imp 712 89
all 713
imp 714 89
* 1 711
+ 716 17
= 431 717
imp 718 89
all 719
imp 720 89
imp 721 89
imp 715 722
imp 723 89
* 466 405
s 725
= 7 726
imp 727 89
all 728
imp 729 89
* 1 726
+ 731 5
= 448 732
imp 733 89
all 734
imp 735 89
imp 736 89
imp 730 737
imp 738 89
imp 739 383
imp 724 740
imp 709 741
imp 694 742
imp 679 743
imp 664 744
imp 649 745
all 746
all 747
all 748
all 749
all 750
all 751
all 752
* 51 405
s 754
= 465 755
imp 756 89
all 757
imp 758 89
* 1 755
+ 760 112
= 448 761
imp 762 89
all 763
imp 764 89
imp 765 89
imp 759 766
imp 767 89
* 51 410
s 769
= 160 770
imp 771 89
all 772
imp 773 89
* 1 770
+ 775 17
= 402 776
imp 777 89
all 778
imp 779 89
imp 780 89
imp 774 781
imp 782 89
* 51 127
s 784
= 7 785
imp 786 89
all 787
imp 788 89
* 1 785
+ 790 5
= 213 791
imp 792 89
all 793
imp 794 89
imp 795 89
imp 789 796
imp 797 89
imp 798 393
imp 783 799
imp 768 800
all 801
all 802
all 803
imp 753 804
ind 577
= 17 359
= 5 51
s 360
= 1 809
* 1 1
* 360 384
+ 51 812
= 811 813
* 359 1
= 5 815
imp 816 89
imp 814 817
imp 818 89
= 1 112
hyp
refl 17
law 822
subst 820 17 359 821 823
* 359 359
* 360 811
+ 51 826
= 825 827
= 5 825
imp 829 89
imp 828 830
imp 831 89
= 1 17
refl 5
law 834
subst 833 5 51 821 835
* 51 51
* 360 837
+ 51 838
= 825 839
= 1 825
imp 841 89
imp 840 842
imp 843 89
= 1 5
refl 1
law 846
subst 845 1 809 821 847
= 809 825
= 825 1
+ 51 51
+ 51 851
+ 51 852
= 1 839
= 839 329
= 838 1
* 852 51
= 857 1
* 851 51
+ 837 859
= 860 1
+ 51 859
= 862 329
= 859 1
+ 837 837
= 865 1
+ 51 837
= 867 329
spec 56 51 821
refl 867
law 870
subst 868 837 51 869 871
+ 1 837
= 865 873
refl 865
law 875
subst 874 837 51 869 876
subst 866 867 851 872 877
* 851 1
+ 55 55
= 879 880
+ 51 5
* 882 1
+ 55 59
= 883 884
all 885
spec 80 51 821
spec 886 51 887
spec 881 51 888
subst 864 865 851 878 889
refl 862
law 891
subst 863 859 851 890 892
+ 1 859
= 860 894
refl 860
law 896
subst 895 837 51 869 897
subst 861 862 852 893 898
* 852 1
+ 55 879
= 900 901
spec 886 851 887
spec 902 51 903
subst 858 860 852 899 904
* 852 837
= 906 900
refl 906
law 908
subst 907 837 51 869 909
* 1 837
= 838 911
= 360 1
+ 851 51
+ 851 1
+ 51 329
= 915 916
+ 882 1
+ 51 8
= 918 919
all 920
spec 23 51 821
spec 921 51 922
spec 917 51 923
s 851
= 1 914
= 914 1
+ 851 0
s 928
= 929 176
add0 851
law 931
refl 929
law 933
subst 930 928 851 932 934
addS 851 0
law 936
subst 927 929 925 935 937
refl 914
law 939
subst 926 914 925 938 940
= 360 176
= 1 851
= 851 1
+ 51 0
s 945
= 946 176
add0 51
law 948
refl 946
law 950
subst 947 945 51 949 951
addS 51 0
law 953
subst 944 946 359 952 954
refl 851
law 956
subst 943 851 359 955 957
refl 360
law 959
subst 942 359 851 958 960
subst 913 925 914 941 961
subst 913 914 852 924 962
refl 838
law 964
subst 912 360 852 963 965
subst 856 906 857 910 966
subst 856 857 852 905 967
refl 839
law 969
subst 855 838 852 968 970
subst 854 839 853 971 970
* 851 851
= 973 1
+ 851 851
spec 917 851 923
* 51 851
+ 977 977
= 978 1
+ 851 977
= 980 915
= 977 1
* 51 329
+ 837 55
= 983 984
* 51 8
* 51 5
+ 987 55
= 986 988
all 989
spec 74 51 821
spec 990 51 991
spec 985 51 992
subst 982 865 851 878 993
refl 980
law 995
subst 981 977 851 994 996
+ 1 977
= 978 998
refl 978
law 1000
subst 999 977 851 994 1001
subst 979 980 975 997 1002
spec 881 851 888
subst 974 978 975 1003 1004
subst 974 975 853 976 1005
* 851 359
= 1007 879
refl 1007
law 1009
subst 1008 359 851 958 1010
* 1 359
= 825 1012
refl 825
law 1014
subst 1013 359 851 958 1015
subst 850 1007 973 1011 1016
subst 850 973 853 1006 1017
subst 850 853 839 972 1018
mp 840 821 1019
= 809 1
subst 841 825 853 1018 1015
+ 852 51
= 1023 1
+ 51 914
= 1025 329
refl 1025
law 1027
subst 1026 914 852 924 1028
+ 852 1
+ 51 915
= 1030 1031
spec 921 851 922
spec 1032 51 1033
subst 1024 1025 853 1029 1034
s 852
= 1 1023
+ 852 0
s 1038
= 1039 176
add0 852
law 1041
refl 1039
law 1043
subst 1040 1038 852 1042 1044
addS 852 0
law 1046
subst 1024 1039 1036 1045 1047
refl 1023
law 1049
subst 1037 1023 1036 1048 1050
= 809 176
refl 809
law 1053
subst 1052 360 852 963 1054
subst 1021 1036 1023 1051 1055
subst 1021 1023 853 1035 1056
subst 1021 853 825 1022 1057
mp 849 1020 1058
intro 1059
subst 844 809 1 848 1060
subst 832 51 5 836 1061
subst 819 359 17 824 1062
intro 1063
s 809
+ 1065 1
= 1066 785
imp 1067 89
all 1068
imp 1069 89
+ 790 809
= 213 1071
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
imp 1070 1076
imp 1077 89
* 51 213
s 1079
= 160 1080
imp 1081 89
all 1082
imp 1083 89
* 1 1080
+ 1085 17
= 410 1086
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
imp 1084 1091
imp 1092 89
= 7 1080
imp 1094 89
all 1095
imp 1096 89
+ 1085 5
= 410 1098
imp 1099 89
all 1100
imp 1101 89
imp 1102 89
imp 1097 1103
imp 1104 89
imp 1105 104
imp 1093 1106
= 7 770
imp 1108 89
all 1109
imp 1110 89
+ 775 5
= 402 1112
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
imp 1111 1117
imp 1118 89
imp 1119 104
imp 783 1120
all 1121
* 234 402
s 1123
= 160 1124
imp 1125 89
all 1126
imp 1127 89
* 1 1124
+ 1129 17
= 405 1130
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
imp 1128 1135
imp 1136 89
= 7 1124
imp 1138 89
all 1139
imp 1140 89
+ 1129 5
= 405 1142
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
imp 1141 1147
imp 1148 89
imp 1149 104
imp 1137 1150
all 1151
all 1152
= 448 302
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
imp 300 1158
imp 1159 89
= 448 314
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
imp 313 1165
imp 1166 89
imp 1167 104
imp 1160 1168
all 1169
all 1170
all 1171
spec 327 127 821
spec 1172 112 1173
spec 1153 0 1174
spec 1122 1 1175
spec 1107 809 1176
mp 798 1177 821
mp 1078 1178 821
mp 810 1064 1179
intro 1180
+ 359 1
= 1182 770
imp 1183 89
all 1184
imp 1185 89
+ 775 51
= 402 1187
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
imp 1186 1192
imp 1193 89
* 51 402
s 1195
= 465 1196
imp 1197 89
all 1198
imp 1199 89
* 1 1196
+ 1201 112
= 405 1202
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
imp 1200 1207
imp 1208 89
= 7 1196
imp 1210 89
all 1211
imp 1212 89
+ 1201 5
= 405 1214
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
imp 1213 1219
imp 1220 89
= 17 1
imp 1221 1222
imp 1209 1223
= 160 755
imp 1225 89
all 1226
imp 1227 89
+ 760 17
= 448 1229
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
imp 1228 1234
imp 1235 89
= 7 755
imp 1237 89
all 1238
imp 1239 89
+ 760 5
= 448 1241
imp 1242 89
all 1243
imp 1244 89
imp 1245 89
imp 1240 1246
imp 1247 89
imp 1248 104
imp 1236 1249
all 1250
* 234 448
s 1252
= 160 1253
imp 1254 89
all 1255
imp 1256 89
* 1 1253
+ 1258 17
= 455 1259
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
imp 1257 1264
imp 1265 89
= 7 1253
imp 1267 89
all 1268
imp 1269 89
+ 1258 5
= 455 1271
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
imp 1270 1276
imp 1277 89
imp 1278 104
imp 1266 1279
all 1280
all 1281
= 431 302
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
imp 300 1287
imp 1288 89
= 431 314
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
imp 313 1294
imp 1295 89
imp 1296 104
imp 1289 1297
all 1298
all 1299
all 1300
spec 327 410 821
spec 1301 213 1302
spec 1282 0 1303
spec 1251 5 1304
spec 1224 51 1305
mp 783 1306 821
mp 1194 1307 821
mp 808 1181 1308
intro 1309
+ 360 1
= 1311 755
imp 1312 89
all 1313
imp 1314 89
+ 760 359
= 448 1316
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
imp 1315 1321
imp 1322 89
* 51 448
s 1324
= 212 1325
imp 1326 89
all 1327
imp 1328 89
* 1 1325
+ 1330 127
= 455 1331
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
imp 1329 1336
imp 1337 89
= 7 1325
imp 1339 89
all 1340
imp 1341 89
+ 1330 5
= 455 1343
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
imp 1342 1348
imp 1349 89
= 112 1
imp 1350 1351
imp 1338 1352
* 51 455
s 1354
= 160 1355
imp 1356 89
all 1357
imp 1358 89
* 1 1355
+ 1360 17
= 431 1361
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
imp 1359 1366
imp 1367 89
= 7 1355
imp 1369 89
all 1370
imp 1371 89
+ 1360 5
= 431 1373
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1380 104
imp 1368 1381
all 1382
* 234 431
s 1384
= 160 1385
imp 1386 89
all 1387
imp 1388 89
* 1 1385
+ 1390 17
= 438 1391
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
imp 1389 1396
imp 1397 89
= 7 1385
imp 1399 89
all 1400
imp 1401 89
+ 1390 5
= 438 1403
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
imp 1402 1408
imp 1409 89
imp 1410 104
imp 1398 1411
all 1412
all 1413
= 413 302
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
imp 300 1419
imp 1420 89
= 413 314
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
imp 313 1426
imp 1427 89
imp 1428 104
imp 1421 1429
all 1430
all 1431
all 1432
spec 327 405 821
spec 1433 402 1434
spec 1414 0 1435
spec 1383 17 1436
spec 1353 359 1437
mp 768 1438 821
mp 1323 1439 821
mp 807 1310 1440
intro 1441
intro 1442
intro 1443
gen 1444
gen 1445
gen 1446
intro 1447
mp 805 806 1448
* 214 455
s 1450
= 7 1451
imp 1452 89
all 1453
imp 1454 89
* 1 1451
+ 1456 5
= 431 1457
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
imp 1455 1462
imp 1463 89
imp 1464 89
all 1465
* 159 431
s 1467
= 7 1468
imp 1469 89
all 1470
imp 1471 89
* 1 1468
+ 1473 5
= 438 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
imp 1472 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
= 413 273
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 271 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
all 1494
spec 356 448 821
spec 1495 405 1496
spec 1484 112 1497
= 376 813
* 359 112
= 5 1500
imp 1501 89
imp 1499 1502
imp 1503 89
* 411 448
s 1505
= 7 1506
imp 1507 89
all 1508
imp 1509 89
* 1 1506
+ 1511 5
= 455 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
imp 1510 1517
imp 1518 89
imp 1519 89
all 1520
* 159 455
s 1522
= 7 1523
imp 1524 89
all 1525
imp 1526 89
* 1 1523
+ 1528 5
= 431 1529
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
imp 1527 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
= 438 273
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
imp 271 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
all 1549
spec 356 405 821
spec 1550 402 1551
spec 1539 127 1552
* 360 376
+ 51 1554
= 361 1555
* 359 127
= 17 1557
imp 1558 89
imp 1556 1559
imp 1560 89
= 7 681
imp 1562 89
all 1563
imp 1564 89
+ 686 5
= 448 1566
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
imp 1565 1571
imp 1572 89
imp 1573 89
all 1574
* 159 448
s 1576
= 7 1577
imp 1578 89
all 1579
imp 1580 89
* 1 1577
+ 1582 5
= 455 1583
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
imp 1581 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
= 431 273
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 271 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
all 1603
spec 356 402 821
spec 1604 410 1605
spec 1593 213 1606
+ 384 386
= 213 1608
* 359 69
= 127 1610
+ 112 359
= 1612 811
imp 1613 89
imp 1611 1614
imp 1615 89
imp 1616 89
imp 1609 1617
imp 1618 89
+ 376 812
= 410 1620
* 112 17
* 359 1622
= 213 1623
= 375 385
imp 1625 89
imp 1624 1626
imp 1627 89
imp 1628 89
imp 1621 1629
imp 1630 89
* 410 410
* 360 358
+ 51 1633
= 1632 1634
* 359 410
= 1 1636
imp 1637 89
imp 1635 1638
imp 1639 89
imp 1631 1640
imp 1504 1641
+ 361 1554
= 402 1643
* 127 112
* 359 1645
= 5 1646
= 375 384
imp 1648 89
imp 1647 1649
imp 1650 89
imp 1651 89
imp 1644 1652
imp 1653 89
* 402 402
= 1655 387
* 359 402
= 1 1657
imp 1658 89
imp 1656 1659
imp 1660 89
imp 1654 1661
imp 1561 1662
all 1663
= 112 1636
imp 1665 89
imp 1635 1666
imp 1667 89
+ 1632 1633
= 17 1669
* 410 213
* 359 1671
= 5 1672
imp 1673 378
imp 1674 89
imp 1675 89
imp 1670 1676
imp 1677 89
imp 1678 393
imp 1668 1679
all 1680
all 1681
all 1682
= 1655 363
= 112 1657
imp 1685 89
imp 1684 1686
imp 1687 89
+ 1655 362
= 17 1689
* 402 127
* 359 1691
= 5 1692
imp 1693 378
imp 1694 89
imp 1695 89
imp 1690 1696
imp 1697 89
imp 1698 393
imp 1688 1699
all 1700
all 1701
all 1702
all 1703
spec 400 17 821
spec 1704 5 1705
spec 1683 1 1706
spec 397 213 1707
spec 1664 127 1708
spec 1642 112 1709
= 160 666
imp 1711 89
all 1712
imp 1713 89
+ 671 17
= 431 1715
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
imp 1714 1720
imp 1721 89
= 465 651
imp 1723 89
all 1724
imp 1725 89
+ 656 112
= 413 1727
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
imp 1726 1732
imp 1733 89
* 578 413
s 1735
= 212 1736
imp 1737 89
all 1738
imp 1739 89
* 1 1736
+ 1741 127
= 420 1742
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
imp 1740 1747
imp 1748 89
* 578 431
s 1750
= 465 1751
imp 1752 89
all 1753
imp 1754 89
* 1 1751
+ 1756 112
= 438 1757
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
imp 1755 1762
imp 1763 89
* 578 448
s 1765
= 7 1766
imp 1767 89
all 1768
imp 1769 89
* 1 1766
+ 1771 5
= 455 1772
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
imp 1770 1777
imp 1778 89
= 1 1500
imp 1780 89
imp 1499 1781
imp 1782 89
imp 1779 1783
imp 1764 1784
imp 1749 1785
s 448
* 1787 420
s 1788
= 430 1789
imp 1790 89
all 1791
imp 1792 89
v n15
* 1 1789
+ 1795 213
= 1794 1796
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
imp 1793 1801
imp 1802 89
* 1787 438
s 1804
= 160 1805
imp 1806 89
all 1807
imp 1808 89
* 1 1805
+ 1810 17
= 413 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 1809 1816
imp 1817 89
* 1787 455
s 1819
= 7 1820
imp 1821 89
all 1822
imp 1823 89
* 1 1820
+ 1825 5
= 431 1826
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
imp 1824 1831
imp 1832 89
= 361 387
= 1 1557
imp 1835 89
imp 1834 1836
imp 1837 89
imp 1833 1838
imp 1818 1839
imp 1803 1840
all 1841
s 455
* 1843 1794
s 1844
= 465 1845
imp 1846 89
all 1847
imp 1848 89
v n16
* 1 1845
+ 1851 112
= 1850 1852
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
imp 1849 1857
imp 1858 89
* 1843 413
s 1860
= 160 1861
imp 1862 89
all 1863
imp 1864 89
* 1 1861
+ 1866 17
= 420 1867
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
imp 1865 1872
imp 1873 89
* 1843 431
s 1875
= 7 1876
imp 1877 89
all 1878
imp 1879 89
* 1 1876
+ 1881 5
= 438 1882
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
imp 1880 1887
imp 1888 89
imp 1889 393
imp 1874 1890
imp 1859 1891
all 1892
all 1893
spec 1894 17 821
spec 1842 5 1895
spec 1786 1 1896
mp 1734 1897 821
mp 1722 1898 821
mp 1573 1899 821
mp 393 1710 1900
= 212 726
imp 1902 89
all 1903
imp 1904 89
+ 731 127
= 448 1906
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
imp 1905 1911
imp 1912 89
= 430 711
imp 1914 89
all 1915
imp 1916 89
+ 716 213
= 431 1918
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
imp 1917 1923
imp 1924 89
= 412 696
imp 1926 89
all 1927
imp 1928 89
+ 701 410
= 413 1930
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
imp 1929 1935
imp 1936 89
= 404 403
imp 1938 89
all 1939
imp 1940 89
+ 578 1
= 1942 578
imp 1943 89
all 1944
imp 1945 89
= 160 1766
imp 1947 89
all 1948
imp 1949 89
+ 1771 17
= 455 1951
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
imp 1950 1956
imp 1957 89
s 578
* 1959 413
s 1960
= 404 1961
imp 1962 89
all 1963
imp 1964 89
* 1 1961
+ 1966 402
= 420 1967
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
imp 1965 1972
imp 1973 89
* 1959 431
s 1975
= 412 1976
imp 1977 89
all 1978
imp 1979 89
* 1 1976
+ 1981 410
= 438 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1980 1987
imp 1988 89
* 1959 448
s 1990
= 7 1991
imp 1992 89
all 1993
imp 1994 89
* 1 1991
+ 1996 5
= 455 1997
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
imp 1995 2002
imp 2003 89
imp 2004 1631
imp 1989 2005
imp 1974 2006
imp 1958 2007
imp 1764 2008
imp 1749 2009
imp 1946 2010
+ 1787 1
= 2012 1787
imp 2013 89
all 2014
imp 2015 89
= 212 1805
imp 2017 89
all 2018
imp 2019 89
+ 1810 127
= 413 2021
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
imp 2020 2026
imp 2027 89
= 465 1820
imp 2029 89
all 2030
imp 2031 89
+ 1825 112
= 431 2033
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
imp 2032 2038
imp 2039 89
s 1787
* 2041 420
s 2042
= 1942 2043
imp 2044 89
all 2045
imp 2046 89
* 1 2043
+ 2048 405
= 1794 2049
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
imp 2047 2054
imp 2055 89
* 2041 438
s 2057
= 160 2058
imp 2059 89
all 2060
imp 2061 89
* 1 2058
+ 2063 17
= 413 2064
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
imp 2062 2069
imp 2070 89
* 2041 455
s 2072
= 7 2073
imp 2074 89
all 2075
imp 2076 89
* 1 2073
+ 2078 5
= 431 2079
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
imp 2077 2084
imp 2085 89
imp 2086 1654
imp 2071 2087
imp 2056 2088
imp 2040 2089
imp 2028 2090
imp 1803 2091
imp 2016 2092
all 2093
+ 1843 1
= 2095 1843
imp 2096 89
all 2097
imp 2098 89
= 412 1845
imp 2100 89
all 2101
imp 2102 89
+ 1851 410
= 1850 2104
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
imp 2103 2109
imp 2110 89
= 430 1861
imp 2112 89
all 2113
imp 2114 89
+ 1866 213
= 420 2116
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 2115 2121
imp 2122 89
= 212 1876
imp 2124 89
all 2125
imp 2126 89
+ 1881 127
= 438 2128
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
imp 2127 2133
imp 2134 89
s 1843
* 2136 1794
s 2137
= 465 2138
imp 2139 89
all 2140
imp 2141 89
* 1 2138
+ 2143 112
= 1850 2144
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
imp 2142 2149
imp 2150 89
* 2136 413
s 2152
= 160 2153
imp 2154 89
all 2155
imp 2156 89
* 1 2153
+ 2158 17
= 420 2159
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
imp 2157 2164
imp 2165 89
* 2136 431
s 2167
= 7 2168
imp 2169 89
all 2170
imp 2171 89
* 1 2168
+ 2173 5
= 438 2174
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
imp 2172 2179
imp 2180 89
imp 2181 383
imp 2166 2182
imp 2151 2183
imp 2135 2184
imp 2123 2185
imp 2111 2186
imp 2099 2187
all 2188
all 2189
s 431
+ 2191 1
= 2192 2191
imp 2193 89
all 2194
imp 2195 89
* 2191 1850
s 2197
= 404 2198
imp 2199 89
all 2200
imp 2201 89
v n17
* 1 2198
+ 2204 402
= 2203 2205
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
imp 2202 2210
imp 2211 89
* 2191 420
s 2213
= 412 2214
imp 2215 89
all 2216
imp 2217 89
* 1 2214
+ 2219 410
= 1794 2220
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
imp 2218 2225
imp 2226 89
* 2191 438
s 2228
= 212 2229
imp 2230 89
all 2231
imp 2232 89
* 1 2229
+ 2234 127
= 413 2235
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 2233 2240
imp 2241 89
s 2191
* 2243 1850
s 2244
= 465 2245
imp 2246 89
all 2247
imp 2248 89
* 1 2245
+ 2250 112
= 2203 2251
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
imp 2249 2256
imp 2257 89
* 2243 420
s 2259
= 160 2260
imp 2261 89
all 2262
imp 2263 89
* 1 2260
+ 2265 17
= 1794 2266
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
imp 2264 2271
imp 2272 89
* 2243 438
s 2274
= 7 2275
imp 2276 89
all 2277
imp 2278 89
* 1 2275
+ 2280 5
= 413 2281
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
imp 2279 2286
imp 2287 89
imp 2288 1678
imp 2273 2289
imp 2258 2290
imp 2242 2291
imp 2227 2292
imp 2212 2293
imp 2196 2294
all 2295
all 2296
all 2297
s 438
+ 2299 1
= 2300 2299
imp 2301 89
all 2302
imp 2303 89
* 2299 2203
s 2305
= 1942 2306
imp 2307 89
all 2308
imp 2309 89
v n18
* 1 2306
+ 2312 405
= 2311 2313
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
imp 2310 2318
imp 2319 89
* 2299 1794
s 2321
= 430 2322
imp 2323 89
all 2324
imp 2325 89
* 1 2322
+ 2327 213
= 1850 2328
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
imp 2326 2333
imp 2334 89
* 2299 413
s 2336
= 212 2337
imp 2338 89
all 2339
imp 2340 89
* 1 2337
+ 2342 127
= 420 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 2341 2348
imp 2349 89
s 2299
* 2351 2203
s 2352
= 465 2353
imp 2354 89
all 2355
imp 2356 89
* 1 2353
+ 2358 112
= 2311 2359
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 2357 2364
imp 2365 89
* 2351 1794
s 2367
= 160 2368
imp 2369 89
all 2370
imp 2371 89
* 1 2368
+ 2373 17
= 1850 2374
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
imp 2372 2379
imp 2380 89
* 2351 413
s 2382
= 7 2383
imp 2384 89
all 2385
imp 2386 89
* 1 2383
+ 2388 5
= 420 2389
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
imp 2387 2394
imp 2395 89
imp 2396 1698
imp 2381 2397
imp 2366 2398
imp 2350 2399
imp 2335 2400
imp 2320 2401
imp 2304 2402
all 2403
all 2404
all 2405
all 2406
s 413
+ 2408 1
= 2409 2408
imp 2410 89
all 2411
imp 2412 89
* 2408 2311
s 2414
= 412 2415
imp 2416 89
all 2417
imp 2418 89
v n19
* 1 2415
+ 2421 410
= 2420 2422
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 2419 2427
imp 2428 89
* 2408 1850
s 2430
= 430 2431
imp 2432 89
all 2433
imp 2434 89
* 1 2431
+ 2436 213
= 2203 2437
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
imp 2435 2442
imp 2443 89
* 2408 420
s 2445
= 212 2446
imp 2447 89
all 2448
imp 2449 89
* 1 2446
+ 2451 127
= 1794 2452
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
imp 2450 2457
imp 2458 89
s 2408
* 2460 2311
s 2461
= 465 2462
imp 2463 89
all 2464
imp 2465 89
* 1 2462
+ 2467 112
= 2420 2468
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
imp 2466 2473
imp 2474 89
* 2460 1850
s 2476
= 160 2477
imp 2478 89
all 2479
imp 2480 89
* 1 2477
+ 2482 17
= 2203 2483
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
imp 2481 2488
imp 2489 89
* 2460 420
s 2491
= 7 2492
imp 2493 89
all 2494
imp 2495 89
* 1 2492
+ 2497 5
= 1794 2498
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
imp 2496 2503
imp 2504 89
imp 2505 383
imp 2490 2506
imp 2475 2507
imp 2459 2508
imp 2444 2509
imp 2429 2510
imp 2413 2511
all 2512
all 2513
all 2514
all 2515
all 2516
s 420
= 404 2518
imp 2519 89
all 2520
imp 2521 89
* 403 2420
s 2523
= 412 2524
imp 2525 89
all 2526
imp 2527 89
v n20
* 1 2524
+ 2530 410
= 2529 2531
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
imp 2528 2536
imp 2537 89
* 403 2203
s 2539
= 430 2540
imp 2541 89
all 2542
imp 2543 89
* 1 2540
+ 2545 213
= 2311 2546
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
imp 2544 2551
imp 2552 89
* 403 1794
s 2554
= 212 2555
imp 2556 89
all 2557
imp 2558 89
* 1 2555
+ 2560 127
= 1850 2561
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
imp 2559 2566
imp 2567 89
* 466 2420
s 2569
= 465 2570
imp 2571 89
all 2572
imp 2573 89
* 1 2570
+ 2575 112
= 2529 2576
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
imp 2574 2581
imp 2582 89
* 466 2203
s 2584
= 160 2585
imp 2586 89
all 2587
imp 2588 89
* 1 2585
+ 2590 17
= 2311 2591
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
imp 2589 2596
imp 2597 89
* 466 1794
s 2599
= 7 2600
imp 2601 89
all 2602
imp 2603 89
* 1 2600
+ 2605 5
= 1850 2606
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
imp 2604 2611
imp 2612 89
imp 2613 383
imp 2598 2614
imp 2583 2615
imp 2568 2616
imp 2553 2617
imp 2538 2618
imp 2522 2619
all 2620
all 2621
all 2622
all 2623
all 2624
all 2625
spec 2626 410 821
spec 2517 17 2627
spec 2407 5 2628
spec 2298 1 2629
spec 2190 213 2630
spec 2094 127 2631
spec 2011 112 2632
spec 92 411 821
mp 1941 2633 2634
mp 1734 2635 821
mp 1722 2636 821
mp 1573 2637 821
mp 1937 2638 821
mp 1925 2639 821
mp 1913 2640 821
mp 1619 1901 2641
mp 369 821 2642
intro 2643
gen 2644
mp 1575 1607 2645
intro 2646
dne 2647
mp 1561 821 2648
intro 2649
gen 2650
mp 1521 1553 2651
intro 2652
dne 2653
mp 1504 821 2654
intro 2655
gen 2656
mp 1466 1498 2657
intro 2658
dne 2659
intro 2660
intro 2661
intro 2662
gen 2663
gen 2664
gen 2665
intro 2666
mp 525 821 821
mp 576 2667 2668
intro 2669
= 1942 1787
imp 2671 89
all 2672
imp 2673 89
* 578 420
s 2675
= 404 2676
imp 2677 89
all 2678
imp 2679 89
* 1 2676
+ 2681 402
= 1794 2682
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
imp 2680 2687
imp 2688 89
* 578 438
s 2690
= 412 2691
imp 2692 89
all 2693
imp 2694 89
* 1 2691
+ 2696 410
= 413 2697
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
imp 2695 2702
imp 2703 89
* 578 455
s 2705
= 430 2706
imp 2707 89
all 2708
imp 2709 89
* 1 2706
+ 2711 213
= 431 2712
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
imp 2710 2717
imp 2718 89
* 1959 420
s 2720
= 212 2721
imp 2722 89
all 2723
imp 2724 89
* 1 2721
+ 2726 127
= 1794 2727
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
imp 2725 2732
imp 2733 89
* 1959 438
s 2735
= 465 2736
imp 2737 89
all 2738
imp 2739 89
* 1 2736
+ 2741 112
= 413 2742
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
imp 2740 2747
imp 2748 89
* 1959 455
s 2750
= 7 2751
imp 2752 89
all 2753
imp 2754 89
* 1 2751
+ 2756 5
= 431 2757
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
imp 2755 2762
imp 2763 89
= 112 1669
= 17 1672
= 375 361
imp 2767 89
imp 2766 2768
imp 2769 89
imp 2770 89
imp 2765 2771
imp 2772 89
imp 2764 2773
imp 2749 2774
imp 2734 2775
imp 2719 2776
imp 2704 2777
imp 2689 2778
imp 2674 2779
= 2012 1843
imp 2781 89
all 2782
imp 2783 89
* 1787 1794
s 2785
= 1942 2786
imp 2787 89
all 2788
imp 2789 89
* 1 2786
+ 2791 405
= 1850 2792
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
imp 2790 2797
imp 2798 89
* 1787 413
s 2800
= 404 2801
imp 2802 89
all 2803
imp 2804 89
* 1 2801
+ 2806 402
= 420 2807
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
imp 2805 2812
imp 2813 89
* 1787 431
s 2815
= 412 2816
imp 2817 89
all 2818
imp 2819 89
* 1 2816
+ 2821 410
= 438 2822
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
imp 2820 2827
imp 2828 89
* 2041 1794
s 2830
= 430 2831
imp 2832 89
all 2833
imp 2834 89
* 1 2831
+ 2836 213
= 1850 2837
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
imp 2835 2842
imp 2843 89
* 2041 413
s 2845
= 160 2846
imp 2847 89
all 2848
imp 2849 89
* 1 2846
+ 2851 17
= 420 2852
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
imp 2850 2857
imp 2858 89
* 2041 431
s 2860
= 7 2861
imp 2862 89
all 2863
imp 2864 89
* 1 2861
+ 2866 5
= 438 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
imp 2865 2872
imp 2873 89
* 360 1632
+ 1655 2875
= 127 2876
* 402 410
* 359 2878
= 5 2879
= 375 358
imp 2881 89
imp 2880 2882
imp 2883 89
imp 2884 89
imp 2877 2885
imp 2886 89
imp 2874 2887
imp 2859 2888
imp 2844 2889
imp 2829 2890
imp 2814 2891
imp 2799 2892
imp 2784 2893
all 2894
= 2095 2191
imp 2896 89
all 2897
imp 2898 89
* 1843 1850
s 2900
= 2012 2901
imp 2902 89
all 2903
imp 2904 89
* 1 2901
+ 2906 448
= 2203 2907
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
imp 2905 2912
imp 2913 89
* 1843 420
s 2915
= 1942 2916
imp 2917 89
all 2918
imp 2919 89
* 1 2916
+ 2921 405
= 1794 2922
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
imp 2920 2927
imp 2928 89
* 1843 438
s 2930
= 404 2931
imp 2932 89
all 2933
imp 2934 89
* 1 2931
+ 2936 402
= 413 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 2935 2942
imp 2943 89
* 2136 1850
s 2945
= 465 2946
imp 2947 89
all 2948
imp 2949 89
* 1 2946
+ 2951 112
= 2203 2952
imp 2953 89
all 2954
imp 2955 89
imp 2956 89
imp 2950 2957
imp 2958 89
* 2136 420
s 2960
= 160 2961
imp 2962 89
all 2963
imp 2964 89
* 1 2961
+ 2966 17
= 1794 2967
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
imp 2965 2972
imp 2973 89
* 2136 438
s 2975
= 7 2976
imp 2977 89
all 2978
imp 2979 89
* 1 2976
+ 2981 5
= 413 2982
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
imp 2980 2987
imp 2988 89
* 405 405
* 360 1655
+ 2990 2991
= 17 2992
* 405 402
* 359 2994
= 5 2995
= 375 1632
imp 2997 89
imp 2996 2998
imp 2999 89
imp 3000 89
imp 2993 3001
imp 3002 89
imp 2989 3003
imp 2974 3004
imp 2959 3005
imp 2944 3006
imp 2929 3007
imp 2914 3008
imp 2899 3009
all 3010
all 3011
= 2192 2299
imp 3013 89
all 3014
imp 3015 89
* 2191 2203
s 3017
= 2095 3018
imp 3019 89
all 3020
imp 3021 89
* 1 3018
+ 3023 455
= 2311 3024
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
imp 3022 3029
imp 3030 89
* 2191 1794
s 3032
= 2012 3033
imp 3034 89
all 3035
imp 3036 89
* 1 3033
+ 3038 448
= 1850 3039
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
imp 3037 3044
imp 3045 89
* 2191 413
s 3047
= 212 3048
imp 3049 89
all 3050
imp 3051 89
* 1 3048
+ 3053 127
= 420 3054
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
imp 3052 3059
imp 3060 89
* 2243 2203
s 3062
= 465 3063
imp 3064 89
all 3065
imp 3066 89
* 1 3063
+ 3068 112
= 2311 3069
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
imp 3067 3074
imp 3075 89
* 2243 1794
s 3077
= 160 3078
imp 3079 89
all 3080
imp 3081 89
* 1 3078
+ 3083 17
= 1850 3084
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
imp 3082 3089
imp 3090 89
* 2243 413
s 3092
= 7 3093
imp 3094 89
all 3095
imp 3096 89
* 1 3093
+ 3098 5
= 420 3099
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
imp 3097 3104
imp 3105 89
* 448 448
* 360 2990
+ 3107 3108
= 17 3109
* 448 405
* 359 3111
= 5 3112
imp 3113 378
imp 3114 89
imp 3115 89
imp 3110 3116
imp 3117 89
imp 3106 3118
imp 3091 3119
imp 3076 3120
imp 3061 3121
imp 3046 3122
imp 3031 3123
imp 3016 3124
all 3125
all 3126
all 3127
= 2300 2408
imp 3129 89
all 3130
imp 3131 89
* 2299 2311
s 3133
= 2192 3134
imp 3135 89
all 3136
imp 3137 89
* 1 3134
+ 3139 431
= 2420 3140
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
imp 3138 3145
imp 3146 89
* 2299 1850
s 3148
= 430 3149
imp 3150 89
all 3151
imp 3152 89
* 1 3149
+ 3154 213
= 2203 3155
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
imp 3153 3160
imp 3161 89
* 2299 420
s 3163
= 212 3164
imp 3165 89
all 3166
imp 3167 89
* 1 3164
+ 3169 127
= 1794 3170
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
imp 3168 3175
imp 3176 89
* 2351 2311
s 3178
= 465 3179
imp 3180 89
all 3181
imp 3182 89
* 1 3179
+ 3184 112
= 2420 3185
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
imp 3183 3190
imp 3191 89
* 2351 1850
s 3193
= 160 3194
imp 3195 89
all 3196
imp 3197 89
* 1 3194
+ 3199 17
= 2203 3200
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
imp 3198 3205
imp 3206 89
* 2351 420
s 3208
= 7 3209
imp 3210 89
all 3211
imp 3212 89
* 1 3209
+ 3214 5
= 1794 3215
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
imp 3213 3220
imp 3221 89
* 455 455
+ 3223 362
= 17 3224
* 455 127
* 359 3226
= 5 3227
imp 3228 378
imp 3229 89
imp 3230 89
imp 3225 3231
imp 3232 89
imp 3222 3233
imp 3207 3234
imp 3192 3235
imp 3177 3236
imp 3162 3237
imp 3147 3238
imp 3132 3239
all 3240
all 3241
all 3242
all 3243
= 2409 2518
imp 3245 89
all 3246
imp 3247 89
* 2408 2420
s 3249
= 412 3250
imp 3251 89
all 3252
imp 3253 89
* 1 3250
+ 3255 410
= 2529 3256
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 3254 3261
imp 3262 89
* 2408 2203
s 3264
= 430 3265
imp 3266 89
all 3267
imp 3268 89
* 1 3265
+ 3270 213
= 2311 3271
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
imp 3269 3276
imp 3277 89
* 2408 1794
s 3279
= 212 3280
imp 3281 89
all 3282
imp 3283 89
* 1 3280
+ 3285 127
= 1850 3286
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
imp 3284 3291
imp 3292 89
* 2460 2420
s 3294
= 465 3295
imp 3296 89
all 3297
imp 3298 89
* 1 3295
+ 3300 112
= 2529 3301
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
imp 3299 3306
imp 3307 89
* 2460 2203
s 3309
= 160 3310
imp 3311 89
all 3312
imp 3313 89
* 1 3310
+ 3315 17
= 2311 3316
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
imp 3314 3321
imp 3322 89
* 2460 1794
s 3324
= 7 3325
imp 3326 89
all 3327
imp 3328 89
* 1 3325
+ 3330 5
= 1850 3331
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
imp 3329 3336
imp 3337 89
imp 3338 383
imp 3323 3339
imp 3308 3340
imp 3293 3341
imp 3278 3342
imp 3263 3343
imp 3248 3344
all 3345
all 3346
all 3347
all 3348
all 3349
s 1794
= 404 3351
imp 3352 89
all 3353
imp 3354 89
* 403 2529
s 3356
= 412 3357
imp 3358 89
all 3359
imp 3360 89
v n21
* 1 3357
+ 3363 410
= 3362 3364
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
imp 3361 3369
imp 3370 89
* 403 2311
s 3372
= 430 3373
imp 3374 89
all 3375
imp 3376 89
* 1 3373
+ 3378 213
= 2420 3379
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
imp 3377 3384
imp 3385 89
* 403 1850
s 3387
= 212 3388
imp 3389 89
all 3390
imp 3391 89
* 1 3388
+ 3393 127
= 2203 3394
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
imp 3392 3399
imp 3400 89
* 466 2529
s 3402
= 465 3403
imp 3404 89
all 3405
imp 3406 89
* 1 3403
+ 3408 112
= 3362 3409
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
imp 3407 3414
imp 3415 89
* 466 2311
s 3417
= 160 3418
imp 3419 89
all 3420
imp 3421 89
* 1 3418
+ 3423 17
= 2420 3424
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
imp 3422 3429
imp 3430 89
* 466 1850
s 3432
= 7 3433
imp 3434 89
all 3435
imp 3436 89
* 1 3433
+ 3438 5
= 2203 3439
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
imp 3437 3444
imp 3445 89
imp 3446 383
imp 3431 3447
imp 3416 3448
imp 3401 3449
imp 3386 3450
imp 3371 3451
imp 3355 3452
all 3453
all 3454
all 3455
all 3456
all 3457
all 3458
spec 3459 410 821
spec 3350 213 3460
spec 3244 127 3461
spec 3128 112 3462
spec 3012 17 3463
spec 2895 5 3464
spec 2780 1 3465
+ 405 1
= 3467 578
imp 3468 89
all 3469
imp 3470 89
= 1942 448
imp 3472 89
all 3473
imp 3474 89
+ 448 1
= 3476 5
imp 3477 89
all 3478
imp 3479 89
= 1942 5
imp 3481 89
all 3482
imp 3483 89
imp 3480 3484
imp 3475 3485
= 2012 17
imp 3487 89
all 3488
imp 3489 89
= 2012 5
imp 3491 89
all 3492
imp 3493 89
imp 108 3494
imp 3490 3495
all 3496
spec 125 411 821
spec 3497 402 3498
spec 3486 403 3499
mp 409 3500 821
spec 102 402 821
mp 3471 3501 3502
mp 582 3466 3503
mp 429 3504 821
mp 447 3505 821
mp 464 3506 821
mp 481 3507 821
mp 496 3508 821
mp 511 3509 821
intro 3510
intro 3511
intro 3512
intro 3513
intro 3514
intro 3515
intro 3516
gen 3517
gen 3518
gen 3519
gen 3520
gen 3521
gen 3522
gen 3523
mp 525 2670 3524
intro 3525
intro 3526
gen 3527
mp 645 1449 3528
intro 3529
intro 3530
intro 3531
gen 3532
gen 3533
gen 3534
gen 3535
gen 3536
gen 3537
intro 3538
= 376 1
* 370 370
* 1669 1669
= 3542 1
+ 363 362
* 3544 3544
+ 1634 1633
* 3546 3546
= 3547 1
* 363 362
* 809 3549
+ 51 3550
* 1634 1633
* 809 3552
+ 51 3553
= 3554 1
* 358 362
* 809 3556
+ 51 3557
* 1632 1633
* 809 3559
+ 51 3560
= 3561 1
* 373 373
* 360 3563
+ 51 3564
* 1672 1672
* 360 3566
+ 51 3567
= 3568 827
subst 833 5 373 821 835
refl 3565
law 3571
subst 3569 373 5 3570 3572
* 127 358
* 127 3574
+ 3575 3575
+ 3575 3576
+ 3575 3577
+ 3575 3578
+ 3575 3579
+ 3575 3580
+ 3575 3581
+ 3575 3582
+ 3575 3583
+ 3575 3584
+ 3575 3585
+ 51 3586
= 1 3568
= 3568 329
= 3567 1
* 852 3578
* 213 1632
* 213 3592
+ 3593 3593
+ 3593 3594
+ 3593 3595
* 852 3596
= 3597 1
+ 3578 3582
+ 3593 3596
+ 3593 3600
+ 3593 3601
+ 3593 3602
+ 3596 3603
= 3604 1
+ 3577 3582
+ 3575 3606
+ 3595 3603
+ 3593 3608
+ 3593 1
= 3609 3610
= 3608 1
+ 3576 3582
+ 3575 3613
+ 3594 3603
+ 3593 3615
= 3616 3610
+ 3594 1
+ 3593 3610
= 3618 3619
* 410 1655
* 410 3621
+ 3622 5
+ 3623 1
+ 3622 8
= 3624 3625
all 3626
spec 23 3575 821
spec 3627 3575 3628
spec 3620 3582 3629
refl 3614
law 3631
subst 3617 3613 3584 3630 3632
+ 3595 1
+ 3593 3618
= 3634 3635
spec 3627 3576 3628
spec 3636 3582 3637
subst 3612 3614 3585 3633 3638
refl 3607
law 3640
subst 3611 3606 3585 3639 3641
+ 3596 1
+ 3593 3634
= 3643 3644
spec 3627 3577 3628
spec 3645 3582 3646
subst 3605 3607 3586 3642 3647
* 51 3578
* 851 3578
+ 3649 3650
* 51 3596
* 851 3596
+ 3652 3653
= 3654 1
+ 3578 3650
+ 3596 3653
= 3657 3643
= 3653 1
+ 3578 3578
+ 3596 3596
= 3661 1
+ 3577 3578
+ 3575 3663
+ 3595 3596
+ 3593 3665
= 3666 3610
= 3665 1
+ 3576 3578
+ 3575 3669
+ 3594 3596
+ 3593 3671
= 3672 3610
spec 3620 3578 3629
refl 3670
law 3675
subst 3673 3669 3580 3674 3676
spec 3636 3578 3637
subst 3668 3670 3581 3677 3678
refl 3664
law 3680
subst 3667 3663 3581 3679 3681
spec 3645 3578 3646
subst 3662 3664 3582 3682 3683
+ 3649 3649
+ 3652 3652
= 3686 1
+ 3578 3649
+ 3596 3652
= 3689 3643
= 3652 1
* 51 3575
* 51 3577
+ 3692 3693
* 51 3593
* 51 3595
+ 3695 3696
= 3697 1
+ 3575 3693
+ 3593 3696
= 3700 3610
= 3696 1
* 51 3576
+ 3692 3703
* 51 3594
+ 3695 3705
= 3706 1
+ 3575 3703
+ 3593 3705
= 3709 3610
= 3705 1
+ 3692 3692
+ 3695 3695
= 3713 1
+ 3575 3692
+ 3593 3695
= 3716 3610
spec 56 3575 821
refl 3715
law 3719
subst 3717 3692 3575 3718 3720
+ 1 3695
= 3713 3722
refl 3712
law 3724
subst 3723 3692 3575 3718 3725
subst 3714 3715 3576 3721 3726
* 51 3610
+ 3695 55
= 3728 3729
spec 990 3575 991
spec 3730 3575 3731
subst 3711 3712 3576 3727 3732
refl 3708
law 3734
subst 3710 3703 3576 3733 3735
+ 1 3705
= 3706 3737
refl 3704
law 3739
subst 3738 3692 3575 3718 3740
subst 3707 3708 3577 3736 3741
spec 3730 3576 3731
subst 3702 3704 3577 3742 3743
refl 3699
law 3745
subst 3701 3693 3577 3744 3746
+ 1 3696
= 3697 3748
refl 3694
law 3750
subst 3749 3692 3575 3718 3751
subst 3698 3699 3578 3747 3752
spec 3730 3577 3731
subst 3691 3694 3578 3753 3754
refl 3688
law 3756
subst 3690 3649 3578 3755 3757
+ 1 3652
= 3686 3759
refl 3685
law 3761
subst 3760 3649 3578 3755 3762
subst 3687 3688 3660 3758 3763
spec 881 3578 888
subst 3659 3685 3660 3764 3765
subst 3659 3660 3582 3684 3766
refl 3656
law 3768
subst 3658 3650 3582 3767 3769
+ 1 3653
= 3654 3771
refl 3651
law 3773
subst 3772 3649 3578 3755 3774
subst 3655 3656 3599 3770 3775
spec 902 3578 903
subst 3598 3651 3599 3776 3777
subst 3598 3599 3586 3648 3778
* 852 3563
* 852 3566
= 3781 900
= 3566 1
* 127 213
+ 3784 3784
* 3785 3785
* 213 410
+ 3787 3787
* 3788 3788
= 3789 1
+ 3576 3576
spec 3620 3576 3629
* 3784 3785
+ 3793 3793
* 3787 3788
+ 3795 3795
= 3796 1
+ 3576 3793
+ 3594 3795
= 3799 3618
= 3795 1
* 3784 3784
+ 3802 3802
* 3787 3787
+ 3804 3804
= 3805 1
+ 3575 3802
+ 3593 3804
= 3808 3610
= 3804 1
* 213 3784
* 127 3811
* 410 3787
* 213 3813
* 213 1
= 3814 3815
= 3813 1
* 3784 213
* 3787 1
* 410 1
* 213 3820
= 3819 3821
* 410 5
* 3823 1
* 410 59
= 3824 3825
all 3826
spec 86 127 821
spec 3827 213 3828
spec 3822 213 3829
* 372 213
* 1671 410
* 1 410
= 3832 3833
= 3820 3833
spec 66 213 821
spec 3835 127 3836
refl 3831
law 3838
subst 3834 372 3784 3837 3839
= 1 3832
* 1671 1
* 410 3815
= 3842 3843
* 402 5
* 3845 1
* 402 59
= 3846 3847
all 3848
spec 86 213 821
spec 3849 127 3850
spec 3844 213 3851
subst 3841 3831 3811 3852 3839
subst 3817 3831 3818 3840 3853
subst 3817 3818 3574 3830 3854
refl 3812
law 3856
subst 3816 3811 3574 3855 3857
spec 3822 3784 3829
subst 3810 3812 3575 3858 3859
refl 3807
law 3861
subst 3809 3802 3575 3860 3862
+ 1 3804
= 3805 3864
refl 3803
law 3866
subst 3865 3802 3575 3860 3867
subst 3806 3807 3576 3863 3868
+ 3787 1
* 3787 3870
+ 3804 3819
= 3871 3872
* 410 402
* 3874 8
* 3874 5
* 3874 1
+ 3876 3877
= 3875 3878
all 3879
spec 74 3784 821
spec 3880 3784 3881
spec 3873 3784 3882
subst 3801 3803 3576 3869 3883
refl 3798
law 3885
subst 3800 3793 3576 3884 3886
+ 1 3795
= 3796 3888
refl 3794
law 3890
subst 3889 3793 3576 3884 3891
subst 3797 3798 3791 3887 3892
* 3788 1
+ 3819 3819
= 3894 3895
+ 3874 5
* 3897 1
+ 3877 59
= 3898 3899
all 3900
spec 80 3784 821
spec 3901 3784 3902
spec 3896 3785 3903
subst 3790 3794 3791 3893 3904
subst 3790 3791 3578 3792 3905
* 3785 373
* 3788 1672
= 3908 3894
= 1672 1
* 851 3784
* 851 3787
= 3912 1
* 51 3784
+ 3914 3914
* 51 3787
+ 3916 3916
= 3917 1
+ 3784 3914
+ 3787 3916
= 3920 3870
spec 56 3784 821
refl 3919
law 3923
subst 3921 3914 3784 3922 3924
+ 1 3916
= 3917 3926
refl 3915
law 3928
subst 3927 3914 3784 3922 3929
subst 3918 3919 3785 3925 3930
spec 881 3784 888
subst 3913 3915 3785 3931 3932
* 851 372
* 851 1671
= 3935 879
refl 3934
law 3937
subst 3936 372 3784 3837 3938
* 1 1671
= 1672 3940
refl 373
law 3942
subst 3941 359 851 958 3943
subst 3910 3934 3911 3939 3944
subst 3910 3911 3785 3933 3945
refl 3907
law 3947
subst 3909 373 3785 3946 3948
* 1 1672
= 3566 3950
refl 3563
law 3952
subst 3951 373 3785 3946 3953
subst 3783 3907 3786 3949 3954
subst 3783 3786 3578 3906 3955
refl 3780
law 3957
subst 3782 3563 3578 3956 3958
* 1 3566
= 3567 3960
refl 3564
law 3962
subst 3961 360 852 963 3963
subst 3590 3780 3591 3959 3964
subst 3590 3591 3586 3779 3965
subst 3589 3564 3586 3966 3572
subst 3588 3565 3587 3967 3572
= 3561 329
= 3560 1
* 853 3577
* 853 3595
= 3972 1
+ 3577 3583
+ 3593 3603
+ 3595 3975
= 3976 1
+ 3576 3583
+ 3575 3978
+ 3594 3975
+ 3593 3980
= 3981 3610
spec 3620 3583 3629
refl 3979
law 3984
subst 3982 3978 3585 3983 3985
spec 3636 3583 3637
subst 3977 3979 3586 3986 3987
* 852 3577
+ 3693 3989
* 852 3595
+ 3696 3991
= 3992 1
+ 3577 3989
+ 3595 3991
= 3995 3634
= 3991 1
+ 3577 3580
+ 3595 3601
= 3999 1
+ 3576 3580
+ 3575 4001
+ 3594 3601
+ 3593 4003
= 4004 3610
spec 3620 3580 3629
refl 4002
law 4007
subst 4005 4001 3582 4006 4008
spec 3636 3580 3637
subst 4000 4002 3583 4009 4010
* 851 3577
+ 3693 4012
* 851 3595
+ 3696 4014
= 4015 1
+ 3577 4012
+ 3595 4014
= 4018 3634
= 4014 1
+ 3577 3577
+ 3595 3595
= 4022 1
+ 3576 3577
+ 3575 4024
+ 3594 3595
+ 3593 4026
= 4027 3610
spec 3620 3577 3629
refl 4025
law 4030
subst 4028 4024 3579 4029 4031
spec 3636 3577 3637
subst 4023 4025 3580 4032 4033
+ 3693 3693
+ 3696 3696
= 4036 1
+ 3577 3693
+ 3595 3696
= 4039 3634
refl 4038
law 4041
subst 4040 3693 3577 3744 4042
= 4036 3748
refl 4035
law 4045
subst 4044 3693 3577 3744 4046
subst 4037 4038 4021 4043 4047
spec 881 3577 888
subst 4020 4035 4021 4048 4049
subst 4020 4021 3580 4034 4050
refl 4017
law 4052
subst 4019 4012 3580 4051 4053
+ 1 4014
= 4015 4055
refl 4013
law 4057
subst 4056 3693 3577 3744 4058
subst 4016 4017 3998 4054 4059
spec 902 3577 903
subst 3997 4013 3998 4060 4061
subst 3997 3998 3583 4011 4062
refl 3994
law 4064
subst 3996 3989 3583 4063 4065
+ 1 3991
= 3992 4067
refl 3990
law 4069
subst 4068 3693 3577 3744 4070
subst 3993 3994 3974 4066 4071
* 853 1
+ 55 900
= 4073 4074
spec 886 852 887
spec 4075 3577 4076
subst 3973 3990 3974 4072 4077
subst 3973 3974 3586 3988 4078
* 853 3556
* 853 3559
= 4081 4073
= 3559 1
+ 361 361
+ 361 4084
* 358 4085
+ 358 358
+ 358 4087
* 1632 4088
= 4089 1
* 358 361
* 358 4084
+ 4091 4092
* 1632 358
* 1632 4087
+ 4094 4095
= 4096 1
+ 3575 4092
+ 3593 4095
= 4099 3610
= 4095 1
+ 4091 4091
+ 4094 4094
= 4103 1
+ 3575 4091
+ 3593 4094
= 4106 3610
= 4094 1
* 127 3784
* 213 4109
* 213 3787
* 410 4111
= 4112 1
* 372 3784
* 1671 3787
* 1 3787
= 4115 4116
refl 4114
law 4118
subst 4117 372 3784 3837 4119
= 1 4115
spec 3844 3784 3851
subst 4121 4114 4110 4122 4119
subst 4113 4114 3802 4120 4123
subst 4113 3802 3812 3859 4124
subst 4113 3812 3575 3858 4125
* 213 361
* 213 4127
* 410 358
* 410 4129
= 4130 3820
= 4129 1
* 127 372
* 213 1671
= 4134 3815
refl 4133
law 4136
subst 4135 372 3784 3837 4137
* 3784 127
spec 3822 127 3829
* 372 127
* 1671 213
* 1 213
= 4142 4143
refl 4141
law 4145
subst 4144 372 3784 3837 4146
= 1 4142
spec 3844 127 3851
subst 4148 4141 4127 4149 4146
subst 4132 4141 4139 4147 4150
subst 4132 4139 4133 4140 4151
subst 4132 4133 4109 4138 4152
refl 4128
law 4154
subst 4131 4127 4109 4153 4155
* 1632 1
* 410 3820
= 4157 4158
spec 3849 213 3850
spec 4159 361 4160
subst 4108 4128 4110 4156 4161
subst 4108 4110 3575 4126 4162
refl 4105
law 4164
subst 4107 4091 3575 4163 4165
+ 1 4094
= 4103 4167
refl 4102
law 4169
subst 4168 4091 3575 4163 4170
subst 4104 4105 3576 4166 4171
+ 358 1
* 1632 4173
+ 4094 4157
= 4174 4175
* 1655 8
* 1655 5
* 1655 1
+ 4178 4179
= 4177 4180
all 4181
spec 74 358 821
spec 4182 361 4183
spec 4176 361 4184
subst 4101 4102 3576 4172 4185
refl 4098
law 4187
subst 4100 4092 3576 4186 4188
+ 1 4095
= 4096 4190
refl 4093
law 4192
subst 4191 4091 3575 4163 4193
subst 4097 4098 3577 4189 4194
spec 4176 4084 4184
subst 4090 4093 3577 4195 4196
= 3559 4157
= 1633 1
* 852 361
* 852 358
= 4201 1
* 51 361
* 851 361
+ 4203 4204
* 51 358
* 851 358
+ 4206 4207
= 4208 1
+ 361 4204
+ 358 4207
= 4211 4173
= 4207 1
+ 4203 4203
+ 4206 4206
= 4215 1
+ 361 4203
+ 358 4206
= 4218 4173
spec 56 361 821
refl 4217
law 4221
subst 4219 4203 361 4220 4222
+ 1 4206
= 4215 4224
refl 4214
law 4226
subst 4225 4203 361 4220 4227
subst 4216 4217 4084 4223 4228
spec 881 361 888
subst 4213 4214 4084 4229 4230
refl 4210
law 4232
subst 4212 4204 4084 4231 4233
+ 1 4207
= 4208 4235
refl 4205
law 4237
subst 4236 4203 361 4220 4238
subst 4209 4210 4085 4234 4239
spec 902 361 903
subst 4202 4205 4085 4240 4241
* 1 358
= 1633 4243
refl 362
law 4245
subst 4244 360 852 963 4246
subst 4199 4200 4085 4242 4247
refl 3556
law 4249
subst 4198 362 4085 4248 4250
subst 4083 4086 3577 4197 4251
refl 4080
law 4253
subst 4082 3556 3577 4252 4254
* 1 3559
= 3560 4256
refl 3557
law 4258
subst 4257 809 853 1057 4259
subst 3970 4080 3971 4255 4260
subst 3970 3971 3586 4079 4261
refl 3558
law 4263
subst 3969 3557 3586 4262 4264
subst 3562 3587 3565 3968 4265
subst 3562 3565 387 3573 4266
* 1 1633
* 809 4268
+ 51 4269
= 3554 4270
= 1 1632
refl 358
law 4273
subst 4272 358 363 821 4274
refl 3551
law 4276
subst 4271 363 358 4275 4277
subst 3555 3558 387 4267 4278
* 127 361
* 127 4280
+ 4281 4281
+ 4281 4282
+ 4281 4283
+ 4281 4284
+ 4281 4285
+ 4281 4286
+ 4281 4287
+ 4281 4288
+ 4281 4289
+ 4281 4290
+ 4281 4291
+ 4281 4292
+ 4281 4293
+ 4281 4294
+ 4281 4295
+ 4281 4296
+ 4281 4297
+ 4281 4298
+ 4281 4299
+ 4281 4300
+ 4281 4301
+ 4281 4302
+ 4281 4303
+ 4281 4304
+ 4281 4305
+ 4281 4306
+ 4281 4307
+ 4281 4308
+ 4281 4309
+ 4281 4310
+ 4281 4311
+ 4281 4312
+ 4281 4313
+ 4281 4314
+ 4281 4315
+ 361 4316
+ 361 4317
+ 361 4318
+ 361 4319
+ 361 4320
+ 361 4321
+ 361 4322
+ 361 4323
+ 361 4324
+ 361 4325
+ 361 4326
+ 361 4327
+ 51 4328
= 1 3554
= 3554 329
= 3553 1
+ 361 4289
+ 361 4333
+ 361 4334
* 853 4335
* 213 358
* 213 4337
+ 4338 4338
+ 4338 4339
+ 4338 4340
+ 4338 4341
+ 4338 4342
+ 4338 4343
+ 4338 4344
+ 4338 4345
+ 358 4346
+ 358 4347
+ 358 4348
* 853 4349
= 4350 1
+ 361 4307
+ 361 4352
+ 361 4353
+ 361 4354
+ 361 4355
+ 361 4356
+ 361 4357
+ 361 4358
+ 361 4359
+ 4335 4360
+ 4338 4346
+ 4338 4362
+ 4338 4363
+ 4338 4364
+ 4338 4365
+ 4338 4366
+ 4338 4367
+ 4338 4368
+ 4338 4369
+ 4338 4370
+ 4338 4371
+ 4338 4372
+ 4338 4373
+ 4338 4374
+ 4338 4375
+ 4338 4376
+ 4338 4377
+ 4338 4378
+ 358 4379
+ 358 4380
+ 358 4381
+ 358 4382
+ 358 4383
+ 358 4384
+ 358 4385
+ 358 4386
+ 358 4387
+ 4349 4388
= 4389 1
+ 4334 4360
+ 361 4391
+ 4348 4388
+ 358 4393
= 4394 4173
= 4393 1
+ 4333 4360
+ 361 4397
+ 4347 4388
+ 358 4399
= 4400 4173
= 4399 1
+ 4289 4360
+ 361 4403
+ 4346 4388
+ 358 4405
= 4406 4173
= 4405 1
+ 361 4315
+ 361 4409
+ 361 4410
+ 361 4411
+ 361 4412
+ 361 4413
+ 361 4414
+ 361 4415
+ 361 4416
+ 4281 4417
+ 4338 4379
+ 4338 4419
+ 4338 4420
+ 4338 4421
+ 4338 4422
+ 4338 4423
+ 4338 4424
+ 4338 4425
+ 358 4426
+ 358 4427
+ 358 4428
+ 358 4429
+ 358 4430
+ 358 4431
+ 358 4432
+ 358 4433
+ 358 4434
+ 4338 4435
= 4436 1
+ 4281 4416
+ 361 4438
+ 4338 4434
+ 358 4440
= 4441 4173
= 4440 1
+ 4281 4415
+ 361 4444
+ 4338 4433
+ 358 4446
= 4447 4173
= 4446 1
+ 4281 4414
+ 361 4450
+ 4338 4432
+ 358 4452
= 4453 4173
= 4452 1
+ 4281 4413
+ 361 4456
+ 4338 4431
+ 358 4458
= 4459 4173
= 4458 1
+ 4281 4412
+ 361 4462
+ 4338 4430
+ 358 4464
= 4465 4173
= 4464 1
+ 4281 4411
+ 361 4468
+ 4338 4429
+ 358 4470
= 4471 4173
= 4470 1
+ 4281 4410
+ 361 4474
+ 4338 4428
+ 358 4476
= 4477 4173
= 4476 1
+ 4281 4409
+ 361 4480
+ 4338 4427
+ 358 4482
= 4483 4173
+ 4338 4173
+ 4338 1
+ 358 4486
= 4485 4487
* 410 1632
* 410 4489
+ 4490 8
+ 4490 1
+ 5 4492
= 4491 4493
all 4494
spec 34 4281 821
spec 4495 361 4496
spec 4488 4315 4497
refl 4481
law 4499
subst 4484 4480 4317 4498 4500
spec 4488 4409 4497
subst 4479 4481 4318 4501 4502
refl 4475
law 4504
subst 4478 4474 4318 4503 4505
spec 4488 4410 4497
subst 4473 4475 4319 4506 4507
refl 4469
law 4509
subst 4472 4468 4319 4508 4510
spec 4488 4411 4497
subst 4467 4469 4320 4511 4512
refl 4463
law 4514
subst 4466 4462 4320 4513 4515
spec 4488 4412 4497
subst 4461 4463 4321 4516 4517
refl 4457
law 4519
subst 4460 4456 4321 4518 4520
spec 4488 4413 4497
subst 4455 4457 4322 4521 4522
refl 4451
law 4524
subst 4454 4450 4322 4523 4525
spec 4488 4414 4497
subst 4449 4451 4323 4526 4527
refl 4445
law 4529
subst 4448 4444 4323 4528 4530
spec 4488 4415 4497
subst 4443 4445 4324 4531 4532
refl 4439
law 4534
subst 4442 4438 4324 4533 4535
spec 4488 4416 4497
subst 4437 4439 4325 4536 4537
+ 4288 4360
+ 4281 4539
+ 4345 4388
+ 4338 4541
= 4542 4486
= 4541 1
+ 361 4314
+ 361 4545
+ 361 4546
+ 361 4547
+ 361 4548
+ 361 4549
+ 361 4550
+ 361 4551
+ 361 4552
+ 4281 4553
+ 358 4425
+ 358 4555
+ 358 4556
+ 358 4557
+ 358 4558
+ 358 4559
+ 358 4560
+ 358 4561
+ 358 4562
+ 4338 4563
= 4564 1
+ 4281 4552
+ 361 4566
+ 4338 4562
+ 358 4568
= 4569 4173
= 4568 1
+ 4281 4551
+ 361 4572
+ 4338 4561
+ 358 4574
= 4575 4173
= 4574 1
+ 4281 4550
+ 361 4578
+ 4338 4560
+ 358 4580
= 4581 4173
= 4580 1
+ 4281 4549
+ 361 4584
+ 4338 4559
+ 358 4586
= 4587 4173
= 4586 1
+ 4281 4548
+ 361 4590
+ 4338 4558
+ 358 4592
= 4593 4173
= 4592 1
+ 4281 4547
+ 361 4596
+ 4338 4557
+ 358 4598
= 4599 4173
= 4598 1
+ 4281 4546
+ 361 4602
+ 4338 4556
+ 358 4604
= 4605 4173
= 4604 1
+ 4281 4545
+ 361 4608
+ 4338 4555
+ 358 4610
= 4611 4173
spec 4488 4314 4497
refl 4609
law 4614
subst 4612 4608 4409 4613 4615
spec 4488 4545 4497
subst 4607 4609 4410 4616 4617
refl 4603
law 4619
subst 4606 4602 4410 4618 4620
spec 4488 4546 4497
subst 4601 4603 4411 4621 4622
refl 4597
law 4624
subst 4600 4596 4411 4623 4625
spec 4488 4547 4497
subst 4595 4597 4412 4626 4627
refl 4591
law 4629
subst 4594 4590 4412 4628 4630
spec 4488 4548 4497
subst 4589 4591 4413 4631 4632
refl 4585
law 4634
subst 4588 4584 4413 4633 4635
spec 4488 4549 4497
subst 4583 4585 4414 4636 4637
refl 4579
law 4639
subst 4582 4578 4414 4638 4640
spec 4488 4550 4497
subst 4577 4579 4415 4641 4642
refl 4573
law 4644
subst 4576 4572 4415 4643 4645
spec 4488 4551 4497
subst 4571 4573 4416 4646 4647
refl 4567
law 4649
subst 4570 4566 4416 4648 4650
spec 4488 4552 4497
subst 4565 4567 4417 4651 4652
+ 4287 4360
+ 4281 4654
+ 4344 4388
+ 4338 4656
= 4657 4486
= 4656 1
+ 361 4313
+ 361 4660
+ 361 4661
+ 361 4662
+ 361 4663
+ 361 4664
+ 361 4665
+ 361 4666
+ 361 4667
+ 4281 4668
+ 358 4424
+ 358 4670
+ 358 4671
+ 358 4672
+ 358 4673
+ 358 4674
+ 358 4675
+ 358 4676
+ 358 4677
+ 4338 4678
= 4679 1
+ 4281 4667
+ 361 4681
+ 4338 4677
+ 358 4683
= 4684 4173
= 4683 1
+ 4281 4666
+ 361 4687
+ 4338 4676
+ 358 4689
= 4690 4173
= 4689 1
+ 4281 4665
+ 361 4693
+ 4338 4675
+ 358 4695
= 4696 4173
= 4695 1
+ 4281 4664
+ 361 4699
+ 4338 4674
+ 358 4701
= 4702 4173
= 4701 1
+ 4281 4663
+ 361 4705
+ 4338 4673
+ 358 4707
= 4708 4173
= 4707 1
+ 4281 4662
+ 361 4711
+ 4338 4672
+ 358 4713
= 4714 4173
= 4713 1
+ 4281 4661
+ 361 4717
+ 4338 4671
+ 358 4719
= 4720 4173
= 4719 1
+ 4281 4660
+ 361 4723
+ 4338 4670
+ 358 4725
= 4726 4173
spec 4488 4313 4497
refl 4724
law 4729
subst 4727 4723 4545 4728 4730
spec 4488 4660 4497
subst 4722 4724 4546 4731 4732
refl 4718
law 4734
subst 4721 4717 4546 4733 4735
spec 4488 4661 4497
subst 4716 4718 4547 4736 4737
refl 4712
law 4739
subst 4715 4711 4547 4738 4740
spec 4488 4662 4497
subst 4710 4712 4548 4741 4742
refl 4706
law 4744
subst 4709 4705 4548 4743 4745
spec 4488 4663 4497
subst 4704 4706 4549 4746 4747
refl 4700
law 4749
subst 4703 4699 4549 4748 4750
spec 4488 4664 4497
subst 4698 4700 4550 4751 4752
refl 4694
law 4754
subst 4697 4693 4550 4753 4755
spec 4488 4665 4497
subst 4692 4694 4551 4756 4757
refl 4688
law 4759
subst 4691 4687 4551 4758 4760
spec 4488 4666 4497
subst 4686 4688 4552 4761 4762
refl 4682
law 4764
subst 4685 4681 4552 4763 4765
spec 4488 4667 4497
subst 4680 4682 4553 4766 4767
+ 4286 4360
+ 4281 4769
+ 4343 4388
+ 4338 4771
= 4772 4486
= 4771 1
+ 361 4312
+ 361 4775
+ 361 4776
+ 361 4777
+ 361 4778
+ 361 4779
+ 361 4780
+ 361 4781
+ 361 4782
+ 4281 4783
+ 358 4423
+ 358 4785
+ 358 4786
+ 358 4787
+ 358 4788
+ 358 4789
+ 358 4790
+ 358 4791
+ 358 4792
+ 4338 4793
= 4794 1
+ 4281 4782
+ 361 4796
+ 4338 4792
+ 358 4798
= 4799 4173
= 4798 1
+ 4281 4781
+ 361 4802
+ 4338 4791
+ 358 4804
= 4805 4173
= 4804 1
+ 4281 4780
+ 361 4808
+ 4338 4790
+ 358 4810
= 4811 4173
= 4810 1
+ 4281 4779
+ 361 4814
+ 4338 4789
+ 358 4816
= 4817 4173
= 4816 1
+ 4281 4778
+ 361 4820
+ 4338 4788
+ 358 4822
= 4823 4173
= 4822 1
+ 4281 4777
+ 361 4826
+ 4338 4787
+ 358 4828
= 4829 4173
= 4828 1
+ 4281 4776
+ 361 4832
+ 4338 4786
+ 358 4834
= 4835 4173
= 4834 1
+ 4281 4775
+ 361 4838
+ 4338 4785
+ 358 4840
= 4841 4173
spec 4488 4312 4497
refl 4839
law 4844
subst 4842 4838 4660 4843 4845
spec 4488 4775 4497
subst 4837 4839 4661 4846 4847
refl 4833
law 4849
subst 4836 4832 4661 4848 4850
spec 4488 4776 4497
subst 4831 4833 4662 4851 4852
refl 4827
law 4854
subst 4830 4826 4662 4853 4855
spec 4488 4777 4497
subst 4825 4827 4663 4856 4857
refl 4821
law 4859
subst 4824 4820 4663 4858 4860
spec 4488 4778 4497
subst 4819 4821 4664 4861 4862
refl 4815
law 4864
subst 4818 4814 4664 4863 4865
spec 4488 4779 4497
subst 4813 4815 4665 4866 4867
refl 4809
law 4869
subst 4812 4808 4665 4868 4870
spec 4488 4780 4497
subst 4807 4809 4666 4871 4872
refl 4803
law 4874
subst 4806 4802 4666 4873 4875
spec 4488 4781 4497
subst 4801 4803 4667 4876 4877
refl 4797
law 4879
subst 4800 4796 4667 4878 4880
spec 4488 4782 4497
subst 4795 4797 4668 4881 4882
+ 4285 4360
+ 4281 4884
+ 4342 4388
+ 4338 4886
= 4887 4486
= 4886 1
+ 361 4311
+ 361 4890
+ 361 4891
+ 361 4892
+ 361 4893
+ 361 4894
+ 361 4895
+ 361 4896
+ 361 4897
+ 4281 4898
+ 358 4422
+ 358 4900
+ 358 4901
+ 358 4902
+ 358 4903
+ 358 4904
+ 358 4905
+ 358 4906
+ 358 4907
+ 4338 4908
= 4909 1
+ 4281 4897
+ 361 4911
+ 4338 4907
+ 358 4913
= 4914 4173
= 4913 1
+ 4281 4896
+ 361 4917
+ 4338 4906
+ 358 4919
= 4920 4173
= 4919 1
+ 4281 4895
+ 361 4923
+ 4338 4905
+ 358 4925
= 4926 4173
= 4925 1
+ 4281 4894
+ 361 4929
+ 4338 4904
+ 358 4931
= 4932 4173
= 4931 1
+ 4281 4893
+ 361 4935
+ 4338 4903
+ 358 4937
= 4938 4173
= 4937 1
+ 4281 4892
+ 361 4941
+ 4338 4902
+ 358 4943
= 4944 4173
= 4943 1
+ 4281 4891
+ 361 4947
+ 4338 4901
+ 358 4949
= 4950 4173
= 4949 1
+ 4281 4890
+ 361 4953
+ 4338 4900
+ 358 4955
= 4956 4173
spec 4488 4311 4497
refl 4954
law 4959
subst 4957 4953 4775 4958 4960
spec 4488 4890 4497
subst 4952 4954 4776 4961 4962
refl 4948
law 4964
subst 4951 4947 4776 4963 4965
spec 4488 4891 4497
subst 4946 4948 4777 4966 4967
refl 4942
law 4969
subst 4945 4941 4777 4968 4970
spec 4488 4892 4497
subst 4940 4942 4778 4971 4972
refl 4936
law 4974
subst 4939 4935 4778 4973 4975
spec 4488 4893 4497
subst 4934 4936 4779 4976 4977
refl 4930
law 4979
subst 4933 4929 4779 4978 4980
spec 4488 4894 4497
subst 4928 4930 4780 4981 4982
refl 4924
law 4984
subst 4927 4923 4780 4983 4985
spec 4488 4895 4497
subst 4922 4924 4781 4986 4987
refl 4918
law 4989
subst 4921 4917 4781 4988 4990
spec 4488 4896 4497
subst 4916 4918 4782 4991 4992
refl 4912
law 4994
subst 4915 4911 4782 4993 4995
spec 4488 4897 4497
subst 4910 4912 4783 4996 4997
+ 4284 4360
+ 4281 4999
+ 4341 4388
+ 4338 5001
= 5002 4486
= 5001 1
+ 361 4310
+ 361 5005
+ 361 5006
+ 361 5007
+ 361 5008
+ 361 5009
+ 361 5010
+ 361 5011
+ 361 5012
+ 4281 5013
+ 358 4421
+ 358 5015
+ 358 5016
+ 358 5017
+ 358 5018
+ 358 5019
+ 358 5020
+ 358 5021
+ 358 5022
+ 4338 5023
= 5024 1
+ 4281 5012
+ 361 5026
+ 4338 5022
+ 358 5028
= 5029 4173
= 5028 1
+ 4281 5011
+ 361 5032
+ 4338 5021
+ 358 5034
= 5035 4173
= 5034 1
+ 4281 5010
+ 361 5038
+ 4338 5020
+ 358 5040
= 5041 4173
= 5040 1
+ 4281 5009
+ 361 5044
+ 4338 5019
+ 358 5046
= 5047 4173
= 5046 1
+ 4281 5008
+ 361 5050
+ 4338 5018
+ 358 5052
= 5053 4173
= 5052 1
+ 4281 5007
+ 361 5056
+ 4338 5017
+ 358 5058
= 5059 4173
= 5058 1
+ 4281 5006
+ 361 5062
+ 4338 5016
+ 358 5064
= 5065 4173
= 5064 1
+ 4281 5005
+ 361 5068
+ 4338 5015
+ 358 5070
= 5071 4173
spec 4488 4310 4497
refl 5069
law 5074
subst 5072 5068 4890 5073 5075
spec 4488 5005 4497
subst 5067 5069 4891 5076 5077
refl 5063
law 5079
subst 5066 5062 4891 5078 5080
spec 4488 5006 4497
subst 5061 5063 4892 5081 5082
refl 5057
law 5084
subst 5060 5056 4892 5083 5085
spec 4488 5007 4497
subst 5055 5057 4893 5086 5087
refl 5051
law 5089
subst 5054 5050 4893 5088 5090
spec 4488 5008 4497
subst 5049 5051 4894 5091 5092
refl 5045
law 5094
subst 5048 5044 4894 5093 5095
spec 4488 5009 4497
subst 5043 5045 4895 5096 5097
refl 5039
law 5099
subst 5042 5038 4895 5098 5100
spec 4488 5010 4497
subst 5037 5039 4896 5101 5102
refl 5033
law 5104
subst 5036 5032 4896 5103 5105
spec 4488 5011 4497
subst 5031 5033 4897 5106 5107
refl 5027
law 5109
subst 5030 5026 4897 5108 5110
spec 4488 5012 4497
subst 5025 5027 4898 5111 5112
+ 4283 4360
+ 4281 5114
+ 4340 4388
+ 4338 5116
= 5117 4486
= 5116 1
+ 361 4309
+ 361 5120
+ 361 5121
+ 361 5122
+ 361 5123
+ 361 5124
+ 361 5125
+ 361 5126
+ 361 5127
+ 4281 5128
+ 358 4420
+ 358 5130
+ 358 5131
+ 358 5132
+ 358 5133
+ 358 5134
+ 358 5135
+ 358 5136
+ 358 5137
+ 4338 5138
= 5139 1
+ 4281 5127
+ 361 5141
+ 4338 5137
+ 358 5143
= 5144 4173
= 5143 1
+ 4281 5126
+ 361 5147
+ 4338 5136
+ 358 5149
= 5150 4173
= 5149 1
+ 4281 5125
+ 361 5153
+ 4338 5135
+ 358 5155
= 5156 4173
= 5155 1
+ 4281 5124
+ 361 5159
+ 4338 5134
+ 358 5161
= 5162 4173
= 5161 1
+ 4281 5123
+ 361 5165
+ 4338 5133
+ 358 5167
= 5168 4173
= 5167 1
+ 4281 5122
+ 361 5171
+ 4338 5132
+ 358 5173
= 5174 4173
= 5173 1
+ 4281 5121
+ 361 5177
+ 4338 5131
+ 358 5179
= 5180 4173
= 5179 1
+ 4281 5120
+ 361 5183
+ 4338 5130
+ 358 5185
= 5186 4173
spec 4488 4309 4497
refl 5184
law 5189
subst 5187 5183 5005 5188 5190
spec 4488 5120 4497
subst 5182 5184 5006 5191 5192
refl 5178
law 5194
subst 5181 5177 5006 5193 5195
spec 4488 5121 4497
subst 5176 5178 5007 5196 5197
refl 5172
law 5199
subst 5175 5171 5007 5198 5200
spec 4488 5122 4497
subst 5170 5172 5008 5201 5202
refl 5166
law 5204
subst 5169 5165 5008 5203 5205
spec 4488 5123 4497
subst 5164 5166 5009 5206 5207
refl 5160
law 5209
subst 5163 5159 5009 5208 5210
spec 4488 5124 4497
subst 5158 5160 5010 5211 5212
refl 5154
law 5214
subst 5157 5153 5010 5213 5215
spec 4488 5125 4497
subst 5152 5154 5011 5216 5217
refl 5148
law 5219
subst 5151 5147 5011 5218 5220
spec 4488 5126 4497
subst 5146 5148 5012 5221 5222
refl 5142
law 5224
subst 5145 5141 5012 5223 5225
spec 4488 5127 4497
subst 5140 5142 5013 5226 5227
+ 4282 4360
+ 4281 5229
+ 4339 4388
+ 4338 5231
= 5232 4486
= 5231 1
+ 361 4308
+ 361 5235
+ 361 5236
+ 361 5237
+ 361 5238
+ 361 5239
+ 361 5240
+ 361 5241
+ 361 5242
+ 4281 5243
+ 358 4419
+ 358 5245
+ 358 5246
+ 358 5247
+ 358 5248
+ 358 5249
+ 358 5250
+ 358 5251
+ 358 5252
+ 4338 5253
= 5254 1
+ 4281 5242
+ 361 5256
+ 4338 5252
+ 358 5258
= 5259 4173
= 5258 1
+ 4281 5241
+ 361 5262
+ 4338 5251
+ 358 5264
= 5265 4173
= 5264 1
+ 4281 5240
+ 361 5268
+ 4338 5250
+ 358 5270
= 5271 4173
= 5270 1
+ 4281 5239
+ 361 5274
+ 4338 5249
+ 358 5276
= 5277 4173
= 5276 1
+ 4281 5238
+ 361 5280
+ 4338 5248
+ 358 5282
= 5283 4173
= 5282 1
+ 4281 5237
+ 361 5286
+ 4338 5247
+ 358 5288
= 5289 4173
= 5288 1
+ 4281 5236
+ 361 5292
+ 4338 5246
+ 358 5294
= 5295 4173
= 5294 1
+ 4281 5235
+ 361 5298
+ 4338 5245
+ 358 5300
= 5301 4173
spec 4488 4308 4497
refl 5299
law 5304
subst 5302 5298 5120 5303 5305
spec 4488 5235 4497
subst 5297 5299 5121 5306 5307
refl 5293
law 5309
subst 5296 5292 5121 5308 5310
spec 4488 5236 4497
subst 5291 5293 5122 5311 5312
refl 5287
law 5314
subst 5290 5286 5122 5313 5315
spec 4488 5237 4497
subst 5285 5287 5123 5316 5317
refl 5281
law 5319
subst 5284 5280 5123 5318 5320
spec 4488 5238 4497
subst 5279 5281 5124 5321 5322
refl 5275
law 5324
subst 5278 5274 5124 5323 5325
spec 4488 5239 4497
subst 5273 5275 5125 5326 5327
refl 5269
law 5329
subst 5272 5268 5125 5328 5330
spec 4488 5240 4497
subst 5267 5269 5126 5331 5332
refl 5263
law 5334
subst 5266 5262 5126 5333 5335
spec 4488 5241 4497
subst 5261 5263 5127 5336 5337
refl 5257
law 5339
subst 5260 5256 5127 5338 5340
spec 4488 5242 4497
subst 5255 5257 5128 5341 5342
+ 4281 4360
+ 4281 5344
+ 4338 4388
+ 4338 5346
= 5347 4486
= 5346 1
+ 4281 4359
+ 361 5350
+ 4338 4387
+ 358 5352
= 5353 4173
= 5352 1
+ 4281 4358
+ 361 5356
+ 4338 4386
+ 358 5358
= 5359 4173
= 5358 1
+ 4281 4357
+ 361 5362
+ 4338 4385
+ 358 5364
= 5365 4173
= 5364 1
+ 4281 4356
+ 361 5368
+ 4338 4384
+ 358 5370
= 5371 4173
= 5370 1
+ 4281 4355
+ 361 5374
+ 4338 4383
+ 358 5376
= 5377 4173
= 5376 1
+ 4281 4354
+ 361 5380
+ 4338 4382
+ 358 5382
= 5383 4173
= 5382 1
+ 4281 4353
+ 361 5386
+ 4338 4381
+ 358 5388
= 5389 4173
= 5388 1
+ 4281 4352
+ 361 5392
+ 4338 4380
+ 358 5394
= 5395 4173
spec 4488 4307 4497
refl 5393
law 5398
subst 5396 5392 5235 5397 5399
spec 4488 4352 4497
subst 5391 5393 5236 5400 5401
refl 5387
law 5403
subst 5390 5386 5236 5402 5404
spec 4488 4353 4497
subst 5385 5387 5237 5405 5406
refl 5381
law 5408
subst 5384 5380 5237 5407 5409
spec 4488 4354 4497
subst 5379 5381 5238 5410 5411
refl 5375
law 5413
subst 5378 5374 5238 5412 5414
spec 4488 4355 4497
subst 5373 5375 5239 5415 5416
refl 5369
law 5418
subst 5372 5368 5239 5417 5419
spec 4488 4356 4497
subst 5367 5369 5240 5420 5421
refl 5363
law 5423
subst 5366 5362 5240 5422 5424
spec 4488 4357 4497
subst 5361 5363 5241 5425 5426
refl 5357
law 5428
subst 5360 5356 5241 5427 5429
spec 4488 4358 4497
subst 5355 5357 5242 5430 5431
refl 5351
law 5433
subst 5354 5350 5242 5432 5434
spec 4488 4359 4497
subst 5349 5351 5243 5435 5436
refl 5345
law 5438
subst 5348 5344 5243 5437 5439
+ 4339 1
+ 4338 4486
= 5441 5442
+ 4490 5
+ 5444 1
= 5445 4491
all 5446
spec 23 4281 821
spec 5447 4281 5448
spec 5443 4360 5449
subst 5234 5345 5244 5440 5450
subst 5234 5244 5128 5343 5451
refl 5230
law 5453
subst 5233 5229 5128 5452 5454
+ 4340 1
+ 4338 5441
= 5456 5457
spec 5447 4282 5448
spec 5458 4360 5459
subst 5119 5230 5129 5455 5460
subst 5119 5129 5013 5228 5461
refl 5115
law 5463
subst 5118 5114 5013 5462 5464
+ 4341 1
+ 4338 5456
= 5466 5467
spec 5447 4283 5448
spec 5468 4360 5469
subst 5004 5115 5014 5465 5470
subst 5004 5014 4898 5113 5471
refl 5000
law 5473
subst 5003 4999 4898 5472 5474
+ 4342 1
+ 4338 5466
= 5476 5477
spec 5447 4284 5448
spec 5478 4360 5479
subst 4889 5000 4899 5475 5480
subst 4889 4899 4783 4998 5481
refl 4885
law 5483
subst 4888 4884 4783 5482 5484
+ 4343 1
+ 4338 5476
= 5486 5487
spec 5447 4285 5448
spec 5488 4360 5489
subst 4774 4885 4784 5485 5490
subst 4774 4784 4668 4883 5491
refl 4770
law 5493
subst 4773 4769 4668 5492 5494
+ 4344 1
+ 4338 5486
= 5496 5497
spec 5447 4286 5448
spec 5498 4360 5499
subst 4659 4770 4669 5495 5500
subst 4659 4669 4553 4768 5501
refl 4655
law 5503
subst 4658 4654 4553 5502 5504
+ 4345 1
+ 4338 5496
= 5506 5507
spec 5447 4287 5448
spec 5508 4360 5509
subst 4544 4655 4554 5505 5510
subst 4544 4554 4417 4653 5511
refl 4540
law 5513
subst 4543 4539 4417 5512 5514
+ 4346 1
+ 4338 5506
= 5516 5517
spec 5447 4288 5448
spec 5518 4360 5519
subst 4408 4540 4418 5515 5520
subst 4408 4418 4325 4538 5521
refl 4404
law 5523
subst 4407 4403 4325 5522 5524
+ 4347 1
+ 358 5516
= 5526 5527
+ 1632 5
+ 5529 1
+ 1632 8
= 5530 5531
all 5532
spec 23 361 821
spec 5533 4289 5534
spec 5528 4360 5535
subst 4402 4404 4326 5525 5536
refl 4398
law 5538
subst 4401 4397 4326 5537 5539
+ 4348 1
+ 358 5526
= 5541 5542
spec 5533 4333 5534
spec 5543 4360 5544
subst 4396 4398 4327 5540 5545
refl 4392
law 5547
subst 4395 4391 4327 5546 5548
+ 4349 1
+ 358 5541
= 5550 5551
spec 5533 4334 5534
spec 5552 4360 5553
subst 4390 4392 4328 5549 5554
* 51 4335
* 852 4335
+ 5556 5557
* 51 4349
* 852 4349
+ 5559 5560
= 5561 1
+ 4335 5557
+ 4349 5560
= 5564 5550
= 5560 1
+ 361 4298
+ 361 5567
+ 361 5568
+ 361 5569
+ 361 5570
+ 361 5571
+ 4335 5572
+ 358 4370
+ 358 5574
+ 358 5575
+ 358 5576
+ 358 5577
+ 358 5578
+ 4349 5579
= 5580 1
+ 4334 5572
+ 361 5582
+ 4348 5579
+ 358 5584
= 5585 4173
= 5584 1
+ 4333 5572
+ 361 5588
+ 4347 5579
+ 358 5590
= 5591 4173
= 5590 1
+ 4289 5572
+ 361 5594
+ 4346 5579
+ 358 5596
= 5597 4173
= 5596 1
+ 361 4306
+ 361 5600
+ 361 5601
+ 361 5602
+ 361 5603
+ 361 5604
+ 4281 5605
+ 358 4378
+ 358 5607
+ 358 5608
+ 358 5609
+ 358 5610
+ 358 5611
+ 4338 5612
= 5613 1
+ 4281 5604
+ 361 5615
+ 4338 5611
+ 358 5617
= 5618 4173
= 5617 1
+ 4281 5603
+ 361 5621
+ 4338 5610
+ 358 5623
= 5624 4173
= 5623 1
+ 4281 5602
+ 361 5627
+ 4338 5609
+ 358 5629
= 5630 4173
= 5629 1
+ 4281 5601
+ 361 5633
+ 4338 5608
+ 358 5635
= 5636 4173
= 5635 1
+ 4281 5600
+ 361 5639
+ 4338 5607
+ 358 5641
= 5642 4173
spec 4488 4306 4497
refl 5640
law 5645
subst 5643 5639 4352 5644 5646
spec 4488 5600 4497
subst 5638 5640 4353 5647 5648
refl 5634
law 5650
subst 5637 5633 4353 5649 5651
spec 4488 5601 4497
subst 5632 5634 4354 5652 5653
refl 5628
law 5655
subst 5631 5627 4354 5654 5656
spec 4488 5602 4497
subst 5626 5628 4355 5657 5658
refl 5622
law 5660
subst 5625 5621 4355 5659 5661
spec 4488 5603 4497
subst 5620 5622 4356 5662 5663
refl 5616
law 5665
subst 5619 5615 4356 5664 5666
spec 4488 5604 4497
subst 5614 5616 4357 5667 5668
+ 4288 5572
+ 4281 5670
+ 4345 5579
+ 4338 5672
= 5673 4486
= 5672 1
+ 361 4305
+ 361 5676
+ 361 5677
+ 361 5678
+ 361 5679
+ 361 5680
+ 4281 5681
+ 358 4377
+ 358 5683
+ 358 5684
+ 358 5685
+ 358 5686
+ 358 5687
+ 4338 5688
= 5689 1
+ 4281 5680
+ 361 5691
+ 4338 5687
+ 358 5693
= 5694 4173
= 5693 1
+ 4281 5679
+ 361 5697
+ 4338 5686
+ 358 5699
= 5700 4173
= 5699 1
+ 4281 5678
+ 361 5703
+ 4338 5685
+ 358 5705
= 5706 4173
= 5705 1
+ 4281 5677
+ 361 5709
+ 4338 5684
+ 358 5711
= 5712 4173
= 5711 1
+ 4281 5676
+ 361 5715
+ 4338 5683
+ 358 5717
= 5718 4173
spec 4488 4305 4497
refl 5716
law 5721
subst 5719 5715 5600 5720 5722
spec 4488 5676 4497
subst 5714 5716 5601 5723 5724
refl 5710
law 5726
subst 5713 5709 5601 5725 5727
spec 4488 5677 4497
subst 5708 5710 5602 5728 5729
refl 5704
law 5731
subst 5707 5703 5602 5730 5732
spec 4488 5678 4497
subst 5702 5704 5603 5733 5734
refl 5698
law 5736
subst 5701 5697 5603 5735 5737
spec 4488 5679 4497
subst 5696 5698 5604 5738 5739
refl 5692
law 5741
subst 5695 5691 5604 5740 5742
spec 4488 5680 4497
subst 5690 5692 5605 5743 5744
+ 4287 5572
+ 4281 5746
+ 4344 5579
+ 4338 5748
= 5749 4486
= 5748 1
+ 361 4304
+ 361 5752
+ 361 5753
+ 361 5754
+ 361 5755
+ 361 5756
+ 4281 5757
+ 358 4376
+ 358 5759
+ 358 5760
+ 358 5761
+ 358 5762
+ 358 5763
+ 4338 5764
= 5765 1
+ 4281 5756
+ 361 5767
+ 4338 5763
+ 358 5769
= 5770 4173
= 5769 1
+ 4281 5755
+ 361 5773
+ 4338 5762
+ 358 5775
= 5776 4173
= 5775 1
+ 4281 5754
+ 361 5779
+ 4338 5761
+ 358 5781
= 5782 4173
= 5781 1
+ 4281 5753
+ 361 5785
+ 4338 5760
+ 358 5787
= 5788 4173
= 5787 1
+ 4281 5752
+ 361 5791
+ 4338 5759
+ 358 5793
= 5794 4173
spec 4488 4304 4497
refl 5792
law 5797
subst 5795 5791 5676 5796 5798
spec 4488 5752 4497
subst 5790 5792 5677 5799 5800
refl 5786
law 5802
subst 5789 5785 5677 5801 5803
spec 4488 5753 4497
subst 5784 5786 5678 5804 5805
refl 5780
law 5807
subst 5783 5779 5678 5806 5808
spec 4488 5754 4497
subst 5778 5780 5679 5809 5810
refl 5774
law 5812
subst 5777 5773 5679 5811 5813
spec 4488 5755 4497
subst 5772 5774 5680 5814 5815
refl 5768
law 5817
subst 5771 5767 5680 5816 5818
spec 4488 5756 4497
subst 5766 5768 5681 5819 5820
+ 4286 5572
+ 4281 5822
+ 4343 5579
+ 4338 5824
= 5825 4486
= 5824 1
+ 361 4303
+ 361 5828
+ 361 5829
+ 361 5830
+ 361 5831
+ 361 5832
+ 4281 5833
+ 358 4375
+ 358 5835
+ 358 5836
+ 358 5837
+ 358 5838
+ 358 5839
+ 4338 5840
= 5841 1
+ 4281 5832
+ 361 5843
+ 4338 5839
+ 358 5845
= 5846 4173
= 5845 1
+ 4281 5831
+ 361 5849
+ 4338 5838
+ 358 5851
= 5852 4173
= 5851 1
+ 4281 5830
+ 361 5855
+ 4338 5837
+ 358 5857
= 5858 4173
= 5857 1
+ 4281 5829
+ 361 5861
+ 4338 5836
+ 358 5863
= 5864 4173
= 5863 1
+ 4281 5828
+ 361 5867
+ 4338 5835
+ 358 5869
= 5870 4173
spec 4488 4303 4497
refl 5868
law 5873
subst 5871 5867 5752 5872 5874
spec 4488 5828 4497
subst 5866 5868 5753 5875 5876
refl 5862
law 5878
subst 5865 5861 5753 5877 5879
spec 4488 5829 4497
subst 5860 5862 5754 5880 5881
refl 5856
law 5883
subst 5859 5855 5754 5882 5884
spec 4488 5830 4497
subst 5854 5856 5755 5885 5886
refl 5850
law 5888
subst 5853 5849 5755 5887 5889
spec 4488 5831 4497
subst 5848 5850 5756 5890 5891
refl 5844
law 5893
subst 5847 5843 5756 5892 5894
spec 4488 5832 4497
subst 5842 5844 5757 5895 5896
+ 4285 5572
+ 4281 5898
+ 4342 5579
+ 4338 5900
= 5901 4486
= 5900 1
+ 361 4302
+ 361 5904
+ 361 5905
+ 361 5906
+ 361 5907
+ 361 5908
+ 4281 5909
+ 358 4374
+ 358 5911
+ 358 5912
+ 358 5913
+ 358 5914
+ 358 5915
+ 4338 5916
= 5917 1
+ 4281 5908
+ 361 5919
+ 4338 5915
+ 358 5921
= 5922 4173
= 5921 1
+ 4281 5907
+ 361 5925
+ 4338 5914
+ 358 5927
= 5928 4173
= 5927 1
+ 4281 5906
+ 361 5931
+ 4338 5913
+ 358 5933
= 5934 4173
= 5933 1
+ 4281 5905
+ 361 5937
+ 4338 5912
+ 358 5939
= 5940 4173
= 5939 1
+ 4281 5904
+ 361 5943
+ 4338 5911
+ 358 5945
= 5946 4173
spec 4488 4302 4497
refl 5944
law 5949
subst 5947 5943 5828 5948 5950
spec 4488 5904 4497
subst 5942 5944 5829 5951 5952
refl 5938
law 5954
subst 5941 5937 5829 5953 5955
spec 4488 5905 4497
subst 5936 5938 5830 5956 5957
refl 5932
law 5959
subst 5935 5931 5830 5958 5960
spec 4488 5906 4497
subst 5930 5932 5831 5961 5962
refl 5926
law 5964
subst 5929 5925 5831 5963 5965
spec 4488 5907 4497
subst 5924 5926 5832 5966 5967
refl 5920
law 5969
subst 5923 5919 5832 5968 5970
spec 4488 5908 4497
subst 5918 5920 5833 5971 5972
+ 4284 5572
+ 4281 5974
+ 4341 5579
+ 4338 5976
= 5977 4486
= 5976 1
+ 361 4301
+ 361 5980
+ 361 5981
+ 361 5982
+ 361 5983
+ 361 5984
+ 4281 5985
+ 358 4373
+ 358 5987
+ 358 5988
+ 358 5989
+ 358 5990
+ 358 5991
+ 4338 5992
= 5993 1
+ 4281 5984
+ 361 5995
+ 4338 5991
+ 358 5997
= 5998 4173
= 5997 1
+ 4281 5983
+ 361 6001
+ 4338 5990
+ 358 6003
= 6004 4173
= 6003 1
+ 4281 5982
+ 361 6007
+ 4338 5989
+ 358 6009
= 6010 4173
= 6009 1
+ 4281 5981
+ 361 6013
+ 4338 5988
+ 358 6015
= 6016 4173
= 6015 1
+ 4281 5980
+ 361 6019
+ 4338 5987
+ 358 6021
= 6022 4173
spec 4488 4301 4497
refl 6020
law 6025
subst 6023 6019 5904 6024 6026
spec 4488 5980 4497
subst 6018 6020 5905 6027 6028
refl 6014
law 6030
subst 6017 6013 5905 6029 6031
spec 4488 5981 4497
subst 6012 6014 5906 6032 6033
refl 6008
law 6035
subst 6011 6007 5906 6034 6036
spec 4488 5982 4497
subst 6006 6008 5907 6037 6038
refl 6002
law 6040
subst 6005 6001 5907 6039 6041
spec 4488 5983 4497
subst 6000 6002 5908 6042 6043
refl 5996
law 6045
subst 5999 5995 5908 6044 6046
spec 4488 5984 4497
subst 5994 5996 5909 6047 6048
+ 4283 5572
+ 4281 6050
+ 4340 5579
+ 4338 6052
= 6053 4486
= 6052 1
+ 361 4300
+ 361 6056
+ 361 6057
+ 361 6058
+ 361 6059
+ 361 6060
+ 4281 6061
+ 358 4372
+ 358 6063
+ 358 6064
+ 358 6065
+ 358 6066
+ 358 6067
+ 4338 6068
= 6069 1
+ 4281 6060
+ 361 6071
+ 4338 6067
+ 358 6073
= 6074 4173
= 6073 1
+ 4281 6059
+ 361 6077
+ 4338 6066
+ 358 6079
= 6080 4173
= 6079 1
+ 4281 6058
+ 361 6083
+ 4338 6065
+ 358 6085
= 6086 4173
= 6085 1
+ 4281 6057
+ 361 6089
+ 4338 6064
+ 358 6091
= 6092 4173
= 6091 1
+ 4281 6056
+ 361 6095
+ 4338 6063
+ 358 6097
= 6098 4173
spec 4488 4300 4497
refl 6096
law 6101
subst 6099 6095 5980 6100 6102
spec 4488 6056 4497
subst 6094 6096 5981 6103 6104
refl 6090
law 6106
subst 6093 6089 5981 6105 6107
spec 4488 6057 4497
subst 6088 6090 5982 6108 6109
refl 6084
law 6111
subst 6087 6083 5982 6110 6112
spec 4488 6058 4497
subst 6082 6084 5983 6113 6114
refl 6078
law 6116
subst 6081 6077 5983 6115 6117
spec 4488 6059 4497
subst 6076 6078 5984 6118 6119
refl 6072
law 6121
subst 6075 6071 5984 6120 6122
spec 4488 6060 4497
subst 6070 6072 5985 6123 6124
+ 4282 5572
+ 4281 6126
+ 4339 5579
+ 4338 6128
= 6129 4486
= 6128 1
+ 361 4299
+ 361 6132
+ 361 6133
+ 361 6134
+ 361 6135
+ 361 6136
+ 4281 6137
+ 358 4371
+ 358 6139
+ 358 6140
+ 358 6141
+ 358 6142
+ 358 6143
+ 4338 6144
= 6145 1
+ 4281 6136
+ 361 6147
+ 4338 6143
+ 358 6149
= 6150 4173
= 6149 1
+ 4281 6135
+ 361 6153
+ 4338 6142
+ 358 6155
= 6156 4173
= 6155 1
+ 4281 6134
+ 361 6159
+ 4338 6141
+ 358 6161
= 6162 4173
= 6161 1
+ 4281 6133
+ 361 6165
+ 4338 6140
+ 358 6167
= 6168 4173
= 6167 1
+ 4281 6132
+ 361 6171
+ 4338 6139
+ 358 6173
= 6174 4173
spec 4488 4299 4497
refl 6172
law 6177
subst 6175 6171 6056 6176 6178
spec 4488 6132 4497
subst 6170 6172 6057 6179 6180
refl 6166
law 6182
subst 6169 6165 6057 6181 6183
spec 4488 6133 4497
subst 6164 6166 6058 6184 6185
refl 6160
law 6187
subst 6163 6159 6058 6186 6188
spec 4488 6134 4497
subst 6158 6160 6059 6189 6190
refl 6154
law 6192
subst 6157 6153 6059 6191 6193
spec 4488 6135 4497
subst 6152 6154 6060 6194 6195
refl 6148
law 6197
subst 6151 6147 6060 6196 6198
spec 4488 6136 4497
subst 6146 6148 6061 6199 6200
+ 4281 5572
+ 4281 6202
+ 4338 5579
+ 4338 6204
= 6205 4486
= 6204 1
+ 4281 5571
+ 361 6208
+ 4338 5578
+ 358 6210
= 6211 4173
= 6210 1
+ 4281 5570
+ 361 6214
+ 4338 5577
+ 358 6216
= 6217 4173
= 6216 1
+ 4281 5569
+ 361 6220
+ 4338 5576
+ 358 6222
= 6223 4173
= 6222 1
+ 4281 5568
+ 361 6226
+ 4338 5575
+ 358 6228
= 6229 4173
= 6228 1
+ 4281 5567
+ 361 6232
+ 4338 5574
+ 358 6234
= 6235 4173
spec 4488 4298 4497
refl 6233
law 6238
subst 6236 6232 6132 6237 6239
spec 4488 5567 4497
subst 6231 6233 6133 6240 6241
refl 6227
law 6243
subst 6230 6226 6133 6242 6244
spec 4488 5568 4497
subst 6225 6227 6134 6245 6246
refl 6221
law 6248
subst 6224 6220 6134 6247 6249
spec 4488 5569 4497
subst 6219 6221 6135 6250 6251
refl 6215
law 6253
subst 6218 6214 6135 6252 6254
spec 4488 5570 4497
subst 6213 6215 6136 6255 6256
refl 6209
law 6258
subst 6212 6208 6136 6257 6259
spec 4488 5571 4497
subst 6207 6209 6137 6260 6261
refl 6203
law 6263
subst 6206 6202 6137 6262 6264
spec 5443 5572 5449
subst 6131 6203 6138 6265 6266
subst 6131 6138 6061 6201 6267
refl 6127
law 6269
subst 6130 6126 6061 6268 6270
spec 5458 5572 5459
subst 6055 6127 6062 6271 6272
subst 6055 6062 5985 6125 6273
refl 6051
law 6275
subst 6054 6050 5985 6274 6276
spec 5468 5572 5469
subst 5979 6051 5986 6277 6278
subst 5979 5986 5909 6049 6279
refl 5975
law 6281
subst 5978 5974 5909 6280 6282
spec 5478 5572 5479
subst 5903 5975 5910 6283 6284
subst 5903 5910 5833 5973 6285
refl 5899
law 6287
subst 5902 5898 5833 6286 6288
spec 5488 5572 5489
subst 5827 5899 5834 6289 6290
subst 5827 5834 5757 5897 6291
refl 5823
law 6293
subst 5826 5822 5757 6292 6294
spec 5498 5572 5499
subst 5751 5823 5758 6295 6296
subst 5751 5758 5681 5821 6297
refl 5747
law 6299
subst 5750 5746 5681 6298 6300
spec 5508 5572 5509
subst 5675 5747 5682 6301 6302
subst 5675 5682 5605 5745 6303
refl 5671
law 6305
subst 5674 5670 5605 6304 6306
spec 5518 5572 5519
subst 5599 5671 5606 6307 6308
subst 5599 5606 4357 5669 6309
refl 5595
law 6311
subst 5598 5594 4357 6310 6312
spec 5528 5572 5535
subst 5593 5595 4358 6313 6314
refl 5589
law 6316
subst 5592 5588 4358 6315 6317
spec 5543 5572 5544
subst 5587 5589 4359 6318 6319
refl 5583
law 6321
subst 5586 5582 4359 6320 6322
spec 5552 5572 5553
subst 5581 5583 4360 6323 6324
* 851 4335
+ 5556 6326
* 851 4349
+ 5559 6328
= 6329 1
+ 4335 6326
+ 4349 6328
= 6332 5550
= 6328 1
+ 4335 4335
+ 4349 4349
= 6336 1
+ 4334 4335
+ 361 6338
+ 4348 4349
+ 358 6340
= 6341 4173
= 6340 1
+ 4333 4335
+ 361 6344
+ 4347 4349
+ 358 6346
= 6347 4173
= 6346 1
+ 4289 4335
+ 361 6350
+ 4346 4349
+ 358 6352
= 6353 4173
= 6352 1
+ 361 4297
+ 361 6356
+ 361 6357
+ 4281 6358
+ 358 4369
+ 358 6360
+ 358 6361
+ 4338 6362
= 6363 1
+ 4281 6357
+ 361 6365
+ 4338 6361
+ 358 6367
= 6368 4173
= 6367 1
+ 4281 6356
+ 361 6371
+ 4338 6360
+ 358 6373
= 6374 4173
spec 4488 4297 4497
refl 6372
law 6377
subst 6375 6371 5567 6376 6378
spec 4488 6356 4497
subst 6370 6372 5568 6379 6380
refl 6366
law 6382
subst 6369 6365 5568 6381 6383
spec 4488 6357 4497
subst 6364 6366 5569 6384 6385
+ 4288 4335
+ 4281 6387
+ 4345 4349
+ 4338 6389
= 6390 4486
= 6389 1
+ 361 4296
+ 361 6393
+ 361 6394
+ 4281 6395
+ 358 4368
+ 358 6397
+ 358 6398
+ 4338 6399
= 6400 1
+ 4281 6394
+ 361 6402
+ 4338 6398
+ 358 6404
= 6405 4173
= 6404 1
+ 4281 6393
+ 361 6408
+ 4338 6397
+ 358 6410
= 6411 4173
spec 4488 4296 4497
refl 6409
law 6414
subst 6412 6408 6356 6413 6415
spec 4488 6393 4497
subst 6407 6409 6357 6416 6417
refl 6403
law 6419
subst 6406 6402 6357 6418 6420
spec 4488 6394 4497
subst 6401 6403 6358 6421 6422
+ 4287 4335
+ 4281 6424
+ 4344 4349
+ 4338 6426
= 6427 4486
= 6426 1
+ 361 4295
+ 361 6430
+ 361 6431
+ 4281 6432
+ 358 4367
+ 358 6434
+ 358 6435
+ 4338 6436
= 6437 1
+ 4281 6431
+ 361 6439
+ 4338 6435
+ 358 6441
= 6442 4173
= 6441 1
+ 4281 6430
+ 361 6445
+ 4338 6434
+ 358 6447
= 6448 4173
spec 4488 4295 4497
refl 6446
law 6451
subst 6449 6445 6393 6450 6452
spec 4488 6430 4497
subst 6444 6446 6394 6453 6454
refl 6440
law 6456
subst 6443 6439 6394 6455 6457
spec 4488 6431 4497
subst 6438 6440 6395 6458 6459
+ 4286 4335
+ 4281 6461
+ 4343 4349
+ 4338 6463
= 6464 4486
= 6463 1
+ 361 4294
+ 361 6467
+ 361 6468
+ 4281 6469
+ 358 4366
+ 358 6471
+ 358 6472
+ 4338 6473
= 6474 1
+ 4281 6468
+ 361 6476
+ 4338 6472
+ 358 6478
= 6479 4173
= 6478 1
+ 4281 6467
+ 361 6482
+ 4338 6471
+ 358 6484
= 6485 4173
spec 4488 4294 4497
refl 6483
law 6488
subst 6486 6482 6430 6487 6489
spec 4488 6467 4497
subst 6481 6483 6431 6490 6491
refl 6477
law 6493
subst 6480 6476 6431 6492 6494
spec 4488 6468 4497
subst 6475 6477 6432 6495 6496
+ 4285 4335
+ 4281 6498
+ 4342 4349
+ 4338 6500
= 6501 4486
= 6500 1
+ 361 4293
+ 361 6504
+ 361 6505
+ 4281 6506
+ 358 4365
+ 358 6508
+ 358 6509
+ 4338 6510
= 6511 1
+ 4281 6505
+ 361 6513
+ 4338 6509
+ 358 6515
= 6516 4173
= 6515 1
+ 4281 6504
+ 361 6519
+ 4338 6508
+ 358 6521
= 6522 4173
spec 4488 4293 4497
refl 6520
law 6525
subst 6523 6519 6467 6524 6526
spec 4488 6504 4497
subst 6518 6520 6468 6527 6528
refl 6514
law 6530
subst 6517 6513 6468 6529 6531
spec 4488 6505 4497
subst 6512 6514 6469 6532 6533
+ 4284 4335
+ 4281 6535
+ 4341 4349
+ 4338 6537
= 6538 4486
= 6537 1
+ 361 4292
+ 361 6541
+ 361 6542
+ 4281 6543
+ 358 4364
+ 358 6545
+ 358 6546
+ 4338 6547
= 6548 1
+ 4281 6542
+ 361 6550
+ 4338 6546
+ 358 6552
= 6553 4173
= 6552 1
+ 4281 6541
+ 361 6556
+ 4338 6545
+ 358 6558
= 6559 4173
spec 4488 4292 4497
refl 6557
law 6562
subst 6560 6556 6504 6561 6563
spec 4488 6541 4497
subst 6555 6557 6505 6564 6565
refl 6551
law 6567
subst 6554 6550 6505 6566 6568
spec 4488 6542 4497
subst 6549 6551 6506 6569 6570
+ 4283 4335
+ 4281 6572
+ 4340 4349
+ 4338 6574
= 6575 4486
= 6574 1
+ 361 4291
+ 361 6578
+ 361 6579
+ 4281 6580
+ 358 4363
+ 358 6582
+ 358 6583
+ 4338 6584
= 6585 1
+ 4281 6579
+ 361 6587
+ 4338 6583
+ 358 6589
= 6590 4173
= 6589 1
+ 4281 6578
+ 361 6593
+ 4338 6582
+ 358 6595
= 6596 4173
spec 4488 4291 4497
refl 6594
law 6599
subst 6597 6593 6541 6598 6600
spec 4488 6578 4497
subst 6592 6594 6542 6601 6602
refl 6588
law 6604
subst 6591 6587 6542 6603 6605
spec 4488 6579 4497
subst 6586 6588 6543 6606 6607
+ 4282 4335
+ 4281 6609
+ 4339 4349
+ 4338 6611
= 6612 4486
= 6611 1
+ 361 4290
+ 361 6615
+ 361 6616
+ 4281 6617
+ 358 4362
+ 358 6619
+ 358 6620
+ 4338 6621
= 6622 1
+ 4281 6616
+ 361 6624
+ 4338 6620
+ 358 6626
= 6627 4173
= 6626 1
+ 4281 6615
+ 361 6630
+ 4338 6619
+ 358 6632
= 6633 4173
spec 4488 4290 4497
refl 6631
law 6636
subst 6634 6630 6578 6635 6637
spec 4488 6615 4497
subst 6629 6631 6579 6638 6639
refl 6625
law 6641
subst 6628 6624 6579 6640 6642
spec 4488 6616 4497
subst 6623 6625 6580 6643 6644
+ 4281 4335
+ 4281 6646
+ 4338 4349
+ 4338 6648
= 6649 4486
= 6648 1
+ 4281 4334
+ 361 6652
+ 4338 4348
+ 358 6654
= 6655 4173
= 6654 1
+ 4281 4333
+ 361 6658
+ 4338 4347
+ 358 6660
= 6661 4173
spec 4488 4289 4497
refl 6659
law 6664
subst 6662 6658 6615 6663 6665
spec 4488 4333 4497
subst 6657 6659 6616 6666 6667
refl 6653
law 6669
subst 6656 6652 6616 6668 6670
spec 4488 4334 4497
subst 6651 6653 6617 6671 6672
refl 6647
law 6674
subst 6650 6646 6617 6673 6675
spec 5443 4335 5449
subst 6614 6647 6618 6676 6677
subst 6614 6618 6580 6645 6678
refl 6610
law 6680
subst 6613 6609 6580 6679 6681
spec 5458 4335 5459
subst 6577 6610 6581 6682 6683
subst 6577 6581 6543 6608 6684
refl 6573
law 6686
subst 6576 6572 6543 6685 6687
spec 5468 4335 5469
subst 6540 6573 6544 6688 6689
subst 6540 6544 6506 6571 6690
refl 6536
law 6692
subst 6539 6535 6506 6691 6693
spec 5478 4335 5479
subst 6503 6536 6507 6694 6695
subst 6503 6507 6469 6534 6696
refl 6499
law 6698
subst 6502 6498 6469 6697 6699
spec 5488 4335 5489
subst 6466 6499 6470 6700 6701
subst 6466 6470 6432 6497 6702
refl 6462
law 6704
subst 6465 6461 6432 6703 6705
spec 5498 4335 5499
subst 6429 6462 6433 6706 6707
subst 6429 6433 6395 6460 6708
refl 6425
law 6710
subst 6428 6424 6395 6709 6711
spec 5508 4335 5509
subst 6392 6425 6396 6712 6713
subst 6392 6396 6358 6423 6714
refl 6388
law 6716
subst 6391 6387 6358 6715 6717
spec 5518 4335 5519
subst 6355 6388 6359 6718 6719
subst 6355 6359 5569 6386 6720
refl 6351
law 6722
subst 6354 6350 5569 6721 6723
spec 5528 4335 5535
subst 6349 6351 5570 6724 6725
refl 6345
law 6727
subst 6348 6344 5570 6726 6728
spec 5543 4335 5544
subst 6343 6345 5571 6729 6730
refl 6339
law 6732
subst 6342 6338 5571 6731 6733
spec 5552 4335 5553
subst 6337 6339 5572 6734 6735
+ 5556 5556
+ 5559 5559
= 6738 1
+ 4335 5556
+ 4349 5559
= 6741 5550
= 5559 1
* 51 4334
+ 4203 6744
* 51 4348
+ 4206 6746
= 6747 1
+ 361 6744
+ 358 6746
= 6750 4173
= 6746 1
* 51 4333
+ 4203 6753
* 51 4347
+ 4206 6755
= 6756 1
+ 361 6753
+ 358 6755
= 6759 4173
= 6755 1
* 51 4289
+ 4203 6762
* 51 4346
+ 4206 6764
= 6765 1
+ 361 6762
+ 358 6764
= 6768 4173
= 6764 1
* 51 4281
* 51 4288
+ 6771 6772
* 51 4338
* 51 4345
+ 6774 6775
= 6776 1
+ 4281 6772
+ 4338 6775
= 6779 4486
= 6775 1
* 51 4287
+ 6771 6782
* 51 4344
+ 6774 6784
= 6785 1
+ 4281 6782
+ 4338 6784
= 6788 4486
= 6784 1
* 51 4286
+ 6771 6791
* 51 4343
+ 6774 6793
= 6794 1
+ 4281 6791
+ 4338 6793
= 6797 4486
= 6793 1
* 51 4285
+ 6771 6800
* 51 4342
+ 6774 6802
= 6803 1
+ 4281 6800
+ 4338 6802
= 6806 4486
= 6802 1
* 51 4284
+ 6771 6809
* 51 4341
+ 6774 6811
= 6812 1
+ 4281 6809
+ 4338 6811
= 6815 4486
= 6811 1
* 51 4283
+ 6771 6818
* 51 4340
+ 6774 6820
= 6821 1
+ 4281 6818
+ 4338 6820
= 6824 4486
= 6820 1
* 51 4282
+ 6771 6827
* 51 4339
+ 6774 6829
= 6830 1
+ 4281 6827
+ 4338 6829
= 6833 4486
= 6829 1
+ 6771 6771
+ 6774 6774
= 6837 1
+ 4281 6771
+ 4338 6774
= 6840 4486
spec 56 4281 821
refl 6839
law 6843
subst 6841 6771 4281 6842 6844
+ 1 6774
= 6837 6846
refl 6836
law 6848
subst 6847 6771 4281 6842 6849
subst 6838 6839 4282 6845 6850
* 51 4486
+ 6774 55
= 6852 6853
spec 990 4281 991
spec 6854 4281 6855
subst 6835 6836 4282 6851 6856
refl 6832
law 6858
subst 6834 6827 4282 6857 6859
+ 1 6829
= 6830 6861
refl 6828
law 6863
subst 6862 6771 4281 6842 6864
subst 6831 6832 4283 6860 6865
spec 6854 4282 6855
subst 6826 6828 4283 6866 6867
refl 6823
law 6869
subst 6825 6818 4283 6868 6870
+ 1 6820
= 6821 6872
refl 6819
law 6874
subst 6873 6771 4281 6842 6875
subst 6822 6823 4284 6871 6876
spec 6854 4283 6855
subst 6817 6819 4284 6877 6878
refl 6814
law 6880
subst 6816 6809 4284 6879 6881
+ 1 6811
= 6812 6883
refl 6810
law 6885
subst 6884 6771 4281 6842 6886
subst 6813 6814 4285 6882 6887
spec 6854 4284 6855
subst 6808 6810 4285 6888 6889
refl 6805
law 6891
subst 6807 6800 4285 6890 6892
+ 1 6802
= 6803 6894
refl 6801
law 6896
subst 6895 6771 4281 6842 6897
subst 6804 6805 4286 6893 6898
spec 6854 4285 6855
subst 6799 6801 4286 6899 6900
refl 6796
law 6902
subst 6798 6791 4286 6901 6903
+ 1 6793
= 6794 6905
refl 6792
law 6907
subst 6906 6771 4281 6842 6908
subst 6795 6796 4287 6904 6909
spec 6854 4286 6855
subst 6790 6792 4287 6910 6911
refl 6787
law 6913
subst 6789 6782 4287 6912 6914
+ 1 6784
= 6785 6916
refl 6783
law 6918
subst 6917 6771 4281 6842 6919
subst 6786 6787 4288 6915 6920
spec 6854 4287 6855
subst 6781 6783 4288 6921 6922
refl 6778
law 6924
subst 6780 6772 4288 6923 6925
+ 1 6775
= 6776 6927
refl 6773
law 6929
subst 6928 6771 4281 6842 6930
subst 6777 6778 4289 6926 6931
spec 6854 4288 6855
subst 6770 6773 4289 6932 6933
refl 6767
law 6935
subst 6769 6762 4289 6934 6936
+ 1 6764
= 6765 6938
refl 6763
law 6940
subst 6939 4203 361 4220 6941
subst 6766 6767 4333 6937 6942
* 51 4173
+ 4206 55
= 6944 6945
spec 990 361 991
spec 6946 4289 6947
subst 6761 6763 4333 6943 6948
refl 6758
law 6950
subst 6760 6753 4333 6949 6951
+ 1 6755
= 6756 6953
refl 6754
law 6955
subst 6954 4203 361 4220 6956
subst 6757 6758 4334 6952 6957
spec 6946 4333 6947
subst 6752 6754 4334 6958 6959
refl 6749
law 6961
subst 6751 6744 4334 6960 6962
+ 1 6746
= 6747 6964
refl 6745
law 6966
subst 6965 4203 361 4220 6967
subst 6748 6749 4335 6963 6968
spec 6946 4334 6947
subst 6743 6745 4335 6969 6970
refl 6740
law 6972
subst 6742 5556 4335 6971 6973
+ 1 5559
= 6738 6975
refl 6737
law 6977
subst 6976 5556 4335 6971 6978
subst 6739 6740 6335 6974 6979
spec 881 4335 888
subst 6334 6737 6335 6980 6981
subst 6334 6335 5572 6736 6982
refl 6331
law 6984
subst 6333 6326 5572 6983 6985
+ 1 6328
= 6329 6987
refl 6327
law 6989
subst 6988 5556 4335 6971 6990
subst 6330 6331 5573 6986 6991
spec 902 4335 903
subst 5566 6327 5573 6992 6993
subst 5566 5573 4360 6325 6994
refl 5563
law 6996
subst 5565 5557 4360 6995 6997
+ 1 5560
= 5561 6999
refl 5558
law 7001
subst 7000 5556 4335 6971 7002
subst 5562 5563 4361 6998 7003
spec 4075 4335 4076
subst 4351 5558 4361 7004 7005
subst 4351 4361 4328 5555 7006
* 853 3549
* 853 3552
= 7009 4073
= 3552 1
+ 51 4085
* 7012 4085
+ 51 4088
* 7014 4088
= 7015 1
+ 4085 4289
+ 4088 4346
= 7018 1
+ 4084 4289
+ 361 7020
+ 4087 4346
+ 358 7022
= 7023 4173
+ 4087 1
+ 358 4173
= 7025 7026
spec 5533 361 5534
spec 7027 4289 7028
refl 7021
law 7030
subst 7024 7020 4334 7029 7031
+ 4088 1
+ 358 7025
= 7033 7034
spec 5533 4084 5534
spec 7035 4289 7036
subst 7019 7021 4335 7032 7037
* 51 4085
* 4085 4085
+ 7039 7040
* 51 4088
* 4088 4088
+ 7042 7043
= 7044 1
+ 4085 7040
+ 4088 7043
= 7047 7033
= 7043 1
+ 4283 4286
+ 4340 4343
= 7051 1
+ 4282 4286
+ 4281 7053
+ 4339 4343
+ 4338 7055
= 7056 4486
spec 5443 4286 5449
refl 7054
law 7059
subst 7057 7053 4288 7058 7060
spec 5458 4286 5459
subst 7052 7054 4289 7061 7062
* 361 4085
* 4084 4085
+ 7064 7065
* 358 4088
* 4087 4088
+ 7067 7068
= 7069 1
+ 4283 7065
+ 4340 7068
= 7072 5456
= 7068 1
+ 4283 4283
+ 4340 4340
= 7076 1
+ 4282 4283
+ 4281 7078
+ 4339 4340
+ 4338 7080
= 7081 4486
spec 5443 4283 5449
refl 7079
law 7084
subst 7082 7078 4285 7083 7085
spec 5458 4283 5459
subst 7077 7079 4286 7086 7087
+ 7064 7064
+ 7067 7067
= 7090 1
+ 4283 7064
+ 4340 7067
= 7093 5456
= 7067 1
* 361 361
* 361 4084
+ 7096 7097
* 358 358
* 358 4087
+ 7099 7100
= 7101 1
+ 4281 7097
+ 4338 7100
= 7104 4486
= 7100 1
+ 7096 7096
+ 7099 7099
= 7108 1
+ 4281 7096
+ 4338 7099
= 7111 4486
* 358 1
* 213 3815
= 7113 7114
spec 3827 127 3828
spec 7115 361 7116
refl 7110
law 7118
subst 7112 7096 4281 7117 7119
+ 1 7099
= 7108 7121
refl 7107
law 7123
subst 7122 7096 4281 7117 7124
subst 7109 7110 4282 7120 7125
* 358 4173
+ 7099 7113
= 7127 7128
* 1632 8
* 1632 5
+ 7131 4157
= 7130 7132
all 7133
spec 74 361 821
spec 7134 361 7135
spec 7129 361 7136
subst 7106 7107 4282 7126 7137
refl 7103
law 7139
subst 7105 7097 4282 7138 7140
+ 1 7100
= 7101 7142
refl 7098
law 7144
subst 7143 7096 4281 7117 7145
subst 7102 7103 4283 7141 7146
spec 7129 4084 7136
subst 7095 7098 4283 7147 7148
refl 7092
law 7150
subst 7094 7064 4283 7149 7151
+ 1 7067
= 7090 7153
refl 7089
law 7155
subst 7154 7064 4283 7149 7156
subst 7091 7092 7075 7152 7157
* 4087 1
+ 7113 7113
= 7159 7160
* 5529 1
+ 4157 59
= 7162 7163
all 7164
spec 80 361 821
spec 7165 361 7166
spec 7161 4085 7167
subst 7074 7089 7075 7158 7168
subst 7074 7075 4286 7088 7169
refl 7071
law 7171
subst 7073 7065 4286 7170 7172
+ 1 7068
= 7069 7174
refl 7066
law 7176
subst 7175 7064 4283 7149 7177
subst 7070 7071 7050 7173 7178
* 4088 1
+ 7113 7159
= 7180 7181
spec 7165 4084 7166
spec 7182 4085 7183
subst 7049 7066 7050 7179 7184
subst 7049 7050 4289 7063 7185
refl 7046
law 7187
subst 7048 7040 4289 7186 7188
+ 1 7043
= 7044 7190
= 7042 1
* 51 4084
+ 4203 7193
* 51 4087
+ 4206 7195
= 7196 1
+ 361 7193
+ 358 7195
= 7199 4173
= 7195 1
spec 6946 361 6947
subst 7201 4214 4084 4229 7202
refl 7198
law 7204
subst 7200 7193 4084 7203 7205
+ 1 7195
= 7196 7207
refl 7194
law 7209
subst 7208 4203 361 4220 7210
subst 7197 7198 4085 7206 7211
spec 6946 4084 6947
subst 7192 7194 4085 7212 7213
refl 7041
law 7215
subst 7191 7039 4085 7214 7216
subst 7045 7046 7017 7189 7217
* 7014 1
+ 55 7180
= 7219 7220
spec 886 4085 887
spec 7221 4085 7222
subst 7016 7041 7017 7218 7223
subst 7016 7017 4335 7038 7224
* 7012 362
* 7014 1633
= 7227 7219
refl 7226
law 7229
subst 7228 362 4085 4248 7230
= 3552 4268
= 1634 329
refl 363
law 7234
subst 7233 362 4085 4248 7235
refl 3549
law 7237
subst 7232 363 7012 7236 7238
subst 7011 7226 7013 7231 7239
subst 7011 7013 4335 7225 7240
refl 7008
law 7242
subst 7010 3549 4335 7241 7243
* 1 3552
= 3553 7245
refl 3550
law 7247
subst 7246 809 853 1057 7248
subst 4332 7008 4336 7244 7249
subst 4332 4336 4328 7007 7250
subst 4331 3550 4328 7251 4277
subst 4330 3551 4329 7252 4277
+ 361 4085
+ 361 7254
+ 361 7255
+ 51 7256
* 7257 7257
+ 358 4088
+ 358 7259
+ 358 7260
+ 51 7261
* 7262 7262
= 7263 1
+ 7257 4322
+ 4338 4426
+ 358 7266
+ 358 7267
+ 358 7268
+ 358 7269
+ 358 7270
+ 358 7271
+ 7262 7272
= 7273 1
+ 7256 4322
+ 51 7275
+ 7261 7272
+ 51 7277
= 7278 329
= 7277 1
+ 7255 4322
+ 361 7281
+ 7260 7272
+ 358 7283
= 7284 4173
= 7283 1
+ 7254 4322
+ 361 7287
+ 7259 7272
+ 358 7289
= 7290 4173
= 7289 1
+ 4085 4322
+ 361 7293
+ 4088 7272
+ 358 7295
= 7296 4173
= 7295 1
+ 4084 4322
+ 361 7299
+ 4087 7272
+ 358 7301
= 7302 4173
spec 7027 4322 7028
refl 7300
law 7305
subst 7303 7299 4324 7304 7306
spec 7035 4322 7036
subst 7298 7300 4325 7307 7308
refl 7294
law 7310
subst 7297 7293 4325 7309 7311
+ 7259 1
+ 358 7033
= 7313 7314
spec 5533 4085 5534
spec 7315 4322 7316
subst 7292 7294 4326 7312 7317
refl 7288
law 7319
subst 7291 7287 4326 7318 7320
+ 7260 1
+ 358 7313
= 7322 7323
spec 5533 7254 5534
spec 7324 4322 7325
subst 7286 7288 4327 7321 7326
refl 7282
law 7328
subst 7285 7281 4327 7327 7329
+ 7261 1
+ 358 7322
= 7331 7332
spec 5533 7255 5534
spec 7333 4322 7334
subst 7280 7282 4328 7330 7335
refl 7276
law 7337
subst 7279 7275 4328 7336 7338
+ 7262 1
+ 51 7331
= 7340 7341
spec 921 7256 922
spec 7342 4322 7343
subst 7274 7276 4329 7339 7344
* 51 7257
* 7256 7257
+ 7346 7347
* 51 7262
* 7261 7262
+ 7349 7350
= 7351 1
+ 7257 7347
+ 7262 7350
= 7354 7340
= 7350 1
+ 361 4286
+ 7357 5009
+ 358 4343
+ 7359 5019
= 7360 1
+ 4286 5009
+ 361 7362
+ 4343 5019
+ 358 7364
= 7365 4173
= 7364 1
+ 4285 5009
+ 4281 7368
+ 4342 5019
+ 4338 7370
= 7371 4486
= 7370 1
+ 4284 5009
+ 4281 7374
+ 4341 5019
+ 4338 7376
= 7377 4486
= 7376 1
+ 4283 5009
+ 4281 7380
+ 4340 5019
+ 4338 7382
= 7383 4486
= 7382 1
+ 4282 5009
+ 4281 7386
+ 4339 5019
+ 4338 7388
= 7389 4486
= 7388 1
+ 4281 5044
+ 4338 5046
= 7393 4486
refl 7392
law 7395
subst 7394 5044 4894 5093 7396
spec 5443 5009 5449
subst 7391 7392 4929 7397 7398
subst 7391 4929 4779 4978 7399
refl 7387
law 7401
subst 7390 7386 4779 7400 7402
spec 5458 5009 5459
subst 7385 7387 4814 7403 7404
subst 7385 4814 4664 4863 7405
refl 7381
law 7407
subst 7384 7380 4664 7406 7408
spec 5468 5009 5469
subst 7379 7381 4699 7409 7410
subst 7379 4699 4549 4748 7411
refl 7375
law 7413
subst 7378 7374 4549 7412 7414
spec 5478 5009 5479
subst 7373 7375 4584 7415 7416
subst 7373 4584 4413 4633 7417
refl 7369
law 7419
subst 7372 7368 4413 7418 7420
spec 5488 5009 5489
subst 7367 7369 4456 7421 7422
subst 7367 4456 4321 4518 7423
refl 7363
law 7425
subst 7366 7362 4321 7424 7426
+ 7359 1
+ 358 5486
= 7428 7429
spec 5533 4286 5534
spec 7430 5009 7431
subst 7361 7363 4322 7427 7432
* 361 7257
* 7255 7257
+ 7434 7435
* 358 7262
* 7260 7262
+ 7437 7438
= 7439 1
+ 7357 7435
+ 7359 7438
= 7442 7428
= 7438 1
+ 7357 5755
+ 7359 5762
= 7446 1
+ 4286 5755
+ 361 7448
+ 4343 5762
+ 358 7450
= 7451 4173
= 7450 1
+ 4285 5755
+ 4281 7454
+ 4342 5762
+ 4338 7456
= 7457 4486
= 7456 1
+ 4284 5755
+ 4281 7460
+ 4341 5762
+ 4338 7462
= 7463 4486
= 7462 1
+ 4283 5755
+ 4281 7466
+ 4340 5762
+ 4338 7468
= 7469 4486
= 7468 1
+ 4282 5755
+ 4281 7472
+ 4339 5762
+ 4338 7474
= 7475 4486
= 7474 1
+ 4281 5773
+ 4338 5775
= 7479 4486
refl 7478
law 7481
subst 7480 5773 5679 5811 7482
spec 5443 5755 5449
subst 7477 7478 5697 7483 7484
subst 7477 5697 5603 5735 7485
refl 7473
law 7487
subst 7476 7472 5603 7486 7488
spec 5458 5755 5459
subst 7471 7473 5621 7489 7490
subst 7471 5621 4355 5659 7491
refl 7467
law 7493
subst 7470 7466 4355 7492 7494
spec 5468 5755 5469
subst 7465 7467 5374 7495 7496
subst 7465 5374 5238 5412 7497
refl 7461
law 7499
subst 7464 7460 5238 7498 7500
spec 5478 5755 5479
subst 7459 7461 5280 7501 7502
subst 7459 5280 5123 5318 7503
refl 7455
law 7505
subst 7458 7454 5123 7504 7506
spec 5488 5755 5489
subst 7453 7455 5165 7507 7508
subst 7453 5165 5008 5203 7509
refl 7449
law 7511
subst 7452 7448 5008 7510 7512
spec 7430 5755 7431
subst 7447 7449 5009 7513 7514
* 7254 7257
+ 7434 7516
* 7259 7262
+ 7437 7518
= 7519 1
+ 7357 7516
+ 7359 7518
= 7522 7428
= 7518 1
+ 7357 5569
+ 7359 5576
= 7526 1
+ 4286 5569
+ 361 7528
+ 4343 5576
+ 358 7530
= 7531 4173
= 7530 1
+ 4285 5569
+ 4281 7534
+ 4342 5576
+ 4338 7536
= 7537 4486
= 7536 1
+ 4284 5569
+ 4281 7540
+ 4341 5576
+ 4338 7542
= 7543 4486
= 7542 1
+ 4283 5569
+ 4281 7546
+ 4340 5576
+ 4338 7548
= 7549 4486
= 7548 1
+ 4282 5569
+ 4281 7552
+ 4339 5576
+ 4338 7554
= 7555 4486
= 7554 1
+ 4281 6220
+ 4338 6222
= 7559 4486
refl 7558
law 7561
subst 7560 6220 6134 6247 7562
spec 5443 5569 5449
subst 7557 7558 6159 7563 7564
subst 7557 6159 6058 6186 7565
refl 7553
law 7567
subst 7556 7552 6058 7566 7568
spec 5458 5569 5459
subst 7551 7553 6083 7569 7570
subst 7551 6083 5982 6110 7571
refl 7547
law 7573
subst 7550 7546 5982 7572 7574
spec 5468 5569 5469
subst 7545 7547 6007 7575 7576
subst 7545 6007 5906 6034 7577
refl 7541
law 7579
subst 7544 7540 5906 7578 7580
spec 5478 5569 5479
subst 7539 7541 5931 7581 7582
subst 7539 5931 5830 5958 7583
refl 7535
law 7585
subst 7538 7534 5830 7584 7586
spec 5488 5569 5489
subst 7533 7535 5855 7587 7588
subst 7533 5855 5754 5882 7589
refl 7529
law 7591
subst 7532 7528 5754 7590 7592
spec 7430 5569 7431
subst 7527 7529 5755 7593 7594
* 4085 7257
+ 7434 7596
* 4088 7262
+ 7437 7598
= 7599 1
+ 7357 7596
+ 7359 7598
= 7602 7428
= 7598 1
+ 7357 6542
+ 7359 6546
= 7606 1
+ 4286 6542
+ 361 7608
+ 4343 6546
+ 358 7610
= 7611 4173
= 7610 1
+ 4285 6542
+ 4281 7614
+ 4342 6546
+ 4338 7616
= 7617 4486
= 7616 1
+ 4284 6542
+ 4281 7620
+ 4341 6546
+ 4338 7622
= 7623 4486
= 7622 1
+ 4283 6542
+ 4281 7626
+ 4340 6546
+ 4338 7628
= 7629 4486
= 7628 1
+ 4282 6542
+ 4281 7632
+ 4339 6546
+ 4338 7634
= 7635 4486
= 7634 1
+ 4281 6550
+ 4338 6552
= 7639 4486
refl 7638
law 7641
subst 7640 6550 6505 6566 7642
spec 5443 6542 5449
subst 7637 7638 6513 7643 7644
subst 7637 6513 6468 6529 7645
refl 7633
law 7647
subst 7636 7632 6468 7646 7648
spec 5458 6542 5459
subst 7631 7633 6476 7649 7650
subst 7631 6476 6431 6492 7651
refl 7627
law 7653
subst 7630 7626 6431 7652 7654
spec 5468 6542 5469
subst 7625 7627 6439 7655 7656
subst 7625 6439 6394 6455 7657
refl 7621
law 7659
subst 7624 7620 6394 7658 7660
spec 5478 6542 5479
subst 7619 7621 6402 7661 7662
subst 7619 6402 6357 6418 7663
refl 7615
law 7665
subst 7618 7614 6357 7664 7666
spec 5488 6542 5489
subst 7613 7615 6365 7667 7668
subst 7613 6365 5568 6381 7669
refl 7609
law 7671
subst 7612 7608 5568 7670 7672
spec 7430 6542 7431
subst 7607 7609 5569 7673 7674
* 4084 7257
+ 7434 7676
* 4087 7262
+ 7437 7678
= 7679 1
+ 7357 7676
+ 7359 7678
= 7682 7428
= 7678 1
+ 7357 7357
+ 7359 7359
= 7686 1
+ 4286 7357
+ 361 7688
+ 4343 7359
+ 358 7690
= 7691 4173
= 7690 1
+ 4285 7357
+ 4281 7694
+ 4342 7359
+ 4338 7696
= 7697 4486
= 7696 1
+ 4284 7357
+ 4281 7700
+ 4341 7359
+ 4338 7702
= 7703 4486
= 7702 1
+ 4283 7357
+ 4281 7706
+ 4340 7359
+ 4338 7708
= 7709 4486
= 7708 1
+ 361 4288
+ 4281 7712
spec 4488 4288 4497
+ 4282 7357
+ 4281 7715
+ 4339 7359
+ 4338 7717
= 7718 4486
= 7717 1
+ 361 4287
+ 4281 7721
spec 4488 4287 4497
+ 4281 7357
+ 4281 7724
+ 4338 7359
+ 4338 7726
= 7727 4486
spec 4488 4286 4497
refl 7725
law 7730
subst 7728 7724 7721 7729 7731
spec 5443 7357 5449
subst 7720 7725 7722 7732 7733
subst 7720 7722 7712 7723 7734
refl 7716
law 7736
subst 7719 7715 7712 7735 7737
spec 5458 7357 5459
subst 7711 7716 7713 7738 7739
subst 7711 7713 4333 7714 7740
refl 7707
law 7742
subst 7710 7706 4333 7741 7743
spec 5468 7357 5469
subst 7705 7707 6658 7744 7745
subst 7705 6658 6615 6663 7746
refl 7701
law 7748
subst 7704 7700 6615 7747 7749
spec 5478 7357 5479
subst 7699 7701 6630 7750 7751
subst 7699 6630 6578 6635 7752
refl 7695
law 7754
subst 7698 7694 6578 7753 7755
spec 5488 7357 5489
subst 7693 7695 6593 7756 7757
subst 7693 6593 6541 6598 7758
refl 7689
law 7760
subst 7692 7688 6541 7759 7761
spec 7430 7357 7431
subst 7687 7689 6542 7762 7763
+ 7434 7434
+ 7437 7437
= 7766 1
+ 7357 7434
+ 7359 7437
= 7769 7428
= 7437 1
* 361 51
* 361 7256
+ 7772 7773
* 358 51
* 358 7261
+ 7775 7776
= 7777 1
+ 361 7773
+ 358 7776
= 7780 4173
= 7776 1
* 361 7255
+ 7096 7783
* 358 7260
+ 7099 7785
= 7786 1
+ 4281 7783
+ 4338 7785
= 7789 4486
= 7785 1
* 361 7254
+ 7096 7792
* 358 7259
+ 7099 7794
= 7795 1
+ 4281 7792
+ 4338 7794
= 7798 4486
= 7794 1
+ 7096 7064
+ 7099 7067
= 7802 1
+ 4281 7064
+ 4338 7067
= 7805 4486
refl 7804
law 7807
subst 7806 7064 4283 7149 7808
= 7802 7153
refl 7801
law 7811
subst 7810 7096 4281 7117 7812
subst 7803 7804 4284 7809 7813
spec 7129 4085 7136
subst 7800 7801 4284 7814 7815
refl 7797
law 7817
subst 7799 7792 4284 7816 7818
+ 1 7794
= 7795 7820
refl 7793
law 7822
subst 7821 7096 4281 7117 7823
subst 7796 7797 4285 7819 7824
spec 7129 7254 7136
subst 7791 7793 4285 7825 7826
refl 7788
law 7828
subst 7790 7783 4285 7827 7829
+ 1 7785
= 7786 7831
refl 7784
law 7833
subst 7832 7096 4281 7117 7834
subst 7787 7788 4286 7830 7835
spec 7129 7255 7136
subst 7782 7784 4286 7836 7837
refl 7779
law 7839
subst 7781 7773 4286 7838 7840
+ 1 7776
= 7777 7842
spec 53 361 821
refl 7774
law 7845
subst 7843 7772 361 7844 7846
subst 7778 7779 7357 7841 7847
* 358 329
+ 7775 7113
= 7849 7850
spec 7134 51 7135
spec 7851 7256 7852
subst 7771 7774 7357 7848 7853
refl 7768
law 7855
subst 7770 7434 7357 7854 7856
+ 1 7437
= 7766 7858
refl 7765
law 7860
subst 7859 7434 7357 7854 7861
subst 7767 7768 7685 7857 7862
spec 7161 7257 7167
subst 7684 7765 7685 7863 7864
subst 7684 7685 6542 7764 7865
refl 7681
law 7867
subst 7683 7676 6542 7866 7868
+ 1 7678
= 7679 7870
refl 7677
law 7872
subst 7871 7434 7357 7854 7873
subst 7680 7681 7605 7869 7874
spec 7182 7257 7183
subst 7604 7677 7605 7875 7876
subst 7604 7605 5569 7675 7877
refl 7601
law 7879
subst 7603 7596 5569 7878 7880
+ 1 7598
= 7599 7882
refl 7597
law 7884
subst 7883 7434 7357 7854 7885
subst 7600 7601 7525 7881 7886
* 7259 1
+ 7113 7180
= 7888 7889
spec 7165 4085 7166
spec 7890 7257 7891
subst 7524 7597 7525 7887 7892
subst 7524 7525 5755 7595 7893
refl 7521
law 7895
subst 7523 7516 5755 7894 7896
+ 1 7518
= 7519 7898
refl 7517
law 7900
subst 7899 7434 7357 7854 7901
subst 7520 7521 7445 7897 7902
* 7260 1
+ 7113 7888
= 7904 7905
spec 7165 7254 7166
spec 7906 7257 7907
subst 7444 7517 7445 7903 7908
subst 7444 7445 5009 7515 7909
refl 7441
law 7911
subst 7443 7435 5009 7910 7912
+ 1 7438
= 7439 7914
refl 7436
law 7916
subst 7915 7434 7357 7854 7917
subst 7440 7441 7358 7913 7918
* 7261 1
+ 7113 7904
= 7920 7921
spec 7165 7255 7166
spec 7922 7257 7923
subst 7356 7436 7358 7919 7924
subst 7356 7358 4322 7433 7925
refl 7353
law 7927
subst 7355 7347 4322 7926 7928
+ 1 7350
= 7351 7930
= 7349 1
* 51 7256
+ 837 7933
* 51 7261
+ 837 7935
= 7936 1
+ 51 7933
+ 51 7935
= 7939 329
= 7935 1
* 51 7255
+ 4203 7942
* 51 7260
+ 4206 7944
= 7945 1
+ 361 7942
+ 358 7944
= 7948 4173
= 7944 1
* 51 7254
+ 4203 7951
* 51 7259
+ 4206 7953
= 7954 1
+ 361 7951
+ 358 7953
= 7957 4173
= 7953 1
+ 4203 7039
+ 4206 7042
= 7961 1
+ 361 7039
+ 358 7042
= 7964 4173
refl 7963
law 7966
subst 7965 7039 4085 7214 7967
+ 1 7042
= 7961 7969
refl 7960
law 7971
subst 7970 4203 361 4220 7972
subst 7962 7963 7254 7968 7973
spec 6946 4085 6947
subst 7959 7960 7254 7974 7975
refl 7956
law 7977
subst 7958 7951 7254 7976 7978
+ 1 7953
= 7954 7980
refl 7952
law 7982
subst 7981 4203 361 4220 7983
subst 7955 7956 7255 7979 7984
spec 6946 7254 6947
subst 7950 7952 7255 7985 7986
refl 7947
law 7988
subst 7949 7942 7255 7987 7989
+ 1 7944
= 7945 7991
refl 7943
law 7993
subst 7992 4203 361 4220 7994
subst 7946 7947 7256 7990 7995
spec 6946 7255 6947
subst 7941 7943 7256 7996 7997
refl 7938
law 7999
subst 7940 7933 7256 7998 8000
+ 1 7935
= 7936 8002
refl 7934
law 8004
subst 8003 837 51 869 8005
subst 7937 7938 7257 8001 8006
spec 985 7256 992
subst 7932 7934 7257 8007 8008
refl 7348
law 8010
subst 7931 7346 7257 8009 8011
subst 7352 7353 7265 7929 8012
* 7262 1
+ 55 7920
= 8014 8015
spec 886 7256 887
spec 8016 7257 8017
subst 7264 7348 7265 8013 8018
subst 7264 7265 4329 7345 8019
* 7257 3544
* 7262 3546
= 8022 8014
= 3546 1
+ 7012 4085
+ 7014 4088
= 8026 1
+ 4085 4085
+ 51 8028
+ 4088 4088
+ 51 8030
= 8031 329
= 8030 1
+ 4084 4085
+ 361 8034
+ 4087 4088
+ 358 8036
= 8037 4173
spec 7027 4085 7028
refl 8035
law 8040
subst 8038 8034 7255 8039 8041
spec 7035 4085 7036
subst 8033 8035 7256 8042 8043
refl 8029
law 8045
subst 8032 8028 7256 8044 8046
+ 7014 1
+ 51 7033
= 8048 8049
spec 921 4085 922
spec 8050 4085 8051
subst 8027 8029 7257 8047 8052
+ 7012 362
+ 7014 1633
= 8055 8048
refl 8054
law 8057
subst 8056 362 4085 4248 8058
+ 1 1633
= 3546 8060
refl 3544
law 8062
subst 8061 363 7012 7236 8063
subst 8024 8054 8025 8059 8064
subst 8024 8025 7257 8053 8065
refl 8021
law 8067
subst 8023 3544 7257 8066 8068
* 1 3546
= 3547 8070
refl 3545
law 8072
subst 8071 3544 7257 8066 8073
subst 3548 8021 7258 8069 8074
subst 3548 7258 4329 8020 8075
subst 3548 4329 3551 7253 8076
subst 3548 3551 387 4279 8077
* 8060 8060
= 3542 8079
refl 3541
law 8081
subst 8080 358 363 821 8082
subst 3543 3545 387 8078 8083
= 376 811
refl 384
law 8086
subst 8085 17 370 821 8087
subst 3540 3541 387 8084 8088
mp 388 821 8089
+ 389 359
= 375 8091
+ 1500 1
= 8 8093
imp 8094 1501
spec 40 1 821
spec 39 389 8096
spec 8095 359 8097
+ 5 359
= 8099 1
= 361 1
* 365 365
* 1636 1636
= 8103 1
* 359 358
+ 8105 8105
+ 8106 0
* 359 1632
+ 8108 8108
+ 8109 0
= 8110 1
* 359 363
+ 8105 8112
+ 8113 0
* 359 1634
+ 8108 8115
+ 8116 0
= 8117 1
* 359 370
+ 8119 359
* 359 1669
+ 8121 359
+ 815 359
= 8122 8123
subst 820 17 370 821 823
refl 8120
law 8126
subst 8124 370 17 8125 8127
+ 361 4087
+ 361 8129
+ 361 8130
+ 361 8131
+ 361 8132
+ 361 8133
+ 51 8134
+ 51 8135
= 1 8122
= 8122 1
+ 8134 851
+ 1632 1632
+ 358 8140
+ 358 8141
+ 358 8142
+ 358 8143
+ 358 8144
+ 358 8145
+ 8146 851
= 8147 1
+ 51 8133
+ 51 8149
+ 361 8150
+ 51 8145
+ 51 8152
+ 358 8153
= 8154 1
+ 361 8149
+ 51 8156
+ 358 8152
+ 51 8158
= 8159 329
+ 358 329
+ 51 4173
= 8161 8162
+ 1632 1
+ 5 8164
= 5531 8165
all 8166
spec 34 361 821
spec 8167 51 8168
spec 8163 8133 8169
refl 8157
law 8171
subst 8160 8156 8135 8170 8172
spec 8163 8149 8169
subst 8155 8157 8136 8173 8174
+ 8133 851
+ 361 8176
+ 8145 851
+ 358 8178
= 8179 4173
= 8178 1
+ 51 8132
+ 51 8182
+ 361 8183
+ 51 8144
+ 51 8185
+ 358 8186
= 8187 1
+ 361 8182
+ 51 8189
+ 358 8185
+ 51 8191
= 8192 329
spec 8163 8132 8169
refl 8190
law 8195
subst 8193 8189 8149 8194 8196
spec 8163 8182 8169
subst 8188 8190 8150 8197 8198
+ 8132 851
+ 361 8200
+ 8144 851
+ 358 8202
= 8203 4173
= 8202 1
+ 51 8131
+ 51 8206
+ 361 8207
+ 51 8143
+ 51 8209
+ 358 8210
= 8211 1
+ 361 8206
+ 51 8213
+ 358 8209
+ 51 8215
= 8216 329
spec 8163 8131 8169
refl 8214
law 8219
subst 8217 8213 8182 8218 8220
spec 8163 8206 8169
subst 8212 8214 8183 8221 8222
+ 8131 851
+ 361 8224
+ 8143 851
+ 358 8226
= 8227 4173
= 8226 1
+ 51 8130
+ 51 8230
+ 361 8231
+ 51 8142
+ 51 8233
+ 358 8234
= 8235 1
+ 361 8230
+ 51 8237
+ 358 8233
+ 51 8239
= 8240 329
spec 8163 8130 8169
refl 8238
law 8243
subst 8241 8237 8206 8242 8244
spec 8163 8230 8169
subst 8236 8238 8207 8245 8246
+ 8130 851
+ 361 8248
+ 8142 851
+ 358 8250
= 8251 4173
= 8250 1
+ 51 8129
+ 51 8254
+ 361 8255
+ 51 8141
+ 51 8257
+ 358 8258
= 8259 1
+ 361 8254
+ 51 8261
+ 358 8257
+ 51 8263
= 8264 329
spec 8163 8129 8169
refl 8262
law 8267
subst 8265 8261 8230 8266 8268
spec 8163 8254 8169
subst 8260 8262 8231 8269 8270
+ 8129 851
+ 361 8272
+ 8141 851
+ 358 8274
= 8275 4173
= 8274 1
+ 51 4087
+ 51 8278
+ 361 8279
+ 51 8140
+ 51 8281
+ 358 8282
= 8283 1
+ 361 8278
+ 51 8285
+ 358 8281
+ 51 8287
= 8288 329
spec 8163 4087 8169
refl 8286
law 8291
subst 8289 8285 8254 8290 8292
spec 8163 8278 8169
subst 8284 8286 8255 8293 8294
+ 4087 851
+ 361 8296
+ 8140 851
+ 358 8298
= 8299 4173
= 8298 1
+ 51 358
+ 51 8302
+ 358 8303
+ 51 1632
+ 51 8305
+ 1632 8306
= 8307 1
+ 358 8302
+ 51 8309
+ 1632 8305
+ 51 8311
= 8312 329
+ 1632 329
+ 51 8164
= 8314 8315
+ 1655 8
+ 1655 1
+ 5 8318
= 8317 8319
all 8320
spec 34 358 821
spec 8321 51 8322
spec 8316 358 8323
refl 8310
law 8325
subst 8313 8309 8278 8324 8326
spec 8316 8302 8323
subst 8308 8310 8279 8327 8328
+ 358 851
+ 358 8330
+ 1632 851
+ 1632 8332
= 8333 8164
= 8332 1
+ 358 51
+ 51 8336
+ 1632 51
+ 51 8338
= 8339 329
+ 1 1632
= 8164 8341
spec 15 358 821
spec 8342 51 8343
refl 8337
law 8345
subst 8340 8336 8302 8344 8346
spec 8316 51 8323
subst 8335 8337 8303 8347 8348
refl 8331
law 8350
subst 8334 8330 8303 8349 8351
+ 8140 1
+ 1632 8164
= 8353 8354
+ 1655 5
+ 8356 1
= 8357 8317
all 8358
spec 23 358 821
spec 8359 358 8360
spec 8355 851 8361
subst 8301 8331 8304 8352 8362
subst 8301 8304 8279 8329 8363
refl 8297
law 8365
subst 8300 8296 8279 8364 8366
+ 8141 1
+ 358 8353
= 8368 8369
spec 5533 4087 5534
spec 8370 851 8371
subst 8277 8297 8280 8367 8372
subst 8277 8280 8255 8295 8373
refl 8273
law 8375
subst 8276 8272 8255 8374 8376
+ 8142 1
+ 358 8368
= 8378 8379
spec 5533 8129 5534
spec 8380 851 8381
subst 8253 8273 8256 8377 8382
subst 8253 8256 8231 8271 8383
refl 8249
law 8385
subst 8252 8248 8231 8384 8386
+ 8143 1
+ 358 8378
= 8388 8389
spec 5533 8130 5534
spec 8390 851 8391
subst 8229 8249 8232 8387 8392
subst 8229 8232 8207 8247 8393
refl 8225
law 8395
subst 8228 8224 8207 8394 8396
+ 8144 1
+ 358 8388
= 8398 8399
spec 5533 8131 5534
spec 8400 851 8401
subst 8205 8225 8208 8397 8402
subst 8205 8208 8183 8223 8403
refl 8201
law 8405
subst 8204 8200 8183 8404 8406
+ 8145 1
+ 358 8398
= 8408 8409
spec 5533 8132 5534
spec 8410 851 8411
subst 8181 8201 8184 8407 8412
subst 8181 8184 8150 8199 8413
refl 8177
law 8415
subst 8180 8176 8150 8414 8416
+ 8146 1
+ 358 8408
= 8418 8419
spec 5533 8133 5534
spec 8420 851 8421
subst 8148 8177 8151 8417 8422
subst 8148 8151 8136 8175 8423
+ 8134 359
+ 8146 359
= 8426 8418
refl 8425
law 8428
subst 8427 359 851 958 8429
= 8122 375
= 8121 1
+ 361 358
+ 361 8433
+ 361 8434
* 851 8435
+ 358 1632
+ 358 8437
+ 358 8438
* 851 8439
= 8440 1
+ 8435 8435
+ 8439 8439
= 8443 1
+ 8434 8435
+ 361 8445
+ 8438 8439
+ 358 8447
= 8448 4173
= 8447 1
+ 8433 8435
+ 361 8451
+ 8437 8439
+ 358 8453
= 8454 4173
= 8453 1
+ 358 8435
+ 361 8457
+ 1632 8439
+ 358 8459
= 8460 4173
= 8459 1
+ 358 8434
+ 361 8463
+ 1632 8438
+ 358 8465
= 8466 4173
= 8465 1
+ 358 8433
+ 361 8469
+ 1632 8437
+ 358 8471
= 8472 4173
+ 1632 4173
+ 358 8164
= 8474 8475
spec 8321 361 8322
spec 8476 358 8477
refl 8470
law 8479
subst 8473 8469 8129 8478 8480
spec 8476 8433 8477
subst 8468 8470 8130 8481 8482
refl 8464
law 8484
subst 8467 8463 8130 8483 8485
spec 8476 8434 8477
subst 8462 8464 8131 8486 8487
refl 8458
law 8489
subst 8461 8457 8131 8488 8490
+ 8437 1
= 8492 8475
spec 5533 358 5534
spec 8493 8435 8494
subst 8456 8458 8132 8491 8495
refl 8452
law 8497
subst 8455 8451 8132 8496 8498
+ 8438 1
+ 358 8492
= 8500 8501
spec 5533 8433 5534
spec 8502 8435 8503
subst 8450 8452 8133 8499 8504
refl 8446
law 8506
subst 8449 8445 8133 8505 8507
+ 8439 1
+ 358 8500
= 8509 8510
spec 5533 8434 5534
spec 8511 8435 8512
subst 8444 8446 8134 8508 8513
* 51 8435
+ 8515 8515
* 51 8439
+ 8517 8517
= 8518 1
+ 8435 8515
+ 8439 8517
= 8521 8509
= 8517 1
* 51 8434
+ 4203 8524
* 51 8438
+ 4206 8526
= 8527 1
+ 361 8524
+ 358 8526
= 8530 4173
= 8526 1
* 51 8433
+ 4203 8533
* 51 8437
+ 4206 8535
= 8536 1
+ 361 8533
+ 358 8535
= 8539 4173
= 8535 1
+ 4203 4206
* 51 1632
+ 4206 8543
= 8544 1
+ 361 4206
+ 358 8543
= 8547 4173
spec 56 358 821
refl 8546
law 8550
subst 8548 4206 358 8549 8551
+ 1 8543
= 8544 8553
refl 8542
law 8555
subst 8554 4203 361 4220 8556
subst 8545 8546 8433 8552 8557
spec 6946 358 6947
subst 8541 8542 8433 8558 8559
refl 8538
law 8561
subst 8540 8533 8433 8560 8562
+ 1 8535
= 8536 8564
refl 8534
law 8566
subst 8565 4203 361 4220 8567
subst 8537 8538 8434 8563 8568
spec 6946 8433 6947
subst 8532 8534 8434 8569 8570
refl 8529
law 8572
subst 8531 8524 8434 8571 8573
+ 1 8526
= 8527 8575
refl 8525
law 8577
subst 8576 4203 361 4220 8578
subst 8528 8529 8435 8574 8579
spec 6946 8434 6947
subst 8523 8525 8435 8580 8581
refl 8520
law 8583
subst 8522 8515 8435 8582 8584
+ 1 8517
= 8518 8586
refl 8516
law 8588
subst 8587 8515 8435 8582 8589
subst 8519 8520 8442 8585 8590
spec 881 8435 888
subst 8441 8516 8442 8591 8592
subst 8441 8442 8134 8514 8593
* 851 370
* 851 1669
= 8596 879
= 1669 1
+ 358 4085
+ 1632 4088
= 8600 1
+ 358 4084
+ 361 8602
+ 1632 4087
+ 358 8604
= 8605 4173
= 8604 1
+ 358 361
+ 361 8608
+ 1632 358
+ 358 8610
= 8611 4173
spec 8342 361 8343
refl 8609
law 8614
subst 8612 8608 8433 8613 8615
spec 8476 361 8477
subst 8607 8609 8434 8616 8617
refl 8603
law 8619
subst 8606 8602 8434 8618 8620
spec 8476 4084 8477
subst 8601 8603 8435 8621 8622
= 1669 8164
refl 370
law 8625
subst 8624 362 4085 4248 8626
subst 8598 8599 8435 8623 8627
refl 8595
law 8629
subst 8597 370 8435 8628 8630
* 1 1669
= 8121 8632
refl 8119
law 8634
subst 8633 359 851 958 8635
subst 8432 8595 8436 8631 8636
subst 8432 8436 8134 8594 8637
subst 8431 8119 8134 8638 8127
subst 8138 8425 8139 8430 8639
subst 8138 8139 8136 8424 8640
subst 8137 8120 8136 8641 8127
+ 8136 0
add0 8136
law 8644
+ 1 0
= 8117 8646
= 8116 1
+ 51 7257
+ 4087 8649
+ 51 7262
+ 8140 8651
= 8652 1
+ 361 8435
+ 361 8654
+ 361 8655
+ 51 8656
+ 51 8657
+ 358 8658
+ 358 8439
+ 358 8660
+ 358 8661
+ 51 8662
+ 51 8663
+ 1632 8664
= 8665 1
+ 358 8657
+ 51 8667
+ 1632 8663
+ 51 8669
= 8670 329
= 8669 1
+ 358 8656
+ 51 8673
+ 1632 8662
+ 51 8675
= 8676 329
= 8675 1
+ 358 8655
+ 361 8679
+ 1632 8661
+ 358 8681
= 8682 4173
= 8681 1
+ 358 8654
+ 361 8685
+ 1632 8660
+ 358 8687
= 8688 4173
= 8687 1
spec 8476 8435 8477
subst 8690 8458 8132 8491 8691
refl 8686
law 8693
subst 8689 8685 8132 8692 8694
spec 8476 8654 8477
subst 8684 8686 8133 8695 8696
refl 8680
law 8698
subst 8683 8679 8133 8697 8699
spec 8476 8655 8477
subst 8678 8680 8134 8700 8701
refl 8674
law 8703
subst 8677 8673 8134 8702 8704
spec 8316 8656 8323
subst 8672 8674 8135 8705 8706
refl 8668
law 8708
subst 8671 8667 8135 8707 8709
spec 8316 8657 8323
subst 8666 8668 8136 8710 8711
+ 358 8649
+ 358 8713
+ 1632 8651
+ 1632 8715
= 8716 8164
= 8715 1
+ 358 7257
+ 51 8719
+ 1632 7262
+ 51 8721
= 8722 329
= 8721 1
+ 358 7256
+ 51 8725
+ 1632 7261
+ 51 8727
= 8728 329
= 8727 1
+ 358 7255
+ 361 8731
+ 1632 7260
+ 358 8733
= 8734 4173
= 8733 1
+ 358 7254
+ 361 8737
+ 1632 7259
+ 358 8739
= 8740 4173
= 8739 1
+ 361 8599
+ 358 8600
= 8744 4173
refl 8743
law 8746
subst 8745 8599 8435 8623 8747
spec 8476 4085 8477
subst 8742 8743 8654 8748 8749
refl 8738
law 8751
subst 8741 8737 8654 8750 8752
spec 8476 7254 8477
subst 8736 8738 8655 8753 8754
refl 8732
law 8756
subst 8735 8731 8655 8755 8757
spec 8476 7255 8477
subst 8730 8732 8656 8758 8759
refl 8726
law 8761
subst 8729 8725 8656 8760 8762
spec 8316 7256 8323
subst 8724 8726 8657 8763 8764
refl 8720
law 8766
subst 8723 8719 8657 8765 8767
spec 8316 7257 8323
subst 8718 8720 8658 8768 8769
refl 8714
law 8771
subst 8717 8713 8658 8770 8772
spec 8355 8649 8361
subst 8653 8714 8659 8773 8774
subst 8653 8659 8136 8712 8775
+ 4087 8112
+ 8140 8115
= 8778 8353
= 8115 1
* 851 7012
* 851 7014
= 8782 1
+ 7012 7012
+ 7014 7014
= 8785 1
+ 4085 7012
+ 51 8787
+ 4088 7014
+ 51 8789
= 8790 329
= 8789 1
+ 51 7255
+ 361 8793
spec 8163 7255 8169
+ 4084 7012
+ 361 8796
+ 4087 7014
+ 358 8798
= 8799 4173
= 8798 1
+ 51 7254
+ 361 8802
spec 8163 7254 8169
+ 361 7012
+ 361 8805
+ 358 7014
+ 358 8807
= 8808 4173
spec 8163 4085 8169
refl 8806
law 8811
subst 8809 8805 8802 8810 8812
spec 7027 7012 7028
subst 8801 8806 8803 8813 8814
subst 8801 8803 8793 8804 8815
refl 8797
law 8817
subst 8800 8796 8793 8816 8818
spec 7035 7012 7036
subst 8792 8797 8794 8819 8820
subst 8792 8794 7257 8795 8821
refl 8788
law 8823
subst 8791 8787 7257 8822 8824
spec 8050 7012 8051
subst 8786 8788 8649 8825 8826
* 51 7012
+ 8828 8828
* 51 7014
+ 8830 8830
= 8831 1
+ 7012 8828
+ 7014 8830
= 8834 8048
= 8830 1
+ 837 7039
+ 837 7042
= 8838 1
+ 51 7039
+ 51 7042
= 8841 329
refl 8840
law 8843
subst 8842 7039 4085 7214 8844
= 8838 7969
refl 8837
law 8847
subst 8846 837 51 869 8848
subst 8839 8840 7012 8845 8849
spec 985 4085 992
subst 8836 8837 7012 8850 8851
refl 8833
law 8853
subst 8835 8828 7012 8852 8854
+ 1 8830
= 8831 8856
refl 8829
law 8858
subst 8857 8828 7012 8852 8859
subst 8832 8833 8784 8855 8860
spec 881 7012 888
subst 8783 8829 8784 8861 8862
subst 8783 8784 8649 8827 8863
* 851 363
* 851 1634
= 8866 879
refl 8865
law 8868
subst 8867 363 7012 7236 8869
* 1 1634
= 8115 8871
refl 8112
law 8873
subst 8872 359 851 958 8874
subst 8780 8865 8781 8870 8875
subst 8780 8781 8649 8864 8876
refl 8777
law 8878
subst 8779 8112 8649 8877 8879
+ 1 8115
= 8116 8881
= 8108 1
* 851 1632
= 8884 1
+ 8543 8543
= 8886 1
+ 1632 8543
= 8888 8164
refl 4218
law 8890
subst 8889 4206 358 8549 8891
= 8886 8553
refl 4215
law 8894
subst 8893 4206 358 8549 8895
subst 8887 4218 4087 8892 8896
spec 881 358 888
subst 8885 4215 4087 8897 8898
* 1 1632
= 8108 8900
refl 8105
law 8902
subst 8901 359 851 958 8903
subst 8883 4207 4087 8899 8904
refl 8113
law 8906
subst 8882 8105 4087 8905 8907
subst 8648 8777 8650 8880 8908
subst 8648 8650 8136 8776 8909
refl 8114
law 8911
subst 8647 8113 8136 8910 8912
subst 8118 8643 8136 8645 8913
subst 8118 8136 8120 8642 8914
subst 8118 8120 8091 8128 8915
+ 8108 815
+ 8917 0
= 8110 8918
refl 8107
law 8920
subst 8919 358 363 821 8921
subst 8111 8114 8091 8916 8922
= 1 8110
+ 7259 0
add0 7259
law 8926
= 8110 8646
= 8109 1
+ 4087 4087
spec 8355 4087 8361
+ 4087 8105
+ 8140 8108
= 8933 8353
refl 8932
law 8935
subst 8934 8105 4087 8905 8936
+ 1 8108
= 8109 8938
refl 8106
law 8940
subst 8939 8105 4087 8905 8941
subst 8929 8932 8930 8937 8942
subst 8929 8930 7259 8931 8943
subst 8928 8106 7259 8944 8921
subst 8111 8925 7259 8927 8945
subst 8924 8107 7259 8946 8921
+ 213 213
* 8948 8948
+ 410 410
* 8950 8950
= 8951 1
* 213 8948
+ 8953 8953
* 410 8950
+ 8955 8955
= 8956 1
+ 4087 8953
+ 8140 8955
= 8959 8353
+ 410 1
* 410 8961
+ 1632 3820
= 8962 8963
* 402 8
* 402 1
+ 3845 8966
= 8965 8967
all 8968
spec 74 213 821
spec 8969 213 8970
spec 8964 213 8971
refl 8958
law 8973
subst 8960 8953 4087 8972 8974
+ 1 8955
= 8956 8976
refl 8954
law 8978
subst 8977 8953 4087 8972 8979
subst 8957 8958 8930 8975 8980
* 8950 1
+ 3820 3820
= 8982 8983
+ 402 5
* 8985 1
+ 8966 59
= 8986 8987
all 8988
spec 80 213 821
spec 8989 213 8990
spec 8984 8948 8991
subst 8952 8954 8930 8981 8992
subst 8952 8930 7259 8931 8993
* 8948 365
* 8950 1636
= 8996 8982
= 1636 1
* 851 213
* 851 410
= 9000 1
+ 1079 1079
+ 769 769
= 9003 1
+ 213 1079
+ 410 769
= 9006 8961
spec 56 213 821
refl 9005
law 9009
subst 9007 1079 213 9008 9010
+ 1 769
= 9003 9012
refl 9002
law 9014
subst 9013 1079 213 9008 9015
subst 9004 9005 8948 9011 9016
spec 881 213 888
subst 9001 9002 8948 9017 9018
= 1636 3833
refl 365
law 9021
subst 9020 359 851 958 9022
subst 8998 8999 8948 9019 9023
refl 8995
law 9025
subst 8997 365 8948 9024 9026
* 1 1636
= 8103 9028
refl 8102
law 9030
subst 9029 365 8948 9024 9031
subst 8104 8995 8949 9027 9032
subst 8104 8949 7259 8994 9033
subst 8104 7259 8107 8947 9034
subst 8104 8107 8091 8923 9035
= 361 811
refl 376
law 9038
subst 9037 112 365 821 9039
subst 8101 8102 8091 9036 9040
subst 8100 376 8091 9041 821
mp 8092 8098 9042
mp 390 8090 9043
intro 9044
intro 9045
mp 377 821 821
intro 9047
intro 9048
mp 379 821 9049
intro 9050
dne 9051
mp 377 9046 9052
intro 9053
mp 374 821 821
intro 9055
intro 9056
mp 379 821 9057
intro 9058
dne 9059
mp 374 9054 9060
intro 9061
mp 380 821 821
intro 9063
intro 9064
mp 382 821 9065
intro 9066
dne 9067
mp 380 9062 9068
intro 9069
mp 371 821 821
intro 9071
intro 9072
mp 382 821 9073
intro 9074
dne 9075
mp 371 9070 9076
intro 9077
mp 383 9078 821
intro 9079
mp 366 821 821
intro 9081
intro 9082
mp 368 821 9083
intro 9084
dne 9085
mp 366 9080 9086
intro 9087
mp 364 821 821
intro 9089
intro 9090
mp 368 821 9091
intro 9092
dne 9093
mp 364 9088 9094
intro 9095
mp 369 9096 821
intro 9097
intro 9098
gen 9099
gen 9100
gen 9101
gen 9102
gen 9103
gen 9104
mp 401 3539 9105
intro 9106
imp 289 89
all 9108
* 296 1
+ 9110 5
= 9111 17
imp 9112 89
all 9113
imp 9114 89
imp 9115 89
imp 313 9116
imp 9117 89
imp 9118 89
all 9119
imp 9120 89
* 176 5
spec 345 9122 821
spec 9121 17 9123
imp 321 89
all 9125
imp 9126 89
spec 9125 1 821
= 9111 213
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
imp 313 9133
imp 9134 89
imp 9135 321
* 159 213
s 9137
= 7 9138
imp 9139 89
all 9140
imp 9141 89
* 9138 1
+ 9143 5
= 9144 410
imp 9145 89
all 9146
imp 9147 89
imp 9148 89
imp 9142 9149
imp 9150 89
* 1 9138
+ 9152 5
= 410 9153
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
imp 9142 9158
imp 9159 89
imp 9151 9160
all 9161
= 282 402
imp 9163 89
all 9164
imp 9165 89
imp 9166 89
imp 271 9167
imp 9168 89
= 402 273
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
imp 271 9174
imp 9175 89
imp 9169 9176
all 9177
all 9178
spec 350 112 821
spec 9179 17 9180
spec 9162 5 9181
spec 9136 1 9182
mp 289 9183 821
mp 280 9128 9184
intro 9185
mp 9127 821 9186
intro 9187
gen 9188
mp 9109 9124 9189
intro 9190
dne 9191
gen 9192
gen 9193
gen 9194
mp 357 9107 9195
intro 9196
mp 271 821 821
intro 9198
intro 9199
mp 288 821 9200
intro 9201
dne 9202
mp 271 821 9203
mp 286 821 821
intro 9205
intro 9206
mp 288 821 9207
intro 9208
dne 9209
spec 304 1 821
= 213 1
* 296 5
+ 9213 17
= 9214 42
= 9110 301
spec 66 267 821
spec 9216 1 9217
refl 282
law 9219
subst 9215 281 272 9218 9220
= 1 9214
subst 9222 282 127 821 9220
subst 9212 282 273 9221 9223
mp 274 9211 9224
intro 9225
mp 306 821 9226
intro 9227
gen 9228
mp 285 9210 9229
intro 9230
dne 9231
mp 277 9204 9232
intro 9233
intro 9234
gen 9235
gen 9236
gen 9237
gen 9238
mp 351 9197 9239
intro 9240
= 252 159
imp 9242 89
all 9243
imp 9244 89
imp 9245 89
imp 251 9246
imp 9247 89
imp 9248 89
all 9249
imp 9250 89
imp 344 9251
all 9252
= 7 159
imp 9254 89
all 9255
imp 9256 89
* 159 1
+ 9258 5
= 9259 0
imp 9260 89
all 9261
imp 9262 89
imp 9263 89
imp 9257 9264
imp 9265 89
imp 9266 89
all 9267
imp 9268 89
ind 344
+ 58 0
= 9271 0
imp 9272 89
all 9273
imp 9274 89
imp 9275 89
imp 333 9276
imp 9277 89
spec 9267 0 821
spec 333 1 821
mp 333 821 9280
* 176 0
+ 9282 0
= 9283 0
spec 9273 0 821
* 6 0
+ 9286 0
= 9287 1
mul0 176
law 9289
add0 9282
law 9291
subst 9288 9282 0 9290 9292
mp 9284 9285 9293
intro 9294
mp 9275 9281 9295
intro 9296
mp 9278 9279 9297
intro 9298
mp 9269 9270 9299
= 7 211
imp 9301 89
all 9302
imp 9303 89
+ 222 5
= 9305 234
imp 9306 89
all 9307
imp 9308 89
imp 9309 89
imp 9304 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
mp 338 821 821
intro 9316
intro 9317
mp 340 821 9318
intro 9319
dne 9320
= 7 214
imp 9322 89
all 9323
imp 9324 89
* 214 1
+ 9326 5
= 9327 211
imp 9328 89
all 9329
imp 9330 89
imp 9331 89
imp 9325 9332
imp 9333 89
imp 9334 89
all 9335
imp 9336 89
= 6 234
imp 9338 89
s 159
+ 9340 1
= 9341 211
imp 9342 89
all 9343
imp 9344 89
+ 222 159
= 9346 234
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
imp 9345 9351
imp 9352 89
spec 9335 6 821
= 160 211
imp 9355 89
all 9356
imp 9357 89
= 465 5
imp 9359 89
all 9360
imp 9361 89
= 159 1
imp 9363 89
s 234
+ 9365 1
= 9366 5
imp 9367 89
all 9368
imp 9369 89
imp 9364 9370
imp 9362 9371
spec 198 6 821
spec 9372 234 9373
mp 9358 9374 821
mp 9339 9375 821
mp 9345 821 9376
+ 239 6
= 9378 159
spec 9348 1 821
+ 219 159
= 9381 1
s 252
+ 219 17
s 9384
= 9385 176
refl 9383
law 9387
subst 9386 252 17 821 9388
addS 239 5
law 9390
subst 9382 9383 159 9389 9391
mp 9379 9380 9392
intro 9393
mp 9350 9377 9394
intro 9395
mp 9353 9354 9396
intro 9397
mp 9337 821 9398
intro 9399
= 329 211
imp 9401 89
all 9402
imp 9403 89
+ 222 0
= 9405 234
imp 9406 89
all 9407
imp 9408 89
imp 9409 89
imp 9404 9410
imp 9411 89
spec 9335 0 821
spec 333 112 821
mp 9404 821 9414
* 234 176
+ 9416 0
= 9417 159
spec 9407 176 821
* 211 6
+ 9420 0
= 9421 1
+ 239 234
+ 219 211
= 9424 1
+ 64 1
+ 64 159
= 9426 9427
= 1 211
= 1 159
refl 6
law 9431
subst 9430 6 234 821 9432
refl 234
law 9434
subst 9429 234 6 9433 9435
+ 58 6
refl 9437
law 9438
subst 9428 6 234 9436 9439
subst 9425 9378 159 9392 9440
mulS 234 1
law 9442
add0 9416
law 9444
subst 9422 9416 9423 9443 9445
subst 9422 9423 159 9441 9446
mp 9418 9419 9447
intro 9448
mp 9409 9415 9449
intro 9450
mp 9412 9413 9451
intro 9452
mp 9337 821 9453
intro 9454
mp 9339 9400 9455
intro 9456
dne 9457
mp 9337 821 9458
intro 9459
gen 9460
mp 337 9321 9461
intro 9462
dne 9463
intro 9464
mp 251 821 821
intro 9466
intro 9467
mp 340 821 9468
intro 9469
dne 9470
mp 251 9465 9471
mp 9315 821 9472
intro 9473
gen 9474
mp 343 821 9475
intro 9476
dne 9477
intro 9478
gen 9479
mp 9253 9300 9480
gen 9481
mp 346 9241 9482
intro 9483
imp 97 333
spec 166 0 821
spec 9485 1 9486
spec 97 1 821
mp 97 9487 9488
gen 9489
mp 334 9484 9490
intro 9491
+ 9110 17
= 9493 213
imp 9494 89
all 9495
imp 9496 89
imp 9497 89
imp 300 9498
imp 9499 89
= 465 557
imp 9501 89
all 9502
imp 9503 89
* 557 1
+ 9505 112
= 9506 410
imp 9507 89
all 9508
imp 9509 89
imp 9510 89
imp 9504 9511
imp 9512 89
+ 9505 5
= 9514 410
imp 9515 89
all 9516
imp 9517 89
imp 9518 89
imp 561 9519
imp 9520 89
imp 9521 1222
imp 9513 9522
* 214 410
s 9524
= 160 9525
imp 9526 89
all 9527
imp 9528 89
* 9525 1
+ 9530 17
= 9531 402
imp 9532 89
all 9533
imp 9534 89
imp 9535 89
imp 9529 9536
imp 9537 89
= 7 9525
imp 9539 89
all 9540
imp 9541 89
+ 9530 5
= 9543 402
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
imp 9542 9548
imp 9549 89
imp 9550 104
imp 9538 9551
all 9552
= 240 405
imp 9554 89
all 9555
imp 9556 89
imp 9557 89
imp 238 9558
imp 9559 89
= 252 405
imp 9561 89
all 9562
imp 9563 89
imp 9564 89
imp 251 9565
imp 9566 89
imp 9567 104
imp 9560 9568
all 9569
all 9570
spec 264 127 821
spec 9571 266 9572
spec 9553 5 9573
spec 9523 1 9574
imp 570 9521
* 159 410
s 9577
= 7 9578
imp 9579 89
all 9580
imp 9581 89
* 1 9578
+ 9583 5
= 402 9584
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
imp 9582 9589
imp 9590 89
* 9578 1
+ 9592 5
= 9593 402
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
imp 9582 9598
imp 9599 89
imp 9591 9600
all 9601
= 405 273
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
imp 271 9607
imp 9608 89
= 282 405
imp 9610 89
all 9611
imp 9612 89
imp 9613 89
imp 271 9614
imp 9615 89
imp 9609 9616
all 9617
all 9618
spec 293 127 821
spec 9619 112 9620
spec 9602 17 9621
spec 9576 5 9622
mp 309 9623 821
mp 9500 9575 9624
spec 9576 1 9622
mp 321 9626 821
mp 9135 9625 9627
intro 9628
intro 9629
gen 9630
gen 9631
gen 9632
gen 9633
gen 9634
mp 328 9492 9635
intro 9636
mp 279 821 9200
intro 9638
dne 9639
mp 271 821 9640
mp 277 821 821
intro 9642
intro 9643
mp 279 821 9644
intro 9645
dne 9646
spec 9495 1 821
= 9214 1
= 1 213
refl 127
law 9651
subst 9650 127 273 821 9652
subst 9649 273 127 9653 9221
mp 283 9648 9654
intro 9655
mp 9497 821 9656
intro 9657
gen 9658
mp 276 9647 9659
intro 9660
dne 9661
mp 286 9641 9662
intro 9663
intro 9664
gen 9665
gen 9666
gen 9667
gen 9668
mp 294 9637 9669
intro 9670
imp 224 89
all 9672
= 112 17
= 220 9384
+ 1 127
+ 1 112
= 9676 9677
= 127 112
imp 9678 9679
+ 1 213
= 9681 13
= 213 5
imp 9682 9683
all 9684
spec 46 112 821
spec 9685 17 9686
spec 9680 219 9687
* 214 17
+ 9689 127
= 9690 1
= 410 1
+ 9326 112
+ 9689 112
= 9693 9694
= 8 112
imp 9696 89
all 9697
imp 9698 89
imp 9699 1222
imp 121 9700
spec 202 5 821
spec 9701 1 9702
= 465 214
imp 9704 89
all 9705
imp 9706 89
= 212 411
imp 9708 89
all 9709
imp 9710 89
* 214 5
+ 9712 112
= 9713 410
+ 9326 127
= 9715 410
imp 9716 187
imp 9714 9717
imp 9711 9718
= 430 403
imp 9720 89
all 9721
imp 9722 89
* 411 5
+ 9724 127
= 9725 402
* 411 1
+ 9727 213
= 9728 402
imp 9729 187
imp 9726 9730
imp 9723 9731
all 9732
= 412 578
imp 9734 89
all 9735
imp 9736 89
* 403 5
+ 9738 213
= 9739 405
* 403 1
+ 9741 17
= 9742 405
imp 9743 187
imp 9740 9744
imp 9737 9745
all 9746
all 9747
= 212 1787
imp 9749 89
all 9750
imp 9751 89
* 578 5
+ 9753 112
= 9754 448
* 578 1
+ 9756 17
= 9757 448
imp 9758 187
imp 9755 9759
imp 9752 9760
all 9761
all 9762
all 9763
= 220 455
= 223 455
imp 9766 187
imp 9765 9767
imp 218 9768
all 9769
all 9770
all 9771
all 9772
spec 232 213 821
spec 9773 127 9774
spec 9764 17 9775
spec 9748 112 9776
spec 9733 1 9777
spec 9719 5 9778
mp 9707 9779 821
mp 224 9780 821
mp 221 9781 821
mp 108 9703 9782
= 430 411
imp 9784 89
all 9785
imp 9786 89
= 9690 410
= 9693 410
imp 9789 9699
imp 9788 9790
imp 9787 9791
= 412 403
imp 9793 89
all 9794
imp 9795 89
+ 9724 213
= 9797 402
+ 9727 127
= 9799 402
imp 9800 187
imp 9798 9801
imp 9796 9802
all 9803
+ 9738 410
= 9805 405
imp 9806 9744
imp 582 9807
all 9808
all 9809
spec 9764 112 9775
spec 9810 17 9811
spec 9804 5 9812
spec 9792 1 9813
mp 218 9814 821
mp 221 9815 821
mp 224 9816 821
mp 187 9783 9817
subst 833 5 1 9818 835
subst 845 1 5 9819 847
refl 9384
law 9821
subst 9695 5 1 9820 9822
= 1 9713
refl 223
law 9825
subst 9824 223 213 821 9826
subst 9692 223 9384 9823 9827
subst 9691 213 9384 9828 821
mp 9675 9688 9829
mp 9674 821 9830
intro 9831
gen 9832
mp 9673 821 9833
intro 9834
dne 9835
mp 37 821 9836
intro 9837
gen 9838
mp 243 821 9839
intro 9840
dne 9841
intro 9842
mp 256 821 821
intro 9844
intro 9845
mp 258 821 9846
intro 9847
dne 9848
mp 256 9843 9849
intro 9850
mp 258 821 9468
intro 9852
dne 9853
mp 251 9851 9854
intro 9855
mp 259 9856 821
intro 9857
mp 244 821 821
intro 9859
intro 9860
mp 246 821 9861
intro 9862
dne 9863
mp 244 9858 9864
intro 9865
mp 238 821 821
intro 9867
intro 9868
mp 246 821 9869
intro 9870
dne 9871
mp 238 9866 9872
intro 9873
mp 247 9874 821
intro 9875
intro 9876
gen 9877
gen 9878
gen 9879
gen 9880
mp 265 9671 9881
intro 9882
s 9690
+ 9884 1
= 9885 9690
imp 9886 89
all 9887
imp 9888 89
spec 172 220 821
+ 9713 1
= 9891 9690
imp 9892 89
all 9893
imp 9894 89
= 9885 9713
imp 9896 89
all 9897
imp 9898 89
* 411 112
+ 9900 213
s 9901
+ 9902 1
* 411 17
+ 9904 127
= 9903 9905
imp 9906 89
all 9907
imp 9908 89
+ 9905 1
= 9910 5
imp 9911 89
all 9912
imp 9913 89
= 9903 5
imp 9915 89
all 9916
imp 9917 89
imp 9914 9918
imp 9909 9919
* 403 127
+ 9921 410
s 9922
+ 9923 1
= 9924 17
imp 9925 89
all 9926
imp 9927 89
= 9924 5
imp 9929 89
all 9930
imp 9931 89
imp 108 9932
imp 9928 9933
all 9934
s 220
spec 125 9936 821
spec 9935 223 9937
spec 9920 220 9938
+ 9689 214
+ 9940 1
= 9941 9713
imp 9942 89
all 9943
imp 9944 89
= 9885 9940
imp 9946 89
all 9947
imp 9948 89
+ 9900 411
= 9903 9950
imp 9951 89
all 9952
imp 9953 89
+ 9950 1
= 9955 5
imp 9956 89
all 9957
imp 9958 89
imp 9959 9918
imp 9954 9960
spec 9935 9424 9937
spec 9961 223 9962
+ 9689 211
+ 9964 1
= 9965 9940
imp 9966 89
all 9967
imp 9968 89
= 9885 9964
imp 9970 89
all 9971
imp 9972 89
+ 9900 214
= 9903 9974
imp 9975 89
all 9976
imp 9977 89
+ 9974 1
= 9979 5
imp 9980 89
all 9981
imp 9982 89
imp 9983 9918
imp 9978 9984
+ 219 234
spec 9935 9986 9937
spec 9985 9424 9987
= 9936 9986
= 9884 1
imp 9990 9918
spec 110 9936 821
spec 9991 9986 9992
= 1 9964
addS 219 112
law 9995
refl 9986
law 9997
subst 9994 9986 9936 9996 9998
mp 9989 9993 9999
mp 9973 9988 10000
+ 9689 1
= 10002 9689
imp 10003 89
all 10004
imp 10005 89
+ 9900 1
= 10007 9900
imp 10008 89
all 10009
imp 10010 89
= 430 5
imp 10012 89
all 10013
imp 10014 89
+ 9900 5
= 9979 10016
imp 10017 89
all 10018
imp 10019 89
imp 10015 10020
imp 10011 10021
+ 9921 1
= 10023 9921
imp 10024 89
all 10025
imp 10026 89
+ 9921 17
+ 10028 1
+ 9921 5
= 10029 10030
imp 10031 89
all 10032
imp 10033 89
imp 108 10034
imp 10027 10035
all 10036
* 578 213
+ 10038 1
= 10039 112
imp 10040 89
all 10041
imp 10042 89
+ 10038 17
+ 10044 1
= 10045 135
imp 10046 89
all 10047
imp 10048 89
imp 108 10049
imp 10043 10050
all 10051
all 10052
spec 144 219 821
spec 10053 219 10054
spec 10037 234 10055
spec 10022 211 10056
spec 92 219 821
mp 10006 10057 10058
mp 218 10059 821
mp 9969 10001 10060
mp 9949 9963 10061
+ 9712 1
= 10063 9713
imp 10064 89
all 10065
imp 10066 89
= 9941 9712
imp 10068 89
all 10069
imp 10070 89
= 9955 9904
imp 10072 89
all 10073
imp 10074 89
+ 9904 1
= 10076 5
imp 10077 89
all 10078
imp 10079 89
imp 10080 9959
imp 10075 10081
+ 9921 403
+ 10083 1
= 10084 17
imp 10085 89
all 10086
imp 10087 89
= 10084 5
imp 10089 89
all 10090
imp 10091 89
imp 108 10092
imp 10088 10093
all 10094
spec 125 9424 821
spec 10095 222 10096
spec 10082 223 10097
* 214 159
+ 10099 1
= 10100 9712
imp 10101 89
all 10102
imp 10103 89
= 9941 10099
imp 10105 89
all 10106
imp 10107 89
* 411 234
= 9955 10109
imp 10110 89
all 10111
imp 10112 89
+ 10109 1
= 10114 5
imp 10115 89
all 10116
imp 10117 89
imp 10118 9959
imp 10113 10119
spec 10095 9420 10096
spec 10120 222 10121
= 9424 9420
= 9940 1
imp 10124 9959
spec 110 9424 821
spec 10125 9420 10126
= 1 10099
mulS 211 5
law 10129
refl 9420
law 10131
subst 10128 9420 9424 10130 10132
mp 10123 10127 10133
mp 10108 10122 10134
= 430 214
imp 10136 89
all 10137
imp 10138 89
= 412 411
imp 10140 89
all 10141
imp 10142 89
= 10114 9724
imp 10144 89
all 10145
imp 10146 89
imp 9362 10147
imp 10143 10148
* 403 17
+ 10150 1
= 10151 9738
imp 10152 89
all 10153
imp 10154 89
imp 108 10155
imp 1941 10156
all 10157
= 1942 112
imp 10159 89
all 10160
imp 10161 89
* 578 17
+ 10163 1
= 10164 148
imp 10165 89
all 10166
imp 10167 89
imp 108 10168
imp 10162 10169
all 10170
all 10171
spec 157 211 821
spec 10172 211 10173
spec 10158 6 10174
spec 10149 1 10175
spec 92 211 821
mp 10139 10176 10177
mp 195 10178 821
mp 10104 10135 10179
mp 10071 10098 10180
= 223 223
spec 10065 17 821
mp 10182 10183 9826
intro 10184
mp 10067 10181 10185
mp 9945 10062 10186
mp 9899 9939 10187
= 223 220
= 9713 1
imp 10190 9914
spec 110 223 821
spec 10191 220 10192
= 1 9690
refl 220
law 10195
subst 10194 220 213 821 10196
subst 10190 213 220 10197 821
mp 10189 10193 10198
mp 9895 10188 10199
mp 9889 9890 10200
intro 10201
imp 187 89
spec 209 1 821
spec 208 5 10204
mp 10203 10205 821
mp 195 10202 10206
intro 10207
dne 10208
intro 10209
intro 10210
intro 10211
gen 10212
gen 10213
gen 10214
gen 10215
gen 10216
gen 10217
mp 233 9883 10218
intro 10219
imp 845 89
spec 198 1 821
spec 197 5 10222
imp 121 89
imp 10224 9699
spec 189 5 821
spec 10225 1 10226
mp 183 10227 821
mp 187 10223 10228
imp 1222 121
spec 110 5 821
spec 10230 1 10231
subst 845 1 5 821 847
mp 104 10232 10233
mp 108 821 10234
intro 10235
mp 10221 10229 10236
intro 10237
gen 10238
gen 10239
mp 210 10220 10240
intro 10241
= 160 17
imp 10243 89
all 10244
imp 10245 89
spec 172 5 821
= 465 17
imp 10248 89
all 10249
imp 10250 89
imp 108 9362
imp 10251 10252
= 212 17
imp 10254 89
all 10255
imp 10256 89
= 212 5
imp 10258 89
all 10259
imp 10260 89
imp 108 10261
imp 10257 10262
all 10263
spec 125 6 821
spec 10264 1 10265
spec 10253 5 10266
imp 1222 89
imp 10268 9362
imp 121 10269
spec 198 5 821
spec 10270 1 10271
mp 108 10272 821
mp 191 10273 821
mp 195 10267 10274
mp 187 10275 821
mp 10246 10247 10276
intro 10277
dne 10278
intro 10279
intro 10280
gen 10281
gen 10282
mp 203 10242 10283
intro 10284
spec 181 1 821
mp 175 10286 821
= 212 112
imp 10288 89
all 10289
imp 10290 89
spec 10289 1 821
+ 211 5
= 10293 1
= 1 133
refl 135
law 10296
subst 10295 135 17 821 10297
subst 820 17 135 10298 823
= 10293 128
subst 833 5 176 821 835
+ 51 9677
+ 112 176
+ 127 6
= 1 10304
= 10304 1
+ 112 329
+ 127 882
= 10308 1
+ 51 113
+ 127 5
+ 51 10311
= 10312 329
= 128 9676
spec 15 112 821
spec 10314 1 10315
refl 10310
law 10317
subst 10313 113 9677 10316 10318
+ 127 329
+ 51 128
= 10320 10321
+ 213 8
+ 213 1
+ 5 10324
= 10323 10325
all 10326
spec 34 112 821
spec 10327 51 10328
spec 10322 1 10329
subst 10309 10310 10302 10319 10330
= 10304 128
= 6 1
+ 1 51
spec 15 1 821
spec 14 51 10335
+ 5 51
= 1 10337
= 10337 1
s 8646
+ 5 0
s 10341
= 10342 176
add0 1
law 10344
refl 10340
law 10346
subst 10343 8646 1 10345 10347
addS 1 0
law 10349
subst 10339 10340 176 10348 10350
refl 10334
law 10352
subst 10338 10334 176 10351 10353
subst 10333 10334 329 10336 10354
refl 10303
law 10356
subst 10332 176 329 10355 10357
subst 10306 10307 10302 10331 10358
subst 10305 10303 10302 10359 10357
+ 51 112
+ 10361 1
+ 51 127
+ 10363 5
= 10364 1
+ 10363 1
= 10366 10321
spec 921 112 922
spec 10367 1 10368
subst 10365 10310 10302 10319 10369
= 10293 13
= 211 1
+ 112 51
spec 10314 51 10315
+ 127 51
= 1 10375
= 10375 1
+ 112 0
s 10378
+ 127 0
s 10380
= 10381 176
add0 112
law 10383
refl 10379
law 10385
subst 10382 10378 112 10384 10386
addS 112 0
law 10388
subst 10377 10379 234 10387 10389
refl 10373
law 10391
subst 10376 10373 234 10390 10392
subst 10372 10373 10361 10374 10393
refl 465
law 10395
subst 10371 234 10361 10394 10396
subst 10294 10362 10302 10370 10397
subst 10294 10302 10303 10360 10398
subst 10300 176 5 10301 10399
subst 10294 135 17 10299 10400
mp 10248 10292 10401
intro 10402
mp 10291 821 10403
intro 10404
gen 10405
mp 179 10287 10406
intro 10407
dne 10408
mp 10251 821 10409
intro 10410
= 112 113
subst 845 1 0 821 847
= 1 10378
+ 17 0
add0 17
law 10416
refl 10415
law 10418
subst 10414 10415 17 10417 10419
subst 10412 0 1 10413 10420
subst 1351 25 5 821 10421
mp 37 821 10422
intro 10423
dne 10424
mp 10251 821 10425
intro 10426
mp 175 10411 10427
intro 10428
dne 10429
mp 10251 821 10430
intro 10431
gen 10432
mp 107 821 10433
intro 10434
dne 10435
intro 10436
intro 10437
gen 10438
gen 10439
mp 199 10285 10440
intro 10441
imp 195 89
= 8 159
imp 10444 89
all 10445
imp 10446 89
imp 10443 10447
all 10448
imp 189 10449
all 10450
imp 97 89
= 8 0
imp 10453 89
all 10454
imp 10455 89
imp 10452 10456
all 10457
ind 189
mp 97 821 9488
intro 10460
dne 10461
intro 10462
gen 10463
mp 10458 10459 10464
= 25 234
imp 10466 89
all 10467
imp 10468 89
= 8 211
imp 10470 89
all 10471
imp 10472 89
spec 166 1 821
spec 165 17 10474
= 128 5
imp 10476 89
all 10477
imp 10478 89
imp 10479 89
= 8 127
imp 10481 89
all 10482
imp 10483 89
imp 10480 10484
spec 10485 1 821
= 212 6
imp 10487 89
all 10488
imp 10489 89
imp 10479 10490
spec 166 17 821
spec 10491 1 10492
mp 121 10493 821
subst 10261 176 5 10301 10494
mp 10251 821 10495
intro 10496
mp 10224 10486 10497
mp 9699 10475 10498
subst 10473 176 5 10301 10499
mp 10469 821 10500
intro 10501
gen 10502
mp 179 10287 10503
intro 10504
dne 10505
mp 10447 821 10506
intro 10507
= 8 234
imp 10509 89
all 10510
imp 10511 89
spec 97 6 821
subst 10512 0 1 10413 10513
mp 10447 821 10514
intro 10515
mp 175 10508 10516
intro 10517
dne 10518
intro 10519
gen 10520
intro 10521
gen 10522
mp 10451 10465 10523
mp 190 10442 10524
intro 10525
= 176 0
imp 10527 89
= 6 176
imp 10529 89
all 10530
imp 10531 89
imp 10528 10532
imp 181 10533
all 10534
= 0 0
imp 10536 89
= 0 176
imp 10538 89
all 10539
imp 10540 89
imp 10537 10541
ind 181
refl 0
law 10544
mp 10536 821 10545
intro 10546
dne 10547
intro 10548
mp 10542 10543 10549
= 176 176
spec 10530 1 821
refl 176
law 10553
mp 10551 10552 10554
intro 10555
intro 10556
intro 10557
gen 10558
mp 10535 10550 10559
mp 182 10526 10560
intro 10561
nz 1
law 10563
+ 5 176
= 10565 10341
+ 1 6
= 10567 8646
= 6 0
imp 10568 10569
+ 1 159
= 10571 13
= 159 5
imp 10572 10573
all 10574
spec 46 176 821
spec 10575 0 10576
spec 10570 5 10577
+ 17 6
= 10579 1
+ 159 5
= 10581 1
= 1 10415
add0 5
law 10584
refl 10341
law 10586
subst 10583 10341 5 10585 10587
subst 10582 5 10341 10588 821
+ 51 13
= 1 10581
+ 51 17
+ 10592 5
= 10593 1
+ 51 18
= 10595 329
= 25 42
spec 15 5 821
spec 10597 1 10598
refl 919
law 10600
subst 10596 8 13 10599 10601
+ 10592 1
+ 51 25
= 10603 10604
spec 921 5 922
spec 10605 1 10606
subst 10594 919 10590 10602 10607
= 10581 13
spec 10597 51 10598
+ 17 51
= 1 10611
= 10611 1
s 10415
= 10614 176
refl 10342
law 10616
subst 10615 10341 5 10585 10617
addS 5 0
law 10619
subst 10613 10342 6 10618 10620
refl 10337
law 10622
subst 10612 10337 6 10621 10623
subst 9363 10337 882 10610 10624
refl 7
law 10626
subst 10609 6 882 10625 10627
subst 10582 918 10590 10608 10628
subst 10591 7 10590 10629 10627
+ 5 329
+ 17 882
= 10632 1
+ 17 329
= 10634 10604
+ 112 8
+ 5 113
= 10636 10637
all 10638
spec 34 5 821
spec 10639 51 10640
spec 10635 1 10641
subst 10633 919 10590 10602 10642
= 10579 25
refl 10565
law 10645
subst 10644 176 329 10355 10646
subst 10580 10631 10590 10643 10647
subst 10580 10590 7 10630 10648
subst 10580 7 10341 10589 10649
mp 10566 10578 10650
mp 10527 10564 10651
mp 89 821 10652
intro 10653
gen 10654
mp 170 821 10655
intro 10656
dne 10657
intro 10658
gen 10659
mp 173 10562 10660
intro 10661
= 465 159
imp 10663 89
all 10664
imp 10665 89
spec 10664 1 821
+ 234 5
= 10668 176
= 1 135
refl 25
law 10671
subst 10670 25 5 821 10672
subst 833 5 25 10673 835
= 10668 1
+ 51 42
s 25
s 135
= 1 10678
= 10678 1
+ 42 51
+ 5 112
+ 10682 51
= 10683 1
+ 1 10592
= 10631 919
spec 34 1 821
spec 33 51 10687
spec 10686 17 10688
+ 1 10611
+ 5 10373
= 10691 8
= 113 9677
spec 15 17 821
spec 10693 51 10694
refl 10690
law 10696
subst 10692 10611 10592 10695 10697
+ 10682 1
= 10699 10637
spec 23 1 821
spec 22 17 10701
spec 10700 51 10702
subst 10684 10690 10685 10698 10703
subst 10684 10685 10676 10689 10704
s 42
= 1 10683
+ 42 0
s 10708
+ 10682 0
s 10710
= 10711 176
add0 42
law 10713
refl 10709
law 10715
subst 10712 10708 42 10714 10716
addS 42 0
law 10718
subst 10684 10709 10706 10717 10719
refl 10681
law 10721
subst 10707 10681 10706 10720 10722
= 10678 176
spec 10693 1 10694
refl 10677
law 10726
subst 10724 25 42 10725 10727
subst 10680 10706 10681 10723 10728
subst 10680 10681 10676 10705 10729
subst 10679 10677 10676 10730 10727
+ 10361 5
= 10732 1
+ 51 135
= 10734 329
refl 10604
law 10736
subst 10735 25 42 10725 10737
= 10362 10310
spec 921 17 922
spec 10739 1 10740
subst 10733 10604 10676 10738 10741
= 10668 13
= 234 1
= 1 10373
= 10373 1
= 10379 176
refl 10614
law 10748
subst 10747 10415 17 10417 10749
addS 17 0
law 10751
subst 10746 10614 159 10750 10752
refl 10611
law 10754
subst 10745 10611 159 10753 10755
subst 10744 10611 10592 10695 10756
refl 160
law 10758
subst 10743 159 10592 10757 10759
subst 10675 10603 10676 10742 10760
subst 10675 10676 10677 10731 10761
subst 10669 25 5 10674 10762
mp 161 10667 10763
intro 10764
mp 10666 821 10765
intro 10766
gen 10767
mp 107 821 10768
intro 10769
dne 10770
intro 10771
gen 10772
gen 10773
mp 167 10662 10774
intro 10775
* 213 112
+ 10777 1
= 10778 146
imp 10779 89
all 10780
imp 10781 89
* 410 127
+ 10783 1
= 10784 10777
imp 10785 89
all 10786
imp 10787 89
* 5 112
* 127 1
+ 10789 10790
+ 10777 10791
= 10792 146
spec 10786 10791 821
* 17 127
+ 10795 64
+ 10783 10796
* 1 112
= 10797 10798
+ 213 5
+ 410 17
= 1 10801
refl 10800
law 10803
subst 10802 10800 127 821 10804
subst 9650 127 10800 10805 9652
* 10801 5
+ 10795 10807
+ 10783 10808
* 10801 1
= 10809 10810
= 1 10311
refl 113
law 10813
subst 10812 113 17 821 10814
subst 820 17 113 10815 823
= 10809 1
* 112 213
+ 10789 10818
+ 4143 10819
+ 64 10820
* 10800 113
* 10801 10311
= 1 10823
= 10823 1
+ 5 213
* 10826 9677
+ 17 410
+ 5 127
* 10828 10829
= 10830 1
+ 64 10789
+ 4143 10818
+ 10832 10833
* 5 17
+ 10835 10795
* 5 410
* 127 410
+ 10837 10838
+ 10836 10839
= 10840 1
+ 10789 10833
+ 64 10842
+ 10795 10839
+ 10835 10844
+ 10835 1
= 10845 10846
+ 10837 1
+ 10795 10848
+ 10795 1
+ 10837 10850
= 10849 10851
+ 10818 8
+ 10818 1
+ 5 10854
= 10853 10855
all 10856
spec 34 10789 821
spec 10857 4143 10858
spec 10852 10818 10859
refl 10843
law 10861
subst 10847 10842 10820 10860 10862
+ 10836 1
+ 10835 10850
= 10864 10865
* 17 112
+ 10867 5
+ 10868 1
+ 10867 8
= 10869 10870
all 10871
spec 23 64 821
spec 10872 10789 10873
spec 10866 10833 10874
subst 10841 10843 10821 10863 10875
* 5 9677
* 213 9677
+ 10877 10878
* 17 10829
* 410 10829
+ 10880 10881
= 10882 1
+ 10832 10878
+ 10836 10881
= 10885 10864
= 10881 1
+ 3815 10777
+ 3823 10783
= 10889 1
+ 4143 10777
+ 10837 10783
= 10892 10848
spec 3835 112 3836
refl 10891
law 10895
subst 10893 10777 10818 10894 10896
+ 1 10783
= 10889 10898
spec 3835 1 3836
refl 10888
law 10901
subst 10899 3815 4143 10900 10902
subst 10890 10891 10833 10897 10903
* 410 8
+ 3823 3820
= 10905 10906
spec 8969 1 8970
spec 10907 112 10908
subst 10887 10888 10833 10904 10909
refl 10884
law 10911
subst 10886 10878 10833 10910 10912
+ 1 10881
= 10882 10914
= 10880 1
+ 59 10789
+ 69 10795
+ 1 10795
= 10918 10919
* 1 17
= 70 10921
spec 66 5 821
spec 10922 1 10923
refl 10917
law 10925
subst 10920 59 64 10924 10926
* 112 8
* 112 1
+ 148 10929
= 10928 10930
all 10931
spec 74 5 821
spec 10932 1 10933
spec 72 112 10934
subst 10916 10917 10832 10927 10935
refl 10879
law 10937
subst 10915 10877 10832 10936 10938
subst 10883 10884 10834 10913 10939
* 10828 1
+ 70 3820
= 10941 10942
* 135 1
+ 10929 59
= 10944 10945
all 10946
spec 80 5 821
spec 10947 213 10948
spec 10943 9677 10949
subst 10831 10879 10834 10940 10950
subst 10831 10834 10821 10876 10951
* 10826 113
* 10828 10311
= 10954 10941
refl 10953
law 10956
subst 10955 113 9677 10316 10957
* 1 10311
= 10823 10959
+ 1 410
= 8961 10961
spec 15 213 821
spec 10962 5 10963
refl 10822
law 10965
subst 10960 10800 10826 10964 10966
subst 10825 10953 10827 10958 10967
subst 10825 10827 10821 10952 10968
subst 10824 10822 10821 10969 10966
+ 4143 10789
+ 64 10971
+ 10818 10972
+ 10837 10795
+ 10835 10974
+ 10838 10975
= 10976 1
+ 10818 10971
+ 64 10978
+ 10838 10974
+ 10835 10980
= 10981 10846
= 10980 1
+ 10818 10789
+ 4143 10984
+ 10838 10795
+ 10837 10986
= 10987 10848
+ 10838 1
+ 1 10838
= 10989 10990
spec 15 10818 821
spec 10991 10789 10992
refl 10985
law 10994
subst 10988 10984 10819 10993 10995
+ 10838 10848
+ 10837 10989
= 10997 10998
* 213 402
+ 11000 8
+ 11000 1
+ 5 11002
= 11001 11003
all 11004
spec 34 10818 821
spec 11005 4143 11006
spec 10999 10789 11007
subst 10983 10985 10820 10996 11008
refl 10979
law 11010
subst 10982 10978 10820 11009 11011
+ 10838 10846
+ 10835 10989
= 11013 11014
spec 11005 64 11006
spec 11015 10971 11016
subst 10977 10979 10821 11012 11017
* 10800 1
+ 10789 11019
+ 10818 11020
+ 10838 10808
= 11022 10989
= 10808 1
+ 64 4143
+ 10789 11025
+ 10835 10837
+ 10795 11027
= 11028 1
+ 10789 4143
+ 64 11030
+ 10795 10837
+ 10835 11032
= 11033 10846
= 10850 10919
spec 15 10789 821
spec 11035 4143 11036
refl 11031
law 11038
subst 11034 11030 10971 11037 11039
+ 10795 10846
= 11041 10865
spec 10857 64 10858
spec 11042 4143 11043
subst 11029 11031 10972 11040 11044
= 10808 10850
= 10807 1
* 10826 1
* 10828 5
= 11049 1
+ 59 3815
+ 69 3823
= 11052 1
+ 64 3815
+ 10835 3823
= 11055 10846
refl 11054
law 11057
subst 11056 3815 4143 10900 11058
+ 1 3823
= 11052 11060
refl 11051
law 11062
subst 11061 59 64 10924 11063
subst 11053 11054 11025 11059 11064
spec 10943 1 10949
subst 11050 11051 11025 11065 11066
= 10807 64
refl 11019
law 11069
subst 11068 10800 10826 10964 11070
subst 11047 11048 11025 11067 11071
refl 11020
law 11073
subst 11046 11019 11025 11072 11074
subst 11024 11026 10972 11045 11075
refl 11021
law 11077
subst 11023 11020 10972 11076 11078
+ 1 10808
= 10809 11080
+ 10777 11020
refl 11082
law 11083
subst 11081 10777 10818 10894 11084
subst 10817 11021 10973 11079 11085
subst 10817 10973 10821 11018 11086
subst 10817 10821 10822 10970 11087
subst 10811 113 17 10816 11088
subst 10799 10800 127 10806 11089
mp 10793 10794 11090
intro 11091
mp 10788 821 11092
intro 11093
gen 11094
mp 116 821 11095
intro 11096
dne 11097
mp 10782 821 11098
intro 11099
gen 11100
mp 131 821 11101
intro 11102
dne 11103
intro 11104
intro 11105
gen 11106
gen 11107
gen 11108
gen 11109
mp 158 10776 11110
intro 11111
+ 213 112
+ 11113 1
= 11114 133
imp 11115 89
all 11116
imp 11117 89
+ 410 127
+ 11119 1
= 11120 11113
imp 11121 89
all 11122
imp 11123 89
+ 11113 8
= 11125 133
spec 11122 8 821
+ 11119 18
= 11128 9677
+ 10801 1
= 11128 11130
= 11128 1
+ 112 213
+ 5 11133
+ 1 11134
+ 10800 113
+ 10801 10311
= 1 11137
= 11137 1
+ 10826 9677
+ 10828 10829
= 11141 1
+ 1 11133
+ 5 11143
spec 10639 1 10640
spec 32 11133 11145
+ 213 9677
+ 5 11147
+ 410 10829
+ 17 11149
= 11150 25
= 11149 1
+ 1 11113
+ 5 11119
= 11154 8
spec 10962 112 10963
refl 11153
law 11157
subst 11155 11113 11133 11156 11158
+ 410 8
+ 5 8961
= 11160 11161
+ 402 8
+ 402 1
+ 5 11164
= 11163 11165
all 11166
spec 34 213 821
spec 11167 1 11168
spec 11162 112 11169
subst 11152 11153 11143 11159 11170
refl 11148
law 11172
subst 11151 11147 11143 11171 11173
+ 10828 1
+ 17 8961
= 11175 11176
+ 135 1
= 11178 10636
all 11179
spec 23 5 821
spec 11180 213 11181
spec 11177 9677 11182
subst 11142 11148 11144 11174 11183
subst 11142 11144 11135 11146 11184
+ 10826 113
+ 10828 10311
= 11187 11175
refl 11186
law 11189
subst 11188 113 9677 10316 11190
+ 1 10311
= 11137 11192
refl 11136
law 11194
subst 11193 10800 10826 10964 11195
subst 11139 11186 11140 11191 11196
subst 11139 11140 11135 11185 11197
subst 11138 11136 11135 11198 11195
+ 11133 13
+ 127 410
+ 5 17
+ 11201 11202
= 11203 1
+ 1 10826
+ 112 11205
+ 5 10828
+ 127 11207
= 11208 1
+ 112 10826
+ 1 11210
+ 127 10828
+ 5 11212
= 11213 8
+ 127 25
+ 17 128
= 11215 11216
spec 10327 5 10328
spec 11217 213 11218
refl 11211
law 11220
subst 11214 11210 11134 11219 11221
+ 127 8
+ 5 128
= 11223 11224
spec 10327 1 10328
spec 11225 10826 11226
subst 11209 11211 11135 11222 11227
+ 213 13
+ 112 11229
+ 410 11202
+ 127 11231
= 11232 128
= 11231 1
+ 1 10800
+ 5 10801
= 11236 8
refl 11235
law 11238
subst 11237 10800 10826 10964 11239
spec 11162 5 11169
subst 11234 11235 11205 11240 11241
refl 11230
law 11243
subst 11233 11229 11205 11242 11244
+ 11201 1
+ 127 8961
= 11246 11247
+ 10800 1
= 11249 10323
all 11250
spec 23 112 821
spec 11251 213 11252
spec 11248 13 11253
subst 11204 11230 11206 11245 11254
subst 11204 11206 11135 11228 11255
+ 11133 8
+ 11201 18
= 11258 11246
refl 11257
law 11260
subst 11259 8 13 10599 11261
+ 1 18
= 11128 11263
refl 11125
law 11265
subst 11264 11113 11133 11156 11266
subst 11132 11257 11200 11262 11267
subst 11132 11200 11135 11256 11268
subst 11132 11135 11136 11199 11269
subst 11131 113 17 10816 11270
subst 11129 10800 127 10806 11271
mp 11126 11127 11272
intro 11273
mp 11124 821 11274
intro 11275
gen 11276
mp 116 821 11277
intro 11278
dne 11279
mp 11118 821 11280
intro 11281
gen 11282
mp 131 821 11283
intro 11284
dne 11285
intro 11286
intro 11287
gen 11288
gen 11289
gen 11290
gen 11291
mp 145 11112 11292
intro 11293
= 128 17
imp 11295 89
all 11296
imp 11297 89
= 10324 112
imp 11299 89
all 11300
imp 11301 89
= 11223 17
spec 11300 8 821
+ 213 18
= 11305 1
= 11305 13
= 1 127
+ 213 17
= 1 11309
refl 10311
law 11311
subst 11310 10311 112 821 11312
refl 112
law 11314
subst 11308 112 10311 11313 11315
+ 1 10829
+ 10311 1
+ 11309 5
= 1 11319
= 11319 1
+ 10829 1
+ 17 213
+ 11323 5
= 11324 1
+ 5 9676
spec 32 127 11145
+ 17 10800
= 11328 25
= 10324 9681
spec 15 127 821
spec 11330 1 11331
refl 11224
law 11333
subst 11329 128 9676 11332 11334
+ 11323 1
+ 17 10324
= 11336 11337
spec 11180 127 11181
spec 11338 1 11339
subst 11325 11224 11326 11335 11340
subst 11325 11326 11317 11327 11341
= 11319 13
spec 11330 5 11331
refl 11318
law 11345
subst 11343 10311 10829 11344 11346
subst 11321 11322 11317 11342 11347
subst 11320 11318 11317 11348 11346
+ 127 13
+ 213 11202
= 11351 1
+ 5 11309
= 11353 8
refl 11192
law 11355
subst 11354 10311 10829 11344 11356
all 11162
spec 34 127 821
spec 11358 1 11359
spec 10326 5 11360
subst 11352 11192 11317 11357 11361
= 11305 10324
refl 11223
law 11364
subst 11363 8 13 10599 11365
subst 11306 11350 11317 11362 11366
subst 11306 11317 11318 11349 11367
subst 11307 10311 112 11316 11368
subst 11306 113 17 10816 11369
mp 11303 11304 11370
intro 11371
mp 11302 821 11372
intro 11373
gen 11374
mp 116 821 11375
intro 11376
dne 11377
mp 11298 821 11378
intro 11379
gen 11380
mp 116 821 11381
intro 11382
dne 11383
intro 11384
intro 11385
gen 11386
gen 11387
gen 11388
mp 126 11294 11389
intro 11390
= 10341 1
spec 106 0 821
= 10415 1
subst 11394 5 1 821 10585
mp 11392 11393 11395
intro 11396
intro 11397
gen 11398
gen 11399
mp 111 11391 11400
intro 11401
= 10334 176
spec 100 51 821
= 1 6
subst 11405 176 329 10355 10554
subst 10339 329 176 11406 10336
mp 11403 11404 11407
intro 11408
gen 11409
mp 103 11402 11410
intro 11411
spec 95 1 821
spec 3 1 821
mp 3 11413 11414
intro 11415
gen 11416
mp 98 11412 11417
intro 11418
= 8646 1
spec 90 0 821
mp 11420 11421 10345
intro 11422
gen 11423
mp 93 11419 11424
intro 11425
* 69 176
* 5 176
* 17 11428
= 11427 11429
imp 84 11430
all 11431
* 59 0
* 1 0
* 5 11434
= 11433 11435
ind 84
* 69 0
= 11438 1
= 0 1
* 5 0
* 17 0
= 11442 70
= 1 11441
mul0 1
law 11445
refl 11434
law 11447
subst 11444 11434 0 11446 11448
refl 11441
law 11450
subst 11443 0 11434 11449 11451
= 1 11442
mul0 5
law 11454
subst 11453 11441 0 11455 11451
subst 11440 11441 11435 11452 11456
mul0 59
law 11458
subst 11439 0 11435 11457 11459
mp 11436 11437 11460
* 1622 6
= 11462 1
+ 82 69
* 1622 5
+ 11465 1622
= 11466 1
+ 83 69
* 112 69
+ 11469 1622
= 11470 1
+ 59 5
* 17 11472
+ 69 17
* 112 11474
= 11475 10929
* 17 6
= 1 11477
mulS 5 1
law 11479
refl 11428
law 11481
subst 11478 11428 11472 11480 11482
refl 11473
law 11484
subst 11476 11472 11428 11483 11485
= 1 11475
+ 69 1
* 112 11488
+ 11469 10929
= 11489 11490
* 127 8
* 127 5
+ 11493 10790
= 11492 11494
all 11495
spec 74 17 821
spec 11496 59 11497
spec 11491 5 11498
subst 11487 11473 11468 11499 11485
subst 11471 11473 11429 11486 11500
+ 1 1622
= 11466 11502
refl 11464
law 11504
subst 11503 82 83 821 11505
subst 11467 11468 11429 11501 11506
mulS 69 1
law 11508
subst 11463 11464 11429 11507 11509
intro 11510
gen 11511
mp 11432 11461 11512
gen 11513
gen 11514
mp 87 11426 11515
intro 11516
+ 112 17
* 11518 5
= 11519 1
* 1 18
* 5 11518
= 11522 1
+ 10921 64
+ 10789 10835
= 11525 1
+ 70 64
+ 148 10835
+ 148 1
= 11528 11529
spec 66 1 821
spec 65 5 11531
refl 11527
law 11533
subst 11530 64 59 11532 11534
+ 1 10835
= 11525 11536
spec 65 17 11531
refl 11524
law 11539
subst 11537 10921 70 11538 11540
subst 11526 11527 77 11535 11541
* 5 113
+ 10789 59
= 11543 11544
spec 74 1 821
spec 73 17 11546
spec 11545 5 11547
subst 11523 11524 77 11542 11548
* 11518 1
* 1 11518
= 11550 11551
spec 66 18 821
spec 11552 1 11553
subst 11520 11521 77 11549 11554
gen 11555
gen 11556
gen 11557
mp 81 11517 11558
intro 11559
* 17 10565
* 17 176
+ 69 11562
= 11561 11563
imp 72 11564
all 11565
* 5 8646
+ 59 11441
= 11567 11568
ind 72
* 17 10341
= 11571 1
= 69 1
+ 59 0
+ 69 0
= 11575 11488
refl 11574
law 11577
subst 11576 0 11441 11456 11578
= 1 11575
add0 59
law 11581
subst 11580 11574 59 11582 11578
subst 11573 11574 11568 11579 11583
= 11571 70
refl 11567
law 11586
subst 11585 8646 1 10345 11587
subst 11572 59 11568 11584 11588
mp 11569 11570 11589
* 112 10579
= 11591 1
* 17 9
s 18
* 112 11594
= 11595 1
+ 68 17
* 112 18
+ 11598 112
= 11599 1
+ 71 17
+ 1622 148
+ 11602 112
= 11603 1
+ 70 17
+ 69 11605
+ 148 112
+ 1622 11607
+ 1622 1
= 11608 11609
* 112 6
= 1 11611
mulS 17 1
law 11613
refl 11562
law 11615
subst 11612 11562 11605 11614 11616
refl 11606
law 11618
subst 11610 11605 11562 11617 11619
+ 11602 1
+ 1622 11529
= 11621 11622
+ 1645 5
+ 11624 1
+ 1645 8
= 11625 11626
all 11627
spec 23 69 821
spec 11628 70 11629
spec 11623 17 11630
subst 11604 11606 11563 11620 11631
= 11599 9677
refl 11597
law 11634
subst 11633 68 71 821 11635
subst 11600 11601 11563 11632 11636
mulS 17 8
law 11638
subst 11596 11597 11563 11637 11639
= 11591 10929
addS 5 1
law 11642
refl 11561
law 11644
subst 11641 10565 9 11643 11645
subst 11592 11593 11563 11640 11646
intro 11647
gen 11648
mp 11566 11590 11649
gen 11650
gen 11651
mp 75 11560 11652
intro 11653
= 11428 9122
imp 65 11655
all 11656
= 11434 48
ind 65
= 11441 1
* 0 5
= 1 11661
spec 49 1 821
refl 48
law 11664
subst 11662 48 0 11663 11665
subst 11660 0 48 11666 11446
mp 11658 11659 11667
= 11477 1
= 11474 1
+ 64 5
* 6 17
= 1 11672
spec 62 1 821
spec 61 5 11674
refl 9122
law 11676
subst 11673 9122 11671 11675 11677
= 11474 42
refl 11472
law 11680
subst 11679 59 64 821 11681
subst 11670 11671 9122 11678 11682
subst 11669 11472 9122 11683 11480
intro 11684
gen 11685
mp 11657 11668 11686
gen 11687
mp 67 11654 11688
intro 11689
* 6 176
+ 11428 176
= 11691 11692
imp 61 11693
all 11694
+ 11434 0
= 9282 11696
ind 61
= 9286 1
+ 11441 0
= 1 11700
add0 11434
law 11702
refl 11696
law 11704
subst 11701 11696 11434 11703 11705
subst 11440 11434 11696 11706 11449
subst 11699 0 11696 11707 9290
mp 11697 11698 11708
* 159 6
= 11710 1
* 159 5
+ 11712 159
= 11713 1
+ 60 6
+ 69 5
+ 11716 159
= 11717 1
+ 60 5
s 11719
+ 11716 17
s 11721
= 11722 1
+ 11472 1
s 11724
+ 11474 5
s 11726
= 11727 1
+ 11472 176
+ 11474 6
= 11730 10567
refl 11729
law 11732
subst 11731 11472 11428 11483 11733
= 1 11730
addS 11472 1
law 11736
subst 11735 11729 11725 11737 11733
subst 11728 11729 11692 11734 11738
= 11722 176
+ 11716 1
+ 11488 5
= 11741 11742
+ 1622 5
+ 11744 1
+ 11609 5
= 11745 11746
all 11747
spec 29 59 821
spec 11748 1 11749
spec 11743 5 11750
refl 11720
law 11752
subst 11740 11719 11724 11751 11753
subst 11723 11725 11692 11739 11754
addS 60 5
law 11756
subst 11718 11720 11692 11755 11757
= 11713 10571
subst 11759 58 60 821 9439
subst 11714 11715 11692 11758 11760
mulS 6 1
law 11762
subst 11711 9437 11692 11761 11763
intro 11764
gen 11765
mp 11695 11709 11766
gen 11767
mp 63 11690 11768
intro 11769
* 51 176
= 11771 176
imp 56 11772
all 11773
* 51 0
= 11775 0
ind 56
mul0 51
law 11778
mp 11776 11777 11779
* 51 6
= 11781 1
+ 55 51
+ 987 51
= 11784 1
+ 55 0
s 11786
+ 987 0
s 11788
= 11789 1
s 55
s 987
= 11792 176
refl 11791
law 11794
subst 11793 55 1 821 11795
= 11789 176
add0 55
law 11798
refl 11787
law 11800
subst 11797 11786 55 11799 11801
subst 11790 11791 176 11796 11802
addS 55 0
law 11804
subst 11785 11787 176 11803 11805
mulS 51 1
law 11807
subst 11782 11783 176 11806 11808
intro 11809
gen 11810
mp 11774 11780 11811
mp 57 11770 11812
intro 11813
* 5 51
= 11815 1
+ 11434 1
+ 11441 5
= 11818 1
= 11818 13
refl 11817
law 11821
subst 11820 11434 0 11446 11822
subst 11819 2 1 11414 11823
mulS 1 0
law 11825
subst 11816 11817 1 11824 11826
gen 11827
mp 54 11814 11828
intro 11829
* 0 176
= 11831 0
imp 49 11832
all 11833
* 0 0
= 11835 0
ind 49
mul0 0
law 11838
mp 11836 11837 11839
* 0 6
= 11841 1
+ 48 0
+ 11661 0
= 11844 1
add0 48
law 11846
subst 11845 48 0 821 11847
mulS 0 1
law 11849
subst 11842 11843 0 11848 11850
intro 11851
gen 11852
mp 11834 11840 11853
mp 50 11830 11854
intro 11855
= 113 25
imp 11857 9674
= 128 8
= 127 5
imp 11859 11860
all 11861
spec 40 17 821
spec 11862 5 11863
spec 11858 1 11864
= 135 1
= 10682 1
spec 14 5 10335
subst 11867 13 8 11868 821
subst 11866 42 8 11869 10725
mp 36 11865 11870
intro 11871
gen 11872
gen 11873
gen 11874
mp 47 11856 11875
intro 11876
+ 17 176
= 11878 10565
imp 11879 37
imp 38 11880
all 11881
= 10341 8646
imp 11883 104
ind 38
subst 11394 8646 1 10345 821
subst 1222 10341 1 11886 10588
intro 11887
mp 11884 11885 11888
= 10677 9
inj 25 8
law 11891
+ 112 6
= 11893 1
subst 11894 10565 9 11643 821
= 1 11893
addS 17 1
law 11897
refl 11878
law 11899
subst 11896 11878 10677 11898 11900
subst 10680 11878 9 11895 11901
mp 11890 11892 11902
mp 36 821 11903
intro 11904
intro 11905
gen 11906
mp 11882 11889 11907
gen 11908
gen 11909
mp 41 11877 11910
intro 11911
+ 112 18
= 11913 1
+ 11518 5
= 11915 1
+ 11202 1
+ 17 112
+ 11918 1
+ 17 113
= 11919 11920
spec 11180 17 11181
spec 11921 1 11922
= 11915 13
spec 10693 5 10694
refl 19
law 11926
subst 11924 18 11202 11925 11927
subst 11916 11917 31 11923 11928
= 1 11915
+ 11518 1
+ 112 25
= 11931 11932
= 11318 11223
all 11934
spec 23 17 821
spec 11935 5 11936
spec 11933 1 11937
subst 11930 19 20 11938 11927
subst 11914 19 31 11929 11939
gen 11940
gen 11941
gen 11942
mp 35 11912 11943
intro 11944
+ 17 13
+ 135 17
= 1 11947
spec 11935 1 11936
spec 11179 5 11949
refl 26
law 11951
subst 11948 26 11946 11950 11952
= 11913 113
refl 20
law 11955
subst 11954 8 13 10599 11956
subst 11914 11946 26 11953 11957
subst 11916 20 26 11958 11938
gen 11959
gen 11960
gen 11961
mp 30 11945 11962
intro 11963
+ 18 176
+ 17 10565
= 11965 11966
imp 21 11967
all 11968
+ 8 0
+ 5 8646
= 11970 11971
ind 21
+ 18 0
= 11974 1
= 18 25
= 1 10341
refl 8646
law 11978
subst 11977 8646 1 10345 11979
refl 8
law 11981
subst 11976 1 8646 11980 11982
add0 8
law 11984
subst 11975 8 11971 11983 11985
mp 11972 11973 11986
+ 11518 6
= 11988 1
s 19
s 11915
= 11991 1
s 20
s 11913
= 11994 1
+ 17 9
+ 112 11594
= 11997 113
= 1 10579
subst 11999 10565 9 11643 10646
refl 11996
law 12001
subst 11998 9 10565 12000 12002
= 1 11997
addS 17 8
law 12005
subst 12004 11996 11993 12006 12002
subst 11995 11996 11966 12003 12007
= 11991 176
refl 11990
law 12010
subst 12009 19 20 821 12011
subst 11992 11993 11966 12008 12012
addS 18 1
law 12014
subst 11989 11990 11966 12013 12015
intro 12016
gen 12017
mp 11969 11987 12018
gen 12019
gen 12020
mp 24 11964 12021
intro 12022
+ 176 5
= 10565 12024
imp 14 12025
all 12026
= 8646 2
ind 14
+ 0 5
= 1 12030
refl 2
law 12032
subst 12031 2 1 11414 12033
subst 11392 1 2 12034 10345
mp 12028 12029 12035
= 11594 1
s 13
+ 6 17
= 1 12039
spec 11 1 821
spec 10 5 12041
refl 12024
law 12043
subst 12040 12024 12038 12042 12044
= 11594 176
refl 9
law 12047
subst 12046 8 13 821 12048
subst 12037 12038 12024 12045 12049
subst 10580 9 12024 12050 11643
intro 12051
gen 12052
mp 12027 12036 12053
gen 12054
mp 16 12023 12055
intro 12056
+ 6 176
s 10565
= 12058 12059
imp 10 12060
all 12061
+ 176 0
= 12063 10340
ind 10
+ 6 0
= 12066 1
subst 10529 1 8646 11980 10554
add0 176
law 12069
subst 12067 176 10340 12068 12070
mp 12064 12065 12071
+ 159 6
= 12073 1
s 7
s 10581
= 12076 1
s 9
s 11594
= 12079 176
refl 12078
law 12081
subst 12080 9 10565 12000 12082
= 12076 176
refl 12075
law 12085
subst 12084 7 9 821 12086
subst 12077 12078 12059 12083 12087
addS 6 1
law 12089
subst 12074 12075 12059 12088 12090
intro 12091
gen 12092
mp 12062 12072 12093
gen 12094
mp 12 12057 12095
intro 12096
+ 0 176
= 12098 176
imp 3 12099
all 12100
+ 0 0
= 12102 0
ind 3
add0 0
law 12105
mp 12103 12104 12106
+ 0 6
= 12108 1
s 2
s 12030
= 12111 176
refl 12110
law 12113
subst 12112 2 1 821 12114
addS 0 1
law 12116
subst 12109 12110 176 12115 12117
intro 12118
gen 12119
mp 12101 12107 12120
mp 4 12097 12121"
run_cmd LLClosedTraceMeta.Checked.install ``target ``certificate `LLClosedTraceReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ LLClosedTraceKernel.Derives .pa [] target :=
  (LLClosedTraceKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : LLClosedTraceKernel.Env) : LLClosedTraceKernel.Holds ρ target :=
  LLClosedTraceKernel.accept_sound verified ρ
theorem paConsistent : ¬ LLClosedTraceKernel.Derives .pa [] .bot := LLClosedTraceKernel.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False) → (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n7) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n8) + n14) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n7) * n5))) → False)) → False) → (((∀ n14 : Nat, ((n4 = ((n14 * (Nat.succ ((Nat.succ n7) * n5))) + n10)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n11)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) → False)) → False) → (((∀ n14 : Nat, ((n4 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + n13)) → False)) → False) → False)) → False) → (((n11 = ((n8 * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (n9 * n9)))) → ((((n12 = ((Nat.succ (Nat.succ 0)) * (n8 * n9))) → (((n13 + (Nat.succ (Nat.succ 0))) = (n10 * n10)) → False)) → False) → False)) → False))))))))))))))) → (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ n6) * n5))) + n9)) → False)) → False) → False)) → False) → ((((n7 * n7) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (n8 * n8)))) → ((n9 = ((Nat.succ (Nat.succ 0)) * n7)) → False)) → False)))))))))))))))))) :=
  LLClosedTraceKernel.export_negative verified LLClosedTraceKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ (Nat.succ 0)))))) → (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) → (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n7) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n8) + n14) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n7) * n5)))) ∧ (∃ n14 : Nat, (n4 = ((n14 * (Nat.succ ((Nat.succ n7) * n5))) + n10)))) → (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n11)))) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n5)))) ∧ (∃ n14 : Nat, (n4 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n5))) + n13)))) → ((n11 = ((n8 * n8) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (n9 * n9)))) ∧ ((n12 = ((Nat.succ (Nat.succ 0)) * (n8 * n9))) ∧ ((n13 + (Nat.succ (Nat.succ 0))) = (n10 * n10)))))))))))))))))) → (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ n6) * n5))) + n9)))) → (((n7 * n7) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (n8 * n8)))) ∧ (n9 = ((Nat.succ (Nat.succ 0)) * n7)))))))))))))))))))) :=
  LLClosedTraceKernel.export_correct verified LLClosedTraceKernel.emptyEnv em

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
end LLClosedTraceReplay
