-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact CRTListReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace CRTListKernel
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

end CRTListKernel



namespace CRTListKernel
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

end CRTListKernel



namespace CRTListKernel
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

end CRTListKernel



namespace CRTListKernel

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

end CRTListKernel



namespace CRTListKernel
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

end CRTListKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace CRTListKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``CRTListKernel.Term.var
  | "z" => some ``CRTListKernel.Term.zero
  | "s" => some ``CRTListKernel.Term.succ
  | "+" => some ``CRTListKernel.Term.add
  | "*" => some ``CRTListKernel.Term.mul
  | "bot" => some ``CRTListKernel.Form.bot
  | "=" => some ``CRTListKernel.Form.eq
  | "in" => some ``CRTListKernel.Form.mem
  | "imp" => some ``CRTListKernel.Form.imp
  | "all" => some ``CRTListKernel.Form.allN
  | "allS" => some ``CRTListKernel.Form.allS
  | "refl" => some ``CRTListKernel.Law.refl
  | "inj" => some ``CRTListKernel.Law.injective
  | "nz" => some ``CRTListKernel.Law.nonzero
  | "add0" => some ``CRTListKernel.Law.addZero
  | "addS" => some ``CRTListKernel.Law.addSucc
  | "mul0" => some ``CRTListKernel.Law.mulZero
  | "mulS" => some ``CRTListKernel.Law.mulSucc
  | "?" => some ``CRTListKernel.Proof.hole
  | "hyp" => some ``CRTListKernel.Proof.hyp
  | "law" => some ``CRTListKernel.Proof.law
  | "intro" => some ``CRTListKernel.Proof.intro
  | "mp" => some ``CRTListKernel.Proof.app
  | "dne" => some ``CRTListKernel.Proof.dne
  | "gen" => some ``CRTListKernel.Proof.genN
  | "genS" => some ``CRTListKernel.Proof.genS
  | "spec" => some ``CRTListKernel.Proof.specN
  | "specS" => some ``CRTListKernel.Proof.specS
  | "subst" => some ``CRTListKernel.Proof.subst
  | "ind" => some ``CRTListKernel.Proof.ind
  | "comp" => some ``CRTListKernel.Proof.comp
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

end CRTListKernel.Export



namespace CRTListMeta.Direct
open CRTListKernel Lean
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
  | term (t : CRTListKernel.Term)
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

def termM : CRTListKernel.Term → M Expr
  | .var n => do aM ``CRTListKernel.Term.var #[← natM n]
  | .zero => cM ``CRTListKernel.Term.zero
  | .succ x => do aM ``CRTListKernel.Term.succ #[← termM x]
  | .add x y => do aM ``CRTListKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``CRTListKernel.Term.mul #[← termM x,← termM y]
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

end CRTListMeta.Direct

open CRTListKernel Lean
namespace CRTListMeta.Checked
open CRTListMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (CRTListKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : CRTListKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : CRTListKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end CRTListMeta.Checked

namespace CRTListMeta.Checked
open CRTListKernel Lean Direct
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
end CRTListMeta.Checked



namespace CRTListReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : CRTListKernel.Form :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n4
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
v n5
= 32 82
imp 83 10
all 84
imp 85 10
v n9
* 24 87
s 88
= 32 89
imp 90 10
all 91
imp 92 10
v n10
* 2 89
+ 95 6
= 94 96
imp 97 10
all 98
imp 99 10
imp 100 10
imp 93 101
imp 102 10
imp 103 10
all 104
imp 105 10
imp 86 106
all 107
+ 6 2
= 109 82
imp 110 10
all 111
imp 112 10
imp 49 10
all 114
imp 115 10
imp 113 116
all 117
z
s 119
s 120
+ 121 2
* 120 82
s 123
= 122 124
imp 125 10
all 126
imp 127 10
* 2 124
+ 129 120
= 26 130
imp 131 10
all 132
imp 133 10
imp 134 10
imp 128 135
imp 136 10
= 3 33
imp 138 10
all 139
imp 140 10
* 1 40
s 142
= 25 143
imp 144 10
all 145
imp 146 10
* 2 143
+ 148 14
= 87 149
imp 150 10
all 151
imp 152 10
imp 153 10
imp 147 154
imp 155 10
* 1 94
s 157
= 32 158
imp 159 10
all 160
imp 161 10
v n11
* 2 158
+ 164 6
= 163 165
imp 166 10
all 167
imp 168 10
imp 169 10
imp 162 170
imp 171 10
* 14 6
s 173
+ 174 2
s 1
* 176 40
s 177
= 175 178
imp 179 10
all 180
imp 181 10
* 2 178
+ 183 173
= 87 184
imp 185 10
all 186
imp 187 10
imp 188 10
imp 182 189
imp 190 10
imp 172 191
imp 156 192
imp 141 193
all 194
all 195
all 196
+ 5 2
= 198 0
imp 199 10
all 200
imp 201 10
= 3 40
imp 203 10
all 204
imp 205 10
* 5 163
s 207
= 25 208
imp 209 10
all 210
imp 211 10
v n12
* 2 208
+ 214 14
= 213 215
imp 216 10
all 217
imp 218 10
imp 219 10
imp 212 220
imp 221 10
* 1 163
s 223
= 32 224
imp 225 10
all 226
imp 227 10
* 2 224
+ 229 6
= 213 230
imp 231 10
all 232
imp 233 10
imp 234 10
imp 228 235
imp 236 10
* 6 2
= 238 0
imp 239 10
all 240
imp 241 10
= 238 14
imp 243 10
all 244
imp 245 10
= 2 120
imp 246 247
imp 242 248
all 249
imp 237 250
imp 222 251
imp 206 252
imp 202 253
all 254
all 255
all 256
all 257
* 5 82
s 259
= 32 260
imp 261 10
all 262
imp 263 10
* 2 260
+ 265 6
= 26 266
imp 267 10
all 268
imp 269 10
imp 270 10
imp 264 271
imp 272 10
+ 26 173
* 14 2
+ 82 275
= 274 276
imp 277 10
all 278
imp 279 10
imp 280 10
all 281
imp 282 10
imp 103 283
imp 30 284
all 285
all 286
+ 4 173
+ 0 275
= 288 289
imp 290 10
all 291
imp 292 10
imp 293 10
all 294
imp 295 10
imp 287 296
imp 296 287
imp 298 10
imp 297 299
imp 300 10
imp 273 301
imp 258 302
imp 197 303
imp 137 304
imp 118 305
imp 108 306
all 307
all 308
all 309
all 310
all 311
all 312
all 313
all 314
imp 315 10
imp 81 316
imp 317 10"
noncomputable def certificate : CRTListKernel.Proof :=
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
+ 51 1
= 246 6
imp 247 89
all 248
imp 249 89
all 250
= 246 17
imp 252 89
all 253
imp 254 89
= 246 5
imp 256 89
all 257
imp 258 89
= 246 69
imp 260 89
all 261
imp 262 89
imp 259 263
imp 255 264
all 265
all 266
* 127 1
= 268 17
imp 269 89
all 270
imp 271 89
= 268 69
imp 273 89
all 274
imp 275 89
imp 272 276
all 277
all 278
all 279
imp 188 123
all 281
all 282
= 25 69
imp 284 89
all 285
imp 286 89
imp 259 287
all 288
all 289
= 8 127
imp 291 89
all 292
imp 293 89
= 59 17
imp 295 89
all 296
imp 297 89
imp 294 298
imp 259 299
all 300
imp 136 89
imp 301 302
imp 303 89
imp 304 89
imp 259 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
s 127
= 7 313
imp 314 89
all 315
imp 316 89
* 313 1
+ 318 5
= 319 17
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
imp 326 89
all 327
imp 328 89
all 329
all 330
* 183 127
s 332
= 7 333
imp 334 89
all 335
imp 336 89
* 333 1
+ 338 5
= 339 142
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
* 1 333
+ 347 5
= 142 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 337 353
imp 354 89
imp 346 355
all 356
all 357
all 358
all 359
imp 355 89
all 361
imp 362 89
all 363
all 364
all 365
imp 259 212
all 367
* 5 5
* 5 369
s 370
= 58 371
imp 372 89
all 373
imp 374 89
imp 259 375
all 376
* 127 17
* 378 59
* 163 70
= 379 380
all 381
all 382
all 383
all 384
= 246 142
imp 386 89
all 387
imp 388 89
= 8 142
imp 390 89
all 391
imp 392 89
v n5
= 59 394
imp 395 89
all 396
imp 397 89
imp 393 398
imp 259 399
all 400
= 25 127
imp 402 89
all 403
imp 404 89
= 7 17
imp 406 89
all 407
imp 408 89
* 183 394
s 410
* 411 5
* 313 394
s 413
* 414 1
s 415
= 412 416
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 409 423
imp 405 424
imp 401 425
imp 389 426
all 427
all 428
all 429
all 430
s 70
* 5 432
+ 433 1
* 17 434
s 435
s 69
* 437 432
= 436 438
all 439
all 440
all 441
= 59 127
imp 443 89
all 444
imp 445 89
imp 219 446
imp 259 447
all 448
= 7 127
imp 450 89
all 451
imp 452 89
* 6 142
s 454
* 455 1
* 313 142
s 457
* 458 17
s 459
= 456 460
imp 461 89
all 462
imp 463 89
imp 453 464
all 465
imp 466 89
all 467
imp 468 89
imp 449 469
imp 255 470
all 471
all 472
s 318
+ 378 5
* 474 475
+ 17 476
* 1 475
+ 478 17
* 479 313
+ 480 5
= 477 481
all 482
all 483
all 484
all 485
= 184 458
imp 487 89
all 488
imp 489 89
* 1 458
+ 491 17
= 394 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
* 458 1
= 500 5
imp 501 89
all 502
imp 503 89
+ 394 5
= 505 492
imp 506 89
all 507
imp 508 89
imp 509 89
imp 490 510
imp 511 89
imp 504 512
imp 499 513
all 514
all 515
all 516
all 517
all 518
= 246 127
imp 520 89
all 521
imp 522 89
= 59 142
imp 524 89
all 525
imp 526 89
imp 294 527
imp 259 528
all 529
= 5 492
imp 531 89
all 532
imp 533 89
imp 534 89
imp 490 535
imp 536 89
= 184 394
imp 538 89
all 539
imp 540 89
v n6
* 183 542
s 543
= 7 544
imp 545 89
all 546
imp 547 89
v n7
* 1 544
+ 550 5
= 549 551
imp 552 89
all 553
imp 554 89
imp 555 89
imp 548 556
imp 557 89
= 127 551
imp 559 89
all 560
imp 561 89
imp 562 89
imp 548 563
imp 564 89
imp 558 565
imp 541 566
all 567
all 568
imp 569 89
imp 537 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 294 575
imp 530 576
imp 523 577
all 578
all 579
all 580
all 581
imp 355 393
all 583
all 584
all 585
all 586
imp 215 409
all 588
all 589
s 142
+ 591 1
s 394
= 592 593
imp 594 89
all 595
imp 596 89
* 591 5
+ 598 127
= 599 394
* 591 1
+ 601 17
= 602 394
imp 603 219
imp 600 604
imp 597 605
all 606
all 607
all 608
all 609
all 610
all 611
= 184 313
imp 613 89
all 614
imp 615 89
+ 318 17
= 617 142
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
= 319 142
imp 625 89
all 626
imp 627 89
imp 628 89
imp 317 629
imp 630 89
imp 631 119
imp 624 632
all 633
all 634
all 635
all 636
imp 355 346
all 638
all 639
all 640
all 641
= 7 458
imp 643 89
all 644
imp 645 89
+ 491 5
= 394 647
imp 648 89
all 649
imp 650 89
imp 651 89
imp 646 652
imp 653 89
imp 654 119
imp 499 655
all 656
all 657
all 658
all 659
all 660
= 143 5
imp 662 89
all 663
imp 664 89
* 183 142
s 666
= 7 667
imp 668 89
all 669
imp 670 89
* 1 667
+ 672 5
= 127 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 671 678
imp 679 89
imp 558 680
imp 541 681
all 682
all 683
imp 684 89
all 685
imp 686 89
imp 665 687
imp 301 688
imp 259 689
all 690
all 691
all 692
all 693
+ 313 1
s 598
= 695 696
imp 697 89
all 698
imp 699 89
* 1 696
+ 701 127
= 17 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 700 707
imp 708 89
= 184 542
imp 710 89
all 711
imp 712 89
* 183 549
s 714
= 7 715
imp 716 89
all 717
imp 718 89
v n8
* 1 715
+ 721 5
= 720 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 719 727
imp 728 89
imp 729 355
imp 713 730
all 731
all 732
imp 733 89
imp 709 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 89
all 740
imp 741 89
all 742
all 743
all 744
all 745
* 142 5
+ 127 747
* 142 1
+ 17 749
= 748 750
imp 751 89
all 752
imp 753 89
imp 754 89
all 755
imp 756 89
+ 17 747
+ 127 749
= 758 759
imp 760 89
all 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 757 766
all 767
all 768
all 769
imp 231 89
all 771
imp 772 89
imp 773 206
all 774
= 268 18
imp 776 89
all 777
imp 778 89
= 268 5
imp 780 89
all 781
imp 782 89
imp 779 783
imp 272 784
all 785
all 786
all 787
imp 779 272
imp 783 789
all 790
all 791
all 792
+ 17 163
+ 0 268
= 794 795
imp 796 89
all 797
imp 798 89
imp 799 89
all 800
imp 801 89
= 70 5
imp 803 89
all 804
imp 805 89
imp 802 806
all 807
all 808
+ 17 142
* 394 5
+ 810 811
+ 17 127
* 394 1
+ 813 814
= 812 815
imp 816 89
all 817
imp 818 89
imp 819 89
all 820
imp 821 89
+ 142 811
+ 127 814
= 823 824
imp 825 89
all 826
imp 827 89
imp 828 89
all 829
imp 830 89
imp 822 831
all 832
all 833
all 834
all 835
imp 831 822
all 837
all 838
all 839
all 840
imp 806 802
all 842
all 843
+ 127 17
+ 845 749
= 748 846
imp 847 89
all 848
imp 849 89
imp 850 89
all 851
imp 852 89
imp 853 783
imp 783 853
imp 855 89
imp 854 856
imp 857 89
all 858
all 859
all 860
= 749 5
imp 862 89
all 863
imp 864 89
imp 831 865
imp 865 831
imp 867 89
imp 866 868
imp 869 89
imp 120 870
all 871
all 872
all 873
all 874
* 542 5
+ 142 876
* 542 1
+ 127 878
= 877 879
imp 880 89
all 881
imp 882 89
imp 883 89
all 884
imp 885 89
= 814 5
imp 887 89
all 888
imp 889 89
= 878 5
imp 891 89
all 892
imp 893 89
imp 890 806
imp 894 895
all 896
imp 897 89
imp 865 898
imp 899 89
imp 900 89
imp 890 901
imp 902 89
+ 142 69
+ 127 70
= 904 905
imp 906 89
all 907
imp 908 89
imp 909 89
all 910
imp 911 89
imp 903 912
imp 831 913
imp 886 914
all 915
all 916
all 917
all 918
all 919
= 695 394
imp 921 89
all 922
imp 923 89
* 142 127
+ 925 17
= 926 394
imp 927 89
imp 924 928
imp 929 89
= 7 394
imp 931 89
all 932
imp 933 89
+ 747 1
= 935 394
imp 936 89
imp 934 937
imp 938 89
= 127 5
= 17 1
imp 941 89
imp 940 942
imp 943 89
imp 939 944
imp 930 945
all 946
all 947
all 948
all 949
all 950
all 951
= 17 0
= 5 0
imp 953 954
= 7 142
imp 956 89
all 957
imp 958 89
+ 378 1
= 960 142
imp 961 89
imp 959 962
imp 963 89
imp 964 89
all 965
imp 966 89
imp 523 967
imp 968 89
imp 955 969
imp 970 89
imp 953 206
+ 163 1
= 973 142
imp 974 89
imp 959 975
imp 976 89
imp 977 89
all 978
imp 979 89
imp 523 980
imp 981 89
imp 972 982
imp 983 89
imp 984 119
imp 971 985
all 986
all 987
all 988
all 989
+ 69 1
= 991 127
imp 992 89
imp 453 993
imp 994 89
imp 995 971
all 996
all 997
all 998
all 999
= 973 17
imp 1001 89
imp 959 1002
imp 1003 89
imp 1004 89
all 1005
imp 1006 89
imp 523 1007
imp 1008 89
imp 972 1009
imp 1010 89
imp 1011 803
imp 272 1012
all 1013
all 1014
all 1015
imp 298 298
imp 102 1017
all 1018
imp 1019 89
imp 92 1020
imp 1021 89
imp 1022 89
imp 102 1023
imp 1024 89
all 1025
imp 995 89
all 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 259 1032
all 1033
all 1034
= 1 127
imp 953 1036
+ 268 5
= 1038 142
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
imp 453 1043
imp 1044 89
imp 523 1045
imp 1046 89
imp 1037 1047
imp 1048 89
imp 995 1049
all 1050
all 1051
all 1052
all 1053
= 1 17
imp 954 1055
+ 70 5
= 1057 127
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
imp 409 1062
imp 1063 89
imp 255 1064
imp 1065 89
imp 1056 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
all 1071
all 1072
imp 446 298
imp 527 1074
all 1075
imp 1076 89
imp 298 1077
imp 1078 89
imp 1079 89
imp 446 1080
imp 1081 89
imp 527 298
imp 446 1083
all 1084
imp 1085 89
imp 446 1086
imp 1087 89
imp 1088 89
imp 298 1089
imp 1090 89
imp 1082 1091
all 1092
all 1093
all 1094
+ 127 811
+ 17 814
= 1096 1097
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
= 823 1097
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1104 1111
imp 831 1112
all 1113
all 1114
all 1115
all 1116
= 749 127
imp 1118 89
all 1119
imp 1120 89
imp 757 1104
imp 1121 1122
all 1123
all 1124
all 1125
all 1126
imp 398 298
imp 527 1128
all 1129
imp 1130 89
imp 527 1131
imp 1132 89
imp 1133 89
imp 446 1134
imp 1135 89
imp 446 1128
all 1137
imp 1138 89
imp 527 1139
imp 1140 89
imp 1141 89
imp 298 1142
imp 1143 89
imp 1136 1144
imp 831 1145
all 1146
all 1147
all 1148
all 1149
imp 954 206
imp 255 1029
imp 1152 89
imp 1151 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
all 1158
all 1159
imp 1049 995
imp 971 1161
imp 523 1162
all 1163
all 1164
all 1165
all 1166
imp 1049 992
imp 971 1168
all 1169
all 1170
all 1171
all 1172
+ 142 268
= 794 1174
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1068 1181
all 1182
all 1183
all 1184
= 127 0
= 5 17
imp 1186 1187
= 184 142
imp 1189 89
all 1190
imp 1191 89
+ 749 17
= 1193 127
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
imp 1192 1198
imp 1199 89
imp 389 1200
imp 1201 89
imp 1188 1202
imp 1203 89
imp 398 1083
all 1205
imp 1206 89
imp 446 1207
imp 1208 89
imp 1209 89
imp 527 1210
imp 1211 89
imp 1144 1212
imp 1204 1213
all 1214
all 1215
all 1216
all 1217
imp 1082 89
all 1219
imp 1220 89
imp 405 1221
all 1222
all 1223
all 1224
all 1221
all 1226
imp 806 783
imp 272 1228
all 1229
all 1230
all 1231
* 378 1
= 1233 163
imp 1234 89
all 1235
imp 1236 89
imp 806 1237
all 1238
all 1239
all 1240
imp 953 89
imp 1237 806
imp 1242 1243
all 1244
all 1245
all 1246
= 268 394
imp 1248 89
all 1249
imp 1250 89
= 268 142
imp 1252 89
all 1253
imp 1254 89
= 59 542
imp 1256 89
all 1257
imp 1258 89
imp 398 527
imp 1259 1260
all 1261
imp 1262 89
imp 1255 1263
imp 1264 89
imp 1265 89
imp 1251 1266
imp 1267 89
* 17 394
= 59 1269
imp 1270 89
all 1271
imp 1272 89
* 17 142
= 59 1274
imp 1275 89
all 1276
imp 1277 89
* 17 127
= 59 1279
imp 1280 89
all 1281
imp 1282 89
imp 1278 1283
imp 1273 1284
imp 1268 1285
all 1286
all 1287
all 1288
all 1289
all 1290
= 0 0
imp 1292 206
= 246 0
imp 1294 89
all 1295
imp 1296 89
= 7 0
imp 1298 89
all 1299
imp 1300 89
* 0 5
+ 1302 1
= 1303 17
imp 1304 89
imp 1301 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 1297 1310
imp 1311 89
imp 1293 1312
imp 1313 89
imp 1314 206
all 1315
all 1316
= 70 142
imp 1318 89
all 1319
imp 1320 89
= 70 127
imp 1322 89
all 1323
imp 1324 89
imp 527 446
imp 398 1326
all 1327
imp 1328 89
imp 1325 1329
imp 1330 89
imp 1331 89
imp 1321 1332
imp 1333 89
= 991 925
imp 1335 89
imp 453 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
imp 255 1341
imp 1342 89
imp 1151 1343
imp 1344 89
imp 865 806
imp 890 1346
all 1347
imp 1348 89
imp 783 1349
imp 1350 89
imp 1351 89
imp 865 1352
imp 1353 89
imp 1345 1354
imp 1334 1355
all 1356
all 1357
all 1358
all 1359
imp 119 806
all 1361
all 1362
= 1 51
imp 298 1364
imp 446 1365
all 1366
= 55 17
imp 1368 89
all 1369
imp 1370 89
= 59 51
imp 1372 89
all 1373
imp 1374 89
imp 298 1375
imp 446 1376
all 1377
imp 1378 89
imp 97 1379
imp 1380 89
imp 1381 89
imp 1371 1382
imp 1383 89
imp 1367 1384
all 1385
all 1386
= 70 69
imp 1388 89
all 1389
imp 1390 89
= 59 69
imp 1392 89
all 1393
imp 1394 89
= 1233 5
imp 1396 89
all 1397
imp 1398 89
imp 806 1399
imp 783 1400
all 1401
imp 1402 89
imp 1395 1403
imp 1404 89
imp 1405 89
imp 1391 1406
imp 1407 89
imp 1367 1408
all 1409
all 1410
+ 394 163
= 1412 1174
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
+ 394 69
+ 142 70
= 1420 1421
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
imp 1419 1429
imp 1430 89
* 378 5
+ 394 1432
+ 142 1233
= 1433 1434
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 1431 1441
imp 1441 1431
imp 1443 89
imp 1442 1444
imp 1445 89
imp 1367 1446
all 1447
all 1448
all 1449
all 1450
imp 207 123
imp 806 1452
all 1453
all 1454
= 48 5
imp 1456 89
all 1457
imp 1458 89
imp 1459 206
all 1460
imp 298 119
imp 806 1462
all 1463
all 1464
imp 1375 1364
all 1466
imp 1375 1365
all 1468
imp 89 89
imp 1469 1470
imp 1470 1469
imp 1472 89
imp 1471 1473
imp 1474 89
all 1475
imp 446 1364
imp 298 1477
all 1478
= 59 378
imp 1480 89
all 1481
imp 1482 89
imp 1483 446
imp 446 1483
imp 1485 89
imp 1484 1486
imp 1487 89
imp 1479 1488
all 1489
all 1490
all 1491
imp 527 1364
imp 298 1493
all 1494
imp 1483 298
imp 298 1483
imp 1497 89
imp 1496 1498
imp 1499 89
imp 1495 1500
all 1501
all 1502
all 1503
imp 527 1365
all 1505
imp 1367 1506
imp 272 1507
all 1508
all 1509
all 1510
imp 1367 1479
all 1512
all 1513
= 59 925
imp 1515 89
all 1516
imp 1517 89
imp 1518 1365
all 1519
imp 1367 1520
imp 1506 1521
all 1522
all 1523
all 1524
imp 558 89
all 1526
imp 1527 89
imp 409 1528
all 1529
= 394 673
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
imp 671 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
imp 219 1540
all 1541
s 51
+ 1543 1
* 51 17
s 1545
= 1544 1546
imp 1547 89
all 1548
imp 1549 89
* 1 1546
+ 1551 51
= 127 1552
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
imp 1550 1557
imp 1558 89
= 695 142
imp 1560 89
all 1561
imp 1562 89
= 184 414
imp 1564 89
all 1565
imp 1566 89
* 1 414
+ 1568 17
= 542 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 1567 1574
imp 1575 89
* 313 549
s 1577
= 7 1578
imp 1579 89
all 1580
imp 1581 89
* 1 1578
+ 1583 5
= 720 1584
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
imp 1582 1589
imp 1590 89
+ 437 1
s 313
* 1593 394
s 1594
= 1592 1595
imp 1596 89
all 1597
imp 1598 89
* 1 1595
+ 1600 69
= 542 1601
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
imp 1599 1606
imp 1607 89
imp 1591 1608
imp 1576 1609
imp 1563 1610
all 1611
all 1612
all 1613
= 592 127
imp 1615 89
all 1616
imp 1617 89
* 591 720
s 1619
= 184 1620
imp 1621 89
all 1622
imp 1623 89
v n9
* 1 1620
+ 1626 17
= 1625 1627
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
imp 1624 1632
imp 1633 89
* 313 720
s 1635
= 7 1636
imp 1637 89
all 1638
imp 1639 89
* 1 1636
+ 1641 5
= 1625 1642
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
imp 1640 1647
imp 1648 89
imp 1649 1367
imp 1634 1650
imp 924 1651
imp 1618 1652
all 1653
all 1654
all 1655
all 1656
= 143 394
imp 1658 89
all 1659
imp 1660 89
* 591 542
s 1662
= 695 1663
imp 1664 89
all 1665
imp 1666 89
* 1 1663
+ 1668 127
= 549 1669
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
imp 1667 1674
imp 1675 89
= 143 17
imp 1677 89
all 1678
imp 1679 89
* 183 720
s 1681
= 7 1682
imp 1683 89
all 1684
imp 1685 89
* 1 1682
+ 1687 5
= 1625 1688
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
imp 1686 1693
imp 1694 89
imp 1695 1506
imp 541 1696
imp 1680 1697
imp 1676 1698
imp 1661 1699
all 1700
all 1701
all 1702
all 1703
imp 1657 1704
imp 1614 1705
imp 1559 1706
imp 1542 1707
imp 1530 1708
all 1709
all 1710
all 1711
all 1712
all 1713
imp 1695 89
all 1715
imp 1716 89
imp 959 1717
all 1718
imp 393 1528
all 1720
* 51 142
s 1722
= 1544 1723
imp 1724 89
all 1725
imp 1726 89
* 1 1723
+ 1728 51
= 394 1729
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
imp 1727 1734
imp 1735 89
= 695 542
imp 1737 89
all 1738
imp 1739 89
= 184 1578
imp 1741 89
all 1742
imp 1743 89
+ 1583 17
= 720 1745
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
imp 1744 1750
imp 1751 89
* 313 1625
s 1753
= 7 1754
imp 1755 89
all 1756
imp 1757 89
v n10
* 1 1754
+ 1760 5
= 1759 1761
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
imp 1758 1766
imp 1767 89
* 1593 549
s 1769
= 1592 1770
imp 1771 89
all 1772
imp 1773 89
* 1 1770
+ 1775 69
= 720 1776
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
imp 1774 1781
imp 1782 89
imp 1768 1783
imp 1752 1784
imp 1740 1785
all 1786
all 1787
all 1788
= 695 549
imp 1790 89
all 1791
imp 1792 89
* 591 1759
s 1794
= 184 1795
imp 1796 89
all 1797
imp 1798 89
v n11
* 1 1795
+ 1801 17
= 1800 1802
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
imp 1799 1807
imp 1808 89
* 313 1759
s 1810
= 7 1811
imp 1812 89
all 1813
imp 1814 89
* 1 1811
+ 1816 5
= 1800 1817
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
imp 1815 1822
imp 1823 89
imp 1824 1367
imp 1809 1825
imp 1793 1826
imp 1618 1827
all 1828
all 1829
all 1830
all 1831
= 25 394
imp 1833 89
all 1834
imp 1835 89
* 183 1759
s 1837
= 7 1838
imp 1839 89
all 1840
imp 1841 89
* 1 1838
+ 1843 5
= 1800 1844
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
imp 1842 1849
imp 1850 89
+ 549 69
+ 542 70
= 1852 1853
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1851 1860
imp 1192 1861
all 1862
all 1863
imp 1864 1428
imp 1428 1864
imp 1866 89
imp 1865 1867
imp 1868 89
imp 558 1869
imp 1836 1870
all 1871
all 1872
imp 1832 1873
imp 1789 1874
imp 1736 1875
imp 1721 1876
imp 1719 1877
all 1878
all 1879
all 1880
all 1881
all 1882
all 1883
all 1884
* 183 1625
s 1886
= 7 1887
imp 1888 89
all 1889
imp 1890 89
* 1 1887
+ 1892 5
= 1759 1893
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
imp 1891 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 934 1903
all 1904
= 8 394
imp 1906 89
all 1907
imp 1908 89
imp 729 89
all 1910
imp 1911 89
imp 1909 1912
all 1913
* 51 394
s 1915
= 1544 1916
imp 1917 89
all 1918
imp 1919 89
* 1 1916
+ 1921 51
= 542 1922
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
imp 1920 1927
imp 1928 89
= 184 1636
imp 1930 89
all 1931
imp 1932 89
+ 1641 17
= 1625 1934
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
imp 1933 1939
imp 1940 89
* 1593 720
s 1942
= 1592 1943
imp 1944 89
all 1945
imp 1946 89
* 1 1943
+ 1948 69
= 1625 1949
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
imp 1947 1954
imp 1955 89
imp 1824 1956
imp 1941 1957
imp 1793 1958
all 1959
all 1960
all 1961
= 695 720
imp 1963 89
all 1964
imp 1965 89
* 591 1800
s 1967
= 184 1968
imp 1969 89
all 1970
imp 1971 89
v n12
* 1 1968
+ 1974 17
= 1973 1975
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
imp 1972 1980
imp 1981 89
* 313 1800
s 1983
= 7 1984
imp 1985 89
all 1986
imp 1987 89
* 1 1984
+ 1989 5
= 1973 1990
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
imp 1988 1995
imp 1996 89
imp 1997 1367
imp 1982 1998
imp 1966 1999
imp 1618 2000
all 2001
all 2002
all 2003
all 2004
* 591 394
s 2006
= 7 2007
imp 2008 89
all 2009
imp 2010 89
* 1 2007
+ 2012 5
= 542 2013
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
imp 2011 2018
imp 2019 89
+ 542 69
+ 394 70
= 2021 2022
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 1900 2029
imp 713 2030
all 2031
all 2032
imp 2033 912
imp 912 2033
imp 2035 89
imp 2034 2036
imp 2037 89
imp 2020 2038
imp 2005 2039
imp 1962 2040
imp 1929 2041
imp 1914 2042
imp 1905 2043
all 2044
all 2045
all 2046
all 2047
all 2048
all 2049
all 2050
all 2051
hyp
mp 746 2053 2053
mp 2052 2054 2053
intro 2055
intro 2056
= 143 142
imp 2058 89
all 2059
imp 2060 89
+ 394 1
= 2062 394
imp 2063 89
all 2064
imp 2065 89
* 593 542
s 2067
= 7 2068
imp 2069 89
all 2070
imp 2071 89
* 1 2068
+ 2073 5
= 549 2074
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 2072 2079
imp 2080 89
= 184 549
imp 2082 89
all 2083
imp 2084 89
imp 2085 1861
all 2086
all 2087
imp 2088 1428
imp 1428 2088
imp 2090 89
imp 2089 2091
imp 2092 89
imp 2081 2093
imp 2066 2094
= 25 542
imp 2096 89
all 2097
imp 2098 89
* 183 1800
s 2100
= 7 2101
imp 2102 89
all 2103
imp 2104 89
* 1 2101
+ 2106 5
= 1973 2107
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
imp 2105 2112
imp 2113 89
+ 720 69
+ 549 70
= 2115 2116
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2114 2123
imp 1192 2124
all 2125
all 2126
imp 2127 2029
imp 2029 2127
imp 2129 89
imp 2128 2130
imp 2131 89
imp 729 2132
imp 2099 2133
all 2134
= 7 542
imp 2136 89
all 2137
imp 2138 89
imp 1851 89
all 2140
imp 2141 89
imp 2139 2142
all 2143
= 8 542
imp 2145 89
all 2146
imp 2147 89
imp 2148 1717
all 2149
* 51 542
s 2151
= 1544 2152
imp 2153 89
all 2154
imp 2155 89
* 1 2152
+ 2157 51
= 549 2158
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
imp 2156 2163
imp 2164 89
= 184 1754
imp 2166 89
all 2167
imp 2168 89
+ 1760 17
= 1759 2170
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
imp 2169 2175
imp 2176 89
* 1593 1625
s 2178
= 1592 2179
imp 2180 89
all 2181
imp 2182 89
* 1 2179
+ 2184 69
= 1759 2185
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 2183 2190
imp 2191 89
imp 1997 2192
imp 2177 2193
imp 1966 2194
all 2195
all 2196
all 2197
= 695 1625
imp 2199 89
all 2200
imp 2201 89
* 591 1973
s 2203
= 184 2204
imp 2205 89
all 2206
imp 2207 89
v n13
* 1 2204
+ 2210 17
= 2209 2211
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
imp 2208 2216
imp 2217 89
* 313 1973
s 2219
= 7 2220
imp 2221 89
all 2222
imp 2223 89
* 1 2220
+ 2225 5
= 2209 2226
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
imp 2224 2231
imp 2232 89
imp 2233 1367
imp 2218 2234
imp 2202 2235
imp 1618 2236
all 2237
all 2238
all 2239
all 2240
= 25 549
imp 2242 89
all 2243
imp 2244 89
* 183 1973
s 2246
= 7 2247
imp 2248 89
all 2249
imp 2250 89
* 1 2247
+ 2252 5
= 2209 2253
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
imp 2251 2258
imp 2259 89
+ 1625 69
= 2261 1853
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 2260 2268
imp 1192 2269
all 2270
all 2271
= 1852 1421
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2272 2279
imp 2279 2272
imp 2281 89
imp 2280 2282
imp 2283 89
imp 1695 2284
imp 2245 2285
all 2286
all 2287
imp 2241 2288
imp 2198 2289
imp 2165 2290
imp 2150 2291
imp 2144 2292
= 7 549
imp 2294 89
all 2295
imp 2296 89
imp 2114 89
all 2298
imp 2299 89
imp 2297 2300
all 2301
= 8 549
imp 2303 89
all 2304
imp 2305 89
imp 2306 1903
all 2307
* 51 549
s 2309
= 1544 2310
imp 2311 89
all 2312
imp 2313 89
* 1 2310
+ 2315 51
= 720 2316
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
imp 2314 2321
imp 2322 89
= 184 1811
imp 2324 89
all 2325
imp 2326 89
+ 1816 17
= 1800 2328
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
imp 2327 2333
imp 2334 89
* 1593 1759
s 2336
= 1592 2337
imp 2338 89
all 2339
imp 2340 89
* 1 2337
+ 2342 69
= 1800 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 2341 2348
imp 2349 89
imp 2233 2350
imp 2335 2351
imp 2202 2352
all 2353
all 2354
all 2355
= 695 1759
imp 2357 89
all 2358
imp 2359 89
* 591 2209
s 2361
= 184 2362
imp 2363 89
all 2364
imp 2365 89
v n14
* 1 2362
+ 2368 17
= 2367 2369
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
imp 2366 2374
imp 2375 89
* 313 2209
s 2377
= 7 2378
imp 2379 89
all 2380
imp 2381 89
* 1 2378
+ 2383 5
= 2367 2384
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
imp 2382 2389
imp 2390 89
imp 2391 1367
imp 2376 2392
imp 2360 2393
imp 1618 2394
all 2395
all 2396
all 2397
all 2398
= 25 720
imp 2400 89
all 2401
imp 2402 89
* 183 2209
s 2404
= 7 2405
imp 2406 89
all 2407
imp 2408 89
* 1 2405
+ 2410 5
= 2367 2411
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
imp 2409 2416
imp 2417 89
imp 2418 1860
imp 1192 2419
all 2420
all 2421
imp 2422 1428
imp 1428 2422
imp 2424 89
imp 2423 2425
imp 2426 89
imp 1900 2427
imp 2403 2428
all 2429
all 2430
imp 2399 2431
imp 2356 2432
imp 2323 2433
imp 2308 2434
imp 2302 2435
all 2436
imp 2260 89
all 2438
imp 2439 89
imp 959 2440
all 2441
imp 393 2142
all 2443
* 51 720
s 2445
= 1544 2446
imp 2447 89
all 2448
imp 2449 89
* 1 2446
+ 2451 51
= 1625 2452
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
imp 2450 2457
imp 2458 89
= 184 1984
imp 2460 89
all 2461
imp 2462 89
+ 1989 17
= 1973 2464
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
imp 2463 2469
imp 2470 89
* 1593 1800
s 2472
= 1592 2473
imp 2474 89
all 2475
imp 2476 89
* 1 2473
+ 2478 69
= 1973 2479
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
imp 2477 2484
imp 2485 89
imp 2391 2486
imp 2471 2487
imp 1740 2488
all 2489
all 2490
all 2491
* 591 2367
s 2493
= 184 2494
imp 2495 89
all 2496
imp 2497 89
v n15
* 1 2494
+ 2500 17
= 2499 2501
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
imp 2498 2506
imp 2507 89
* 313 2367
s 2509
= 7 2510
imp 2511 89
all 2512
imp 2513 89
* 1 2510
+ 2515 5
= 2499 2516
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
imp 2514 2521
imp 2522 89
imp 2523 1367
imp 2508 2524
imp 1793 2525
imp 1618 2526
all 2527
all 2528
all 2529
all 2530
* 183 2367
s 2532
= 7 2533
imp 2534 89
all 2535
imp 2536 89
* 1 2533
+ 2538 5
= 2499 2539
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
imp 2537 2544
imp 2545 89
imp 2546 1860
imp 1192 2547
all 2548
all 2549
imp 2550 1428
imp 1428 2550
imp 2552 89
imp 2551 2553
imp 2554 89
imp 1851 2555
imp 1836 2556
all 2557
all 2558
imp 2531 2559
imp 2492 2560
imp 2459 2561
imp 2444 2562
imp 2442 2563
all 2564
all 2565
imp 2418 89
all 2567
imp 2568 89
imp 959 2569
all 2570
= 1973 551
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
imp 548 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 393 2581
all 2582
= 1759 1729
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
imp 1727 2588
imp 2589 89
= 2209 1745
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
imp 1744 2595
imp 2596 89
= 2209 1776
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
imp 1774 2602
imp 2603 89
imp 2523 2604
imp 2597 2605
imp 1740 2606
all 2607
all 2608
all 2609
* 591 2499
s 2611
= 184 2612
imp 2613 89
all 2614
imp 2615 89
v n16
* 1 2612
+ 2618 17
= 2617 2619
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
imp 2616 2624
imp 2625 89
* 313 2499
s 2627
= 7 2628
imp 2629 89
all 2630
imp 2631 89
* 1 2628
+ 2633 5
= 2617 2634
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
imp 2632 2639
imp 2640 89
imp 2641 1367
imp 2626 2642
imp 1793 2643
imp 1618 2644
all 2645
all 2646
all 2647
all 2648
* 183 2499
s 2650
= 7 2651
imp 2652 89
all 2653
imp 2654 89
* 1 2651
+ 2656 5
= 2617 2657
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
imp 2655 2662
imp 2663 89
imp 2664 1860
imp 1192 2665
all 2666
all 2667
imp 2668 1428
imp 1428 2668
imp 2670 89
imp 2669 2671
imp 2672 89
imp 2578 2673
imp 1836 2674
all 2675
all 2676
imp 2649 2677
imp 2610 2678
imp 2590 2679
imp 2583 2680
imp 2571 2681
all 2682
all 2683
all 2684
imp 2546 89
all 2686
imp 2687 89
imp 959 2688
all 2689
imp 2641 1783
imp 1752 2691
imp 1740 2692
all 2693
all 2694
all 2695
* 591 2617
s 2697
= 184 2698
imp 2699 89
all 2700
imp 2701 89
v n17
* 1 2698
+ 2704 17
= 2703 2705
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 2702 2710
imp 2711 89
* 313 2617
s 2713
= 7 2714
imp 2715 89
all 2716
imp 2717 89
* 1 2714
+ 2719 5
= 2703 2720
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
imp 2718 2725
imp 2726 89
imp 2727 1367
imp 2712 2728
imp 1793 2729
imp 1618 2730
all 2731
all 2732
all 2733
all 2734
* 183 2617
s 2736
= 7 2737
imp 2738 89
all 2739
imp 2740 89
* 1 2737
+ 2742 5
= 2703 2743
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
imp 2741 2748
imp 2749 89
imp 2750 1860
imp 1192 2751
all 2752
all 2753
imp 2754 1428
imp 1428 2754
imp 2756 89
imp 2755 2757
imp 2758 89
imp 558 2759
imp 1836 2760
all 2761
all 2762
imp 2735 2763
imp 2696 2764
imp 1736 2765
imp 1721 2766
imp 2690 2767
all 2768
all 2769
all 2770
all 2771
= 2617 1688
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
imp 1686 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 959 2782
all 2783
= 2703 1761
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 1758 2789
imp 2790 89
imp 2791 1783
imp 1752 2792
imp 1740 2793
all 2794
all 2795
all 2796
v n18
= 2798 1802
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
imp 1799 2803
imp 2804 89
= 2798 1817
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 1815 2810
imp 2811 89
imp 2812 1367
imp 2805 2813
imp 1793 2814
imp 1618 2815
all 2816
all 2817
all 2818
all 2819
= 2798 1844
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
imp 1842 2825
imp 2826 89
imp 2827 1860
imp 1192 2828
all 2829
all 2830
imp 2831 1428
imp 1428 2831
imp 2833 89
imp 2832 2834
imp 2835 89
imp 558 2836
imp 1836 2837
all 2838
all 2839
imp 2820 2840
imp 2797 2841
imp 1736 2842
imp 1721 2843
imp 2784 2844
all 2845
all 2846
all 2847
all 2848
all 2849
spec 1884 549 2053
spec 2850 542 2851
spec 2772 394 2852
spec 2685 142 2853
spec 2566 127 2854
spec 2437 17 2855
spec 2293 5 2856
mp 1905 2857 2053
mp 1914 2858 2053
mp 1929 2859 2053
mp 1962 2860 2053
mp 2005 2861 2053
spec 2135 127 2862
spec 2095 1 2863
spec 107 127 2053
mp 2061 2864 2865
mp 2020 2866 2053
intro 2867
intro 2868
intro 2869
intro 2870
intro 2871
intro 2872
gen 2873
gen 2874
gen 2875
gen 2876
gen 2877
gen 2878
gen 2879
gen 2880
mp 2052 2057 2881
intro 2882
s 183
* 2884 542
s 2885
= 7 2886
imp 2887 89
all 2888
imp 2889 89
* 1 2886
+ 2891 5
= 549 2892
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
imp 2890 2897
imp 2898 89
= 184 591
imp 2900 89
all 2901
imp 2902 89
imp 2903 1861
all 2904
all 2905
imp 2906 1428
imp 1428 2906
imp 2908 89
imp 2907 2909
imp 2910 89
imp 2899 2911
imp 541 2912
all 2913
imp 1872 2914
all 2915
= 2 142
imp 2917 89
all 2918
imp 2919 89
= 7 1916
imp 2921 89
all 2922
imp 2923 89
+ 1921 5
= 542 2925
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
imp 2924 2930
imp 2931 89
= 184 0
imp 2933 89
all 2934
imp 2935 89
imp 2936 2030
all 2937
all 2938
imp 2939 912
imp 912 2939
imp 2941 89
imp 2940 2942
imp 2943 89
imp 2932 2944
imp 2920 2945
all 2946
ind 1872
= 1 5
= 184 2152
imp 2950 89
all 2951
imp 2952 89
+ 2157 17
= 549 2954
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
imp 2953 2959
imp 2960 89
= 7 2152
imp 2962 89
all 2963
imp 2964 89
+ 2157 5
= 549 2966
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
imp 2965 2971
imp 2972 89
imp 2973 119
imp 2961 2974
= 184 2310
imp 2976 89
all 2977
imp 2978 89
+ 2315 17
= 720 2980
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
imp 2979 2985
imp 2986 89
= 7 2310
imp 2988 89
all 2989
imp 2990 89
+ 2315 5
= 720 2992
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
imp 2991 2997
imp 2998 89
imp 2999 119
imp 2987 3000
all 3001
imp 1649 119
imp 1941 3003
all 3004
all 3005
= 1759 492
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
imp 490 3011
imp 3012 89
= 1759 647
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
imp 646 3018
imp 3019 89
imp 3020 119
imp 3013 3021
all 3022
all 3023
all 3024
spec 660 394 2053
spec 3025 142 3026
spec 3006 0 3027
spec 3002 1 3028
spec 2975 51 3029
mp 2932 3030 2053
mp 1929 3031 2053
refl 1
law 3033
subst 2949 1 51 3032 3034
+ 127 1545
+ 17 55
= 3036 3037
imp 3038 89
all 3039
imp 3040 89
* 51 5
+ 142 3042
+ 127 55
= 3043 3044
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
spec 3049 5 2053
+ 17 3042
+ 5 1545
= 3051 3052
spec 3039 17 2053
= 3036 1
+ 5 17
* 51 127
+ 17 3057
= 1 3058
= 3058 25
spec 56 17 2053
refl 3052
law 3062
subst 3060 1545 17 3061 3063
subst 3059 3052 3056 3064 3063
+ 1 127
= 128 3066
spec 15 17 2053
spec 3067 5 3068
= 3036 128
spec 56 5 2053
refl 3051
law 3072
subst 3070 3042 5 3071 3073
subst 3055 18 3056 3069 3074
subst 3055 3056 3052 3065 3075
mp 3053 3054 3076
intro 3077
mp 3041 3050 3078
intro 3079
subst 1428 51 1 3035 3080
intro 3081
mp 2940 2053 3082
= 184 17
imp 3084 89
all 3085
imp 3086 89
spec 196 5 2053
= 2 17
imp 3089 89
all 3090
imp 3091 89
= 695 0
imp 3093 89
all 3094
imp 3095 89
= 695 5
imp 3097 89
all 3098
imp 3099 89
imp 112 3100
imp 3096 3101
= 592 17
imp 3103 89
all 3104
imp 3105 89
= 592 5
imp 3107 89
all 3108
imp 3109 89
imp 123 3110
imp 3106 3111
all 3112
spec 140 6 2053
spec 3113 0 3114
spec 3102 5 3115
mp 2936 3116 2053
spec 112 5 2053
mp 3092 3117 3118
mp 3087 3088 3119
intro 3120
dne 3121
intro 3122
intro 3123
gen 3124
gen 3125
intro 3126
mp 2941 3083 3127
intro 3128
intro 3129
intro 3130
gen 3131
mp 2947 2948 3132
imp 1591 89
all 3134
spec 2149 5 2053
= 25 183
imp 3137 89
all 3138
imp 3139 89
= 128 313
imp 3141 89
all 3142
imp 3143 89
imp 3100 136
imp 3144 3145
imp 123 665
imp 1680 3147
all 3148
spec 140 5 2053
spec 3149 6 3150
spec 3146 142 3151
spec 117 5 2053
mp 3140 3152 3153
mp 541 3154 2053
mp 1836 3136 3155
= 184 593
imp 3157 89
all 3158
imp 3159 89
imp 3160 2124
all 3161
all 3162
+ 542 163
+ 394 268
= 3164 3165
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3163 3172
imp 3172 3163
imp 3174 89
imp 3173 3175
imp 3176 89
= 7 1795
imp 3178 89
all 3179
imp 3180 89
+ 1801 5
= 1800 3182
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
imp 3181 3187
imp 3188 89
imp 3189 89
all 3190
spec 2301 17 2053
mp 1740 3192 2053
s 542
= 184 3194
imp 3195 89
all 3196
imp 3197 89
+ 720 70
= 2261 3199
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 2260 3206
imp 3198 3207
all 3208
all 3209
+ 549 747
+ 542 749
= 3211 3212
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 3210 3219
imp 3219 3210
imp 3221 89
imp 3220 3222
imp 3223 89
s 591
* 3225 720
s 3226
= 1592 3227
imp 3228 89
all 3229
imp 3230 89
* 1 3227
+ 3232 69
= 1625 3233
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
imp 3231 3238
imp 3239 89
= 695 3227
imp 3241 89
all 3242
imp 3243 89
+ 3232 127
= 1625 3245
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
imp 3244 3250
imp 3251 89
s 593
* 3253 1625
s 3254
= 592 3255
imp 3256 89
all 3257
imp 3258 89
* 1 3255
+ 3260 142
= 1759 3261
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
imp 3259 3266
imp 3267 89
= 7 3255
imp 3269 89
all 3270
imp 3271 89
+ 3260 5
= 1759 3273
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
imp 3272 3278
imp 3279 89
= 127 1
imp 3280 3281
imp 3268 3282
s 3194
* 3284 1759
s 3285
= 184 3286
imp 3287 89
all 3288
imp 3289 89
* 1 3286
+ 3291 17
= 1800 3292
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
imp 3290 3297
imp 3298 89
= 7 3286
imp 3300 89
all 3301
imp 3302 89
+ 3291 5
= 1800 3304
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
imp 3303 3309
imp 3310 89
imp 3311 119
imp 3299 3312
all 3313
imp 1997 119
imp 2471 3315
all 3316
all 3317
= 2209 492
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
imp 490 3323
imp 3324 89
= 2209 647
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
imp 646 3330
imp 3331 89
imp 3332 119
imp 3325 3333
all 3334
all 3335
all 3336
spec 660 720 2053
spec 3337 549 3338
spec 3318 313 3339
spec 3314 17 3340
spec 3283 59 3341
mp 3252 3342 2053
= 592 549
imp 3344 89
all 3345
imp 3346 89
+ 593 1
= 3348 720
imp 3349 89
all 3350
imp 3351 89
* 593 1625
s 3353
= 695 3354
imp 3355 89
all 3356
imp 3357 89
* 1 3354
+ 3359 127
= 1759 3360
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
imp 3358 3365
imp 3366 89
* 593 1800
s 3368
= 7 3369
imp 3370 89
all 3371
imp 3372 89
* 1 3369
+ 3374 5
= 1973 3375
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
imp 3373 3380
imp 3381 89
s 163
+ 3383 1
= 3384 3255
imp 3385 89
all 3386
imp 3387 89
+ 3260 163
= 1759 3389
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
imp 3388 3394
imp 3395 89
imp 3382 3396
imp 3367 3397
imp 3352 3398
+ 3194 1
= 3400 1625
imp 3401 89
all 3402
imp 3403 89
* 3194 1759
s 3405
= 184 3406
imp 3407 89
all 3408
imp 3409 89
* 1 3406
+ 3411 17
= 1800 3412
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
imp 3410 3417
imp 3418 89
* 3194 1973
s 3420
= 7 3421
imp 3422 89
all 3423
imp 3424 89
* 1 3421
+ 3426 5
= 2209 3427
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 3425 3432
imp 3433 89
= 1592 3286
imp 3435 89
all 3436
imp 3437 89
+ 3291 69
= 1800 3439
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
imp 3438 3444
imp 3445 89
imp 3434 3446
imp 3419 3447
imp 3404 3448
all 3449
imp 2360 2488
all 3451
all 3452
spec 3453 127 2053
spec 3450 5 3454
spec 3399 1 3455
mp 3347 3456 2053
mp 1634 3457 2053
mp 3189 3458 2053
mp 3240 3343 3459
refl 17
law 3461
subst 1036 17 59 3460 3462
+ 549 163
+ 542 268
= 3464 3465
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 1860 89
imp 3472 3473
imp 3474 89
+ 549 1432
+ 542 1233
= 3476 3477
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3475 3484
imp 3484 3475
imp 3486 89
imp 3485 3487
+ 720 747
+ 549 749
= 3489 3490
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 2123 89
imp 3497 3498
imp 3499 89
* 161 5
+ 720 3501
* 161 1
+ 549 3503
= 3502 3504
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3500 3511
imp 3511 3500
imp 3513 89
imp 3512 3514
imp 3515 89
imp 1506 3516
+ 1625 163
+ 720 268
= 3518 3519
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3206 89
imp 3526 3527
imp 3528 89
+ 1625 1432
+ 720 1233
= 3530 3531
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3529 3538
imp 3538 3529
imp 3540 89
imp 3539 3541
imp 3542 89
imp 1367 3543
all 3544
+ 1759 163
= 3546 1174
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
+ 1759 69
= 3554 1421
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
imp 3553 3562
imp 3563 89
+ 1759 1432
= 3565 1434
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3564 3572
imp 3572 3564
imp 3574 89
imp 3573 3575
imp 3576 89
imp 1367 3577
all 3578
all 3579
spec 1450 394 2053
spec 3580 142 3581
spec 3545 5 3582
spec 3517 1 3583
= 143 549
imp 3585 89
all 3586
imp 3587 89
= 2062 720
imp 3589 89
all 3590
imp 3591 89
imp 3382 1506
imp 3352 3593
imp 2066 3594
imp 3367 3595
imp 3592 3596
+ 542 1
= 3598 1625
imp 3599 89
all 3600
imp 3601 89
= 592 3406
imp 3603 89
all 3604
imp 3605 89
+ 3411 142
= 1800 3607
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
imp 3606 3612
imp 3613 89
= 3598 17
imp 3615 89
all 3616
imp 3617 89
= 184 1625
imp 3619 89
all 3620
imp 3621 89
imp 398 1365
all 3623
imp 2260 3624
imp 3622 3625
imp 3618 3626
imp 3614 3627
imp 3602 3628
all 3629
+ 549 1
= 3631 1759
imp 3632 89
all 3633
imp 3634 89
s 549
* 3636 1800
s 3637
= 695 3638
imp 3639 89
all 3640
imp 3641 89
* 1 3638
+ 3643 127
= 1973 3644
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
imp 3642 3649
imp 3650 89
= 3631 17
imp 3652 89
all 3653
imp 3654 89
= 184 1759
imp 3656 89
all 3657
imp 3658 89
imp 2418 1506
imp 3659 3660
imp 3655 3661
imp 3651 3662
imp 3635 3663
all 3664
all 3665
= 143 1800
imp 3667 89
all 3668
imp 3669 89
= 695 2204
imp 3671 89
all 3672
imp 3673 89
+ 2210 127
= 2209 3675
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
imp 3674 3680
imp 3681 89
= 184 1800
imp 3683 89
all 3684
imp 3685 89
imp 2546 1506
imp 3686 3687
imp 1680 3688
imp 3682 3689
imp 3670 3690
all 3691
all 3692
all 3693
= 695 1800
imp 3695 89
all 3696
imp 3697 89
imp 3698 2525
imp 1618 3699
all 3700
all 3701
all 3702
all 3703
all 3453
= 8 720
imp 3706 89
all 3707
imp 3708 89
imp 3709 2142
all 3710
= 7 720
imp 3712 89
all 3713
imp 3714 89
imp 3715 2440
all 3716
imp 409 2569
all 3718
imp 219 2300
all 3720
* 51 1625
s 3722
= 1544 3723
imp 3724 89
all 3725
imp 3726 89
* 1 3723
+ 3728 51
= 1759 3729
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
imp 3727 3734
imp 3735 89
= 184 2220
imp 3737 89
all 3738
imp 3739 89
+ 2225 17
= 2209 3741
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
imp 3740 3746
imp 3747 89
* 1593 1973
s 3749
= 1592 3750
imp 3751 89
all 3752
imp 3753 89
* 1 3750
+ 3755 69
= 2209 3756
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
imp 3754 3761
imp 3762 89
imp 2523 3763
imp 3748 3764
imp 1563 3765
all 3766
all 3767
all 3768
imp 924 2643
imp 1618 3770
all 3771
all 3772
all 3773
all 3774
= 695 2362
imp 3776 89
all 3777
imp 3778 89
+ 2368 127
= 2367 3780
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
imp 3779 3785
imp 3786 89
imp 2664 1506
imp 541 3788
imp 1680 3789
imp 3787 3790
imp 1661 3791
all 3792
all 3793
all 3794
all 3795
imp 3775 3796
imp 3769 3797
imp 3736 3798
imp 3721 3799
imp 3719 3800
imp 409 2688
all 3802
= 2209 673
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
imp 671 3808
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
imp 219 3813
all 3814
= 1800 1552
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 1550 3820
imp 3821 89
= 2367 1569
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
imp 1567 3827
imp 3828 89
= 2367 1601
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
imp 1599 3834
imp 3835 89
imp 2641 3836
imp 3829 3837
imp 1563 3838
all 3839
all 3840
all 3841
imp 924 2729
imp 1618 3843
all 3844
all 3845
all 3846
all 3847
= 2499 1669
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
imp 1667 3853
imp 3854 89
imp 2750 1506
imp 541 3856
imp 1680 3857
imp 3855 3858
imp 1661 3859
all 3860
all 3861
all 3862
all 3863
imp 3848 3864
imp 3842 3865
imp 3822 3866
imp 3815 3867
imp 3803 3868
all 3869
imp 2664 89
all 3871
imp 3872 89
imp 409 3873
all 3874
imp 2727 1608
imp 1576 3876
imp 1563 3877
all 3878
all 3879
all 3880
* 591 2703
s 3882
= 184 3883
imp 3884 89
all 3885
imp 3886 89
* 1 3883
+ 3888 17
= 2798 3889
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
imp 3887 3894
imp 3895 89
* 313 2703
s 3897
= 7 3898
imp 3899 89
all 3900
imp 3901 89
* 1 3898
+ 3903 5
= 2798 3904
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
imp 3902 3909
imp 3910 89
imp 3911 1367
imp 3896 3912
imp 924 3913
imp 1618 3914
all 3915
all 3916
all 3917
all 3918
* 183 2703
s 3920
= 7 3921
imp 3922 89
all 3923
imp 3924 89
* 1 3921
+ 3926 5
= 2798 3927
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
imp 3925 3932
imp 3933 89
imp 3934 1506
imp 541 3935
imp 1680 3936
imp 1676 3937
imp 1661 3938
all 3939
all 3940
all 3941
all 3942
imp 3919 3943
imp 3881 3944
imp 1559 3945
imp 1542 3946
imp 3875 3947
all 3948
all 3949
= 2703 551
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
imp 548 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 409 3960
all 3961
= 2798 1584
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
imp 1582 3967
imp 3968 89
imp 3969 1608
imp 1576 3970
imp 1563 3971
all 3972
all 3973
all 3974
v n19
= 3976 1627
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
imp 1624 3981
imp 3982 89
= 3976 1642
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
imp 1640 3988
imp 3989 89
imp 3990 1367
imp 3983 3991
imp 924 3992
imp 1618 3993
all 3994
all 3995
all 3996
all 3997
= 3976 1688
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
imp 1686 4003
imp 4004 89
imp 4005 1506
imp 541 4006
imp 1680 4007
imp 1676 4008
imp 1661 4009
all 4010
all 4011
all 4012
all 4013
imp 3998 4014
imp 3975 4015
imp 1559 4016
imp 1542 4017
imp 3962 4018
all 4019
all 4020
all 4021
spec 1713 1759 2053
spec 4022 1625 4023
spec 3950 720 4024
spec 3870 549 4025
spec 3801 542 4026
mp 3717 4027 2053
mp 3711 4028 2053
mp 2459 4029 2053
mp 3705 4030 2053
mp 3704 4031 2053
spec 3694 127 4032
spec 3666 5 4033
spec 3630 127 4034
spec 3597 1 4035
= 143 591
imp 4037 89
all 4038
imp 4039 89
= 2062 593
imp 4041 89
all 4042
imp 4043 89
= 3348 5
imp 4045 89
all 4046
imp 4047 89
= 2062 5
imp 4049 89
all 4050
imp 4051 89
imp 4048 4052
imp 4044 4053
= 3598 5
imp 4055 89
all 4056
imp 4057 89
imp 123 4058
imp 3618 4059
all 4060
spec 140 127 2053
spec 4061 313 4062
spec 4054 542 4063
spec 117 127 2053
mp 4040 4064 4065
mp 3347 4066 2053
mp 3588 4036 4067
mp 1634 4068 2053
mp 2061 4069 2865
mp 3347 4070 2053
mp 3189 4071 2053
mp 1367 3584 4072
mp 3485 2053 2053
intro 4074
intro 4075
mp 3488 4073 4076
intro 4077
dne 4078
imp 713 3207
all 4080
all 4081
imp 4082 3472
imp 3472 4082
imp 4084 89
imp 4083 4085
= 7 3354
imp 4087 89
all 4088
imp 4089 89
+ 3359 5
= 1759 4091
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
imp 4090 4096
imp 4097 89
+ 1625 70
= 3554 4099
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
all 4104
imp 4105 89
imp 2418 4106
imp 2085 4107
all 4108
all 4109
imp 4110 2123
imp 2123 4110
imp 4112 89
imp 4111 4113
imp 4114 89
imp 4098 4115
imp 3592 4116
spec 4117 5 2053
mp 3588 4118 4067
mp 1634 4119 2053
mp 4083 2053 2053
intro 4121
intro 4122
mp 4086 4120 4123
intro 4124
dne 4125
= 695 3636
imp 4127 89
all 4128
imp 4129 89
imp 2391 4106
imp 4130 4131
s 720
= 184 4133
imp 4134 89
all 4135
imp 4136 89
+ 1800 69
+ 1759 70
= 4138 4139
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 2546 4146
imp 4137 4147
all 4148
spec 4149 5 2053
spec 4132 1 4150
= 3598 3194
imp 4152 89
all 4153
imp 4154 89
= 3631 5
imp 4156 89
all 4157
imp 4158 89
imp 4159 3100
imp 1793 4160
spec 3113 394 3114
spec 4161 593 4162
mp 713 4163 2053
spec 117 394 2053
mp 4155 4164 4165
mp 3198 4151 4166
mp 2260 4167 2053
intro 4168
intro 4169
gen 4170
gen 4171
mp 4082 4126 4172
mp 3472 2053 4173
= 592 591
imp 4175 89
all 4176
imp 4177 89
= 3348 593
imp 4179 89
all 4180
imp 4181 89
imp 3382 2123
imp 4182 4183
spec 3209 127 2053
spec 4184 1 4185
spec 107 313 2053
mp 4178 4186 4187
mp 3189 4188 2053
mp 1860 4174 4189
intro 4190
mp 3475 4079 4191
subst 2123 59 17 3463 4192
intro 4193
mp 3220 2053 4194
= 5 394
imp 4196 89
imp 1793 4131
= 184 720
imp 4199 89
all 4200
imp 4201 89
imp 4202 4147
all 4203
+ 1625 811
+ 720 814
= 4205 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
all 4204
imp 4214 4213
imp 4213 4214
imp 4216 89
imp 4215 4217
= 7 3638
imp 4219 89
all 4220
imp 4221 89
+ 3643 5
= 1973 4223
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
imp 4222 4228
imp 4229 89
+ 1973 69
+ 1800 70
= 4231 4232
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 2664 4239
imp 3622 4240
all 4241
all 4242
imp 4243 4106
imp 4106 4243
imp 4245 89
imp 4244 4246
imp 4247 89
imp 4230 4248
imp 3635 4249
spec 4250 127 2053
= 3631 3636
imp 4252 89
all 4253
imp 4254 89
+ 3636 1
= 4256 5
imp 4257 89
all 4258
imp 4259 89
imp 4260 4159
imp 4255 4261
+ 720 1
= 4263 17
imp 4264 89
all 4265
imp 4266 89
= 4263 5
imp 4268 89
all 4269
imp 4270 89
imp 123 4271
imp 4267 4272
all 4273
spec 140 394 2053
spec 4274 593 4275
spec 4262 720 4276
mp 4155 4277 4165
mp 3404 4278 2053
mp 3602 4251 4279
mp 3614 4280 2053
mp 4216 2053 2053
intro 4282
intro 4283
mp 4218 4281 4284
intro 4285
dne 4286
+ 1625 747
+ 720 749
= 4288 4289
imp 4290 89
all 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
imp 4213 4297
* 394 142
* 4299 5
+ 1625 4300
* 4299 1
+ 720 4302
= 4301 4303
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4298 89
imp 4311 4310
imp 4310 4311
imp 4313 89
imp 4312 4314
imp 398 1493
all 4316
imp 1259 1365
all 4318
+ 1759 876
+ 1625 878
= 4320 4321
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4106 89
imp 4328 4329
imp 4330 89
* 542 17
* 4332 5
+ 1759 4333
* 4332 1
+ 1625 4335
= 4334 4336
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4331 4343
imp 4343 4331
imp 4345 89
imp 4344 4346
imp 4347 89
imp 4319 4348
+ 1800 163
+ 1759 268
= 4350 4351
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 4146 89
imp 4358 4359
imp 4360 89
+ 1800 1432
+ 1759 1233
= 4362 4363
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4361 4370
imp 4370 4361
imp 4372 89
imp 4371 4373
imp 4374 89
imp 1367 4375
all 4376
+ 1973 163
= 4378 1174
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
= 4231 1421
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
imp 4385 4393
imp 4394 89
+ 1973 1432
= 4396 1434
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4395 4403
imp 4403 4395
imp 4405 89
imp 4404 4406
imp 4407 89
imp 1367 4408
all 4409
all 4410
spec 1450 549 2053
spec 4411 542 4412
spec 4377 127 4413
spec 4349 17 4414
= 695 3421
imp 4416 89
all 4417
imp 4418 89
+ 3426 127
= 2209 4420
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
imp 4419 4425
imp 4426 89
= 3598 542
imp 4428 89
all 4429
imp 4430 89
= 3348 3638
imp 4432 89
all 4433
imp 4434 89
+ 3643 394
= 1973 4436
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
imp 4435 4441
imp 4442 89
= 3631 549
imp 4444 89
all 4445
imp 4446 89
= 4256 1759
imp 4448 89
all 4449
imp 4450 89
* 3636 2209
s 4452
= 7 4453
imp 4454 89
all 4455
imp 4456 89
* 1 4453
+ 4458 5
= 2367 4459
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
imp 4457 4464
imp 4465 89
imp 4466 4319
imp 4451 4467
imp 4447 4468
imp 4443 4469
imp 3635 4470
= 4263 1800
imp 4472 89
all 4473
imp 4474 89
* 4133 1973
s 4476
= 3400 4477
imp 4478 89
all 4479
imp 4480 89
* 1 4477
+ 4482 542
= 2209 4483
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
imp 4481 4488
imp 4489 89
= 59 549
imp 4491 89
all 4492
imp 4493 89
imp 4494 1365
all 4495
imp 2546 4496
imp 3686 4497
imp 4267 4498
imp 4490 4499
imp 4475 4500
all 4501
+ 1625 1
= 4503 1973
imp 4504 89
all 4505
imp 4506 89
s 1625
* 4508 2209
s 4509
= 695 4510
imp 4511 89
all 4512
imp 4513 89
* 1 4510
+ 4515 127
= 2367 4516
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
imp 4514 4521
imp 4522 89
= 4503 17
imp 4524 89
all 4525
imp 4526 89
= 184 1973
imp 4528 89
all 4529
imp 4530 89
imp 4531 3788
imp 4527 4532
imp 4523 4533
imp 4507 4534
all 4535
all 4536
= 143 2209
imp 4538 89
all 4539
imp 4540 89
= 695 2494
imp 4542 89
all 4543
imp 4544 89
+ 2500 127
= 2499 4546
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
imp 4545 4551
imp 4552 89
= 184 2209
imp 4554 89
all 4555
imp 4556 89
imp 4557 3856
imp 1680 4558
imp 4553 4559
imp 4541 4560
all 4561
all 4562
all 4563
= 695 2209
imp 4565 89
all 4566
imp 4567 89
imp 4568 2729
imp 1618 4569
all 4570
all 4571
all 4572
all 4573
= 695 1973
imp 4575 89
all 4576
imp 4577 89
= 184 2378
imp 4579 89
all 4580
imp 4581 89
+ 2383 17
= 2367 4583
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
imp 4582 4588
imp 4589 89
* 1593 2209
s 4591
= 1592 4592
imp 4593 89
all 4594
imp 4595 89
* 1 4592
+ 4597 69
= 2367 4598
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
imp 4596 4603
imp 4604 89
imp 2641 4605
imp 4590 4606
imp 4578 4607
all 4608
all 4609
all 4610
* 51 1759
s 4612
= 1544 4613
imp 4614 89
all 4615
imp 4616 89
* 1 4613
+ 4618 51
= 1800 4619
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
imp 4617 4624
imp 4625 89
= 8 1759
imp 4627 89
all 4628
imp 4629 89
imp 4630 2440
all 4631
= 7 1759
imp 4633 89
all 4634
imp 4635 89
imp 4636 2688
all 4637
imp 219 2569
all 4639
* 51 1800
s 4641
= 1544 4642
imp 4643 89
all 4644
imp 4645 89
* 1 4642
+ 4647 51
= 1973 4648
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
imp 4646 4653
imp 4654 89
= 184 2510
imp 4656 89
all 4657
imp 4658 89
+ 2515 17
= 2499 4660
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
imp 4659 4665
imp 4666 89
* 1593 2367
s 4668
= 1592 4669
imp 4670 89
all 4671
imp 4672 89
* 1 4669
+ 4674 69
= 2499 4675
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
imp 4673 4680
imp 4681 89
imp 2727 4682
imp 4667 4683
imp 1563 4684
all 4685
all 4686
all 4687
= 695 2612
imp 4689 89
all 4690
imp 4691 89
+ 2618 127
= 2617 4693
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
imp 4692 4698
imp 4699 89
imp 4700 3937
imp 1661 4701
all 4702
all 4703
all 4704
all 4705
imp 3919 4706
imp 4688 4707
imp 4655 4708
imp 4640 4709
imp 3875 4710
imp 2750 89
all 4712
imp 4713 89
imp 409 4714
all 4715
= 2499 673
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
imp 671 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 219 4726
all 4727
= 2209 1552
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
imp 1550 4733
imp 4734 89
= 2617 1569
imp 4736 89
all 4737
imp 4738 89
imp 4739 89
imp 1567 4740
imp 4741 89
= 2617 1601
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
imp 1599 4747
imp 4748 89
imp 3911 4749
imp 4742 4750
imp 1563 4751
all 4752
all 4753
all 4754
* 591 2798
s 4756
= 184 4757
imp 4758 89
all 4759
imp 4760 89
* 1 4757
+ 4762 17
= 3976 4763
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
imp 4761 4768
imp 4769 89
* 313 2798
s 4771
= 7 4772
imp 4773 89
all 4774
imp 4775 89
* 1 4772
+ 4777 5
= 3976 4778
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
imp 4776 4783
imp 4784 89
imp 4785 1367
imp 4770 4786
imp 924 4787
imp 1618 4788
all 4789
all 4790
all 4791
all 4792
= 2703 1669
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
imp 1667 4798
imp 4799 89
* 183 2798
s 4801
= 7 4802
imp 4803 89
all 4804
imp 4805 89
* 1 4802
+ 4807 5
= 3976 4808
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
imp 4806 4813
imp 4814 89
imp 4815 1506
imp 541 4816
imp 1680 4817
imp 4800 4818
imp 1661 4819
all 4820
all 4821
all 4822
all 4823
imp 4793 4824
imp 4755 4825
imp 4735 4826
imp 4728 4827
imp 4716 4828
all 4829
imp 3934 89
all 4831
imp 4832 89
imp 409 4833
all 4834
imp 4785 1608
imp 1576 4836
imp 1563 4837
all 4838
all 4839
all 4840
* 591 3976
s 4842
= 184 4843
imp 4844 89
all 4845
imp 4846 89
v n20
* 1 4843
+ 4849 17
= 4848 4850
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
imp 4847 4855
imp 4856 89
* 313 3976
s 4858
= 7 4859
imp 4860 89
all 4861
imp 4862 89
* 1 4859
+ 4864 5
= 4848 4865
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
imp 4863 4870
imp 4871 89
imp 4872 1367
imp 4857 4873
imp 924 4874
imp 1618 4875
all 4876
all 4877
all 4878
all 4879
* 183 3976
s 4881
= 7 4882
imp 4883 89
all 4884
imp 4885 89
* 1 4882
+ 4887 5
= 4848 4888
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
imp 4886 4893
imp 4894 89
imp 4895 1506
imp 541 4896
imp 1680 4897
imp 1676 4898
imp 1661 4899
all 4900
all 4901
all 4902
all 4903
imp 4880 4904
imp 4841 4905
imp 1559 4906
imp 1542 4907
imp 4835 4908
all 4909
all 4910
= 3976 551
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
imp 548 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 409 4921
all 4922
= 4848 1584
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
imp 1582 4928
imp 4929 89
imp 4930 1608
imp 1576 4931
imp 1563 4932
all 4933
all 4934
all 4935
v n21
= 4937 1627
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
imp 1624 4942
imp 4943 89
= 4937 1642
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
imp 1640 4949
imp 4950 89
imp 4951 1367
imp 4944 4952
imp 924 4953
imp 1618 4954
all 4955
all 4956
all 4957
all 4958
= 4937 1688
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
imp 1686 4964
imp 4965 89
imp 4966 1506
imp 541 4967
imp 1680 4968
imp 1676 4969
imp 1661 4970
all 4971
all 4972
all 4973
all 4974
imp 4959 4975
imp 4936 4976
imp 1559 4977
imp 1542 4978
imp 4923 4979
all 4980
all 4981
all 4982
spec 1713 1973 2053
spec 4983 1800 4984
spec 4911 1759 4985
spec 4830 1625 4986
spec 4711 720 4987
mp 4638 4988 2053
mp 4632 4989 2053
mp 4626 4990 2053
mp 4611 4991 2053
mp 4574 4992 2053
spec 4564 394 4993
spec 4537 127 4994
spec 4502 394 4995
spec 4471 17 4996
mp 3602 4997 4279
mp 3614 4998 2053
spec 107 394 2053
mp 4431 4999 5000
mp 3404 5001 2053
mp 4427 5002 2053
mp 4317 4415 5003
mp 4313 2053 2053
intro 5005
intro 5006
mp 4315 5004 5007
intro 5008
dne 5009
s 925
+ 5011 1
= 5012 3286
imp 5013 89
all 5014
imp 5015 89
+ 3291 925
= 1800 5017
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
imp 5016 5022
imp 5023 89
= 3348 3286
imp 5025 89
all 5026
imp 5027 89
+ 3291 394
= 1800 5029
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
imp 5028 5034
imp 5035 89
s 3636
* 5037 1800
s 5038
= 3400 5039
imp 5040 89
all 5041
imp 5042 89
* 1 5039
+ 5044 542
= 1973 5045
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
imp 5043 5050
imp 5051 89
= 7 5039
imp 5053 89
all 5054
imp 5055 89
+ 5044 5
= 1973 5057
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
imp 5056 5062
imp 5063 89
= 394 1
imp 5064 5065
imp 5052 5066
s 4133
* 5068 1973
s 5069
= 184 5070
imp 5071 89
all 5072
imp 5073 89
* 1 5070
+ 5075 17
= 2209 5076
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
imp 5074 5081
imp 5082 89
= 7 5070
imp 5084 89
all 5085
imp 5086 89
+ 5075 5
= 2209 5088
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
imp 5087 5093
imp 5094 89
imp 5095 119
imp 5083 5096
all 5097
imp 2391 119
imp 4590 5099
all 5100
all 5101
= 2499 492
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
imp 490 5107
imp 5108 89
= 2499 647
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
imp 646 5114
imp 5115 89
imp 5116 119
imp 5109 5117
all 5118
all 5119
all 5120
spec 660 1759 2053
spec 5121 1625 5122
spec 5102 593 5123
spec 5098 142 5124
spec 5067 378 5125
mp 5036 5126 2053
s 811
+ 5128 1
= 5129 5039
imp 5130 89
all 5131
imp 5132 89
+ 5044 811
= 1973 5134
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 5133 5139
imp 5140 89
imp 4466 5141
imp 4443 5142
imp 4451 5143
+ 4133 1
= 5145 1800
imp 5146 89
all 5147
imp 5148 89
= 184 4477
imp 5150 89
all 5151
imp 5152 89
+ 4482 17
= 2209 5154
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
imp 5153 5159
imp 5160 89
* 4133 2367
s 5162
= 7 5163
imp 5164 89
all 5165
imp 5166 89
* 1 5163
+ 5168 5
= 2499 5169
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
imp 5167 5174
imp 5175 89
= 1592 5070
imp 5177 89
all 5178
imp 5179 89
+ 5075 69
= 2209 5181
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
imp 5180 5186
imp 5187 89
imp 5176 5188
imp 5161 5189
imp 5149 5190
all 5191
spec 4610 394 2053
spec 5192 127 5193
spec 5144 17 5194
mp 3404 5195 2053
mp 3614 5196 2053
mp 4427 5197 2053
mp 5024 5127 5198
subst 4106 142 378 5199 2053
mp 4310 5010 5200
mp 4213 2053 2053
intro 5202
intro 5203
mp 4298 5201 5204
intro 5205
dne 5206
mp 4213 4287 5207
spec 4204 5 5208
spec 4198 1 5209
imp 942 3100
imp 136 5211
spec 225 5 2053
spec 5212 394 5213
= 695 6
imp 5215 89
all 5216
imp 5217 89
imp 5218 136
spec 282 5 2053
spec 5219 394 5220
mp 3198 5221 2053
mp 2099 5214 5222
mp 4197 5223 2053
mp 713 5210 5224
mp 2260 5225 2053
mp 3206 2053 5226
intro 5227
= 592 4453
imp 5229 89
all 5230
imp 5231 89
+ 4458 142
= 2367 5233
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
imp 5232 5238
imp 5239 89
imp 4466 3281
imp 5240 5241
= 184 5163
imp 5243 89
all 5244
imp 5245 89
+ 5168 17
= 2499 5247
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
imp 5246 5252
imp 5253 89
imp 5176 119
imp 5254 5255
all 5256
= 184 2628
imp 5258 89
all 5259
imp 5260 89
+ 2633 17
= 2617 5262
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
imp 5261 5267
imp 5268 89
imp 2641 119
imp 5269 5270
all 5271
all 5272
= 2703 492
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
imp 490 5278
imp 5279 89
= 2703 647
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
imp 646 5285
imp 5286 89
imp 5287 119
imp 5280 5288
all 5289
all 5290
all 5291
spec 660 1973 2053
spec 5292 1800 5293
spec 5273 394 5294
spec 5257 17 5295
spec 5242 1 5296
mp 4427 5297 2053
* 6 2209
s 5299
= 184 5300
imp 5301 89
all 5302
imp 5303 89
* 1 5300
+ 5305 17
= 2367 5306
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
imp 5304 5311
imp 5312 89
subst 5313 5 394 2053 2053
mp 3434 5298 5314
mp 4296 2053 2053
intro 5316
intro 5317
mp 4298 5201 5318
intro 5319
dne 5320
subst 4106 17 1 5315 5321
mp 3206 2053 5322
intro 5323
mp 4197 5228 5324
intro 5325
dne 5326
intro 5327
intro 5328
gen 5329
gen 5330
intro 5331
mp 3221 4195 5332
intro 5333
mp 3224 2053 5334
intro 5335
gen 5336
mp 3191 3193 5337
intro 5338
dne 5339
mp 3177 2053 5340
intro 5341
gen 5342
mp 3135 3156 5343
intro 5344
dne 5345
intro 5346
intro 5347
gen 5348
intro 5349
gen 5350
mp 2916 3133 5351
intro 5352
intro 5353
intro 5354
intro 5355
intro 5356
gen 5357
gen 5358
gen 5359
gen 5360
gen 5361
gen 5362
gen 5363
mp 1885 2883 5364
intro 5365
= 592 394
imp 5367 89
all 5368
imp 5369 89
* 3225 542
s 5371
= 695 5372
imp 5373 89
all 5374
imp 5375 89
* 1 5372
+ 5377 127
= 549 5378
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
imp 5376 5383
imp 5384 89
imp 3106 1697
imp 5385 5386
imp 5370 5387
all 5388
all 5389
all 5390
imp 1703 5391
all 5392
= 695 1916
imp 5394 89
all 5395
imp 5396 89
+ 1921 127
= 542 5398
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
imp 5397 5403
imp 5404 89
imp 729 1506
imp 1192 5406
imp 3092 5407
imp 5405 5408
imp 2920 5409
all 5410
all 5411
all 5412
ind 1703
= 592 2152
imp 5415 89
all 5416
imp 5417 89
+ 2157 142
= 549 5419
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
imp 5418 5424
imp 5425 89
imp 2973 3281
imp 5426 5427
spec 3002 17 3028
spec 5428 51 5429
mp 5405 5430 2053
mp 1929 5431 2053
subst 1036 17 51 5432 3462
spec 1475 1 2053
mp 1472 2053 2053
intro 5435
intro 5436
mp 1474 5434 5437
intro 5438
dne 5439
intro 2053
mp 1470 5440 5441
subst 1479 51 17 5433 5442
intro 5443
intro 5444
intro 5445
intro 5446
intro 5447
gen 5448
gen 5449
gen 5450
mp 5413 5414 5451
* 593 549
s 5453
= 7 5454
imp 5455 89
all 5456
imp 5457 89
* 1 5454
+ 5459 5
= 720 5460
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
imp 5458 5465
imp 5466 89
imp 5467 89
all 5468
spec 2149 127 2053
spec 4054 142 4063
mp 4040 5471 4065
mp 5370 5472 2053
mp 1661 5470 5473
imp 398 1477
all 5475
= 7 3406
imp 5477 89
all 5478
imp 5479 89
+ 3411 5
= 1800 5481
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
imp 5480 5486
imp 5487 89
imp 5488 89
all 5489
= 3348 542
imp 5491 89
all 5492
imp 5493 89
spec 2301 142 2053
mp 5494 5495 2053
imp 1259 1493
all 5497
imp 398 1364
imp 298 5499
all 5500
= 1 394
* 3284 720
s 5503
= 1592 5504
imp 5505 89
all 5506
imp 5507 89
* 1 5504
+ 5509 69
= 1625 5510
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
imp 5508 5515
imp 5516 89
= 3348 5504
imp 5518 89
all 5519
imp 5520 89
+ 5509 394
= 1625 5522
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
imp 5521 5527
imp 5528 89
* 5037 1625
s 5530
= 3400 5531
imp 5532 89
all 5533
imp 5534 89
* 1 5531
+ 5536 542
= 1759 5537
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
imp 5535 5542
imp 5543 89
= 7 5531
imp 5545 89
all 5546
imp 5547 89
+ 5536 5
= 1759 5549
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
imp 5548 5554
imp 5555 89
imp 5556 5065
imp 5544 5557
* 5068 1759
s 5559
= 184 5560
imp 5561 89
all 5562
imp 5563 89
* 1 5560
+ 5565 17
= 1800 5566
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
imp 5564 5571
imp 5572 89
= 7 5560
imp 5574 89
all 5575
imp 5576 89
+ 5565 5
= 1800 5578
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
imp 5577 5583
imp 5584 89
imp 5585 119
imp 5573 5586
all 5587
spec 3318 593 3339
spec 5588 142 5589
spec 5558 59 5590
mp 5529 5591 2053
* 3194 720
s 5593
= 184 5594
imp 5595 89
all 5596
imp 5597 89
* 1 5594
+ 5599 17
= 1625 5600
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
imp 5598 5605
imp 5606 89
= 3400 549
imp 5608 89
all 5609
imp 5610 89
= 4256 720
imp 5612 89
all 5613
imp 5614 89
* 3636 1625
s 5616
= 695 5617
imp 5618 89
all 5619
imp 5620 89
* 1 5617
+ 5622 127
= 1759 5623
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
imp 5621 5628
imp 5629 89
= 3384 5531
imp 5631 89
all 5632
imp 5633 89
+ 5536 163
= 1759 5635
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
imp 5634 5640
imp 5641 89
imp 4230 5642
imp 5630 5643
imp 5615 5644
= 5145 1625
imp 5646 89
all 5647
imp 5648 89
* 4133 1759
s 5650
= 184 5651
imp 5652 89
all 5653
imp 5654 89
* 1 5651
+ 5656 17
= 1800 5657
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
imp 5655 5662
imp 5663 89
= 7 4477
imp 5665 89
all 5666
imp 5667 89
+ 4482 5
= 2209 5669
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
imp 5668 5674
imp 5675 89
= 1592 5560
imp 5677 89
all 5678
imp 5679 89
+ 5565 69
= 1800 5681
imp 5682 89
all 5683
imp 5684 89
imp 5685 89
imp 5680 5686
imp 5687 89
imp 5676 5688
imp 5664 5689
imp 5649 5690
all 5691
spec 3453 394 2053
spec 5692 5 5693
spec 5645 1 5694
mp 5611 5695 2053
mp 5607 5696 2053
mp 5488 5697 2053
mp 5517 5592 5698
refl 142
law 5700
subst 5502 142 59 5699 5701
imp 446 1493
all 5703
* 394 127
= 59 5705
imp 5706 89
all 5707
imp 5708 89
imp 5709 1365
all 5710
imp 1367 5711
imp 3624 5712
all 5713
spec 1524 5 2053
spec 5714 1 5715
spec 1522 17 5716
= 695 1795
imp 5718 89
all 5719
imp 5720 89
+ 1801 127
= 1800 5722
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
imp 5721 5727
imp 5728 89
= 3598 142
imp 5730 89
all 5731
imp 5732 89
= 3598 549
imp 5734 89
all 5735
imp 5736 89
= 3631 720
imp 5738 89
all 5739
imp 5740 89
= 3631 394
imp 5742 89
all 5743
imp 5744 89
imp 5745 3594
imp 5630 5746
imp 5741 5747
= 4263 1625
imp 5749 89
all 5750
imp 5751 89
= 592 5651
imp 5753 89
all 5754
imp 5755 89
+ 5656 142
= 1800 5757
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
imp 5756 5762
imp 5763 89
imp 4267 3626
imp 5764 5765
imp 5752 5766
all 5767
= 4503 1759
imp 5769 89
all 5770
imp 5771 89
* 4508 1800
s 5773
= 695 5774
imp 5775 89
all 5776
imp 5777 89
* 1 5774
+ 5779 127
= 1973 5780
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
imp 5778 5785
imp 5786 89
imp 4527 3661
imp 5787 5788
imp 5772 5789
all 5790
all 5791
spec 5792 5 2053
spec 5768 127 5793
spec 5748 17 5794
spec 4262 542 4276
mp 4155 5796 4165
mp 5611 5797 2053
mp 5737 5795 5798
mp 5607 5799 2053
= 3400 142
imp 5801 89
all 5802
imp 5803 89
spec 4262 127 4276
mp 4155 5805 4165
mp 5804 5806 2053
mp 5733 5800 5807
mp 3347 5808 2053
mp 5729 5809 2053
mp 5704 5717 5810
= 4256 394
imp 5812 89
all 5813
imp 5814 89
= 184 3638
imp 5816 89
all 5817
imp 5818 89
+ 3643 17
= 1973 5820
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
imp 5819 5825
imp 5826 89
imp 3382 1367
imp 5827 5828
imp 3352 5829
imp 5815 5830
= 5145 542
imp 5832 89
all 5833
imp 5834 89
imp 3434 1367
imp 5161 5836
imp 3404 5837
imp 5835 5838
all 5839
+ 4508 1
= 5841 127
imp 5842 89
all 5843
imp 5844 89
= 184 4510
imp 5846 89
all 5847
imp 5848 89
+ 4515 17
= 2367 5850
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
imp 5849 5855
imp 5856 89
imp 5857 2392
imp 2360 5858
imp 5845 5859
all 5860
all 5861
spec 3703 394 2053
spec 5862 127 5863
spec 5840 1 5864
spec 5831 17 5865
mp 5804 5866 2053
mp 3347 5867 2053
mp 5488 5868 2053
mp 5729 5869 2053
mp 1495 5811 5870
subst 5501 59 142 5702 5871
mp 5498 2053 5872
intro 5873
gen 5874
mp 5490 5496 5875
intro 5876
dne 5877
mp 5476 2053 5878
intro 5879
gen 5880
mp 5469 5474 5881
intro 5882
dne 5883
intro 5884
intro 5885
intro 5886
intro 5887
intro 5888
gen 5889
gen 5890
gen 5891
intro 5892
gen 5893
mp 5393 5452 5894
intro 5895
intro 5896
intro 5897
intro 5898
intro 5899
gen 5900
gen 5901
gen 5902
gen 5903
gen 5904
mp 1714 5366 5905
intro 5906
imp 527 1477
spec 5908 1 2053
imp 1518 446
imp 446 1518
imp 5911 89
imp 5910 5912
imp 1259 1364
imp 298 5914
all 5915
= 59 4299
imp 5917 89
all 5918
imp 5919 89
imp 5920 527
imp 527 5920
imp 5922 89
imp 5921 5923
imp 5924 89
imp 5916 5925
imp 4494 1364
imp 298 5927
all 5928
= 59 4332
imp 5930 89
all 5931
imp 5932 89
imp 5933 298
imp 298 5933
imp 5935 89
imp 5934 5936
imp 5937 89
imp 5929 5938
all 5939
spec 1503 127 2053
spec 5940 17 5941
spec 5926 1 5942
imp 446 5499
all 5944
imp 1506 1367
imp 1325 5946
spec 1510 1 2053
spec 1509 5 5948
spec 5947 127 5949
mp 298 5950 2053
imp 4319 5916
spec 1513 127 2053
spec 5952 5 5953
mp 5476 5954 2053
mp 5945 5951 5955
mp 5501 5943 5956
mp 5910 2053 2053
intro 5958
intro 5959
mp 5913 5957 5960
intro 5961
dne 5962
mp 1518 5963 2053
mp 446 5909 5964
mp 298 5965 2053
intro 5966
intro 5967
gen 5968
intro 5969
intro 5970
gen 5971
gen 5972
gen 5973
mp 1525 5907 5974
intro 5975
mp 446 5909 2053
mp 298 5977 2053
intro 5978
intro 5979
gen 5980
intro 5981
gen 5982
gen 5983
mp 1514 5976 5984
intro 5985
= 70 394
imp 5987 89
all 5988
imp 5989 89
imp 5990 895
spec 1231 1 2053
spec 1230 127 5992
spec 5991 17 5993
mp 527 5994 2053
mp 1121 5995 2053
mp 446 5909 5996
mp 298 5997 2053
intro 5998
intro 5999
gen 6000
intro 6001
intro 6002
gen 6003
gen 6004
gen 6005
mp 1511 5986 6006
intro 6007
imp 1283 298
imp 298 1283
imp 6010 89
imp 6009 6011
* 127 142
= 59 6013
imp 6014 89
all 6015
imp 6016 89
imp 6017 446
imp 446 6017
imp 6019 89
imp 6018 6020
imp 6021 89
imp 5501 6022
= 59 161
imp 6024 89
all 6025
imp 6026 89
imp 6027 527
imp 527 6027
imp 6029 89
imp 6028 6030
imp 6031 89
imp 1479 6032
all 6033
spec 1491 5 2053
spec 6034 17 6035
spec 6023 1 6036
mp 1495 6037 2053
mp 6009 2053 2053
intro 6039
intro 6040
mp 6012 6038 6041
intro 6042
dne 6043
* 5 17
* 1 127
= 268 6046
spec 66 17 2053
spec 6047 5 6048
subst 806 69 6045 6049 2053
mp 1283 6044 6050
intro 6051
mp 1496 2053 6052
= 1 378
refl 69
law 6055
subst 6054 69 6045 6049 6056
= 70 163
imp 6058 89
all 6059
imp 6060 89
imp 1325 6061
spec 279 1 2053
spec 278 5 6063
spec 6062 17 6064
mp 298 6065 2053
subst 806 6045 69 6057 6066
intro 6067
mp 1497 6053 6068
intro 6069
intro 6070
gen 6071
gen 6072
gen 6073
mp 1504 6008 6074
intro 6075
* 17 51
spec 53 17 2053
= 59 163
imp 6079 89
all 6080
imp 6081 89
imp 446 1375
imp 298 6083
all 6084
imp 6085 89
imp 1371 6086
imp 6087 89
imp 6088 89
imp 97 6089
imp 6090 89
= 55 127
imp 6092 89
all 6093
imp 6094 89
imp 527 1375
imp 446 6096
all 6097
imp 6098 89
imp 6095 6099
imp 6100 89
imp 6101 89
imp 1371 6102
imp 6103 89
* 142 51
= 59 6105
imp 6106 89
all 6107
imp 6108 89
imp 1518 6109
imp 6027 6110
imp 6104 6111
= 55 142
imp 6113 89
all 6114
imp 6115 89
imp 398 1375
imp 527 6117
all 6118
imp 6119 89
imp 6116 6120
imp 6121 89
imp 6122 89
imp 6095 6123
imp 6124 89
= 59 6077
imp 6126 89
all 6127
imp 6128 89
imp 1278 6129
imp 1283 6130
imp 6125 6131
all 6132
imp 1259 527
imp 398 6134
all 6135
imp 6136 89
imp 1251 6137
imp 6138 89
imp 6139 89
imp 1255 6140
imp 6141 89
imp 1273 1283
imp 1278 6143
imp 6142 6144
all 6145
all 6146
spec 1290 1 2053
spec 1289 5 6148
spec 6147 51 6149
spec 6133 17 6150
spec 6112 1 6151
spec 1386 1 2053
spec 1385 5 6153
mp 1479 6154 2053
mp 6091 6152 6155
* 1 17
= 6157 70
spec 6080 17 2053
= 1 163
spec 6047 1 6048
refl 70
law 6162
subst 6160 70 6157 6161 6163
mp 6158 6159 6164
intro 6165
mp 6082 6156 6166
mp 1483 6167 2053
subst 806 6077 17 6078 6168
intro 6169
mp 1484 2053 6170
= 70 747
imp 6172 89
all 6173
imp 6174 89
imp 1321 6175
spec 278 17 6063
spec 6176 5 6177
mp 446 6178 2053
intro 6179
mp 1485 6171 6180
intro 6181
intro 6182
gen 6183
gen 6184
gen 6185
mp 1492 6076 6186
intro 6187
intro 5441
mp 1471 2053 6189
spec 1466 1 2053
mp 1375 6191 2053
intro 6192
intro 6193
gen 6194
intro 6195
mp 1472 6190 6196
intro 6197
gen 6198
mp 1476 6188 6199
intro 6200
spec 1464 1 2053
spec 1463 51 6202
mp 1375 6203 2053
spec 97 1 2053
mp 97 6204 6205
intro 6206
gen 6207
mp 1467 6201 6208
intro 6209
imp 954 89
imp 294 941
imp 136 6212
spec 229 5 2053
spec 6213 1 6214
imp 207 136
imp 783 6216
spec 1454 5 2053
spec 6217 1 6218
mp 806 6219 2053
mp 207 6220 2053
mp 123 6215 6221
spec 1454 1 2053
spec 1453 5 6223
mp 298 6224 2053
mp 6211 6225 2053
mp 219 6222 6226
mp 119 2053 6227
intro 6228
refl 5
law 6230
subst 1055 5 0 2053 6231
subst 119 0 5 6232 2053
intro 6233
= 48 17
imp 6235 89
all 6236
imp 6237 89
spec 1460 5 2053
subst 446 1 0 2053 2053
mp 6238 6239 6240
mp 954 6234 6241
subst 2949 1 5 6242 3034
mp 119 2053 6243
intro 6244
mp 207 6229 6245
intro 6246
dne 6247
mp 119 2053 6248
intro 6249
subst 2949 1 0 2053 3034
subst 941 0 1 6251 2053
intro 6252
spec 1460 1 2053
subst 298 5 0 2053 2053
mp 1459 6254 6255
mp 206 6253 6256
mp 119 2053 6257
intro 6258
mp 6211 6250 6259
intro 6260
dne 6261
intro 6262
intro 6263
gen 6264
gen 6265
mp 1465 6210 6266
intro 6267
spec 49 1 2053
= 1 1302
refl 48
law 6271
subst 6270 48 5 2053 6272
subst 941 48 0 6269 6273
mp 954 2053 6274
intro 6275
gen 6276
mp 1458 2053 6277
intro 6278
dne 6279
intro 6280
gen 6281
mp 1461 6268 6282
intro 6283
all 1002
imp 6285 89
= 128 163
imp 6287 89
all 6288
imp 6289 89
= 143 161
imp 6291 89
all 6292
imp 6293 89
= 162 5
imp 6295 89
all 6296
imp 6297 89
imp 6298 665
imp 6294 6299
= 2062 17
imp 6301 89
all 6302
imp 6303 89
imp 123 4052
imp 6304 6305
all 6306
spec 140 17 2053
spec 6307 70 6308
spec 6300 5 6309
= 143 747
imp 6311 89
all 6312
imp 6313 89
imp 259 6314
spec 289 17 2053
spec 6315 1 6316
= 0 1
imp 6318 89
imp 6319 259
imp 112 6320
spec 225 0 2053
spec 6321 1 6322
spec 112 1 2053
mp 112 6323 6324
refl 0
law 6326
subst 206 0 1 2053 6327
mp 206 2053 6328
intro 6329
mp 6319 6325 6330
mp 259 6317 6331
mp 6290 6310 6332
= 163 1
imp 6334 6298
spec 125 70 2053
spec 6335 5 6336
mp 803 6337 2053
mp 6286 6333 6338
intro 6339
* 17 0
mul0 17
law 6342
= 163 268
subst 6344 1 0 2053 6163
subst 6334 6341 0 6343 6345
subst 6160 70 5 2053 6163
subst 941 70 0 6346 6347
mp 954 2053 6348
intro 6349
mp 207 6340 6350
mp 132 2053 6351
intro 6352
gen 6353
mp 805 2053 6354
intro 6355
dne 6356
intro 6357
intro 6358
gen 6359
gen 6360
mp 1455 6284 6361
intro 6362
+ 542 747
+ 394 749
= 6364 6365
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
imp 783 806
imp 865 6373
all 6374
imp 6375 89
imp 806 6376
imp 6377 89
imp 6378 89
imp 783 6379
imp 6380 89
imp 6381 2029
imp 3172 6382
imp 6372 6383
+ 549 811
= 6385 824
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
= 3211 759
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
= 1852 905
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
imp 1354 6406
imp 6399 6407
imp 6392 6408
all 6409
* 549 5
+ 142 6411
* 549 1
+ 127 6413
= 6412 6414
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
all 6419
imp 6420 89
= 6413 5
imp 6422 89
all 6423
imp 6424 89
imp 6425 895
all 6426
imp 6427 89
imp 865 6428
imp 6429 89
imp 6430 89
imp 894 6431
imp 6432 89
imp 6433 912
imp 831 6434
imp 6421 6435
all 6436
all 6437
all 6438
spec 919 5 2053
spec 6439 1 6440
spec 917 127 6441
spec 6410 17 6442
spec 6384 59 6443
mp 1419 2053 2053
intro 6445
intro 6446
mp 1430 2053 6447
intro 6448
dne 6449
mp 1419 6444 6450
mp 1428 2053 2053
intro 6452
intro 6453
mp 1430 2053 6454
intro 6455
dne 6456
mp 1428 6451 6457
= 268 163
imp 6459 89
all 6460
imp 6461 89
= 3503 5
imp 6463 89
all 6464
imp 6465 89
imp 806 6466
imp 865 6467
all 6468
imp 6469 89
imp 6082 6470
imp 6471 89
imp 6472 89
imp 6462 6473
imp 6474 89
imp 1506 6475
spec 1410 5 2053
spec 6476 1 6477
mp 1367 6478 2053
mp 1408 6458 6479
intro 6480
mp 1442 2053 6481
= 268 378
imp 6483 89
all 6484
imp 6485 89
* 925 5
+ 542 6487
* 925 1
+ 17 6489
= 6488 6490
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
all 6495
imp 6496 89
= 6364 750
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 6497 6504
imp 6486 6505
= 749 925
imp 6507 89
all 6508
imp 6509 89
+ 127 4300
+ 17 4302
= 6511 6512
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
imp 6519 1104
imp 6510 6520
all 6521
= 814 127
imp 6523 89
all 6524
imp 6525 89
+ 127 876
+ 17 878
= 6527 6528
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
imp 757 6535
imp 6526 6536
all 6537
all 6538
spec 1126 5 2053
spec 6539 59 6540
spec 6522 127 6541
spec 6506 17 6542
= 59 59
spec 1389 1 2053
refl 59
law 6546
mp 6544 6545 6547
intro 6548
mp 1391 6543 6549
mp 1441 6550 2053
mp 1419 2053 6551
= 70 378
imp 6553 89
all 6554
imp 6555 89
+ 17 268
= 3164 6557
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
all 6562
imp 6563 89
imp 6497 6564
imp 6556 6565
= 268 925
imp 6567 89
all 6568
imp 6569 89
imp 6519 757
imp 6570 6571
all 6572
spec 1126 1 2053
spec 1125 59 6574
spec 6573 127 6575
spec 6566 17 6576
= 64 59
spec 1393 5 2053
= 1 69
= 70 6157
spec 66 5 2053
spec 6581 1 6582
subst 6580 59 64 6583 6547
mp 6578 6579 6584
intro 6585
mp 1395 6577 6586
mp 1441 6587 2053
mp 1428 6552 6588
intro 6589
intro 6590
mp 1443 6482 6591
intro 6592
intro 6593
gen 6594
gen 6595
gen 6596
gen 6597
mp 1451 6363 6598
intro 6599
= 51 0
imp 6601 99
= 246 51
imp 6603 89
all 6604
imp 6605 89
= 7 51
imp 6607 89
all 6608
imp 6609 89
* 51 69
+ 6611 1
= 6612 69
imp 6613 89
imp 6610 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 6606 6619
imp 6620 89
imp 6602 6621
imp 6622 89
imp 527 6083
all 6624
imp 6625 89
imp 1371 6626
imp 6627 89
imp 6628 89
imp 6095 6629
imp 6630 89
imp 6601 206
+ 3042 1
= 6633 378
imp 6634 89
imp 6610 6635
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
imp 6606 6640
imp 6641 89
imp 6632 6642
imp 6643 89
imp 6644 6381
imp 6631 6645
imp 1259 1326
all 6647
imp 6648 89
imp 1325 6649
imp 6650 89
imp 6651 89
imp 5990 6652
imp 6653 89
= 991 5705
imp 6655 89
imp 453 6656
imp 6657 89
imp 6658 89
all 6659
imp 6660 89
imp 255 6661
imp 6662 89
imp 1151 6663
imp 6664 89
imp 894 1346
all 6666
imp 6667 89
imp 783 6668
imp 6669 89
imp 6670 89
imp 890 6671
imp 6672 89
imp 6665 6673
imp 6654 6674
all 6675
all 6676
spec 1359 5 2053
spec 6677 1 6678
spec 1357 51 6679
spec 6646 59 6680
imp 527 1376
all 6682
imp 6683 89
imp 97 6684
imp 6685 89
imp 6686 89
imp 6095 6687
imp 6688 89
imp 1506 6689
spec 1386 5 2053
spec 6690 1 6691
mp 1367 6692 2053
mp 1384 6681 6693
* 51 59
+ 6695 0
= 6696 59
imp 6697 89
imp 6606 6698
imp 6699 89
= 69 0
imp 6601 6701
* 51 378
+ 6703 1
= 6704 378
imp 6705 89
imp 6610 6706
imp 6707 89
imp 6708 89
all 6709
imp 6710 89
imp 6606 6711
imp 6712 89
imp 6702 6713
imp 6714 89
imp 6616 6715
imp 6601 954
+ 1545 1
= 6718 925
imp 6719 89
imp 6610 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
imp 6606 6725
imp 6726 89
imp 6717 6727
imp 6728 89
imp 6637 6729
all 6730
= 960 4299
imp 6732 89
imp 959 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
imp 523 6738
imp 6739 89
imp 955 6740
imp 6741 89
imp 1338 6742
all 6743
all 6744
spec 999 59 2053
spec 6745 51 6746
spec 6731 59 6747
spec 6716 0 6748
spec 250 0 2053
mp 6606 2053 6750
+ 6611 0
= 6752 1
+ 64 0
add0 64
law 6755
+ 1 0
= 6752 6757
= 6611 1
* 51 64
spec 56 64 2053
= 6611 55
refl 6695
law 6763
subst 6762 59 64 6583 6764
subst 6759 6760 64 6761 6765
refl 6696
law 6767
subst 6758 6695 64 6766 6768
subst 6753 6754 64 6756 6769
subst 6753 64 59 6584 6770
mp 6697 6751 6771
intro 6772
mp 6700 6749 6773
mp 6623 6694 6774
intro 6775
gen 6776
gen 6777
mp 1411 6600 6778
intro 6779
spec 97 5 2053
mp 1371 2053 6781
mp 97 2053 6205
spec 1362 1 2053
spec 1361 51 6784
mp 1364 6785 5978
intro 6786
intro 6787
gen 6788
mp 1378 6783 6789
intro 6790
mp 1381 6782 6791
intro 6792
intro 6793
gen 6794
gen 6795
mp 1387 6780 6796
intro 6797
spec 92 5 2053
subst 783 5 1 2053 6799
intro 6800
gen 6801
gen 6802
mp 1363 6798 6803
intro 6804
mp 1331 2053 2053
intro 6806
intro 6807
mp 1333 2053 6808
intro 6809
dne 6810
mp 1325 2053 2053
intro 6812
intro 6813
mp 1330 6811 6814
intro 6815
dne 6816
= 814 17
imp 6818 89
all 6819
imp 6820 89
spec 6819 1 2053
= 127 208
imp 6823 89
all 6824
spec 213 17 2053
mp 1242 6826 2053
= 811 17
* 811 208
= 6829 235
* 4332 208
* 127 208
= 6831 6832
= 4332 127
imp 6833 6834
* 549 127
* 6836 208
= 6837 236
= 6836 5
imp 6838 6839
all 6840
spec 244 811 2053
spec 6841 17 6842
spec 6835 1 6843
= 4335 268
* 4332 142
= 6846 1
* 394 163
* 542 161
= 6849 1
* 542 394
= 6851 1
* 1 142
= 749 6853
spec 66 127 2053
spec 6854 17 6855
= 1 925
imp 1186 953
+ 925 1
= 6859 6851
imp 6860 89
imp 934 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 389 6866
imp 6867 89
imp 6858 6868
imp 6869 89
= 749 6851
imp 6871 89
all 6872
imp 6873 89
* 549 542
= 814 6875
imp 6876 89
all 6877
imp 6878 89
= 142 0
imp 6880 206
= 246 394
imp 6882 89
all 6883
imp 6884 89
+ 811 1
= 6886 6875
imp 6887 89
imp 2139 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
imp 6885 6893
imp 6894 89
imp 6881 6895
imp 6896 89
imp 6897 6871
imp 6879 6898
= 878 17
imp 6900 89
all 6901
imp 6902 89
= 394 0
imp 6904 206
= 246 542
imp 6906 89
all 6907
imp 6908 89
+ 876 1
= 6910 17
imp 6911 89
imp 2297 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 6909 6917
imp 6918 89
imp 6905 6919
imp 6920 89
imp 6921 887
imp 6903 6922
all 6923
spec 1015 127 2053
spec 6924 4299 6925
spec 6899 17 6926
= 749 542
imp 6928 89
all 6929
imp 6930 89
= 814 549
imp 6932 89
all 6933
imp 6934 89
= 814 6411
imp 6936 89
all 6937
imp 6938 89
imp 6935 6939
= 878 69
imp 6941 89
all 6942
imp 6943 89
imp 6903 6944
all 6945
spec 279 127 2053
spec 6946 394 6947
spec 6940 142 6948
= 749 394
imp 6950 89
all 6951
imp 6952 89
imp 1259 398
imp 4494 6954
all 6955
imp 6956 89
imp 6953 6957
imp 6958 89
imp 6959 89
imp 6931 6960
mp 6931 2053 2053
intro 6962
intro 6963
mp 6961 2053 6964
intro 6965
dne 6966
mp 6931 6949 6967
mp 6874 6927 6968
mp 6870 6969 2053
refl 378
law 6971
subst 6857 378 4299 6970 6972
subst 6852 378 1279 6856 6973
= 6849 878
refl 6848
law 6976
subst 6975 163 142 2053 6977
subst 6850 4299 1279 6974 6978
* 127 394
* 5 6980
= 1 6849
* 5 127
* 394 6983
* 542 1274
= 6985 1
* 5 5705
* 542 142
* 17 6988
= 6989 70
* 1 542
= 878 6991
spec 66 394 2053
spec 6992 127 6993
refl 6987
law 6995
subst 6990 5705 6980 6994 6996
* 5 394
* 6998 127
* 17 542
* 7000 1
* 17 878
= 7001 7002
* 163 1
* 127 59
= 7004 7005
all 7006
spec 86 5 2053
spec 7007 394 7008
spec 7003 127 7009
* 811 127
= 6846 6853
spec 6992 5 6993
refl 7011
law 7014
subst 7012 811 6998 7013 7015
= 1 6846
* 542 70
= 4335 7018
* 6411 1
* 549 59
= 7020 7021
all 7022
spec 86 394 2053
spec 7023 5 7024
spec 7019 127 7025
subst 7017 7011 6984 7026 7015
subst 6986 7011 6999 7016 7027
subst 6986 6999 6987 7010 7028
subst 6986 6987 6981 6997 7029
spec 6854 5 6855
subst 6975 163 6983 7031 6977
subst 6850 6984 6981 7030 7032
subst 6982 6848 6981 7033 6977
* 7000 142
= 7035 1
subst 7036 6987 6981 6997 7010
subst 6847 6999 6981 7037 7016
subst 6847 6981 6848 7034 7038
subst 6847 6848 1279 6979 7039
subst 6845 127 208 2053 7040
mp 6830 6844 7041
mp 6828 2053 7042
intro 7043
gen 7044
mp 6825 6827 7045
intro 7046
dne 7047
mp 862 6822 7048
intro 7049
mp 6821 2053 7050
intro 7051
gen 7052
mp 1324 6817 7053
intro 7054
dne 7055
mp 865 2053 7056
mp 1321 2053 2053
intro 7058
intro 7059
mp 1333 2053 7060
intro 7061
dne 7062
= 749 17
imp 7064 89
all 7065
imp 7066 89
spec 7065 1 2053
= 747 17
* 747 208
= 7070 235
* 394 17
* 7072 208
= 7073 6832
= 7072 127
imp 7074 7075
* 542 127
* 7077 208
= 7078 236
= 7077 5
imp 7079 7080
all 7081
spec 244 747 2053
spec 7082 17 7083
spec 7076 1 7084
* 7072 1
= 7086 268
* 7072 142
= 7088 1
* 163 142
* 161 394
= 7091 1
* 1 394
= 7091 7093
refl 7090
law 7095
subst 7094 163 394 2053 7096
subst 7092 4299 1279 6974 7097
* 5 6013
= 1 7091
* 6983 142
* 1274 1
* 17 749
= 7102 7103
spec 7007 127 7008
spec 7104 142 7105
subst 7094 163 6983 7031 7096
subst 7092 7101 7099 7106 7107
subst 7100 7090 7099 7108 7096
* 5 142
* 7110 127
* 1269 142
= 7112 1
* 5 925
* 17 4299
= 7115 70
= 814 7093
spec 66 142 2053
spec 7117 127 7118
refl 7114
law 7120
subst 7116 925 6013 7119 7121
* 1269 1
* 17 814
= 7123 7124
spec 7007 142 7008
spec 7125 127 7126
subst 7113 7114 7099 7122 7127
= 7088 6853
spec 7117 5 7118
* 747 127
refl 7131
law 7132
subst 7129 747 7110 7130 7133
subst 7089 7111 7099 7128 7134
subst 7089 7099 7090 7109 7135
subst 7089 7090 1279 7098 7136
subst 7087 127 208 2053 7137
mp 7071 7085 7138
mp 7069 2053 7139
intro 7140
gen 7141
mp 6825 6827 7142
intro 7143
dne 7144
mp 780 7068 7145
intro 7146
mp 7067 2053 7147
intro 7148
gen 7149
mp 1320 7063 7150
intro 7151
dne 7152
mp 783 2053 7153
= 814 7110
imp 7155 89
all 7156
= 814 6998
imp 7158 89
all 7159
imp 7160 89
* 5 542
= 814 7162
imp 7163 89
all 7164
imp 7165 89
imp 6961 89
= 814 542
imp 7168 89
all 7169
imp 7170 89
= 59 720
imp 7172 89
all 7173
imp 7174 89
imp 4494 1259
imp 7175 7176
all 7177
imp 7178 89
imp 7171 7179
imp 7180 89
imp 7181 89
imp 6935 7182
imp 7183 89
* 17 549
= 59 7185
imp 7186 89
all 7187
imp 7188 89
= 59 7000
imp 7190 89
all 7191
imp 7192 89
imp 7193 1273
imp 7189 7194
imp 7184 7195
= 878 720
imp 7197 89
all 7198
imp 7199 89
= 878 549
imp 7201 89
all 7202
imp 7203 89
= 59 1625
imp 7205 89
all 7206
imp 7207 89
imp 7175 4494
imp 7208 7209
all 7210
imp 7211 89
imp 7204 7212
imp 7213 89
imp 7214 89
imp 7200 7215
imp 7216 89
* 17 720
= 59 7218
imp 7219 89
all 7220
imp 7221 89
imp 7189 7193
imp 7222 7223
imp 7217 7224
all 7225
= 268 1625
imp 7227 89
all 7228
imp 7229 89
= 268 720
imp 7231 89
all 7232
imp 7233 89
= 59 1759
imp 7235 89
all 7236
imp 7237 89
imp 7208 527
imp 7238 7239
all 7240
imp 7241 89
imp 7234 7242
imp 7243 89
imp 7244 89
imp 7230 7245
imp 7246 89
* 17 1625
= 59 7248
imp 7249 89
all 7250
imp 7251 89
imp 7222 1283
imp 7252 7253
imp 7247 7254
all 7255
all 7256
= 268 1759
imp 7258 89
all 7259
imp 7260 89
= 59 1800
imp 7262 89
all 7263
imp 7264 89
imp 7265 1260
all 7266
imp 7267 89
imp 1255 7268
imp 7269 89
imp 7270 89
imp 7261 7271
imp 7272 89
* 17 1759
= 59 7274
imp 7275 89
all 7276
imp 7277 89
imp 7278 1284
imp 7273 7279
all 7280
all 7281
all 7282
spec 1290 394 2053
spec 7283 142 7284
spec 7257 127 7285
spec 7226 1 7286
spec 7196 142 7287
mp 7167 7288 2053
spec 6992 1 6993
= 1 876
refl 814
law 7292
subst 7291 814 5 2053 7293
subst 941 814 7093 7290 7294
subst 894 5 7093 7295 2053
mp 7166 7289 7296
spec 7159 1 2053
spec 7117 1 7118
mp 6854 7298 7299
intro 7300
mp 7161 7297 7301
spec 1119 1 2053
= 394 208
imp 7304 89
all 7305
imp 6880 89
spec 213 142 2053
mp 7307 7308 2053
= 747 127
= 7070 6832
* 142 208
= 7073 7312
= 7072 142
imp 7313 7314
spec 7082 127 7083
spec 7315 1 7316
= 7086 749
* 7072 542
= 7319 1
* 6851 17
= 7321 1
* 6875 5
* 720 549
* 7324 17
= 7325 1
* 549 876
* 549 17
* 720 7328
= 7329 1
* 549 1269
* 127 542
* 720 7332
= 7333 1
* 7328 394
* 720 127
* 7336 542
= 7337 6991
refl 7335
law 7339
subst 7338 7328 127 2053 7340
* 394 549
* 17 7342
= 1 7337
= 7337 1
* 7185 394
* 127 720
* 7347 542
= 7348 1
* 549 394
* 17 7350
* 720 542
* 127 7352
= 7353 268
* 720 1
* 1 720
= 7355 7356
spec 66 549 2053
spec 7357 394 7358
refl 7351
law 7360
subst 7354 7350 7342 7359 7361
* 7347 1
* 127 7355
= 7363 7364
* 747 1
* 142 59
= 7366 7367
all 7368
spec 86 17 2053
spec 7369 549 7370
spec 7365 394 7371
subst 7349 7351 7343 7362 7372
spec 7357 17 7358
subst 7338 7328 7185 7374 7340
subst 7345 7346 7343 7373 7375
subst 7344 7335 7343 7376 7340
* 7336 1
* 720 268
= 7378 7379
* 1625 5
* 7381 1
* 1625 59
= 7382 7383
all 7384
spec 86 549 2053
spec 7385 17 7386
spec 7380 394 7387
subst 7344 7335 7331 7388 7340
subst 7334 7335 7346 7375 7389
subst 7334 7346 7351 7372 7390
subst 7334 7351 7343 7362 7391
subst 7334 7343 7335 7377 7392
subst 7334 7335 6980 7341 7393
= 7329 7355
refl 7327
law 7396
subst 7395 876 1269 2053 7397
subst 7330 7331 6980 7394 7398
* 542 549
* 5 7400
= 1 7329
* 549 7162
* 720 7185
= 7404 1
* 5 6875
* 17 7324
= 7407 70
spec 7357 542 7358
refl 7406
law 7410
subst 7408 6875 7400 7409 7411
* 5 549
* 7413 542
* 7218 1
* 17 7355
= 7415 7416
spec 7007 549 7008
spec 7417 542 7418
* 6411 542
* 720 17
* 7421 549
* 1 549
= 7422 7423
spec 7357 5 7358
refl 7420
law 7426
subst 7424 6411 7413 7425 7427
= 1 7422
* 7421 1
* 720 70
= 7430 7431
spec 7385 5 7386
spec 7432 542 7433
subst 7429 7420 7403 7434 7427
subst 7405 7420 7414 7428 7435
subst 7405 7414 7406 7419 7436
subst 7405 7406 7401 7412 7437
= 6413 7423
spec 66 542 2053
spec 7439 5 7440
subst 7395 876 7162 7441 7397
subst 7330 7403 7401 7438 7442
subst 7402 7327 7401 7443 7397
* 7400 5
* 549 720
* 7446 17
= 7447 1
* 542 7413
* 549 7218
= 7450 1
* 7162 549
* 7185 1
* 17 6413
= 7453 7454
spec 7007 542 7008
spec 7455 549 7456
* 876 549
* 7328 720
= 7459 7356
refl 7458
law 7461
subst 7460 876 7162 7441 7462
= 1 7459
* 7328 1
* 549 70
= 7465 7466
* 720 5
* 7468 1
* 720 59
= 7469 7470
all 7471
spec 86 542 2053
spec 7472 5 7473
spec 7467 549 7474
subst 7464 7458 7449 7475 7462
subst 7451 7458 7452 7463 7476
subst 7451 7452 7401 7457 7477
* 542 6411
* 549 7421
= 7480 6413
refl 7479
law 7482
subst 7481 6411 7413 7425 7483
* 7446 1
* 549 7355
= 7485 7486
spec 7472 549 7473
spec 7487 5 7488
subst 7448 7479 7449 7484 7489
subst 7448 7449 7401 7478 7490
= 7325 6157
refl 7323
law 7493
subst 7492 6875 7400 7409 7494
subst 7326 7445 7401 7491 7495
subst 7326 7401 7327 7444 7496
subst 7326 7327 6980 7399 7497
= 7321 6157
imp 6904 6880
+ 6851 1
= 7501 7324
imp 7502 89
imp 2297 7503
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
imp 6909 7508
imp 7509 89
imp 7500 7510
imp 7511 89
= 878 7324
imp 7513 89
all 7514
imp 7515 89
* 1625 720
= 6413 7517
imp 7518 89
all 7519
imp 7520 89
= 542 0
imp 7522 206
= 246 549
imp 7524 89
all 7525
imp 7526 89
+ 6411 1
= 7528 7517
imp 7529 89
imp 3715 7530
imp 7531 89
imp 7532 89
all 7533
imp 7534 89
imp 7527 7535
imp 7536 89
imp 7523 7537
imp 7538 89
imp 7539 7513
imp 7521 7540
= 7355 17
imp 7542 89
all 7543
imp 7544 89
= 549 0
imp 7546 206
= 246 720
imp 7548 89
all 7549
imp 7550 89
= 7 1625
imp 7552 89
all 7553
imp 7554 89
+ 7468 1
= 7556 17
imp 7557 89
imp 7555 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
imp 7551 7563
imp 7564 89
imp 7547 7565
imp 7566 89
imp 7567 6422
imp 7545 7568
all 7569
spec 1015 394 2053
spec 7570 6875 7571
spec 7541 142 7572
= 6413 1625
imp 7574 89
all 7575
imp 7576 89
= 6413 7381
imp 7578 89
all 7579
imp 7580 89
imp 7577 7581
= 7355 69
imp 7583 89
all 7584
imp 7585 89
imp 7545 7586
all 7587
spec 279 394 2053
spec 7588 549 7589
spec 7582 542 7590
mp 7200 2053 2053
intro 7592
intro 7593
mp 7216 2053 7594
intro 7595
dne 7596
mp 7200 7591 7597
mp 7516 7573 7598
mp 7512 7599 2053
refl 4300
law 7601
subst 7499 4299 6875 7600 7602
subst 7322 7323 6980 7498 7603
* 142 394
* 5 7605
= 1 7321
* 7605 5
* 394 542
* 7609 17
= 7610 1
* 142 6998
* 394 7000
= 7613 1
* 7110 394
spec 7125 394 7126
* 747 394
= 7319 6991
refl 7617
law 7619
subst 7618 747 7110 7130 7620
= 1 7319
* 394 70
= 7086 7623
* 876 1
* 542 59
= 7625 7626
all 7627
spec 86 142 2053
spec 7628 5 7629
spec 7624 394 7630
subst 7622 7617 7612 7631 7620
subst 7614 7617 7615 7621 7632
subst 7614 7615 7606 7616 7633
* 142 811
* 394 4332
= 7636 814
refl 7635
law 7638
subst 7637 811 6998 7013 7639
* 7609 1
* 394 878
= 7641 7642
spec 7628 394 7629
spec 7643 5 7644
subst 7611 7635 7612 7640 7645
subst 7611 7612 7606 7634 7646
spec 6992 142 6993
subst 7499 4299 7605 7648 7602
subst 7322 7608 7606 7647 7649
subst 7607 4300 7606 7650 7602
subst 7320 7615 7606 7616 7621
subst 7320 7606 4300 7651 7652
subst 7320 4300 6980 7604 7653
subst 7318 394 208 2053 7654
mp 7311 7317 7655
mp 7310 2053 7656
intro 7657
gen 7658
mp 7306 7309 7659
intro 7660
dne 7661
mp 269 7303 7662
intro 7663
mp 1121 2053 7664
intro 7665
gen 7666
mp 7157 7302 7667
intro 7668
dne 7669
mp 272 2053 7670
intro 7671
gen 7672
mp 889 2053 7673
intro 7674
dne 7675
intro 7676
intro 7677
gen 7678
mp 1348 7154 7679
intro 7680
mp 1351 7057 7681
intro 7682
mp 1354 2053 7683
intro 7684
= 1303 925
imp 7686 89
imp 1301 7687
imp 7688 89
imp 7689 89
all 7690
imp 7691 89
imp 1297 7692
imp 7693 89
imp 1293 7694
imp 7695 89
= 1303 4299
imp 7697 89
imp 1301 7698
imp 7699 89
imp 7700 89
all 7701
imp 7702 89
imp 1297 7703
imp 7704 89
imp 1293 7705
imp 7706 89
imp 7707 206
spec 1316 378 2053
spec 7708 1 7709
imp 206 954
+ 6045 1
= 7712 4299
imp 7713 89
imp 409 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
imp 259 7719
imp 7720 89
imp 7711 7721
imp 7722 89
subst 7723 5 0 2053 2053
mp 7696 7710 7724
subst 2949 1 0 7725 3034
= 268 0
imp 7727 89
all 7728
imp 7729 89
imp 865 1459
imp 890 7731
all 7732
imp 7733 89
imp 7730 7734
imp 7735 89
= 749 0
imp 7737 89
all 7738
imp 7739 89
spec 102 127 2053
mp 7740 2053 7741
spec 102 17 2053
mp 7730 2053 7743
imp 894 865
imp 6931 7745
imp 806 890
imp 6821 7747
all 7748
spec 1231 17 2053
spec 7749 142 7750
spec 7746 1 7751
mp 1251 2053 2053
intro 7753
intro 7754
mp 1267 2053 7755
intro 7756
dne 7757
mp 1251 7752 7758
mp 890 7759 2053
subst 298 17 0 2053 7760
intro 7761
intro 7762
gen 7763
mp 7733 7744 7764
intro 7765
mp 7736 7742 7766
intro 7767
subst 903 0 1 7726 7768
mp 1354 2053 7769
intro 7770
mp 6211 7685 7771
intro 7772
dne 7773
intro 7774
intro 7775
gen 7776
gen 7777
gen 7778
gen 7779
mp 1360 6805 7780
intro 7781
mp 1293 2053 2053
intro 7783
intro 7784
mp 1313 2053 7785
intro 7786
dne 7787
mp 1292 7788 6327
intro 7789
gen 7790
gen 7791
mp 1317 7782 7792
intro 7793
= 59 7332
imp 7795 89
all 7796
imp 7797 89
= 59 6980
imp 7799 89
all 7800
imp 7801 89
* 142 549
= 59 7803
imp 7804 89
all 7805
imp 7806 89
* 142 542
= 59 7808
imp 7809 89
all 7810
imp 7811 89
imp 7812 298
imp 7807 7813
all 7814
imp 7815 89
imp 7802 7816
imp 7817 89
imp 7818 89
imp 7798 7819
imp 7820 89
imp 7821 89
all 7822
* 394 720
= 59 7824
imp 7825 89
all 7826
imp 7827 89
imp 7828 1074
all 7829
imp 7830 89
imp 298 7831
imp 7832 89
imp 7833 89
imp 7807 7834
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
spec 1226 7110 2053
spec 7839 6983 7840
= 70 6013
imp 7842 89
all 7843
imp 7844 89
= 268 6980
imp 7846 89
all 7847
imp 7848 89
= 268 7332
imp 7850 89
all 7851
imp 7852 89
mp 7818 2053 2053
intro 7854
intro 7855
mp 7820 2053 7856
intro 7857
dne 7858
mp 7815 2053 2053
intro 7860
intro 7861
mp 7817 7859 7862
intro 7863
dne 7864
spec 7814 17 7865
= 1269 1269
spec 7851 394 2053
refl 1269
law 7869
mp 7867 7868 7870
intro 7871
mp 7853 7866 7872
= 1274 1274
spec 7847 142 2053
refl 1274
law 7876
mp 7874 7875 7877
intro 7878
mp 7849 7873 7879
= 268 7605
imp 7881 89
all 7882
imp 7883 89
= 70 7605
imp 7885 89
all 7886
imp 7887 89
imp 783 865
imp 1121 7889
spec 7749 5 7750
spec 7890 6013 7891
= 268 7808
imp 7893 89
all 7894
imp 7895 89
= 268 7803
imp 7897 89
all 7898
imp 7899 89
= 59 7342
imp 7901 89
all 7902
imp 7903 89
imp 7904 446
imp 7828 7905
= 70 7808
imp 7907 89
all 7908
imp 7909 89
all 7906
imp 7911 89
imp 7910 7912
= 70 7803
imp 7914 89
all 7915
imp 7916 89
imp 7913 89
imp 7918 89
imp 7917 7919
mp 7918 2053 2053
intro 7921
intro 7922
mp 7920 2053 7923
intro 7924
dne 7925
mp 7911 2053 2053
intro 7927
intro 7928
mp 7913 7926 7929
intro 7930
dne 7931
spec 7906 17 7932
mp 7900 7933 2053
mp 7896 7934 2053
mp 272 7892 7935
= 59 7609
imp 7937 89
all 7938
imp 7939 89
= 7086 811
imp 7941 89
all 7942
imp 7943 89
imp 806 7944
= 4335 876
imp 7946 89
all 7947
imp 7948 89
imp 806 7949
all 7950
spec 1240 127 2053
spec 7951 1 7952
spec 7945 142 7953
mp 7181 2053 2053
intro 7955
intro 7956
mp 7183 2053 7957
intro 7958
dne 7959
mp 7178 2053 2053
intro 7961
intro 7962
mp 7180 7960 7963
intro 7964
dne 7965
spec 7177 1 7966
= 7366 7803
imp 7968 89
all 7969
imp 7970 89
imp 1186 89
imp 7944 806
imp 7307 7973
imp 6904 89
imp 7949 806
imp 7975 7976
all 7977
spec 1246 127 2053
spec 7978 1 7979
spec 7974 542 7980
mp 7972 7981 2053
= 1 747
refl 268
law 7984
subst 7983 268 5 2053 7985
mp 7917 2053 2053
intro 7987
intro 7988
mp 7920 2053 7989
intro 7990
dne 7991
subst 7828 5 268 7986 7992
mp 7971 7982 7993
mp 4494 7967 7994
= 7366 7808
imp 7996 89
all 7997
imp 7998 89
spec 7974 394 7980
mp 7972 8000 2053
mp 7910 2053 2053
intro 8002
intro 8003
mp 7913 7926 8004
intro 8005
dne 8006
subst 7904 5 268 7986 8007
mp 7999 8001 8008
mp 1259 7995 8009
mp 398 7954 8010
subst 7940 268 5 2053 8011
mp 7888 7936 8012
mp 7884 2053 8013
intro 8014
gen 8015
mp 782 7880 8016
intro 8017
dne 8018
mp 7845 2053 8019
intro 8020
gen 8021
mp 7823 7841 8022
intro 8023
dne 8024
mp 1283 2053 8025
intro 8026
= 1 1279
= 6046 0
spec 49 17 2053
subst 8029 0 5 6232 8030
refl 6045
law 8032
subst 8028 6045 0 8031 8033
spec 102 1 2053
subst 806 0 6045 8034 8035
mp 1283 2053 8036
intro 8037
mp 6211 8027 8038
intro 8039
dne 8040
intro 8041
intro 8042
intro 8043
gen 8044
gen 8045
gen 8046
gen 8047
gen 8048
mp 1291 7794 8049
intro 8050
spec 270 1 2053
= 142 208
imp 8053 89
all 8054
spec 213 127 2053
mp 7972 8056 2053
= 163 17
* 163 208
= 8059 235
* 161 208
= 8061 6832
= 161 127
imp 8062 8063
* 5705 208
= 8065 236
= 5705 5
imp 8066 8067
all 8068
spec 244 163 2053
spec 8069 17 8070
spec 8064 1 8071
= 3503 268
* 4299 17
= 8074 1
spec 7117 17 7118
subst 8075 161 1274 8076 2053
= 1 8074
* 6013 5
* 7605 17
= 8080 1
* 127 7110
* 142 1269
= 8083 1
* 142 70
= 3503 8085
* 811 1
* 394 59
= 8087 8088
all 8089
spec 86 127 2053
spec 8090 5 8091
spec 8086 142 8092
subst 7100 7090 8082 8093 7096
subst 8084 7090 7101 7107 8094
subst 8084 7101 7099 7106 8095
* 127 747
* 142 7072
= 8098 749
refl 8097
law 8100
subst 8099 747 7110 7130 8101
* 7605 1
* 142 814
= 8103 8104
spec 8090 142 8091
spec 8105 5 8106
subst 8081 8097 8082 8102 8107
subst 8081 8082 7099 8096 8108
= 8074 6157
refl 6487
law 8111
subst 8110 925 6013 7119 8112
subst 8075 8079 7099 8109 8113
subst 8078 6487 7099 8114 8112
subst 7092 7099 6487 8115 7108
subst 7092 6487 1274 8077 8116
subst 8073 142 208 2053 8117
mp 8060 8072 8118
mp 8058 2053 8119
intro 8120
gen 8121
mp 8055 8057 8122
intro 8123
dne 8124
mp 803 8052 8125
intro 8126
mp 272 2053 8127
intro 8128
gen 8129
mp 1236 2053 8130
intro 8131
dne 8132
intro 8133
intro 8134
gen 8135
gen 8136
gen 8137
mp 1247 8051 8138
intro 8139
= 6489 161
imp 8141 89
all 8142
imp 8143 89
spec 8142 1 2053
= 6487 1
* 127 70
* 142 163
= 8148 749
refl 8147
law 8150
subst 8149 70 5 2053 8151
* 1 1279
= 1 8148
= 8148 1
* 127 6157
* 142 6983
= 8157 1
* 1 378
= 7114 59
refl 8159
law 8161
subst 8160 378 1279 6856 8162
* 6046 17
* 7110 1
* 5 749
= 8165 8166
spec 86 1 2053
spec 85 127 8168
spec 8167 17 8169
* 268 17
= 7131 6046
spec 6854 1 6855
refl 8171
law 8174
subst 8172 268 6046 8173 8175
= 1 7131
spec 8090 1 8091
spec 7368 17 8178
subst 8177 8171 8156 8179 8175
subst 8158 8171 8164 8176 8180
subst 8158 8164 8159 8170 8181
subst 8158 8159 8153 8163 8182
subst 8149 70 6157 6161 8151
subst 8155 8156 8153 8183 8184
subst 8154 8147 8153 8185 8151
* 1279 1
= 8079 1
* 17 6046
= 8082 1
* 6157 127
* 6983 1
* 5 268
= 8192 8193
spec 85 17 8168
spec 8194 127 8195
* 70 127
= 7090 6853
refl 8197
law 8199
subst 8198 70 6157 6161 8200
= 1 7090
spec 7369 1 7370
spec 7006 127 8203
subst 8202 8197 8189 8204 8200
subst 8190 8197 8191 8201 8205
subst 8190 8191 8153 8196 8206
* 17 268
= 8097 268
refl 8208
law 8210
subst 8209 268 6046 8173 8211
* 6013 1
* 127 749
= 8213 8214
spec 7369 127 7370
spec 8215 1 8216
subst 8188 8208 8189 8212 8217
subst 8188 8189 8153 8207 8218
= 6487 64
refl 1233
law 8221
subst 8220 378 1279 6856 8222
subst 8146 8187 8153 8219 8223
subst 8146 8153 8147 8186 8224
subst 8146 8147 163 8152 8225
mp 1234 8145 8226
intro 8227
mp 8144 2053 8228
intro 8229
gen 8230
mp 805 2053 8231
intro 8232
dne 8233
intro 8234
gen 8235
gen 8236
gen 8237
mp 1241 8140 8238
intro 8239
= 7367 17
spec 6524 59 2053
* 394 69
= 8243 1
* 7072 5
= 8245 1
= 8245 64
refl 7366
law 8248
subst 8247 747 127 2053 8249
subst 8246 268 17 2053 8250
= 1 8245
spec 7624 1 7630
subst 8252 7366 7367 8253 8249
subst 8244 7366 17 8251 8254
mp 8241 8242 8255
intro 8256
mp 6526 2053 8257
intro 8258
gen 8259
mp 271 2053 8260
intro 8261
dne 8262
mp 7067 2053 8263
intro 8264
gen 8265
mp 271 2053 8266
intro 8267
dne 8268
intro 8269
intro 8270
gen 8271
gen 8272
gen 8273
mp 1232 8240 8274
intro 8275
= 25 17
imp 8277 89
all 8278
imp 8279 89
= 128 127
imp 8281 89
all 8282
imp 8283 89
imp 398 1074
all 8285
imp 8286 89
imp 298 8287
imp 8288 89
imp 8289 89
imp 527 8290
imp 8291 89
imp 8292 89
all 8293
imp 8294 89
imp 8284 8295
= 25 142
imp 8297 89
all 8298
imp 8299 89
imp 8300 1221
all 8301
spec 1224 5 2053
spec 8302 5 8303
spec 8296 1 8304
spec 107 5 2053
mp 8280 8305 8306
gen 8307
gen 8308
mp 1227 8276 8309
intro 8310
= 25 313
imp 8312 89
all 8313
imp 8314 89
imp 8315 1221
all 8316
all 8317
imp 1224 8318
all 8319
= 25 0
imp 8321 89
all 8322
imp 8323 89
imp 8324 1221
all 8325
all 8326
ind 1224
imp 446 1017
all 8329
imp 8330 89
imp 92 8331
imp 8332 89
imp 8333 89
imp 298 8334
imp 8335 89
spec 1219 1 2053
= 70 17
imp 8338 89
all 8339
imp 8340 89
imp 446 446
imp 298 8342
all 8343
imp 8344 89
imp 8341 8345
imp 8346 89
imp 8347 89
imp 806 8348
imp 8349 89
spec 774 5 2053
mp 8324 8351 2053
subst 1055 5 0 8352 6231
spec 1025 1 2053
subst 8350 0 5 8353 8354
mp 8336 8337 8355
intro 8356
intro 8357
gen 8358
gen 8359
mp 8327 8328 8360
imp 953 2949
= 1038 17
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
imp 453 8367
imp 8368 89
imp 523 8369
imp 8370 89
imp 8362 8371
imp 8372 89
imp 8373 89
all 8374
spec 1072 1 2053
spec 1071 5 8376
imp 1212 89
all 8378
imp 8379 89
imp 1144 89
all 8381
imp 1836 1221
imp 2099 1221
all 8384
spec 8385 1 2053
spec 8383 17 8386
= 7 591
imp 8388 89
all 8389
imp 8390 89
spec 282 1 2053
spec 281 127 8392
= 128 591
imp 8394 89
all 8395
imp 8396 89
imp 665 201
imp 1192 8398
= 695 17
imp 8400 89
all 8401
imp 8402 89
imp 123 3100
imp 8403 8404
all 8405
spec 140 208 2053
spec 8406 17 8407
spec 8399 313 8408
mp 8370 2053 2053
intro 8410
intro 8411
mp 8372 2053 8412
intro 8413
dne 8414
= 0 17
imp 8416 89
= 2 127
imp 8418 89
all 8419
imp 8420 89
spec 6321 17 6322
spec 112 17 2053
mp 8421 8422 8423
subst 206 0 17 2053 6327
mp 953 2053 8425
intro 8426
mp 8417 8424 8427
mp 523 8415 8428
mp 453 2053 2053
intro 8430
intro 8431
mp 8368 8429 8432
intro 8433
dne 8434
mp 453 8409 8435
mp 8397 8436 2053
mp 8391 8393 8437
mp 393 8387 8438
imp 1259 1128
all 8440
imp 8441 89
imp 527 8442
imp 8443 89
imp 8444 89
imp 398 8445
imp 8446 89
imp 8447 89
all 8448
imp 8449 89
spec 8448 1 2053
= 17 127
imp 6880 8452
+ 814 127
= 8454 142
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
imp 924 8459
imp 8460 89
imp 6885 8461
imp 8462 89
imp 8453 8463
imp 8464 89
imp 1259 298
imp 527 8466
all 8467
imp 8468 89
imp 398 8469
imp 8470 89
imp 8471 89
imp 446 8472
imp 8473 89
imp 8474 8447
imp 8465 8475
= 5 142
imp 6904 8477
+ 878 17
= 8479 394
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
imp 713 8484
imp 8485 89
imp 6909 8486
imp 8487 89
imp 8478 8488
imp 8489 89
imp 4494 298
imp 446 8491
all 8492
imp 8493 89
imp 1259 8494
imp 8495 89
imp 8496 89
imp 298 8497
imp 8498 89
imp 4494 8466
all 8500
imp 8501 89
imp 398 8502
imp 8503 89
imp 8504 89
imp 1259 8505
imp 8506 89
imp 8499 8507
imp 8490 8508
all 8509
imp 7522 1187
+ 6413 17
= 8512 127
imp 8513 89
all 8514
imp 8515 89
imp 8516 89
imp 2085 8517
imp 8518 89
imp 7527 8519
imp 8520 89
imp 8511 8521
imp 8522 89
imp 7175 298
imp 446 8524
all 8525
imp 8526 89
imp 4494 8527
imp 8528 89
imp 8529 89
imp 298 8530
imp 8531 89
imp 7175 1083
all 8533
imp 8534 89
imp 446 8535
imp 8536 89
imp 8537 89
imp 4494 8538
imp 8539 89
imp 8532 8540
imp 8523 8541
all 8542
all 8543
spec 1217 127 2053
spec 8544 17 8545
spec 8510 5 8546
spec 8476 1 8547
mp 1204 8548 2053
mp 1144 8549 2053
mp 1212 8451 8550
intro 8551
mp 8450 2053 8552
intro 8553
gen 8554
mp 8382 8439 8555
intro 8556
dne 8557
mp 8380 2053 8558
intro 8559
gen 8560
mp 8375 8377 8561
intro 8562
dne 8563
mp 1221 2053 8564
intro 8565
subst 8350 0 5 6232 8354
mp 8336 8337 8567
intro 8568
mp 1221 2053 8569
intro 8570
mp 6211 8566 8571
intro 8572
dne 8573
intro 8574
gen 8575
gen 8576
intro 8577
gen 8578
mp 8320 8361 8579
mp 1225 8311 8580
intro 8581
imp 398 8466
all 8583
imp 8584 89
imp 398 8585
imp 8586 89
imp 8587 89
imp 527 8588
imp 8589 89
imp 8590 8447
imp 1259 1074
all 8592
imp 8593 89
imp 298 8594
imp 8595 89
imp 8596 89
imp 398 8597
imp 8598 89
imp 446 8466
all 8600
imp 8601 89
imp 398 8602
imp 8603 89
imp 8604 89
imp 298 8605
imp 8606 89
imp 8599 8607
all 8608
spec 1094 17 2053
spec 8609 127 8610
spec 8591 1 8611
+ 142 814
= 1096 8613
imp 8614 89
all 8615
imp 8616 89
imp 8617 89
all 8618
imp 8619 89
+ 394 878
= 877 8621
imp 8622 89
all 8623
imp 8624 89
imp 8625 89
all 8626
imp 8627 89
imp 8474 8590
imp 8628 8629
+ 394 6411
= 8631 6414
imp 8632 89
all 8633
imp 8634 89
imp 8635 89
all 8636
imp 8637 89
imp 398 8491
all 8639
imp 8640 89
imp 1259 8641
imp 8642 89
imp 8643 89
imp 527 8644
imp 8645 89
imp 8646 8499
imp 8638 8647
all 8648
+ 142 7468
+ 127 7355
= 8650 8651
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
imp 527 8524
all 8659
imp 8660 89
imp 4494 8661
imp 8662 89
imp 8663 89
imp 446 8664
imp 8665 89
imp 8666 8532
imp 8658 8667
all 8668
all 8669
spec 1149 127 2053
spec 8670 5 8671
spec 8649 17 8672
spec 8630 1 8673
imp 6880 1036
+ 814 5
= 8676 142
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
imp 934 8681
imp 8682 89
imp 6885 8683
imp 8684 89
imp 8675 8685
imp 8686 89
+ 17 876
= 8688 8621
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
all 8693
imp 8694 89
imp 8687 8695
= 1 142
imp 954 8697
= 1057 394
imp 8699 89
all 8700
imp 8701 89
imp 8702 89
imp 409 8703
imp 8704 89
imp 255 8705
imp 8706 89
imp 8698 8707
imp 8708 89
= 794 3465
imp 8710 89
all 8711
imp 8712 89
imp 8713 89
all 8714
imp 8715 89
imp 8709 8716
all 8717
spec 1184 17 2053
spec 8718 127 8719
spec 8696 5 8720
mp 1204 8721 2053
mp 8620 8674 8722
mp 1144 8723 2053
mp 1136 8612 8724
intro 8725
intro 8726
gen 8727
gen 8728
gen 8729
gen 8730
mp 1218 8582 8731
intro 8732
imp 984 89
all 8734
= 991 394
imp 8736 89
imp 453 8737
imp 8738 89
imp 8739 89
all 8740
imp 8741 89
imp 255 8742
imp 8743 89
imp 1151 8744
imp 8745 89
imp 8746 89
all 8747
imp 8748 89
spec 1159 17 2053
spec 8749 5 8750
= 748 6365
imp 8752 89
all 8753
imp 8754 89
imp 8755 89
all 8756
imp 8757 89
spec 8756 1 2053
+ 5 70
+ 127 6341
= 8760 8761
spec 1176 0 2053
= 794 1
+ 163 17
= 8765 1
* 127 0
+ 142 8767
= 1 8768
= 8768 1
+ 127 0
add0 127
law 8772
= 8768 143
refl 8761
law 8775
subst 8774 6341 0 6343 8776
subst 8770 8771 127 8773 8777
subst 8769 8761 127 8778 8776
= 5 127
imp 953 8780
= 184 127
imp 8782 89
all 8783
imp 8784 89
+ 268 17
= 8786 142
imp 8787 89
all 8788
imp 8789 89
imp 8790 89
imp 8785 8791
imp 8792 89
imp 523 8793
imp 8794 89
imp 8781 8795
imp 8796 89
imp 1186 954
= 162 394
imp 8799 89
imp 934 8800
imp 8801 89
imp 8802 89
all 8803
imp 8804 89
imp 389 8805
imp 8806 89
imp 8798 8807
imp 8808 89
imp 1186 8697
+ 749 5
= 8811 394
imp 8812 89
all 8813
imp 8814 89
imp 8815 89
imp 959 8816
imp 8817 89
imp 389 8818
imp 8819 89
imp 8810 8820
imp 8821 89
imp 8822 974
imp 8809 8823
imp 6880 954
+ 7072 1
= 8826 542
imp 8827 89
imp 2139 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
imp 6885 8833
imp 8834 89
imp 8825 8835
imp 8836 89
imp 6880 5502
= 8676 542
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
imp 934 8843
imp 8844 89
imp 6885 8845
imp 8846 89
imp 8838 8847
imp 8848 89
imp 8849 936
imp 8837 8850
all 8851
= 960 549
imp 8853 89
imp 959 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
imp 523 8859
imp 8860 89
imp 955 8861
imp 8862 89
= 1 542
imp 953 8864
= 1038 549
imp 8866 89
all 8867
imp 8868 89
imp 8869 89
imp 453 8870
imp 8871 89
imp 523 8872
imp 8873 89
imp 8865 8874
imp 8875 89
= 991 542
imp 8876 8877
imp 8863 8878
all 8879
all 8880
spec 1172 127 2053
spec 8881 17 8882
spec 8852 1 8883
spec 8824 5 8884
mp 984 8885 2053
mp 8797 8886 2053
subst 8766 127 8761 8779 8887
+ 6157 5
= 1 8765
= 8765 42
refl 1057
law 8892
subst 8891 70 6157 6161 8893
subst 8890 1057 8889 8894 8893
+ 5 6157
= 25 42
spec 15 5 2053
spec 8897 6157 8898
= 794 25
refl 8760
law 8901
subst 8900 70 6157 6161 8902
subst 8764 8896 8889 8899 8903
subst 8764 8889 1057 8895 8904
subst 8764 1057 8761 8888 8905
mp 8762 8763 8906
intro 8907
mp 1178 8759 8908
intro 8909
mp 8758 2053 8910
intro 8911
gen 8912
mp 8735 8751 8913
intro 8914
dne 8915
intro 8916
gen 8917
gen 8918
gen 8919
mp 1185 8733 8920
intro 8921
= 6859 394
imp 8923 89
imp 934 8924
imp 8925 89
imp 8926 89
all 8927
imp 8928 89
imp 389 8929
imp 8930 89
imp 6858 8931
imp 8932 89
imp 8822 964
imp 8933 8934
imp 389 8935
imp 8849 939
imp 8837 8937
imp 6885 8938
all 8939
imp 8877 89
imp 453 8941
imp 8942 89
imp 8876 8943
imp 8863 8944
imp 523 8945
all 8946
all 8947
spec 1166 127 2053
spec 8948 17 8949
spec 8940 5 8950
spec 8936 1 8951
mp 523 8952 8428
mp 971 8953 2053
mp 1049 8954 2053
mp 992 2053 2053
intro 8956
intro 8957
mp 994 8955 8958
intro 8959
dne 8960
mp 992 2053 8961
intro 8962
= 475 1
mp 1037 2053 2053
intro 8965
intro 8966
mp 1048 2053 8967
intro 8968
dne 8969
mp 953 8970 2053
spec 3 1 2053
= 475 13
= 378 1
spec 49 5 2053
= 378 6157
subst 8976 17 0 2053 6056
subst 8974 1302 0 8975 8977
refl 991
law 8979
subst 8973 69 0 8978 8980
subst 8964 2 1 8972 8981
subst 8964 1 127 8971 8982
mp 992 2053 8983
intro 8984
mp 1242 8963 8985
intro 8986
dne 8987
intro 8988
intro 8989
gen 8990
gen 8991
gen 8992
gen 8993
mp 1173 8922 8994
intro 8995
mp 968 2053 2053
intro 8997
intro 8998
mp 970 2053 8999
intro 9000
dne 9001
mp 523 9002 2053
= 475 142
imp 9004 89
imp 1192 9005
imp 9006 89
= 1193 394
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
imp 1192 9012
imp 9013 89
imp 924 9009
imp 9015 89
+ 4299 1
= 9017 542
imp 9018 89
imp 2139 9019
imp 9020 89
imp 1187 89
imp 3281 9022
+ 925 5
= 9024 394
imp 9025 89
imp 541 9026
imp 9027 89
+ 4299 17
= 9029 542
imp 9030 89
imp 1740 9031
imp 9032 89
= 6886 542
imp 9034 89
imp 2139 9035
imp 9036 89
= 142 5
imp 9038 942
imp 9039 89
imp 9037 9040
imp 9033 9041
+ 6851 127
= 9043 549
imp 9044 89
imp 3347 9045
imp 9046 89
= 6910 549
imp 9048 89
imp 2297 9049
imp 9050 89
= 394 5
imp 3281 89
imp 9052 9053
imp 9054 89
imp 9051 9055
imp 9047 9056
all 9057
+ 6875 17
= 9059 720
imp 9060 89
imp 1966 9061
imp 9062 89
= 7528 720
imp 9064 89
imp 3715 9065
imp 9066 89
= 542 5
imp 9068 942
imp 9069 89
imp 9067 9070
imp 9063 9071
all 9072
all 9073
+ 7336 17
= 9075 1625
imp 9076 89
imp 2202 9077
imp 9078 89
= 7556 1625
imp 9080 89
imp 7555 9081
imp 9082 89
imp 9083 944
imp 9079 9084
all 9085
all 9086
all 9087
= 926 1759
imp 9089 89
imp 924 9090
imp 9091 89
= 935 1759
imp 9093 89
imp 934 9094
imp 9095 89
imp 9096 944
imp 9092 9097
all 9098
all 9099
all 9100
all 9101
spec 951 394 2053
spec 9102 142 9103
spec 9088 127 9104
spec 9074 5 9105
spec 9058 1 9106
spec 9042 17 9107
mp 9028 9108 2053
mp 9016 9109 2053
mp 1187 2053 2053
intro 9111
intro 9112
mp 9023 9110 9113
intro 9114
dne 9115
subst 9021 5 17 9116 2053
intro 9117
mp 924 2053 2053
mp 9008 9119 2053
intro 9120
mp 9016 9118 9121
mp 930 2053 9122
intro 9123
gen 9124
mp 9010 2053 9125
intro 9126
dne 9127
intro 9128
mp 9011 2053 2053
intro 9130
intro 9131
mp 9013 2053 9132
intro 9133
dne 9134
mp 9011 9129 9135
intro 9136
mp 1192 2053 2053
intro 9138
intro 9139
mp 9013 2053 9140
intro 9141
dne 9142
mp 1192 9137 9143
intro 9144
imp 1186 8477
imp 389 9014
imp 9147 89
imp 9146 9148
mp 9147 2053 2053
intro 9150
intro 9151
mp 9149 2053 9152
intro 9153
dne 9154
mp 389 9155 2053
mp 9014 9145 9156
intro 9157
mp 961 2053 2053
intro 9159
intro 9160
mp 963 2053 9161
intro 9162
dne 9163
mp 961 9158 9164
intro 9165
mp 959 2053 2053
intro 9167
intro 9168
mp 963 2053 9169
intro 9170
dne 9171
mp 959 9166 9172
intro 9173
mp 964 9174 2053
mp 9007 2053 9175
intro 9176
gen 9177
mp 966 9003 9178
intro 9179
dne 9180
intro 9181
intro 9182
intro 9183
gen 9184
gen 9185
gen 9186
gen 9187
mp 1167 8996 9188
intro 9189
= 991 142
imp 9191 89
imp 453 9192
imp 9193 89
imp 9194 89
all 9195
imp 9196 89
imp 9197 89
all 9198
imp 9199 89
imp 259 9200
spec 1034 5 2053
spec 9201 1 9202
mp 259 9203 6331
imp 8735 89
imp 1186 206
imp 939 89
all 9207
imp 9208 89
imp 389 9209
imp 9210 89
imp 9206 9211
imp 9212 89
imp 9213 89
all 9214
imp 9215 89
spec 9214 5 2053
imp 964 8933
imp 939 8837
all 9219
imp 8943 8863
all 9221
all 9222
spec 999 127 2053
spec 9223 17 9224
spec 9220 5 9225
spec 9218 1 9226
mp 995 9227 2053
mp 971 9217 9228
intro 9229
mp 9216 2053 9230
intro 9231
gen 9232
mp 1028 2053 9233
intro 9234
dne 9235
mp 9205 2053 9236
intro 9237
gen 9238
mp 1031 9204 9239
intro 9240
dne 9241
mp 1158 2053 9242
intro 9243
imp 206 1292
* 5 0
+ 9246 1
= 9247 17
imp 9248 89
imp 409 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
imp 259 9254
imp 9255 89
imp 9245 9256
imp 9257 89
spec 1156 0 2053
intro 6327
mp 9245 2053 9260
imp 259 6319
spec 204 0 2053
spec 9262 1 9263
mp 259 9264 2053
mp 6318 9265 6251
intro 9266
dne 9267
intro 9268
mp 9255 9261 9269
intro 9270
mp 9258 9259 9271
intro 9272
mp 1158 2053 9273
intro 9274
mp 207 9244 9275
intro 9276
dne 9277
gen 9278
gen 9279
mp 1160 9190 9280
intro 9281
+ 127 69
+ 0 70
= 9283 9284
imp 9285 89
all 9286
imp 9287 89
imp 9288 89
all 9289
imp 9290 89
spec 808 1 2053
spec 807 5 9292
= 904 9284
imp 9294 89
all 9295
imp 9296 89
imp 9297 89
all 9298
imp 9299 89
= 9283 1421
imp 9301 89
all 9302
imp 9303 89
imp 9304 89
all 9305
imp 9306 89
+ 142 163
= 9308 3165
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
= 1412 6557
imp 9316 89
all 9317
imp 9318 89
imp 9319 89
all 9320
imp 9321 89
= 9308 6557
imp 9323 89
all 9324
imp 9325 89
imp 9326 89
all 9327
imp 9328 89
imp 9322 9329
imp 9315 9330
+ 394 747
= 9332 759
imp 9333 89
all 9334
imp 9335 89
imp 9336 89
all 9337
imp 9338 89
= 9332 750
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
all 9344
imp 9345 89
imp 757 9346
imp 9339 9347
all 9348
spec 1116 1 2053
spec 1115 5 9350
spec 9349 17 9351
spec 9331 0 9352
= 794 3165
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
all 9358
imp 9359 89
imp 9322 9360
spec 769 1 2053
spec 768 17 9362
spec 9361 5 9363
+ 394 876
= 9365 6528
imp 9366 89
all 9367
imp 9368 89
imp 9369 89
all 9370
imp 9371 89
imp 9372 9322
imp 5990 9373
= 268 542
imp 9375 89
all 9376
imp 9377 89
+ 127 6411
+ 17 6413
= 9379 9380
imp 9381 89
all 9382
imp 9383 89
imp 9384 89
all 9385
imp 9386 89
imp 9387 757
imp 9378 9388
all 9389
spec 1125 127 6574
spec 9390 17 9391
spec 9374 5 9392
mp 1133 2053 2053
intro 9394
intro 9395
mp 1135 2053 9396
intro 9397
dne 9398
mp 527 2053 2053
intro 9400
intro 9401
mp 1132 9399 9402
intro 9403
dne 9404
mp 527 9393 9405
mp 831 9406 2053
mp 912 9364 9407
mp 9307 9353 9408
spec 843 1 2053
spec 842 17 9410
mp 446 2053 2053
intro 9412
intro 9413
mp 1135 2053 9414
intro 9415
dne 9416
mp 446 9411 9417
mp 9300 9409 9418
mp 9291 9293 9419
mp 298 2053 9420
mp 527 2053 9405
imp 1259 446
imp 398 9423
all 9424
imp 9425 89
imp 5990 9426
imp 9427 89
imp 9428 89
imp 1321 9429
mp 9428 2053 2053
intro 9431
intro 9432
mp 9430 2053 9433
intro 9434
dne 9435
mp 9425 2053 2053
intro 9437
intro 9438
mp 9427 9436 9439
intro 9440
dne 9441
spec 9424 1 9442
= 1420 9284
imp 9444 89
all 9445
imp 9446 89
imp 9447 89
all 9448
imp 9449 89
spec 807 127 9292
imp 9322 6564
imp 3172 9452
= 3211 750
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 757 9460
imp 6399 9461
all 9462
spec 1115 127 9350
spec 9463 17 9464
spec 9453 0 9465
= 904 2022
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
all 9471
imp 9472 89
spec 9361 127 9363
= 70 542
imp 9475 89
all 9476
imp 9477 89
= 8631 9380
imp 9479 89
all 9480
imp 9481 89
imp 9482 89
all 9483
imp 9484 89
imp 9485 9322
imp 9478 9486
= 268 549
imp 9488 89
all 9489
imp 9490 89
+ 127 7468
+ 17 7355
= 9492 9493
imp 9494 89
all 9495
imp 9496 89
imp 9497 89
all 9498
imp 9499 89
imp 9500 757
imp 9491 9501
all 9502
spec 1125 142 6574
spec 9503 17 9504
spec 9487 127 9505
mp 398 9506 2053
+ 142 878
= 9365 9508
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
all 9513
imp 9514 89
+ 542 6411
= 9516 9380
imp 9517 89
all 9518
imp 9519 89
imp 9520 89
all 9521
imp 9522 89
+ 17 6411
+ 542 6413
= 9524 9525
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
all 9530
imp 9531 89
imp 9523 9532
+ 17 7468
= 9534 8651
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
all 9539
imp 9540 89
imp 9500 9541
all 9542
spec 769 142 2053
spec 9543 127 9544
spec 9533 17 9545
mp 9515 9546 2053
mp 8628 9507 9547
mp 9473 9474 9548
mp 1428 9466 9549
mp 446 9411 2053
mp 9300 9550 9551
mp 9450 9451 9552
mp 527 9443 9553
mp 398 9554 2053
intro 9555
intro 9556
gen 9557
mp 1138 9422 9558
intro 9559
mp 1141 9421 9560
intro 9561
intro 9562
intro 9563
gen 9564
gen 9565
gen 9566
gen 9567
mp 1150 9282 9568
intro 9569
+ 142 6413
= 8631 9571
imp 9572 89
all 9573
imp 9574 89
imp 9575 89
all 9576
imp 9577 89
+ 542 7468
+ 394 7355
= 9579 9580
imp 9581 89
all 9582
imp 9583 89
imp 9584 89
all 9585
imp 9586 89
* 549 378
+ 394 9588
= 9589 9571
imp 9590 89
all 9591
imp 9592 89
spec 9585 69 2053
* 542 69
+ 142 9595
+ 127 7018
= 9596 9597
spec 9591 70 2053
= 9589 1
+ 142 4333
* 6836 17
+ 394 9602
= 9603 1
+ 394 4332
= 9605 1
= 877 1
+ 127 4335
* 6836 5
+ 142 9609
= 9610 1
* 1 7000
+ 9612 127
* 549 163
+ 142 9614
= 1 9615
= 9615 1
+ 127 9612
+ 1 142
= 143 9619
spec 15 127 2053
spec 9620 9612 9621
= 9615 143
= 9614 1
* 542 6157
* 549 6983
= 9626 1
* 1 4332
* 5 6836
= 9629 59
spec 7439 17 7440
refl 9628
law 9632
subst 9630 4332 7000 9631 9633
* 6991 17
* 7413 1
* 5 6413
= 9636 9637
spec 85 542 8168
spec 9638 17 9639
* 878 17
* 6411 127
= 9642 6046
spec 7439 1 7440
refl 9641
law 9645
subst 9643 878 6991 9644 9646
= 1 9642
spec 7472 1 7473
spec 7022 17 9649
subst 9648 9641 9625 9650 9646
subst 9627 9641 9635 9647 9651
subst 9627 9635 9628 9640 9652
subst 9627 9628 9612 9634 9653
= 9614 6413
refl 7018
law 9656
subst 9655 70 6157 6161 9657
subst 9624 9625 9612 9654 9658
refl 9597
law 9660
subst 9623 7018 9612 9659 9661
subst 9617 9618 9613 9622 9662
subst 9616 9597 9613 9663 9661
= 9610 143
= 9609 1
* 127 549
* 9667 5
= 9668 1
* 17 6991
* 127 7413
= 9671 1
* 6157 542
spec 8194 542 8195
* 70 542
* 163 549
= 9676 7423
refl 9675
law 9678
subst 9677 70 6157 6161 9679
= 1 9676
spec 7006 542 8203
subst 9681 9675 9670 9682 9679
subst 9672 9675 9673 9680 9683
subst 9672 9673 9612 9674 9684
* 127 6411
= 9686 268
refl 7002
law 9688
subst 9687 878 6991 9644 9689
* 9667 1
* 127 6413
= 9691 9692
spec 7369 542 7370
spec 9693 1 9694
subst 9669 7002 9670 9690 9695
subst 9669 9670 9612 9685 9696
= 9609 64
refl 4335
law 9699
subst 9698 4332 7000 9631 9700
subst 9666 7001 9612 9697 9701
refl 9608
law 9703
subst 9665 4335 9612 9702 9704
subst 9611 9618 9613 9622 9705
subst 9611 9613 9597 9664 9706
+ 142 64
= 877 9708
= 1 6836
refl 4332
law 9711
subst 9710 4332 394 2053 9712
refl 824
law 9714
subst 9709 394 4332 9713 9715
subst 9607 9608 9597 9707 9716
subst 9606 824 9597 9717 2053
+ 394 6157
= 9603 9719
refl 9601
law 9721
subst 9720 4332 394 2053 9722
subst 9604 823 9597 9718 9723
* 5 7000
+ 9725 142
= 1 9603
+ 142 9725
+ 1 394
= 2062 9729
spec 15 142 2053
spec 9730 9725 9731
= 9603 2062
= 9602 1
* 7000 5
* 9667 17
= 9736 1
* 17 7162
* 127 7185
= 9739 1
* 6045 542
= 8187 8208
spec 7007 17 7008
spec 9742 542 9743
* 69 542
* 378 549
= 9746 7423
refl 9745
law 9748
subst 9747 69 6045 6049 9749
= 1 9746
= 1233 8147
spec 7369 5 7370
spec 9752 542 9753
subst 9751 9745 9738 9754 9749
subst 9740 9745 9741 9750 9755
subst 9740 9741 9725 9744 9756
* 17 876
* 127 7328
= 9759 268
refl 9758
law 9761
subst 9760 876 7162 7441 9762
spec 9693 5 9694
subst 9737 9758 9738 9763 9764
subst 9737 9738 9725 9757 9765
= 9602 6157
refl 4333
law 9768
subst 9767 4332 7000 9631 9769
subst 9734 9735 9725 9766 9770
subst 9733 4333 9725 9771 9722
subst 9604 9728 9726 9732 9772
subst 9727 9601 9726 9773 9722
= 9589 2062
= 9588 1
* 542 6045
* 549 1279
= 9778 1
* 5 4332
* 17 6836
= 9781 70
refl 9780
law 9783
subst 9782 4332 7000 9631 9784
* 7162 17
spec 7455 17 7456
* 876 17
* 7328 127
= 9789 6046
refl 9788
law 9791
subst 9790 876 7162 7441 9792
= 1 9789
spec 7467 17 7474
subst 9794 9788 9777 9795 9792
subst 9779 9788 9786 9793 9796
subst 9779 9786 9780 9787 9797
subst 9779 9780 9725 9785 9798
= 9588 6413
refl 9595
law 9801
subst 9800 69 6045 6049 9802
subst 9776 9777 9725 9799 9803
refl 9596
law 9805
subst 9775 9595 9725 9804 9806
subst 9600 9728 9726 9732 9807
subst 9600 9726 9601 9774 9808
subst 9600 9601 9597 9724 9809
mp 9598 9599 9810
intro 9811
mp 9593 9594 9812
intro 9813
mp 9587 2053 9814
intro 9815
gen 9816
mp 827 2053 9817
intro 9818
dne 9819
mp 9578 2053 9820
intro 9821
gen 9822
mp 830 2053 9823
intro 9824
dne 9825
mp 886 2053 9826
intro 9827
gen 9828
mp 1120 2053 9829
intro 9830
dne 9831
intro 9832
intro 9833
gen 9834
gen 9835
gen 9836
gen 9837
mp 1127 9570 9838
intro 9839
= 9365 879
imp 9841 89
all 9842
imp 9843 89
imp 9844 89
all 9845
imp 9846 89
= 9516 9571
imp 9848 89
all 9849
imp 9850 89
imp 9851 89
all 9852
imp 9853 89
+ 549 7468
= 9855 9580
imp 9856 89
all 9857
imp 9858 89
imp 9859 89
all 9860
imp 9861 89
+ 720 7381
* 1625 1
+ 542 9864
= 9863 9865
imp 9866 89
all 9867
imp 9868 89
imp 9869 89
all 9870
imp 9871 89
* 720 148
+ 549 9873
= 9874 9580
imp 9875 89
all 9876
imp 9877 89
spec 9870 150 2053
* 549 150
+ 542 9880
* 549 25
+ 142 9882
= 9881 9883
spec 9876 25 2053
= 9874 1
+ 542 6836
+ 9887 6411
* 720 142
+ 549 9889
+ 9890 7421
= 9891 1
+ 394 7328
+ 9893 6411
+ 542 7336
+ 9895 7421
= 9896 1
+ 8631 7328
+ 542 7421
+ 9899 7336
= 9900 1
+ 9571 7328
+ 394 7468
+ 9903 7336
= 9904 1
+ 7185 142
+ 7423 9906
* 720 150
+ 394 9908
= 1 9909
= 9909 1
+ 7423 7185
+ 142 9912
* 5 720
+ 9914 7347
+ 394 9915
= 9916 1
+ 142 7185
+ 7423 9918
+ 394 7347
+ 9914 9920
+ 9914 1
= 9921 9922
spec 9730 7185 9731
refl 9919
law 9925
subst 9923 9918 9906 9924 9926
+ 394 9922
+ 9914 2062
= 9928 9929
+ 542 8
+ 5 3598
= 9931 9932
all 9933
spec 34 142 2053
spec 9934 7423 9935
spec 9930 7185 9936
subst 9917 9919 9907 9927 9937
= 9909 2062
= 9908 1
* 549 42
+ 5 127
* 720 9942
= 9943 1
+ 6413 7328
+ 7468 7336
= 9946 1
+ 7423 7328
+ 9914 7336
= 9949 9922
refl 9948
law 9951
subst 9950 7328 7185 7374 9952
+ 1 7336
= 9946 9954
spec 7357 1 7358
refl 9945
law 9957
subst 9955 6413 7423 9956 9958
subst 9947 9948 9912 9953 9959
* 720 8
+ 7468 7355
= 9961 9962
* 1625 8
+ 7381 9864
= 9964 9965
all 9966
spec 74 549 2053
spec 9967 1 9968
spec 9963 17 9969
subst 9944 9945 9912 9960 9970
= 9908 7355
spec 3067 1 3068
refl 9882
law 9974
subst 9972 25 42 9973 9975
subst 9940 9941 9912 9971 9976
refl 9883
law 9978
subst 9939 9882 9912 9977 9979
subst 9911 9913 9907 9938 9980
subst 9910 9883 9907 9981 9979
+ 7423 142
+ 9983 7185
+ 9914 394
+ 9985 7347
= 9986 1
+ 9985 1
= 9988 9929
+ 7248 5
+ 9990 1
+ 7248 8
= 9991 9992
all 9993
spec 23 7423 2053
spec 9994 142 9995
spec 9989 7185 9996
subst 9987 9919 9907 9927 9997
+ 9983 7328
+ 9985 7336
= 10000 9988
refl 9999
law 10002
subst 10001 7328 7185 7374 10003
= 9904 9954
= 9903 1
+ 142 7423
spec 9730 7423 9731
= 9903 2062
refl 9571
law 10010
subst 10009 6413 7423 9956 10011
subst 10006 10007 9983 10008 10012
refl 9902
law 10014
subst 10005 9571 9983 10013 10015
subst 9905 9999 9984 10004 10016
subst 9905 9984 9907 9998 10017
subst 9905 9907 9883 9982 10018
= 9900 9954
refl 9898
law 10021
subst 10020 8631 9571 2053 10022
subst 9901 9902 9883 10019 10023
+ 7185 394
+ 7413 10025
= 1 9900
+ 7413 394
+ 10028 7185
+ 7218 542
+ 10030 7347
= 10031 1
+ 394 7185
+ 7413 10033
+ 542 7347
+ 7218 10035
+ 7218 1
= 10036 10037
+ 1 542
= 3598 10039
spec 15 394 2053
spec 10040 7185 10041
refl 10034
law 10043
subst 10038 10033 10025 10042 10044
+ 10030 1
+ 7218 3598
= 10046 10047
* 127 1625
+ 10049 5
+ 10050 1
+ 10049 8
= 10051 10052
all 10053
spec 23 7413 2053
spec 10054 394 10055
spec 10048 7185 10056
subst 10032 10034 10026 10045 10057
+ 10028 7328
+ 10030 7336
= 10060 10046
refl 10059
law 10062
subst 10061 7328 7185 7374 10063
= 9899 1
+ 394 7413
spec 10040 7413 10041
= 9899 3598
refl 8631
law 10069
subst 10068 6411 7413 7425 10070
subst 10065 10066 10028 10067 10071
subst 10020 8631 10028 10072 10022
subst 9901 10059 10029 10064 10073
subst 9901 10029 10026 10058 10074
subst 10027 9898 10026 10075 10022
+ 10025 7413
+ 7347 542
+ 10078 7218
= 10079 1
+ 7185 10028
+ 7347 10037
+ 7347 1
+ 7218 10083
= 10082 10084
* 142 1625
+ 10086 8
+ 10086 1
+ 5 10088
= 10087 10089
all 10090
spec 34 7185 2053
spec 10091 7413 10092
spec 10085 394 10093
+ 7185 10066
+ 542 7218
+ 7347 10096
= 10097 10083
refl 10095
law 10099
subst 10098 10066 10028 10067 10100
+ 10078 1
+ 7347 3598
= 10102 10103
+ 10086 5
+ 10105 1
= 10106 10087
all 10107
spec 23 7185 2053
spec 10108 394 10109
spec 10104 7413 10110
subst 10080 10095 10081 10101 10111
subst 10080 10081 10026 10094 10112
+ 10025 6411
+ 10078 7421
= 10115 10102
refl 10114
law 10117
subst 10116 6411 7413 7425 10118
+ 1 7421
= 9896 10120
= 9895 1
= 9895 3598
refl 9893
law 10124
subst 10123 7328 7185 7374 10125
subst 10122 10033 10025 10042 10126
refl 9894
law 10128
subst 10121 9893 10025 10127 10129
subst 9897 10114 10077 10119 10130
subst 9897 10077 10026 10113 10131
subst 9897 10026 9898 10076 10132
subst 9897 9898 9883 10024 10133
= 9891 10120
refl 9888
law 10136
subst 10135 9887 9893 2053 10137
subst 9892 9894 9883 10134 10138
+ 9667 542
+ 7413 10140
= 1 9891
+ 10140 7413
* 142 720
+ 10144 549
+ 10145 7218
= 10146 1
+ 7413 542
+ 9667 10148
+ 10144 10037
+ 10144 1
+ 7218 10151
= 10150 10152
* 394 1625
+ 10154 8
+ 10154 1
+ 5 10156
= 10155 10157
all 10158
spec 34 9667 2053
spec 10159 7413 10160
spec 10153 542 10161
+ 542 7413
+ 9667 10163
+ 549 7218
+ 10144 10165
= 10166 10151
+ 1 549
= 3631 10168
spec 15 542 2053
spec 10169 7413 10170
refl 10164
law 10172
subst 10167 10163 10148 10171 10173
+ 10145 1
+ 10144 3631
= 10175 10176
+ 10154 5
+ 10178 1
= 10179 10155
all 10180
spec 23 9667 2053
spec 10181 542 10182
spec 10177 7413 10183
subst 10147 10164 10149 10174 10184
subst 10147 10149 10141 10162 10185
+ 10140 6411
+ 10145 7421
= 10188 10175
refl 10187
law 10190
subst 10189 6411 7413 7425 10191
= 9890 1
+ 542 9667
spec 10169 9667 10170
= 9890 3631
spec 7357 127 7358
refl 9887
law 10198
subst 10196 6836 9667 10197 10199
subst 10193 10194 10140 10195 10200
subst 10135 9887 10140 10201 10137
subst 9892 10187 10143 10192 10202
subst 9892 10143 10141 10186 10203
subst 10142 9888 10141 10204 10137
+ 7413 9667
+ 542 10206
+ 7218 10144
+ 549 10208
= 10209 1
+ 7413 10194
+ 549 10144
+ 7218 10212
= 10213 10037
refl 10211
law 10215
subst 10214 10194 10140 10195 10216
+ 549 10037
+ 7218 3631
= 10218 10219
+ 720 8
+ 5 4263
= 10221 10222
all 10223
spec 34 542 2053
spec 10224 7413 10225
spec 10220 9667 10226
subst 10210 10211 10141 10217 10227
= 9874 3631
= 9873 1
* 549 9942
* 720 810
= 10232 1
+ 6411 6836
+ 7421 9889
= 10235 1
+ 7413 6836
+ 7218 9889
= 10238 10037
refl 10237
law 10240
subst 10239 6836 9667 10197 10241
+ 1 9889
= 10235 10243
refl 10234
law 10245
subst 10244 6411 7413 7425 10246
subst 10236 10237 10206 10242 10247
* 720 25
+ 7421 7355
= 10249 10250
spec 9967 5 9968
spec 10251 127 10252
subst 10233 10234 10206 10248 10253
= 9873 7355
spec 9620 5 9621
refl 9880
law 10257
subst 10255 150 9942 10256 10258
subst 10230 10231 10206 10254 10259
refl 9881
law 10261
subst 10229 9880 10206 10260 10262
subst 9886 10207 10141 10228 10263
subst 9886 10141 9888 10205 10264
subst 9886 9888 9883 10139 10265
mp 9884 9885 10266
intro 10267
mp 9878 9879 10268
intro 10269
mp 9872 2053 10270
intro 10271
gen 10272
mp 9574 2053 10273
intro 10274
dne 10275
mp 9862 2053 10276
intro 10277
gen 10278
mp 9577 2053 10279
intro 10280
dne 10281
mp 9854 2053 10282
intro 10283
gen 10284
mp 827 2053 10285
intro 10286
dne 10287
mp 9847 2053 10288
intro 10289
gen 10290
mp 830 2053 10291
intro 10292
dne 10293
intro 10294
intro 10295
gen 10296
gen 10297
gen 10298
gen 10299
mp 1117 9840 10300
intro 10301
mp 1079 2053 2053
intro 10303
intro 10304
mp 1081 2053 10305
intro 10306
dne 10307
mp 298 2053 2053
intro 10309
intro 10310
mp 1078 10308 10311
intro 10312
dne 10313
mp 298 2053 10314
mp 1081 2053 9414
intro 10316
dne 10317
mp 446 2053 10318
mp 1328 2053 2053
intro 10320
intro 10321
mp 1330 6811 10322
intro 10323
dne 10324
spec 1327 1 10325
mp 527 10326 2053
mp 446 10327 2053
intro 10328
intro 10329
gen 10330
mp 1085 10319 10331
intro 10332
mp 1088 10315 10333
intro 10334
intro 10335
gen 10336
gen 10337
gen 10338
mp 1095 10302 10339
intro 10340
imp 1049 89
all 10342
imp 10343 89
imp 8822 89
all 10345
imp 10346 89
spec 10345 1 2053
imp 964 8822
imp 939 8849
all 10350
imp 8943 8876
all 10352
all 10353
spec 1053 127 2053
spec 10354 17 10355
spec 10351 5 10356
spec 10349 1 10357
mp 995 10358 2053
mp 1049 10348 10359
intro 10360
mp 10347 2053 10361
intro 10362
gen 10363
mp 1028 2053 10364
intro 10365
dne 10366
mp 10344 2053 10367
intro 10368
gen 10369
mp 1031 9204 10370
intro 10371
dne 10372
mp 1071 2053 10373
intro 10374
= 5 5
imp 206 10376
+ 59 17
= 10378 17
imp 10379 89
all 10380
imp 10381 89
imp 10382 89
imp 201 10383
imp 10384 89
imp 259 10385
imp 10386 89
imp 10377 10387
imp 10388 89
spec 1069 5 2053
intro 6231
mp 10377 2053 10391
mp 10386 10392 9269
intro 10393
mp 10389 10390 10394
intro 10395
mp 1071 2053 10396
intro 10397
mp 207 10375 10398
intro 10399
dne 10400
gen 10401
gen 10402
mp 1073 10341 10403
intro 10404
spec 9262 17 9263
= 246 183
imp 10407 89
all 10408
imp 10409 89
imp 201 259
imp 10410 10411
imp 123 259
imp 255 10413
all 10414
spec 140 51 2053
spec 10415 208 10416
spec 10412 17 10417
imp 112 250
spec 190 0 2053
spec 10419 1 10420
mp 112 10421 6324
mp 250 10418 10422
mp 994 2053 8432
intro 10424
dne 10425
mp 453 10423 10426
mp 523 10406 10427
subst 1036 17 0 2053 3462
mp 8416 10428 10429
intro 10430
dne 10431
intro 10432
mp 1037 2053 10433
mp 453 2053 10426
spec 1040 5 2053
mp 994 2053 8958
intro 10437
dne 10438
mp 992 10436 10439
intro 10440
mp 1042 10435 10441
intro 10442
intro 10443
mp 1046 10434 10444
intro 10445
intro 10446
gen 10447
gen 10448
gen 10449
gen 10450
mp 1054 10405 10451
intro 10452
spec 367 1 2053
mp 259 10454 2053
imp 980 89
all 10456
imp 10457 89
imp 8742 89
all 10459
imp 10460 89
subst 1055 5 208 2053 6231
= 7 183
imp 10463 89
all 10464
imp 10465 89
* 183 1
+ 10467 5
= 10468 142
imp 10469 89
all 10470
imp 10471 89
imp 10472 89
imp 10466 10473
imp 10474 89
imp 10475 89
all 10476
spec 330 1 2053
spec 329 17 10478
* 313 5
+ 10480 1
= 10481 394
imp 10482 89
imp 8391 10483
imp 10484 89
imp 10485 89
all 10486
imp 10487 89
imp 10488 89
all 10489
imp 10490 89
= 7 593
imp 10492 89
all 10493
imp 10494 89
+ 598 1
= 10496 542
imp 10497 89
imp 10495 10498
imp 10499 89
imp 10500 89
all 10501
imp 10502 89
imp 10503 89
all 10504
imp 10505 89
spec 10504 1 2053
imp 616 10470
imp 10508 89
spec 10486 5 2053
mp 616 2053 2053
mp 10469 10511 2053
intro 10512
mp 10509 10510 10513
intro 10514
mp 10488 10507 10515
intro 10516
mp 10506 2053 10517
intro 10518
gen 10519
mp 10471 2053 10520
intro 10521
dne 10522
intro 10523
mp 10472 2053 2053
intro 10525
intro 10526
mp 10474 2053 10527
intro 10528
dne 10529
mp 10472 10524 10530
intro 10531
mp 10466 2053 2053
intro 10533
intro 10534
mp 10474 2053 10535
intro 10536
dne 10537
mp 10466 10532 10538
intro 10539
mp 10475 10540 2053
mp 10491 2053 10541
intro 10542
gen 10543
mp 10477 10479 10544
intro 10545
dne 10546
subst 10461 208 5 10462 10547
mp 10458 2053 10548
intro 10549
gen 10550
mp 211 10455 10551
intro 10552
dne 10553
intro 10554
gen 10555
gen 10556
mp 1035 10453 10557
intro 10558
mp 102 2053 8035
spec 92 1 2053
mp 92 2053 10561
gen 6189
mp 1019 10562 10563
intro 10564
mp 1022 10560 10565
intro 10566
gen 10567
mp 1026 10559 10568
intro 10569
= 161 1
= 161 749
= 935 127
imp 10573 89
imp 934 10574
imp 10575 89
imp 10576 89
all 10577
imp 10578 89
imp 389 10579
imp 10580 89
imp 9206 10581
imp 10582 89
= 162 127
imp 10584 89
imp 934 10585
imp 10586 89
imp 10587 89
all 10588
imp 10589 89
imp 389 10590
imp 10591 89
imp 8798 10592
imp 10593 89
imp 6880 953
+ 5705 1
= 10596 142
imp 10597 89
imp 2139 10598
imp 10599 89
imp 10600 89
all 10601
imp 10602 89
imp 6885 10603
imp 10604 89
imp 10595 10605
imp 10606 89
= 6886 142
imp 10608 89
imp 2139 10609
imp 10610 89
imp 10611 89
all 10612
imp 10613 89
imp 6885 10614
imp 10615 89
imp 6881 10616
imp 10617 89
imp 10618 941
imp 10607 10619
imp 6904 954
+ 4332 1
= 10622 394
imp 10623 89
imp 2297 10624
imp 10625 89
imp 10626 89
all 10627
imp 10628 89
imp 6909 10629
imp 10630 89
imp 10621 10631
imp 10632 89
= 6910 394
imp 10634 89
imp 2297 10635
imp 10636 89
imp 10637 89
all 10638
imp 10639 89
imp 6909 10640
imp 10641 89
imp 6905 10642
imp 10643 89
imp 10644 119
imp 10633 10645
all 10646
= 960 542
imp 10648 89
imp 959 10649
imp 10650 89
imp 10651 89
all 10652
imp 10653 89
imp 523 10654
imp 10655 89
imp 955 10656
imp 10657 89
= 973 542
imp 10659 89
imp 959 10660
imp 10661 89
imp 10662 89
all 10663
imp 10664 89
imp 523 10665
imp 10666 89
imp 972 10667
imp 10668 89
imp 10669 119
imp 10658 10670
all 10671
all 10672
spec 989 17 2053
spec 10673 127 10674
spec 10647 5 10675
spec 10620 1 10676
mp 10594 10677 2053
+ 268 0
= 10679 17
imp 10680 89
imp 389 10681
imp 10682 89
= 8826 142
imp 10684 89
imp 2139 10685
imp 10686 89
imp 10687 89
all 10688
imp 10689 89
imp 6885 10690
imp 10691 89
imp 8825 10692
imp 10693 89
imp 10576 10694
imp 10611 10633
all 10696
imp 8739 10658
all 10698
all 10699
spec 999 17 2053
spec 10700 127 10701
spec 10697 1 10702
spec 10695 0 10703
= 0 127
imp 10705 89
spec 6321 127 6322
spec 112 127 2053
mp 2920 10707 10708
subst 206 0 127 2053 6327
mp 1186 2053 10710
intro 10711
mp 10706 10709 10712
mp 389 2053 10713
+ 747 0
= 10715 1
subst 7983 268 6046 8173 7985
+ 6046 0
add0 6046
law 10719
= 10715 6757
refl 10679
law 10722
subst 10721 268 6046 8173 10723
subst 10716 10718 6046 10720 10724
subst 10716 6046 268 10717 10725
subst 10716 268 17 2053 10726
mp 10680 10714 10727
intro 10728
mp 10683 10704 10729
mp 10583 10678 10730
refl 163
law 10732
subst 10572 5 1 10731 10733
subst 10571 268 17 2053 10734
mp 8058 2053 10735
intro 10736
* 0 17
= 10738 1
= 1302 1
= 1302 64
refl 127
law 10742
subst 8697 127 0 2053 10743
subst 10741 0 127 10744 6272
subst 10740 268 17 2053 10745
subst 6270 48 0 6269 6272
subst 10739 0 48 10747 8975
subst 10739 48 17 10746 10748
= 161 6157
subst 10750 127 0 2053 10733
subst 10571 1302 17 10749 10751
mp 8058 2053 10752
intro 10753
mp 7972 10737 10754
intro 10755
dne 10756
mp 8058 2053 10757
intro 10758
gen 10759
mp 271 2053 10760
intro 10761
dne 10762
intro 10763
intro 10764
gen 10765
gen 10766
gen 10767
mp 1016 10570 10768
intro 10769
mp 955 2053 10433
spec 965 1 2053
mp 995 10772 2053
intro 10773
intro 10774
mp 968 10771 10775
intro 10776
intro 10777
gen 10778
gen 10779
gen 10780
gen 10781
mp 1000 10770 10782
intro 10783
mp 523 9002 8428
mp 8806 2053 2053
intro 10786
intro 10787
mp 8808 2053 10788
intro 10789
dne 10790
mp 389 10791 10713
= 127 17
imp 10793 202
= 10596 542
imp 10795 89
imp 2139 10796
imp 10797 89
= 142 127
imp 10799 942
imp 10800 89
imp 10798 10801
imp 9033 10802
spec 9058 17 9106
spec 10803 1 10804
mp 9028 10805 2053
mp 8802 10806 2053
mp 10793 2053 2053
intro 10808
intro 10809
mp 10794 10807 10810
intro 10811
dne 10812
intro 10813
mp 8799 2053 2053
intro 10815
intro 10816
mp 8801 2053 10817
intro 10818
dne 10819
mp 8799 10814 10820
intro 10821
mp 934 2053 2053
intro 10823
intro 10824
mp 8801 2053 10825
intro 10826
dne 10827
mp 934 10822 10828
intro 10829
mp 8802 10830 2053
mp 10793 2053 10831
intro 10832
gen 10833
mp 8804 10792 10834
intro 10835
dne 10836
intro 10837
mp 961 10838 9164
intro 10839
mp 959 10840 9172
intro 10841
mp 964 10842 2053
mp 37 2053 10843
intro 10844
gen 10845
mp 966 10785 10846
intro 10847
dne 10848
mp 119 2053 10849
intro 10850
mp 972 2053 2053
intro 10852
intro 10853
mp 983 2053 10854
intro 10855
dne 10856
mp 953 10857 2053
subst 2949 1 0 10858 3034
mp 955 2053 2053
intro 10860
intro 10861
mp 970 2053 10862
intro 10863
dne 10864
mp 953 10865 2053
subst 941 0 1 10859 10866
mp 119 2053 10867
intro 10868
mp 1242 10851 10869
intro 10870
dne 10871
intro 10872
intro 10873
gen 10874
gen 10875
gen 10876
gen 10877
mp 990 10784 10878
intro 10879
spec 367 142 2053
= 246 313
imp 10882 89
all 10883
imp 10884 89
= 246 591
imp 10886 89
all 10887
imp 10888 89
imp 3110 259
imp 10889 10890
spec 10415 183 10416
spec 10891 142 10892
spec 10419 17 10420
mp 8421 10894 8423
mp 10885 10893 10895
intro 9119
intro 10897
mp 929 2053 10898
intro 10899
dne 10900
mp 924 10896 10901
mp 6885 10881 10902
= 142 17
imp 940 89
imp 10904 10905
imp 10906 89
= 592 6
imp 10908 89
all 10909
imp 10910 89
* 208 142
+ 10912 127
= 10913 542
imp 10914 89
imp 10911 10915
imp 10916 89
* 208 17
+ 10918 5
= 10919 542
imp 10920 89
imp 188 10921
imp 10922 89
= 128 394
imp 10924 89
all 10925
imp 10926 89
= 2062 127
imp 10928 89
all 10929
imp 10930 89
imp 2148 5065
imp 4058 10932
spec 229 142 2053
spec 10933 17 10934
= 695 183
imp 10936 89
all 10937
imp 10938 89
* 6 127
+ 10940 17
= 10941 549
+ 58 142
= 10943 549
imp 10944 393
imp 10942 10945
imp 10939 10946
= 592 313
imp 10948 89
all 10949
imp 10950 89
* 183 5
+ 10952 127
= 10953 720
+ 10467 394
= 10955 720
imp 10956 219
imp 10954 10957
imp 10951 10958
all 10959
= 3348 591
imp 10961 89
all 10962
imp 10963 89
+ 10480 142
= 10965 1625
= 617 1625
imp 10967 219
imp 10966 10968
imp 10964 10969
all 10970
all 10971
= 599 1759
= 602 1759
imp 10974 219
imp 10973 10975
imp 597 10976
all 10977
all 10978
all 10979
= 599 1800
= 602 1800
imp 10982 219
imp 10981 10983
imp 597 10984
all 10985
all 10986
all 10987
all 10988
spec 611 542 2053
spec 10989 1 10990
spec 10980 5 10991
spec 10972 127 10992
spec 10960 17 10993
spec 10947 142 10994
mp 188 10995 2053
mp 10920 10996 2053
mp 10914 10997 2053
mp 10931 10935 10998
= 3348 183
imp 11000 89
all 11001
imp 11002 89
* 6 394
+ 11004 142
= 11005 549
+ 58 17
= 11007 549
imp 11008 2148
imp 11006 11009
imp 11003 11010
= 3400 313
imp 11012 89
all 11013
imp 11014 89
+ 10952 394
= 11016 720
+ 10467 127
= 11018 720
imp 11019 219
imp 11017 11020
imp 11015 11021
all 11022
= 4256 591
imp 11024 89
all 11025
imp 11026 89
+ 10480 542
= 11028 1625
imp 11029 10968
imp 11027 11030
all 11031
all 11032
spec 10980 127 10991
spec 11033 5 11034
spec 11023 142 11035
spec 11011 17 11036
mp 10911 11037 2053
mp 10914 11038 2053
mp 10920 11039 2053
mp 10927 10999 11040
mp 10904 2053 11041
+ 10912 5
= 10913 11043
= 9619 42
imp 11045 10904
= 9729 13
imp 11047 9052
all 11048
spec 46 127 2053
spec 11049 5 11050
spec 11046 10912 11051
= 11005 1
= 549 1
= 10941 11007
subst 5502 142 17 11041 5701
refl 10919
law 11057
subst 11055 17 142 11056 11058
= 1 10941
subst 11060 10919 542 2053 11058
subst 11054 10919 11043 11059 11061
subst 11053 542 11043 11062 2053
mp 11044 11052 11063
mp 940 11042 11064
intro 11065
intro 11066
mp 10920 2053 2053
intro 11068
intro 11069
mp 10922 2053 11070
intro 11071
dne 11072
mp 10920 11067 11073
intro 11074
mp 188 2053 2053
intro 11076
intro 11077
mp 10922 2053 11078
intro 11079
dne 11080
mp 188 11075 11081
intro 11082
+ 6046 17
= 11084 549
imp 11085 89
imp 3100 11086
imp 11087 89
subst 11088 394 208 2053 2053
mp 10923 11083 11089
intro 11090
mp 10914 2053 2053
intro 11092
intro 11093
mp 10916 2053 11094
intro 11095
dne 11096
mp 10914 11091 11097
intro 11098
mp 10911 2053 2053
intro 11100
intro 11101
mp 10916 2053 11102
intro 11103
dne 11104
mp 10911 11099 11105
intro 11106
+ 7093 142
= 11108 549
imp 11109 89
imp 4048 11110
imp 11111 89
subst 11112 394 208 2053 2053
mp 10917 11107 11113
mp 10907 2053 11114
intro 11115
gen 11116
mp 7306 10903 11117
intro 11118
dne 11119
intro 11120
intro 11121
gen 11122
gen 11123
gen 11124
gen 11125
gen 11126
gen 11127
mp 952 10880 11128
intro 11129
imp 132 89
imp 9329 1181
spec 768 5 9362
spec 11132 17 11133
imp 665 89
imp 11135 393
spec 221 17 2053
spec 11136 5 11137
mp 11131 11138 2053
imp 9315 806
imp 806 9315
imp 11141 89
imp 11140 11142
= 128 142
= 9332 3212
imp 11145 89
all 11146
imp 11147 89
imp 11148 89
all 11149
imp 11150 89
imp 11151 783
imp 783 11151
imp 11153 89
imp 11152 11154
imp 11155 89
imp 11144 11156
+ 542 811
= 11158 824
imp 11159 89
all 11160
imp 11161 89
imp 11162 89
all 11163
imp 11164 89
imp 11165 865
imp 865 11165
imp 11167 89
imp 11166 11168
imp 11169 89
imp 662 11170
all 11171
imp 886 890
imp 890 886
imp 11174 89
imp 11173 11175
imp 11176 89
imp 120 11177
all 11178
all 11179
spec 874 5 2053
spec 11180 17 11181
spec 11172 127 11182
spec 11157 1 11183
mp 402 11184 2053
mp 11141 2053 2053
intro 11186
intro 11187
mp 11143 11185 11188
intro 11189
dne 11190
imp 894 783
imp 6425 11192
all 11193
imp 11194 89
imp 6821 11195
imp 11196 89
imp 11197 89
imp 6903 11198
mp 11197 2053 2053
intro 11200
intro 11201
mp 11199 2053 11202
intro 11203
dne 11204
mp 11194 2053 2053
intro 11206
intro 11207
mp 11196 11205 11208
intro 11209
dne 11210
spec 11193 1 11211
+ 394 6413
= 6412 11213
imp 11214 89
all 11215
imp 11216 89
imp 11217 89
all 11218
imp 11219 89
imp 11220 894
imp 894 11220
imp 11222 89
imp 11221 11223
+ 542 7355
= 9903 11225
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
all 11230
imp 11231 89
imp 11232 6425
imp 6425 11232
imp 11234 89
imp 11233 11235
imp 11236 89
imp 11144 11237
+ 542 7381
+ 127 9864
= 11239 11240
imp 11241 89
all 11242
imp 11243 89
imp 11244 89
all 11245
imp 11246 89
= 7355 5
imp 11248 89
all 11249
imp 11250 89
imp 11247 11251
imp 11251 11247
imp 11253 89
imp 11252 11254
imp 11255 89
imp 662 11256
all 11257
* 1759 5
+ 142 11259
* 1759 1
+ 127 11261
= 11260 11262
imp 11263 89
all 11264
imp 11265 89
imp 11266 89
all 11267
imp 11268 89
= 9864 5
imp 11270 89
all 11271
imp 11272 89
imp 11269 11273
imp 11273 11269
imp 11275 89
imp 11274 11276
imp 11277 89
imp 120 11278
all 11279
all 11280
spec 874 394 2053
spec 11281 17 11282
spec 11258 127 11283
spec 11238 1 11284
mp 402 11285 2053
mp 11221 2053 2053
intro 11287
intro 11288
mp 11224 11286 11289
intro 11290
dne 11291
= 9579 9493
imp 11293 89
all 11294
imp 11295 89
imp 11296 89
all 11297
imp 11298 89
= 9534 11225
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
all 11304
imp 11305 89
imp 11299 11306
+ 127 7381
+ 17 9864
= 11308 11309
imp 11310 89
all 11311
imp 11312 89
imp 11313 89
all 11314
imp 11315 89
+ 17 7381
= 11317 11240
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
all 11322
imp 11323 89
imp 11316 11324
all 11325
spec 769 394 2053
spec 11326 127 11327
spec 11307 17 11328
mp 9578 11329 2053
mp 11220 11292 11330
mp 894 11212 11331
imp 8628 890
imp 890 8628
imp 11334 89
imp 11333 11335
= 8631 9525
imp 11337 89
all 11338
imp 11339 89
imp 11340 89
all 11341
imp 11342 89
imp 11343 894
imp 894 11343
imp 11345 89
imp 11344 11346
imp 11347 89
imp 11144 11348
= 9579 8651
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
all 11354
imp 11355 89
imp 11356 6425
imp 6425 11356
imp 11358 89
imp 11357 11359
imp 11360 89
imp 662 11361
all 11362
+ 142 7381
= 11364 11240
imp 11365 89
all 11366
imp 11367 89
imp 11368 89
all 11369
imp 11370 89
imp 11371 11251
imp 11251 11371
imp 11373 89
imp 11372 11374
imp 11375 89
imp 120 11376
all 11377
all 11378
spec 874 142 2053
spec 11379 17 11380
spec 11363 127 11381
spec 11349 1 11382
mp 402 11383 2053
mp 11333 2053 2053
intro 11385
intro 11386
mp 11336 11384 11387
intro 11388
dne 11389
mp 8628 11390 9547
mp 890 11332 11391
mp 806 11191 11392
mp 9315 2053 11393
intro 11394
gen 11395
mp 404 11139 11396
intro 11397
dne 11398
mp 9307 11134 11399
mp 912 2053 11400
intro 11401
imp 1419 806
imp 806 1419
imp 11404 89
imp 11403 11405
imp 6372 783
imp 783 6372
imp 11408 89
imp 11407 11409
imp 11410 89
imp 144 11411
imp 6392 865
imp 865 6392
imp 11414 89
imp 11413 11415
imp 11416 89
imp 4049 11417
all 11418
spec 11180 127 11181
spec 11419 17 11420
spec 11412 1 11421
mp 129 11422 2053
mp 11404 2053 2053
intro 11424
intro 11425
mp 11406 11423 11426
intro 11427
dne 11428
imp 9578 894
imp 894 9578
imp 11431 89
imp 11430 11432
imp 9587 6425
imp 6425 9587
imp 11435 89
imp 11434 11436
imp 11437 89
imp 144 11438
+ 549 7381
= 11440 11240
imp 11441 89
all 11442
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
imp 11447 11251
imp 11251 11447
imp 11449 89
imp 11448 11450
imp 11451 89
imp 4049 11452
all 11453
spec 11281 127 11282
spec 11454 17 11455
spec 11439 1 11456
mp 129 11457 2053
mp 11430 2053 2053
intro 11459
intro 11460
mp 11433 11458 11461
intro 11462
dne 11463
mp 9578 11464 2053
mp 894 11212 11465
imp 9515 890
imp 890 9515
imp 11468 89
imp 11467 11469
= 9516 11213
imp 11471 89
all 11472
imp 11473 89
imp 11474 89
all 11475
imp 11476 89
imp 11477 894
imp 894 11477
imp 11479 89
imp 11478 11480
imp 11481 89
imp 144 11482
= 9855 8651
imp 11484 89
all 11485
imp 11486 89
imp 11487 89
all 11488
imp 11489 89
imp 11490 6425
imp 6425 11490
imp 11492 89
imp 11491 11493
imp 11494 89
imp 4049 11495
all 11496
spec 11379 127 11380
spec 11497 17 11498
spec 11483 1 11499
mp 129 11500 2053
mp 11467 2053 2053
intro 11502
intro 11503
mp 11470 11501 11504
intro 11505
dne 11506
mp 9515 11507 2053
mp 890 11466 11508
mp 806 11429 11509
mp 1419 2053 11510
intro 11511
gen 11512
mp 131 2053 11513
intro 11514
dne 11515
mp 912 2053 11516
intro 11517
mp 11131 11402 11518
intro 11519
dne 11520
intro 11521
intro 11522
intro 11523
gen 11524
gen 11525
gen 11526
gen 11527
gen 11528
mp 920 11130 11529
intro 11530
+ 148 814
= 823 11532
imp 11533 89
all 11534
imp 11535 89
imp 11536 89
all 11537
imp 11538 89
imp 11539 865
imp 865 11539
imp 11541 89
imp 11540 11542
+ 394 17
+ 11544 878
= 9365 11545
imp 11546 89
all 11547
imp 11548 89
imp 11549 89
all 11550
imp 11551 89
imp 11552 890
imp 890 11552
imp 11554 89
imp 11553 11555
imp 11556 89
+ 845 6413
= 9379 11558
imp 11559 89
all 11560
imp 11561 89
imp 11562 89
all 11563
imp 11564 89
imp 11565 894
imp 894 11565
imp 11567 89
imp 11566 11568
imp 11569 89
all 11570
spec 860 127 2053
spec 11571 17 11572
spec 11557 1 11573
mp 11540 2053 2053
intro 11575
intro 11576
mp 11543 11574 11577
intro 11578
dne 11579
= 1 150
refl 25
law 11582
subst 11581 25 5 2053 11583
subst 9372 5 25 11584 2053
mp 11539 11580 11585
intro 11586
mp 866 2053 11587
mp 11541 2053 2053
intro 11589
intro 11590
mp 11543 11574 11591
intro 11592
dne 11593
mp 865 11594 2053
subst 9372 25 5 2053 11595
intro 11596
mp 867 11588 11597
intro 11598
intro 11599
gen 11600
gen 11601
gen 11602
gen 11603
mp 875 11531 11604
intro 11605
+ 0 749
= 758 11607
imp 11608 89
all 11609
imp 11610 89
imp 11611 89
all 11612
imp 11613 89
+ 17 811
+ 0 814
= 11615 11616
imp 11617 89
all 11618
imp 11619 89
imp 11620 89
all 11621
imp 11622 89
imp 11623 865
spec 808 17 2053
spec 11624 1 11625
+ 845 747
+ 8771 749
= 11627 11628
imp 11629 89
all 11630
imp 11631 89
imp 11632 89
all 11633
imp 11634 89
+ 813 811
+ 17 0
+ 11637 814
= 11636 11638
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
all 11643
imp 11644 89
= 1096 11616
imp 11646 89
all 11647
imp 11648 89
imp 11649 89
all 11650
imp 11651 89
imp 11645 11652
+ 810 876
+ 813 878
= 11654 11655
imp 11656 89
all 11657
imp 11658 89
imp 11659 89
all 11660
imp 11661 89
imp 11662 886
all 11663
+ 810 6411
+ 813 6413
= 11665 11666
imp 11667 89
all 11668
imp 11669 89
imp 11670 89
all 11671
imp 11672 89
imp 11673 6421
all 11674
all 11675
spec 835 17 2053
spec 11676 1 11677
spec 11664 0 11678
spec 11653 5 11679
+ 142 127
+ 11681 811
= 11682 1097
imp 11683 89
all 11684
imp 11685 89
imp 11686 89
all 11687
imp 11688 89
+ 5 0
= 1 11637
add0 5
law 11692
refl 11690
law 11694
subst 11691 11690 5 11693 11695
= 11615 8613
imp 11697 89
all 11698
imp 11699 89
imp 11700 89
all 11701
imp 11702 89
refl 8
law 11704
imp 1111 11703
= 8688 879
imp 11707 89
all 11708
imp 11709 89
imp 11710 89
all 11711
imp 11712 89
imp 6535 11713
all 11714
spec 769 17 2053
spec 11715 5 11716
spec 11706 8 11717
mp 853 11718 2053
subst 11703 8 8 11705 11719
subst 11689 5 11690 11696 11720
mp 11635 11680 11721
mp 11614 11626 11722
intro 11723
mp 854 2053 11724
= 11627 759
imp 11726 89
all 11727
imp 11728 89
imp 11729 89
all 11730
imp 11731 89
+ 11681 814
= 11615 11733
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
imp 11689 11740
spec 11715 8 11716
spec 11741 5 11742
+ 142 0
+ 11744 814
= 11615 11745
imp 11746 89
all 11747
imp 11748 89
imp 11749 89
all 11750
imp 11751 89
imp 11652 11645
imp 886 11662
all 11754
imp 6421 11673
all 11756
all 11757
spec 840 17 2053
spec 11758 1 11759
spec 11755 0 11760
spec 11753 5 11761
imp 865 11623
spec 843 17 2053
spec 11763 1 11764
mp 783 11765 2053
mp 11614 11762 11766
subst 11752 8 8 11705 11767
subst 11689 11690 5 11693 11768
mp 11732 11743 11769
intro 11770
mp 855 11725 11771
intro 11772
gen 11773
gen 11774
gen 11775
mp 861 11606 11776
intro 11777
= 748 11607
imp 11779 89
all 11780
imp 11781 89
imp 11782 89
all 11783
imp 11784 89
+ 17 8767
= 11786 795
imp 11787 89
all 11788
imp 11789 89
spec 11783 0 2053
+ 5 6341
= 11792 9284
spec 11788 1 2053
= 11786 1
+ 0 163
= 1 11796
= 11796 1
+ 0 6157
spec 3 6157 2053
= 11796 2
refl 9284
law 11802
subst 11801 70 6157 6161 11803
subst 11798 11799 6157 11800 11804
subst 11797 9284 6157 11805 11803
subst 6334 6157 9284 11806 6161
subst 941 70 9284 11807 6347
= 11786 25
refl 11792
law 11810
subst 11809 6341 0 6343 11811
subst 11795 11690 5 11693 11812
subst 11795 5 9284 11808 11813
mp 11793 11794 11814
intro 11815
mp 11790 11791 11816
intro 11817
mp 11785 2053 11818
intro 11819
gen 11820
mp 805 2053 11821
intro 11822
dne 11823
intro 11824
gen 11825
gen 11826
mp 844 11778 11827
intro 11828
+ 127 394
+ 11830 876
+ 127 142
+ 11832 878
= 11831 11833
imp 11834 89
all 11835
imp 11836 89
imp 11837 89
all 11838
imp 11839 89
+ 142 542
+ 11841 6411
+ 142 394
+ 11843 6413
= 11842 11844
imp 11845 89
all 11846
imp 11847 89
imp 11848 89
all 11849
imp 11850 89
+ 11830 4332
= 11852 11833
imp 11853 89
all 11854
imp 11855 89
spec 11849 5 2053
spec 11854 1 2053
= 11852 1
+ 17 823
+ 127 9605
= 11861 1
+ 17 824
+ 127 877
= 11864 1
+ 7093 813
+ 11832 876
= 1 11867
= 11867 1
+ 813 7093
+ 11832 7162
= 11871 1
+ 7093 127
+ 17 11873
+ 7162 1
+ 127 11875
+ 7162 128
= 11876 11877
+ 142 8
+ 5 143
= 11879 11880
all 11881
spec 34 17 2053
spec 11882 7093 11883
spec 11878 127 11884
+ 127 7093
+ 17 11886
+ 142 7162
+ 127 11888
= 11889 128
spec 9620 7093 9621
refl 11887
law 11892
subst 11890 11886 11873 11891 11893
+ 11832 1
+ 127 143
= 11895 11896
+ 142 5
+ 11898 1
= 11899 11879
all 11900
spec 23 17 2053
spec 11901 127 11902
spec 11897 7093 11903
subst 11872 11887 11874 11894 11904
subst 11872 11874 11866 11885 11905
= 11867 11895
refl 815
law 11908
subst 11907 814 7093 7290 11909
subst 11869 11870 11866 11906 11910
subst 11868 815 11866 11911 11909
= 11864 128
= 877 143
subst 11914 814 7093 7290 9715
subst 9607 11886 11873 11891 11915
refl 11863
law 11917
subst 11913 824 11873 11916 11918
subst 11865 11874 11866 11885 11919
subst 11865 11866 815 11912 11920
= 11861 128
refl 11860
law 11923
subst 11922 823 824 2053 11924
subst 11862 11863 815 11921 11925
+ 6998 810
= 1 11861
+ 6998 142
+ 17 11929
+ 7000 1
+ 127 11931
+ 7000 128
= 11932 11933
spec 11882 6998 11883
spec 11934 142 11935
+ 142 6998
spec 9730 6998 9731
= 9605 2062
refl 823
law 11940
subst 11939 811 6998 7013 11941
subst 9606 11937 11929 11938 11942
subst 11922 823 11929 11943 11924
subst 11862 11930 11927 11936 11944
subst 11928 11860 11927 11945 11924
+ 810 6998
+ 11830 7000
= 11948 1
+ 17 11937
+ 394 7000
+ 127 11951
= 11952 128
refl 11950
law 11954
subst 11953 11937 11929 11938 11955
+ 11830 1
+ 127 2062
= 11957 11958
spec 11901 142 11902
spec 11959 6998 11960
subst 11949 11950 11930 11956 11961
subst 11949 11930 11927 11936 11962
= 11852 11957
refl 812
law 11965
subst 11964 811 6998 7013 11966
subst 11859 11947 11927 11963 11967
subst 11859 11927 11860 11946 11968
subst 11859 11860 815 11926 11969
mp 816 11858 11970
intro 11971
mp 11856 11857 11972
intro 11973
mp 11851 2053 11974
intro 11975
gen 11976
mp 827 2053 11977
intro 11978
dne 11979
mp 11840 2053 11980
intro 11981
gen 11982
mp 830 2053 11983
intro 11984
dne 11985
intro 11986
gen 11987
gen 11988
gen 11989
gen 11990
mp 841 11829 11991
intro 11992
= 9605 9508
imp 11994 89
all 11995
imp 11996 89
spec 11475 5 2053
spec 11995 1 2053
= 11860 11863
+ 1 9605
+ 1 877
= 12001 12002
= 9605 877
imp 12003 12004
+ 1 9887
= 12006 13
= 9887 5
imp 12007 12008
all 12009
spec 46 823 2053
spec 12010 824 12011
spec 12005 17 12012
= 1 11864
subst 12014 11863 11866 11920 11918
subst 11869 11866 11863 12015 11911
subst 11859 815 11863 12016 2053
= 1 11852
subst 12018 812 11927 11968 11966
subst 11862 11927 812 12019 11945
subst 11862 812 11863 12017 12020
mp 12000 12013 12021
mp 825 11999 12022
intro 12023
mp 11997 11998 12024
intro 12025
mp 11477 2053 12026
intro 12027
gen 12028
mp 818 2053 12029
intro 12030
dne 12031
mp 9515 2053 12032
intro 12033
gen 12034
mp 821 2053 12035
intro 12036
dne 12037
intro 12038
gen 12039
gen 12040
gen 12041
gen 12042
mp 836 11993 12043
intro 12044
+ 127 161
= 749 12046
imp 12047 89
all 12048
imp 12049 89
= 749 161
imp 12051 89
all 12052
imp 12053 89
= 814 11898
imp 12055 89
all 12056
imp 12057 89
= 814 142
imp 12059 89
all 12060
imp 12061 89
imp 12058 12062
imp 890 12063
= 878 18
imp 12065 89
all 12066
imp 12067 89
imp 12068 6903
imp 894 12069
all 12070
spec 792 127 2053
spec 12071 17 12072
spec 12064 163 12073
= 163 163
spec 12052 5 2053
mp 12075 12076 10733
intro 12077
mp 12054 12074 12078
= 268 794
spec 12048 1 2053
= 747 1
= 1 12046
refl 794
law 12084
subst 12083 794 795 2053 12085
+ 0 747
= 1 12087
= 12087 1
+ 0 6046
spec 3 6046 2053
= 12087 2
refl 795
law 12093
subst 12092 268 6046 8173 12094
subst 12089 12090 6046 12091 12095
subst 12088 795 6046 12096 12094
subst 12082 6046 795 12097 8173
subst 12082 795 794 12086 12098
mp 12080 12081 12099
intro 12100
mp 12050 12079 12101
mp 1121 2053 12102
intro 12103
gen 12104
mp 798 2053 12105
intro 12106
dne 12107
mp 272 2053 12108
intro 12109
gen 12110
mp 801 2053 12111
intro 12112
dne 12113
intro 12114
gen 12115
gen 12116
mp 809 12045 12117
intro 12118
= 268 3056
imp 12120 89
all 12121
imp 12122 89
= 749 18
imp 12124 89
all 12125
imp 12126 89
imp 12127 865
imp 7067 12128
= 814 18
imp 12130 89
all 12131
imp 12132 89
imp 12133 890
imp 6821 12134
all 12135
spec 787 17 2053
spec 12136 1 12137
spec 12129 5 12138
mp 783 12139 2053
spec 8897 1 8898
subst 865 8 13 12141 2053
mp 12123 12140 12142
intro 12143
intro 12144
gen 12145
gen 12146
gen 12147
mp 793 12119 12148
intro 12149
= 749 845
imp 12151 89
all 12152
+ 11681 1
= 12154 142
imp 12155 89
all 12156
imp 12157 89
spec 102 142 2053
subst 894 0 17 10429 12159
intro 12160
= 128 0
imp 12162 89
all 12163
imp 12164 89
spec 774 17 2053
+ 0 142
= 11895 12167
imp 12168 89
all 12169
imp 12170 89
+ 0 5
= 11899 12172
imp 12173 89
all 12174
imp 12175 89
= 143 0
imp 12177 89
all 12178
imp 12179 89
imp 12176 12180
+ 505 1
= 12182 18
imp 12183 89
all 12184
imp 12185 89
imp 12186 6304
all 12187
spec 181 17 2053
spec 12188 0 12189
spec 12181 127 12190
= 12154 12167
imp 12192 89
all 12193
imp 12194 89
= 11895 11681
imp 12196 89
all 12197
imp 12198 89
+ 11843 1
+ 394 142
= 12200 12201
imp 12202 89
all 12203
imp 12204 89
+ 12201 1
= 12206 5
imp 12207 89
all 12208
imp 12209 89
= 12200 5
imp 12211 89
all 12212
imp 12213 89
imp 12210 12214
imp 12205 12215
+ 0 127
+ 394 542
+ 12218 1
= 12219 17
imp 12220 89
all 12221
imp 12222 89
= 12219 5
imp 12224 89
all 12225
imp 12226 89
imp 123 12227
imp 12223 12228
all 12229
spec 140 813 2053
spec 12230 845 12231
spec 12216 12217 12232
= 813 845
= 11832 1
imp 12235 12214
spec 125 813 2053
spec 12236 845 12237
= 1 11681
spec 9620 17 9621
refl 845
law 12241
subst 12239 845 813 12240 12242
mp 12234 12238 12243
mp 12199 12233 12244
= 143 12167
imp 12246 89
all 12247
imp 12248 89
= 12206 394
imp 12250 89
all 12251
imp 12252 89
imp 4052 12210
imp 12253 12254
+ 542 394
+ 12256 1
= 12257 17
imp 12258 89
all 12259
imp 12260 89
= 12257 5
imp 12262 89
all 12263
imp 12264 89
imp 123 12265
imp 12261 12266
all 12267
spec 140 845 2053
spec 12268 127 12269
spec 12255 12217 12270
mp 12158 12271 2053
= 127 12217
= 142 1
imp 12274 4052
spec 125 127 2053
spec 12275 12217 12276
= 1 12167
spec 3 127 2053
refl 12217
law 12280
subst 12278 12217 127 12279 12281
mp 12273 12277 12282
mp 12249 12272 12283
mp 12195 12245 12284
mp 12171 12191 12285
mp 12165 12166 12286
mp 953 12161 12287
intro 12288
all 10609
imp 12290 89
= 12154 811
imp 12292 89
all 12293
imp 12294 89
= 12206 4332
imp 12296 89
all 12297
imp 12298 89
= 10622 5
imp 12300 89
all 12301
imp 12302 89
imp 12303 12210
imp 12299 12304
spec 12268 749 12269
spec 12305 127 12306
= 845 749
= 11681 1
imp 12309 12210
spec 125 845 2053
spec 12310 749 12311
= 1 811
refl 749
law 12314
subst 12313 749 845 2053 12315
mp 12308 12312 12316
mp 12295 12307 12317
all 10685
imp 12319 89
= 6886 7072
imp 12321 89
all 12322
imp 12323 89
= 10622 7077
imp 12325 89
all 12326
imp 12327 89
+ 7077 1
= 12329 5
imp 12330 89
all 12331
imp 12332 89
imp 12333 12303
imp 12328 12334
+ 6836 1
= 12336 17
imp 12337 89
all 12338
imp 12339 89
= 12336 5
imp 12341 89
all 12342
imp 12343 89
imp 123 12344
imp 12340 12345
all 12346
spec 140 749 2053
spec 12347 747 12348
spec 12335 127 12349
= 10622 876
imp 12351 89
all 12352
imp 12353 89
imp 123 12354
imp 4431 12355
+ 7328 1
= 12357 6411
imp 12358 89
all 12359
imp 12360 89
imp 123 12361
imp 4447 12362
all 12363
= 4263 127
imp 12365 89
all 12366
imp 12367 89
+ 7421 1
= 12369 163
imp 12370 89
all 12371
imp 12372 89
imp 123 12373
imp 12368 12374
all 12375
all 12376
spec 172 142 2053
spec 12377 142 12378
spec 12364 1 12379
spec 12356 5 12380
spec 107 142 2053
mp 2066 12381 12382
imp 302 294
spec 221 5 2053
spec 12384 1 12385
mp 215 12386 2053
mp 219 12383 12387
mp 12324 12350 12388
= 7072 1
imp 12390 12333
spec 125 747 2053
spec 12391 127 12392
mp 7310 12393 2053
mp 12320 12389 12394
mp 12291 12318 12395
mp 12158 12289 12396
mp 6526 2053 12397
intro 12398
= 878 142
imp 12400 89
all 12401
imp 12402 89
spec 12401 1 2053
= 8613 11681
+ 1 876
= 12406 9619
= 876 142
imp 12407 12408
+ 1 7328
= 12410 13
= 7328 5
imp 12411 12412
all 12413
spec 46 814 2053
spec 12414 127 12415
spec 12409 142 12416
= 9365 1
+ 7072 814
+ 7077 876
= 12420 1
* 394 25
* 542 150
= 12423 1
= 12423 878
refl 12422
law 12426
subst 12425 25 5 2053 12427
subst 12424 811 11681 2053 12428
= 1 12423
* 542 128
+ 7077 878
= 12431 12432
* 549 8
+ 6411 6413
= 12434 12435
all 12436
spec 74 394 2053
spec 12437 17 12438
spec 12433 1 12439
subst 12430 12422 12419 12440 12427
subst 12421 12422 11681 12429 12441
= 9365 12406
= 1 7077
refl 7072
law 12445
subst 12444 7072 142 2053 12446
refl 8613
law 12448
subst 12443 142 7072 12447 12449
subst 12418 12419 11681 12442 12450
mp 12405 12417 12451
mp 6523 12404 12452
intro 12453
mp 12403 2053 12454
intro 12455
gen 12456
mp 122 2053 12457
intro 12458
dne 12459
mp 6526 2053 12460
intro 12461
mp 215 12399 12462
intro 12463
dne 12464
mp 6526 2053 12465
intro 12466
gen 12467
mp 12153 2053 12468
intro 12469
dne 12470
mp 7067 2053 12471
intro 12472
gen 12473
mp 271 2053 12474
intro 12475
dne 12476
intro 12477
intro 12478
gen 12479
gen 12480
gen 12481
mp 788 12150 12482
intro 12483
spec 229 1 2053
spec 228 0 12485
mp 773 12486 2053
mp 112 12487 6324
intro 12488
gen 12489
mp 775 12484 12490
intro 12491
spec 8626 1 2053
= 750 748
spec 8615 5 2053
+ 142 7072
= 1 12496
refl 748
law 12498
subst 12497 748 750 2053 12499
mp 12494 12495 12500
intro 12501
mp 8617 12493 12502
intro 12503
mp 8628 2053 12504
intro 12505
gen 12506
mp 753 2053 12507
intro 12508
dne 12509
mp 8620 2053 12510
intro 12511
gen 12512
mp 756 2053 12513
intro 12514
dne 12515
intro 12516
gen 12517
gen 12518
gen 12519
mp 770 12492 12520
intro 12521
imp 393 298
imp 259 12523
all 12524
+ 11544 1
= 12526 5
imp 12527 89
all 12528
imp 12529 89
imp 12530 89
imp 12525 12531
imp 12532 89
imp 12533 89
imp 259 12534
imp 12535 89
imp 12536 89
all 12537
+ 542 127
+ 12539 1
= 12540 5
imp 12541 89
all 12542
imp 12543 89
imp 12544 89
imp 301 12545
imp 12546 89
imp 12547 89
imp 259 12548
imp 12549 89
imp 12550 89
all 12551
imp 12552 89
spec 311 128 2053
spec 12553 5 12554
* 593 5
s 12556
= 592 12557
imp 12558 89
all 12559
imp 12560 89
* 1 12557
+ 12562 142
= 17 12563
imp 12564 89
all 12565
imp 12566 89
imp 12567 89
imp 12561 12568
imp 12569 89
imp 1695 355
imp 2085 12571
all 12572
all 12573
imp 12574 89
imp 12570 12575
imp 12576 89
imp 12577 89
all 12578
imp 12579 89
imp 12580 89
all 12581
imp 12582 89
imp 729 680
imp 713 12584
all 12585
all 12586
imp 12587 89
all 12588
imp 1909 298
imp 259 12590
all 12591
imp 1695 680
imp 2085 12593
all 12594
all 12595
imp 12596 89
all 12597
imp 12598 89
imp 4058 12599
imp 12592 12600
imp 259 12601
imp 1900 680
imp 541 12603
all 12604
all 12605
imp 12606 89
all 12607
imp 12608 89
imp 4159 12609
imp 301 12610
imp 259 12611
all 12612
= 1800 551
imp 12614 89
all 12615
imp 12616 89
imp 12617 89
imp 548 12618
imp 12619 89
imp 12620 680
imp 541 12621
all 12622
all 12623
imp 12624 89
all 12625
imp 12626 89
imp 4271 12627
imp 301 12628
imp 259 12629
all 12630
all 12631
spec 693 142 2053
spec 12632 127 12633
spec 12613 17 12634
spec 12602 1 12635
mp 259 12636 2053
mp 12525 12637 2053
= 2062 11544
imp 12639 89
all 12640
imp 12641 89
= 3598 12539
imp 12643 89
all 12644
imp 12645 89
imp 12544 4058
imp 12646 12647
imp 123 4159
imp 3655 12649
all 12650
spec 140 142 2053
spec 12651 11898 12652
spec 12648 1 12653
= 11898 11898
spec 12640 5 2053
refl 11898
law 12657
mp 12655 12656 12658
intro 12659
mp 12642 12654 12660
mp 12530 12661 2053
mp 4052 12638 12662
* 3194 5
s 12664
= 3348 12665
imp 12666 89
all 12667
imp 12668 89
* 1 12665
+ 12670 394
= 17 12671
imp 12672 89
all 12673
imp 12674 89
imp 12675 89
imp 12669 12676
imp 12677 89
imp 1900 355
imp 4202 12679
all 12680
all 12681
imp 12682 89
imp 12678 12683
imp 12684 89
imp 12685 89
all 12686
imp 12687 89
imp 12688 89
all 12689
imp 12690 89
* 593 127
s 12692
= 592 12693
imp 12694 89
all 12695
imp 12696 89
* 1 12693
+ 12698 142
= 5 12699
imp 12700 89
all 12701
imp 12702 89
imp 12703 89
imp 12697 12704
imp 12705 89
= 7 411
imp 12707 89
all 12708
imp 12709 89
* 1 411
+ 12711 5
= 142 12712
imp 12713 89
all 12714
imp 12715 89
imp 12716 89
imp 12710 12717
imp 12718 89
= 127 12712
imp 12720 89
all 12721
imp 12722 89
imp 12723 89
imp 12710 12724
imp 12725 89
imp 12719 12726
imp 2085 12727
all 12728
all 12729
imp 12730 89
imp 12706 12731
imp 12732 89
imp 12733 89
all 12734
imp 1909 446
imp 259 12736
all 12737
imp 2148 527
imp 259 12739
all 12740
* 3194 142
s 12742
= 184 12743
imp 12744 89
all 12745
imp 12746 89
* 1 12743
+ 12748 17
= 5 12749
imp 12750 89
all 12751
imp 12752 89
imp 12753 89
imp 12747 12754
imp 12755 89
= 394 551
imp 12757 89
all 12758
imp 12759 89
imp 12760 89
imp 548 12761
imp 12762 89
imp 12763 565
imp 4202 12764
all 12765
all 12766
imp 12767 89
imp 12756 12768
imp 12769 89
imp 12770 89
all 12771
imp 12772 89
imp 294 12773
imp 12741 12774
imp 523 12775
imp 294 398
imp 259 12777
all 12778
= 5 1569
imp 12780 89
all 12781
imp 12782 89
imp 12783 89
imp 1567 12784
imp 12785 89
= 542 722
imp 12787 89
all 12788
imp 12789 89
imp 12790 89
imp 719 12791
imp 12792 89
= 127 722
imp 12794 89
all 12795
imp 12796 89
imp 12797 89
imp 719 12798
imp 12799 89
imp 12793 12800
imp 541 12801
all 12802
all 12803
imp 12804 89
imp 12786 12805
imp 12806 89
imp 12807 89
all 12808
imp 12809 89
imp 393 12810
imp 12779 12811
imp 389 12812
all 12813
spec 581 1 2053
spec 580 5 12815
spec 12814 127 12816
spec 12776 17 12817
mp 255 12818 2053
mp 12738 12819 2053
= 12540 17
imp 12821 89
all 12822
imp 12823 89
= 128 12539
imp 12825 89
all 12826
imp 12827 89
+ 549 142
= 143 12829
imp 12830 89
all 12831
imp 12832 89
+ 12829 1
= 12834 5
imp 12835 89
all 12836
imp 12837 89
imp 12838 665
imp 12833 12839
spec 6307 11544 6308
spec 12840 5 12841
+ 17 394
= 12843 11544
spec 12826 394 2053
spec 3067 394 3068
mp 12844 12845 12846
intro 12847
mp 12828 12842 12848
mp 12824 12849 2053
mp 132 12820 12850
* 3636 5
s 12852
= 3400 12853
imp 12854 89
all 12855
imp 12856 89
* 1 12853
+ 12858 542
= 17 12859
imp 12860 89
all 12861
imp 12862 89
imp 12863 89
imp 12857 12864
imp 12865 89
imp 1851 355
imp 3622 12867
all 12868
all 12869
imp 12870 89
imp 12866 12871
imp 12872 89
imp 12873 89
all 12874
imp 12875 89
imp 12876 89
all 12877
imp 12878 89
spec 12877 1 2053
imp 1695 12726
imp 2085 12881
all 12882
all 12883
imp 12884 89
imp 12706 12885
imp 12886 89
spec 12686 17 2053
mp 12706 2053 2053
* 313 542
s 12890
= 7 12891
imp 12892 89
all 12893
imp 12894 89
* 1 12891
+ 12896 5
= 394 12897
imp 12898 89
all 12899
imp 12900 89
imp 12901 89
imp 12895 12902
imp 12903 89
= 142 12897
imp 12905 89
all 12906
imp 12907 89
imp 12908 89
imp 12895 12909
imp 12910 89
imp 12904 12911
imp 1966 12912
= 394 722
imp 12914 89
all 12915
imp 12916 89
imp 12917 89
imp 719 12918
imp 12919 89
imp 12793 12920
imp 3622 12921
all 12922
spec 12923 5 2053
spec 12913 1 12924
mp 2085 12925 2053
imp 1768 12904
imp 1966 12927
imp 1851 12793
imp 3622 12929
all 12930
spec 12931 5 2053
spec 12928 1 12932
mp 2085 12933 2053
mp 1695 12934 2053
mp 12719 12926 12935
intro 12936
intro 12937
gen 12938
gen 12939
mp 12884 12889 12940
intro 12941
mp 12887 12888 12942
intro 12943
mp 12688 12880 12944
intro 12945
intro 12946
mp 12730 2053 2053
intro 12948
intro 12949
mp 12732 2053 12950
intro 12951
dne 12952
mp 12730 12947 12953
intro 12954
intro 12889
intro 12956
mp 12732 2053 12957
intro 12958
dne 12959
mp 12706 12955 12960
intro 12961
mp 12733 12962 2053
mp 12879 2053 12963
intro 12964
gen 12965
mp 12735 12851 12966
intro 12967
dne 12968
mp 12691 2053 12969
intro 12970
gen 12971
mp 12589 12663 12972
intro 12973
dne 12974
intro 12975
mp 12530 2053 2053
intro 12977
intro 12978
mp 12532 2053 12979
intro 12980
dne 12981
mp 12530 12976 12982
intro 12983
mp 12525 2053 2053
intro 12985
intro 12986
mp 12532 2053 12987
intro 12988
dne 12989
mp 12525 12984 12990
intro 12991
mp 12533 2053 2053
intro 12993
intro 12994
mp 12535 2053 12995
intro 12996
dne 12997
mp 12533 12992 12998
intro 12999
mp 259 2053 2053
intro 13001
intro 13002
mp 12535 2053 13003
intro 13004
dne 13005
mp 259 13000 13006
intro 13007
mp 12536 13008 2053
mp 12583 2053 13009
intro 13010
gen 13011
mp 12538 12555 13012
intro 13013
dne 13014
gen 13015
gen 13016
gen 13017
gen 13018
mp 746 12522 13019
intro 13020
imp 729 12726
imp 1192 13022
all 13023
all 13024
imp 13025 89
all 13026
imp 13027 89
imp 294 13028
all 13029
spec 13029 5 2053
mp 8280 13031 8306
intro 13032
imp 2903 13022
all 13034
all 13035
imp 13036 89
all 13037
imp 13038 89
imp 453 13039
imp 13029 13040
all 13041
imp 2936 681
all 13043
all 13044
imp 13045 89
all 13046
imp 13047 89
imp 3092 13048
ind 13029
= 542 12712
imp 13051 89
all 13052
imp 13053 89
imp 13054 89
imp 12710 13055
imp 13056 89
= 0 348
imp 13058 89
all 13059
imp 13060 89
imp 13061 89
imp 337 13062
imp 13063 89
imp 13057 13064
imp 2936 13065
all 13066
all 13067
spec 13046 0 2053
mp 13068 13069 3126
intro 13070
intro 13071
mp 13049 13050 13072
mp 294 2053 2053
imp 1695 565
imp 3160 13075
all 13076
all 13077
imp 13078 89
all 13079
imp 13080 89
= 549 12897
imp 13082 89
all 13083
imp 13084 89
imp 13085 89
imp 12895 13086
imp 13087 89
imp 13088 89
all 13089
= 1625 348
imp 13091 89
all 13092
imp 13093 89
imp 13094 89
imp 337 13095
imp 13096 89
imp 13097 89
all 13098
imp 13099 89
all 13100
spec 365 394 2053
spec 13101 142 13102
spec 1912 5 13103
imp 1900 12800
imp 3198 13105
all 13106
all 13107
imp 13108 89
all 13109
imp 13110 89
= 184 2007
imp 13112 89
all 13113
imp 13114 89
+ 2012 17
= 5 13116
imp 13117 89
all 13118
imp 13119 89
imp 13120 89
imp 13115 13121
imp 13122 89
imp 12920 12800
imp 713 13124
all 13125
all 13126
imp 13127 89
imp 13123 13128
imp 13129 89
imp 13130 89
all 13131
imp 1909 1259
imp 259 13133
all 13134
= 184 2068
imp 13136 89
all 13137
imp 13138 89
+ 2073 17
= 5 13140
imp 13141 89
all 13142
imp 13143 89
imp 13144 89
imp 13139 13145
imp 13146 89
= 542 1688
imp 13148 89
all 13149
imp 13150 89
imp 13151 89
imp 1686 13152
imp 13153 89
= 127 1688
imp 13155 89
all 13156
imp 13157 89
imp 13158 89
imp 1686 13159
imp 13160 89
imp 13154 13161
imp 2085 13162
all 13163
all 13164
imp 13165 89
imp 13147 13166
imp 13167 89
imp 13168 89
all 13169
imp 13170 89
imp 1909 13171
imp 13135 13172
imp 6885 13173
imp 294 4494
imp 259 13175
all 13176
= 5 1745
imp 13178 89
all 13179
imp 13180 89
imp 13181 89
imp 1744 13182
imp 13183 89
= 549 1893
imp 13185 89
all 13186
imp 13187 89
imp 13188 89
imp 1891 13189
imp 13190 89
= 127 1893
imp 13192 89
all 13193
imp 13194 89
imp 13195 89
imp 1891 13196
imp 13197 89
imp 13191 13198
imp 541 13199
all 13200
all 13201
imp 13202 89
imp 13184 13203
imp 13204 89
imp 13205 89
all 13206
imp 13207 89
imp 2148 13208
imp 13177 13209
imp 6909 13210
all 13211
= 720 551
imp 13213 89
all 13214
imp 13215 89
imp 13216 89
imp 548 13217
imp 13218 89
imp 13219 565
imp 541 13220
all 13221
all 13222
imp 13223 89
imp 537 13224
imp 13225 89
imp 13226 89
all 13227
imp 13228 89
imp 294 13229
imp 530 13230
imp 523 13231
all 13232
all 13233
spec 581 5 2053
spec 13234 127 13235
spec 13212 17 13236
spec 13174 1 13237
mp 389 13238 2053
imp 2306 1259
imp 259 13240
spec 13241 1 2053
mp 259 13242 2053
= 143 542
imp 13244 89
all 13245
imp 13246 89
imp 4052 123
imp 1836 13248
spec 140 1 2053
spec 139 127 13250
spec 13249 394 13251
mp 393 13252 2053
mp 13247 13253 2053
mp 2148 13243 13254
intro 13255
intro 13256
gen 13257
mp 401 13239 13258
= 3631 142
imp 13260 89
all 13261
imp 13262 89
imp 4271 123
imp 2403 13264
spec 139 542 13250
spec 13265 127 13266
* 591 549
s 13268
= 7 13269
imp 13270 89
all 13271
imp 13272 89
* 1 13269
+ 13274 5
= 720 13275
imp 13276 89
all 13277
imp 13278 89
imp 13279 89
imp 13273 13280
imp 13281 89
imp 13282 3709
= 8 1625
imp 13284 89
all 13285
imp 13286 89
imp 1695 13287
all 13288
= 1759 348
imp 13290 89
all 13291
imp 13292 89
imp 13293 89
imp 337 13294
imp 13295 89
imp 13296 4630
all 13297
all 13298
spec 586 542 2053
spec 13299 394 13300
spec 13289 17 13301
spec 13283 1 13302
mp 13088 13303 2053
mp 2306 13267 13304
mp 13263 13305 2053
mp 393 13259 13306
= 184 3636
imp 13308 89
all 13309
imp 13310 89
imp 1851 13161
imp 13311 13312
all 13313
all 13314
imp 13315 89
all 13316
imp 13317 89
spec 13316 1 2053
= 542 1642
imp 13320 89
all 13321
imp 13322 89
imp 13323 89
imp 1640 13324
imp 13325 89
= 142 1642
imp 13327 89
all 13328
imp 13329 89
imp 13330 89
imp 1640 13331
imp 13332 89
imp 13326 13333
imp 1793 13334
= 394 1893
imp 13336 89
all 13337
imp 13338 89
imp 13339 89
imp 1891 13340
imp 13341 89
imp 13191 13342
imp 4202 13343
all 13344
spec 13345 5 2053
spec 13335 1 13346
mp 713 13347 2053
imp 1824 13326
imp 1793 13349
imp 2114 13191
imp 4202 13351
all 13352
spec 13353 5 2053
spec 13350 1 13354
mp 713 13355 2053
mp 1900 13356 2053
mp 12920 13348 13357
intro 13358
mp 713 13359 5224
mp 12800 2053 13360
intro 13361
* 6 720
s 13363
= 184 13364
imp 13365 89
all 13366
imp 13367 89
* 1 13364
+ 13369 17
= 142 13370
imp 13371 89
all 13372
imp 13373 89
imp 13374 89
imp 13368 13375
imp 13376 89
subst 1055 5 394 2053 6231
* 3194 1625
s 13379
= 7 13380
imp 13381 89
all 13382
imp 13383 89
* 1 13380
+ 13385 5
= 1759 13386
imp 13387 89
all 13388
imp 13389 89
imp 13390 89
imp 13384 13391
imp 13392 89
* 3636 720
s 13394
= 7 13395
imp 13396 89
all 13397
imp 13398 89
* 1 13395
+ 13400 5
= 142 13401
imp 13402 89
all 13403
imp 13404 89
imp 13405 89
imp 13399 13406
imp 13407 89
= 592 13380
imp 13409 89
all 13410
imp 13411 89
+ 13385 142
= 1759 13413
imp 13414 89
all 13415
imp 13416 89
imp 13417 89
imp 13412 13418
imp 13419 89
* 3636 1759
s 13421
= 3348 13422
imp 13423 89
all 13424
imp 13425 89
* 1 13422
+ 13427 394
= 1800 13428
imp 13429 89
all 13430
imp 13431 89
imp 13432 89
imp 13426 13433
imp 13434 89
= 7 13422
imp 13436 89
all 13437
imp 13438 89
+ 13427 5
= 1800 13440
imp 13441 89
all 13442
imp 13443 89
imp 13444 89
imp 13439 13445
imp 13446 89
imp 13447 12274
imp 13435 13448
* 4133 1800
s 13450
= 184 13451
imp 13452 89
all 13453
imp 13454 89
* 1 13451
+ 13456 17
= 1973 13457
imp 13458 89
all 13459
imp 13460 89
imp 13461 89
imp 13455 13462
imp 13463 89
= 7 13451
imp 13465 89
all 13466
imp 13467 89
+ 13456 5
= 1973 13469
imp 13470 89
all 13471
imp 13472 89
imp 13473 89
imp 13468 13474
imp 13475 89
imp 13476 119
imp 13464 13477
all 13478
imp 2233 119
imp 3748 13480
all 13481
all 13482
= 2367 492
imp 13484 89
all 13485
imp 13486 89
imp 13487 89
imp 490 13488
imp 13489 89
= 2367 647
imp 13491 89
all 13492
imp 13493 89
imp 13494 89
imp 646 13495
imp 13496 89
imp 13497 119
imp 13490 13498
all 13499
all 13500
all 13501
spec 660 1625 2053
spec 13502 720 13503
spec 13483 394 13504
spec 13479 127 13505
spec 13449 1 13506
mp 13420 13507 2053
mp 13393 13508 2053
subst 13408 127 1 13509 2053
intro 13510
* 6 1759
s 13512
= 184 13513
imp 13514 89
all 13515
imp 13516 89
* 1 13513
+ 13518 17
= 1800 13519
imp 13520 89
all 13521
imp 13522 89
imp 13523 89
imp 13517 13524
imp 13525 89
refl 394
law 13527
subst 8864 394 5 13378 13528
subst 13526 5 394 13529 2053
mp 13393 13511 13530
subst 13377 394 5 13378 13531
mp 12800 2053 13532
intro 13533
mp 4197 13362 13534
intro 13535
dne 13536
intro 13537
intro 13538
gen 13539
gen 13540
mp 13108 13319 13541
intro 13542
intro 13543
mp 13127 2053 2053
intro 13545
intro 13546
mp 13129 2053 13547
intro 13548
dne 13549
mp 13127 13544 13550
intro 13551
mp 13123 2053 2053
intro 13553
intro 13554
mp 13129 2053 13555
intro 13556
dne 13557
mp 13123 13552 13558
intro 13559
mp 13130 13560 2053
mp 13318 2053 13561
intro 13562
gen 13563
mp 13132 13307 13564
intro 13565
dne 13566
mp 13111 2053 13567
intro 13568
gen 13569
mp 13090 13104 13570
intro 13571
dne 13572
mp 13081 2053 13573
intro 13574
gen 13575
mp 13027 13074 13576
intro 13577
dne 13578
intro 13579
imp 201 123
imp 3140 13581
spec 139 208 13250
spec 13582 17 13583
spec 117 1 2053
mp 117 13584 13585
mp 453 13586 2053
mp 294 13580 13587
intro 13588
intro 13589
gen 13590
mp 13042 13073 13591
mp 13030 13033 13592
intro 13593
intro 13594
intro 13595
gen 13596
gen 13597
gen 13598
gen 13599
mp 694 13021 13600
intro 13601
+ 500 5
= 13603 394
imp 13604 89
all 13605
imp 13606 89
imp 13607 89
imp 646 13608
imp 13609 89
+ 500 17
= 13611 394
imp 13612 89
all 13613
imp 13614 89
imp 13615 89
imp 490 13616
imp 13617 89
= 695 2007
imp 13619 89
all 13620
imp 13621 89
* 2007 1
+ 13623 127
= 13624 542
imp 13625 89
all 13626
imp 13627 89
imp 13628 89
imp 13622 13629
imp 13630 89
+ 13623 5
= 13632 542
imp 13633 89
all 13634
imp 13635 89
imp 13636 89
imp 2011 13637
imp 13638 89
imp 13639 941
imp 13631 13640
* 2068 1
+ 13642 17
= 13643 549
imp 13644 89
all 13645
imp 13646 89
imp 13647 89
imp 13139 13648
imp 13649 89
+ 13642 5
= 13651 549
imp 13652 89
all 13653
imp 13654 89
imp 13655 89
imp 2072 13656
imp 13657 89
imp 13658 119
imp 13650 13659
all 13660
= 617 720
imp 13662 89
all 13663
imp 13664 89
imp 13665 89
imp 616 13666
imp 13667 89
= 319 720
imp 13669 89
all 13670
imp 13671 89
imp 13672 89
imp 317 13673
imp 13674 89
imp 13675 119
imp 13668 13676
all 13677
all 13678
spec 636 142 2053
spec 13679 332 13680
spec 13661 5 13681
spec 13641 1 13682
imp 2020 13639
* 544 1
+ 13685 5
= 13686 549
imp 13687 89
all 13688
imp 13689 89
imp 13690 89
imp 548 13691
imp 13692 89
imp 558 13693
all 13694
= 720 348
imp 13696 89
all 13697
imp 13698 89
imp 13699 89
imp 337 13700
imp 13701 89
= 339 720
imp 13703 89
all 13704
imp 13705 89
imp 13706 89
imp 337 13707
imp 13708 89
imp 13702 13709
all 13710
all 13711
spec 641 142 2053
spec 13712 127 13713
spec 13695 17 13714
spec 13684 5 13715
mp 499 13716 2053
mp 13618 13683 13717
spec 13684 1 13715
mp 654 13719 2053
mp 13610 13718 13720
intro 13721
intro 13722
gen 13723
gen 13724
gen 13725
gen 13726
gen 13727
mp 661 13602 13728
intro 13729
mp 337 2053 2053
intro 13731
intro 13732
mp 354 2053 13733
intro 13734
dne 13735
mp 337 2053 13736
mp 352 2053 2053
intro 13738
intro 13739
mp 354 2053 13740
intro 13741
dne 13742
spec 13613 1 2053
* 458 5
+ 13745 17
= 13746 1
subst 5502 142 348 2053 5701
= 13746 42
= 500 491
spec 66 333 2053
spec 13750 1 13751
refl 339
law 13753
subst 13749 338 347 13752 13754
subst 13747 348 142 13748 13755
mp 340 13744 13756
intro 13757
mp 13615 2053 13758
intro 13759
gen 13760
mp 351 13743 13761
intro 13762
dne 13763
mp 343 13737 13764
intro 13765
intro 13766
gen 13767
gen 13768
gen 13769
gen 13770
mp 642 13730 13771
intro 13772
imp 603 89
all 13774
+ 598 17
= 599 13776
= 9619 3066
imp 13778 10799
spec 11049 17 11050
spec 13779 598 13780
* 593 17
+ 13782 142
= 13783 1
= 542 1
* 593 1
+ 13786 127
+ 13782 127
= 13787 13788
= 695 593
imp 13790 89
all 13791
imp 13792 89
= 592 3194
imp 13794 89
all 13795
imp 13796 89
+ 12556 127
= 13798 542
+ 13786 142
= 13800 542
imp 13801 219
imp 13799 13802
imp 13797 13803
= 3348 3636
imp 13805 89
all 13806
imp 13807 89
+ 12664 142
= 13809 549
* 3194 1
+ 13811 394
= 13812 549
imp 13813 219
imp 13810 13814
imp 13808 13815
all 13816
= 3400 4133
imp 13818 89
all 13819
imp 13820 89
+ 12852 394
= 13822 720
* 3636 1
+ 13824 17
= 13825 720
imp 13826 219
imp 13823 13827
imp 13821 13828
all 13829
all 13830
= 592 4508
imp 13832 89
all 13833
imp 13834 89
* 4133 5
+ 13836 127
= 13837 1625
* 4133 1
+ 13839 17
= 13840 1625
imp 13841 219
imp 13838 13842
imp 13835 13843
all 13844
all 13845
all 13846
all 10980
spec 611 394 2053
spec 13848 142 13849
spec 13847 17 13850
spec 13831 127 13851
spec 13817 1 13852
spec 13804 5 13853
mp 13793 13854 2053
mp 603 13855 2053
mp 600 13856 2053
mp 123 6215 13857
= 3348 3194
imp 13859 89
all 13860
imp 13861 89
= 13783 542
= 13787 542
imp 13864 294
imp 13863 13865
imp 13862 13866
= 3400 3636
imp 13868 89
all 13869
imp 13870 89
+ 12664 394
= 13872 549
+ 13811 142
= 13874 549
imp 13875 219
imp 13873 13876
imp 13871 13877
all 13878
= 4256 4133
imp 13880 89
all 13881
imp 13882 89
+ 12852 542
= 13884 720
imp 13885 13827
imp 13883 13886
all 13887
all 13888
spec 13847 127 13850
spec 13889 17 13890
spec 13879 5 13891
spec 13867 1 13892
mp 597 13893 2053
mp 600 13894 2053
mp 603 13895 2053
mp 219 13858 13896
subst 1055 5 1 13897 6231
subst 2949 1 5 13898 3034
refl 13776
law 13900
subst 13789 5 1 13899 13901
= 1 13798
refl 602
law 13904
subst 13903 602 394 2053 13905
subst 13785 602 13776 13902 13906
subst 13784 394 13776 13907 2053
mp 13777 13781 13908
mp 10793 2053 13909
intro 13910
gen 13911
mp 13775 2053 13912
intro 13913
dne 13914
mp 37 2053 13915
intro 13916
gen 13917
mp 620 2053 13918
intro 13919
dne 13920
intro 13921
mp 628 2053 2053
intro 13923
intro 13924
mp 630 2053 13925
intro 13926
dne 13927
mp 628 13922 13928
intro 13929
mp 317 2053 2053
intro 13931
intro 13932
mp 630 2053 13933
intro 13934
dne 13935
mp 317 13930 13936
intro 13937
mp 631 13938 2053
intro 13939
mp 621 2053 2053
intro 13941
intro 13942
mp 623 2053 13943
intro 13944
dne 13945
mp 621 13940 13946
intro 13947
intro 10511
intro 13949
mp 623 2053 13950
intro 13951
dne 13952
mp 616 13948 13953
intro 13954
mp 624 13955 2053
intro 13956
intro 13957
gen 13958
gen 13959
gen 13960
gen 13961
mp 637 13773 13962
intro 13963
s 13783
+ 13965 1
= 13966 13783
imp 13967 89
all 13968
imp 13969 89
spec 196 599 2053
+ 13798 1
= 13972 13783
imp 13973 89
all 13974
imp 13975 89
= 13966 13798
imp 13977 89
all 13978
imp 13979 89
* 3194 127
+ 13981 394
s 13982
+ 13983 1
* 3194 17
+ 13985 142
= 13984 13986
imp 13987 89
all 13988
imp 13989 89
+ 13986 1
= 13991 5
imp 13992 89
all 13993
imp 13994 89
= 13984 5
imp 13996 89
all 13997
imp 13998 89
imp 13995 13999
imp 13990 14000
* 3636 142
+ 14002 542
s 14003
+ 14004 1
= 14005 17
imp 14006 89
all 14007
imp 14008 89
= 14005 5
imp 14010 89
all 14011
imp 14012 89
imp 123 14013
imp 14009 14014
all 14015
s 599
spec 140 14017 2053
spec 14016 602 14018
spec 14001 599 14019
+ 13782 593
+ 14021 1
= 14022 13798
imp 14023 89
all 14024
imp 14025 89
= 13966 14021
imp 14027 89
all 14028
imp 14029 89
+ 13981 3194
= 13984 14031
imp 14032 89
all 14033
imp 14034 89
+ 14031 1
= 14036 5
imp 14037 89
all 14038
imp 14039 89
imp 14040 13999
imp 14035 14041
+ 598 591
spec 14016 14043 14018
spec 14042 602 14044
+ 13782 591
+ 14046 1
= 14047 14021
imp 14048 89
all 14049
imp 14050 89
= 13966 14046
imp 14052 89
all 14053
imp 14054 89
+ 13981 593
= 13984 14056
imp 14057 89
all 14058
imp 14059 89
+ 14056 1
= 14061 5
imp 14062 89
all 14063
imp 14064 89
imp 14065 13999
imp 14060 14066
+ 598 313
spec 14016 14068 14018
spec 14067 14043 14069
= 14017 14068
= 13965 1
imp 14072 13999
spec 125 14017 2053
spec 14073 14068 14074
= 1 14046
addS 598 127
law 14077
refl 14068
law 14079
subst 14076 14068 14017 14078 14080
mp 14071 14075 14081
mp 14055 14070 14082
+ 13782 1
= 14084 13782
imp 14085 89
all 14086
imp 14087 89
+ 13981 1
= 14089 13981
imp 14090 89
all 14091
imp 14092 89
+ 13981 5
= 14061 14094
imp 14095 89
all 14096
imp 14097 89
imp 4048 14098
imp 14093 14099
+ 14002 1
= 14101 14002
imp 14102 89
all 14103
imp 14104 89
+ 14002 17
+ 14106 1
+ 14002 5
= 14107 14108
imp 14109 89
all 14110
imp 14111 89
imp 123 14112
imp 14105 14113
all 14114
* 4133 394
+ 14116 1
= 14117 127
imp 14118 89
all 14119
imp 14120 89
+ 14116 17
+ 14122 1
= 14123 150
imp 14124 89
all 14125
imp 14126 89
imp 123 14127
imp 14121 14128
all 14129
all 14130
spec 159 598 2053
spec 14131 598 14132
spec 14115 313 14133
spec 14100 591 14134
spec 107 598 2053
mp 14088 14135 14136
mp 597 14137 2053
mp 14051 14083 14138
mp 14030 14045 14139
+ 12556 1
= 14141 13798
imp 14142 89
all 14143
imp 14144 89
= 14022 12556
imp 14146 89
all 14147
imp 14148 89
= 14036 13985
imp 14150 89
all 14151
imp 14152 89
+ 13985 1
= 14154 5
imp 14155 89
all 14156
imp 14157 89
imp 14158 14040
imp 14153 14159
+ 14002 3636
+ 14161 1
= 14162 17
imp 14163 89
all 14164
imp 14165 89
= 14162 5
imp 14167 89
all 14168
imp 14169 89
imp 123 14170
imp 14166 14171
all 14172
spec 140 14043 2053
spec 14173 601 14174
spec 14160 602 14175
* 593 183
+ 14177 1
= 14178 12556
imp 14179 89
all 14180
imp 14181 89
= 14022 14177
imp 14183 89
all 14184
imp 14185 89
* 3194 313
= 14036 14187
imp 14188 89
all 14189
imp 14190 89
+ 14187 1
= 14192 5
imp 14193 89
all 14194
imp 14195 89
imp 14196 14040
imp 14191 14197
* 591 6
spec 14173 14199 14174
spec 14198 601 14200
= 14043 14199
= 14021 1
imp 14203 14040
spec 125 14043 2053
spec 14204 14199 14205
= 1 14177
mulS 591 5
law 14208
refl 14199
law 14210
subst 14207 14199 14043 14209 14211
mp 14202 14206 14212
mp 14186 14201 14213
= 3400 3194
imp 14215 89
all 14216
imp 14217 89
= 14192 12664
imp 14219 89
all 14220
imp 14221 89
imp 3100 14222
imp 14218 14223
= 4256 3636
imp 14225 89
all 14226
imp 14227 89
* 3636 17
+ 14229 1
= 14230 12852
imp 14231 89
all 14232
imp 14233 89
imp 123 14234
imp 14228 14235
all 14236
= 5145 127
imp 14238 89
all 14239
imp 14240 89
* 4133 17
+ 14242 1
= 14243 163
imp 14244 89
all 14245
imp 14246 89
imp 123 14247
imp 14241 14248
all 14249
all 14250
spec 172 591 2053
spec 14251 591 14252
spec 14237 6 14253
spec 14224 1 14254
spec 107 591 2053
mp 4182 14255 14256
mp 201 14257 2053
mp 14182 14214 14258
mp 14149 14176 14259
= 602 602
spec 14143 17 2053
mp 14261 14262 13905
intro 14263
mp 14145 14260 14264
mp 14026 14140 14265
mp 13980 14020 14266
= 602 599
= 13798 1
imp 14269 13995
spec 125 602 2053
spec 14270 599 14271
= 1 13783
refl 599
law 14274
subst 14273 599 394 2053 14275
subst 14269 394 599 14276 2053
mp 14268 14272 14277
mp 13976 14267 14278
mp 13970 13971 14279
intro 14280
imp 219 89
spec 589 1 2053
spec 588 5 14283
mp 14282 14284 2053
mp 201 14281 14285
intro 14286
dne 14287
intro 14288
intro 14289
intro 14290
gen 14291
gen 14292
gen 14293
gen 14294
gen 14295
gen 14296
mp 612 13964 14297
intro 14298
imp 2949 89
spec 225 1 2053
spec 224 5 14301
mp 219 14302 12387
imp 941 136
spec 125 5 2053
spec 14304 1 14305
subst 2949 1 5 2053 3034
mp 119 14306 14307
mp 123 2053 14308
intro 14309
mp 14300 14303 14310
intro 14311
gen 14312
gen 14313
mp 590 14299 14314
intro 14315
+ 5 347
= 14317 142
spec 1834 347 2053
* 5 458
+ 17 14320
= 14321 1
spec 8897 347 8898
subst 14322 348 142 13748 14323
mp 14318 14319 14324
intro 14325
mp 1836 2053 14326
intro 14327
gen 14328
mp 351 13743 14329
intro 14330
dne 14331
intro 14332
gen 14333
gen 14334
gen 14335
gen 14336
mp 587 14316 14337
intro 14338
s 11004
* 14340 1
* 2007 17
s 14342
= 14341 14343
imp 14344 89
all 14345
imp 14346 89
imp 959 14347
all 14348
imp 14349 89
all 14350
imp 219 398
imp 259 14352
all 14353
* 6 542
s 14355
* 14356 1
* 12891 17
s 14358
= 14357 14359
imp 14360 89
all 14361
imp 14362 89
imp 453 14363
all 14364
imp 14365 89
all 14366
imp 14367 89
imp 14354 14368
imp 389 14369
spec 472 17 2053
spec 14370 5 14371
mp 523 14372 2053
mp 530 14373 2053
+ 2012 127
= 5 14375
imp 14376 89
all 14377
imp 14378 89
imp 14379 89
imp 13622 14380
imp 14381 89
imp 729 12800
imp 713 14383
all 14384
all 14385
imp 14386 89
imp 14382 14387
imp 14388 89
imp 14389 89
all 14390
imp 14391 89
s 13745
* 457 394
+ 14394 17
* 14393 14395
+ 394 14396
= 14397 492
imp 14398 89
all 14399
imp 14400 89
imp 14401 89
imp 490 14402
imp 14403 89
* 2068 127
s 14405
* 2067 549
+ 14407 142
* 14406 14408
+ 549 14409
= 14410 551
imp 14411 89
all 14412
imp 14413 89
imp 14414 89
imp 548 14415
imp 14416 89
imp 558 14417
imp 541 14418
all 14419
all 14420
imp 14421 89
imp 14404 14422
imp 14423 89
s 338
* 332 142
+ 14426 5
* 14425 14427
+ 142 14428
spec 14390 14429 2053
= 25 457
imp 14431 89
all 14432
imp 14433 89
imp 136 5218
spec 190 5 2053
spec 14435 332 14436
= 143 457
imp 14438 89
all 14439
imp 14440 89
imp 4052 136
imp 10927 14442
spec 3149 127 3150
spec 14443 332 14444
mp 8300 14445 2053
+ 1722 1
= 14447 457
imp 14448 89
all 14449
imp 14450 89
= 143 1722
imp 14452 89
all 14453
imp 14454 89
= 2062 1915
imp 14456 89
all 14457
imp 14458 89
+ 1915 1
= 14460 5
imp 14461 89
all 14462
imp 14463 89
imp 14464 4052
imp 14459 14465
spec 4061 3057 4062
spec 14466 332 14467
= 127 3057
spec 12275 3057 12276
= 1 1722
spec 56 127 2053
refl 3057
law 14473
subst 14471 3057 127 14472 14474
mp 14469 14470 14475
mp 14455 14468 14476
= 14460 598
imp 14478 89
all 14479
imp 14480 89
imp 4052 14481
imp 10889 14482
= 246 593
imp 14484 89
all 14485
imp 14486 89
= 6718 12556
imp 14488 89
all 14489
imp 14490 89
imp 123 14491
imp 14487 14492
all 14493
= 6718 163
imp 14495 89
all 14496
imp 14497 89
imp 123 14498
imp 523 14499
all 14500
all 14501
spec 172 51 2053
spec 14502 183 14503
spec 14494 127 14504
spec 14483 127 14505
spec 250 17 2053
mp 10885 14506 14507
mp 2061 14508 2865
mp 14451 14477 14509
mp 14441 14446 14510
mp 14434 14437 14511
mp 490 2053 14512
* 1 14427
+ 14514 142
* 14515 333
+ 14516 5
= 14429 14517
spec 14399 14515 2053
s 500
* 14520 14395
+ 394 14521
* 1 14395
+ 14523 394
* 14524 458
+ 14525 17
= 14522 14526
s 13623
* 2006 542
+ 14529 5
* 14528 14530
+ 542 14531
* 1 14530
+ 14533 542
* 14534 2007
+ 14535 5
= 14532 14536
all 14537
s 13642
* 2067 17
+ 14540 5
* 14539 14541
+ 17 14542
* 1 14541
+ 14544 17
* 14545 2068
+ 14546 5
= 14543 14547
all 14548
all 14549
spec 485 332 2053
spec 14550 142 14551
spec 14538 5 14552
spec 14527 1 14553
mp 14518 14519 14554
intro 14555
mp 14401 14513 14556
intro 14557
mp 14404 2053 14558
= 13685 14409
imp 14560 89
all 14561
imp 14562 89
* 1578 1
= 14564 5
imp 14565 89
all 14566
imp 14567 89
+ 720 5
= 14569 1745
imp 14570 89
all 14571
imp 14572 89
imp 14573 89
imp 1744 14574
imp 14575 89
imp 14568 14576
imp 1752 14577
+ 14529 127
* 14343 14579
* 1620 1
= 14581 5
imp 14582 89
all 14583
imp 14584 89
+ 1625 5
= 14586 1627
imp 14587 89
all 14588
imp 14589 89
imp 14590 89
imp 1624 14591
imp 14592 89
imp 14585 14593
imp 1634 14594
all 14595
* 1754 1
= 14597 5
imp 14598 89
all 14599
imp 14600 89
+ 1759 5
= 14602 2170
imp 14603 89
all 14604
imp 14605 89
imp 14606 89
imp 2169 14607
imp 14608 89
imp 14601 14609
imp 2177 14610
all 14611
all 14612
= 1800 492
imp 14614 89
all 14615
imp 14616 89
imp 14617 89
imp 490 14618
imp 14619 89
+ 1800 5
= 14621 492
imp 14622 89
all 14623
imp 14624 89
imp 14625 89
imp 490 14626
imp 14627 89
imp 504 14628
imp 14620 14629
all 14630
all 14631
all 14632
spec 518 542 2053
spec 14633 394 14634
spec 14613 5 14635
spec 14596 1 14636
spec 14578 14580 14637
mp 558 14638 2053
= 13685 14406
imp 14640 89
all 14641
imp 14642 89
* 3194 549
s 14644
* 14645 142
s 14646
= 14564 14647
imp 14648 89
all 14649
imp 14650 89
* 14647 5
= 14564 14652
imp 14653 89
all 14654
imp 14655 89
imp 14651 14656
= 14581 17
imp 14658 89
all 14659
imp 14660 89
= 14581 69
imp 14662 89
all 14663
imp 14664 89
imp 14661 14665
all 14666
spec 279 14340 2053
spec 14667 14343 14668
spec 14657 14579 14669
* 6 549
s 14671
* 14672 1
= 14673 14647
imp 14674 89
all 14675
imp 14676 89
imp 2139 14677
spec 14678 5 2053
mp 541 14679 2053
mp 14643 14670 14680
mp 14563 14639 14681
intro 14682
intro 14683
gen 14684
gen 14685
mp 14421 14559 14686
intro 14687
mp 14424 14430 14688
intro 14689
mp 14392 2053 14690
intro 14691
gen 14692
mp 14351 14374 14693
intro 14694
dne 14695
intro 14696
intro 14697
intro 14698
gen 14699
gen 14700
gen 14701
gen 14702
mp 582 14339 14703
intro 14704
mp 490 2053 2053
intro 14706
intro 14707
mp 498 2053 14708
intro 14709
dne 14710
mp 490 2053 14711
mp 496 2053 2053
intro 14713
intro 14714
mp 498 2053 14715
intro 14716
dne 14717
+ 542 17
= 14719 14375
imp 14720 89
all 14721
imp 14722 89
= 13623 17
imp 14724 89
all 14725
+ 549 127
+ 2073 142
= 14727 14728
imp 14729 89
all 14730
imp 14731 89
* 8 2007
+ 14733 127
= 14719 14734
spec 14730 8 2053
* 18 2068
+ 14737 142
= 3066 14738
* 5 2007
+ 14740 127
= 1 549
refl 542
law 14743
subst 14742 542 14741 2053 14744
* 17 2068
+ 14746 142
+ 14747 1
= 14748 14738
* 2068 5
= 1 14750
refl 13623
law 14752
subst 14751 13623 17 2053 14753
subst 1036 17 13623 14754 3462
+ 14747 14750
= 14756 1
* 1 7605
+ 6998 127
+ 7606 14759
+ 5 14760
+ 7093 14761
+ 14758 14762
+ 1 14763
= 1 14738
= 14738 1
+ 7606 6998
+ 5 14767
+ 7093 14768
+ 14758 14769
+ 1 14770
+ 14771 127
* 5 7609
* 17 7609
+ 14774 7000
+ 17 14775
+ 7162 14776
+ 14773 14777
+ 5 14778
+ 14779 142
= 14780 1
+ 14770 127
+ 1 14782
+ 14778 142
+ 5 14784
= 14785 8
= 14784 1
+ 14769 127
+ 14758 14788
+ 14777 142
+ 14773 14790
+ 14773 1
= 14791 14792
= 14790 1
+ 14768 127
+ 7093 14795
+ 14776 142
+ 7162 14797
= 14798 11875
= 14797 1
+ 14767 127
+ 5 14801
+ 14775 142
+ 17 14803
= 14804 25
+ 14775 1
+ 14774 11931
= 14806 14807
* 127 7400
+ 14809 5
+ 14810 1
+ 14809 8
= 14811 14812
all 14813
spec 23 7606 2053
spec 14814 6998 14815
spec 14808 127 14816
refl 14802
law 14818
subst 14805 14801 14760 14817 14819
+ 14776 1
+ 17 14806
= 14821 14822
+ 127 8
= 174 14824
all 14825
spec 23 5 2053
spec 14826 14767 14827
spec 14823 127 14828
subst 14800 14802 14761 14820 14829
refl 14796
law 14831
subst 14799 14795 14761 14830 14832
+ 14777 1
+ 7162 14821
= 14834 14835
+ 7185 5
+ 14837 1
+ 7185 8
= 14838 14839
all 14840
spec 23 7093 2053
spec 14841 14768 14842
spec 14836 127 14843
subst 14794 14796 14762 14833 14844
refl 14789
law 14846
subst 14793 14788 14762 14845 14847
+ 14778 1
+ 14773 14834
= 14849 14850
* 17 7400
+ 14852 5
+ 14853 1
+ 14852 8
= 14854 14855
all 14856
spec 23 14758 2053
spec 14857 14769 14858
spec 14851 127 14859
subst 14787 14789 14763 14848 14860
refl 14783
law 14862
subst 14786 14782 14763 14861 14863
+ 14779 1
+ 5 14849
= 14865 14866
spec 23 1 2053
spec 22 14770 14868
spec 14867 127 14869
subst 14781 14783 14764 14864 14870
= 14738 9619
= 14737 1
+ 7605 394
+ 51 14874
* 13 14875
+ 7609 542
+ 51 14877
* 3056 14878
= 14879 1
+ 14758 7093
+ 1 14881
+ 14882 14768
+ 14773 7162
+ 5 14884
+ 14885 14776
= 14886 1
+ 14881 14768
+ 1 14888
+ 14884 14776
+ 5 14890
= 14891 8
+ 14884 1
+ 14773 11875
= 14893 14894
spec 14857 7093 14858
spec 14895 14768 14896
refl 14889
law 14898
subst 14892 14888 14770 14897 14899
+ 14885 1
+ 5 14893
= 14901 14902
spec 22 14881 14868
spec 14903 14768 14904
subst 14887 14889 14771 14900 14905
* 1 14875
* 5 14875
+ 14907 14908
* 5 14878
* 17 14878
+ 14910 14911
= 14912 1
+ 14882 14908
+ 14885 14911
= 14915 14901
= 14911 1
* 5 51
* 5 14874
+ 14918 14919
* 17 14877
+ 6077 14921
= 14922 1
+ 5 14919
+ 17 14921
= 14925 25
+ 7609 1
* 17 14927
+ 14774 70
= 14928 14929
* 127 8
+ 163 268
= 14931 14932
all 14933
spec 74 5 2053
spec 14934 7605 14935
spec 14930 394 14936
refl 14924
law 14938
subst 14926 14919 14767 14937 14939
+ 1 14921
= 14922 14941
spec 53 5 2053
refl 14920
law 14944
subst 14942 14918 5 14943 14945
subst 14923 14924 14768 14940 14946
* 17 246
+ 6077 70
= 14948 14949
spec 14934 51 14935
spec 14950 14874 14951
subst 14917 14920 14768 14947 14952
refl 14914
law 14954
subst 14916 14908 14768 14953 14955
+ 1 14911
= 14912 14957
= 14910 1
* 1 14874
+ 52 14960
* 5 14877
+ 14918 14962
= 14963 1
+ 1 14960
+ 5 14962
= 14966 8
* 5 14927
+ 14773 59
= 14968 14969
spec 74 1 2053
spec 73 7605 14971
spec 14970 394 14972
refl 14965
law 14974
subst 14967 14960 14881 14973 14975
+ 1 14962
= 14963 14977
spec 53 1 2053
refl 14961
law 14980
subst 14978 52 1 14979 14981
subst 14964 14965 14882 14976 14982
* 5 246
+ 14918 59
= 14984 14985
spec 73 51 14971
spec 14986 14874 14987
subst 14959 14961 14882 14983 14988
refl 14909
law 14990
subst 14958 14907 14882 14989 14991
subst 14913 14914 14883 14956 14992
* 3056 1
+ 59 70
= 14994 14995
spec 80 1 2053
spec 79 5 14997
spec 14996 14875 14998
subst 14880 14909 14883 14993 14999
subst 14880 14883 14771 14906 15000
* 13 2007
* 3056 2068
= 15003 14994
= 2068 1
+ 14874 51
+ 14877 51
= 15007 1
+ 51 394
+ 7605 15009
+ 7609 246
+ 51 14927
= 15011 15012
+ 7400 8
+ 7400 1
+ 5 15015
= 15014 15016
all 15017
spec 34 7605 2053
spec 15018 51 15019
spec 15013 394 15020
+ 394 51
+ 7605 15022
+ 542 51
+ 7609 15024
= 15025 14927
spec 10040 51 10041
refl 15023
law 15028
subst 15026 15022 15009 15027 15029
+ 14877 1
+ 7609 3598
= 15031 15032
+ 7400 5
+ 15034 1
= 15035 15014
all 15036
spec 23 7605 2053
spec 15037 394 15038
spec 15033 51 15039
subst 15008 15023 15010 15030 15040
subst 15008 15010 14875 15021 15041
s 14874
= 1 15007
+ 14874 0
s 15045
+ 14877 0
s 15047
= 15048 208
add0 14874
law 15050
refl 15046
law 15052
subst 15049 15045 14874 15051 15053
addS 14874 0
law 15055
subst 15008 15046 15043 15054 15056
refl 15006
law 15058
subst 15044 15006 15043 15057 15059
= 2068 208
= 2067 1
+ 51 142
* 15063 394
* 15009 542
= 15065 1
+ 394 7605
spec 10040 7605 10041
+ 1915 7605
+ 2151 7609
+ 1 7609
= 15070 15071
spec 56 394 2053
refl 15069
law 15074
subst 15072 1915 394 15073 15075
* 15009 1
+ 55 814
= 15077 15078
+ 51 5
* 15080 1
+ 55 59
= 15081 15082
all 15083
spec 80 51 2053
spec 15084 142 15085
spec 15079 394 15086
subst 15066 15069 15067 15076 15087
subst 15066 15067 14874 15068 15088
= 2067 6991
= 593 1
+ 142 51
spec 9730 51 9731
= 1 15022
= 15022 1
s 11744
+ 394 0
s 15097
= 15098 208
add0 142
law 15100
refl 15096
law 15102
subst 15099 11744 142 15101 15103
addS 142 0
law 15105
subst 15095 15096 591 15104 15106
refl 15092
law 15108
subst 15094 15092 591 15107 15109
subst 15091 15092 15063 15093 15110
refl 2006
law 15112
subst 15090 591 15063 15111 15113
subst 15062 15064 14874 15089 15114
refl 2007
law 15116
subst 15061 2006 14874 15115 15117
subst 15005 15043 15006 15060 15118
subst 15005 15006 14875 15042 15119
refl 15002
law 15121
subst 15004 2007 14875 15120 15122
= 14737 2073
refl 14733
law 15125
subst 15124 8 13 12141 15126
subst 14873 15002 14876 15123 15127
subst 14873 14876 14771 15001 15128
refl 14734
law 15130
subst 14872 14733 14771 15129 15131
subst 14766 14772 14764 14871 15132
subst 14765 14734 14764 15133 15131
+ 14761 14882
+ 7000 142
+ 14774 15136
+ 17 15137
+ 15138 14885
= 15139 1
+ 7093 14760
+ 14758 15141
+ 1 15142
+ 5 15143
+ 7162 15137
+ 14773 15145
+ 5 15146
+ 17 15147
= 15148 1
+ 5 15142
+ 1 15150
+ 17 15146
+ 5 15152
= 15153 8
= 15152 1
+ 5 15141
+ 14758 15156
+ 17 15145
+ 14773 15158
= 15159 14792
+ 17 11875
+ 7162 25
= 15161 15162
+ 5 128
= 14824 15164
all 15165
spec 34 5 2053
spec 15166 7093 15167
spec 15163 14760 15168
refl 15157
law 15170
subst 15160 15156 14762 15169 15171
+ 17 14792
+ 14773 25
= 15173 15174
spec 15166 14758 15167
spec 15175 15141 15176
subst 15155 15157 14763 15172 15177
refl 15151
law 15179
subst 15154 15150 14763 15178 15180
spec 15166 1 15167
spec 32 15142 15182
subst 15149 15151 14764 15181 15183
+ 14760 14882
+ 5 15185
+ 15137 14885
+ 17 15187
= 15188 25
= 15187 1
+ 7093 14759
+ 14758 15191
+ 1 15192
+ 7606 15193
+ 7162 15136
+ 14773 15195
+ 5 15196
+ 14774 15197
= 15198 1
+ 7606 15192
+ 1 15200
+ 14774 15196
+ 5 15202
= 15203 8
= 15202 1
+ 7606 15191
+ 14758 15206
+ 14774 15195
+ 14773 15208
= 15209 14792
+ 14774 11875
+ 14774 1
+ 7162 15212
= 15211 15213
+ 14809 1
+ 5 15215
= 14812 15216
all 15217
spec 34 7606 2053
spec 15218 7093 15219
spec 15214 14759 15220
refl 15207
law 15222
subst 15210 15206 15141 15221 15223
+ 14774 14792
+ 14773 15212
= 15225 15226
spec 15218 14758 15219
spec 15227 15191 15228
subst 15205 15207 15142 15224 15229
refl 15201
law 15231
subst 15204 15200 15142 15230 15232
+ 14774 8
+ 5 15212
= 15234 15235
spec 15218 1 15219
spec 15236 15192 15237
subst 15199 15201 15143 15233 15238
+ 14759 14882
+ 7606 15240
+ 15136 14885
+ 14774 15242
= 15243 15212
= 15242 1
+ 14758 11873
+ 1 15246
+ 6998 15247
+ 7162 142
+ 14773 15249
+ 5 15250
+ 7000 15251
= 15252 1
+ 6998 15246
+ 1 15254
+ 7000 15250
+ 5 15256
= 15257 8
= 15256 1
+ 6998 11873
+ 14758 15260
+ 7000 15249
+ 14773 15262
= 15263 14792
+ 7000 11875
+ 7162 11931
= 15265 15266
+ 9667 8
+ 9667 1
+ 5 15269
= 15268 15270
all 15271
spec 34 6998 2053
spec 15272 7093 15273
spec 15267 127 15274
refl 15261
law 15276
subst 15264 15260 15191 15275 15277
+ 7000 14792
+ 14773 11931
= 15279 15280
spec 15272 14758 15273
spec 15281 11873 15282
subst 15259 15261 15192 15278 15283
refl 15255
law 15285
subst 15258 15254 15192 15284 15286
+ 7000 8
+ 5 11931
= 15288 15289
spec 15272 1 15273
spec 15290 15246 15291
subst 15253 15255 15193 15287 15292
+ 127 14882
+ 6998 15294
+ 142 14885
+ 7000 15296
= 15297 11931
= 15296 1
+ 127 14881
+ 1 15300
+ 142 14884
+ 5 15302
= 15303 8
= 15302 1
+ 14758 11886
+ 14773 11888
= 15307 14792
refl 15306
law 15309
subst 15308 11886 11873 11891 15310
+ 142 14792
+ 14773 143
= 15312 15313
+ 394 8
+ 5 2062
= 15315 15316
all 15317
spec 34 127 2053
spec 15318 14758 15319
spec 15314 7093 15320
subst 15305 15306 15246 15311 15321
refl 15301
law 15323
subst 15304 15300 15246 15322 15324
spec 15318 1 15319
spec 11881 14881 15326
subst 15299 15301 15247 15325 15327
refl 15295
law 15329
subst 15298 15294 15247 15328 15330
+ 15136 1
+ 7000 143
= 15332 15333
+ 9667 5
+ 15335 1
= 15336 15268
all 15337
spec 23 6998 2053
spec 15338 127 15339
spec 15334 14882 15340
subst 15245 15295 15248 15331 15341
subst 15245 15248 15193 15293 15342
refl 15241
law 15344
subst 15244 15240 15193 15343 15345
+ 15137 1
+ 14774 15332
= 15347 15348
spec 14814 14759 14815
spec 15349 14882 15350
subst 15190 15241 15194 15346 15351
subst 15190 15194 15143 15239 15352
refl 15186
law 15354
subst 15189 15185 15143 15353 15355
+ 15138 1
+ 17 15347
= 15357 15358
spec 14826 14760 14827
spec 15359 14882 15360
subst 15140 15186 15144 15356 15361
subst 15140 15144 14764 15184 15362
+ 14761 13623
+ 15138 14750
= 15365 15357
= 14750 1
* 14875 1
* 14878 5
= 15369 1
* 14874 1
+ 55 15371
* 14877 5
+ 3042 15373
= 15374 1
+ 1 15371
+ 5 15373
= 15377 8
= 15373 1
+ 8103 814
* 7609 5
+ 15381 876
= 15382 1
+ 14758 814
+ 14773 876
= 15385 14792
refl 15384
law 15387
subst 15386 814 7093 7290 15388
= 15382 12406
= 15381 1
* 142 7093
* 394 7162
= 15393 1
* 6853 394
* 6998 1
* 5 814
= 15396 15397
spec 85 142 8168
spec 15398 394 15399
* 749 394
* 811 542
= 15402 6991
refl 15401
law 15404
subst 15403 749 6853 7299 15405
= 1 15402
spec 7628 1 7629
spec 8089 394 15408
subst 15407 15401 15392 15409 15405
subst 15394 15401 15395 15406 15410
subst 15394 15395 14758 15400 15411
* 394 876
= 15413 814
refl 8104
law 15415
subst 15414 814 7093 7290 15416
spec 7643 1 7644
subst 15391 8104 15392 15417 15418
subst 15391 15392 14758 15412 15419
refl 15380
law 15421
subst 15390 8103 14758 15420 15422
subst 15383 15384 14881 15389 15423
* 14877 1
+ 7641 878
= 15425 15426
* 15034 1
* 7400 1
+ 15429 59
= 15428 15430
all 15431
spec 80 7605 2053
spec 15432 394 15433
spec 15427 1 15434
subst 15379 15380 14881 15424 15435
refl 15376
law 15437
subst 15378 15371 14881 15436 15438
+ 1 15373
= 15374 15440
spec 56 1 2053
refl 15372
law 15443
subst 15441 55 1 15442 15444
subst 15375 15376 14882 15439 15445
* 14878 1
+ 55 15425
= 15447 15448
spec 15084 14874 15085
spec 15449 1 15450
subst 15370 15372 14882 15446 15451
= 14750 64
subst 15453 2007 14875 15120 14753
subst 15367 15368 14882 15452 15454
refl 15364
law 15456
subst 15366 13623 14882 15455 15457
+ 1 14750
= 14756 15459
= 14747 1
= 14747 9619
= 14746 1
= 14746 70
refl 14740
law 15465
subst 15464 2007 14875 15120 15466
subst 15463 14908 14768 14953 15467
refl 14741
law 15469
subst 15462 14740 14768 15468 15470
subst 15461 14795 14761 14830 15471
+ 14741 13623
refl 15473
law 15474
subst 15460 14741 14761 15472 15475
subst 14757 15364 15135 15458 15476
subst 14757 15135 14764 15363 15477
subst 14757 14764 14734 15134 15478
subst 14749 13623 17 14755 15479
subst 14739 14741 542 14745 15480
mp 14735 14736 15481
intro 15482
mp 14732 2053 15483
intro 15484
gen 15485
mp 14726 2053 15486
intro 15487
dne 15488
mp 14723 2053 15489
intro 15490
gen 15491
mp 495 14718 15492
intro 15493
dne 15494
mp 509 14712 15495
intro 15496
intro 15497
intro 15498
gen 15499
gen 15500
gen 15501
gen 15502
gen 15503
mp 519 14705 15504
intro 15505
* 696 926
+ 127 15507
= 15508 1
* 1 6983
* 127 127
* 17 15511
* 1 15512
+ 17 1279
+ 5 15514
+ 15513 15515
+ 8153 15516
+ 15510 15517
+ 64 15518
* 5 926
+ 15520 127
* 15521 591
+ 15522 17
= 1 15523
= 15523 1
+ 15513 15514
+ 8153 15526
+ 15510 15527
+ 64 15528
+ 15529 5
* 5 1274
* 142 142
* 127 15532
* 5 15533
+ 127 6013
+ 15534 15535
+ 7099 15536
+ 15531 15537
+ 6045 15538
+ 15539 17
= 15540 1
+ 15528 5
+ 64 15542
+ 15538 17
+ 6045 15544
= 15545 7712
= 15544 1
+ 15527 5
+ 15510 15548
+ 15537 17
+ 15531 15550
+ 15531 1
= 15551 15552
= 15550 1
+ 15526 5
+ 8153 15555
+ 15536 17
+ 7099 15557
+ 7099 1
= 15558 15559
= 15557 1
+ 15514 5
+ 15513 15562
+ 15535 17
+ 15534 15564
+ 15534 1
= 15565 15566
= 15564 1
+ 5 1279
+ 17 15569
+ 127 25
+ 17 128
= 15571 15572
spec 11882 5 11883
spec 15573 1279 15574
+ 1279 5
+ 17 15576
+ 6013 17
+ 127 15578
= 15579 128
+ 6013 1
+ 1 6013
= 15581 15582
spec 15 1279 2053
spec 15583 5 15584
refl 15577
law 15586
subst 15580 15576 15569 15585 15587
+ 15535 1
+ 127 15581
= 15589 15590
spec 11901 1279 11902
spec 15591 5 15592
subst 15568 15577 15570 15588 15593
subst 15568 15570 15515 15575 15594
refl 15563
law 15596
subst 15567 15562 15515 15595 15597
+ 15536 1
+ 15534 15589
= 15599 15600
* 394 394
* 142 15602
* 17 15603
+ 15604 5
+ 15605 1
+ 15604 8
= 15606 15607
all 15608
spec 23 15513 2053
spec 15609 15514 15610
spec 15601 5 15611
subst 15561 15563 15516 15598 15612
refl 15556
law 15614
subst 15560 15555 15516 15613 15615
+ 15537 1
+ 7099 15599
= 15617 15618
* 17 7605
+ 15620 5
+ 15621 1
+ 15620 8
= 15622 15623
all 15624
spec 23 8153 2053
spec 15625 15526 15626
spec 15619 5 15627
subst 15554 15556 15517 15616 15628
refl 15549
law 15630
subst 15553 15548 15517 15629 15631
+ 15538 1
+ 15531 15617
= 15633 15634
* 17 6980
+ 15636 5
+ 15637 1
+ 15636 8
= 15638 15639
all 15640
spec 23 15510 2053
spec 15641 15527 15642
spec 15635 5 15643
subst 15547 15549 15518 15632 15644
refl 15543
law 15646
subst 15546 15542 15518 15645 15647
+ 15539 1
+ 6045 15633
= 15649 15650
+ 15576 1
+ 1279 8
= 15652 15653
all 15654
spec 23 64 2053
spec 15655 15528 15656
spec 15651 5 15657
subst 15541 15543 15519 15648 15658
= 15523 42
= 15522 1
+ 8153 17
+ 64 15662
+ 51 127
* 15663 15664
+ 7099 127
+ 6045 15666
* 15667 15063
= 15668 1
+ 64 15510
+ 15670 15527
+ 6045 15531
+ 15672 1
+ 6045 15552
= 15673 15674
spec 15655 15510 15656
spec 15675 15527 15676
* 64 15664
* 15662 15664
+ 15678 15679
* 6045 15063
* 15666 15063
+ 15681 15682
= 15683 1
+ 15670 15679
+ 15672 15682
= 15686 15673
= 15682 1
+ 8153 15513
+ 15689 15514
+ 7099 15534
+ 15691 1
+ 7099 15566
= 15692 15693
spec 15625 15513 15626
spec 15694 15514 15695
* 8153 15664
* 17 15664
+ 15697 15698
* 7099 15063
* 127 15063
+ 15700 15701
= 15702 1
+ 15689 15698
+ 15691 15701
= 15705 15692
= 15701 1
+ 6077 1279
* 127 51
+ 15709 6013
= 15710 15582
refl 15708
law 15712
subst 15711 6077 17 6078 15713
* 127 246
+ 15709 268
= 15715 15716
* 142 8
+ 747 749
= 15718 15719
all 15720
spec 74 17 2053
spec 15721 51 15722
spec 15717 127 15723
subst 15707 15708 15514 15714 15724
refl 15704
law 15726
subst 15706 15698 15514 15725 15727
+ 1 15701
= 15702 15729
= 15700 1
* 8153 51
* 8153 127
+ 15732 15733
* 7099 51
* 7099 142
+ 15735 15736
= 15737 1
+ 8153 15733
+ 7099 15736
= 15740 15559
= 15736 1
* 1279 127
* 1 15743
* 6013 142
* 5 15745
= 15746 59
spec 8215 127 8216
refl 15744
law 15749
subst 15747 15743 15512 15748 15750
* 7099 1
* 5 8213
= 15752 15753
spec 85 1279 8168
spec 15754 127 15755
subst 15742 15744 15513 15751 15756
refl 15739
law 15758
subst 15741 15733 15513 15757 15759
+ 1 15736
= 15737 15761
spec 53 8153 2053
refl 15734
law 15764
subst 15762 15732 8153 15763 15765
subst 15738 15739 15689 15760 15766
* 7099 246
+ 15735 15752
= 15768 15769
* 15620 8
* 15620 5
* 15620 1
+ 15772 15773
= 15771 15774
all 15775
spec 74 8153 2053
spec 15776 51 15777
spec 15770 127 15778
subst 15731 15734 15689 15767 15779
refl 15699
law 15781
subst 15730 15697 15689 15780 15782
subst 15703 15704 15690 15728 15783
* 15666 1
+ 15752 268
= 15785 15786
* 15621 1
+ 15773 59
= 15788 15789
all 15790
spec 80 8153 2053
spec 15791 17 15792
spec 15787 15664 15793
subst 15688 15699 15690 15784 15794
subst 15688 15690 15527 15696 15795
refl 15685
law 15797
subst 15687 15679 15527 15796 15798
+ 1 15682
= 15683 15800
= 15681 1
* 64 51
* 64 127
+ 15803 15804
* 6045 51
* 6045 142
+ 15806 15807
= 15808 1
+ 64 15804
+ 6045 15807
= 15811 7712
* 6045 1
* 5 70
= 15813 15814
spec 85 5 8168
spec 15815 127 15816
refl 15810
law 15818
subst 15812 15804 15510 15817 15819
+ 1 15807
= 15808 15821
spec 53 64 2053
refl 15805
law 15824
subst 15822 15803 64 15823 15825
subst 15809 15810 15670 15820 15826
* 6045 246
+ 15806 15813
= 15828 15829
* 1279 8
* 1279 5
+ 15832 8187
= 15831 15833
all 15834
spec 74 64 2053
spec 15835 51 15836
spec 15830 127 15837
subst 15802 15805 15670 15827 15838
refl 15680
law 15840
subst 15801 15678 15670 15839 15841
subst 15684 15685 15671 15799 15842
* 15667 1
+ 15813 15785
= 15844 15845
* 15576 1
+ 8187 59
= 15847 15848
all 15849
spec 80 64 2053
spec 15850 15662 15851
spec 15846 15664 15852
subst 15669 15680 15671 15843 15853
subst 15669 15671 15529 15677 15854
* 15663 313
* 15667 591
= 15857 15844
= 591 1
+ 127 51
spec 9620 51 9621
= 1 15092
= 15092 1
s 8771
= 15096 208
refl 15864
law 15866
subst 15865 8771 127 8773 15867
addS 127 0
law 15869
subst 15863 15864 313 15868 15870
refl 15860
law 15872
subst 15862 15860 313 15871 15873
subst 15859 15860 15664 15861 15874
refl 15856
law 15876
subst 15858 313 15664 15875 15877
* 1 591
= 15522 15879
= 15521 1
+ 64 8153
+ 15882 17
+ 6045 7099
+ 15884 1
+ 6045 15559
= 15885 15886
spec 15655 8153 15656
spec 15887 17 15888
= 15521 3066
= 15520 1
* 1 15569
* 5 25
+ 6045 59
= 15893 15894
spec 73 5 14971
spec 15895 1279 15896
= 15520 59
= 926 1
= 926 42
refl 475
law 15901
subst 15900 378 1279 6856 15902
subst 15899 15576 15569 15585 15903
refl 478
law 15905
subst 15898 475 15569 15904 15906
subst 15891 15892 15882 15897 15907
refl 479
law 15909
subst 15890 478 15882 15908 15910
subst 15881 15883 15663 15889 15911
refl 480
law 15913
subst 15880 479 15663 15912 15914
subst 15661 15856 15665 15878 15915
subst 15661 15665 15529 15855 15916
refl 481
law 15918
subst 15660 480 15529 15917 15919
subst 15525 15530 15519 15659 15920
subst 15524 481 15519 15921 15919
+ 15513 15569
+ 8153 15923
+ 15510 15924
+ 64 15925
+ 17 15926
+ 17 6013
+ 15534 15928
+ 7099 15929
+ 15531 15930
+ 6045 15931
+ 127 15932
= 15933 1
+ 17 15925
+ 64 15935
+ 127 15931
+ 6045 15937
= 15938 7712
= 15937 1
+ 17 15924
+ 15510 15941
+ 127 15930
+ 15531 15943
= 15944 15552
= 15943 1
+ 17 15923
+ 8153 15947
+ 127 15929
+ 7099 15949
= 15950 15559
= 15949 1
+ 15513 15570
+ 127 15928
+ 15534 15954
= 15955 15566
refl 15953
law 15957
subst 15956 15570 15515 15575 15958
+ 127 15566
+ 15534 128
= 15960 15961
spec 11882 15513 11883
spec 15962 15569 15963
subst 15952 15953 15516 15959 15964
refl 15948
law 15966
subst 15951 15947 15516 15965 15967
+ 127 15559
+ 7099 128
= 15969 15970
spec 11882 8153 11883
spec 15971 15923 15972
subst 15946 15948 15517 15968 15973
refl 15942
law 15975
subst 15945 15941 15517 15974 15976
+ 127 15552
+ 15531 128
= 15978 15979
spec 11882 15510 11883
spec 15980 15924 15981
subst 15940 15942 15518 15977 15982
refl 15936
law 15984
subst 15939 15935 15518 15983 15985
+ 127 7712
+ 6045 128
= 15987 15988
spec 11882 64 11883
spec 15989 15925 15990
subst 15934 15936 15519 15986 15991
= 15508 128
= 15507 1
+ 1 6046
+ 51 15995
* 15996 15569
+ 5 7110
+ 51 15998
* 15999 15928
= 16000 1
+ 15510 15689
+ 64 16002
+ 15569 16003
+ 15531 15691
+ 6045 16005
+ 15928 16006
= 16007 1
+ 15513 1279
+ 8153 16009
+ 15510 16010
+ 64 16011
+ 5 16012
+ 15534 6013
+ 7099 16014
+ 15531 16015
+ 6045 16016
+ 17 16017
= 16018 1
+ 5 16011
+ 64 16020
+ 17 16016
+ 6045 16022
= 16023 7712
= 16022 1
+ 5 16010
+ 15510 16026
+ 17 16015
+ 15531 16028
= 16029 15552
= 16028 1
+ 5 16009
+ 8153 16032
+ 17 16014
+ 7099 16034
= 16035 15559
+ 17 15566
+ 15534 25
= 16037 16038
spec 15166 15513 15167
spec 16039 1279 16040
refl 16033
law 16042
subst 16036 16032 15923 16041 16043
+ 17 15559
+ 7099 25
= 16045 16046
spec 15166 8153 15167
spec 16047 16009 16048
subst 16031 16033 15924 16044 16049
refl 16027
law 16051
subst 16030 16026 15924 16050 16052
+ 17 15552
+ 15531 25
= 16054 16055
spec 15166 15510 15167
spec 16056 16010 16057
subst 16025 16027 15925 16053 16058
refl 16021
law 16060
subst 16024 16020 15925 16059 16061
+ 17 7712
+ 6045 25
= 16063 16064
spec 15166 64 15167
spec 16065 16011 16066
subst 16019 16021 15926 16062 16067
+ 1279 16003
+ 5 16069
+ 6013 16006
+ 17 16071
= 16072 25
= 16071 1
+ 1279 16002
+ 64 16075
+ 6013 16005
+ 6045 16077
= 16078 7712
= 16077 1
+ 1279 15689
+ 15510 16081
+ 6013 15691
+ 15531 16083
= 16084 15552
= 16083 1
+ 1279 15513
+ 8153 16087
+ 6013 15534
+ 7099 16089
= 16090 15559
spec 15583 15513 15584
refl 16088
law 16093
subst 16091 16087 16009 16092 16094
+ 6013 15559
+ 7099 15581
= 16096 16097
+ 7605 8
+ 7605 1
+ 5 16100
= 16099 16101
all 16102
spec 34 1279 2053
spec 16103 8153 16104
spec 16098 15513 16105
subst 16086 16088 16010 16095 16106
refl 16082
law 16108
subst 16085 16081 16010 16107 16109
+ 6013 15552
+ 15531 15581
= 16111 16112
spec 16103 15510 16104
spec 16113 15689 16114
subst 16080 16082 16011 16110 16115
refl 16076
law 16117
subst 16079 16075 16011 16116 16118
+ 6013 7712
+ 6045 15581
= 16120 16121
spec 16103 64 16104
spec 16122 16002 16123
subst 16074 16076 16012 16119 16124
refl 16070
law 16126
subst 16073 16069 16012 16125 16127
+ 15928 1
+ 17 15581
= 16129 16130
spec 14826 1279 14827
spec 16131 16003 16132
subst 16008 16070 16013 16128 16133
subst 16008 16013 15926 16068 16134
* 51 15569
* 15995 15569
+ 16136 16137
* 51 15928
* 15998 15928
+ 16139 16140
= 16141 1
+ 15569 16137
+ 15928 16140
= 16144 16129
= 16140 1
+ 15510 15513
+ 15882 16147
+ 15531 15534
+ 15884 16149
= 16150 1
+ 8153 16147
+ 64 16152
+ 7099 16149
+ 6045 16154
= 16155 7712
+ 7099 15552
+ 15531 15559
= 16157 16158
+ 15620 1
+ 5 16160
= 15623 16161
all 16162
spec 34 8153 2053
spec 16163 15510 16164
spec 16159 15513 16165
refl 16153
law 16167
subst 16156 16152 16002 16166 16168
spec 15887 16147 15888
subst 16151 16153 16003 16169 16170
* 6046 15569
+ 15892 16172
* 5 15928
* 7110 15928
+ 16174 16175
= 16176 1
+ 15882 16172
+ 15884 16175
= 16179 15885
= 16175 1
* 6046 5
* 6046 1279
+ 16182 16183
* 7110 17
* 7110 6013
+ 16185 16186
= 16187 1
+ 15510 16183
+ 15531 16186
= 16190 15552
= 16186 1
* 127 1279
* 1 16193
* 142 6013
* 5 16195
= 16196 59
= 16195 1
* 378 127
* 925 142
= 16200 6853
refl 16199
law 16202
subst 16201 378 1279 6856 16203
= 1 16200
* 142 268
= 6489 16206
spec 8090 17 8091
spec 16207 127 16208
subst 16205 16199 16193 16209 16203
subst 16198 16199 15743 16204 16210
subst 16198 15743 15512 15748 16211
refl 16194
law 16213
subst 16197 16193 15512 16212 16214
spec 8167 1279 8169
subst 16192 16194 15513 16215 16216
refl 16189
law 16218
subst 16191 16183 15513 16217 16219
+ 1 16186
= 16187 16221
= 16185 1
* 1 163
* 5 161
= 16225 59
refl 16224
law 16227
subst 16226 163 6983 7031 16228
spec 8167 5 8169
subst 16223 16224 15510 16229 16230
refl 16184
law 16232
subst 16222 16182 15510 16231 16233
subst 16188 16189 16147 16220 16234
* 7110 25
+ 16185 8165
= 16236 16237
* 1269 8
* 1269 5
+ 16240 7123
= 16239 16241
all 16242
spec 74 6046 2053
spec 16243 5 16244
spec 16238 1279 16245
subst 16181 16184 16147 16235 16246
refl 16178
law 16248
subst 16180 16172 16147 16247 16249
+ 1 16175
= 16176 16251
refl 16173
law 16253
subst 16252 15892 15882 15897 16254
subst 16177 16178 16148 16250 16255
* 15998 1
+ 59 8165
= 16257 16258
spec 79 6046 14997
spec 16259 15569 16260
subst 16146 16173 16148 16256 16261
subst 16146 16148 16003 16171 16262
refl 16143
law 16264
subst 16145 16137 16003 16263 16265
+ 1 16140
= 16141 16267
= 16139 1
* 51 1279
+ 3042 16270
* 51 6013
+ 1545 16272
= 16273 1
+ 5 16270
+ 17 16272
= 16276 25
spec 56 1279 2053
refl 16275
law 16279
subst 16277 16270 1279 16278 16280
+ 1 16272
= 16273 16282
refl 16271
law 16284
subst 16283 3042 5 3071 16285
subst 16274 16275 15569 16281 16286
* 51 25
+ 1545 55
= 16288 16289
* 51 8
+ 3042 55
= 16291 16292
all 16293
spec 74 51 2053
spec 16294 5 16295
spec 16290 1279 16296
subst 16269 16271 15569 16287 16297
refl 16138
law 16299
subst 16268 16136 15569 16298 16300
subst 16142 16143 16004 16266 16301
* 15999 1
+ 55 16257
= 16303 16304
spec 15084 15995 15085
spec 16305 15569 16306
subst 16001 16138 16004 16302 16307
subst 16001 16004 15926 16135 16308
* 15996 475
* 15999 926
= 16311 16303
refl 16310
law 16313
subst 16312 475 15569 15904 16314
* 1 926
= 15507 16316
= 696 1
+ 15995 51
+ 15998 51
= 16320 1
+ 51 6046
+ 1 16322
+ 5 246
+ 51 8
= 16324 16325
spec 34 1 2053
spec 33 51 16327
spec 16326 6046 16328
+ 6046 51
+ 1 16330
+ 7110 51
+ 5 16332
= 16333 8
+ 7110 1
+ 1 7110
= 16335 16336
spec 15 6046 2053
spec 16337 51 16338
refl 16331
law 16340
subst 16334 16330 16322 16339 16341
+ 15998 1
+ 5 16335
= 16343 16344
spec 22 6046 14868
spec 16345 51 16346
subst 16321 16331 16323 16342 16347
subst 16321 16323 15996 16329 16348
s 15995
= 1 16320
+ 15995 0
s 16352
+ 15998 0
s 16354
= 16355 208
add0 15995
law 16357
refl 16353
law 16359
subst 16356 16352 15995 16358 16360
addS 15995 0
law 16362
subst 16321 16353 16350 16361 16363
refl 16319
law 16365
subst 16351 16319 16350 16364 16366
= 696 208
= 598 1
* 15664 1
* 15063 5
= 16371 1
+ 55 268
+ 3042 747
= 16374 1
+ 1 268
+ 5 747
= 16377 8
refl 16376
law 16379
subst 16378 268 6046 8173 16380
+ 1 747
= 16374 16382
refl 16373
law 16384
subst 16383 55 1 15442 16385
subst 16375 16376 15995 16381 16386
* 15063 1
+ 55 749
= 16388 16389
spec 15084 127 15085
spec 16390 1 16391
subst 16372 16373 15995 16387 16392
= 598 64
refl 318
law 16395
subst 16394 313 15664 15875 16396
subst 16369 16370 15995 16393 16397
refl 474
law 16399
subst 16368 318 15995 16398 16400
subst 16318 16350 16319 16367 16401
subst 16318 16319 15996 16349 16402
refl 476
law 16404
subst 16317 474 15996 16403 16405
subst 15994 16310 15997 16315 16406
subst 15994 15997 15926 16309 16407
refl 477
law 16409
subst 15993 476 15926 16408 16410
subst 15509 15927 15519 15992 16411
subst 15509 15519 481 15922 16412
gen 16413
gen 16414
gen 16415
gen 16416
mp 486 15506 16417
intro 16418
imp 453 14347
all 16420
imp 16421 89
all 16422
imp 16423 89
imp 219 16424
all 16425
spec 16425 1 2053
spec 107 1 2053
mp 107 16427 16428
intro 16429
imp 317 14347
all 16431
imp 16432 89
all 16433
imp 16434 89
imp 409 16435
imp 16425 16436
all 16437
imp 1301 464
all 16439
imp 16440 89
all 16441
imp 16442 89
imp 112 16443
ind 16425
s 10940
* 16446 1
* 333 0
s 16448
= 16447 16449
imp 16450 89
all 16451
imp 16452 89
imp 1301 16453
all 16454
spec 16441 0 2053
spec 196 1 2053
imp 112 201
imp 2936 16458
spec 8406 0 8407
spec 16459 1 16460
mp 1301 16461 2053
mp 112 16462 6324
mp 195 16457 16463
intro 16464
dne 16465
intro 16466
gen 16467
mp 16455 16456 16468
intro 16469
intro 16470
mp 16444 16445 16471
spec 13582 5 13583
mp 117 16473 13585
mp 409 16474 2053
mp 219 2053 16475
* 2068 17
s 16477
= 14357 16478
imp 16479 89
all 16480
imp 16481 89
imp 8391 16482
all 16483
imp 16484 89
all 16485
imp 16486 89
* 414 5
= 16488 14528
imp 16489 89
all 16490
imp 16491 89
imp 16492 89
all 16493
* 544 5
= 16495 14539
imp 16496 89
all 16497
imp 16498 89
imp 16499 89
all 16500
imp 16501 89
imp 959 16502
imp 2061 16503
imp 13135 16504
imp 6885 16505
imp 2148 4494
imp 259 16507
all 16508
* 715 5
s 14564
= 16510 16511
imp 16512 89
all 16513
imp 16514 89
imp 16515 89
all 16516
imp 16517 89
imp 409 16518
imp 1836 16519
imp 16509 16520
imp 6909 16521
all 16522
imp 393 7175
imp 259 16524
all 16525
* 1682 5
* 1636 1
s 16528
= 16527 16529
imp 16530 89
all 16531
imp 16532 89
imp 16533 89
all 16534
imp 16535 89
imp 409 16536
imp 405 16537
imp 16526 16538
imp 7527 16539
all 16540
all 16541
spec 430 127 2053
spec 16542 17 16543
spec 16523 17 16544
spec 16506 5 16545
mp 389 16546 2053
mp 401 16547 2053
spec 107 17 2053
mp 8284 16548 16549
mp 8785 16550 2053
* 14645 17
s 16552
= 14673 16553
imp 16554 89
all 16555
imp 16556 89
imp 10495 16557
all 16558
imp 16559 89
all 16560
imp 16561 89
= 7 3194
imp 16563 89
all 16564
imp 16565 89
* 13364 1
* 13395 17
s 16568
= 16567 16569
imp 16570 89
all 16571
imp 16572 89
imp 16566 16573
all 16574
imp 16575 89
all 16576
imp 16577 89
* 142 16553
+ 16579 17
* 14645 16580
s 16581
= 14673 16582
imp 16583 89
all 16584
imp 16585 89
imp 10495 16586
all 16587
* 17 14528
+ 16589 1
spec 16576 16590 2053
* 1682 1
= 16592 5
imp 16593 89
all 16594
imp 16595 89
s 14750
* 14406 16597
* 127 16597
+ 16599 5
* 2068 16600
s 16601
= 1 16582
* 14645 1
s 16604
* 142 16605
+ 16606 1
* 14645 16607
s 16608
* 14647 16605
= 16609 16610
* 13395 1
s 16612
* 5 16613
+ 16614 1
* 13395 16615
s 16616
* 13395 5
s 16618
* 16619 16613
= 16617 16620
all 16621
spec 441 2068 2053
spec 16622 127 16623
spec 16611 5 16624
refl 16602
law 16626
subst 16603 16602 16598 16625 16627
imp 8697 89
* 14647 16553
= 14673 16630
imp 16631 89
all 16632
imp 16633 89
* 13395 394
s 16635
= 16592 16636
imp 16637 89
all 16638
imp 16639 89
* 16636 5
= 16592 16641
imp 16642 89
all 16643
imp 16644 89
imp 16640 16645
= 14597 17
imp 16647 89
all 16648
imp 16649 89
= 14597 69
imp 16651 89
all 16652
imp 16653 89
imp 16650 16654
all 16655
* 208 542
s 16657
spec 279 16658 2053
spec 16656 14406 16659
spec 16646 16597 16660
= 16567 16636
imp 16662 89
all 16663
imp 16664 89
imp 2139 16665
spec 16666 1 2053
spec 224 142 14301
spec 281 142 8392
mp 10495 16669 2053
mp 1909 16668 16670
mp 16629 16671 2053
mp 934 16667 16672
mp 14677 16661 16673
mp 16634 2053 16674
intro 16675
* 13395 127
s 16677
* 16636 16678
= 16567 16679
imp 16680 89
all 16681
imp 16682 89
subst 2949 1 142 2053 3034
* 5594 1
= 16685 5
imp 16686 89
all 16687
imp 16688 89
* 16597 14406
= 1 16630
* 14647 1
* 1 14647
= 16692 16693
spec 66 14406 2053
spec 16694 16597 16695
refl 16598
law 16697
subst 16691 16598 16690 16696 16698
* 5454 1
= 16700 16553
imp 16701 89
all 16702
imp 16703 89
= 16685 16678
imp 16705 89
all 16706
imp 16707 89
* 16678 5
= 16685 16709
imp 16710 89
all 16711
imp 16712 89
imp 16708 16713
* 5617 1
= 16715 17
imp 16716 89
all 16717
imp 16718 89
= 16715 69
imp 16720 89
all 16721
imp 16722 89
imp 16719 16723
all 16724
spec 279 1663 2053
spec 16725 16597 16726
spec 16714 14406 16727
* 1663 17
= 16729 16597
spec 16702 17 2053
mp 16730 16731 2053
intro 16732
mp 16704 16728 16733
subst 16689 16690 16598 16699 16734
subst 16683 142 1 16684 16735
mp 16634 2053 16736
intro 16737
mp 16629 16676 16738
intro 16739
dne 16740
subst 16596 16598 16602 16628 16741
intro 16742
gen 16743
mp 16588 16591 16744
intro 16745
mp 16578 2053 16746
intro 16747
gen 16748
mp 16491 2053 16749
intro 16750
dne 16751
mp 16562 2053 16752
intro 16753
gen 16754
mp 16494 16551 16755
intro 16756
dne 16757
mp 16487 2053 16758
intro 16759
gen 16760
mp 16423 16476 16761
intro 16762
dne 16763
intro 16764
intro 16765
gen 16766
mp 16438 16472 16767
mp 16426 16430 16768
intro 16769
intro 16770
gen 16771
gen 16772
mp 473 16419 16773
intro 16774
* 17 3383
+ 16776 5
* 127 16777
s 16778
= 16779 1
* 17 17
* 5 16781
* 1 16782
+ 6157 6045
+ 16783 16784
+ 51 16785
s 378
* 16787 3383
= 1 16788
= 16788 1
+ 51 6045
+ 51 6157
* 16791 16792
+ 51 1279
+ 51 6983
* 16794 16795
= 16796 1
+ 16783 6045
+ 16792 16798
* 5 15512
+ 16800 1279
+ 16795 16801
= 16802 1
+ 6157 16798
+ 51 16804
+ 6983 16801
+ 51 16806
= 16807 246
+ 16800 1
+ 6983 16809
+ 6983 1
+ 16800 16811
= 16810 16812
+ 1274 8
+ 1274 1
+ 5 16815
= 16814 16816
all 16817
spec 34 6157 2053
spec 16818 16783 16819
spec 16813 6045 16820
refl 16805
law 16822
subst 16808 16804 16785 16821 16823
+ 16795 1
+ 51 16811
= 16825 16826
+ 15080 1
= 16828 16325
all 16829
spec 23 51 2053
spec 16830 6157 16831
spec 16827 16798 16832
subst 16803 16805 16786 16824 16833
* 51 16792
* 6045 16792
+ 16835 16836
* 51 16795
* 1279 16795
+ 16838 16839
= 16840 1
+ 16792 16836
+ 16795 16839
= 16843 16825
= 16839 1
+ 6045 16783
+ 1279 1
+ 1 1279
= 16847 16848
spec 15 6045 2053
spec 16849 16783 16850
* 6045 6157
+ 15806 16852
* 1279 51
* 1279 6983
+ 16854 16855
= 16856 1
+ 6045 16852
+ 1279 16855
= 16859 16847
= 16855 1
* 1 16781
* 5 16862
* 5 15511
* 17 16864
= 16865 1
* 64 16781
spec 15815 16781 15816
* 59 16781
* 69 15511
* 1 15511
= 16870 16871
refl 16869
law 16873
subst 16872 59 64 6583 16874
= 1 16870
spec 7007 1 7008
spec 84 16781 16877
subst 16876 16869 16863 16878 16874
subst 16866 16869 16867 16875 16879
subst 16866 16867 16783 16868 16880
* 17 6157
* 5 16882
* 127 6983
* 17 16884
= 16885 70
= 16884 1
* 6157 17
spec 8194 17 8195
* 70 17
* 163 127
= 16891 6046
refl 16890
law 16893
subst 16892 70 6157 6161 16894
= 1 16891
spec 7006 17 8203
subst 16896 16890 16882 16897 16894
subst 16887 16890 16888 16895 16898
subst 16887 16888 16862 16889 16899
refl 16883
law 16901
subst 16886 16882 16862 16900 16902
spec 9742 6157 9743
subst 16861 16883 16863 16903 16904
subst 16861 16863 16783 16881 16905
refl 16858
law 16907
subst 16860 16852 16783 16906 16908
+ 1 16855
= 16856 16910
spec 53 6045 2053
refl 16853
law 16913
subst 16911 15806 6045 16912 16914
subst 16857 16858 16846 16909 16915
* 1279 246
+ 16854 8187
= 16917 16918
* 6013 8
+ 8079 8213
= 16920 16921
all 16922
spec 74 6045 2053
spec 16923 51 16924
spec 16919 6157 16925
subst 16845 16853 16846 16916 16926
subst 16845 16846 16798 16851 16927
refl 16842
law 16929
subst 16844 16836 16798 16928 16930
+ 1 16839
= 16840 16932
= 16838 1
* 51 51
* 51 6157
+ 16935 16936
* 51 6983
+ 16935 16938
= 16939 1
+ 51 16936
+ 51 16938
= 16942 246
spec 56 6157 2053
refl 16941
law 16945
subst 16943 16936 6157 16944 16946
+ 1 16938
= 16939 16948
spec 56 51 2053
refl 16937
law 16951
subst 16949 16935 51 16950 16952
subst 16940 16941 16792 16947 16953
* 51 246
+ 16935 55
= 16955 16956
spec 16294 51 16295
spec 16957 6157 16958
subst 16934 16937 16792 16954 16959
refl 16837
law 16961
subst 16933 16835 16792 16960 16962
subst 16841 16842 16799 16931 16963
* 16794 1
+ 55 8187
= 16965 16966
spec 15084 6045 15085
spec 16967 16792 16968
subst 16797 16837 16799 16964 16969
subst 16797 16799 16786 16834 16970
* 16791 432
* 16794 3383
= 16973 16965
= 3383 1
+ 6157 51
+ 1 6983
= 16811 16977
spec 15 6157 2053
spec 16978 51 16979
s 6157
+ 6983 51
= 1 16982
= 16982 1
+ 6157 0
s 16985
+ 6983 0
s 16987
= 16988 208
add0 6157
law 16990
refl 16986
law 16992
subst 16989 16985 6157 16991 16993
addS 6157 0
law 16995
subst 16984 16986 16981 16994 16996
refl 16976
law 16998
subst 16983 16976 16981 16997 16999
= 3383 208
refl 432
law 17002
subst 17001 70 6157 6161 17003
subst 16975 16981 16976 17000 17004
subst 16975 16976 16792 16980 17005
refl 16972
law 17007
subst 16974 432 16792 17006 17008
* 1 3383
= 16788 17010
= 16787 1
+ 6045 51
spec 16849 51 16850
s 6045
+ 1279 51
= 1 17016
= 17016 1
+ 6045 0
s 17019
+ 1279 0
s 17021
= 17022 208
add0 6045
law 17024
refl 17020
law 17026
subst 17023 17019 6045 17025 17027
addS 6045 0
law 17029
subst 17018 17020 17015 17028 17030
refl 17013
law 17032
subst 17017 17013 17015 17031 17033
= 16787 208
refl 437
law 17036
subst 17035 69 6045 6049 17037
subst 17012 17015 17013 17034 17038
subst 17012 17013 16791 17014 17039
refl 438
law 17041
subst 17011 437 16791 17040 17042
subst 16790 16972 16793 17009 17043
subst 16790 16793 16786 16971 17044
subst 16789 438 16786 17045 17042
+ 16785 51
+ 6983 1279
+ 16800 17048
+ 17049 51
= 17050 1
+ 51 16784
+ 16783 17052
+ 16800 246
+ 51 16809
= 17054 17055
* 17 15533
+ 17057 8
+ 17057 1
+ 5 17059
= 17058 17060
all 17061
spec 34 16783 2053
spec 17062 51 17063
spec 17056 16784 17064
+ 16784 51
+ 16783 17066
+ 17048 51
+ 16800 17068
= 17069 16809
= 17068 1
+ 6157 16791
+ 6983 246
= 17073 16826
spec 16818 51 16819
spec 17074 6045 17075
+ 6157 17013
+ 6983 17016
= 17078 16811
refl 17077
law 17080
subst 17079 17013 16791 17014 17081
+ 17048 1
+ 6983 16847
= 17083 17084
+ 1274 5
+ 17086 1
= 17087 16814
all 17088
spec 23 6157 2053
spec 17089 6045 17090
spec 17085 51 17091
subst 17071 17077 17072 17082 17092
subst 17071 17072 17052 17076 17093
refl 17067
law 17095
subst 17070 17066 17052 17094 17096
+ 17049 1
+ 16800 17083
= 17098 17099
+ 17057 5
+ 17101 1
= 17102 17058
all 17103
spec 23 16783 2053
spec 17104 16784 17105
spec 17100 51 17106
subst 17051 17067 17053 17097 17107
subst 17051 17053 16786 17065 17108
s 16785
= 1 17050
+ 16785 0
s 17112
+ 17049 0
s 17114
= 17115 208
add0 16785
law 17117
refl 17113
law 17119
subst 17116 17112 16785 17118 17120
addS 16785 0
law 17122
subst 17051 17113 17110 17121 17123
refl 17047
law 17125
subst 17111 17047 17110 17124 17126
= 16779 208
= 16778 1
* 1 6045
+ 17130 5
+ 1 17131
* 17 17132
* 5 1279
+ 17134 17
+ 5 17135
* 127 17136
= 17137 1
* 17 17131
+ 70 17139
* 127 17135
+ 163 17141
= 17142 1
+ 6157 17139
+ 6983 17141
= 17145 16811
= 17141 1
* 17 17130
+ 17148 69
* 127 17134
+ 17150 378
= 17151 1
+ 16783 69
+ 16800 378
= 17154 16809
refl 17153
law 17156
subst 17155 69 6045 6049 17157
+ 1 378
= 17151 17159
= 17150 1
* 17 6045
* 1 17162
* 5 16193
= 17164 59
= 16193 1
* 6045 17
spec 9742 17 9743
* 69 17
= 16199 6046
refl 17169
law 17171
subst 17170 69 6045 6049 17172
= 1 16199
spec 9752 17 9753
subst 17174 17169 17162 17175 17172
subst 17166 17169 17167 17173 17176
subst 17166 17167 16782 17168 17177
refl 17163
law 17179
subst 17165 17162 16782 17178 17180
* 6157 6045
spec 8194 6045 8195
* 70 6045
* 163 1279
= 17185 8153
refl 17184
law 17187
subst 17186 70 6157 6161 17188
= 1 17185
spec 7006 6045 8203
subst 17190 17184 17148 17191 17188
subst 17161 17184 17182 17189 17192
subst 17161 17182 17163 17183 17193
subst 17161 17163 16783 17181 17194
refl 17149
law 17196
subst 17160 17148 16783 17195 17197
subst 17152 17153 16798 17158 17198
+ 17134 1
* 127 17200
+ 17150 268
= 17201 17202
spec 15721 17130 15722
spec 17203 5 17204
subst 17147 17149 16798 17199 17205
refl 17144
law 17207
subst 17146 17139 16798 17206 17208
+ 1 17141
= 17142 17210
refl 17140
law 17212
subst 17211 70 6157 6161 17213
subst 17143 17144 16804 17209 17214
spec 15721 1 15722
spec 14933 17131 17216
subst 17138 17140 16804 17215 17217
subst 17138 16804 16785 16821 17218
= 16778 268
= 16777 1
+ 17131 1
+ 17135 5
= 17223 1
+ 17130 13
+ 17134 8
+ 5 17200
= 17226 17227
* 17 6013
+ 17229 8
+ 17229 1
+ 5 17231
= 17230 17232
all 17233
spec 34 17130 2053
spec 17234 1 17235
spec 17228 5 17236
+ 17130 8
+ 17134 18
= 17239 17200
refl 17238
law 17241
subst 17240 8 13 12141 17242
+ 17135 1
+ 17134 25
= 17244 17245
+ 17229 5
+ 17247 1
= 17248 17230
all 17249
spec 23 17130 2053
spec 17250 5 17251
spec 17246 1 17252
subst 17224 17238 17225 17243 17253
subst 17224 17225 17132 17237 17254
= 16777 13
= 16776 1
* 5 16792
* 17 16795
= 17259 1
+ 5 17130
spec 8897 17130 8898
* 5 6157
+ 14918 17263
* 17 6983
+ 6077 17265
= 17266 1
+ 5 17263
+ 17 17265
= 17269 25
= 17265 1
* 64 17
spec 15815 17 15816
* 59 17
* 69 127
= 17275 6046
refl 17274
law 17277
subst 17276 59 64 6583 17278
= 1 17275
spec 84 17 16877
subst 17280 17274 17263 17281 17278
subst 17271 17274 17272 17279 17282
subst 17271 17272 17130 17273 17283
refl 17268
law 17285
subst 17270 17263 17130 17284 17286
+ 1 17265
= 17266 17288
refl 17264
law 17290
subst 17289 14918 5 14943 17291
subst 17267 17268 17261 17287 17292
spec 14950 6157 14951
subst 17260 17264 17261 17293 17294
subst 17260 17261 17131 17262 17295
= 16776 70
refl 433
law 17298
subst 17297 432 16792 17006 17299
subst 17257 17258 17131 17296 17300
refl 434
law 17302
subst 17256 433 17131 17301 17303
subst 17221 17222 17132 17255 17304
refl 435
law 17306
subst 17220 434 17132 17305 17307
subst 17129 17133 16785 17219 17308
refl 436
law 17310
subst 17128 435 16785 17309 17311
subst 16780 17110 17047 17127 17312
subst 16780 17047 16786 17109 17313
subst 16780 16786 438 17046 17314
gen 17315
gen 17316
gen 17317
mp 442 16775 17318
intro 17319
* 12891 5
* 1663 1
s 17322
= 17321 17323
imp 17324 89
all 17325
imp 17326 89
imp 17327 89
all 17328
imp 17329 89
= 58 394
imp 17331 89
all 17332
spec 13134 208 2053
spec 250 1 2053
mp 250 17334 17335
imp 11144 89
all 17337
imp 17338 89
spec 8399 127 8408
+ 208 5
= 17341 17
spec 451 5 2053
+ 6 17
= 17344 1
+ 51 13
+ 183 5
= 1 17347
= 17347 1
+ 51 17
+ 17350 5
= 17351 1
+ 51 18
= 17353 246
refl 16325
law 17355
subst 17354 8 13 12141 17356
+ 17350 1
+ 51 25
= 17358 17359
spec 16830 5 16831
spec 17360 1 17361
subst 17352 16325 17346 17357 17362
= 17347 13
= 183 1
+ 5 51
spec 8897 51 8898
+ 17 51
= 1 17368
= 17368 1
s 11690
s 11637
= 17372 208
refl 17371
law 17374
subst 17373 11690 5 11693 17375
addS 5 0
law 17377
subst 17370 17371 6 17376 17378
refl 17366
law 17380
subst 17369 17366 6 17379 17381
subst 17365 17366 15080 17367 17382
refl 7
law 17384
subst 17364 6 15080 17383 17385
subst 17349 16828 17346 17363 17386
subst 17348 7 17346 17387 17385
+ 246 5
spec 16830 1 16831
spec 16829 5 17390
= 17344 42
= 6 1
+ 1 51
spec 15 1 2053
spec 14 51 17395
= 1 17366
= 17366 1
s 6757
= 17371 208
add0 1
law 17401
refl 17399
law 17403
subst 17400 6757 1 17402 17404
addS 1 0
law 17406
subst 17398 17399 208 17405 17407
refl 17394
law 17409
subst 17397 17394 208 17408 17410
subst 17393 17394 246 17396 17411
refl 17341
law 17413
subst 17392 208 246 17412 17414
subst 17345 17389 17346 17391 17415
subst 17345 17346 7 17388 17416
subst 17345 7 17 2053 17417
mp 17342 17343 17418
intro 17419
mp 453 17340 17420
mp 17339 17421 2053
mp 959 17336 17422
* 13269 5
s 16700
= 17424 17425
imp 17426 89
all 17427
imp 17428 89
imp 17429 89
all 17430
imp 17431 89
* 12891 1
* 12890 12890
* 12890 17434
s 17435
= 17433 17436
imp 17437 89
all 17438
= 246 12890
imp 17440 89
all 17441
imp 17442 89
spec 376 410 2053
= 246 598
imp 17445 89
all 17446
imp 17447 89
imp 259 17448
imp 10889 17449
spec 266 183 2053
spec 17450 394 17451
mp 10885 17452 14507
mp 6909 17453 2053
mp 17443 17444 17454
* 593 720
s 17456
* 17457 5
s 16685
= 17458 17459
imp 17460 89
all 17461
imp 17462 89
imp 17463 89
all 17464
imp 17465 89
* 591 17
* 591 13268
* 17467 17468
+ 17469 5
* 13269 17470
= 17471 17425
imp 17472 89
all 17473
imp 17474 89
* 313 12890
* 10480 17476
+ 17477 1
spec 17464 17478 2053
* 12891 17478
* 1663 17477
s 17481
= 17480 17482
spec 17473 17477 2053
= 17471 1
* 12891 17477
+ 17486 17433
* 13269 17469
+ 17488 17424
= 17489 1
+ 17486 17436
* 13268 13268
* 13268 17492
s 17493
+ 17488 17494
= 17495 1
* 543 17477
s 17497
+ 17486 17498
* 1577 17469
s 17500
+ 17488 17501
= 17502 1
+ 12891 543
* 17504 17477
s 17505
+ 13269 1577
* 17507 17469
s 17508
* 1 17469
s 17510
= 17509 17511
= 1 5454
= 5454 1
+ 313 183
* 17515 542
s 17516
+ 591 313
* 17518 549
s 17519
= 17520 1
+ 12890 543
s 17522
= 1 17507
+ 13269 1
+ 13268 1
s 17526
= 17525 17527
spec 11 12890 2053
spec 17528 543 17529
refl 17504
law 17531
subst 17524 17504 17523 17530 17532
= 17520 208
* 17518 1
+ 601 318
= 17535 17536
+ 593 5
* 17538 1
+ 13786 59
= 17539 17540
all 17541
spec 80 313 2053
spec 17542 183 17543
spec 17537 542 17544
refl 17517
law 17546
subst 17534 17516 17522 17545 17547
subst 17521 17523 17504 17533 17548
s 7423
= 5454 17550
+ 313 17
s 17552
= 1 17518
addS 313 17
law 17555
refl 17515
law 17557
subst 17554 17515 17553 17556 17558
= 593 208
+ 591 127
= 1 17561
refl 17552
law 17563
subst 17562 17552 142 2053 17564
refl 591
law 17566
subst 17560 142 17552 17565 17567
subst 15091 17553 17515 17559 17568
refl 1663
law 17570
subst 17551 591 17515 17569 17571
subst 17514 17517 17504 17549 17572
subst 17513 1663 17504 17573 17571
refl 17506
law 17575
subst 17512 17504 1663 17574 17576
+ 17486 17497
s 17578
+ 17488 17500
s 17580
= 17581 208
= 1 17508
* 17507 1
* 13269 1
* 1577 1
+ 17585 17586
= 17584 17587
+ 17457 5
* 17589 1
* 17457 1
+ 17591 59
= 17590 17592
all 17593
spec 80 12891 2053
spec 17594 543 17595
spec 17588 17477 17596
refl 17505
law 17598
subst 17583 17505 17578 17597 17599
refl 17579
law 17601
subst 17582 17578 17505 17600 17602
addS 17486 17497
law 17604
subst 17503 17579 17506 17603 17605
subst 17503 17506 17482 17577 17606
+ 17488 208
= 17495 17608
= 1 17500
= 17500 1
* 183 10480
* 542 17476
* 17612 17613
* 549 17468
* 1 17615
= 17616 17493
* 313 17467
= 1 17618
= 17618 1
* 313 10952
* 313 17
* 591 17622
= 17623 601
refl 17621
law 17625
subst 17624 10952 542 2053 17626
+ 17134 6983
+ 6045 17628
+ 5 17629
= 1 17623
= 17623 1
+ 5 6045
* 15664 17633
* 15063 15514
= 17635 1
+ 17633 17628
+ 15514 1
+ 17 16847
= 17638 17639
spec 14826 6045 14827
spec 17640 17628 17641
* 51 17633
* 127 17633
+ 17643 17644
* 51 15514
* 142 15514
+ 17646 17647
= 17648 1
+ 17633 17644
+ 15514 17647
= 17651 17638
= 17647 1
+ 6983 17134
+ 1 1274
= 16815 17655
spec 15 6983 2053
spec 17656 17134 17657
* 127 6045
+ 163 17659
* 142 1279
+ 161 17661
= 17662 1
+ 6983 17659
+ 1274 17661
= 17665 16815
= 17661 1
* 5 378
* 17 925
= 17669 70
refl 17668
law 17671
subst 17670 378 1279 6856 17672
* 6983 17
spec 7104 17 7105
* 163 17
* 161 127
= 17677 6046
refl 17676
law 17679
subst 17678 163 6983 7031 17680
= 1 17677
spec 8086 17 8092
subst 17682 17676 17659 17683 17680
subst 17667 17676 17674 17681 17684
subst 17667 17674 17668 17675 17685
subst 17667 17668 17134 17673 17686
refl 17664
law 17688
subst 17666 17659 17134 17687 17689
+ 1 17661
= 17662 17691
refl 17660
law 17693
subst 17692 163 6983 7031 17694
subst 17663 17664 17654 17690 17695
* 142 25
+ 161 749
= 17697 17698
* 394 8
+ 811 814
= 17700 17701
all 17702
spec 74 127 2053
spec 17703 5 17704
spec 17699 6045 17705
subst 17653 17660 17654 17696 17706
subst 17653 17654 17628 17658 17707
refl 17650
law 17709
subst 17652 17644 17628 17708 17710
+ 1 17647
= 17648 17712
= 17646 1
* 51 6045
+ 3042 17715
+ 1545 16270
= 17717 1
+ 5 17715
+ 17 16270
= 17720 25
spec 56 6045 2053
refl 17719
law 17723
subst 17721 17715 6045 17722 17724
+ 1 16270
= 17717 17726
refl 17716
law 17728
subst 17727 3042 5 3071 17729
subst 17718 17719 17633 17725 17730
spec 16290 6045 16296
subst 17714 17716 17633 17731 17732
refl 17645
law 17734
subst 17713 17643 17633 17733 17735
subst 17649 17650 17637 17711 17736
spec 16390 17633 16391
subst 17636 17645 17637 17737 17738
subst 17636 17637 17630 17642 17739
* 15664 10952
* 15063 17622
= 17742 16388
= 17622 1
* 17350 5
* 15664 17
= 17746 1
+ 3042 69
+ 1545 378
= 17749 1
+ 5 69
+ 17 378
= 17752 25
refl 17751
law 17754
subst 17753 69 6045 6049 17755
= 17749 17159
refl 17748
law 17758
subst 17757 3042 5 3071 17759
subst 17750 17751 17633 17756 17760
= 16370 16373
spec 15084 17 15085
spec 17762 5 17763
subst 17747 17748 17633 17761 17764
= 17622 6157
= 313 1
spec 3067 51 3068
= 1 15860
= 15860 1
= 15864 208
add0 17
law 17772
refl 17372
law 17774
subst 17771 11637 17 17773 17775
addS 17 0
law 17777
subst 17770 17372 183 17776 17778
refl 17368
law 17780
subst 17769 17368 183 17779 17781
subst 17767 17368 17350 17768 17782
refl 10952
law 17784
subst 17766 183 17350 17783 17785
subst 17744 17745 17633 17765 17786
refl 17741
law 17788
subst 17743 10952 17633 17787 17789
* 1 17622
= 17623 17791
subst 17792 313 15664 15875 17626
subst 17632 17741 17634 17790 17793
subst 17632 17634 17630 17740 17794
subst 17631 17621 17630 17795 17626
+ 5 6983
* 17350 17797
+ 17 1274
* 15664 17799
= 17800 1
+ 6045 17134
+ 17797 17802
+ 1279 17229
+ 17799 17804
= 17805 1
+ 6983 17802
+ 5 17807
+ 1274 17804
+ 17 17809
= 17810 25
= 17809 1
+ 6045 17654
+ 1274 17229
+ 1279 17814
= 17815 16847
refl 17813
law 17817
subst 17816 17654 17628 17658 17818
+ 1274 16847
+ 1279 16815
= 17820 17821
+ 6980 8
+ 6980 1
+ 5 17824
= 17823 17825
all 17826
spec 34 6983 2053
spec 17827 6045 17828
spec 17822 17134 17829
subst 17812 17813 17629 17819 17830
refl 17808
law 17832
subst 17811 17807 17629 17831 17833
+ 17799 1
+ 17 16815
= 17835 17836
spec 14826 6983 14827
spec 17837 17802 17838
subst 17806 17808 17630 17834 17839
* 51 17797
* 17 17797
+ 17841 17842
* 51 17799
* 127 17799
+ 17844 17845
= 17846 1
+ 17797 17842
+ 17799 17845
= 17849 17835
= 17845 1
+ 69 17265
* 127 1274
+ 378 17853
= 17854 1
+ 6045 17265
+ 1279 17853
= 17857 16847
= 17853 1
* 6045 127
spec 9742 127 9743
* 378 142
= 17862 6853
refl 17275
law 17864
subst 17863 69 6045 6049 17865
= 1 17862
spec 9752 127 9753
subst 17867 17275 17265 17868 17865
subst 17859 17275 17860 17866 17869
subst 17859 17860 17134 17861 17870
refl 17856
law 17872
subst 17858 17265 17134 17871 17873
+ 1 17853
= 17854 17875
refl 17852
law 17877
subst 17876 69 6045 6049 17878
subst 17855 17856 17802 17874 17879
* 127 25
+ 378 268
= 17881 17882
spec 15721 5 15722
spec 17883 6983 17884
subst 17851 17852 17802 17880 17885
refl 17848
law 17887
subst 17850 17842 17802 17886 17888
+ 1 17845
= 17846 17890
= 17844 1
+ 3042 16938
* 51 1274
+ 1545 17894
= 17895 1
+ 5 16938
+ 17 17894
= 17898 25
spec 56 6983 2053
refl 17897
law 17901
subst 17899 16938 6983 17900 17902
+ 1 17894
= 17895 17904
refl 17893
law 17906
subst 17905 3042 5 3071 17907
subst 17896 17897 17797 17903 17908
spec 16290 6983 16296
subst 17892 17893 17797 17909 17910
refl 17843
law 17912
subst 17891 17841 17797 17911 17913
subst 17847 17848 17803 17889 17914
spec 17762 17797 17763
subst 17801 17843 17803 17915 17916
subst 17801 17803 17630 17840 17917
* 17350 10480
* 15664 17467
= 17920 16370
= 17467 1
* 15664 5
* 15063 17
= 17924 1
+ 3042 163
+ 1545 161
= 17927 1
+ 5 163
+ 17 161
= 17930 25
refl 17929
law 17932
subst 17931 163 6983 7031 17933
+ 1 161
= 17927 17935
refl 17926
law 17937
subst 17936 3042 5 3071 17938
subst 17928 17929 17797 17934 17939
spec 16390 5 16391
subst 17925 17926 17797 17940 17941
= 17467 6157
refl 10480
law 17944
subst 17943 313 15664 15875 17945
subst 17922 17923 17797 17942 17946
refl 17919
law 17948
subst 17921 10480 17797 17947 17949
* 1 17467
= 17618 17951
refl 17612
law 17953
subst 17952 183 17350 17783 17954
subst 17620 17919 17798 17950 17955
subst 17620 17798 17630 17918 17956
subst 17620 17630 17621 17796 17957
subst 17620 17621 12890 17627 17958
subst 17619 17612 12890 17959 17954
* 13268 1
= 17961 17493
= 1 17615
= 17615 1
* 542 313
* 17965 12890
* 549 591
* 17967 13268
* 1 13268
= 17968 17969
spec 7439 313 7440
refl 17966
law 17972
subst 17970 17965 12890 17971 17973
= 1 17968
* 17967 1
* 549 601
= 17976 17977
spec 7472 313 7473
spec 17978 12890 17979
subst 17975 17966 17613 17980 17973
subst 17964 17966 17434 17974 17981
refl 17613
law 17983
subst 17963 17613 17434 17982 17984
refl 17435
law 17986
subst 17962 17434 17613 17985 17987
subst 17617 12890 17612 17960 17988
* 17467 1
* 1577 17990
* 17618 6413
= 17991 17992
* 1619 59
* 598 7355
= 17994 17995
all 17996
* 13782 59
* 12556 70
= 17998 17999
all 18000
all 18001
spec 384 183 2053
spec 18002 542 18003
spec 17997 10480 18004
spec 17993 17476 18005
subst 17611 17614 17435 17989 18006
refl 17497
law 18008
subst 17610 17497 17435 18007 18009
refl 17491
law 18011
subst 17609 17435 17497 18010 18012
subst 17496 17499 17482 17607 18013
+ 17488 1
= 17489 18015
refl 17487
law 18017
subst 18016 17433 17436 2053 18018
subst 17490 17491 17482 18014 18019
+ 17469 1
* 13269 18021
+ 17488 17585
= 18022 18023
* 17457 8
+ 17458 17591
= 18025 18026
all 18027
spec 74 12891 2053
spec 18028 17477 18029
spec 18024 1 18030
subst 17485 17487 17482 18020 18031
mp 17483 17484 18032
intro 18033
mp 17475 17479 18034
intro 18035
mp 17466 2053 18036
intro 18037
gen 18038
mp 17439 17455 18039
intro 18040
dne 18041
mp 17432 2053 18042
intro 18043
gen 18044
mp 17333 17423 18045
intro 18046
dne 18047
mp 17330 2053 18048
intro 18049
gen 18050
mp 408 2053 18051
intro 18052
dne 18053
intro 18054
intro 18055
intro 18056
intro 18057
gen 18058
gen 18059
gen 18060
gen 18061
mp 431 17320 18062
intro 18063
* 925 69
= 18065 1
* 127 83
* 127 69
* 142 18068
= 18069 1
* 127 15814
* 161 163
= 1 18072
spec 8086 70 8092
refl 380
law 18075
subst 18073 380 18071 18074 18076
= 18069 749
= 18068 1
* 17 163
= 1 18080
= 18080 1
= 18080 70
refl 15814
law 18084
subst 18083 70 6157 6161 18085
subst 18082 17263 17130 17284 18086
subst 18081 15814 17130 18087 18085
* 17 64
= 17659 1
* 1 69
= 17668 59
refl 18091
law 18093
subst 18092 69 6045 6049 18094
* 6157 5
spec 8194 5 8195
* 70 5
= 17676 6157
refl 18098
law 18100
subst 18099 70 6157 6161 18101
= 1 17676
spec 7006 5 8203
subst 18103 18098 18089 18104 18101
subst 18090 18098 18096 18102 18105
subst 18090 18096 18091 18097 18106
subst 18090 18091 17130 18095 18107
= 18068 268
refl 83
law 18110
subst 18109 59 64 6583 18111
subst 18079 18089 17130 18108 18112
subst 18079 17130 15814 18088 18113
refl 18067
law 18115
subst 18078 83 15814 18114 18116
subst 18070 18071 380 18077 18117
spec 16207 59 16208
subst 18066 18067 380 18118 18119
gen 18120
gen 18121
gen 18122
gen 18123
mp 385 18064 18124
intro 18125
* 17 16781
s 18127
= 10467 18128
imp 18129 89
all 18130
imp 18131 89
s 59
* 6 18133
= 18134 371
spec 18130 18133 2053
s 64
* 208 18137
* 1 1
* 1 18139
s 18140
= 18138 18141
s 6
* 6 5
s 18144
* 18143 18145
= 18146 1
+ 18139 18140
+ 18139 18148
+ 18139 18149
+ 1 18150
+ 1 18151
+ 1 18152
+ 51 18153
+ 51 18154
* 208 208
* 208 18156
s 18157
* 6 6
* 6 18159
s 18160
= 1 18161
= 18161 1
+ 18154 51
+ 369 370
+ 369 18165
+ 369 18166
+ 5 18167
+ 5 18168
+ 5 18169
+ 51 18170
+ 18171 51
= 18172 1
+ 18153 51
+ 51 18174
+ 18170 51
+ 51 18176
= 18177 246
= 18176 1
+ 51 18152
+ 1 18180
spec 16326 18152 16328
+ 18152 51
+ 1 18183
+ 18169 51
+ 5 18185
= 18186 8
= 18185 1
+ 51 18151
+ 1 18189
spec 16326 18151 16328
+ 18151 51
+ 1 18192
+ 18168 51
+ 5 18194
= 18195 8
= 18194 1
+ 51 18150
+ 1 18198
spec 16326 18150 16328
+ 18150 51
+ 1 18201
+ 18167 51
+ 5 18203
= 18204 8
= 18203 1
+ 51 18149
+ 18139 18207
+ 369 246
+ 369 1
+ 51 18210
= 18209 18211
+ 16781 8
+ 16781 1
+ 5 18214
= 18213 18215
all 18216
spec 34 18139 2053
spec 18217 51 18218
spec 18212 18149 18219
+ 18149 51
+ 18139 18221
+ 18166 51
+ 369 18223
= 18224 18210
= 18223 1
+ 51 18148
+ 18139 18227
spec 18212 18148 18219
+ 18148 51
+ 18139 18230
+ 18165 51
+ 369 18232
= 18233 18210
= 18232 1
+ 51 18140
+ 18139 18236
spec 18212 18140 18219
+ 18140 51
+ 18139 18239
+ 370 51
+ 369 18241
= 18242 18210
+ 370 1
+ 1 370
= 18244 18245
spec 15 18140 2053
spec 18246 51 18247
refl 18240
law 18249
subst 18243 18239 18236 18248 18250
+ 18165 1
+ 369 18244
= 18252 18253
+ 16781 5
+ 18255 1
= 18256 18213
all 18257
spec 23 18139 2053
spec 18258 18140 18259
spec 18254 51 18260
subst 18235 18240 18237 18251 18261
subst 18235 18237 18227 18238 18262
refl 18231
law 18264
subst 18234 18230 18227 18263 18265
+ 18166 1
+ 369 18252
= 18267 18268
spec 18258 18148 18259
spec 18269 51 18270
subst 18226 18231 18228 18266 18271
subst 18226 18228 18207 18229 18272
refl 18222
law 18274
subst 18225 18221 18207 18273 18275
+ 18167 1
+ 369 18267
= 18277 18278
spec 18258 18149 18259
spec 18279 51 18280
subst 18206 18222 18208 18276 18281
subst 18206 18208 18198 18220 18282
refl 18202
law 18284
subst 18205 18201 18198 18283 18285
+ 18168 1
+ 5 18277
= 18287 18288
spec 22 18150 14868
spec 18289 51 18290
subst 18197 18202 18199 18286 18291
subst 18197 18199 18189 18200 18292
refl 18193
law 18294
subst 18196 18192 18189 18293 18295
+ 18169 1
+ 5 18287
= 18297 18298
spec 22 18151 14868
spec 18299 51 18300
subst 18188 18193 18190 18296 18301
subst 18188 18190 18180 18191 18302
refl 18184
law 18304
subst 18187 18183 18180 18303 18305
+ 18170 1
+ 5 18297
= 18307 18308
spec 22 18152 14868
spec 18309 51 18310
subst 18179 18184 18181 18306 18311
subst 18179 18181 18154 18182 18312
refl 18175
law 18314
subst 18178 18174 18154 18313 18315
+ 18171 1
+ 51 18307
= 18317 18318
spec 16830 18153 16831
spec 18319 51 18320
subst 18173 18175 18155 18316 18321
s 18154
= 1 18172
+ 18154 0
s 18325
+ 18171 0
s 18327
= 18328 208
add0 18154
law 18330
refl 18326
law 18332
subst 18329 18325 18154 18331 18333
addS 18154 0
law 18335
subst 18173 18326 18323 18334 18336
refl 18164
law 18338
subst 18324 18164 18323 18337 18339
= 18161 208
= 18160 1
+ 1 18139
+ 1 18343
+ 51 18344
* 246 18345
+ 5 369
+ 5 18347
+ 51 18348
* 15080 18349
= 18350 1
+ 1 18149
+ 18345 18352
+ 5 18166
+ 18349 18354
= 18355 1
+ 18344 18352
+ 51 18357
+ 18348 18354
+ 51 18359
= 18360 246
= 18359 1
+ 18343 18352
+ 1 18363
+ 18347 18354
+ 5 18365
= 18366 8
= 18365 1
+ 18139 18352
+ 1 18369
+ 369 18354
+ 5 18371
= 18372 8
+ 369 8
+ 5 18210
= 18374 18375
spec 18217 1 18218
spec 18376 18149 18377
refl 18370
law 18379
subst 18373 18369 18151 18378 18380
+ 18347 1
= 18382 18375
spec 22 18139 14868
spec 18383 18352 18384
subst 18368 18370 18152 18381 18385
refl 18364
law 18387
subst 18367 18363 18152 18386 18388
+ 18348 1
+ 5 18382
= 18390 18391
spec 22 18343 14868
spec 18392 18352 18393
subst 18362 18364 18153 18389 18394
refl 18358
law 18396
subst 18361 18357 18153 18395 18397
+ 18349 1
+ 51 18390
= 18399 18400
spec 16830 18344 16831
spec 18401 18352 18402
subst 18356 18358 18154 18398 18403
* 51 18345
* 1 18345
+ 18405 18406
* 51 18349
* 5 18349
+ 18408 18409
= 18410 1
+ 18345 18406
+ 18349 18409
= 18413 18399
= 18409 1
* 1 18344
+ 52 18416
* 5 18348
+ 14918 18418
= 18419 1
+ 1 18416
+ 5 18418
= 18422 8
= 18418 1
* 1 18343
+ 18139 18425
* 5 18347
+ 369 18427
= 18428 18210
* 5 8
+ 369 59
= 18430 18431
spec 73 1 14971
spec 18432 18139 18433
refl 18426
law 18435
subst 18429 18425 18148 18434 18436
spec 18432 18343 18433
subst 18424 18426 18149 18437 18438
refl 18421
law 18440
subst 18423 18416 18149 18439 18441
+ 1 18418
= 18419 18443
refl 18417
law 18445
subst 18444 52 1 14979 18446
subst 18420 18421 18352 18442 18447
spec 14986 18344 14987
subst 18415 18417 18352 18448 18449
refl 18412
law 18451
subst 18414 18406 18352 18450 18452
+ 1 18409
= 18410 18454
= 18408 1
* 51 18344
+ 16935 18457
* 51 18348
+ 16935 18459
= 18460 1
+ 51 18457
+ 51 18459
= 18463 246
= 18459 1
* 51 18343
+ 55 18466
* 51 18347
+ 3042 18468
= 18469 1
+ 1 18466
+ 5 18468
= 18472 8
= 18468 1
* 51 18139
+ 55 18475
* 51 369
+ 3042 18477
= 18478 1
+ 1 18475
+ 5 18477
= 18481 8
spec 56 18139 2053
refl 18480
law 18484
subst 18482 18475 18139 18483 18485
+ 1 18477
= 18478 18487
refl 18476
law 18489
subst 18488 55 1 15442 18490
subst 18479 18480 18343 18486 18491
spec 16294 1 16295
spec 16293 18139 18493
subst 18474 18476 18343 18492 18494
refl 18471
law 18496
subst 18473 18466 18343 18495 18497
+ 1 18468
= 18469 18499
refl 18467
law 18501
subst 18500 55 1 15442 18502
subst 18470 18471 18344 18498 18503
spec 16293 18343 18493
subst 18465 18467 18344 18504 18505
refl 18462
law 18507
subst 18464 18457 18344 18506 18508
+ 1 18459
= 18460 18510
refl 18458
law 18512
subst 18511 16935 51 16950 18513
subst 18461 18462 18345 18509 18514
spec 16957 18344 16958
subst 18456 18458 18345 18515 18516
refl 18407
law 18518
subst 18455 18405 18345 18517 18519
subst 18411 18412 18353 18453 18520
spec 15084 1 15085
spec 15083 18345 18522
subst 18351 18407 18353 18521 18523
subst 18351 18353 18154 18404 18524
* 246 18156
* 15080 18159
= 18527 15081
= 18159 1
* 246 246
* 15080 15080
= 18531 1
+ 246 18343
spec 16829 18343 17390
* 1 246
+ 16955 18535
* 51 15080
* 5 15080
+ 18537 18538
= 18539 1
+ 246 18535
+ 15080 18538
= 18542 16828
= 18538 1
+ 52 18139
+ 14918 369
+ 1 369
= 18546 18547
refl 18545
law 18549
subst 18548 52 1 14979 18550
spec 14986 1 14987
subst 18544 18545 18343 18551 18552
refl 18541
law 18554
subst 18543 18535 18343 18553 18555
+ 1 18538
= 18539 18557
= 18537 1
+ 16935 3042
= 18560 1
+ 51 55
+ 51 3042
= 18563 246
refl 18562
law 18565
subst 18564 55 1 15442 18566
+ 1 3042
= 18560 18568
refl 16956
law 18570
subst 18569 16935 51 16950 18571
subst 18561 18562 246 18567 18572
spec 16957 1 16958
subst 18559 16956 246 18573 18574
refl 18536
law 18576
subst 18558 16955 246 18575 18577
subst 18540 18541 18533 18556 18578
spec 15083 246 18522
subst 18532 18536 18533 18579 18580
subst 18532 18533 18345 18534 18581
* 246 208
* 15080 6
= 18584 15081
refl 18583
law 18586
subst 18585 208 246 17412 18587
* 1 6
= 18159 18589
refl 18156
law 18591
subst 18590 208 246 17412 18592
subst 18529 18583 18530 18588 18593
subst 18529 18530 18345 18582 18594
refl 18526
law 18596
subst 18528 18156 18345 18595 18597
* 1 18159
= 18160 18599
refl 18157
law 18601
subst 18600 208 246 17412 18602
subst 18342 18526 18346 18598 18603
subst 18342 18346 18154 18525 18604
refl 18158
law 18606
subst 18341 18157 18154 18605 18607
subst 18163 18323 18164 18340 18608
subst 18163 18164 18155 18322 18609
subst 18162 18158 18155 18610 18607
+ 51 246
+ 51 18343
* 18612 18613
+ 51 15080
+ 51 18347
* 18615 18616
= 18617 1
+ 1 18352
+ 51 18619
+ 18613 18620
+ 5 18354
+ 51 18622
+ 18616 18623
= 18624 1
+ 18343 18620
+ 51 18626
+ 18347 18623
+ 51 18628
= 18629 246
= 18628 1
+ 18139 18620
+ 1 18632
+ 369 18623
+ 5 18634
= 18635 8
= 18634 1
+ 18139 18619
+ 51 18638
+ 369 18622
+ 51 18640
= 18641 246
= 18640 1
spec 18376 18352 18377
subst 18643 18370 18152 18381 18644
refl 18639
law 18646
subst 18642 18638 18152 18645 18647
spec 18212 18619 18219
subst 18637 18639 18180 18648 18649
refl 18633
law 18651
subst 18636 18632 18180 18650 18652
spec 18383 18620 18384
subst 18631 18633 18181 18653 18654
subst 18631 18181 18154 18182 18655
refl 18627
law 18657
subst 18630 18626 18154 18656 18658
+ 18616 1
+ 51 18382
= 18660 18661
spec 16830 18343 16831
spec 18662 18620 18663
subst 18625 18627 18155 18659 18664
* 51 18613
* 246 18613
+ 18666 18667
* 51 18616
* 15080 18616
+ 18669 18670
= 18671 1
+ 18613 18667
+ 18616 18670
= 18674 18660
= 18670 1
+ 1 18148
+ 18613 18677
+ 5 18165
+ 18616 18679
= 18680 1
+ 18343 18677
+ 51 18682
+ 18347 18679
+ 51 18684
= 18685 246
= 18684 1
+ 18139 18677
+ 1 18688
+ 369 18679
+ 5 18690
= 18691 8
spec 18376 18148 18377
refl 18689
law 18694
subst 18692 18688 18352 18693 18695
spec 18383 18677 18384
subst 18687 18689 18619 18696 18697
refl 18683
law 18699
subst 18686 18682 18619 18698 18700
spec 18662 18677 18663
subst 18681 18683 18620 18701 18702
* 1 18613
+ 18666 18704
* 5 18616
+ 18669 18706
= 18707 1
+ 18613 18704
+ 18616 18706
= 18710 18660
= 18706 1
+ 52 18425
+ 14918 18427
= 18714 1
+ 1 18425
+ 5 18427
= 18717 8
refl 18716
law 18719
subst 18718 18425 18148 18434 18720
+ 1 18427
= 18714 18722
refl 18713
law 18724
subst 18723 52 1 14979 18725
subst 18715 18716 18677 18721 18726
spec 14986 18343 14987
subst 18712 18713 18677 18727 18728
refl 18709
law 18730
subst 18711 18704 18677 18729 18731
+ 1 18706
= 18707 18733
= 18669 1
+ 16935 18466
+ 16935 18468
= 18737 1
+ 51 18466
+ 51 18468
= 18740 246
refl 18739
law 18742
subst 18741 18466 18343 18495 18743
= 18737 18499
refl 18736
law 18746
subst 18745 16935 51 16950 18747
subst 18738 18739 18613 18744 18748
spec 16957 18343 16958
subst 18735 18736 18613 18749 18750
refl 18705
law 18752
subst 18734 18666 18613 18751 18753
subst 18708 18709 18678 18732 18754
spec 15083 18613 18522
subst 18676 18705 18678 18755 18756
subst 18676 18678 18620 18703 18757
refl 18673
law 18759
subst 18675 18667 18620 18758 18760
+ 1 18670
= 18671 18762
refl 18668
law 18764
subst 18763 18666 18613 18751 18765
subst 18672 18673 18621 18761 18766
* 18615 1
+ 55 15081
= 18768 18769
spec 15084 246 15085
spec 18770 18613 18771
subst 18618 18668 18621 18767 18772
subst 18618 18621 18155 18665 18773
* 208 1
s 18775
* 18612 18776
* 18615 18145
= 18778 18768
= 18145 1
+ 18343 51
+ 18347 51
= 18782 1
+ 51 18139
+ 1 18784
spec 16326 18139 16328
+ 18139 51
+ 1 18787
+ 369 51
+ 5 18789
= 18790 8
= 18210 18547
spec 15 18139 2053
spec 18792 51 18793
refl 18788
law 18795
subst 18791 18787 18784 18794 18796
spec 18383 51 18384
subst 18783 18788 18785 18797 18798
subst 18783 18785 18613 18786 18799
s 18343
= 1 18782
+ 18343 0
s 18803
+ 18347 0
s 18805
= 18806 208
add0 18343
law 18808
refl 18804
law 18810
subst 18807 18803 18343 18809 18811
addS 18343 0
law 18813
subst 18783 18804 18801 18812 18814
refl 18781
law 18816
subst 18802 18781 18801 18815 18817
= 18145 208
= 18144 1
* 246 1
* 15080 5
= 18822 1
+ 55 18139
+ 3042 369
= 18825 18547
refl 18824
law 18827
subst 18826 55 1 15442 18828
spec 15083 1 18522
subst 18823 18824 18343 18829 18830
= 18144 64
refl 18775
law 18833
subst 18832 208 246 17412 18834
subst 18820 18821 18343 18831 18835
refl 18776
law 18837
subst 18819 18775 18343 18836 18838
subst 18780 18801 18781 18818 18839
subst 18780 18781 18613 18800 18840
refl 18777
law 18842
subst 18779 18776 18613 18841 18843
* 1 18145
= 18146 18845
s 208
= 18143 1
+ 246 51
+ 15080 51
= 18850 1
+ 51 17394
+ 51 17366
= 18853 246
refl 18852
law 18855
subst 18854 17394 246 17396 18856
spec 16829 51 17390
subst 18851 18852 18612 18857 18858
s 246
= 1 18850
+ 246 0
s 18862
+ 15080 0
s 18864
= 18865 208
add0 246
law 18867
refl 18863
law 18869
subst 18866 18862 246 18868 18870
addS 246 0
law 18872
subst 18851 18863 18860 18871 18873
refl 18849
law 18875
subst 18861 18849 18860 18874 18876
= 18143 208
refl 18847
law 18879
subst 18878 208 246 17412 18880
subst 18848 18860 18849 18877 18881
subst 18848 18849 18612 18859 18882
* 18847 18776
refl 18884
law 18885
subst 18846 18847 18612 18883 18886
subst 18147 18777 18614 18844 18887
subst 18147 18614 18155 18774 18888
subst 18147 18155 18158 18611 18889
subst 18142 208 5 10462 18890
mp 18135 18136 18891
intro 18892
mp 18132 2053 18893
intro 18894
gen 18895
mp 211 10455 18896
intro 18897
dne 18898
intro 18899
gen 18900
mp 377 18126 18901
intro 18902
spec 213 1 2053
mp 207 18904 9267
intro 18905
gen 18906
mp 368 18903 18907
intro 18908
imp 346 89
all 18910
= 13603 17
imp 18912 89
all 18913
imp 18914 89
imp 18915 89
imp 646 18916
imp 18917 89
imp 18918 89
all 18919
imp 18920 89
* 208 5
spec 330 18922 2053
spec 18921 17 18923
imp 654 89
all 18925
imp 18926 89
spec 18925 1 2053
imp 13610 654
* 411 1
+ 18930 5
= 18931 542
imp 18932 89
all 18933
imp 18934 89
imp 18935 89
imp 12710 18936
imp 18937 89
imp 18938 13057
all 18939
= 339 549
imp 18941 89
all 18942
imp 18943 89
imp 18944 89
imp 337 18945
imp 18946 89
= 549 348
imp 18948 89
all 18949
imp 18950 89
imp 18951 89
imp 337 18952
imp 18953 89
imp 18947 18954
all 18955
all 18956
spec 359 127 2053
spec 18957 17 18958
spec 18940 5 18959
spec 18929 1 18960
mp 346 18961 2053
mp 355 18928 18962
intro 18963
mp 18927 2053 18964
intro 18965
gen 18966
mp 18911 18924 18967
intro 18968
dne 18969
gen 18970
gen 18971
gen 18972
mp 366 18909 18973
intro 18974
mp 345 2053 13733
intro 18976
dne 18977
mp 337 2053 18978
mp 343 2053 2053
intro 18980
intro 18981
mp 345 2053 18982
intro 18983
dne 18984
spec 494 1 2053
= 1 13746
subst 18987 339 142 2053 13754
subst 5065 339 348 13755 18988
mp 349 18986 18989
intro 18990
mp 496 2053 18991
intro 18992
gen 18993
mp 342 18985 18994
intro 18995
dne 18996
mp 352 18979 18997
intro 18998
intro 18999
gen 19000
gen 19001
gen 19002
gen 19003
mp 360 18975 19004
intro 19005
= 319 183
imp 19007 89
all 19008
imp 19009 89
imp 19010 89
imp 317 19011
imp 19012 89
imp 19013 89
all 19014
imp 19015 89
imp 329 19016
all 19017
= 10468 0
imp 19019 89
all 19020
imp 19021 89
imp 19022 89
imp 10466 19023
imp 19024 89
imp 19025 89
all 19026
imp 19027 89
ind 329
+ 58 0
= 19030 0
imp 19031 89
all 19032
imp 19033 89
imp 19034 89
imp 250 19035
imp 19036 89
spec 19026 0 2053
mp 250 2053 17335
* 208 0
+ 19040 0
= 19041 0
spec 19032 0 2053
* 6 0
+ 19044 0
= 19045 1
mul0 208
law 19047
add0 19040
law 19049
subst 19046 19040 0 19048 19050
mp 19042 19043 19051
intro 19052
mp 19034 19039 19053
intro 19054
mp 19037 19038 19055
intro 19056
mp 19028 19029 19057
+ 601 5
= 19059 313
imp 19060 89
all 19061
imp 19062 89
imp 19063 89
imp 8391 19064
imp 19065 89
imp 19066 89
all 19067
imp 19068 89
mp 323 2053 2053
intro 19070
intro 19071
mp 325 2053 19072
intro 19073
dne 19074
+ 13786 5
= 19076 591
imp 19077 89
all 19078
imp 19079 89
imp 19080 89
imp 10495 19081
imp 19082 89
imp 19083 89
all 19084
imp 19085 89
= 6 313
imp 19087 89
+ 2884 1
= 19089 591
imp 19090 89
all 19091
imp 19092 89
+ 601 183
= 19094 313
imp 19095 89
all 19096
imp 19097 89
imp 19098 89
imp 19093 19099
imp 19100 89
spec 19084 6 2053
imp 17365 89
+ 1593 1
= 19104 5
imp 19105 89
all 19106
imp 19107 89
imp 19103 19108
imp 3100 19109
spec 225 6 2053
spec 19110 313 19111
mp 2903 19112 2053
mp 19088 19113 2053
mp 19093 2053 19114
+ 318 6
= 19116 183
spec 19096 1 2053
+ 598 183
= 19119 1
s 319
s 13776
= 19122 208
refl 19121
law 19124
subst 19123 319 17 2053 19125
addS 318 5
law 19127
subst 19120 19121 183 19126 19128
mp 19117 19118 19129
intro 19130
mp 19098 19115 19131
intro 19132
mp 19101 19102 19133
intro 19134
mp 19086 2053 19135
intro 19136
+ 601 0
= 19138 313
imp 19139 89
all 19140
imp 19141 89
imp 19142 89
imp 10889 19143
imp 19144 89
spec 19084 0 2053
spec 250 127 2053
mp 10889 2053 19147
* 313 208
+ 19149 0
= 19150 183
spec 19140 208 2053
+ 14199 0
= 19153 1
+ 318 313
= 14043 1
+ 64 1
+ 64 183
= 19157 19158
= 1 591
= 1 183
refl 6
law 19162
subst 19161 6 313 2053 19163
refl 313
law 19165
subst 19160 313 6 19164 19166
+ 58 6
refl 19168
law 19169
subst 19159 6 313 19167 19170
subst 19156 19116 183 19129 19171
mulS 313 1
law 19173
add0 19149
law 19175
subst 19154 19149 19155 19174 19176
subst 19154 19155 183 19172 19177
mp 19151 19152 19178
intro 19179
mp 19142 19148 19180
intro 19181
mp 19145 19146 19182
intro 19183
mp 19086 2053 19184
intro 19185
mp 19088 19137 19186
intro 19187
dne 19188
mp 19086 2053 19189
intro 19190
gen 19191
mp 322 19075 19192
intro 19193
dne 19194
intro 19195
mp 325 2053 13933
intro 19197
dne 19198
mp 317 19196 19199
mp 19069 2053 19200
intro 19201
gen 19202
mp 328 2053 19203
intro 19204
dne 19205
intro 19206
gen 19207
mp 19018 19058 19208
gen 19209
mp 331 19006 19210
intro 19211
= 8 313
imp 19213 89
all 19214
imp 19215 89
imp 19216 298
imp 259 19217
all 19218
imp 19219 302
imp 19220 89
imp 19221 89
imp 259 19222
imp 19223 89
imp 19224 89
all 19225
imp 19226 89
imp 310 19227
all 19228
imp 773 298
imp 259 19230
all 19231
imp 19232 215
imp 19233 89
imp 19234 89
imp 259 19235
imp 19236 89
imp 19237 89
all 19238
imp 19239 89
ind 310
= 59 183
imp 19242 89
all 19243
imp 19244 89
imp 773 19245
imp 259 19246
all 19247
imp 117 89
imp 19248 19249
imp 19250 89
imp 19251 89
imp 250 19252
imp 19253 89
spec 19238 208 2053
spec 196 0 2053
spec 10415 1 10416
spec 10414 0 19257
mp 259 19258 2053
mp 773 19259 2053
mp 1297 19256 19260
intro 19261
dne 19262
intro 19263
intro 19264
gen 19265
mp 19248 2053 19266
mp 117 19267 13585
intro 19268
mp 19251 19039 19269
intro 19270
mp 19254 19255 19271
intro 19272
mp 19240 19241 19273
= 8 591
imp 19275 89
all 19276
imp 19277 89
imp 19278 298
imp 259 19279
all 19280
imp 19281 11135
imp 19282 89
imp 19283 89
imp 259 19284
imp 19285 89
imp 19286 89
all 19287
imp 19288 89
* 5 183
= 246 19290
imp 19291 89
all 19292
imp 19293 89
* 17 313
= 59 19295
imp 19296 89
all 19297
imp 19298 89
imp 19216 19299
imp 259 19300
all 19301
= 128 19290
imp 19303 89
all 19304
imp 19305 89
imp 19306 89
imp 19302 19307
imp 19308 89
imp 19309 89
imp 19294 19310
imp 19311 89
spec 19287 18589 2053
spec 266 1 2053
spec 265 6 19314
mp 259 19315 2053
spec 250 5 2053
mp 10410 19316 19317
mp 19294 2053 19318
imp 19161 89
spec 6062 183 6064
imp 393 446
imp 259 19322
spec 19323 1 2053
mp 259 19324 2053
spec 281 17 8392
spec 224 183 14301
mp 19216 19327 2053
mp 19320 19328 2053
mp 317 19326 19329
mp 294 19325 19330
mp 298 19321 19331
mp 19299 2053 19332
intro 19333
= 64 19290
spec 19297 5 2053
= 6157 19295
subst 2949 1 183 2053 3034
* 1 313
= 318 19339
spec 66 183 2053
spec 19340 5 19341
subst 19337 183 1 19338 19342
mp 19335 19336 19343
intro 19344
mp 19299 2053 19345
intro 19346
mp 19320 19334 19347
intro 19348
dne 19349
intro 19350
intro 19351
gen 19352
mp 19302 2053 19353
= 8 19290
imp 19355 89
all 19356
imp 19357 89
spec 6307 1 6308
spec 3148 18589 19359
mp 136 19360 2053
spec 289 1 2053
spec 288 6 19362
mp 10410 19363 19317
mp 19358 19361 19364
mp 19306 19354 19365
intro 19366
mp 19309 19319 19367
intro 19368
mp 19312 19313 19369
intro 19370
intro 19371
mp 136 2053 2053
intro 19373
intro 19374
mp 303 2053 19375
intro 19376
dne 19377
mp 136 19372 19378
intro 19379
mp 301 2053 2053
intro 19381
intro 19382
mp 303 2053 19383
intro 19384
dne 19385
mp 301 19380 19386
intro 19387
mp 304 2053 2053
intro 19389
intro 19390
mp 306 2053 19391
intro 19392
dne 19393
mp 304 19388 19394
intro 19395
mp 306 2053 13003
intro 19397
dne 19398
mp 259 19396 19399
intro 19400
mp 307 19401 2053
mp 19289 2053 19402
intro 19403
gen 19404
mp 309 2053 19405
intro 19406
dne 19407
intro 19408
gen 19409
mp 19229 19274 19410
gen 19411
mp 312 19212 19412
intro 19413
+ 6077 1
= 19415 69
imp 19416 89
all 19417
imp 19418 89
= 25 6077
imp 19420 89
all 19421
imp 19422 89
= 128 15709
imp 19424 89
all 19425
imp 19426 89
+ 15709 1
= 19428 5
imp 19429 89
all 19430
imp 19431 89
imp 19432 136
imp 19427 19433
spec 3149 14918 3150
spec 19434 59 19435
= 5 14918
spec 14304 14918 14305
= 1 6077
refl 14918
law 19440
subst 19439 14918 5 14943 19441
mp 19437 19438 19442
mp 19423 19436 19443
= 19428 163
imp 19445 89
all 19446
imp 19447 89
imp 259 19448
imp 8284 19449
= 162 747
imp 19451 89
all 19452
imp 19453 89
imp 123 19454
imp 2061 19455
all 19456
= 8826 163
imp 19458 89
all 19459
imp 19460 89
imp 123 19461
imp 10931 19462
all 19463
all 19464
spec 172 5 2053
spec 19465 5 19466
spec 19457 51 19467
spec 19450 1 19468
mp 8280 19469 8306
mp 259 19470 2053
mp 19419 19444 19471
intro 19472
gen 19473
gen 19474
mp 290 19414 19475
intro 19476
+ 17368 1
= 19478 17366
imp 19479 89
all 19480
imp 19481 89
= 11899 18
imp 19483 89
all 19484
imp 19485 89
imp 19486 1680
all 19487
spec 181 5 2053
spec 19488 1 19489
spec 179 51 19490
= 184 17366
imp 19492 89
all 19493
imp 19494 89
= 19478 183
imp 19496 89
all 19497
imp 19498 89
+ 15860 1
= 19500 313
imp 19501 89
all 19502
imp 19503 89
= 19500 5
imp 19505 89
all 19506
imp 19507 89
imp 3100 19508
imp 19504 19509
+ 15092 1
= 19511 17
imp 19512 89
all 19513
imp 19514 89
= 19511 5
imp 19516 89
all 19517
imp 19518 89
imp 123 19519
imp 19515 19520
all 19521
spec 140 17366 2053
spec 19522 6 19523
spec 19510 17394 19524
= 17366 6
imp 17370 19508
spec 125 17366 2053
spec 19527 6 19528
subst 19161 6 15080 17383 19163
subst 17370 15080 6 19530 17367
mp 19526 19529 19531
mp 19499 19525 19532
= 7 17366
imp 19534 89
all 19535
imp 19536 89
imp 201 3100
imp 10939 19538
spec 3113 208 3114
spec 19539 17394 19540
mp 188 19541 2053
= 208 17394
imp 17393 201
spec 125 208 2053
spec 19544 17394 19545
subst 17397 17394 246 17396 17410
subst 17393 246 17394 19547 17412
mp 19543 19546 19548
mp 19537 19542 19549
mp 19495 19533 19550
mp 19482 19491 19551
intro 19552
gen 19553
gen 19554
mp 283 19477 19555
intro 19556
= 749 378
imp 19558 89
all 19559
imp 19560 89
* 127 64
= 19562 69
spec 19559 64 2053
* 142 6045
= 19565 1
* 268 5
* 747 17
= 19568 6157
refl 19567
law 19570
subst 19569 268 17 2053 19571
= 1 19568
spec 7368 5 8178
subst 19573 19567 19562 19574 19571
subst 19566 19567 69 19572 19575
mp 19563 19564 19576
intro 19577
mp 19561 2053 19578
intro 19579
gen 19580
mp 271 2053 19581
intro 19582
dne 19583
intro 19584
gen 19585
gen 19586
gen 19587
mp 280 19557 19588
intro 19589
+ 16935 1
= 19591 69
imp 19592 89
all 19593
imp 19594 89
= 246 16935
imp 19596 89
all 19597
imp 19598 89
= 19591 5
imp 19600 89
all 19601
imp 19602 89
imp 19603 259
imp 19599 19604
spec 10415 16935 10416
spec 19605 59 19606
= 51 16935
= 51 1
imp 19609 259
spec 125 51 2053
spec 19610 16935 19611
= 1 16935
refl 16935
law 19614
subst 19613 16935 51 16950 19615
mp 19608 19612 19616
mp 19599 19607 19617
= 19591 163
imp 19619 89
all 19620
imp 19621 89
imp 259 19622
imp 523 19623
= 6718 747
imp 19625 89
all 19626
imp 19627 89
imp 123 19628
imp 389 19629
all 19630
spec 14502 5 14503
spec 19631 51 19632
spec 19624 1 19633
mp 255 19634 2053
mp 259 19635 2053
mp 19595 19618 19636
intro 19637
intro 19638
gen 19639
gen 19640
mp 267 19590 19641
intro 19642
gen 10422
mp 251 19643 19644
intro 19645
= 236 235
= 235 6832
imp 19648 8452
imp 17339 19649
= 6832 236
imp 19651 940
imp 1680 19652
all 19653
spec 241 5 2053
spec 19654 17 19655
spec 19650 1 19656
mp 405 19657 11139
* 127 6
= 1 19659
refl 235
law 19661
subst 19660 235 236 2053 19662
mp 19647 19658 19663
subst 1055 5 17 19664 6231
mp 37 2053 19665
intro 19666
= 6832 235
imp 19668 10793
imp 147 19669
= 7312 236
imp 19671 9038
imp 6304 19672
all 19673
spec 241 17 2053
spec 19674 5 19675
spec 19670 1 19676
mp 132 19677 2053
mp 237 19678 2053
mp 37 2053 19679
intro 19680
mp 11131 19667 19681
intro 19682
dne 19683
intro 19684
gen 19685
gen 19686
gen 19687
mp 245 19646 19688
intro 19689
= 18589 0
= 142 143
= 1 11744
refl 8771
law 19694
subst 19693 8771 127 8773 19695
subst 19692 0 1 6251 19696
subst 12274 128 17 2053 19697
intro 19698
= 19157 0
= 7712 0
imp 19701 206
spec 233 64 2053
spec 19702 1 19703
+ 6045 5
= 19705 1
= 1 19290
mulS 1 5
law 19708
refl 18589
law 19710
subst 19707 18589 19157 19709 19711
subst 19706 18589 0 2053 19712
mp 19700 19704 19713
mp 206 19699 19714
intro 19715
+ 19659 18589
+ 19659 0
= 19717 19718
+ 1 19290
= 19720 6757
= 19290 0
imp 19721 19722
+ 1 19295
= 19724 13
= 19295 5
imp 19725 19726
all 19727
spec 46 18589 2053
spec 19728 0 19729
spec 19723 19659 19730
* 142 183
+ 19732 19290
= 19733 1
* 128 6
* 11898 183
= 19736 1
* 17 6
* 127 183
= 19739 1
+ 19732 0
= 1 19741
add0 19659
law 19743
refl 19718
law 19745
subst 19742 19718 19659 19744 19746
= 1 19732
refl 19659
law 19749
subst 19748 19659 19738 2053 19750
subst 19740 19659 19718 19747 19751
* 1 183
= 19736 19753
refl 19735
law 19755
subst 19754 128 17 2053 19756
subst 19737 19738 19718 19752 19757
+ 6983 127
+ 64 19759
+ 1 19760
= 1 19736
* 3066 15080
+ 5 142
* 19764 17350
= 19765 1
+ 1 64
+ 19767 19759
+ 17633 1
+ 5 7712
= 19769 19770
spec 22 64 14868
spec 19771 19759 19772
* 1 15080
* 127 15080
+ 19774 19775
* 5 17350
* 142 17350
+ 19777 19778
= 19779 1
+ 19767 19775
+ 17633 19778
= 19782 19769
= 19778 1
+ 127 6983
spec 9620 6983 9621
+ 15709 163
+ 6105 161
= 19788 1
+ 127 163
+ 142 161
= 19791 143
refl 19790
law 19793
subst 19792 163 6983 7031 19794
= 19788 17935
spec 53 127 2053
refl 19787
law 19798
subst 19796 15709 127 19797 19799
subst 19789 19790 19785 19795 19800
* 142 246
+ 6105 749
= 19802 19803
spec 17703 51 17704
spec 19804 5 19805
subst 19784 19787 19785 19801 19806
subst 19784 19785 19759 19786 19807
refl 19781
law 19809
subst 19783 19775 19759 19808 19810
+ 1 19778
= 19779 19812
= 19777 1
+ 52 64
+ 14918 6045
+ 1 6045
= 19816 19817
refl 19815
law 19819
subst 19818 52 1 14979 19820
spec 14986 5 14987
subst 19814 19815 19767 19821 19822
refl 19776
law 19824
subst 19813 19774 19767 19823 19825
subst 19780 19781 19768 19811 19826
* 19764 1
+ 59 749
= 19828 19829
spec 79 127 14997
spec 19830 15080 19831
subst 19766 19776 19768 19827 19832
subst 19766 19768 19761 19773 19833
* 3066 6
* 19764 183
= 19836 19828
refl 19835
law 19838
subst 19837 6 15080 17383 19839
spec 9620 1 9621
subst 19754 128 3066 19841 19756
subst 19737 19835 19763 19840 19842
subst 19737 19763 19761 19834 19843
subst 19762 19735 19761 19844 19756
+ 19759 19767
+ 1274 142
+ 19847 17633
= 19848 1
+ 64 127
+ 1 19850
+ 6983 19851
+ 6045 142
+ 5 19853
+ 1274 19854
= 19855 1
+ 6983 19850
+ 1 19857
+ 1274 19853
+ 5 19859
= 19860 8
+ 1274 7712
+ 6045 16815
= 19862 19863
spec 17827 64 17828
spec 19864 127 19865
refl 19858
law 19867
subst 19861 19857 19760 19866 19868
spec 17827 1 17828
spec 16817 19850 19870
subst 19856 19858 19761 19869 19871
+ 127 19767
+ 6983 19873
+ 142 17633
+ 1274 19875
= 19876 16815
= 19875 1
+ 127 64
+ 1 19879
+ 142 6045
+ 5 19881
= 19882 8
spec 9620 64 9621
refl 19880
law 19885
subst 19883 19879 19850 19884 19886
spec 11881 64 15326
subst 19878 19880 19851 19887 19888
refl 19874
law 19890
subst 19877 19873 19851 19889 19891
+ 19847 1
+ 1274 143
= 19893 19894
+ 6980 5
+ 19896 1
= 19897 17823
all 19898
spec 23 6983 2053
spec 19899 127 19900
spec 19895 19767 19901
subst 19849 19874 19852 19892 19902
subst 19849 19852 19761 19872 19903
+ 19759 18589
+ 19847 19290
= 19906 19893
= 19290 1
= 19290 59
subst 19909 6 15080 17383 19711
subst 19908 19774 19767 19823 19910
refl 19905
law 19912
subst 19907 18589 19767 19911 19913
= 19733 19720
= 19732 1
= 19732 749
subst 19917 6 15080 17383 19750
subst 19916 19775 19759 19808 19918
refl 19717
law 19920
subst 19915 19659 19759 19919 19921
subst 19734 19905 19846 19914 19922
subst 19734 19846 19761 19904 19923
subst 19734 19761 19735 19845 19924
subst 19734 19735 19718 19758 19925
mp 19719 19731 19926
mp 19691 19716 19927
mp 10793 2053 19928
intro 19929
gen 19930
mp 131 2053 19931
intro 19932
dne 19933
intro 19934
intro 19935
gen 19936
gen 19937
gen 19938
mp 242 19690 19939
intro 19940
+ 5 208
= 19942 0
= 208 0
imp 19943 19944
imp 232 19945
all 19946
= 6757 0
imp 19948 1292
ind 232
mp 19949 19950 9260
= 9 0
nz 8
law 19953
s 18
= 19955 1
+ 17 6
= 1 19957
addS 5 1
law 19959
refl 19942
law 19961
subst 19958 19942 9 19960 19962
subst 19956 19942 0 2053 19963
mp 19952 19954 19964
intro 19965
dne 19966
intro 19967
intro 19968
gen 19969
mp 19947 19951 19970
gen 19971
mp 234 19941 19972
intro 19973
spec 3113 1 3114
spec 8405 5 19975
spec 5212 1 5213
mp 123 19977 2053
mp 202 19978 2053
mp 201 19976 19979
mp 219 19980 2053
mp 3087 3088 19981
intro 19982
dne 19983
intro 19984
intro 19985
gen 19986
gen 19987
mp 230 19974 19988
intro 19989
mp 207 18904 2053
spec 1616 1 2053
+ 591 5
= 19993 1
= 1 148
refl 150
law 19996
subst 19995 150 17 2053 19997
subst 1036 17 150 19998 3462
= 19993 143
+ 51 3066
+ 127 208
+ 142 6
= 1 20003
= 20003 1
+ 127 246
+ 142 15080
= 20007 1
+ 51 128
+ 51 11898
= 20010 246
refl 20009
law 20012
subst 20011 128 3066 19841 20013
+ 142 246
+ 51 143
= 20015 20016
spec 15318 51 15319
spec 20017 1 20018
subst 20008 20009 20001 20014 20019
= 20003 143
refl 20002
law 20022
subst 20021 208 246 17412 20023
subst 20005 20006 20001 20020 20024
subst 20004 20002 20001 20025 20023
+ 15664 1
+ 15063 5
= 20028 1
+ 15063 1
= 20030 20016
spec 16830 127 16831
spec 20031 1 20032
subst 20029 20009 20001 20014 20033
= 19993 13
refl 695
law 20036
subst 20035 313 15664 15875 20037
subst 19994 20027 20001 20034 20038
subst 19994 20001 20002 20026 20039
subst 20000 208 5 10462 20040
subst 19994 150 17 19999 20041
mp 8400 19992 20042
intro 20043
mp 1618 2053 20044
intro 20045
gen 20046
mp 211 19991 20047
intro 20048
dne 20049
mp 8403 2053 20050
intro 20051
= 127 128
= 1 8771
refl 11637
law 20055
subst 20054 11637 17 17773 20056
subst 20053 0 1 6251 20057
subst 3281 25 5 2053 20058
mp 37 2053 20059
intro 20060
dne 20061
mp 8403 2053 20062
intro 20063
mp 207 20052 20064
intro 20065
dne 20066
mp 8403 2053 20067
intro 20068
gen 20069
mp 122 2053 20070
intro 20071
dne 20072
intro 20073
intro 20074
gen 20075
gen 20076
mp 226 19990 20077
intro 20078
imp 201 89
= 8 183
imp 20081 89
all 20082
imp 20083 89
imp 20080 20084
all 20085
imp 221 20086
all 20087
imp 112 89
imp 20089 773
all 20090
ind 221
mp 112 2053 6324
intro 20093
dne 20094
intro 20095
gen 20096
mp 20091 20092 20097
spec 190 1 2053
spec 189 17 20099
spec 11136 1 2053
imp 665 10911
spec 190 17 2053
spec 20102 1 20103
mp 136 20104 2053
subst 3110 208 5 10462 20105
mp 8403 2053 20106
intro 20107
mp 302 20101 20108
mp 294 20100 20109
subst 19278 208 5 10462 20110
mp 8315 2053 20111
intro 20112
gen 20113
mp 211 19991 20114
intro 20115
dne 20116
mp 20084 2053 20117
intro 20118
spec 112 6 2053
subst 19216 0 1 6251 20120
mp 20084 2053 20121
intro 20122
mp 207 20119 20123
intro 20124
dne 20125
intro 20126
gen 20127
intro 20128
gen 20129
mp 20088 20098 20130
mp 222 20079 20131
intro 20132
imp 19944 89
= 6 208
imp 20135 89
all 20136
imp 20137 89
imp 20134 20138
imp 213 20139
all 20140
imp 1292 89
= 0 208
imp 20143 89
all 20144
imp 20145 89
imp 20142 20146
ind 213
mp 1292 2053 6327
intro 20149
dne 20150
intro 20151
mp 20147 20148 20152
= 208 208
spec 20136 1 2053
refl 208
law 20156
mp 20154 20155 20157
intro 20158
intro 20159
intro 20160
gen 20161
mp 20141 20153 20162
mp 214 20133 20163
intro 20164
mp 201 19976 2053
spec 125 1 2053
spec 124 5 20167
subst 1055 5 1 2053 6231
mp 2949 20168 20169
mp 219 20166 20170
mp 3087 3088 20171
intro 20172
intro 20173
gen 20174
gen 20175
mp 205 20165 20176
intro 20177
nz 1
law 20179
= 19942 11690
+ 1 6
= 20182 6757
= 6 0
imp 20183 20184
+ 1 183
= 20186 13
= 183 5
imp 20187 20188
all 20189
spec 46 208 2053
spec 20190 0 20191
spec 20185 5 20192
= 19957 1
subst 17349 5 11690 11696 2053
+ 17 15080
= 20196 1
+ 17 246
= 20198 17359
spec 15166 51 15167
spec 20199 1 20200
subst 20197 16325 17346 17357 20201
= 19957 25
subst 20203 208 246 17412 19962
subst 20194 16324 17346 20202 20204
subst 20194 17346 7 17388 20205
subst 20194 7 11690 20195 20206
mp 20181 20193 20207
mp 19944 20180 20208
mp 89 2053 20209
intro 20210
gen 20211
mp 194 2053 20212
intro 20213
dne 20214
intro 20215
gen 20216
mp 197 20178 20217
intro 20218
spec 10937 1 2053
+ 313 5
= 20221 208
subst 1055 5 25 11584 6231
= 20221 1
+ 51 42
s 25
s 150
= 1 20227
= 20227 1
+ 42 51
+ 9942 51
= 20231 1
+ 1 17350
spec 16326 17 16328
+ 1 17368
+ 5 15860
= 20236 8
refl 20235
law 20238
subst 20237 17368 17350 17768 20239
+ 9942 1
= 20241 15164
spec 22 17 14868
spec 20242 51 20243
subst 20232 20235 20233 20240 20244
subst 20232 20233 20225 20234 20245
s 42
= 1 20231
+ 42 0
s 20249
+ 9942 0
s 20251
= 20252 208
add0 42
law 20254
refl 20250
law 20256
subst 20253 20249 42 20255 20257
addS 42 0
law 20259
subst 20232 20250 20247 20258 20260
refl 20230
law 20262
subst 20248 20230 20247 20261 20263
= 20227 208
refl 20226
law 20266
subst 20265 25 42 9973 20267
subst 20229 20247 20230 20264 20268
subst 20229 20230 20225 20246 20269
subst 20228 20226 20225 20270 20267
+ 15664 5
= 20272 1
+ 51 150
= 20274 246
refl 17359
law 20276
subst 20275 25 42 9973 20277
= 20027 20009
spec 16830 17 16831
spec 20279 1 20280
subst 20273 17359 20225 20278 20281
= 20221 13
refl 184
law 20284
subst 20283 183 17350 17783 20285
subst 20224 17358 20225 20282 20286
subst 20224 20225 20226 20271 20287
subst 20222 25 5 20223 20288
mp 185 20220 20289
intro 20290
mp 10939 2053 20291
intro 20292
gen 20293
mp 122 2053 20294
intro 20295
dne 20296
intro 20297
gen 20298
gen 20299
mp 191 20219 20300
intro 20301
spec 145 1 2053
+ 128 5
= 20304 18
= 11899 128
= 11898 127
imp 20306 20307
= 12526 8
= 11544 5
imp 20309 20310
all 20311
spec 40 128 2053
spec 20312 17 20313
spec 20308 5 20314
+ 11898 17
= 20316 1
+ 1 9942
+ 148 5
= 1 20319
= 20319 1
+ 810 5
= 20322 1
+ 5 3066
spec 32 127 15182
+ 17 11898
= 20326 25
refl 15164
law 20328
subst 20327 128 3066 19841 20329
+ 810 1
+ 17 143
= 20331 20332
spec 14826 127 14827
spec 20333 1 20334
subst 20323 15164 20324 20330 20335
subst 20323 20324 20318 20325 20336
= 20319 13
refl 174
law 20339
subst 20338 150 9942 10256 20340
subst 20321 20241 20318 20337 20341
subst 20320 174 20318 20342 20340
+ 3066 5
+ 19764 17
= 20345 1
+ 1 150
+ 5 148
= 20348 8
refl 20347
law 20350
subst 20349 150 9942 10256 20351
+ 19764 1
= 20353 11880
spec 22 127 14868
spec 20354 5 20355
subst 20346 20347 20318 20352 20356
= 20316 42
refl 20304
law 20359
subst 20358 128 3066 19841 20360
subst 20317 20344 20318 20357 20361
subst 20317 20318 174 20343 20362
subst 20317 174 18 2053 20363
mp 20305 20315 20364
mp 129 20303 20365
intro 20366
mp 147 2053 20367
intro 20368
gen 20369
mp 177 2053 20370
intro 20371
dne 20372
intro 20373
gen 20374
gen 20375
gen 20376
mp 182 20302 20377
intro 20378
= 10596 161
imp 20380 89
all 20381
imp 20382 89
+ 6988 1
= 20384 5705
imp 20385 89
all 20386
imp 20387 89
+ 6983 749
+ 5705 20389
= 20390 161
spec 20386 20389 2053
+ 1274 64
+ 6988 20393
= 20394 6046
= 1 14719
refl 505
law 20397
subst 20396 505 142 2053 20398
subst 5502 142 505 20399 5701
* 14719 5
+ 1274 20401
+ 6988 20402
* 14719 1
= 20403 20404
= 1 11898
refl 128
law 20407
subst 20406 128 17 2053 20408
subst 1036 17 128 20409 3462
= 20403 1
+ 6983 6980
+ 7093 20412
+ 64 20413
* 505 128
* 14719 11898
= 1 20416
= 20416 1
+ 5 394
* 20419 3066
+ 17 542
* 20421 19764
= 20422 1
+ 64 6983
+ 7093 6980
+ 20424 20425
+ 6045 1274
+ 7162 7808
+ 20427 20428
= 20429 1
+ 6983 20425
+ 64 20431
+ 1274 20428
+ 6045 20433
= 20434 7712
+ 1274 11875
+ 7162 16815
= 20436 20437
spec 17827 7093 17828
spec 20438 6980 20439
refl 20432
law 20441
subst 20435 20431 20413 20440 20442
+ 20427 1
= 20444 19863
spec 15655 6983 15656
spec 20445 20425 20446
subst 20430 20432 20414 20443 20447
* 5 3066
* 394 3066
+ 20449 20450
* 17 19764
* 542 19764
+ 20452 20453
= 20454 1
+ 20424 20450
+ 20427 20453
= 20457 20444
= 20453 1
+ 814 5705
+ 876 6988
= 20461 1
+ 7093 5705
+ 7162 6988
= 20464 11875
refl 20463
law 20466
subst 20465 5705 6980 6994 20467
+ 1 6988
= 20461 20469
refl 20460
law 20471
subst 20470 814 7093 7290 20472
subst 20462 20463 20425 20468 20473
* 542 8
+ 876 878
= 20475 20476
spec 12437 1 12438
spec 20477 127 20478
subst 20459 20460 20425 20474 20479
refl 20456
law 20481
subst 20458 20450 20425 20480 20482
+ 1 20453
= 20454 20484
= 20452 1
+ 59 6983
+ 69 1274
= 20488 17655
refl 20487
law 20490
subst 20489 59 64 6583 20491
spec 14934 1 14935
spec 72 127 20493
subst 20486 20487 20424 20492 20494
refl 20451
law 20496
subst 20485 20449 20424 20495 20497
subst 20455 20456 20426 20483 20498
* 20421 1
+ 70 878
= 20500 20501
* 150 1
+ 268 59
= 20503 20504
all 20505
spec 80 5 2053
spec 20506 394 20507
spec 20502 3066 20508
subst 20423 20451 20426 20499 20509
subst 20423 20426 20414 20448 20510
* 20419 128
* 20421 11898
= 20513 20500
refl 20512
law 20515
subst 20514 128 3066 19841 20516
* 1 11898
= 20416 20518
spec 10040 5 10041
refl 20415
law 20521
subst 20519 505 20419 20520 20522
subst 20418 20512 20420 20517 20523
subst 20418 20420 20414 20511 20524
subst 20417 20415 20414 20525 20522
+ 7093 6983
+ 64 20527
+ 6980 20528
+ 7162 1274
+ 6045 20530
+ 7808 20531
= 20532 1
+ 6980 20527
+ 64 20534
+ 7808 20530
+ 6045 20536
= 20537 7712
= 20536 1
+ 6980 6983
+ 7093 20540
+ 7808 1274
+ 7162 20542
= 20543 11875
+ 7808 1
+ 1 7808
= 20545 20546
spec 15 6980 2053
spec 20547 6983 20548
refl 20541
law 20550
subst 20544 20540 20412 20549 20551
+ 7808 11875
+ 7162 20545
= 20553 20554
+ 7342 8
+ 7342 1
+ 5 20557
= 20556 20558
all 20559
spec 34 6980 2053
spec 20560 7093 20561
spec 20555 6983 20562
subst 20539 20541 20413 20552 20563
refl 20535
law 20565
subst 20538 20534 20413 20564 20566
+ 7808 7712
+ 6045 20545
= 20568 20569
spec 20560 64 20561
spec 20570 20527 20571
subst 20533 20535 20414 20567 20572
* 505 1
+ 6983 20574
+ 6980 20575
+ 7808 20402
= 20577 20545
= 20402 1
+ 64 7093
+ 6983 20580
+ 6045 7162
+ 1274 20582
= 20583 1
+ 6983 7093
+ 64 20585
+ 1274 7162
+ 6045 20587
= 20588 7712
spec 17656 7093 17657
refl 20586
law 20591
subst 20589 20585 20527 20590 20592
spec 19864 7093 19865
subst 20584 20586 20528 20593 20594
= 20402 16815
= 20401 1
* 20419 1
* 20421 5
= 20599 1
+ 59 814
+ 69 876
= 20602 1
+ 64 814
+ 6045 876
= 20605 7712
refl 20604
law 20607
subst 20606 814 7093 7290 20608
= 20602 12406
refl 20601
law 20611
subst 20610 59 64 6583 20612
subst 20603 20604 20580 20609 20613
spec 20502 1 20508
subst 20600 20601 20580 20614 20615
= 20401 64
refl 20574
law 20618
subst 20617 505 20419 20520 20619
subst 20597 20598 20580 20616 20620
refl 20575
law 20622
subst 20596 20574 20580 20621 20623
subst 20579 20581 20528 20595 20624
refl 20576
law 20626
subst 20578 20575 20528 20625 20627
+ 1 20402
= 20403 20629
+ 5705 20575
refl 20631
law 20632
subst 20630 5705 6980 6994 20633
subst 20411 20576 20529 20628 20634
subst 20411 20529 20414 20573 20635
subst 20411 20414 20415 20526 20636
subst 20405 128 17 20410 20637
subst 20395 505 142 20400 20638
mp 20391 20392 20639
intro 20640
mp 20388 2053 20641
intro 20642
gen 20643
mp 131 2053 20644
intro 20645
dne 20646
mp 20383 2053 20647
intro 20648
gen 20649
mp 146 2053 20650
intro 20651
dne 20652
intro 20653
intro 20654
gen 20655
gen 20656
gen 20657
gen 20658
mp 173 20379 20659
intro 20660
+ 394 127
+ 20662 1
= 20663 148
imp 20664 89
all 20665
imp 20666 89
+ 542 142
+ 20668 1
= 20669 20662
imp 20670 89
all 20671
imp 20672 89
+ 20662 8
= 20674 148
spec 20671 8 2053
+ 20668 18
= 20677 3066
+ 14719 1
= 20677 20679
= 20677 1
+ 5 11830
+ 1 20682
+ 505 128
+ 14719 11898
= 1 20685
= 20685 1
+ 20419 3066
+ 20421 19764
= 20689 1
+ 1 11830
+ 5 20691
spec 32 11830 15182
+ 394 3066
+ 5 20694
+ 542 19764
+ 17 20696
= 20697 25
= 20696 1
+ 1 20662
+ 5 20668
= 20701 8
spec 10040 127 10041
refl 20700
law 20704
subst 20702 20662 11830 20703 20705
+ 549 8
+ 5 3631
= 20707 20708
all 20709
spec 34 394 2053
spec 20710 1 20711
spec 9933 127 20712
subst 20699 20700 20691 20706 20713
refl 20695
law 20715
subst 20698 20694 20691 20714 20716
+ 20421 1
+ 17 3598
= 20718 20719
spec 14826 394 14827
spec 20720 3066 20721
subst 20690 20695 20692 20717 20722
subst 20690 20692 20683 20693 20723
+ 20419 128
+ 20421 11898
= 20726 20718
refl 20725
law 20728
subst 20727 128 3066 19841 20729
+ 1 11898
= 20685 20731
refl 20684
law 20733
subst 20732 505 20419 20520 20734
subst 20687 20725 20688 20730 20735
subst 20687 20688 20683 20724 20736
subst 20686 20684 20683 20737 20734
+ 11830 13
+ 11841 3056
= 20740 1
+ 1 20419
+ 127 20742
+ 5 20421
+ 142 20744
= 20745 1
+ 127 20419
+ 1 20747
+ 142 20421
+ 5 20749
= 20750 8
+ 142 25
= 20752 20332
spec 15318 5 15319
spec 20753 394 20754
refl 20748
law 20756
subst 20751 20747 20682 20755 20757
spec 11881 20419 15326
subst 20746 20748 20683 20758 20759
+ 394 13
+ 127 20761
+ 542 3056
+ 142 20763
= 20764 143
= 20763 1
+ 1 505
+ 5 14719
= 20768 8
refl 20767
law 20770
subst 20769 505 20419 20520 20771
spec 9933 5 20712
subst 20766 20767 20742 20772 20773
refl 20762
law 20775
subst 20765 20761 20742 20774 20776
+ 11841 1
+ 142 3598
= 20778 20779
= 12182 15315
all 20781
spec 23 127 2053
spec 20782 394 20783
spec 20780 13 20784
subst 20741 20762 20743 20777 20785
subst 20741 20743 20683 20760 20786
+ 11830 8
+ 11841 18
= 20789 20778
refl 20788
law 20791
subst 20790 8 13 12141 20792
+ 1 18
= 20677 20794
refl 20674
law 20796
subst 20795 20662 11830 20703 20797
subst 20681 20788 20739 20793 20798
subst 20681 20739 20683 20787 20799
subst 20681 20683 20684 20738 20800
subst 20680 128 17 20410 20801
subst 20678 505 142 20400 20802
mp 20675 20676 20803
intro 20804
mp 20673 2053 20805
intro 20806
gen 20807
mp 131 2053 20808
intro 20809
dne 20810
mp 20667 2053 20811
intro 20812
gen 20813
mp 146 2053 20814
intro 20815
dne 20816
intro 20817
intro 20818
gen 20819
gen 20820
gen 20821
gen 20822
mp 160 20661 20823
intro 20824
= 11879 17
spec 10929 8 2053
+ 394 18
= 20828 1
= 20828 13
= 1 11544
subst 20831 11898 127 2053 12658
subst 8697 127 11898 20832 10743
+ 1 19764
+ 11544 5
= 1 20835
= 20835 1
+ 12843 5
= 20838 1
+ 5 9619
spec 32 142 15182
+ 17 505
= 20842 25
spec 9730 1 9731
refl 11880
law 20845
subst 20843 143 9619 20844 20846
+ 12843 1
+ 17 2062
= 20848 20849
spec 14826 142 14827
spec 20850 1 20851
subst 20839 11880 20840 20847 20852
subst 20839 20840 20834 20841 20853
= 20835 13
spec 9730 5 9731
refl 11899
law 20857
subst 20855 11898 19764 20856 20858
subst 20837 20353 20834 20854 20859
subst 20836 11899 20834 20860 20858
+ 142 13
+ 394 3056
= 20863 1
+ 5 11544
= 20865 8
refl 20731
law 20867
subst 20866 11898 19764 20856 20868
spec 9934 1 9935
spec 15317 5 20870
subst 20864 20731 20834 20869 20871
= 20828 2062
refl 11879
law 20874
subst 20873 8 13 12141 20875
subst 20829 20862 20834 20872 20876
subst 20829 20834 11899 20861 20877
subst 20830 11898 127 20833 20878
subst 20829 128 17 20410 20879
mp 20826 20827 20880
intro 20881
mp 10931 2053 20882
intro 20883
gen 20884
mp 131 2053 20885
intro 20886
dne 20887
mp 1680 2053 20888
intro 20889
gen 20890
mp 131 2053 20891
intro 20892
dne 20893
intro 20894
intro 20895
gen 20896
gen 20897
gen 20898
mp 141 20825 20899
intro 20900
= 11690 1
spec 121 0 2053
= 11637 1
subst 20904 5 1 2053 11693
mp 20902 20903 20905
intro 20906
intro 20907
gen 20908
gen 20909
mp 126 20901 20910
intro 20911
= 17394 208
spec 115 51 2053
= 1 6
subst 20915 208 246 17412 20157
subst 17398 246 208 20916 17396
mp 20913 20914 20917
intro 20918
gen 20919
mp 118 20912 20920
intro 20921
spec 110 1 2053
mp 3 20923 8972
intro 20924
gen 20925
mp 113 20922 20926
intro 20927
= 6757 1
spec 105 0 2053
mp 20929 20930 17402
intro 20931
gen 20932
mp 108 20928 20933
intro 20934
* 1 0
= 20936 0
spec 100 0 2053
mul0 1
law 20939
mp 20937 20938 20940
intro 20941
gen 20942
mp 103 20935 20943
intro 20944
spec 95 1 2053
mp 56 20946 15442
intro 20947
gen 20948
mp 98 20945 20949
intro 20950
spec 90 51 2053
mp 53 20952 14979
intro 20953
gen 20954
mp 93 20951 20955
intro 20956
* 69 208
* 17 236
= 20958 20959
imp 84 20960
all 20961
* 59 0
* 5 20936
= 20963 20964
ind 84
* 69 0
= 20967 1
= 6341 70
= 1 9246
refl 20936
law 20971
subst 20970 20936 0 20940 20972
refl 9246
law 20974
subst 20969 0 20936 20973 20975
= 1 6341
mul0 5
law 20978
subst 20977 9246 0 20979 20975
subst 6318 9246 20964 20976 20980
mul0 59
law 20982
subst 20968 0 20964 20981 20983
mp 20965 20966 20984
* 378 6
= 20986 1
+ 82 69
+ 1432 378
= 20989 1
+ 83 69
+ 18068 378
= 20992 1
+ 59 5
* 17 20994
+ 69 17
* 127 20996
= 20997 268
= 1 19738
mulS 5 1
law 21000
refl 236
law 21002
subst 20999 236 20994 21001 21003
refl 20995
law 21005
subst 20998 20994 236 21004 21006
= 1 20997
* 127 991
+ 18068 268
= 21009 21010
spec 15721 59 15722
spec 21011 5 21012
subst 21008 20995 20991 21013 21006
subst 20993 20995 20959 21007 21014
= 20989 17159
refl 20988
law 21017
subst 21016 82 83 2053 21018
subst 20990 20991 20959 21015 21019
mulS 69 1
law 21021
subst 20987 20988 20959 21020 21022
intro 21023
gen 21024
mp 20962 20985 21025
gen 21026
gen 21027
mp 87 20957 21028
intro 21029
* 845 5
= 21031 1
* 1 18
* 5 845
= 21034 1
+ 6157 64
+ 6983 6045
= 21037 1
+ 70 64
+ 163 6045
= 21040 973
spec 66 1 2053
spec 65 5 21042
refl 21039
law 21044
subst 21041 64 59 21043 21045
= 21037 19817
spec 65 17 21042
refl 21036
law 21049
subst 21047 6157 70 21048 21050
subst 21038 21039 77 21046 21051
* 5 128
+ 6983 59
= 21053 21054
spec 73 17 14971
spec 21055 5 21056
subst 21035 21036 77 21052 21057
* 845 1
* 1 845
= 21059 21060
spec 66 18 2053
spec 21061 1 21062
subst 21032 21033 77 21058 21063
gen 21064
gen 21065
gen 21066
mp 81 21030 21067
intro 21068
* 17 19942
+ 69 235
= 21070 21071
imp 72 21072
all 21073
* 5 6757
+ 59 9246
= 21075 21076
ind 72
* 17 11690
= 21079 1
= 69 1
+ 59 0
+ 69 0
= 21083 991
refl 21082
law 21085
subst 21084 0 9246 20980 21086
= 1 21083
add0 59
law 21089
subst 21088 21082 59 21090 21086
subst 21081 21082 21076 21087 21091
= 21079 70
refl 21075
law 21094
subst 21093 6757 1 17402 21095
subst 21080 59 21076 21092 21096
mp 21077 21078 21097
* 127 19957
= 21099 1
* 17 9
* 127 19955
= 21102 1
+ 68 17
* 127 18
+ 21105 127
= 21106 1
+ 71 17
+ 378 163
+ 21109 127
= 21110 1
+ 70 17
+ 69 21112
+ 163 127
+ 378 21114
= 21115 960
mulS 17 1
law 21117
subst 19660 235 21112 21118 19662
refl 21113
law 21120
subst 21116 21112 235 21119 21121
+ 21109 1
+ 378 973
= 21123 21124
+ 9024 1
+ 925 8
= 21126 21127
all 21128
spec 23 69 2053
spec 21129 70 21130
spec 21125 17 21131
subst 21111 21113 21071 21122 21132
= 21106 3066
refl 21104
law 21135
subst 21134 68 71 2053 21136
subst 21107 21108 21071 21133 21137
mulS 17 8
law 21139
subst 21103 21104 21071 21138 21140
= 21099 268
refl 21070
law 21143
subst 21142 19942 9 19960 21144
subst 21100 21101 21071 21141 21145
intro 21146
gen 21147
mp 21074 21098 21148
gen 21149
gen 21150
mp 75 21069 21151
intro 21152
= 236 18922
imp 65 21154
all 21155
= 20936 48
ind 65
= 9246 1
subst 21159 0 48 10747 20940
mp 21157 21158 21160
= 19738 1
= 20996 1
+ 64 5
* 6 17
= 1 21165
spec 62 1 2053
spec 61 5 21167
refl 18922
law 21169
subst 21166 18922 21164 21168 21170
= 20996 42
refl 20994
law 21173
subst 21172 59 64 2053 21174
subst 21163 21164 18922 21171 21175
subst 21162 20994 18922 21176 21001
intro 21177
gen 21178
mp 21156 21161 21179
gen 21180
mp 67 21153 21181
intro 21182
* 6 208
+ 236 208
= 21184 21185
imp 61 21186
all 21187
+ 20936 0
= 19040 21189
ind 61
= 19044 1
+ 9246 0
= 1 21193
add0 20936
law 21195
refl 21189
law 21197
subst 21194 21189 20936 21196 21198
subst 6318 20936 21189 21199 20973
subst 21192 0 21189 21200 19048
mp 21190 21191 21201
* 183 6
= 21203 1
+ 10952 183
= 21205 1
+ 60 6
+ 69 5
+ 21208 183
= 21209 1
+ 60 5
s 21211
+ 21208 17
s 21213
= 21214 1
+ 20994 1
s 21216
+ 20996 5
s 21218
= 21219 1
+ 20994 208
+ 20996 6
= 21222 20182
refl 21221
law 21224
subst 21223 20994 236 21004 21225
= 1 21222
addS 20994 1
law 21228
subst 21227 21221 21217 21229 21225
subst 21220 21221 21185 21226 21230
= 21214 208
+ 21208 1
+ 991 5
= 21233 21234
+ 475 1
+ 960 5
= 21236 21237
all 21238
spec 29 59 2053
spec 21239 1 21240
spec 21235 5 21241
refl 21212
law 21243
subst 21232 21211 21216 21242 21244
subst 21215 21217 21185 21231 21245
addS 60 5
law 21247
subst 21210 21212 21185 21246 21248
= 21205 20186
subst 21250 58 60 2053 19170
subst 21206 21207 21185 21249 21251
mulS 6 1
law 21253
subst 21204 19168 21185 21252 21254
intro 21255
gen 21256
mp 21188 21202 21257
gen 21258
mp 63 21183 21259
intro 21260
* 51 208
= 21262 208
imp 56 21263
all 21264
* 51 0
= 21266 0
ind 56
mul0 51
law 21269
mp 21267 21268 21270
* 51 6
= 21272 1
+ 55 51
+ 3042 51
= 21275 1
+ 55 0
s 21277
+ 3042 0
s 21279
= 21280 1
s 55
s 3042
= 21283 208
refl 21282
law 21285
subst 21284 55 1 2053 21286
= 21280 208
add0 55
law 21289
refl 21278
law 21291
subst 21288 21277 55 21290 21292
subst 21281 21282 208 21287 21293
addS 55 0
law 21295
subst 21276 21278 208 21294 21296
mulS 51 1
law 21298
subst 21273 21274 208 21297 21299
intro 21300
gen 21301
mp 21265 21271 21302
mp 57 21261 21303
intro 21304
= 14918 1
+ 20936 1
+ 9246 5
= 21308 1
= 21308 13
refl 21307
law 21311
subst 21310 20936 0 20940 21312
subst 21309 2 1 8972 21313
mulS 1 0
law 21315
subst 21306 21307 1 21314 21316
gen 21317
mp 54 21305 21318
intro 21319
* 0 208
= 21321 0
imp 49 21322
all 21323
* 0 0
= 21325 0
ind 49
mul0 0
law 21328
mp 21326 21327 21329
* 0 6
= 21331 1
+ 48 0
+ 1302 0
= 21334 1
add0 48
law 21336
subst 21335 48 0 2053 21337
mulS 0 1
law 21339
subst 21332 21333 0 21338 21340
intro 21341
gen 21342
mp 21324 21330 21343
mp 50 21320 21344
intro 21345
= 128 25
imp 21347 10793
= 143 8
imp 21349 9038
all 21350
spec 40 17 2053
spec 21351 5 21352
spec 21348 1 21353
= 150 1
= 9942 1
spec 14 5 17395
subst 21356 13 8 21357 2053
subst 21355 42 8 21358 9973
mp 36 21354 21359
intro 21360
gen 21361
gen 21362
gen 21363
mp 47 21346 21364
intro 21365
+ 17 208
= 21367 19942
imp 21368 37
imp 38 21369
all 21370
= 11690 6757
imp 21372 119
ind 38
subst 20904 6757 1 17402 2053
subst 941 11690 1 21375 11696
intro 21376
mp 21373 21374 21377
= 20226 9
inj 25 8
law 21380
+ 127 6
= 21382 1
subst 21383 19942 9 19960 2053
= 1 21382
addS 17 1
law 21386
refl 21367
law 21388
subst 21385 21367 20226 21387 21389
subst 20229 21367 9 21384 21390
mp 21379 21381 21391
mp 36 2053 21392
intro 21393
intro 21394
gen 21395
mp 21371 21378 21396
gen 21397
gen 21398
mp 41 21366 21399
intro 21400
+ 127 18
= 21402 1
+ 845 5
= 21404 1
+ 3056 1
+ 813 1
= 21407 15572
spec 14826 17 14827
spec 21408 1 21409
= 21404 13
refl 19
law 21412
subst 21411 18 3056 3069 21413
subst 21405 21406 31 21410 21414
= 1 21404
+ 845 1
= 21417 15571
spec 11901 5 11902
spec 21418 1 21419
subst 21416 19 20 21420 21413
subst 21403 19 31 21415 21421
gen 21422
gen 21423
gen 21424
mp 35 21401 21425
intro 21426
+ 17 13
+ 150 17
= 1 21429
spec 11901 1 11902
spec 14825 5 21431
refl 26
law 21433
subst 21430 26 21428 21432 21434
= 21402 128
refl 20
law 21437
subst 21436 8 13 12141 21438
subst 21403 21428 26 21435 21439
subst 21405 20 26 21440 21420
gen 21441
gen 21442
gen 21443
mp 30 21427 21444
intro 21445
+ 18 208
+ 17 19942
= 21447 21448
imp 21 21449
all 21450
+ 8 0
+ 5 6757
= 21452 21453
ind 21
+ 18 0
= 21456 1
= 18 25
= 1 11690
refl 6757
law 21460
subst 21459 6757 1 17402 21461
subst 21458 1 6757 21462 11705
add0 8
law 21464
subst 21457 8 21453 21463 21465
mp 21454 21455 21466
+ 845 6
= 21468 1
s 19
s 21404
= 21471 1
s 20
s 21402
= 21474 1
+ 17 9
+ 127 19955
= 21477 128
refl 21476
law 21479
subst 21478 9 19942 19963 21480
= 1 21477
addS 17 8
law 21483
subst 21482 21476 21473 21484 21480
subst 21475 21476 21448 21481 21485
= 21471 208
refl 21470
law 21488
subst 21487 19 20 2053 21489
subst 21472 21473 21448 21486 21490
addS 18 1
law 21492
subst 21469 21470 21448 21491 21493
intro 21494
gen 21495
mp 21451 21467 21496
gen 21497
gen 21498
mp 24 21446 21499
intro 21500
= 19942 17341
imp 14 21502
all 21503
= 6757 2
ind 14
= 1 12172
refl 2
law 21508
subst 21507 2 1 8972 21509
subst 20902 1 2 21510 17402
mp 21505 21506 21511
s 13
= 1 17344
spec 11 1 2053
spec 10 5 21515
subst 21514 17341 21513 21516 17414
= 19955 208
refl 9
law 21519
subst 21518 8 13 2053 21520
subst 19956 21513 17341 21517 21521
subst 20194 9 17341 21522 19960
intro 21523
gen 21524
mp 21504 21512 21525
gen 21526
mp 16 21501 21527
intro 21528
+ 6 208
s 19942
= 21530 21531
imp 10 21532
all 21533
+ 208 0
= 21535 17399
ind 10
+ 6 0
= 21538 1
subst 20135 1 6757 21462 20157
add0 208
law 21541
subst 21539 208 17399 21540 21542
mp 21536 21537 21543
+ 183 6
= 21545 1
s 7
s 17347
= 21548 1
s 9
s 19955
= 21551 208
refl 21550
law 21553
subst 21552 9 19942 19963 21554
= 21548 208
refl 21547
law 21557
subst 21556 7 9 2053 21558
subst 21549 21550 21531 21555 21559
addS 6 1
law 21561
subst 21546 21547 21531 21560 21562
intro 21563
gen 21564
mp 21534 21544 21565
gen 21566
mp 12 21529 21567
intro 21568
+ 0 208
= 21570 208
imp 3 21571
all 21572
+ 0 0
= 21574 0
ind 3
add0 0
law 21577
mp 21575 21576 21578
+ 0 6
= 21580 1
s 2
s 12172
= 21583 208
refl 21582
law 21585
subst 21584 2 1 2053 21586
addS 0 1
law 21588
subst 21581 21582 208 21587 21589
intro 21590
gen 21591
mp 21573 21579 21592
mp 4 21569 21593"
run_cmd CRTListMeta.Checked.install ``target ``certificate `CRTListReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ CRTListKernel.Derives .pa [] target :=
  (CRTListKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : CRTListKernel.Env) : CRTListKernel.Holds ρ target :=
  CRTListKernel.accept_sound verified ρ
theorem paConsistent : ¬ CRTListKernel.Derives .pa [] .bot := CRTListKernel.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n4) → False)) → False) → ((∀ n9 : Nat, (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 + n9) = n4) → False)) → False) → ((∀ n9 : Nat, (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → False)) → False))) → (((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n9 * n10))) → False)) → False) → False)) → False))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n8) + n12) = n9) → False)) → False) → (((∀ n12 : Nat, ((((Nat.succ n9) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n8) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n11)) → False)) → False) → False)) → False) → (∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n10) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n11) → False)) → False) → (n12 = (Nat.succ 0))))))))))))) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n5 + (n9 * n10)) = (n6 + (n9 * n11))) → False)) → False) → False)) → False))))) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n5 + (n7 * n8)) = (n6 + (n7 * n9))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n5 + (n7 * n8)) = (n6 + (n7 * n9))) → False)) → False) → False)) → False) → (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n5 + (n9 * n10)) = (n6 + (n9 * n11))) → False)) → False) → False)) → False)))))) → False)) → False))))))))))))))) → False)) → False) :=
  CRTListKernel.export_negative verified CRTListKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n4)) → (∃ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9))))))) → ((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 + n9) = n4)) → (∃ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n8) * n3))) + n9))))))) → (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + (n9 * n10))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n8) + n12) = n9)) → ((∃ n12 : Nat, (((Nat.succ n9) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n8) * n1))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n9) * n1))) + n11)))) → (∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n10)) → ((∃ n13 : Nat, ((n12 * n13) = n11)) → (n12 = (Nat.succ 0))))))))))))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → (((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (∃ n10 : Nat, (∃ n11 : Nat, ((n5 + (n9 * n10)) = (n6 + (n9 * n11))))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n5 + (n7 * n8)) = (n6 + (n7 * n9)))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, ((n5 + (n7 * n8)) = (n6 + (n7 * n9))))) → (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (∃ n10 : Nat, (∃ n11 : Nat, ((n5 + (n9 * n10)) = (n6 + (n9 * n11)))))))))))))))))))))))))) :=
  CRTListKernel.export_correct verified CRTListKernel.emptyEnv em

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
end CRTListReplay
