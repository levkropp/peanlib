-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact GcdFactorReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace GcdFactorKernel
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

end GcdFactorKernel



namespace GcdFactorKernel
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

end GcdFactorKernel



namespace GcdFactorKernel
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

end GcdFactorKernel



namespace GcdFactorKernel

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

end GcdFactorKernel



namespace GcdFactorKernel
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

end GcdFactorKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace GcdFactorKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``GcdFactorKernel.Term.var
  | "z" => some ``GcdFactorKernel.Term.zero
  | "s" => some ``GcdFactorKernel.Term.succ
  | "+" => some ``GcdFactorKernel.Term.add
  | "*" => some ``GcdFactorKernel.Term.mul
  | "bot" => some ``GcdFactorKernel.Form.bot
  | "=" => some ``GcdFactorKernel.Form.eq
  | "in" => some ``GcdFactorKernel.Form.mem
  | "imp" => some ``GcdFactorKernel.Form.imp
  | "all" => some ``GcdFactorKernel.Form.allN
  | "allS" => some ``GcdFactorKernel.Form.allS
  | "refl" => some ``GcdFactorKernel.Law.refl
  | "inj" => some ``GcdFactorKernel.Law.injective
  | "nz" => some ``GcdFactorKernel.Law.nonzero
  | "add0" => some ``GcdFactorKernel.Law.addZero
  | "addS" => some ``GcdFactorKernel.Law.addSucc
  | "mul0" => some ``GcdFactorKernel.Law.mulZero
  | "mulS" => some ``GcdFactorKernel.Law.mulSucc
  | "?" => some ``GcdFactorKernel.Proof.hole
  | "hyp" => some ``GcdFactorKernel.Proof.hyp
  | "law" => some ``GcdFactorKernel.Proof.law
  | "intro" => some ``GcdFactorKernel.Proof.intro
  | "mp" => some ``GcdFactorKernel.Proof.app
  | "dne" => some ``GcdFactorKernel.Proof.dne
  | "gen" => some ``GcdFactorKernel.Proof.genN
  | "genS" => some ``GcdFactorKernel.Proof.genS
  | "spec" => some ``GcdFactorKernel.Proof.specN
  | "specS" => some ``GcdFactorKernel.Proof.specS
  | "subst" => some ``GcdFactorKernel.Proof.subst
  | "ind" => some ``GcdFactorKernel.Proof.ind
  | "comp" => some ``GcdFactorKernel.Proof.comp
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

elab "gcd_factor_table% " table:str : term => readTable constructorName table.getString

end GcdFactorKernel.Export



namespace GcdFactorMeta.Direct
open GcdFactorKernel Lean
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
  | term (t : GcdFactorKernel.Term)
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

def termM : GcdFactorKernel.Term → M Expr
  | .var n => do aM ``GcdFactorKernel.Term.var #[← natM n]
  | .zero => cM ``GcdFactorKernel.Term.zero
  | .succ x => do aM ``GcdFactorKernel.Term.succ #[← termM x]
  | .add x y => do aM ``GcdFactorKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``GcdFactorKernel.Term.mul #[← termM x,← termM y]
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

end GcdFactorMeta.Direct

open GcdFactorKernel Lean
namespace GcdFactorMeta.Checked
open GcdFactorMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (GcdFactorKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : GcdFactorKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : GcdFactorKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end GcdFactorMeta.Checked

namespace GcdFactorMeta.Checked
open GcdFactorKernel Lean Direct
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
end GcdFactorMeta.Checked



namespace GcdFactorReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : GcdFactorKernel.Form :=
  gcd_factor_table% "v n6
z
= 0 1
bot
imp 2 3
v n5
= 5 1
imp 6 3
v n4
= 8 1
imp 9 3
s 1
s 11
v n0
+ 12 13
= 14 8
imp 15 3
all 16
imp 17 3
v n1
* 19 13
= 20 5
imp 21 3
all 22
imp 23 3
= 13 11
imp 25 3
= 13 8
imp 26 27
imp 24 28
all 29
imp 30 3
imp 18 31
imp 32 3
* 5 13
v n7
= 34 35
imp 36 3
all 37
imp 38 3
= 34 0
imp 40 3
all 41
imp 42 3
v n8
= 20 44
imp 45 3
all 46
imp 47 3
= 20 35
imp 49 3
all 50
imp 51 3
= 20 0
imp 53 3
all 54
imp 55 3
imp 52 56
imp 48 57
all 58
imp 59 3
imp 43 60
imp 61 3
imp 62 3
imp 39 63
imp 64 3
+ 5 13
= 66 11
imp 67 3
all 68
imp 69 3
v n3
= 71 1
imp 70 72
= 35 1
imp 74 72
* 11 19
s 76
= 14 77
imp 78 3
all 79
imp 80 3
v n2
* 13 77
+ 83 11
= 82 84
imp 85 3
all 86
imp 87 3
imp 88 3
imp 81 89
imp 90 3
s 82
+ 92 13
v n9
= 93 94
imp 95 3
all 96
imp 97 3
s 19
+ 99 13
* 92 71
s 101
= 100 102
imp 103 3
all 104
imp 105 3
* 13 102
+ 107 19
= 8 108
imp 109 3
all 110
imp 111 3
imp 112 3
imp 106 113
imp 114 3
v n10
* 19 116
s 117
+ 118 13
s 92
* 120 71
s 121
= 119 122
imp 123 3
all 124
imp 125 3
* 13 122
+ 127 117
= 8 128
imp 129 3
all 130
imp 131 3
imp 132 3
imp 126 133
imp 134 3
imp 115 135
imp 98 136
all 137
all 138
s 71
+ 140 13
s 35
* 142 19
s 143
= 141 144
imp 145 3
all 146
imp 147 3
* 13 144
+ 149 71
= 82 150
imp 151 3
all 152
imp 153 3
imp 154 3
imp 148 155
imp 156 3
imp 157 3
imp 139 158
imp 159 3
imp 160 3
imp 91 161
imp 162 3
imp 163 3
all 164
imp 165 3
imp 166 3
all 167
imp 168 3
* 13 19
= 170 44
imp 171 3
imp 169 172
imp 173 3
imp 174 3
all 175
imp 176 3
= 14 5
imp 178 3
all 179
imp 180 3
imp 74 3
= 34 19
imp 183 3
all 184
imp 185 3
imp 186 3
imp 182 187
imp 181 188
imp 189 3
imp 177 190
imp 191 3
imp 192 3
imp 75 193
imp 194 3
imp 195 3
imp 73 196
imp 197 3
imp 198 3
all 199
imp 200 3
imp 33 201
imp 33 3
= 82 1
imp 203 204
imp 205 3
imp 202 206
imp 207 3
imp 70 204
imp 2 204
= 93 44
imp 211 3
all 212
imp 213 3
imp 214 136
all 215
all 216
s 0
* 218 19
s 219
= 141 220
imp 221 3
all 222
imp 223 3
* 13 220
+ 225 71
= 82 226
imp 227 3
all 228
imp 229 3
imp 230 3
imp 224 231
imp 232 3
imp 233 3
imp 217 234
imp 235 3
imp 236 3
imp 91 237
imp 238 3
imp 239 3
all 240
imp 241 3
imp 242 3
all 243
imp 244 3
= 170 35
imp 246 3
imp 245 247
imp 248 3
imp 249 3
all 250
imp 251 3
imp 4 187
imp 181 253
imp 254 3
imp 252 255
imp 256 3
imp 257 3
imp 210 258
imp 259 3
imp 260 3
imp 209 261
imp 262 3
imp 263 3
all 264
imp 265 3
imp 33 266
= 19 1
imp 203 268
imp 269 3
imp 267 270
imp 271 3
imp 70 268
imp 6 268
= 93 35
imp 275 3
all 276
imp 277 3
imp 278 136
all 279
all 280
s 5
* 282 19
s 283
= 141 284
imp 285 3
all 286
imp 287 3
* 13 284
+ 289 71
= 82 290
imp 291 3
all 292
imp 293 3
imp 294 3
imp 288 295
imp 296 3
imp 297 3
imp 281 298
imp 299 3
imp 300 3
imp 91 301
imp 302 3
imp 303 3
all 304
imp 305 3
imp 306 3
all 307
imp 308 3
= 170 0
imp 310 3
imp 309 311
imp 312 3
imp 313 3
all 314
imp 315 3
imp 7 187
imp 181 317
imp 318 3
imp 316 319
imp 320 3
imp 321 3
imp 274 322
imp 323 3
imp 324 3
imp 273 325
imp 326 3
imp 327 3
all 328
imp 329 3
imp 33 330
= 13 1
imp 203 332
imp 333 3
imp 331 334
imp 335 3
+ 19 13
= 337 71
imp 338 3
all 339
imp 340 3
= 337 82
imp 342 3
all 343
imp 344 3
= 337 8
imp 346 3
all 347
imp 348 3
imp 341 345
imp 349 350
all 351
imp 352 3
imp 345 353
imp 354 3
imp 355 3
imp 341 356
imp 357 3
imp 336 358
imp 272 359
imp 208 360
imp 65 361
imp 33 362
imp 10 363
imp 7 364
imp 4 365
all 366
all 367
all 368
all 369
all 370
all 371
all 372"
noncomputable def certificate : GcdFactorKernel.Proof :=
  gcd_factor_table% "z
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
= 8 0
imp 221 196
all 222
all 223
* 17 198
* 5 198
= 225 226
imp 227 37
imp 122 228
all 229
all 230
all 231
all 228
all 233
all 234
s 51
+ 236 1
* 51 5
s 238
= 237 239
imp 240 89
all 241
imp 242 89
* 1 239
+ 244 51
= 17 245
imp 246 89
all 247
imp 248 89
imp 249 89
imp 243 250
imp 251 89
= 174 0
imp 253 89
all 254
imp 255 89
* 173 117
s 257
= 7 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 5
= 132 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
v n5
* 5 272
s 273
+ 274 1
s 173
* 276 117
s 277
= 275 278
imp 279 89
all 280
imp 281 89
* 1 278
+ 283 273
= 132 284
imp 285 89
all 286
imp 287 89
imp 288 89
imp 282 289
imp 290 89
imp 271 291
imp 256 292
all 293
all 294
imp 252 89
imp 295 296
imp 297 89
imp 298 89
imp 252 299
imp 300 89
imp 301 89
all 302
imp 303 89
imp 304 89
all 305
imp 306 89
all 307
+ 51 1
= 309 6
imp 310 89
all 311
imp 312 89
all 313
= 309 17
imp 315 89
all 316
imp 317 89
= 309 5
imp 319 89
all 320
imp 321 89
= 309 69
imp 323 89
all 324
imp 325 89
imp 322 326
imp 318 327
all 328
all 329
* 117 1
= 331 17
imp 332 89
all 333
imp 334 89
= 331 69
imp 336 89
all 337
imp 338 89
imp 335 339
all 340
all 341
all 342
imp 178 113
all 344
all 345
= 25 69
imp 347 89
all 348
imp 349 89
imp 322 350
all 351
all 352
= 8 117
imp 354 89
all 355
imp 356 89
= 59 17
imp 358 89
all 359
imp 360 89
imp 357 361
imp 322 362
all 363
imp 126 89
imp 364 365
imp 366 89
imp 367 89
imp 322 368
imp 369 89
imp 370 89
all 371
imp 372 89
all 373
all 374
s 117
= 7 376
imp 377 89
all 378
imp 379 89
* 376 1
+ 381 5
= 382 17
imp 383 89
all 384
imp 385 89
imp 386 89
imp 380 387
imp 388 89
imp 389 89
all 390
imp 391 89
all 392
all 393
* 258 1
+ 395 5
= 396 132
imp 397 89
all 398
imp 399 89
imp 400 89
imp 262 401
imp 402 89
imp 403 271
all 404
all 405
all 406
all 407
imp 271 89
all 409
imp 410 89
all 411
all 412
all 413
imp 322 202
all 415
* 5 5
* 5 417
s 418
= 58 419
imp 420 89
all 421
imp 422 89
imp 322 423
all 424
* 117 17
* 426 59
* 153 70
= 427 428
all 429
all 430
all 431
all 432
= 309 132
imp 434 89
all 435
imp 436 89
= 8 132
imp 438 89
all 439
imp 440 89
= 59 272
imp 442 89
all 443
imp 444 89
imp 441 445
imp 322 446
all 447
= 25 117
imp 449 89
all 450
imp 451 89
= 7 17
imp 453 89
all 454
imp 455 89
* 173 272
s 457
* 458 5
* 376 272
s 460
* 461 1
s 462
= 459 463
imp 464 89
all 465
imp 466 89
imp 467 89
all 468
imp 469 89
imp 456 470
imp 452 471
imp 448 472
imp 437 473
all 474
all 475
all 476
all 477
s 70
* 5 479
+ 480 1
* 17 481
s 482
s 69
* 484 479
= 483 485
all 486
all 487
all 488
= 59 117
imp 490 89
all 491
imp 492 89
imp 209 493
imp 322 494
all 495
= 7 117
imp 497 89
all 498
imp 499 89
* 6 132
s 501
* 502 1
* 376 132
s 504
* 505 17
s 506
= 503 507
imp 508 89
all 509
imp 510 89
imp 500 511
all 512
imp 513 89
all 514
imp 515 89
imp 496 516
imp 318 517
all 518
all 519
s 381
+ 426 5
* 521 522
+ 17 523
* 1 522
+ 525 17
* 526 376
+ 527 5
= 524 528
all 529
all 530
all 531
all 532
= 174 505
imp 534 89
all 535
imp 536 89
* 1 505
+ 538 17
= 272 539
imp 540 89
all 541
imp 542 89
imp 543 89
imp 537 544
imp 545 89
* 505 1
= 547 5
imp 548 89
all 549
imp 550 89
+ 272 5
= 552 539
imp 553 89
all 554
imp 555 89
imp 556 89
imp 537 557
imp 558 89
imp 551 559
imp 546 560
all 561
all 562
all 563
all 564
all 565
= 309 117
imp 567 89
all 568
imp 569 89
= 59 132
imp 571 89
all 572
imp 573 89
imp 357 574
imp 322 575
all 576
= 5 539
imp 578 89
all 579
imp 580 89
imp 581 89
imp 537 582
imp 583 89
= 174 272
imp 585 89
all 586
imp 587 89
v n6
* 173 589
s 590
= 7 591
imp 592 89
all 593
imp 594 89
v n7
* 1 591
+ 597 5
= 596 598
imp 599 89
all 600
imp 601 89
imp 602 89
imp 595 603
imp 604 89
= 117 598
imp 606 89
all 607
imp 608 89
imp 609 89
imp 595 610
imp 611 89
imp 605 612
imp 588 613
all 614
all 615
imp 616 89
imp 584 617
imp 618 89
imp 619 89
all 620
imp 621 89
imp 357 622
imp 577 623
imp 570 624
all 625
all 626
all 627
all 628
imp 271 441
all 630
all 631
all 632
all 633
imp 205 456
all 635
all 636
s 132
+ 638 1
s 272
= 639 640
imp 641 89
all 642
imp 643 89
* 638 5
+ 645 117
= 646 272
* 638 1
+ 648 17
= 649 272
imp 650 209
imp 647 651
imp 644 652
all 653
all 654
all 655
all 656
all 657
all 658
= 174 376
imp 660 89
all 661
imp 662 89
+ 381 17
= 664 132
imp 665 89
all 666
imp 667 89
imp 668 89
imp 663 669
imp 670 89
= 382 132
imp 672 89
all 673
imp 674 89
imp 675 89
imp 380 676
imp 677 89
imp 678 109
imp 671 679
all 680
all 681
all 682
all 683
imp 271 403
all 685
all 686
all 687
all 688
= 7 505
imp 690 89
all 691
imp 692 89
+ 538 5
= 272 694
imp 695 89
all 696
imp 697 89
imp 698 89
imp 693 699
imp 700 89
imp 701 109
imp 546 702
all 703
all 704
all 705
all 706
all 707
= 133 5
imp 709 89
all 710
imp 711 89
* 173 132
s 713
= 7 714
imp 715 89
all 716
imp 717 89
* 1 714
+ 719 5
= 117 720
imp 721 89
all 722
imp 723 89
imp 724 89
imp 718 725
imp 726 89
imp 605 727
imp 588 728
all 729
all 730
imp 731 89
all 732
imp 733 89
imp 712 734
imp 364 735
imp 322 736
all 737
all 738
all 739
all 740
+ 376 1
s 645
= 742 743
imp 744 89
all 745
imp 746 89
* 1 743
+ 748 117
= 17 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 747 754
imp 755 89
= 174 589
imp 757 89
all 758
imp 759 89
* 173 596
s 761
= 7 762
imp 763 89
all 764
imp 765 89
v n8
* 1 762
+ 768 5
= 767 769
imp 770 89
all 771
imp 772 89
imp 773 89
imp 766 774
imp 775 89
imp 776 271
imp 760 777
all 778
all 779
imp 780 89
imp 756 781
imp 782 89
imp 783 89
all 784
imp 785 89
imp 786 89
all 787
imp 788 89
all 789
all 790
all 791
all 792
* 173 767
s 794
= 7 795
imp 796 89
all 797
imp 798 89
v n9
* 1 795
+ 801 5
= 800 802
imp 803 89
all 804
imp 805 89
imp 806 89
imp 799 807
imp 808 89
imp 809 605
imp 588 810
all 811
all 812
= 174 117
imp 814 89
all 815
imp 816 89
= 272 720
imp 818 89
all 819
imp 820 89
imp 821 89
imp 718 822
imp 823 89
imp 824 605
imp 817 825
imp 813 826
all 827
all 828
all 829
all 830
all 831
all 832
all 833
* 5 596
s 835
+ 836 1
= 837 278
imp 838 89
all 839
imp 840 89
+ 283 835
= 132 842
imp 843 89
all 844
imp 845 89
imp 846 89
imp 841 847
imp 848 89
imp 271 849
imp 760 850
all 851
all 852
imp 756 89
imp 853 854
imp 855 89
imp 856 89
imp 252 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 862 89
all 863
imp 864 89
s 589
= 174 866
imp 867 89
all 868
imp 869 89
imp 870 850
all 871
all 872
* 117 272
s 874
+ 875 1
s 638
* 877 5
s 878
= 876 879
imp 880 89
all 881
imp 882 89
* 1 879
+ 884 874
= 17 885
imp 886 89
all 887
imp 888 89
imp 889 89
imp 883 890
imp 891 89
imp 892 89
imp 873 893
imp 894 89
imp 895 89
imp 252 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 865 904
all 905
all 906
all 907
imp 865 89
all 909
imp 910 89
all 911
all 912
= 70 5
imp 914 89
all 915
imp 916 89
= 331 5
imp 918 89
all 919
imp 920 89
imp 917 921
imp 335 922
all 923
all 924
all 925
* 5 589
s 927
+ 928 1
= 929 278
imp 930 89
all 931
imp 932 89
+ 283 927
= 132 934
imp 935 89
all 936
imp 937 89
imp 938 89
imp 933 939
imp 940 89
imp 271 941
imp 256 942
all 943
all 944
= 742 239
imp 946 89
all 947
imp 948 89
+ 244 117
= 17 950
imp 951 89
all 952
imp 953 89
imp 954 89
imp 949 955
imp 956 89
imp 957 89
imp 945 958
imp 959 89
imp 960 89
imp 252 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
= 1 51
imp 969 970
all 971
all 972
= 742 879
imp 974 89
all 975
imp 976 89
+ 884 117
= 17 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 977 983
imp 984 89
imp 985 89
imp 873 986
imp 987 89
imp 988 89
imp 252 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 994 89
all 995
imp 996 89
= 174 596
imp 998 89
all 999
imp 1000 89
* 5 767
s 1002
+ 1003 1
= 1004 278
imp 1005 89
all 1006
imp 1007 89
+ 283 1002
= 132 1009
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
imp 1008 1014
imp 1015 89
imp 271 1016
imp 1001 1017
all 1018
all 1019
* 640 5
s 1021
= 742 1022
imp 1023 89
all 1024
imp 1025 89
* 1 1022
+ 1027 117
= 17 1028
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 1026 1033
imp 1034 89
imp 1035 89
imp 1020 1036
imp 1037 89
imp 1038 89
imp 252 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
* 1 117
= 5 1048
imp 1049 89
imp 1047 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 997 1055
all 1056
all 1057
all 1058
= 639 1022
imp 1060 89
all 1061
imp 1062 89
+ 1027 132
= 17 1064
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
imp 1063 1069
imp 1070 89
imp 1071 89
imp 1020 1072
imp 1073 89
imp 1074 89
imp 252 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
imp 1047 109
imp 1083 1084
all 1085
all 1086
all 1087
all 1088
* 5 800
s 1090
+ 1091 1
= 1092 278
imp 1093 89
all 1094
imp 1095 89
+ 283 1090
= 132 1097
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
imp 1096 1102
imp 1103 89
imp 271 1104
imp 760 1105
all 1106
all 1107
imp 1108 854
imp 1109 89
imp 1110 89
imp 252 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
+ 767 589
= 174 1120
imp 1121 89
all 1122
imp 1123 89
imp 1124 1105
all 1125
all 1126
* 272 117
s 1128
+ 1129 1
+ 589 132
s 1131
* 1132 5
s 1133
= 1130 1134
imp 1135 89
all 1136
imp 1137 89
* 1 1134
+ 1139 1128
= 17 1140
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
imp 1138 1145
imp 1146 89
imp 1147 89
imp 1127 1148
imp 1149 89
imp 1150 89
imp 252 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1119 1159
all 1160
all 1161
imp 865 1162
all 1163
all 1164
all 1165
= 174 767
imp 1167 89
all 1168
imp 1169 89
imp 1170 1105
all 1171
all 1172
* 866 5
s 1174
= 639 1175
imp 1176 89
all 1177
imp 1178 89
* 1 1175
+ 1180 132
= 17 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1179 1186
imp 1187 89
imp 1188 89
imp 1173 1189
imp 1190 89
imp 1191 89
imp 252 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
imp 1001 1105
all 1201
all 1202
imp 1203 1036
imp 1204 89
imp 1205 89
imp 252 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 917
imp 1200 1215
imp 137 1216
all 1217
all 1218
all 1219
all 1220
all 1221
= 17 0
imp 1223 89
* 426 1
= 1225 153
imp 1226 89
all 1227
imp 1228 89
imp 1229 917
imp 1224 1230
all 1231
all 1232
all 1233
= 237 272
imp 1235 89
all 1236
imp 1237 89
v n10
* 5 1239
s 1240
+ 1241 1
= 1242 278
imp 1243 89
all 1244
imp 1245 89
+ 283 1240
= 132 1247
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
imp 1246 1252
imp 1253 89
imp 271 1254
imp 1001 1255
all 1256
all 1257
imp 1258 1036
imp 1259 89
imp 1260 89
imp 252 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
= 64 117
imp 1269 1270
all 1271
* 272 1
= 1273 5
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
= 174 800
imp 1279 89
all 1280
imp 1281 89
imp 1282 1255
all 1283
all 1284
s 596
* 1286 5
s 1287
= 742 1288
imp 1289 89
all 1290
imp 1291 89
* 1 1288
+ 1293 117
= 17 1294
imp 1295 89
all 1296
imp 1297 89
imp 1298 89
imp 1292 1299
imp 1300 89
imp 1301 89
imp 1285 1302
imp 1303 89
imp 1304 89
imp 252 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
imp 1313 574
all 1314
= 133 17
imp 1316 89
all 1317
imp 1318 89
imp 1315 1319
imp 1319 1315
imp 1321 89
imp 1320 1322
imp 1323 89
imp 1278 1324
imp 1272 1325
imp 1224 1326
imp 1238 1327
all 1328
all 1329
all 1330
all 1331
all 1332
+ 272 1
= 1334 51
imp 1335 89
all 1336
imp 1337 89
imp 1338 1223
= 117 0
imp 1340 1223
imp 1170 1255
all 1342
all 1343
= 742 1175
imp 1345 89
all 1346
imp 1347 89
+ 1180 117
= 17 1349
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1348 1354
imp 1355 89
imp 1356 89
imp 1344 1357
imp 1358 89
imp 1359 89
imp 252 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
* 1 17
= 1369 132
imp 1370 89
imp 1368 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
imp 1340 89
= 1273 17
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
imp 1377 1382
imp 1238 1383
imp 1384 89
imp 1376 1385
imp 1386 89
imp 1387 89
imp 1341 1388
imp 1389 89
imp 1390 89
imp 1339 1391
imp 1392 89
imp 1214 1270
imp 1393 1394
all 1395
all 1396
all 1397
all 1398
all 1399
= 133 51
imp 1401 89
all 1402
imp 1403 89
= 5 0
imp 1404 1405
imp 1223 1405
imp 1270 89
imp 1214 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
= 237 132
imp 1414 89
all 1415
imp 1416 89
* 132 1
= 1418 5
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1224 1423
imp 1417 1424
imp 1425 89
imp 1413 1426
imp 1427 89
imp 1428 89
imp 1407 1429
imp 1430 89
imp 1431 89
imp 1406 1432
imp 1433 89
all 1394
imp 1434 1435
all 1436
all 1437
all 1438
all 1439
imp 1434 1425
all 1441
all 1442
all 1443
all 1444
= 639 117
imp 1446 89
all 1447
imp 1448 89
s 151
+ 1450 1
= 1451 153
imp 1452 89
all 1453
imp 1454 89
imp 113 1455
imp 318 1456
imp 1449 1457
all 1458
all 1459
all 1460
all 1461
imp 1434 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
all 1468
all 1469
= 237 117
imp 1471 89
all 1472
imp 1473 89
imp 1047 361
all 1475
imp 1338 1405
imp 1269 1408
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1224 1278
imp 1238 1483
imp 1484 89
imp 1482 1485
imp 1486 89
imp 1487 89
imp 1407 1488
imp 1489 89
imp 1490 89
imp 1477 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 1496 126
all 1497
imp 1476 1498
imp 1498 1476
imp 1500 89
imp 1499 1501
imp 1502 89
imp 197 1503
imp 1474 1504
all 1505
all 1506
all 1507
imp 970 89
= 1 117
imp 1509 1510
imp 574 1511
all 1512
imp 1513 89
imp 1474 1514
imp 1515 89
imp 1404 1223
= 132 0
imp 1518 1223
imp 1173 1357
imp 1520 89
imp 1521 89
imp 252 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
= 64 272
imp 1531 89
imp 1530 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1518 89
imp 1538 1423
imp 1417 1539
imp 1540 89
imp 1537 1541
imp 1542 89
imp 1543 89
imp 1519 1544
imp 1545 89
imp 1546 89
imp 1517 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
imp 1516 1552
imp 1516 89
imp 1554 1405
imp 1555 89
imp 1553 1556
imp 1557 89
imp 865 574
imp 1558 1559
all 1560
all 1561
all 1562
all 1563
imp 1405 89
= 59 589
imp 1566 89
all 1567
imp 1568 89
= 1 272
imp 1509 1570
imp 1569 1571
all 1572
imp 1573 89
imp 1238 1574
imp 1575 89
+ 589 1
= 1577 51
imp 1578 89
all 1579
imp 1580 89
imp 1581 1223
v n11
* 5 1583
s 1584
+ 1585 1
= 1586 278
imp 1587 89
all 1588
imp 1589 89
+ 283 1584
= 132 1591
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
imp 1590 1596
imp 1597 89
imp 271 1598
imp 1170 1599
all 1600
all 1601
imp 1602 1357
imp 1603 89
imp 1604 89
imp 252 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1613 1532
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
= 237 589
imp 1619 89
all 1620
imp 1621 89
* 589 1
= 1623 5
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
imp 1538 1628
imp 1622 1629
imp 1630 89
imp 1618 1631
imp 1632 89
imp 1633 89
imp 1519 1634
imp 1635 89
imp 1636 89
imp 1582 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1576 1642
imp 1576 89
imp 1644 1405
imp 1645 89
imp 1643 1646
imp 1647 89
imp 1581 1405
imp 1340 1405
imp 1001 1599
all 1651
all 1652
imp 1653 1036
imp 1654 89
imp 1655 89
imp 252 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
= 64 132
imp 1665 89
imp 1664 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1377 1628
imp 1622 1672
imp 1673 89
imp 1671 1674
imp 1675 89
imp 1676 89
imp 1650 1677
imp 1678 89
imp 1679 89
imp 1649 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1576 1685
imp 1644 196
imp 1687 89
imp 1686 1688
imp 1689 89
imp 1690 113
imp 1648 1691
all 1692
all 1693
imp 197 1694
imp 1565 1695
imp 917 1696
all 1697
all 1698
all 1699
= 237 17
imp 1701 89
all 1702
imp 1703 89
= 1 17
imp 1509 1705
imp 493 1706
all 1707
imp 1708 89
imp 1704 1709
imp 1710 89
= 118 51
imp 1712 89
all 1713
imp 1714 89
imp 1715 1405
imp 1047 1666
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 921 89
imp 1377 1722
imp 1474 1723
imp 1724 89
imp 1721 1725
imp 1726 89
imp 1727 89
imp 1650 1728
imp 1729 89
imp 1730 89
imp 1716 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
imp 1711 1736
imp 1711 89
imp 1738 196
imp 1739 89
imp 1737 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
all 1745
all 1746
imp 1214 574
all 1748
imp 1434 1749
all 1750
all 1751
all 1752
all 1753
= 0 0
imp 1755 1405
= 64 0
imp 1757 89
imp 1047 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
imp 1755 89
imp 1764 1722
imp 1474 1765
imp 1766 89
imp 1763 1767
imp 1768 89
imp 1769 89
imp 1756 1770
imp 1771 89
imp 1772 89
imp 1716 1773
imp 1774 89
imp 1775 1405
all 1776
all 1777
all 1778
imp 1434 1406
all 1780
all 1781
all 1782
all 1783
imp 1581 1340
imp 1518 1340
imp 1282 1599
all 1787
all 1788
imp 1789 1302
imp 1790 89
imp 1791 89
imp 252 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
= 1048 272
imp 1801 89
imp 1800 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
= 1623 117
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
imp 1538 1812
imp 1622 1813
imp 1814 89
imp 1807 1815
imp 1816 89
imp 1817 89
imp 1786 1818
imp 1819 89
imp 1820 89
imp 1785 1821
imp 1822 89
imp 1518 1405
imp 1664 1532
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
imp 1829 1631
imp 1830 89
imp 1831 89
imp 1824 1832
imp 1833 89
imp 1834 89
imp 1649 1835
imp 1836 89
= 117 5
imp 1837 1838
imp 1823 1839
all 1840
all 1841
all 1842
all 1843
all 1844
all 1845
imp 1368 1666
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1377 1278
imp 1238 1852
imp 1853 89
imp 1851 1854
imp 1855 89
imp 1856 89
imp 1341 1857
imp 1858 89
imp 1859 89
imp 1339 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1269 1666
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 1870 1854
imp 1871 89
imp 1872 89
imp 1650 1873
imp 1874 89
imp 1875 89
imp 1477 1876
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
imp 1881 109
imp 1865 1882
all 1883
all 1884
all 1885
all 1886
= 1 132
imp 1509 1888
imp 445 1889
all 1890
imp 1891 89
imp 1417 1892
imp 1893 89
imp 1894 1496
imp 1894 89
imp 1896 196
imp 1897 89
imp 1895 1898
imp 1899 89
imp 1900 126
all 1901
imp 1476 1902
imp 1902 1476
imp 1904 89
imp 1903 1905
imp 1906 89
imp 197 1907
imp 1516 1908
all 1909
all 1910
all 1911
imp 357 209
imp 441 1913
all 1914
imp 1915 89
imp 209 1916
imp 1917 89
hyp
imp 1338 1340
= 596 0
imp 1921 1340
= 64 767
imp 1923 89
imp 1313 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1921 89
imp 1930 1278
imp 1238 1931
imp 1932 89
imp 1929 1933
imp 1934 89
imp 1935 89
imp 1922 1936
imp 1937 89
imp 1938 89
imp 1920 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1894 1944
imp 1896 1223
imp 1946 89
imp 1945 1947
imp 1948 89
= 272 0
imp 1950 1405
= 64 589
imp 1952 89
imp 1269 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1950 89
imp 1959 1278
imp 1238 1960
imp 1961 89
imp 1958 1962
imp 1963 89
imp 1964 89
imp 1951 1965
imp 1966 89
imp 1967 89
imp 1477 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
imp 1894 1973
imp 1974 1898
imp 1975 89
= 589 0
imp 1977 1223
= 64 596
imp 1979 89
imp 1613 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
imp 1977 89
imp 1986 1628
imp 1622 1987
imp 1988 89
imp 1985 1989
imp 1990 89
imp 1991 89
imp 1978 1992
imp 1993 89
imp 1994 89
imp 1582 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
imp 1576 2000
imp 2001 1646
imp 2002 89
= 767 0
imp 2004 1405
= 64 800
imp 2006 89
imp 1664 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 2004 89
imp 2013 1628
imp 1622 2014
imp 2015 89
imp 2012 2016
imp 2017 89
imp 2018 89
imp 2005 2019
imp 2020 89
imp 2021 89
imp 1649 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 1576 2027
imp 2028 1688
imp 2029 89
imp 2030 113
imp 2003 2031
= 59 596
imp 2033 89
all 2034
imp 2035 89
= 1 589
imp 1509 2037
imp 2036 2038
all 2039
imp 2040 89
imp 1622 2041
imp 2042 89
+ 596 1
= 2044 51
imp 2045 89
all 2046
imp 2047 89
imp 2048 1223
imp 1921 1223
v n12
* 5 2051
s 2052
+ 2053 1
= 2054 278
imp 2055 89
all 2056
imp 2057 89
+ 283 2052
= 132 2059
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
imp 2058 2064
imp 2065 89
imp 271 2066
imp 1170 2067
all 2068
all 2069
imp 2070 1357
imp 2071 89
imp 2072 89
imp 252 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 1924
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
= 237 596
imp 2087 89
all 2088
imp 2089 89
* 596 1
= 2091 5
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
imp 1930 2096
imp 2090 2097
imp 2098 89
imp 2086 2099
imp 2100 89
imp 2101 89
imp 2050 2102
imp 2103 89
imp 2104 89
imp 2049 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2043 2110
imp 2043 89
imp 2112 1405
imp 2113 89
imp 2111 2114
imp 2115 89
imp 2048 1405
= 800 0
imp 2118 1405
imp 1001 2067
all 2120
all 2121
imp 2122 1036
imp 2123 89
imp 2124 89
imp 252 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
= 64 1239
imp 2134 89
imp 2133 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2118 89
imp 2141 2096
imp 2090 2142
imp 2143 89
imp 2140 2144
imp 2145 89
imp 2146 89
imp 2119 2147
imp 2148 89
imp 2149 89
imp 2117 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 2043 2155
imp 2112 196
imp 2157 89
imp 2156 2158
imp 2159 89
imp 2160 113
imp 2116 2161
all 2162
= 1273 596
imp 2164 89
all 2165
imp 2166 89
= 59 767
imp 2168 89
all 2169
imp 2170 89
= 1 596
imp 1509 2172
imp 2171 2173
all 2174
imp 2175 89
imp 2090 2176
imp 2177 89
+ 767 1
= 2179 51
imp 2180 89
all 2181
imp 2182 89
imp 2183 1223
imp 2004 1223
v n13
* 5 2186
s 2187
+ 2188 1
= 2189 278
imp 2190 89
all 2191
imp 2192 89
+ 283 2187
= 132 2194
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
imp 2193 2199
imp 2200 89
imp 271 2201
imp 1170 2202
all 2203
all 2204
imp 2205 1357
imp 2206 89
imp 2207 89
imp 252 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 2007
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
= 237 767
imp 2222 89
all 2223
imp 2224 89
* 767 1
= 2226 5
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
imp 2013 2231
imp 2225 2232
imp 2233 89
imp 2221 2234
imp 2235 89
imp 2236 89
imp 2185 2237
imp 2238 89
imp 2239 89
imp 2184 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 2178 2245
imp 2178 89
imp 2247 1405
imp 2248 89
imp 2246 2249
imp 2250 89
imp 2183 1405
imp 1001 2202
all 2253
all 2254
imp 2255 1036
imp 2256 89
imp 2257 89
imp 252 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 2266 1666
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 1377 2231
imp 2225 2272
imp 2273 89
imp 2271 2274
imp 2275 89
imp 2276 89
imp 1650 2277
imp 2278 89
imp 2279 89
imp 2252 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2178 2285
imp 2247 196
imp 2287 89
imp 2286 2288
imp 2289 89
imp 2290 113
imp 2251 2291
all 2292
all 2293
imp 197 2294
imp 1959 2295
imp 1627 2296
= 59 800
imp 2298 89
all 2299
imp 2300 89
= 1 767
imp 1509 2302
imp 2301 2303
all 2304
imp 2305 89
imp 2225 2306
imp 2307 89
+ 800 1
= 2309 51
imp 2310 89
all 2311
imp 2312 89
imp 2313 1223
v n14
* 5 2315
s 2316
+ 2317 1
= 2318 278
imp 2319 89
all 2320
imp 2321 89
+ 283 2316
= 132 2323
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
imp 2322 2328
imp 2329 89
imp 271 2330
imp 1170 2331
all 2332
all 2333
imp 2334 1357
imp 2335 89
imp 2336 89
imp 252 2337
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2345 1532
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
= 237 800
imp 2351 89
all 2352
imp 2353 89
* 800 1
= 2355 5
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
imp 1538 2360
imp 2354 2361
imp 2362 89
imp 2350 2363
imp 2364 89
imp 2365 89
imp 1519 2366
imp 2367 89
imp 2368 89
imp 2314 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 2308 2374
imp 2308 89
imp 2376 1405
imp 2377 89
imp 2375 2378
imp 2379 89
imp 2313 1405
imp 1001 2331
all 2382
all 2383
imp 2384 1036
imp 2385 89
imp 2386 89
imp 252 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 1666
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 1377 2360
imp 2354 2401
imp 2402 89
imp 2400 2403
imp 2404 89
imp 2405 89
imp 1650 2406
imp 2407 89
imp 2408 89
imp 2381 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2308 2414
imp 2376 196
imp 2416 89
imp 2415 2417
imp 2418 89
imp 2419 113
imp 2380 2420
all 2421
all 2422
imp 197 2423
imp 1565 2424
imp 917 2425
all 2426
spec 1699 117 1919
spec 2427 132 2428
spec 2297 589 2429
= 1273 589
imp 2431 89
all 2432
imp 2433 89
imp 2036 1569
imp 2171 2435
all 2436
imp 2437 89
imp 2434 2438
imp 2439 89
imp 2440 89
imp 2167 2441
mp 2167 1919 1919
intro 2443
intro 2444
mp 2442 1919 2445
intro 2446
dne 2447
mp 2167 2430 2448
mp 1538 2449 1919
mp 1986 2450 1919
spec 2163 1 2451
spec 2032 17 2452
mp 1976 2453 1919
mp 1949 2454 1919
mp 357 1919 2455
imp 1368 1980
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 1986 1278
imp 1238 2462
imp 2463 89
imp 2461 2464
imp 2465 89
imp 2466 89
imp 1978 2467
imp 2468 89
imp 2469 89
imp 1339 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 1894 2475
imp 1896 1405
imp 2477 89
imp 2476 2478
imp 2479 89
imp 1921 1405
imp 1664 1924
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 1930 1628
imp 1622 2487
imp 2488 89
imp 2486 2489
imp 2490 89
imp 2491 89
imp 2481 2492
imp 2493 89
imp 2494 89
imp 1649 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 1576 2500
imp 2501 1688
imp 2502 89
imp 2503 113
imp 2003 2504
imp 2133 2007
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2013 2096
imp 2090 2511
imp 2512 89
imp 2510 2513
imp 2514 89
imp 2515 89
imp 2005 2516
imp 2517 89
imp 2518 89
imp 2117 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 2043 2524
imp 2525 2158
imp 2526 89
imp 2527 113
imp 2116 2528
all 2529
spec 2297 272 2429
mp 2440 1919 1919
intro 2532
intro 2533
mp 2442 1919 2534
intro 2535
dne 2536
mp 2434 1919 1919
intro 2538
intro 2539
mp 2439 2537 2540
intro 2541
dne 2542
mp 2434 2531 2543
mp 1538 2544 1919
mp 1959 2545 1919
spec 2530 1 2546
spec 2505 5 2547
mp 1976 2548 1919
mp 2480 2549 1919
mp 209 1919 2550
imp 2133 1924
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 2556 2099
imp 2557 89
imp 2558 89
imp 2481 2559
imp 2560 89
imp 2561 89
imp 2117 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 2043 2567
imp 2568 2158
imp 2569 89
imp 2570 113
imp 760 1255
all 2572
all 2573
imp 2574 854
imp 2575 89
imp 2576 89
imp 252 2577
imp 2578 89
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2585 2036
all 2586
all 2571
imp 2587 2588
imp 2588 2587
imp 2590 89
imp 2589 2591
imp 1664 361
all 2593
imp 2266 1408
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 1224 2231
imp 2225 2600
imp 2601 89
imp 2599 2602
imp 2603 89
imp 2604 89
imp 1407 2605
imp 2606 89
imp 2607 89
imp 2252 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 2178 2613
imp 2614 2288
imp 2615 89
imp 2616 126
all 2617
imp 2594 2618
imp 2618 2594
imp 2620 89
imp 2619 2621
imp 2622 89
imp 197 2623
imp 2043 2624
imp 2133 361
all 2626
imp 2395 1408
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 1224 2360
imp 2354 2633
imp 2634 89
imp 2632 2635
imp 2636 89
imp 2637 89
imp 1407 2638
imp 2639 89
imp 2640 89
imp 2381 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2308 2646
imp 2647 2417
imp 2648 89
imp 2649 126
all 2650
imp 2627 2651
imp 2651 2627
imp 2653 89
imp 2652 2654
imp 2655 89
imp 197 2656
imp 2178 2657
all 2658
spec 1911 132 1919
spec 2659 1 2660
spec 2625 272 2661
mp 1576 2662 1919
mp 1959 2663 1919
mp 2589 1919 1919
intro 2665
intro 2666
mp 2592 2664 2667
intro 2668
dne 2669
= 59 1239
imp 2671 89
all 2672
imp 2673 89
imp 2301 2171
imp 2674 2675
= 2091 767
imp 2677 89
all 2678
imp 2679 89
all 2676
imp 2681 89
imp 2680 2682
= 2091 800
imp 2684 89
all 2685
imp 2686 89
imp 2683 89
imp 2688 89
imp 2687 2689
mp 2688 1919 1919
intro 2691
intro 2692
mp 2690 1919 2693
intro 2694
dne 2695
mp 2681 1919 1919
intro 2697
intro 2698
mp 2683 2696 2699
intro 2700
dne 2701
spec 2676 1 2702
= 174 1239
imp 2704 89
all 2705
imp 2706 89
imp 2707 1599
all 2708
all 2709
s 767
* 2711 5
s 2712
= 742 2713
imp 2714 89
all 2715
imp 2716 89
* 1 2713
+ 2718 117
= 17 2719
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
imp 2717 2724
imp 2725 89
imp 2726 89
imp 2710 2727
imp 2728 89
imp 2729 89
imp 252 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
all 2739
imp 760 2067
all 2741
all 2742
imp 2743 854
imp 2744 89
imp 2745 89
imp 252 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
spec 912 272 1919
spec 2757 132 2758
= 70 1239
imp 2760 89
all 2761
imp 2762 89
= 1418 17
imp 2764 89
all 2765
imp 2766 89
imp 917 1422
imp 2767 2768
all 2769
spec 925 5 1919
spec 2770 1 2771
spec 923 800 2772
imp 1653 1072
imp 2774 89
imp 2775 89
imp 252 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
= 118 589
imp 2785 89
all 2786
imp 2787 89
= 133 596
imp 2789 89
all 2790
imp 2791 89
+ 640 1
= 2793 1175
imp 2794 89
all 2795
imp 2796 89
+ 1180 272
= 17 2798
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
imp 2797 2803
imp 2804 89
imp 2805 89
imp 2070 2806
imp 2807 89
imp 2808 89
imp 252 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
= 174 1583
imp 2818 89
all 2819
imp 2820 89
imp 2821 2067
all 2822
all 2823
s 800
* 2825 5
s 2826
= 742 2827
imp 2828 89
all 2829
imp 2830 89
* 1 2827
+ 2832 117
= 17 2833
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
imp 2831 2838
imp 2839 89
imp 2840 89
imp 2824 2841
imp 2842 89
imp 2843 89
imp 252 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2852 921
imp 2817 2853
imp 2792 2854
= 1334 767
imp 2856 89
all 2857
imp 2858 89
imp 1282 2202
all 2860
all 2861
= 639 1288
imp 2863 89
all 2864
imp 2865 89
+ 1293 132
= 17 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
imp 2866 2872
imp 2873 89
imp 2874 89
imp 2862 2875
imp 2876 89
imp 2877 89
imp 252 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
= 174 2051
imp 2887 89
all 2888
imp 2889 89
imp 2890 2202
all 2891
all 2892
s 1239
* 2894 5
s 2895
= 742 2896
imp 2897 89
all 2898
imp 2899 89
* 1 2896
+ 2901 117
= 17 2902
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
imp 2900 2907
imp 2908 89
imp 2909 89
imp 2893 2910
imp 2911 89
imp 2912 89
imp 252 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 917
imp 2886 2922
imp 2859 2923
all 2924
= 1577 117
imp 2926 89
all 2927
imp 2928 89
imp 2707 2331
all 2930
all 2931
= 639 2713
imp 2933 89
all 2934
imp 2935 89
+ 2718 132
= 17 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 2936 2942
imp 2943 89
imp 2944 89
imp 2932 2945
imp 2946 89
imp 2947 89
imp 252 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2395 917
imp 2956 2957
imp 2929 2958
all 2959
all 2960
v n15
* 5 2962
s 2963
+ 2964 1
= 2965 278
imp 2966 89
all 2967
imp 2968 89
+ 283 2963
= 132 2970
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
imp 2969 2975
imp 2976 89
imp 271 2977
imp 1170 2978
all 2979
all 2980
imp 2981 1189
imp 2982 89
imp 2983 89
imp 252 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 1001 2978
all 2993
all 2994
imp 2995 1036
imp 2996 89
imp 2997 89
imp 252 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 3006 917
imp 2992 3007
imp 137 3008
all 3009
all 3010
all 3011
spec 1221 589 1919
spec 3012 17 3013
spec 2961 272 3014
spec 2925 5 3015
spec 2855 1 3016
mp 2788 3017 1919
mp 2784 3018 1919
mp 2738 3019 1919
mp 917 2773 3020
imp 2183 1977
= 1239 0
imp 3023 1977
= 64 1583
imp 3025 89
imp 2921 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 3023 89
imp 3032 2231
imp 2225 3033
imp 3034 89
imp 3031 3035
imp 3036 89
imp 3037 89
imp 3024 3038
imp 3039 89
imp 3040 89
imp 3022 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 2178 3046
imp 2247 1950
imp 3048 89
imp 3047 3049
imp 3050 89
imp 2313 1921
= 1583 0
imp 3053 1921
= 174 2186
imp 3055 89
all 3056
imp 3057 89
imp 3058 2331
all 3059
all 3060
s 1583
* 3062 5
s 3063
= 742 3064
imp 3065 89
all 3066
imp 3067 89
* 1 3064
+ 3069 117
= 17 3070
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
imp 3068 3075
imp 3076 89
imp 3077 89
imp 3061 3078
imp 3079 89
imp 3080 89
imp 252 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
= 64 2051
imp 3090 89
imp 3089 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 3053 89
imp 3097 2360
imp 2354 3098
imp 3099 89
imp 3096 3100
imp 3101 89
imp 3102 89
imp 3054 3103
imp 3104 89
imp 3105 89
imp 3052 3106
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
imp 2308 3111
imp 2376 1977
imp 3113 89
imp 3112 3114
imp 3115 89
= 59 1583
imp 3117 89
all 3118
imp 3119 89
imp 2852 3120
imp 3116 3121
= 1 800
imp 1509 3123
imp 2674 3124
all 3125
imp 3126 89
imp 2354 3127
imp 3128 89
+ 1239 1
= 3130 51
imp 3131 89
all 3132
imp 3133 89
imp 3134 1223
= 2051 0
imp 3136 1223
imp 2981 1357
imp 3138 89
imp 3139 89
imp 252 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
= 64 2186
imp 3149 89
imp 3148 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
= 237 1239
imp 3156 89
all 3157
imp 3158 89
imp 3136 89
* 1239 1
= 3161 5
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
imp 3160 3166
imp 3159 3167
imp 3168 89
imp 3155 3169
imp 3170 89
imp 3171 89
imp 3137 3172
imp 3173 89
imp 3174 89
imp 3135 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3129 3180
imp 3129 89
imp 3182 1405
imp 3183 89
imp 3181 3184
imp 3185 89
imp 760 2202
all 3187
all 3188
imp 3189 854
imp 3190 89
imp 3191 89
imp 252 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
= 59 2051
imp 3201 89
all 3202
imp 3203 89
imp 3200 3204
imp 3186 3205
all 3206
= 2186 0
imp 3208 1223
= 64 2315
imp 3210 89
imp 1530 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 3208 89
imp 3217 1423
imp 1417 3218
imp 3219 89
imp 3216 3220
imp 3221 89
imp 3222 89
imp 3209 3223
imp 3224 89
imp 3225 89
imp 1517 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 1516 3231
imp 3232 1556
imp 3233 89
= 59 2186
imp 3235 89
all 3236
imp 3237 89
imp 865 3238
imp 3234 3239
all 3240
all 3241
spec 1563 800 1919
spec 3242 589 3243
spec 3207 272 3244
spec 3122 1 3245
mp 3051 3246 1919
mp 2738 3247 1919
mp 2674 3021 3248
mp 2763 1919 3249
intro 3250
gen 3251
mp 2740 2759 3252
intro 3253
dne 3254
mp 2301 2703 3255
imp 1800 89
all 3257
spec 2757 117 2758
= 70 800
imp 3260 89
all 3261
imp 3262 89
spec 923 767 2772
= 118 272
imp 3265 89
all 3266
imp 3267 89
= 133 589
imp 3269 89
all 3270
imp 3271 89
imp 2707 2067
all 3273
all 3274
imp 3275 2727
imp 3276 89
imp 3277 89
imp 252 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
imp 3286 921
imp 2817 3287
imp 3272 3288
= 1334 596
imp 3290 89
all 3291
imp 3292 89
imp 2821 2202
all 3294
all 3295
imp 3296 2841
imp 3297 89
imp 3298 89
imp 252 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3307 917
imp 2886 3308
imp 3293 3309
all 3310
spec 2961 132 3014
spec 3311 5 3312
spec 3289 1 3313
mp 3268 3314 1919
mp 2784 3315 1919
mp 1800 3316 1919
mp 917 3264 3317
imp 2183 1950
imp 2118 1950
imp 3307 2135
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 2141 2231
imp 2225 3326
imp 3327 89
imp 3325 3328
imp 3329 89
imp 3330 89
imp 3320 3331
imp 3332 89
imp 3333 89
imp 3319 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 2178 3339
imp 2247 1518
imp 3341 89
imp 3340 3342
imp 3343 89
imp 2313 1977
imp 2890 2331
all 3346
all 3347
imp 3348 2910
imp 3349 89
imp 3350 89
imp 252 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3359 3026
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3032 2360
imp 2354 3365
imp 3366 89
imp 3364 3367
imp 3368 89
imp 3369 89
imp 3024 3370
imp 3371 89
imp 3372 89
imp 3345 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 2308 3378
imp 2376 1950
imp 3380 89
imp 3379 3381
imp 3382 89
imp 3286 2674
imp 3383 3384
imp 3053 1223
imp 3148 3091
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
imp 3097 3166
imp 3159 3392
imp 3393 89
imp 3391 3394
imp 3395 89
imp 3396 89
imp 3386 3397
imp 3398 89
imp 3399 89
imp 3135 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3129 3405
imp 3406 3184
imp 3407 89
imp 3200 3120
imp 3408 3409
all 3410
imp 1530 3150
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3160 1423
imp 1417 3417
imp 3418 89
imp 3416 3419
imp 3420 89
imp 3421 89
imp 3137 3422
imp 3423 89
imp 3424 89
imp 1517 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 1516 3430
imp 3431 1556
imp 3432 89
imp 865 3204
imp 3433 3434
all 3435
all 3436
spec 1563 767 1919
spec 3437 589 3438
spec 3411 132 3439
spec 3385 1 3440
mp 3344 3441 1919
mp 1800 3442 1919
mp 2301 3318 3443
mp 3263 1919 3444
intro 3445
gen 3446
mp 3258 3259 3447
intro 3448
dne 3449
mp 2171 3256 3450
intro 3451
gen 3452
mp 2587 2670 3453
spec 2571 5 3454
mp 2003 3455 1919
intro 3456
intro 3457
gen 3458
mp 1915 2551 3459
intro 3460
mp 1918 2456 3461
intro 3462
intro 3463
intro 3464
intro 3465
intro 3466
intro 3467
intro 3468
intro 3469
intro 3470
gen 3471
gen 3472
gen 3473
gen 3474
gen 3475
gen 3476
gen 3477
intro 3478
imp 1685 712
spec 3480 1 1919
mp 1895 1919 1919
intro 3482
intro 3483
mp 1899 1919 3484
intro 3485
dne 3486
mp 1894 3487 1919
mp 1496 3481 3488
intro 3489
gen 3490
intro 3491
imp 1530 361
all 3493
imp 1664 1408
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
imp 1224 1628
imp 1622 3500
imp 3501 89
imp 3499 3502
imp 3503 89
imp 3504 89
imp 1407 3505
imp 3506 89
imp 3507 89
imp 1649 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 712
all 3514
imp 3494 3515
imp 3515 3494
imp 3517 89
imp 3516 3518
imp 3519 89
imp 197 3520
imp 1417 3521
imp 1269 361
all 3523
imp 2133 1408
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 1224 2096
imp 2090 3530
imp 3531 89
imp 3529 3532
imp 3533 89
imp 3534 89
imp 1407 3535
imp 3536 89
imp 3537 89
imp 2117 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3543 126
all 3544
imp 3524 3545
imp 3545 3524
imp 3547 89
imp 3546 3548
imp 3549 89
imp 197 3550
imp 1238 3551
all 3552
spec 1507 17 1919
spec 3553 5 3554
spec 3522 1 3555
mp 1474 1919 1919
intro 3557
intro 3558
mp 1515 1919 3559
intro 3560
dne 3561
mp 1474 3556 3562
mp 197 3563 1919
mp 1499 1919 1919
intro 3565
intro 3566
mp 1502 3564 3567
intro 3568
dne 3569
mp 1476 3570 1919
mp 1498 3492 3571
intro 3572
mp 1903 1919 3573
mp 1500 1919 1919
intro 3575
intro 3576
mp 1502 3564 3577
intro 3578
dne 3579
imp 1690 89
all 3581
imp 1047 1532
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 1538 1722
imp 1474 3588
imp 3589 89
imp 3587 3590
imp 3591 89
imp 3592 89
imp 1824 3593
imp 3594 89
imp 3595 89
imp 1716 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 1711 3601
imp 3602 1740
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
spec 1746 5 1919
spec 3607 117 3608
= 1334 5
imp 3610 89
all 3611
imp 3612 89
imp 1613 1666
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 3618 1674
imp 3619 89
imp 3620 89
imp 1341 3621
imp 3622 89
imp 3623 89
imp 1582 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 2081 1532
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 1538 2096
imp 2090 3635
imp 3636 89
imp 3634 3637
imp 3638 89
imp 3639 89
imp 1519 3640
imp 3641 89
imp 3642 89
imp 2049 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 2133 1532
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3653 3637
imp 3654 89
imp 3655 89
imp 1824 3656
imp 3657 89
imp 3658 89
imp 2117 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3664 109
imp 3648 3665
imp 1950 1223
imp 2216 1953
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 1959 2231
imp 2225 3673
imp 3674 89
imp 3672 3675
imp 3676 89
imp 3677 89
imp 3667 3678
imp 3679 89
imp 3680 89
imp 2184 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 2266 1953
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 3691 3675
imp 3692 89
imp 3693 89
imp 1951 3694
imp 3695 89
imp 3696 89
imp 2252 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 3702 109
imp 3686 3703
all 3704
imp 2345 1666
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 2403
imp 3711 89
imp 3712 89
imp 1341 3713
imp 3714 89
imp 3715 89
imp 2314 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 2414 109
imp 3721 3722
all 3723
all 3724
spec 1886 132 1919
spec 3725 17 3726
spec 3705 1 3727
spec 3666 5 3728
mp 1686 1919 1919
intro 3730
intro 3731
mp 1689 1919 3732
intro 3733
dne 3734
mp 1576 3735 1919
mp 1685 3729 3736
mp 3629 3737 1919
imp 2043 3664
imp 3739 2158
imp 3740 89
imp 3741 3613
spec 3742 1 1919
mp 1690 3743 1919
subst 3613 1 5 3738 3744
mp 1319 1919 3745
intro 3746
gen 3747
mp 3582 3609 3748
intro 3749
dne 3750
intro 3751
gen 3752
mp 1498 3580 3753
intro 3754
mp 1904 3574 3755
intro 3756
intro 3757
intro 3758
gen 3759
gen 3760
gen 3761
mp 1912 3479 3762
intro 3763
= 117 17
= 1369 272
imp 3766 89
imp 1800 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
= 1623 17
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
imp 1538 3777
imp 1622 3778
imp 3779 89
imp 3772 3780
imp 3781 89
imp 3782 89
imp 1786 3783
imp 3784 89
imp 3785 89
imp 1785 3786
imp 3787 89
imp 2048 1518
imp 1950 1518
= 1048 589
imp 3791 89
imp 3286 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
= 2091 117
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
imp 1959 3802
imp 2090 3803
imp 3804 89
imp 3797 3805
imp 3806 89
imp 3807 89
imp 3790 3808
imp 3809 89
imp 3810 89
imp 3789 3811
imp 3812 89
imp 2048 1340
imp 1950 1340
imp 1282 2067
all 3816
all 3817
imp 3818 1302
imp 3819 89
imp 3820 89
imp 252 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3829 1953
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 1959 2096
imp 2090 3835
imp 3836 89
imp 3834 3837
imp 3838 89
imp 3839 89
imp 3815 3840
imp 3841 89
imp 3842 89
imp 3814 3843
imp 3844 89
= 132 117
imp 3845 3846
imp 3813 3847
imp 1977 1950
* 1 132
= 3850 596
imp 3851 89
imp 3307 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
= 2226 132
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
imp 1986 3862
imp 2225 3863
imp 3864 89
imp 3857 3865
imp 3866 89
imp 3867 89
imp 3849 3868
imp 3869 89
imp 3870 89
imp 3319 3871
imp 3872 89
imp 1977 1405
imp 2266 1980
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 1986 2231
imp 2225 3880
imp 3881 89
imp 3879 3882
imp 3883 89
imp 3884 89
imp 3874 3885
imp 3886 89
imp 3887 89
imp 2252 3888
imp 3889 89
= 272 5
imp 3890 3891
imp 3873 3892
all 3893
imp 1921 1977
= 1048 767
imp 3896 89
imp 3359 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
= 2355 117
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
imp 1930 3907
imp 2354 3908
imp 3909 89
imp 3902 3910
imp 3911 89
imp 3912 89
imp 3895 3913
imp 3914 89
imp 3915 89
imp 3345 3916
imp 3917 89
imp 2395 1924
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 1930 2360
imp 2354 3924
imp 3925 89
imp 3923 3926
imp 3927 89
imp 3928 89
imp 2481 3929
imp 3930 89
imp 3931 89
imp 2381 3932
imp 3933 89
= 589 5
imp 3934 3935
imp 3918 3936
all 3937
all 3938
imp 3134 1340
imp 2004 1340
imp 1282 2978
all 3942
all 3943
imp 3944 1302
imp 3945 89
imp 3946 89
imp 252 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
= 1048 800
imp 3956 89
imp 3955 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
= 3161 117
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
imp 2013 3967
imp 3159 3968
imp 3969 89
imp 3962 3970
imp 3971 89
imp 3972 89
imp 3941 3973
imp 3974 89
imp 3975 89
imp 3940 3976
imp 3977 89
imp 3134 1405
imp 3006 2007
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 2013 3166
imp 3159 3985
imp 3986 89
imp 3984 3987
imp 3988 89
imp 3989 89
imp 2005 3990
imp 3991 89
imp 3992 89
imp 3979 3993
imp 3994 89
imp 3995 1838
imp 3978 3996
all 3997
all 3998
all 3999
+ 1583 1
= 4001 51
imp 4002 89
all 4003
imp 4004 89
imp 4005 1340
v n16
* 5 4007
s 4008
+ 4009 1
= 4010 278
imp 4011 89
all 4012
imp 4013 89
+ 283 4008
= 132 4015
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
imp 4014 4020
imp 4021 89
imp 271 4022
imp 1282 4023
all 4024
all 4025
imp 4026 1302
imp 4027 89
imp 4028 89
imp 252 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 1802
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
= 237 1583
imp 4043 89
all 4044
imp 4045 89
* 1583 1
= 4047 117
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
imp 1538 4052
imp 4046 4053
imp 4054 89
imp 4042 4055
imp 4056 89
imp 4057 89
imp 1786 4058
imp 4059 89
imp 4060 89
imp 4006 4061
imp 4062 89
imp 4005 1405
imp 1001 4023
all 4065
all 4066
imp 4067 1036
imp 4068 89
imp 4069 89
imp 252 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 4078 1532
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
= 4047 5
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
imp 1538 4088
imp 4046 4089
imp 4090 89
imp 4083 4091
imp 4092 89
imp 4093 89
imp 1824 4094
imp 4095 89
imp 4096 89
imp 4064 4097
imp 4098 89
imp 4099 1838
imp 4063 4100
all 4101
all 4102
all 4103
all 4104
spec 1845 272 1919
spec 4105 132 4106
spec 4000 117 4107
spec 3939 5 4108
spec 3894 17 4109
spec 3848 1 4110
mp 3788 4111 1919
mp 1639 4112 1919
mp 3765 1919 4113
intro 4114
gen 4115
mp 1641 1919 4116
intro 4117
dne 4118
mp 37 1919 4119
intro 4120
gen 4121
mp 1864 1919 4122
intro 4123
dne 4124
intro 4125
intro 4126
gen 4127
gen 4128
gen 4129
gen 4130
mp 1887 3764 4131
intro 4132
imp 1581 89
= 25 132
imp 4135 89
all 4136
imp 4137 89
= 8 272
imp 4139 89
all 4140
imp 4141 89
= 132 1
imp 4142 4143
imp 3613 4144
spec 219 117 1919
spec 4145 5 4146
imp 1800 1569
all 4148
imp 4149 1319
imp 1319 4149
imp 4151 89
imp 4150 4152
imp 1664 1531
all 4154
imp 2081 1952
all 4156
imp 3286 2036
all 4158
= 1334 117
imp 4160 89
all 4161
imp 4162 89
imp 4159 4163
imp 4163 4159
imp 4165 89
imp 4164 4166
imp 4167 89
imp 2096 4168
imp 4157 4169
imp 1959 4170
imp 2090 4171
imp 2266 1979
all 4173
imp 3307 2171
all 4175
= 1577 17
imp 4177 89
all 4178
imp 4179 89
imp 4176 4180
imp 4180 4176
imp 4182 89
imp 4181 4183
imp 4184 89
imp 2231 4185
imp 4174 4186
imp 1986 4187
imp 2225 4188
all 4189
imp 2395 1270
all 4191
imp 3359 574
all 4193
= 2044 17
imp 4195 89
all 4196
imp 4197 89
imp 4194 4198
imp 4198 4194
imp 4200 89
imp 4199 4201
imp 4202 89
imp 2360 4203
imp 4192 4204
imp 1224 4205
imp 2354 4206
all 4207
all 4208
imp 3006 1270
all 4210
imp 3955 574
all 4212
imp 4213 1319
imp 1319 4213
imp 4215 89
imp 4214 4216
imp 4217 89
imp 3166 4218
imp 4211 4219
imp 1224 4220
imp 3159 4221
all 4222
all 4223
all 4224
spec 1332 272 1919
spec 4225 117 4226
spec 4209 132 4227
spec 4190 5 4228
spec 4172 1 4229
= 2044 5
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
= 7 596
imp 4236 89
all 4237
imp 4238 89
imp 4235 4239
spec 636 272 1919
spec 4240 51 4241
mp 4134 4242 1919
mp 1622 4230 4243
mp 1538 4244 1919
imp 2081 1953
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4250 3837
imp 4251 89
imp 4252 89
imp 3667 4253
imp 4254 89
imp 4255 89
imp 2049 4256
imp 4257 89
imp 4258 4157
imp 3890 4174
all 4260
imp 2643 4192
all 4262
all 4263
spec 1439 272 1919
spec 4264 132 4265
spec 4261 5 4266
spec 4259 1 4267
mp 1837 4268 1919
mp 4155 4245 4269
imp 4258 3836
imp 3890 3881
all 4272
imp 2643 2634
all 4274
all 4275
spec 1444 272 1919
spec 4276 132 4277
spec 4273 5 4278
spec 4271 1 4279
mp 1837 4280 1919
mp 1622 4281 4243
mp 1538 4282 1919
mp 1628 4270 4283
mp 4150 1919 1919
intro 4285
intro 4286
mp 4153 4284 4287
intro 4288
dne 4289
imp 3286 1953
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4295 3837
imp 4296 89
imp 4297 89
imp 3790 4298
imp 4299 89
imp 4300 89
imp 3789 4301
imp 4302 89
imp 4303 4159
imp 2266 2171
all 4305
imp 3890 4306
all 4307
imp 2395 574
all 4309
imp 2643 4310
all 4311
all 4312
spec 1753 272 1919
spec 4313 132 4314
spec 4308 117 4315
spec 4304 17 4316
mp 1823 4317 1919
mp 4149 4290 4318
mp 1319 4147 4319
imp 1664 1569
all 4321
imp 4322 4138
imp 4138 4322
imp 4324 89
imp 4323 4325
imp 1800 1801
all 4327
imp 3286 1952
all 4329
imp 2081 2036
all 4331
imp 4332 3268
imp 3268 4332
imp 4334 89
imp 4333 4335
imp 4336 89
imp 2096 4337
imp 4330 4338
imp 1959 4339
imp 2090 4340
imp 2862 1302
imp 4342 89
imp 4343 89
imp 252 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 4352 2171
all 4353
imp 4354 1319
imp 1319 4354
imp 4356 89
imp 4355 4357
imp 4358 89
imp 2231 4359
imp 4174 4360
imp 1986 4361
imp 2225 4362
all 4363
imp 2932 2727
imp 4365 89
imp 4366 89
imp 252 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4375 574
all 4376
= 1334 17
imp 4378 89
all 4379
imp 4380 89
imp 4377 4381
imp 4381 4377
imp 4383 89
imp 4382 4384
imp 4385 89
imp 2360 4386
imp 4192 4387
imp 1224 4388
imp 2354 4389
all 4390
all 4391
spec 4225 5 4226
spec 4392 132 4393
spec 4364 117 4394
spec 4341 17 4395
mp 1622 4396 4243
mp 1538 4397 1919
imp 4303 4330
spec 4261 117 4266
spec 4399 17 4400
mp 1823 4401 1919
mp 4328 4398 4402
imp 4303 3836
spec 4273 117 4278
spec 4404 17 4405
mp 1823 4406 1919
mp 1622 4407 4243
mp 1538 4408 1919
mp 1812 4403 4409
mp 4323 1919 1919
intro 4411
intro 4412
mp 4326 4410 4413
intro 4414
dne 4415
imp 4258 4332
spec 4308 5 4315
spec 4417 1 4418
mp 1837 4419 1919
mp 4322 4416 4420
mp 4138 4320 4421
mp 1838 1919 4422
intro 4423
imp 1664 1758
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 1764 1628
imp 1622 4430
imp 4431 89
imp 4429 4432
imp 4433 89
imp 4434 89
imp 1756 4435
imp 4436 89
imp 4437 89
imp 1649 4438
imp 4439 89
imp 1755 1223
imp 2081 1758
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 1764 2096
imp 2090 4447
imp 4448 89
imp 4446 4449
imp 4450 89
imp 4451 89
imp 4441 4452
imp 4453 89
imp 4454 89
imp 2049 4455
imp 4456 89
imp 4457 1223
imp 2266 1758
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 1764 2231
imp 2225 4464
imp 4465 89
imp 4463 4466
imp 4467 89
imp 4468 89
imp 1756 4469
imp 4470 89
imp 4471 89
imp 2252 4472
imp 4473 89
imp 4474 1405
all 4475
spec 1778 272 1919
spec 4476 5 4477
spec 4458 1 4478
imp 196 1223
= 1369 5
imp 4481 89
imp 2081 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
= 2091 17
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
imp 197 4492
imp 2090 4493
imp 4494 89
imp 4487 4495
imp 4496 89
imp 4497 89
imp 4480 4498
imp 4499 89
imp 4500 89
imp 2049 4501
imp 4502 89
subst 4503 132 0 1919 1919
mp 4440 4479 4504
refl 5
law 4506
subst 1705 5 0 4505 4507
imp 1755 1340
= 1048 0
imp 4510 89
imp 1800 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 1764 1812
imp 1622 4517
imp 4518 89
imp 4516 4519
imp 4520 89
imp 4521 89
imp 4509 4522
imp 4523 89
imp 4524 89
imp 1785 4525
imp 4526 89
imp 1755 1518
imp 3286 1758
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4533 4449
imp 4534 89
imp 4535 89
imp 4528 4536
imp 4537 89
imp 4538 89
imp 3789 4539
imp 4540 89
imp 4541 1518
spec 4476 117 4477
spec 4542 17 4543
imp 196 1518
= 3850 5
imp 4546 89
imp 3286 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
= 2091 132
imp 4553 89
all 4554
imp 4555 89
imp 4556 89
imp 197 4557
imp 2090 4558
imp 4559 89
imp 4552 4560
imp 4561 89
imp 4562 89
imp 4545 4563
imp 4564 89
imp 4565 89
imp 3789 4566
imp 4567 89
subst 4568 132 0 1919 1919
mp 4527 4544 4569
subst 4143 0 5 4508 4570
mp 1838 1919 4571
intro 4572
mp 1538 4424 4573
intro 4574
dne 4575
mp 1838 1919 4576
intro 4577
imp 4258 2049
imp 3890 2252
all 4580
imp 2643 2381
all 4582
all 4583
spec 1783 272 1919
spec 4584 132 4585
spec 4581 5 4586
spec 4579 1 4587
mp 1837 4588 1919
mp 1581 4589 1919
subst 1705 5 0 4590 4507
imp 4303 3789
spec 4581 117 4586
spec 4592 17 4593
mp 1823 4594 1919
mp 1581 4595 1919
subst 4143 0 5 4591 4596
mp 1838 1919 4597
intro 4598
mp 4134 4578 4599
intro 4600
dne 4601
intro 4602
intro 4603
gen 4604
gen 4605
gen 4606
gen 4607
gen 4608
gen 4609
mp 1846 4133 4610
intro 4611
mp 1404 1919 1919
intro 4613
mp 1425 1919 1919
intro 4615
intro 4616
mp 1427 1919 4617
intro 4618
dne 4619
mp 1425 4614 4620
intro 4621
mp 1413 1919 1919
intro 4623
intro 4624
mp 1427 1919 4625
intro 4626
dne 4627
mp 1413 4622 4628
intro 4629
mp 1428 1919 1919
intro 4631
intro 4632
mp 1430 1919 4633
intro 4634
dne 4635
mp 1428 4630 4636
intro 4637
mp 1407 1919 1919
intro 4639
intro 4640
mp 1430 1919 4641
intro 4642
dne 4643
mp 1407 4638 4644
intro 4645
mp 1431 1919 1919
intro 4647
intro 4648
mp 1433 1919 4649
intro 4650
dne 4651
mp 1431 4646 4652
intro 4653
mp 1406 1919 1919
intro 4655
intro 4656
mp 1433 1919 4657
intro 4658
dne 4659
mp 1406 4654 4660
intro 4661
mp 1434 4662 1919
intro 4663
intro 4664
gen 4665
gen 4666
gen 4667
gen 4668
mp 1784 4612 4669
intro 4670
refl 0
law 4672
mp 1755 1919 4673
intro 4674
mp 1766 1919 1919
intro 4676
intro 4677
mp 1768 1919 4678
intro 4679
dne 4680
mp 1766 4675 4681
intro 4682
mp 1763 1919 1919
intro 4684
intro 4685
mp 1768 1919 4686
intro 4687
dne 4688
mp 1763 4683 4689
intro 4690
mp 1769 1919 1919
intro 4692
intro 4693
mp 1771 1919 4694
intro 4695
dne 4696
mp 1769 4691 4697
intro 4698
mp 1756 1919 1919
intro 4700
intro 4701
mp 1771 1919 4702
intro 4703
dne 4704
mp 1756 4699 4705
intro 4706
mp 1772 1919 1919
intro 4708
intro 4709
mp 1774 1919 4710
intro 4711
dne 4712
mp 1772 4707 4713
intro 4714
mp 1716 1919 1919
intro 4716
intro 4717
mp 1774 1919 4718
intro 4719
dne 4720
mp 1716 4715 4721
intro 4722
mp 1775 4723 1919
intro 4724
gen 4725
gen 4726
gen 4727
mp 1779 4671 4728
intro 4729
spec 572 5 1919
imp 1368 1370
imp 1823 4732
= 1369 589
imp 4734 89
imp 3286 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
imp 1959 4492
imp 2090 4741
imp 4742 89
imp 4740 4743
imp 4744 89
imp 4745 89
imp 3790 4746
imp 4747 89
imp 4748 89
imp 3789 4749
imp 4750 89
imp 1800 1531
imp 4751 4752
all 4753
= 1369 596
imp 4755 89
imp 2216 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
= 2226 17
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
imp 1986 4766
imp 2225 4767
imp 4768 89
imp 4761 4769
imp 4770 89
imp 4771 89
imp 1978 4772
imp 4773 89
imp 4774 89
imp 2184 4775
imp 4776 89
imp 2133 1952
imp 4777 4778
all 4779
all 4780
imp 2345 1371
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
= 2355 17
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
imp 1377 4791
imp 2354 4792
imp 4793 89
imp 4786 4794
imp 4795 89
imp 4796 89
imp 1341 4797
imp 4798 89
imp 4799 89
imp 2314 4800
imp 4801 89
imp 2266 1270
imp 4802 4803
all 4804
all 4805
all 4806
spec 1399 132 1919
spec 4807 117 4808
spec 4781 17 4809
spec 4754 5 4810
spec 4733 1 4811
mp 1393 4812 1919
mp 1214 4813 1919
mp 1270 4731 4814
intro 4815
intro 4816
gen 4817
intro 4818
gen 4819
gen 4820
gen 4821
gen 4822
mp 1754 4730 4823
intro 4824
= 237 5
imp 4826 89
all 4827
imp 4828 89
= 1 5
imp 1509 4830
imp 361 4831
all 4832
imp 4833 89
imp 4829 4834
imp 4835 89
imp 4836 89
= 25 51
imp 4838 89
all 4839
imp 4840 89
imp 4841 1755
imp 1223 1755
imp 256 850
all 4844
all 4845
imp 4846 958
imp 4847 89
imp 4848 89
imp 252 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4857 1408
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 917 89
imp 1224 4863
imp 1704 4864
imp 4865 89
imp 4862 4866
imp 4867 89
imp 4868 89
imp 4843 4869
imp 4870 89
imp 4871 89
imp 4842 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4836 4877
imp 4837 1755
imp 4879 89
imp 4878 4880
imp 4881 89
spec 1743 0 1919
mp 4836 1919 1919
intro 4884
dne 4885
intro 4886
mp 4878 1919 4887
intro 4673
mp 4879 4888 4889
intro 4890
mp 4882 4883 4891
intro 4892
mp 1745 1919 4893
intro 4894
imp 1736 89
all 4896
spec 1469 1 1919
spec 1468 5 4898
imp 1214 1532
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
imp 4904 1541
imp 4905 89
imp 4906 89
imp 1824 4907
imp 4908 89
imp 4909 89
imp 1406 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 1516 4915
imp 1554 196
imp 4917 89
imp 4916 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
spec 4921 1 1919
intro 1919
mp 1737 1919 4925
mp 1711 1919 1919
intro 4927
dne 4928
intro 4929
mp 1739 4926 4930
intro 4931
mp 1742 4924 4932
intro 4933
mp 4923 1919 4934
intro 4935
gen 4936
mp 4897 4899 4937
intro 4938
dne 4939
mp 1745 1919 4940
intro 4941
mp 4837 4895 4942
intro 4943
dne 4944
gen 4945
gen 4946
mp 1747 4825 4947
intro 4948
imp 1496 89
all 4950
imp 4951 89
spec 1469 5 1919
spec 4952 1 4953
imp 1881 89
all 4955
imp 4956 89
imp 1837 89
all 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
spec 4961 5 1919
spec 1863 1 1919
mp 1434 4965 1919
intro 4966
mp 1865 4964 4967
intro 4968
mp 4963 1919 4969
intro 4970
gen 4971
mp 1464 1919 4972
intro 4973
dne 4974
mp 4957 1919 4975
intro 4976
gen 4977
mp 1467 4954 4978
intro 4979
dne 4980
gen 4981
gen 4982
mp 1470 4949 4983
intro 4984
= 17 1
imp 4986 126
spec 115 5 1919
spec 4987 1 4988
mp 1687 1919 1919
intro 4990
intro 4991
mp 1689 1919 4992
intro 4993
dne 4994
mp 1644 4995 1919
refl 1
law 4997
subst 4830 1 0 4996 4998
mp 1645 1919 1919
intro 5000
intro 5001
mp 1647 1919 5002
intro 5003
dne 5004
mp 1644 5005 1919
subst 4986 0 1 4999 5006
mp 109 4989 5007
mp 113 1919 5008
intro 5009
imp 3664 126
imp 1269 574
all 5012
all 5011
imp 5013 5014
imp 5014 5013
imp 5016 89
imp 5015 5017
imp 1613 361
all 5019
imp 2613 712
all 5021
imp 5020 5022
imp 5022 5020
imp 5024 89
imp 5023 5025
imp 5026 89
imp 197 5027
imp 1622 5028
imp 2646 126
all 5030
imp 2627 5031
imp 5031 2627
imp 5033 89
imp 5032 5034
imp 5035 89
imp 197 5036
imp 2090 5037
all 5038
spec 1507 132 1919
spec 5039 5 5040
spec 5029 17 5041
mp 1238 1919 1919
intro 5043
intro 5044
mp 1575 1919 5045
intro 5046
dne 5047
mp 1238 5042 5048
mp 1224 5049 1919
mp 5015 1919 1919
intro 5051
intro 5052
mp 5018 5050 5053
intro 5054
dne 5055
= 1273 132
imp 5057 89
all 5058
imp 5059 89
= 70 589
imp 5061 89
all 5062
imp 5063 89
imp 1627 917
imp 5064 5065
spec 925 1 1919
spec 924 132 5067
spec 5066 117 5068
imp 3845 89
all 5070
imp 5071 89
imp 2043 5072
imp 2112 1223
imp 5074 89
imp 5073 5075
imp 5076 89
imp 2183 1518
imp 1977 1518
imp 2707 2202
all 5080
all 5081
imp 5082 2727
imp 5083 89
imp 5084 89
imp 252 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
imp 5093 1980
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 5098 3882
imp 5099 89
imp 5100 89
imp 5079 5101
imp 5102 89
imp 5103 89
imp 5078 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
imp 2178 5109
imp 2247 1340
imp 5111 89
imp 5110 5112
imp 5113 89
imp 1613 1569
imp 5114 5115
imp 2345 1924
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 5121 3926
imp 5122 89
imp 5123 89
imp 2050 5124
imp 5125 89
imp 5126 89
imp 2314 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 2308 5132
imp 5133 2378
imp 5134 89
imp 2754 2036
imp 5135 5136
all 5137
imp 1530 2007
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 2013 1423
imp 1417 5144
imp 5145 89
imp 5143 5146
imp 5147 89
imp 5148 89
imp 2185 5149
imp 5150 89
imp 5151 89
imp 1517 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 1516 5157
imp 5158 1556
imp 5159 89
imp 865 2171
imp 5160 5161
all 5162
all 5163
spec 1563 132 1919
spec 5164 272 5165
spec 5138 17 5166
spec 5116 1 5167
mp 5077 5168 1919
mp 1269 5169 1919
mp 445 5069 5170
mp 5060 5171 1919
intro 5172
gen 5173
mp 5013 5056 5174
spec 5011 1 5175
mp 1685 5176 3736
mp 113 1919 5177
intro 5178
mp 1644 5010 5179
intro 5180
dne 5181
intro 5182
intro 5183
gen 5184
gen 5185
intro 5186
intro 5187
intro 5188
gen 5189
gen 5190
gen 5191
mp 1700 4985 5192
intro 5193
imp 256 1017
all 5195
all 5196
imp 5197 958
imp 5198 89
imp 5199 89
imp 252 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 5208 970
spec 972 17 1919
spec 5209 1 5210
imp 588 1017
all 5212
all 5213
* 376 5
s 5215
= 639 5216
imp 5217 89
all 5218
imp 5219 89
* 1 5216
+ 5221 132
= 17 5222
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
imp 5220 5227
imp 5228 89
imp 5229 89
imp 5214 5230
imp 5231 89
imp 5232 89
imp 252 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
mp 1555 1919 1919
intro 5242
intro 5243
mp 1557 1919 5244
intro 5245
dne 5246
mp 1554 5247 1919
subst 5241 5 0 5248 1919
mp 4857 5211 5249
subst 4830 1 51 5250 4998
spec 92 117 1919
subst 445 51 1 5251 5252
mp 574 1919 5253
intro 5254
mp 1553 1919 1919
intro 5256
intro 5257
mp 1557 1919 5258
intro 5259
dne 5260
mp 1516 5261 1919
= 70 272
imp 5263 89
all 5264
imp 5265 89
spec 5264 1 1919
imp 1313 4735
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 1959 1382
imp 1238 5273
imp 5274 89
imp 5272 5275
imp 5276 89
imp 5277 89
imp 3815 5278
imp 5279 89
imp 5280 89
imp 1920 5281
imp 5282 89
imp 1530 1531
imp 5283 5284
imp 1581 1518
imp 2738 4756
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 1986 3777
imp 1622 5292
imp 5293 89
imp 5291 5294
imp 5295 89
imp 5296 89
imp 5079 5297
imp 5298 89
imp 5299 89
imp 5286 5300
imp 5301 89
imp 1313 1952
imp 5302 5303
all 5304
= 1369 767
imp 5306 89
imp 2081 5307
imp 5308 89
imp 5309 89
all 5310
imp 5311 89
imp 1930 4492
imp 2090 5313
imp 5314 89
imp 5312 5315
imp 5316 89
imp 5317 89
imp 2050 5318
imp 5319 89
imp 5320 89
imp 2049 5321
imp 5322 89
imp 1664 1979
imp 5323 5324
all 5325
all 5326
imp 2216 1371
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 1377 4766
imp 2225 5333
imp 5334 89
imp 5332 5335
imp 5336 89
imp 5337 89
imp 1341 5338
imp 5339 89
imp 5340 89
imp 2184 5341
imp 5342 89
imp 2133 1270
imp 5343 5344
all 5345
all 5346
all 5347
spec 1399 117 1919
spec 5348 132 5349
spec 5327 17 5350
spec 5305 1 5351
spec 5285 5 5352
mp 1549 5353 1919
mp 1083 5354 1919
mp 571 5267 5355
intro 5356
mp 5266 1919 5357
intro 5358
gen 5359
mp 1551 5262 5360
intro 5361
dne 5362
mp 574 1919 5363
intro 5364
mp 1554 5255 5365
intro 5366
dne 5367
intro 5368
intro 5369
gen 5370
gen 5371
gen 5372
gen 5373
mp 1564 5194 5374
intro 5375
imp 1613 1665
all 5377
imp 2738 445
all 5379
imp 5380 4163
imp 4163 5380
imp 5382 89
imp 5381 5383
imp 5384 89
imp 1628 5385
imp 5378 5386
imp 1377 5387
imp 1622 5388
imp 2133 1531
all 5390
imp 2852 1569
all 5392
imp 5393 4180
imp 4180 5393
imp 5395 89
imp 5394 5396
imp 5397 89
imp 2096 5398
imp 5391 5399
imp 1538 5400
imp 2090 5401
all 5402
all 4803
imp 2921 574
all 5405
imp 5406 4198
imp 4198 5406
imp 5408 89
imp 5407 5409
imp 5410 89
imp 2231 5411
imp 5404 5412
imp 1224 5413
imp 2225 5414
all 5415
all 5416
imp 1282 2331
all 5418
all 5419
imp 5420 1302
imp 5421 89
imp 5422 89
imp 252 5423
imp 5424 89
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
imp 5431 574
all 5432
imp 5433 1319
imp 1319 5433
imp 5435 89
imp 5434 5436
imp 5437 89
imp 2360 5438
imp 4192 5439
imp 1224 5440
imp 2354 5441
all 5442
all 5443
all 5444
spec 1332 132 1919
spec 5445 117 5446
spec 5417 17 5447
spec 5403 5 5448
spec 5389 1 5449
mp 1238 5450 1919
mp 1224 5451 1919
imp 3626 5378
imp 3661 5391
all 5454
imp 2610 5404
all 5456
all 5457
spec 1439 132 1919
spec 5458 17 5459
spec 5455 5 5460
spec 5453 1 5461
mp 1493 5462 1919
mp 1272 5452 5463
imp 3626 1673
imp 3661 3636
all 5466
imp 2610 2601
all 5468
all 5469
spec 1444 132 1919
spec 5470 17 5471
spec 5467 5 5472
spec 5465 1 5473
mp 1493 5474 1919
mp 1238 5475 1919
mp 1224 5476 1919
mp 1278 5464 5477
mp 1320 1919 1919
intro 5479
intro 5480
mp 1323 5478 5481
intro 5482
dne 5483
mp 1315 5484 1919
mp 1319 1919 5485
intro 5486
gen 5487
mp 1495 1919 5488
intro 5489
dne 5490
intro 5491
gen 5492
intro 5493
mp 1499 1919 5494
imp 3513 89
all 5496
imp 5497 89
spec 1469 17 1919
spec 5498 1 5499
imp 1530 493
all 5501
mp 1321 1919 1919
intro 5503
intro 5504
mp 1323 5478 5505
intro 5506
dne 5507
imp 3664 3613
spec 5509 5 1919
spec 3627 1 1919
mp 1493 5511 1919
intro 5512
mp 3629 5510 5513
mp 1319 5508 5514
mp 1315 1919 5515
intro 5516
gen 5517
mp 1495 1919 5518
intro 5519
dne 5520
mp 5502 1919 5521
intro 5522
gen 5523
mp 4951 5500 5524
intro 5525
dne 5526
intro 5527
mp 1500 5495 5528
intro 5529
intro 5530
intro 5531
gen 5532
gen 5533
gen 5534
mp 1508 5376 5535
intro 5536
imp 456 4952
all 5538
all 5539
= 7 6
imp 5541 89
all 5542
imp 5543 89
= 7 173
imp 5545 89
all 5546
imp 5547 89
imp 5548 4952
imp 456 5498
all 5550
spec 5551 198 1919
spec 5549 1 5552
spec 97 198 1919
mp 5544 5553 5554
gen 5555
intro 5556
all 5549
imp 5539 5558
all 5559
= 7 0
imp 5561 89
all 5562
imp 5563 89
imp 5564 1468
all 5565
ind 5539
spec 186 1 1919
imp 102 191
imp 256 5569
= 742 17
imp 5571 89
all 5572
imp 5573 89
= 742 5
imp 5575 89
all 5576
imp 5577 89
imp 113 5578
imp 5574 5579
all 5580
spec 130 198 1919
spec 5581 0 5582
spec 5570 1 5583
mp 5564 5584 1919
spec 102 1 1919
mp 102 5585 5586
mp 185 5568 5587
intro 5588
dne 5589
intro 5590
gen 5591
mp 5566 5567 5592
imp 1715 89
imp 1404 1755
imp 1405 1755
imp 256 1105
all 5597
all 5598
imp 5599 958
imp 5600 89
imp 5601 89
imp 252 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
= 64 17
imp 5611 89
imp 5610 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 1565 1423
imp 1417 5618
imp 5619 89
imp 5617 5620
imp 5621 89
imp 5622 89
imp 5596 5623
imp 5624 89
imp 5625 89
imp 5595 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
spec 4950 0 1919
imp 1715 1755
imp 196 1755
= 64 5
imp 5635 89
imp 5208 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
imp 197 1722
imp 1474 5642
imp 5643 89
imp 5641 5644
imp 5645 89
imp 5646 89
imp 5634 5647
imp 5648 89
imp 5649 89
imp 5633 5650
imp 5651 89
spec 5629 1 1919
mp 5633 1919 4889
mp 5634 1919 4889
imp 4846 296
imp 5656 89
imp 5657 89
imp 252 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 56 89
imp 5666 5667
imp 5668 89
spec 5639 51 1919
spec 307 17 1919
mp 5666 1919 5671
spec 56 1 1919
mp 56 5672 5673
intro 5674
mp 5669 5670 5675
intro 5676
mp 5641 1919 5677
intro 4925
mp 5643 5678 5679
intro 5680
mp 5646 5655 5681
intro 5682
mp 5649 5654 5683
intro 5684
mp 5652 5653 5685
intro 5686
mp 5631 5632 5687
intro 5688
mp 4952 1919 5689
intro 5690
imp 1685 89
all 5692
imp 5693 89
imp 3543 89
all 5695
imp 5696 89
imp 500 5697
spec 5698 1 1919
+ 239 1
= 5700 17
imp 5701 89
all 5702
imp 5703 89
= 7 239
imp 5705 89
all 5706
imp 5707 89
* 51 17
s 5709
= 174 5710
imp 5711 89
all 5712
imp 5713 89
+ 5710 1
= 5715 5
imp 5716 89
all 5717
imp 5718 89
imp 5719 191
imp 5714 5720
s 55
spec 5581 5722 5582
spec 5721 5 5723
= 198 5722
= 6 1
imp 5726 191
spec 115 198 1919
spec 5727 5722 5728
= 1 239
= 239 1
+ 1 51
spec 15 1 1919
spec 14 51 5733
+ 5 51
= 1 5735
= 5735 1
+ 1 0
s 5738
+ 5 0
s 5740
= 5741 198
add0 1
law 5743
refl 5739
law 5745
subst 5742 5738 1 5744 5746
addS 1 0
law 5748
subst 5737 5739 198 5747 5749
refl 5732
law 5751
subst 5736 5732 198 5750 5752
= 239 198
refl 5722
law 5755
subst 5754 55 1 5673 5756
subst 5731 198 5732 5753 5757
subst 5731 5732 309 5734 5758
subst 5730 5722 309 5759 5756
subst 5726 5732 309 5734 5753
subst 5726 309 5722 5760 5761
mp 5725 5729 5762
mp 5708 5724 5763
* 132 5
+ 5765 1
= 5766 17
imp 5767 89
all 5768
imp 5769 89
= 5700 5765
imp 5771 89
all 5772
imp 5773 89
* 272 17
= 5715 5775
imp 5776 89
all 5777
imp 5778 89
+ 5775 1
= 5780 5
imp 5781 89
all 5782
imp 5783 89
imp 5784 5719
imp 5779 5785
* 51 117
s 5787
+ 5788 1
= 5789 17
imp 5790 89
all 5791
imp 5792 89
= 5789 5
imp 5794 89
all 5795
imp 5796 89
imp 113 5797
imp 5793 5798
all 5799
spec 130 5722 1919
spec 5800 331 5801
spec 5786 5 5802
* 272 5
= 5715 5804
imp 5805 89
all 5806
imp 5807 89
imp 113 5808
imp 318 5809
imp 1238 5810
* 589 5
= 5715 5812
imp 5813 89
all 5814
imp 5815 89
imp 113 5816
imp 318 5817
imp 1622 5818
all 5819
= 5715 153
imp 5821 89
all 5822
imp 5823 89
imp 113 5824
imp 318 5825
imp 1474 5826
all 5827
all 5828
spec 1461 51 1919
spec 5829 117 5830
spec 5820 1 5831
spec 5811 1 5832
imp 1404 89
imp 3613 89
= 7 272
imp 5836 89
all 5837
imp 5838 89
imp 5835 5839
spec 636 117 1919
spec 5840 51 5841
mp 5834 5842 1919
mp 1417 5833 5843
= 0 1
imp 5845 89
imp 5846 322
imp 102 5847
spec 215 0 1919
spec 5848 1 5849
mp 102 5850 5586
= 1418 0
subst 4830 1 0 1919 4998
mul0 117
law 5854
subst 5852 0 1 5853 5855
= 1 5765
refl 331
law 5858
subst 5857 331 5 1919 5859
subst 4986 331 0 5856 5860
mp 1405 1919 5861
intro 5862
subst 196 0 1 1919 4673
mp 196 5863 5864
intro 5865
mp 5846 5851 5866
mp 322 5844 5867
spec 97 1 1919
mp 97 5868 5869
mp 5774 5803 5870
= 5765 1
imp 5872 5784
spec 115 331 1919
spec 5873 5 5874
mp 918 5875 1919
mp 5770 5871 5876
mp 5704 5764 5877
mp 456 5699 5878
imp 3664 89
all 5880
imp 5881 89
imp 3702 89
all 5883
imp 5884 89
imp 2395 1980
imp 5886 89
imp 5887 89
all 5888
imp 5889 89
imp 1986 2360
imp 2354 5891
imp 5892 89
imp 5890 5893
imp 5894 89
imp 5895 89
imp 3874 5896
imp 5897 89
imp 5898 89
imp 2381 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
all 5905
imp 5906 89
= 376 0
imp 2183 5908
imp 1950 5908
= 174 2825
imp 5911 89
all 5912
imp 5913 89
imp 5914 2202
all 5915
all 5916
s 1286
* 5918 5
s 5919
= 742 5920
imp 5921 89
all 5922
imp 5923 89
* 1 5920
+ 5925 117
= 17 5926
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
imp 5924 5931
imp 5932 89
imp 5933 89
imp 5917 5934
imp 5935 89
imp 5936 89
imp 252 5937
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 5945 1953
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
imp 5950 3675
imp 5951 89
imp 5952 89
imp 5910 5953
imp 5954 89
imp 5955 89
imp 5909 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
spec 5905 173 1919
= 173 0
imp 2048 5963
imp 1518 5963
= 174 2711
imp 5966 89
all 5967
imp 5968 89
imp 5969 2067
all 5970
all 5971
s 866
* 5973 5
s 5974
= 742 5975
imp 5976 89
all 5977
imp 5978 89
* 1 5975
+ 5980 117
= 17 5981
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
imp 5979 5986
imp 5987 89
imp 5988 89
imp 5972 5989
imp 5990 89
imp 5991 89
imp 252 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
imp 6000 3767
imp 6001 89
imp 6002 89
all 6003
imp 6004 89
imp 1538 4492
imp 2090 6006
imp 6007 89
imp 6005 6008
imp 6009 89
imp 6010 89
imp 5965 6011
imp 6012 89
imp 6013 89
imp 5964 6014
imp 6015 89
spec 5959 5 1919
mp 2048 1919 1919
intro 6018
dne 6019
intro 6020
mp 5964 1919 6021
mp 1518 1919 1919
intro 6023
dne 6024
intro 6025
mp 5965 1919 6026
= 174 1286
imp 6028 89
all 6029
imp 6030 89
imp 6031 1599
all 6032
all 6033
* 117 800
s 6035
+ 6036 1
s 640
* 6038 5
s 6039
= 6037 6040
imp 6041 89
all 6042
imp 6043 89
* 1 6040
+ 6045 6035
= 17 6046
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
imp 6044 6051
imp 6052 89
imp 6053 89
imp 6034 6054
imp 6055 89
imp 6056 89
imp 252 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
* 1 589
* 6066 5
= 6067 132
imp 6068 89
imp 6065 6069
imp 6070 89
spec 6003 6066 1919
* 117 1239
s 6073
+ 6074 1
= 6075 5975
imp 6076 89
all 6077
imp 6078 89
+ 5980 6073
= 17 6080
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
imp 6079 6085
imp 6086 89
imp 6087 89
imp 5972 6088
imp 6089 89
imp 6090 89
imp 252 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 2081 6099
imp 870 2202
all 6101
all 6102
* 117 1583
s 6104
+ 6105 1
= 6106 879
imp 6107 89
all 6108
imp 6109 89
+ 884 6104
= 17 6111
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
imp 6110 6116
imp 6117 89
imp 6118 89
imp 6103 6119
imp 6120 89
imp 6121 89
imp 252 6122
imp 6123 89
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 3200 6130
all 6131
spec 907 589 1919
spec 6132 17 6133
spec 6100 1 6134
mp 1664 6135 1919
mp 6065 1919 6136
* 835 17
= 6138 1
* 589 64
* 5 17
* 596 6141
= 6142 1
* 589 117
= 6142 2091
refl 6140
law 6146
subst 6145 64 117 1919 6147
subst 6143 6144 132 1919 6148
* 1 927
= 1 6142
* 1 5812
* 596 17
* 5 6153
= 6154 59
* 1 596
= 2091 6156
spec 66 589 1919
spec 6157 5 6158
refl 6152
law 6160
subst 6155 5812 927 6159 6161
* 835 1
* 5 2091
= 6163 6164
spec 86 1 1919
spec 85 589 6166
spec 6165 5 6167
* 1623 5
* 596 5
* 6170 17
= 6171 1369
spec 6157 1 6158
refl 6169
law 6174
subst 6172 1623 6066 6173 6175
= 1 6171
* 6170 1
* 596 59
= 6178 6179
* 767 5
* 6181 1
* 767 59
= 6182 6183
all 6184
spec 86 589 1919
spec 6185 1 6186
spec 6180 5 6187
subst 6177 6169 6140 6188 6175
subst 6143 6169 6067 6176 6189
subst 6143 6067 6152 6168 6190
subst 6143 6152 6150 6162 6191
subst 6151 6140 6150 6192 6147
subst 6139 6152 6150 6162 6168
subst 6139 6150 6140 6193 6194
subst 6139 6140 132 6149 6195
mp 6068 6137 6196
intro 6197
mp 6071 6072 6198
intro 6199
mp 6005 1919 6200
mp 2090 1919 1919
= 272 1
= 2091 0
refl 117
law 6205
subst 1888 117 0 1919 6206
mul0 589
law 6208
subst 6204 0 117 6207 6209
* 596 132
= 1 6211
refl 6144
law 6213
subst 6212 6144 132 1919 6214
subst 6203 6144 0 6210 6215
mp 1518 1919 6216
intro 6217
mp 1377 6202 6218
intro 6219
intro 6220
mp 6007 6201 6221
intro 6222
mp 6010 6027 6223
intro 6224
mp 6013 6022 6225
intro 6226
mp 6016 6017 6227
intro 6228
mp 5961 5962 6229
intro 6230
intro 6231
mp 1270 1919 1919
intro 6233
intro 6234
mp 3495 1919 6235
intro 6236
dne 6237
mp 1270 6232 6238
intro 6239
mp 1664 1919 1919
intro 6241
intro 6242
mp 3495 1919 6243
intro 6244
dne 6245
mp 1664 6240 6246
intro 6247
mp 3496 6248 1919
mp 5907 1919 6249
intro 6250
gen 6251
mp 3498 1919 6252
intro 6253
dne 6254
intro 6255
mp 3501 1919 1919
intro 6257
intro 6258
mp 3503 1919 6259
intro 6260
dne 6261
mp 3501 6256 6262
intro 6263
mp 3499 1919 1919
intro 6265
intro 6266
mp 3503 1919 6267
intro 6268
dne 6269
mp 3499 6264 6270
intro 6271
mp 3504 1919 1919
intro 6273
intro 6274
mp 3506 1919 6275
intro 6276
dne 6277
mp 3504 6272 6278
intro 6279
mp 3506 1919 4641
intro 6281
dne 6282
mp 1407 6280 6283
intro 6284
mp 3507 1919 1919
intro 6286
intro 6287
mp 3509 1919 6288
intro 6289
dne 6290
mp 3507 6285 6291
intro 6292
mp 1649 1919 1919
intro 6294
intro 6295
mp 3509 1919 6296
intro 6297
dne 6298
mp 1649 6293 6299
intro 6300
mp 3510 6301 1919
mp 5885 1919 6302
intro 6303
gen 6304
mp 3512 1919 6305
intro 6306
dne 6307
mp 5882 1919 6308
intro 6309
gen 6310
mp 5497 5879 6311
intro 6312
dne 6313
mp 5694 1919 6314
intro 6315
gen 6316
mp 920 1919 6317
intro 6318
dne 6319
mp 4952 1919 6320
intro 6321
mp 1722 5691 6322
intro 6323
dne 6324
mp 4952 1919 6325
intro 6326
mp 196 1919 1919
intro 6328
dne 6329
intro 6330
intro 6331
mp 5643 5678 6332
intro 6333
mp 5646 5655 6334
intro 6335
mp 5649 5654 6336
intro 6337
mp 5652 5653 6338
intro 6339
mp 5631 5632 6340
intro 6341
mp 4952 1919 6342
intro 6343
mp 197 6327 6344
intro 6345
dne 6346
mp 4952 1919 6347
intro 6348
= 237 51
imp 6350 89
all 6351
imp 6352 89
spec 186 51 1919
imp 712 4829
imp 1417 6355
imp 113 4829
imp 1704 6357
all 6358
spec 130 236 1919
spec 6359 17 6360
spec 6356 51 6361
mp 1474 6362 1919
mp 1715 6363 1919
mp 6353 6354 6364
intro 6365
dne 6366
intro 6367
intro 6368
mp 5643 5678 6369
intro 6370
mp 5646 5655 6371
intro 6372
mp 5649 5654 6373
intro 6374
mp 5652 5653 6375
intro 6376
mp 5631 5632 6377
intro 6378
mp 4952 1919 6379
intro 6380
mp 5594 6349 6381
intro 6382
dne 6383
intro 6384
= 7 132
imp 6386 89
all 6387
imp 6388 89
imp 6389 5697
spec 6390 1 1919
imp 126 191
imp 817 6392
spec 5581 5 5582
spec 6393 17 6394
mp 456 6395 1919
= 742 6
imp 6397 89
all 6398
imp 6399 89
imp 6400 126
spec 345 5 1919
spec 6401 17 6402
mp 663 6403 1919
mp 452 6396 6404
mp 500 6391 6405
intro 6406
gen 6407
mp 5551 6385 6408
intro 6409
gen 6410
intro 6411
gen 6412
mp 5560 5593 6413
mp 5540 5557 6414
gen 6415
mp 1470 5537 6416
intro 6417
* 638 17
+ 6419 1
= 6420 153
imp 6421 89
all 6422
imp 6423 89
= 1451 6419
imp 6425 89
all 6426
imp 6427 89
* 640 117
= 1130 6429
imp 6430 89
all 6431
imp 6432 89
+ 6429 1
= 6434 5
imp 6435 89
all 6436
imp 6437 89
= 1130 5
imp 6439 89
all 6440
imp 6441 89
imp 6438 6442
imp 6433 6443
* 589 132
s 6445
+ 6446 1
= 6447 17
imp 6448 89
all 6449
imp 6450 89
= 6447 5
imp 6452 89
all 6453
imp 6454 89
imp 113 6455
imp 6451 6456
all 6457
s 153
spec 130 6459 1919
spec 6458 5215 6460
spec 6444 70 6461
+ 151 51
+ 6463 1
= 6464 6419
imp 6465 89
all 6466
imp 6467 89
= 1451 6463
imp 6469 89
all 6470
imp 6471 89
+ 1128 51
= 1130 6473
imp 6474 89
all 6475
imp 6476 89
+ 6473 1
= 6478 5
imp 6479 89
all 6480
imp 6481 89
imp 6482 6442
imp 6477 6483
+ 153 51
spec 6458 6485 6460
spec 6484 5215 6486
= 6459 6485
= 1450 1
imp 6489 6442
spec 115 6459 1919
spec 6490 6485 6491
* 5 117
+ 51 6493
= 1 6463
= 6463 1
+ 6493 51
* 17 132
+ 6498 1
+ 1 6498
= 6499 6500
spec 15 6493 1919
spec 6501 51 6502
= 6463 5732
= 1418 3850
spec 66 117 1919
spec 6505 5 6506
refl 6485
law 6508
subst 6504 153 6493 6507 6509
subst 6496 6497 6494 6503 6510
subst 6495 6485 6494 6511 6509
s 6493
+ 6498 51
= 1 6514
= 6514 1
+ 6493 0
s 6517
+ 6498 0
s 6519
= 6520 198
add0 6493
law 6522
refl 6518
law 6524
subst 6521 6517 6493 6523 6525
addS 6493 0
law 6527
subst 6516 6518 6513 6526 6528
refl 6497
law 6530
subst 6515 6497 6513 6529 6531
= 1450 198
refl 6459
law 6534
subst 6533 153 6493 6507 6535
subst 6489 6513 6497 6532 6536
subst 6489 6497 6494 6503 6537
subst 6489 6494 6485 6512 6538
mp 6488 6492 6539
mp 6472 6487 6540
+ 151 17
+ 6542 1
= 6543 6419
imp 6544 89
all 6545
imp 6546 89
= 6464 6542
imp 6548 89
all 6549
imp 6550 89
+ 1128 117
= 6478 6552
imp 6553 89
all 6554
imp 6555 89
+ 6552 1
= 6557 5
imp 6558 89
all 6559
imp 6560 89
imp 6561 6482
imp 6556 6562
+ 6445 51
+ 6564 1
= 6565 17
imp 6566 89
all 6567
imp 6568 89
= 6565 5
imp 6570 89
all 6571
imp 6572 89
imp 113 6573
imp 6569 6574
all 6575
+ 153 5
spec 130 6485 1919
spec 6576 6577 6578
spec 6563 5215 6579
= 152 151
imp 6581 89
all 6582
imp 6583 89
+ 1128 1
= 6585 1128
imp 6586 89
all 6587
imp 6588 89
+ 1128 5
= 6478 6590
imp 6591 89
all 6592
imp 6593 89
imp 322 6594
imp 6589 6595
+ 6445 1
= 6597 6445
imp 6598 89
all 6599
imp 6600 89
+ 6445 17
+ 6602 1
+ 6445 5
= 6603 6604
imp 6605 89
all 6606
imp 6607 89
imp 113 6608
imp 6601 6609
all 6610
* 596 272
+ 6612 1
= 6613 117
imp 6614 89
all 6615
imp 6616 89
+ 6612 17
+ 6618 1
= 6619 140
imp 6620 89
all 6621
imp 6622 89
imp 113 6623
imp 6617 6624
all 6625
all 6626
spec 149 153 1919
spec 6627 153 6628
spec 6611 51 6629
spec 6596 5 6630
spec 97 153 1919
mp 6584 6631 6632
mp 318 6633 1919
mp 6551 6580 6634
= 6577 5215
= 6542 1
imp 6637 6561
spec 115 6577 1919
spec 6638 5215 6639
+ 5 6493
= 1 6419
= 6419 1
+ 51 117
* 6644 5
+ 51 132
* 6646 17
= 6647 1
+ 238 153
+ 5709 151
= 6650 1
+ 5 153
+ 17 151
= 6653 25
refl 6652
law 6655
subst 6654 153 6493 6507 6656
+ 1 151
= 6650 6658
spec 56 5 1919
refl 6649
law 6661
subst 6659 238 5 6660 6662
subst 6651 6652 6641 6657 6663
* 6646 1
+ 55 1418
= 6665 6666
+ 51 5
* 6668 1
+ 55 59
= 6669 6670
all 6671
spec 80 51 1919
spec 6672 117 6673
spec 6667 5 6674
subst 6648 6649 6641 6664 6675
= 6419 1369
= 638 1
+ 117 51
+ 1 132
= 133 6680
spec 15 117 1919
spec 6681 51 6682
+ 132 51
= 1 6684
= 6684 1
+ 117 0
s 6687
+ 132 0
s 6689
= 6690 198
add0 117
law 6692
refl 6688
law 6694
subst 6691 6687 117 6693 6695
addS 117 0
law 6697
subst 6686 6688 376 6696 6698
refl 6679
law 6700
subst 6685 6679 376 6699 6701
subst 6678 6679 6644 6683 6702
refl 5215
law 6704
subst 6677 376 6644 6703 6705
subst 6643 6645 6641 6676 6706
subst 6642 5215 6641 6707 6705
+ 6493 5
spec 6501 5 6502
= 6542 42
refl 6577
law 6712
subst 6711 153 6493 6507 6713
subst 6637 6709 6641 6710 6714
subst 6637 6641 5215 6708 6715
mp 6636 6640 6716
mp 6547 6635 6717
mp 6468 6541 6718
mp 6428 6462 6719
= 2793 132
imp 6721 89
all 6722
imp 6723 89
= 6434 5765
imp 6725 89
all 6726
imp 6727 89
imp 126 6728
imp 6724 6729
+ 866 1
= 6731 272
imp 6732 89
all 6733
imp 6734 89
* 866 17
+ 6736 1
= 6737 5804
imp 6738 89
all 6739
imp 6740 89
imp 113 6741
imp 6735 6742
all 6743
+ 1286 1
= 6745 117
imp 6746 89
all 6747
imp 6748 89
* 1286 17
+ 6750 1
= 6751 153
imp 6752 89
all 6753
imp 6754 89
imp 113 6755
imp 6749 6756
all 6757
all 6758
spec 162 376 1919
spec 6759 17 6760
spec 6744 5 6761
spec 6730 1 6762
mp 1449 6763 1919
mp 113 6764 1919
mp 6424 6720 6765
intro 6766
intro 6767
intro 6768
gen 6769
gen 6770
gen 6771
gen 6772
mp 1462 6418 6773
intro 6774
mp 1417 1919 1919
mp 1224 6776 1919
intro 6777
mp 1425 6778 4620
intro 6779
mp 1413 6780 4628
intro 6781
mp 1428 6782 4636
intro 6783
mp 1407 6784 4644
intro 6785
mp 1431 6786 4652
intro 6787
mp 1406 6788 4660
intro 6789
mp 1434 6790 1919
intro 6791
intro 6792
intro 6793
gen 6794
gen 6795
gen 6796
gen 6797
mp 1445 6775 6798
intro 6799
intro 4814
gen 6801
intro 6802
gen 6803
gen 6804
gen 6805
gen 6806
mp 1440 6800 6807
intro 6808
= 6141 132
imp 1344 1189
imp 6811 89
imp 6812 89
imp 252 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
imp 1789 2875
imp 6822 89
imp 6823 89
imp 252 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
imp 1800 109
imp 6832 6833
imp 3275 2945
imp 6835 89
imp 6836 89
imp 252 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 3286 109
imp 6845 6846
all 6847
imp 2255 1072
imp 6849 89
imp 6850 89
imp 252 6851
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
imp 2266 109
imp 6859 6860
all 6861
all 6862
spec 1088 272 1919
spec 6863 117 6864
spec 6848 1 6865
spec 6834 5 6866
mp 1368 6867 1919
mp 6821 6868 1919
subst 1801 1 5 6869 1919
intro 6870
mp 1370 1919 1919
intro 6872
intro 6873
mp 1372 1919 6874
intro 6875
dne 6876
mp 1370 6871 6877
intro 6878
mp 1368 1919 1919
intro 6880
intro 6881
mp 1372 1919 6882
intro 6883
dne 6884
mp 1368 6879 6885
intro 6886
mp 1373 6887 1919
mp 6810 1919 6888
intro 6889
gen 6890
mp 1375 1919 6891
intro 6892
dne 6893
intro 6894
mp 1384 1919 1919
intro 6896
intro 6897
mp 1386 1919 6898
intro 6899
dne 6900
mp 1384 6895 6901
intro 6902
mp 1376 1919 1919
intro 6904
intro 6905
mp 1386 1919 6906
intro 6907
dne 6908
mp 1376 6903 6909
intro 6910
mp 1387 1919 1919
intro 6912
intro 6913
mp 1389 1919 6914
intro 6915
dne 6916
mp 1387 6911 6917
intro 6918
mp 1341 1919 1919
intro 6920
intro 6921
mp 1389 1919 6922
intro 6923
dne 6924
mp 1341 6919 6925
intro 6926
mp 1390 1919 1919
intro 6928
intro 6929
mp 1392 1919 6930
intro 6931
dne 6932
mp 1390 6927 6933
intro 6934
mp 1339 1919 1919
intro 6936
intro 6937
mp 1392 1919 6938
intro 6939
dne 6940
mp 1339 6935 6941
intro 6942
mp 1393 6943 1919
intro 6944
intro 6945
gen 6946
gen 6947
gen 6948
gen 6949
gen 6950
mp 1400 6809 6951
intro 6952
imp 1269 89
all 6954
imp 760 1599
all 6956
all 6957
imp 6958 854
imp 6959 89
imp 6960 89
imp 252 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
spec 912 132 1919
spec 6972 5 6973
* 17 596
* 6975 1
= 6976 272
imp 6977 89
all 6978
imp 6979 89
* 17 117
= 6976 6981
imp 6982 89
all 6983
imp 6984 89
* 117 767
* 6986 1
= 6987 153
imp 6988 89
all 6989
imp 6990 89
imp 6991 2230
imp 1224 6992
* 151 1
= 6994 5765
imp 6995 89
all 6996
imp 6997 89
imp 6998 917
imp 1377 6999
all 7000
spec 1233 5 1919
spec 7001 589 7002
spec 6993 17 7003
subst 1705 5 0 1919 4507
spec 49 17 1919
subst 4510 0 5 7005 7006
= 1 6981
refl 6141
law 7009
subst 7008 6141 132 1919 7010
subst 6203 6141 0 7007 7011
mp 1518 1919 7012
intro 7013
mp 1565 7004 7014
= 6987 5
imp 7016 89
all 7017
imp 7018 89
subst 7019 132 6141 7011 1919
mp 6985 7015 7020
mp 3801 1919 7021
intro 7022
= 6976 5
imp 7024 89
all 7025
imp 7026 89
= 6987 17
imp 7028 89
all 7029
imp 7030 89
imp 917 7019
imp 7031 7032
* 132 800
* 7034 1
= 7035 17
imp 7036 89
all 7037
imp 7038 89
= 7035 5
imp 7040 89
all 7041
imp 7042 89
imp 917 7043
imp 7039 7044
all 7045
spec 925 927 1919
spec 7046 1 7047
spec 7033 132 7048
imp 5969 1599
all 7050
all 7051
s 7034
+ 7053 1
= 7054 5975
imp 7055 89
all 7056
imp 7057 89
+ 5980 7034
= 17 7059
imp 7060 89
all 7061
imp 7062 89
imp 7063 89
imp 7058 7064
imp 7065 89
imp 7066 89
imp 7052 7067
imp 7068 89
imp 7069 89
imp 252 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
all 7076
imp 7077 89
= 639 589
imp 7079 89
all 7080
imp 7081 89
= 2793 596
imp 7083 89
all 7084
imp 7085 89
imp 5914 2067
all 7087
all 7088
* 272 1239
s 7090
+ 7091 1
= 7092 5920
imp 7093 89
all 7094
imp 7095 89
+ 5925 7090
= 17 7097
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
imp 7096 7102
imp 7103 89
imp 7104 89
imp 7089 7105
imp 7106 89
imp 7107 89
imp 252 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
imp 2852 7019
imp 7116 7117
imp 7086 7118
= 6731 767
imp 7120 89
all 7121
imp 7122 89
= 174 2894
imp 7124 89
all 7125
imp 7126 89
imp 7127 2202
all 7128
all 7129
s 2711
* 7131 5
s 7132
= 639 7133
imp 7134 89
all 7135
imp 7136 89
* 1 7133
+ 7138 132
= 17 7139
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
imp 7137 7144
imp 7145 89
imp 7146 89
imp 7130 7147
imp 7148 89
imp 7149 89
imp 252 7150
imp 7151 89
imp 7152 89
all 7153
imp 7154 89
imp 7155 89
all 7156
imp 7157 89
imp 7158 2922
imp 7123 7159
all 7160
= 174 3062
imp 7162 89
all 7163
imp 7164 89
imp 7165 2331
all 7166
all 7167
s 2825
* 7169 5
s 7170
= 639 7171
imp 7172 89
all 7173
imp 7174 89
* 1 7171
+ 7176 132
= 17 7177
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
imp 7175 7182
imp 7183 89
imp 7184 89
imp 7168 7185
imp 7186 89
imp 7187 89
imp 252 7188
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
imp 7196 2957
imp 6749 7197
all 7198
all 7199
spec 3012 376 3013
spec 7200 272 7201
spec 7161 927 7202
spec 7119 1 7203
= 1577 132
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
spec 4240 117 4241
mp 7209 7210 1919
mp 7082 7204 7211
imp 1602 1189
imp 7213 89
imp 7214 89
imp 252 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
all 7221
imp 7222 89
= 6075 5920
imp 7224 89
all 7225
imp 7226 89
+ 5925 6073
= 17 7228
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
imp 7227 7233
imp 7234 89
imp 7235 89
imp 7089 7236
imp 7237 89
imp 7238 89
imp 252 7239
imp 7240 89
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
imp 3829 7247
spec 6132 117 6133
spec 7248 5 7249
mp 7223 7250 1919
mp 7078 7212 7251
mp 2738 7252 1919
mp 7027 7049 7253
spec 5392 1 1919
mp 2738 7255 1919
mp 445 7254 7256
mp 6980 7023 7257
intro 7258
imp 3829 1801
spec 7260 5 1919
mp 7223 7261 1919
mp 6810 7259 7262
mp 89 1919 7263
intro 7264
gen 7265
mp 2740 2759 7266
intro 7267
dne 7268
mp 89 1919 7269
intro 7270
gen 7271
mp 6955 6974 7272
intro 7273
dne 7274
intro 7275
dne 7276
intro 7277
mp 1320 1919 7278
imp 1613 89
all 7280
spec 2757 17 2758
spec 923 132 2772
imp 2710 2945
imp 7284 89
imp 7285 89
imp 252 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
= 2044 272
imp 7295 89
all 7296
imp 7297 89
= 2793 2827
imp 7299 89
all 7300
imp 7301 89
+ 2832 272
= 17 7303
imp 7304 89
all 7305
imp 7306 89
imp 7307 89
imp 7302 7308
imp 7309 89
imp 7310 89
imp 2824 7311
imp 7312 89
imp 7313 89
imp 252 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
all 7320
imp 7321 89
imp 3829 921
imp 7322 7323
imp 7298 7324
= 2179 589
imp 7326 89
all 7327
imp 7328 89
= 639 2896
imp 7330 89
all 7331
imp 7332 89
+ 2901 132
= 17 7334
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
imp 7333 7339
imp 7340 89
imp 7341 89
imp 2893 7342
imp 7343 89
imp 7344 89
imp 252 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
imp 5093 917
imp 7353 7354
imp 7329 7355
all 7356
= 2309 117
imp 7358 89
all 7359
imp 7360 89
= 639 3064
imp 7362 89
all 7363
imp 7364 89
+ 3069 132
= 17 7366
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
imp 7365 7371
imp 7372 89
imp 7373 89
imp 3061 7374
imp 7375 89
imp 7376 89
imp 252 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
imp 7385 2957
imp 7361 7386
all 7387
all 7388
spec 3012 272 3013
spec 7389 117 7390
spec 7357 5 7391
spec 7325 1 7392
mp 7208 7393 1919
mp 7294 7394 1919
mp 1613 7395 1919
mp 917 7283 7396
spec 443 17 1919
spec 7260 1 1919
mp 1613 7399 1919
mp 1370 7398 7400
intro 7401
mp 445 7397 7402
mp 5266 1919 7403
intro 7404
gen 7405
mp 7281 7282 7406
intro 7407
dne 7408
intro 7409
gen 7410
intro 7411
mp 1321 7279 7412
intro 7413
intro 7414
intro 7415
intro 7416
intro 7417
gen 7418
gen 7419
gen 7420
gen 7421
gen 7422
mp 1333 6953 7423
intro 7424
spec 333 1 1919
= 132 198
imp 7427 89
all 7428
spec 203 117 1919
mp 1377 7430 1919
= 153 17
* 153 198
= 7433 225
* 151 198
* 117 198
= 7435 7436
= 151 117
imp 7437 7438
* 1128 198
= 7440 226
= 1128 5
imp 7441 7442
all 7443
spec 234 153 1919
spec 7444 17 7445
spec 7439 1 7446
= 6994 331
* 151 272
= 7449 1
* 132 117
* 7451 5
* 272 132
* 7453 17
= 7454 1
* 1 272
= 1273 7456
spec 66 132 1919
spec 7457 17 7458
subst 7455 151 6498 7459 1919
* 117 132
* 5 7461
= 1 7454
* 7461 5
* 132 272
* 7465 17
= 7466 1
* 5 132
* 117 7468
* 17 272
* 132 7470
= 7471 1
* 6493 132
* 6498 1
* 17 1418
= 7474 7475
* 153 1
* 117 59
= 7477 7478
all 7479
spec 86 5 1919
spec 7480 117 7481
spec 7476 132 7482
* 153 132
= 7449 7456
refl 7484
law 7486
subst 7485 153 6493 6507 7487
= 1 7449
* 132 70
= 6994 7490
* 5804 1
* 272 59
= 7492 7493
all 7494
spec 86 117 1919
spec 7495 5 7496
spec 7491 132 7497
subst 7489 7484 7469 7498 7487
subst 7472 7484 7473 7488 7499
subst 7472 7473 7462 7483 7500
* 117 5765
* 132 5775
= 7503 1418
spec 7457 5 7458
refl 7502
law 7506
subst 7504 5765 7468 7505 7507
* 7465 1
* 132 1273
= 7509 7510
spec 7495 132 7496
spec 7511 5 7512
subst 7467 7502 7469 7508 7513
subst 7467 7469 7462 7501 7514
= 7454 1369
spec 7457 117 7458
refl 7452
law 7518
subst 7516 7451 7461 7517 7519
subst 7455 7464 7462 7515 7520
subst 7463 7452 7462 7521 7519
subst 7450 7473 7462 7483 7488
subst 7450 7462 7452 7522 7523
subst 7450 7452 6498 7460 7524
subst 7448 132 198 1919 7525
mp 7434 7447 7526
mp 7432 1919 7527
intro 7528
gen 7529
mp 7429 7431 7530
intro 7531
dne 7532
mp 914 7426 7533
intro 7534
mp 335 1919 7535
intro 7536
gen 7537
mp 1228 1919 7538
intro 7539
dne 7540
intro 7541
intro 7542
gen 7543
gen 7544
gen 7545
mp 1234 7425 7546
intro 7547
spec 2757 1 2758
= 1418 117
imp 7550 89
all 7551
imp 7552 89
= 2793 1288
imp 7554 89
all 7555
imp 7556 89
+ 1293 272
= 17 7558
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
imp 7557 7563
imp 7564 89
imp 7565 89
imp 1789 7566
imp 7567 89
imp 7568 89
imp 252 7569
imp 7570 89
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
all 7575
imp 7576 89
s 6144
+ 7578 1
= 7579 1288
imp 7580 89
all 7581
imp 7582 89
+ 1293 6144
= 17 7584
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
imp 7583 7589
imp 7590 89
imp 7591 89
imp 1789 7592
imp 7593 89
imp 7594 89
imp 252 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
imp 7600 89
all 7601
imp 7602 89
s 6211
+ 7604 1
= 7605 2713
imp 7606 89
all 7607
imp 7608 89
+ 2718 6211
= 17 7610
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
imp 7609 7615
imp 7616 89
imp 7617 89
imp 3275 7618
imp 7619 89
imp 7620 89
imp 252 7621
imp 7622 89
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
all 7627
imp 7628 89
imp 3286 5872
imp 7629 7630
= 639 2827
imp 7632 89
all 7633
imp 7634 89
+ 2832 132
= 17 7636
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
imp 7635 7641
imp 7642 89
imp 7643 89
imp 3296 7644
imp 7645 89
imp 7646 89
imp 252 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
all 7653
imp 7654 89
imp 3307 109
imp 7655 7656
all 7657
imp 2384 1072
imp 7659 89
imp 7660 89
imp 252 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
imp 2395 109
imp 7669 7670
all 7671
all 7672
spec 1088 589 1919
spec 7673 132 7674
spec 7658 331 7675
spec 7631 17 7676
imp 588 2067
all 7678
all 7679
= 7605 5216
imp 7681 89
all 7682
imp 7683 89
+ 5221 6211
= 17 7685
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
imp 7684 7690
imp 7691 89
imp 7692 89
imp 7680 7693
imp 7694 89
imp 7695 89
imp 252 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
+ 1583 596
= 174 7705
imp 7706 89
all 7707
imp 7708 89
imp 7709 2067
all 7710
all 7711
* 596 117
s 7713
+ 7714 1
+ 800 272
s 7716
* 7717 5
s 7718
= 7715 7719
imp 7720 89
all 7721
imp 7722 89
* 1 7719
+ 7724 7713
= 17 7725
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
imp 7723 7730
imp 7731 89
imp 7732 89
imp 7712 7733
imp 7734 89
imp 7735 89
imp 252 7736
imp 7737 89
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
imp 2133 7744
+ 2051 589
= 174 7746
imp 7747 89
all 7748
imp 7749 89
imp 7750 2202
all 7751
all 7752
* 767 117
s 7754
+ 7755 1
+ 1239 132
s 7757
* 7758 5
s 7759
= 7756 7760
imp 7761 89
all 7762
imp 7763 89
* 1 7760
+ 7765 7754
= 17 7766
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
imp 7764 7771
imp 7772 89
imp 7773 89
imp 7753 7774
imp 7775 89
imp 7776 89
imp 252 7777
imp 7778 89
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
imp 3200 7785
all 7786
= 6731 2713
imp 7788 89
all 7789
imp 7790 89
+ 2718 589
= 17 7792
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
imp 7791 7797
imp 7798 89
imp 7799 89
imp 2710 7800
imp 7801 89
imp 7802 89
imp 252 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 760 2331
all 7812
all 7813
imp 7814 854
imp 7815 89
imp 7816 89
imp 252 7817
imp 7818 89
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
+ 2186 589
= 174 7826
imp 7827 89
all 7828
imp 7829 89
imp 7830 2331
all 7831
all 7832
+ 1583 132
s 7834
* 7835 5
s 7836
= 1130 7837
imp 7838 89
all 7839
imp 7840 89
* 1 7837
+ 7842 1128
= 17 7843
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
imp 7841 7848
imp 7849 89
imp 7850 89
imp 7833 7851
imp 7852 89
imp 7853 89
imp 252 7854
imp 7855 89
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
all 7860
imp 7861 89
imp 7825 7862
all 7863
all 7864
imp 2852 7865
imp 760 2978
all 7867
all 7868
imp 7869 854
imp 7870 89
imp 7871 89
imp 252 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
all 7878
imp 7879 89
imp 1124 2978
all 7881
all 7882
imp 7883 1148
imp 7884 89
imp 7885 89
imp 252 7886
imp 7887 89
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
all 7892
imp 7893 89
imp 7880 7894
all 7895
all 7896
imp 3200 7897
all 7898
spec 1165 589 1919
spec 7899 272 7900
spec 7866 117 7901
mp 7811 7902 1919
spec 7787 5 7903
spec 7745 1 7904
mp 6969 7905 1919
subst 7704 552 132 1919 7906
mp 7603 7677 7907
mp 7577 7908 1919
= 331 331
= 1418 5765
imp 7911 89
spec 7912 1 1919
mp 7910 7913 5859
intro 7914
subst 1277 331 17 7909 7915
mp 7553 1919 7916
intro 7917
gen 7918
mp 6971 7549 7919
intro 7920
dne 7921
mp 335 1919 7922
intro 7923
gen 7924
mp 136 1919 7925
intro 7926
dne 7927
intro 7928
intro 7929
intro 7930
gen 7931
gen 7932
gen 7933
gen 7934
gen 7935
mp 1222 7548 7936
intro 7937
imp 870 1105
all 7939
all 7940
imp 7941 986
imp 7942 89
imp 7943 89
imp 252 7944
imp 7945 89
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
all 7950
imp 7951 89
+ 767 866
= 174 7953
imp 7954 89
all 7955
imp 7956 89
imp 7957 1105
all 7958
all 7959
+ 589 638
s 7961
* 7962 5
s 7963
= 1130 7964
imp 7965 89
all 7966
imp 7967 89
* 1 7964
+ 7969 1128
= 17 7970
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
imp 7968 7975
imp 7976 89
imp 7977 89
imp 7960 7978
imp 7979 89
imp 7980 89
imp 252 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
imp 7952 7989
all 7990
imp 1161 7991
all 7992
+ 596 0
= 174 7994
imp 7995 89
all 7996
imp 7997 89
imp 7998 1017
all 7999
all 8000
s 7451
+ 8002 1
+ 272 0
s 8004
* 8005 5
s 8006
= 8003 8007
imp 8008 89
all 8009
imp 8010 89
* 1 8007
+ 8012 7451
= 17 8013
imp 8014 89
all 8015
imp 8016 89
imp 8017 89
imp 8011 8018
imp 8019 89
imp 8020 89
imp 8001 8021
imp 8022 89
imp 8023 89
imp 252 8024
imp 8025 89
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
all 8030
imp 8031 89
imp 5208 8032
all 8033
ind 1161
+ 767 0
= 174 8036
imp 8037 89
all 8038
imp 8039 89
imp 8040 1105
all 8041
all 8042
+ 589 0
s 8044
* 8045 5
s 8046
= 742 8047
imp 8048 89
all 8049
imp 8050 89
* 1 8047
+ 8052 117
= 17 8053
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
imp 8051 8058
imp 8059 89
imp 8060 89
imp 8043 8061
imp 8062 89
imp 8063 89
imp 252 8064
imp 8065 89
imp 8066 89
all 8067
imp 8068 89
imp 8069 89
all 8070
imp 8071 89
= 1 69
= 70 17
imp 5610 970
spec 972 117 1919
spec 8075 1 8076
mp 5208 8077 1919
subst 4830 1 51 8078 4998
spec 53 5 1919
subst 8074 51 1 8079 8080
refl 59
law 8082
subst 8073 59 5 8081 8083
imp 588 1105
all 8085
all 8086
= 2793 5216
imp 8088 89
all 8089
imp 8090 89
+ 5221 272
= 17 8092
imp 8093 89
all 8094
imp 8095 89
imp 8096 89
imp 8091 8097
imp 8098 89
imp 8099 89
imp 8087 8100
imp 8101 89
imp 8102 89
imp 252 8103
imp 8104 89
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
+ 17 0
= 1 6687
add0 17
law 8114
refl 8112
law 8116
subst 8113 8112 17 8115 8117
subst 8111 17 8112 8118 1919
subst 8072 5 59 8084 8119
intro 8120
gen 8121
mp 8034 8035 8122
= 5 7456
imp 8124 89
imp 1269 8125
imp 8126 89
imp 8127 89
all 8128
imp 6031 1255
all 8130
all 8131
= 742 6040
imp 8133 89
all 8134
imp 8135 89
+ 6045 117
= 17 8137
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
imp 8136 8142
imp 8143 89
imp 8144 89
imp 8132 8145
imp 8146 89
imp 8147 89
imp 252 8148
imp 8149 89
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
all 8154
imp 8155 89
= 5 6066
imp 8157 89
imp 1613 8158
imp 8159 89
imp 8160 89
all 8161
imp 8162 89
imp 8156 8163
imp 870 1599
all 8165
all 8166
imp 8167 986
imp 8168 89
imp 8169 89
imp 252 8170
imp 8171 89
imp 8172 89
all 8173
imp 8174 89
imp 8175 89
all 8176
imp 8177 89
= 5 6156
imp 8179 89
imp 2133 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 8178 8185
all 8186
spec 1058 132 1919
spec 8187 5 8188
spec 8164 1 8189
mp 7952 8190 1919
+ 800 1286
= 174 8192
imp 8193 89
all 8194
imp 8195 89
imp 8196 1255
all 8197
all 8198
+ 596 640
s 8200
* 8201 5
s 8202
= 6447 8203
imp 8204 89
all 8205
imp 8206 89
* 1 8203
+ 8208 6445
= 17 8209
imp 8210 89
all 8211
imp 8212 89
imp 8213 89
imp 8207 8214
imp 8215 89
imp 8216 89
imp 8199 8217
imp 8218 89
imp 8219 89
imp 252 8220
imp 8221 89
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
all 8226
imp 8227 89
+ 1239 2711
= 174 8229
imp 8230 89
all 8231
imp 8232 89
imp 8233 1599
all 8234
all 8235
s 7953
* 8237 5
s 8238
= 742 8239
imp 8240 89
all 8241
imp 8242 89
* 1 8239
+ 8244 117
= 17 8245
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
imp 8243 8250
imp 8251 89
imp 8252 89
imp 8236 8253
imp 8254 89
imp 8255 89
imp 252 8256
imp 8257 89
imp 8258 89
all 8259
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
* 331 272
* 5765 589
= 8266 1
* 117 7456
* 132 927
= 8269 1418
subst 1705 5 7456 1919 4507
refl 8268
law 8272
subst 8270 7456 5 8271 8273
* 1 874
= 1 8269
= 8269 1
* 1048 272
* 7468 1
* 5 1418
= 8279 8280
spec 85 117 6166
spec 8281 272 8282
= 8266 6066
spec 6505 1 6506
refl 8265
law 8286
subst 8284 331 1048 8285 8287
= 1 8266
* 5765 1
* 132 59
= 8290 8291
spec 7495 1 7496
spec 8292 272 8293
subst 8289 8265 8268 8294 8287
subst 8277 8265 8278 8288 8295
subst 8277 8278 8275 8283 8296
subst 8276 8268 8275 8297 8273
subst 8267 8278 8275 8283 8288
subst 8267 8275 8268 8298 8299
subst 8267 8268 153 8274 8300
imp 588 1599
all 8302
all 8303
* 6211 800
s 8305
+ 8306 1
= 8307 5216
imp 8308 89
all 8309
imp 8310 89
+ 5221 8305
= 17 8312
imp 8313 89
all 8314
imp 8315 89
imp 8316 89
imp 8311 8317
imp 8318 89
imp 8319 89
imp 8304 8320
imp 8321 89
imp 8322 89
imp 252 8323
imp 8324 89
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
all 8329
imp 8330 89
s 138
+ 132 173
+ 272 117
s 8334
= 8335 1
+ 17 132
+ 51 8337
+ 272 376
= 1 8339
= 8339 1
+ 51 17
+ 132 8342
+ 272 6644
= 8344 1
+ 51 138
+ 51 8334
= 8347 309
+ 1 272
= 1334 8349
spec 15 132 1919
spec 8350 17 8351
refl 8346
law 8353
subst 8348 138 8337 8352 8354
+ 272 309
+ 51 1334
= 8356 8357
+ 589 8
+ 5 1577
= 8359 8360
all 8361
spec 34 132 1919
spec 8362 51 8363
spec 8358 17 8364
subst 8345 8346 8338 8355 8365
= 8339 1334
= 376 1
+ 17 51
+ 1 117
= 118 8370
spec 15 17 1919
spec 8371 51 8372
= 1 6679
= 6679 1
s 8112
= 6688 198
refl 8376
law 8378
subst 8377 8112 17 8115 8379
addS 17 0
law 8381
subst 8375 8376 173 8380 8382
refl 8369
law 8384
subst 8374 8369 173 8383 8385
subst 8368 8369 8342 8373 8386
refl 8333
law 8388
subst 8367 173 8342 8387 8389
subst 8341 8343 8338 8366 8390
subst 8340 8333 8338 8391 8389
+ 8337 51
+ 117 272
+ 8394 51
= 8395 1
+ 17 6646
+ 117 309
+ 51 118
= 8398 8399
+ 132 8
+ 5 133
= 8401 8402
all 8403
spec 34 17 1919
spec 8404 51 8405
spec 8400 132 8406
+ 17 6684
+ 272 51
+ 117 8409
= 8410 118
spec 8350 51 8351
refl 8408
law 8413
subst 8411 6684 6646 8412 8414
+ 8394 1
+ 117 1334
= 8416 8417
+ 132 5
+ 8419 1
= 8420 8401
all 8421
spec 23 17 1919
spec 8422 132 8423
spec 8418 51 8424
subst 8396 8408 8397 8415 8425
subst 8396 8397 8338 8407 8426
s 8337
= 1 8395
+ 8337 0
s 8430
+ 8394 0
s 8432
= 8433 198
add0 8337
law 8435
refl 8431
law 8437
subst 8434 8430 8337 8436 8438
addS 8337 0
law 8440
subst 8396 8431 8428 8439 8441
refl 8393
law 8443
subst 8429 8393 8428 8442 8444
= 8335 198
refl 8332
law 8447
subst 8446 138 8337 8352 8448
subst 8336 8428 8393 8445 8449
subst 8336 8393 8338 8427 8450
subst 8336 8338 8333 8392 8451
+ 800 596
= 174 8453
imp 8454 89
all 8455
imp 8456 89
imp 8457 1255
all 8458
all 8459
+ 596 272
s 8461
* 8462 5
s 8463
= 7579 8464
imp 8465 89
all 8466
imp 8467 89
* 1 8464
+ 8469 6144
= 17 8470
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
imp 8468 8475
imp 8476 89
imp 8477 89
imp 8460 8478
imp 8479 89
imp 8480 89
imp 252 8481
imp 8482 89
imp 8483 89
all 8484
imp 8485 89
imp 8486 89
all 8487
imp 8488 89
+ 1239 767
= 174 8490
imp 8491 89
all 8492
imp 8493 89
imp 8494 1599
all 8495
all 8496
s 1120
* 8498 5
s 8499
= 742 8500
imp 8501 89
all 8502
imp 8503 89
* 1 8500
+ 8505 117
= 17 8506
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
imp 8504 8511
imp 8512 89
imp 8513 89
imp 8497 8514
imp 8515 89
imp 8516 89
imp 252 8517
imp 8518 89
imp 8519 89
all 8520
imp 8521 89
imp 8522 89
all 8523
imp 8524 89
s 8490
= 174 8526
imp 8527 89
all 8528
imp 8529 89
imp 8530 1599
all 8531
all 8532
s 8498
* 8534 5
s 8535
= 6037 8536
imp 8537 89
all 8538
imp 8539 89
* 1 8536
+ 8541 6035
= 17 8542
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
imp 8540 8547
imp 8548 89
imp 8549 89
imp 8533 8550
imp 8551 89
imp 8552 89
imp 252 8553
imp 8554 89
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
all 8559
imp 8560 89
imp 8525 8561
imp 870 2067
all 8563
all 8564
= 6075 879
imp 8566 89
all 8567
imp 8568 89
+ 884 6073
= 17 8570
imp 8571 89
all 8572
imp 8573 89
imp 8574 89
imp 8569 8575
imp 8576 89
imp 8577 89
imp 8565 8578
imp 8579 89
imp 8580 89
imp 252 8581
imp 8582 89
imp 8583 89
all 8584
imp 8585 89
imp 8586 89
all 8587
imp 8588 89
imp 2754 8589
all 8590
spec 907 272 1919
spec 8591 138 8592
spec 8562 331 8593
= 7715 8500
imp 8595 89
all 8596
imp 8597 89
+ 8505 7713
= 17 8599
imp 8600 89
all 8601
imp 8602 89
imp 8603 89
imp 8598 8604
imp 8605 89
imp 8606 89
imp 8497 8607
imp 8608 89
imp 8609 89
imp 252 8610
imp 8611 89
imp 8612 89
all 8613
imp 8614 89
imp 8615 89
all 8616
imp 8617 89
imp 1613 8618
spec 8619 1 1919
mp 1269 8620 1919
mp 8489 8594 8621
subst 8331 8332 8333 8452 8622
subst 8264 8265 153 8301 8623
intro 8624
mp 8124 1919 1919
intro 8626
intro 8627
mp 8126 1919 8628
intro 8629
dne 8630
mp 8124 8625 8631
intro 8632
mp 1269 1919 1919
intro 8634
intro 8635
mp 8126 1919 8636
intro 8637
dne 8638
mp 1269 8633 8639
intro 8640
mp 8127 8641 1919
mp 8228 1919 8642
intro 8643
gen 8644
mp 8129 8191 8645
intro 8646
dne 8647
intro 8648
gen 8649
intro 8650
gen 8651
mp 7993 8123 8652
intro 8653
gen 8654
gen 8655
gen 8656
mp 1166 7938 8657
intro 8658
imp 6031 1017
all 8660
all 8661
= 639 6040
imp 8663 89
all 8664
imp 8665 89
+ 6045 132
= 17 8667
imp 8668 89
all 8669
imp 8670 89
imp 8671 89
imp 8666 8672
imp 8673 89
imp 8674 89
imp 8662 8675
imp 8676 89
imp 8677 89
imp 252 8678
imp 8679 89
imp 8680 89
all 8681
imp 8682 89
imp 8683 89
all 8684
imp 8685 89
imp 8662 8145
imp 8687 89
imp 8688 89
imp 252 8689
imp 8690 89
imp 8691 89
all 8692
imp 8693 89
imp 8694 89
all 8695
imp 8696 89
imp 8697 109
imp 8686 8698
all 8699
all 8700
imp 1087 8701
all 8702
= 639 239
imp 8704 89
all 8705
imp 8706 89
+ 244 132
= 17 8708
imp 8709 89
all 8710
imp 8711 89
imp 8712 89
imp 8707 8713
imp 8714 89
imp 8715 89
imp 4846 8716
imp 8717 89
imp 8718 89
imp 252 8719
imp 8720 89
imp 8721 89
all 8722
imp 8723 89
imp 8724 89
all 8725
imp 8726 89
imp 4857 109
imp 8727 8728
all 8729
all 8730
ind 1087
mp 4857 5211 1919
subst 4830 1 51 8733 4998
spec 5209 5 5210
mp 8727 8735 1919
subst 4986 51 1 8734 8736
intro 8737
intro 8738
gen 8739
gen 8740
mp 8731 8732 8741
= 17 3850
imp 8743 89
imp 1530 8744
imp 8745 89
imp 8746 89
all 8747
imp 5969 1105
all 8749
all 8750
imp 8751 5989
imp 8752 89
imp 8753 89
imp 252 8754
imp 8755 89
imp 8756 89
all 8757
imp 8758 89
imp 8759 89
all 8760
imp 8761 89
imp 1313 8125
imp 8763 89
imp 8764 89
all 8765
imp 8766 89
imp 8762 8767
imp 870 1255
all 8769
all 8770
imp 8771 986
imp 8772 89
imp 8773 89
imp 252 8774
imp 8775 89
imp 8776 89
all 8777
imp 8778 89
imp 8779 89
all 8780
imp 8781 89
imp 1664 8158
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
imp 8782 8787
all 8788
spec 1058 117 1919
spec 8789 17 8790
spec 8768 5 8791
mp 8686 8792 1919
= 17 7456
imp 8794 89
imp 1313 8795
imp 8796 89
imp 8797 89
all 8798
= 639 5975
imp 8800 89
all 8801
imp 8802 89
+ 5980 132
= 17 8804
imp 8805 89
all 8806
imp 8807 89
imp 8808 89
imp 8803 8809
imp 8810 89
imp 8811 89
imp 8751 8812
imp 8813 89
imp 8814 89
imp 252 8815
imp 8816 89
imp 8817 89
all 8818
imp 8819 89
imp 8820 89
all 8821
imp 8822 89
imp 5914 1255
all 8824
all 8825
imp 8826 5934
imp 8827 89
imp 8828 89
imp 252 8829
imp 8830 89
imp 8831 89
all 8832
imp 8833 89
imp 8834 89
all 8835
imp 8836 89
imp 2738 8158
imp 8838 89
imp 8839 89
all 8840
imp 8841 89
imp 8837 8842
spec 8187 117 8188
spec 8843 5 8844
mp 8823 8845 1919
* 17 589
= 8847 1
mp 8794 1919 1919
intro 8849
intro 8850
mp 8796 1919 8851
intro 8852
dne 8853
refl 17
law 8855
subst 1510 17 7456 8854 8856
= 8847 6066
imp 1285 2875
imp 8859 89
imp 8860 89
imp 252 8861
imp 8862 89
imp 8863 89
all 8864
imp 8865 89
imp 8866 89
all 8867
imp 8868 89
= 2793 2713
imp 8870 89
all 8871
imp 8872 89
+ 2718 272
= 17 8874
imp 8875 89
all 8876
imp 8877 89
imp 8878 89
imp 8873 8879
imp 8880 89
imp 8881 89
imp 2710 8882
imp 8883 89
imp 8884 89
imp 252 8885
imp 8886 89
imp 8887 89
all 8888
imp 8889 89
imp 8890 89
all 8891
imp 8892 89
imp 2738 4986
imp 8893 8894
imp 2824 7644
imp 8896 89
imp 8897 89
imp 252 8898
imp 8899 89
imp 8900 89
all 8901
imp 8902 89
imp 8903 89
all 8904
imp 8905 89
imp 2852 109
imp 8906 8907
all 8908
spec 8909 5 1919
spec 8895 1 8910
= 117 273
imp 8912 89
imp 8869 8913
mp 8869 1919 1919
intro 8915
intro 8916
mp 8914 1919 8917
intro 8918
dne 8919
mp 8869 8911 8920
mp 1313 1919 1919
intro 8922
intro 8923
mp 8796 1919 8924
intro 8925
dne 8926
mp 1313 8921 8927
refl 273
law 8929
subst 8858 5 1 8928 8930
subst 8848 7456 17 8857 8931
mp 8912 1919 1919
intro 8933
intro 8934
mp 8914 1919 8935
intro 8936
dne 8937
subst 4143 273 17 8932 8938
mp 3765 1919 8939
intro 8940
gen 8941
mp 8799 8846 8942
intro 8943
dne 8944
mp 37 1919 8945
intro 8946
gen 8947
mp 8748 8793 8948
intro 8949
dne 8950
intro 8951
intro 8952
gen 8953
gen 8954
intro 8955
gen 8956
mp 8703 8742 8957
gen 8958
mp 1089 8659 8959
intro 8960
imp 8748 89
= 117 7456
imp 8963 89
imp 1313 8964
imp 8965 89
imp 8966 89
all 8967
imp 8968 89
* 640 17
s 8970
= 7 8971
imp 8972 89
all 8973
imp 8974 89
* 1 8971
+ 8976 5
= 117 8977
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
imp 8975 8982
imp 8983 89
imp 8984 89
all 8985
= 272 264
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
imp 262 8991
imp 8992 89
imp 8993 89
all 8994
imp 8995 89
all 8996
spec 413 5 1919
spec 8997 1 8998
spec 411 117 8999
= 132 6066
imp 9001 89
imp 2738 9002
imp 9003 89
imp 9004 89
all 9005
imp 9006 89
spec 9005 1 1919
= 132 245
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
imp 243 9013
imp 9014 89
= 589 264
imp 9016 89
all 9017
imp 9018 89
imp 9019 89
imp 262 9020
imp 9021 89
= 589 1097
imp 9023 89
all 9024
imp 9025 89
imp 9026 89
imp 1096 9027
imp 9028 89
imp 9022 9029
imp 1170 9030
all 9031
all 9032
= 174 1175
imp 9034 89
all 9035
imp 9036 89
+ 1180 17
= 132 9038
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
imp 9037 9043
imp 9044 89
imp 9045 89
imp 9033 9046
imp 9047 89
imp 9048 89
imp 9015 9049
imp 9050 89
imp 9051 89
all 9052
imp 9053 89
spec 1311 17 1919
= 237 5710
imp 9056 89
all 9057
imp 9058 89
* 1 5710
+ 9060 51
= 117 9061
imp 9062 89
all 9063
imp 9064 89
imp 9065 89
imp 9059 9066
imp 9067 89
* 276 132
s 9069
= 1004 9070
imp 9071 89
all 9072
imp 9073 89
* 1 9070
+ 9075 1002
= 272 9076
imp 9077 89
all 9078
imp 9079 89
imp 9080 89
imp 9074 9081
imp 9082 89
imp 824 9083
imp 1001 9084
all 9085
all 9086
imp 9087 8985
imp 9088 89
imp 9089 89
imp 9068 9090
imp 9091 89
spec 9052 5 1919
mp 9068 1919 1919
= 742 2711
imp 9095 89
all 9096
imp 9097 89
= 7 461
imp 9099 89
all 9100
imp 9101 89
* 1 461
+ 9103 5
= 589 9104
imp 9105 89
all 9106
imp 9107 89
imp 9108 89
imp 9102 9109
imp 9110 89
s 376
* 9112 272
s 9113
= 1092 9114
imp 9115 89
all 9116
imp 9117 89
* 1 9114
+ 9119 1090
= 589 9120
imp 9121 89
all 9122
imp 9123 89
imp 9124 89
imp 9118 9125
imp 9126 89
imp 9111 9127
imp 9098 9128
* 276 589
s 9130
= 1242 9131
imp 9132 89
all 9133
imp 9134 89
* 1 9131
+ 9136 1240
= 596 9137
imp 9138 89
all 9139
imp 9140 89
imp 9141 89
imp 9135 9142
imp 9143 89
imp 605 9144
imp 5914 9145
all 9146
spec 9147 5 1919
spec 9129 1 9148
= 2044 1286
imp 9150 89
all 9151
imp 9152 89
= 742 767
imp 9154 89
all 9155
imp 9156 89
= 2179 5
imp 9158 89
all 9159
imp 9160 89
imp 9161 5578
imp 9157 9162
= 639 17
imp 9164 89
all 9165
imp 9166 89
= 639 5
imp 9168 89
all 9169
imp 9170 89
imp 113 9171
imp 9167 9172
all 9173
spec 130 6 1919
spec 9174 589 9175
spec 9163 866 9176
mp 1001 9177 1919
spec 107 589 1919
mp 9153 9178 9179
mp 6031 9149 9180
mp 824 9181 1919
intro 9182
intro 9183
gen 9184
gen 9185
mp 9087 1919 9186
mp 8984 9187 1919
intro 9188
mp 9089 9094 9189
intro 9190
mp 9092 9093 9191
intro 9192
mp 9054 9055 9193
intro 9194
mp 1313 1919 9195
* 6038 17
s 9197
= 929 9198
imp 9199 89
all 9200
imp 9201 89
* 1 9198
+ 9203 927
= 117 9204
imp 9205 89
all 9206
imp 9207 89
imp 9208 89
imp 9202 9209
imp 9210 89
= 639 9198
imp 9212 89
all 9213
imp 9214 89
+ 9203 132
= 117 9216
imp 9217 89
all 9218
imp 9219 89
imp 9220 89
imp 9215 9221
imp 9222 89
* 5973 117
s 9224
= 2793 9225
imp 9226 89
all 9227
imp 9228 89
* 1 9225
+ 9230 272
= 132 9231
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
imp 9229 9236
imp 9237 89
= 7 9225
imp 9239 89
all 9240
imp 9241 89
+ 9230 5
= 132 9243
imp 9244 89
all 9245
imp 9246 89
imp 9247 89
imp 9242 9248
imp 9249 89
imp 9250 4143
imp 9238 9251
* 5918 132
s 9253
= 174 9254
imp 9255 89
all 9256
imp 9257 89
* 1 9254
+ 9259 17
= 272 9260
imp 9261 89
all 9262
imp 9263 89
imp 9264 89
imp 9258 9265
imp 9266 89
= 7 9254
imp 9268 89
all 9269
imp 9270 89
+ 9259 5
= 272 9272
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
imp 9271 9277
imp 9278 89
imp 9279 109
imp 9267 9280
all 9281
= 174 461
imp 9283 89
all 9284
imp 9285 89
+ 9103 17
= 589 9287
imp 9288 89
all 9289
imp 9290 89
imp 9291 89
imp 9286 9292
imp 9293 89
imp 9111 109
imp 9294 9295
all 9296
all 9297
= 596 539
imp 9299 89
all 9300
imp 9301 89
imp 9302 89
imp 537 9303
imp 9304 89
= 596 694
imp 9306 89
all 9307
imp 9308 89
imp 9309 89
imp 693 9310
imp 9311 89
imp 9312 109
imp 9305 9313
all 9314
all 9315
all 9316
spec 707 17 1919
spec 9317 5 9318
spec 9298 638 9319
spec 9282 117 9320
spec 9252 7456 9321
mp 9223 9322 1919
= 2793 640
imp 9324 89
all 9325
imp 9326 89
= 6731 866
imp 9328 89
all 9329
imp 9330 89
* 866 117
s 9332
= 7 9333
imp 9334 89
all 9335
imp 9336 89
* 1 9333
+ 9338 5
= 132 9339
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
imp 9337 9344
imp 9345 89
= 837 9225
imp 9347 89
all 9348
imp 9349 89
+ 9230 835
= 132 9351
imp 9352 89
all 9353
imp 9354 89
imp 9355 89
imp 9350 9356
imp 9357 89
imp 9346 9358
imp 9331 9359
imp 6031 9084
all 9361
spec 9362 132 1919
spec 9360 1 9363
spec 97 638 1919
mp 9327 9364 9365
mp 8984 9366 1919
mp 9211 9323 9367
mp 8963 9196 9368
intro 9369
mp 8966 9008 9370
intro 9371
mp 9007 1919 9372
intro 9373
gen 9374
mp 8986 9000 9375
intro 9376
dne 9377
intro 9378
mp 985 1919 1919
intro 9380
intro 9381
mp 987 1919 9382
intro 9383
dne 9384
mp 985 9379 9385
intro 9386
mp 873 1919 1919
intro 9388
intro 9389
mp 987 1919 9390
intro 9391
dne 9392
mp 873 9387 9393
intro 9394
mp 988 1919 1919
intro 9396
intro 9397
mp 990 1919 9398
intro 9399
dne 9400
mp 988 9395 9401
intro 9402
mp 252 1919 1919
intro 9404
intro 9405
mp 990 1919 9406
intro 9407
dne 9408
mp 252 9403 9409
intro 9410
mp 991 9411 1919
mp 8969 1919 9412
intro 9413
gen 9414
mp 993 1919 9415
intro 9416
dne 9417
mp 8962 1919 9418
intro 9419
gen 9420
mp 996 1919 9421
intro 9422
dne 9423
intro 9424
gen 9425
gen 9426
gen 9427
mp 1059 8961 9428
intro 9429
= 5 51
= 17 51
= 639 5710
imp 9433 89
all 9434
imp 9435 89
+ 9060 132
= 117 9437
imp 9438 89
all 9439
imp 9440 89
imp 9441 89
imp 9436 9442
imp 9443 89
= 7 5710
imp 9445 89
all 9446
imp 9447 89
+ 9060 5
= 117 9449
imp 9450 89
all 9451
imp 9452 89
imp 9453 89
imp 9448 9454
imp 9455 89
= 117 1
imp 9456 9457
imp 9444 9458
= 174 5788
imp 9460 89
all 9461
imp 9462 89
* 1 5788
+ 9464 17
= 132 9465
imp 9466 89
all 9467
imp 9468 89
imp 9469 89
imp 9463 9470
imp 9471 89
= 7 5788
imp 9473 89
all 9474
imp 9475 89
+ 9464 5
= 132 9477
imp 9478 89
all 9479
imp 9480 89
imp 9481 89
imp 9476 9482
imp 9483 89
imp 9484 109
imp 9472 9485
all 9486
= 589 539
imp 9488 89
all 9489
imp 9490 89
imp 9491 89
imp 537 9492
imp 9493 89
= 589 694
imp 9495 89
all 9496
imp 9497 89
imp 9498 89
imp 693 9499
imp 9500 89
imp 9501 109
imp 9494 9502
all 9503
all 9504
all 9505
spec 707 5 1919
spec 9506 1 9507
spec 705 0 9508
spec 9487 17 9509
spec 9459 51 9510
mp 957 9511 1919
mp 252 9512 1919
intro 9513
mp 957 1919 1919
intro 9515
intro 9516
mp 959 1919 9517
intro 9518
dne 9519
mp 957 9514 9520
intro 9521
mp 945 1919 1919
intro 9523
intro 9524
mp 959 1919 9525
intro 9526
dne 9527
mp 945 9522 9528
intro 9529
mp 960 1919 1919
intro 9531
intro 9532
mp 962 1919 9533
intro 9534
dne 9535
mp 960 9530 9536
intro 9537
mp 962 1919 9406
intro 9539
dne 9540
mp 252 9538 9541
intro 9542
mp 963 9543 1919
mp 9432 1919 9544
intro 9545
gen 9546
mp 965 1919 9547
intro 9548
dne 9549
mp 9431 1919 9550
intro 9551
gen 9552
mp 968 1919 9553
intro 9554
dne 9555
intro 9556
gen 9557
gen 9558
mp 973 9430 9559
intro 9560
= 1273 117
imp 9562 89
all 9563
imp 9564 89
= 8291 17
spec 9563 59 1919
* 272 69
= 9568 1
* 5775 5
= 9570 1
= 9570 64
refl 8290
law 9573
subst 9572 5765 117 1919 9574
subst 9571 331 17 1919 9575
= 1 9570
* 5775 1
* 272 70
= 9578 9579
* 5812 1
* 589 59
= 9581 9582
all 9583
spec 86 132 1919
spec 9584 5 9585
spec 9580 1 9586
subst 9577 8290 8291 9587 9574
subst 9569 8290 17 9576 9588
mp 9566 9567 9589
intro 9590
mp 9565 1919 9591
intro 9592
gen 9593
mp 334 1919 9594
intro 9595
dne 9596
mp 2767 1919 9597
intro 9598
gen 9599
mp 334 1919 9600
intro 9601
dne 9602
intro 9603
intro 9604
gen 9605
gen 9606
gen 9607
mp 926 9561 9608
intro 9609
imp 997 89
all 9611
imp 9612 89
imp 911 9613
all 9614
imp 969 89
all 9616
imp 9617 89
ind 911
spec 9616 51 1919
spec 307 1 1919
mp 307 9620 9621
intro 9622
mp 9618 9619 9623
imp 8697 89
all 9625
imp 9626 89
spec 9625 1369 1919
* 117 589
s 9629
+ 9630 1
= 9631 6040
imp 9632 89
all 9633
imp 9634 89
+ 6045 9629
= 17 9636
imp 9637 89
all 9638
imp 9639 89
imp 9640 89
imp 9635 9641
imp 9642 89
imp 9643 89
imp 8662 9644
imp 9645 89
imp 9646 89
imp 252 9647
imp 9648 89
imp 9649 89
all 9650
imp 9651 89
imp 9652 89
all 9653
imp 9654 89
imp 1047 9655
* 117 596
s 9657
+ 9658 1
= 9659 879
imp 9660 89
all 9661
imp 9662 89
+ 884 9657
= 17 9664
imp 9665 89
all 9666
imp 9667 89
imp 9668 89
imp 9663 9669
imp 9670 89
imp 9671 89
imp 7941 9672
imp 9673 89
imp 9674 89
imp 252 9675
imp 9676 89
imp 9677 89
all 9678
imp 9679 89
imp 9680 89
all 9681
imp 9682 89
imp 1119 9683
all 9684
spec 907 17 1919
spec 9685 5 9686
spec 9656 1 9687
mp 865 9688 1919
mp 904 9628 9689
intro 9690
mp 9627 1919 9691
intro 9692
gen 9693
mp 910 1919 9694
intro 9695
dne 9696
intro 9697
gen 9698
mp 9615 9624 9699
gen 9700
mp 913 9610 9701
intro 9702
* 132 589
s 9704
+ 9705 1
= 9706 6040
imp 9707 89
all 9708
imp 9709 89
+ 6045 9704
= 17 9711
imp 9712 89
all 9713
imp 9714 89
imp 9715 89
imp 9710 9716
imp 9717 89
imp 9718 89
imp 8662 9719
imp 9720 89
imp 9721 89
imp 252 9722
imp 9723 89
imp 9724 89
all 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
* 272 596
s 9731
+ 9732 1
= 9733 5975
imp 9734 89
all 9735
imp 9736 89
+ 5980 9731
= 17 9738
imp 9739 89
all 9740
imp 9741 89
imp 9742 89
imp 9737 9743
imp 9744 89
imp 9745 89
imp 8751 9746
imp 9747 89
imp 9748 89
imp 252 9749
imp 9750 89
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
all 9755
imp 9756 89
= 7 458
imp 9758 89
all 9759
imp 9760 89
* 1 458
+ 9762 5
= 589 9763
imp 9764 89
all 9765
imp 9766 89
imp 9767 89
imp 9761 9768
imp 9769 89
imp 9770 271
imp 5969 9771
all 9772
all 9773
imp 9774 89
imp 9745 9775
imp 9776 89
imp 9777 89
all 9778
imp 9779 89
imp 9780 89
all 9781
imp 605 271
imp 5914 9783
all 9784
all 9785
imp 9786 89
imp 5933 9787
imp 9788 89
imp 9789 89
all 9790
imp 9791 89
imp 9792 89
all 9793
imp 9794 89
= 800 769
imp 9796 89
all 9797
imp 9798 89
imp 9799 89
imp 766 9800
imp 9801 89
imp 9802 271
imp 760 9803
all 9804
all 9805
imp 9806 89
imp 756 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
all 9815
all 9816
spec 792 5 1919
spec 9817 1 9818
spec 790 376 9819
spec 9795 6498 9820
* 589 767
s 9822
+ 9823 1
= 9824 5920
imp 9825 89
all 9826
imp 9827 89
+ 5925 9822
= 17 9829
imp 9830 89
all 9831
imp 9832 89
imp 9833 89
imp 9828 9834
imp 9835 89
imp 9836 89
imp 8826 9837
imp 9838 89
imp 9839 89
imp 252 9840
imp 9841 89
imp 9842 89
all 9843
imp 9844 89
imp 9845 89
all 9846
imp 9847 89
imp 7127 1599
all 9849
all 9850
* 596 800
s 9852
+ 9853 1
= 9854 7133
imp 9855 89
all 9856
imp 9857 89
+ 7138 9852
= 17 9859
imp 9860 89
all 9861
imp 9862 89
imp 9863 89
imp 9858 9864
imp 9865 89
imp 9866 89
imp 9851 9867
imp 9868 89
imp 9869 89
imp 252 9870
imp 9871 89
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
all 9876
imp 9877 89
= 117 245
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
imp 243 9883
imp 9884 89
= 272 1247
imp 9886 89
all 9887
imp 9888 89
imp 9889 89
imp 1246 9890
imp 9891 89
imp 8993 9892
imp 5914 9893
all 9894
all 9895
= 117 9829
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
imp 9828 9901
imp 9902 89
imp 9903 89
imp 9896 9904
imp 9905 89
imp 9906 89
imp 9885 9907
imp 9908 89
imp 9909 89
all 9910
imp 9911 89
spec 9876 5 1919
spec 9910 1 1919
= 237 5788
imp 9915 89
all 9916
imp 9917 89
+ 9464 51
= 132 9919
imp 9920 89
all 9921
imp 9922 89
imp 9923 89
imp 9918 9924
imp 9925 89
= 309 866
imp 9927 89
all 9928
imp 9929 89
= 309 1286
imp 9931 89
all 9932
imp 9933 89
* 51 132
s 9935
= 7 9936
imp 9937 89
all 9938
imp 9939 89
* 1 9936
+ 9941 5
= 272 9942
imp 9943 89
all 9944
imp 9945 89
imp 9946 89
imp 9940 9947
imp 9948 89
imp 9949 9456
imp 9934 9950
spec 9773 0 1919
spec 9951 51 9952
spec 313 272 1919
mp 9930 9953 9954
mp 9926 9955 1919
mp 252 1919 9956
= 5 596
imp 9958 89
* 276 272
s 9960
= 1092 9961
imp 9962 89
all 9963
imp 9964 89
* 1 9961
+ 9966 1090
= 589 9967
imp 9968 89
all 9969
imp 9970 89
imp 9971 89
imp 9965 9972
imp 9973 89
+ 276 1
= 9975 2711
imp 9976 89
all 9977
imp 9978 89
+ 9112 1
= 9980 2825
imp 9981 89
all 9982
imp 9983 89
* 9112 589
s 9985
= 7 9986
imp 9987 89
all 9988
imp 9989 89
* 1 9986
+ 9991 5
= 596 9992
imp 9993 89
all 9994
imp 9995 89
imp 9996 89
imp 9990 9997
imp 9998 89
* 9112 132
s 10000
= 7 10001
imp 10002 89
all 10003
imp 10004 89
* 1 10001
+ 10006 5
= 272 10007
imp 10008 89
all 10009
imp 10010 89
imp 10011 89
imp 10005 10012
imp 10013 89
imp 9999 10014
imp 9984 10015
* 1 767
imp 776 9770
imp 7127 10018
all 10019
spec 10020 6 1919
spec 10016 10017 10021
= 9980 6
imp 10023 89
all 10024
imp 10025 89
imp 5578 10026
spec 180 6 1919
spec 10027 596 10028
mp 1170 10029 1919
mp 9979 10022 10030
= 742 800
imp 10032 89
all 10033
imp 10034 89
* 376 589
s 10036
= 7 10037
imp 10038 89
all 10039
imp 10040 89
* 1 10037
+ 10042 5
= 596 10043
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
imp 10041 10048
imp 10049 89
= 1242 9986
imp 10051 89
all 10052
imp 10053 89
+ 9991 1240
= 596 10055
imp 10056 89
all 10057
imp 10058 89
imp 10059 89
imp 10054 10060
imp 10061 89
imp 10050 10062
imp 10035 10063
* 276 596
s 10065
= 1586 10066
imp 10067 89
all 10068
imp 10069 89
* 1 10066
+ 10071 1584
= 767 10072
imp 10073 89
all 10074
imp 10075 89
imp 10076 89
imp 10070 10077
imp 10078 89
imp 776 10079
imp 2707 10080
all 10081
spec 10082 5 1919
spec 10064 1 10083
mp 1170 10084 1919
all 10020
imp 7165 810
all 10087
all 10088
= 742 2825
imp 10090 89
all 10091
imp 10092 89
imp 701 10050
imp 10093 10094
imp 10089 10095
s 2051
= 174 10097
imp 10098 89
all 10099
imp 10100 89
* 173 800
s 10102
= 7 10103
imp 10104 89
all 10105
imp 10106 89
* 1 10103
+ 10108 5
= 1239 10109
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
imp 10107 10114
imp 10115 89
imp 10116 776
imp 10101 10117
all 10118
all 10119
imp 9770 776
imp 7127 10121
imp 10120 10122
all 10123
* 173 1239
s 10125
= 7 10126
imp 10127 89
all 10128
imp 10129 89
* 1 10126
+ 10131 5
= 1583 10132
imp 10133 89
all 10134
imp 10135 89
imp 10136 89
imp 10130 10137
imp 10138 89
imp 10139 809
imp 588 10140
all 10141
all 10142
imp 605 809
imp 817 10144
imp 10143 10145
all 10146
all 10147
* 173 1583
s 10149
= 7 10150
imp 10151 89
all 10152
imp 10153 89
* 1 10150
+ 10155 5
= 2051 10156
imp 10157 89
all 10158
imp 10159 89
imp 10160 89
imp 10154 10161
imp 10162 89
= 1239 598
imp 10164 89
all 10165
imp 10166 89
imp 10167 89
imp 595 10168
imp 10169 89
imp 10163 10170
imp 588 10171
all 10172
all 10173
= 767 720
imp 10175 89
all 10176
imp 10177 89
imp 10178 89
imp 718 10179
imp 10180 89
imp 10181 10116
imp 817 10182
imp 10174 10183
all 10184
all 10185
all 10186
* 173 2051
s 10188
= 7 10189
imp 10190 89
all 10191
imp 10192 89
* 1 10189
+ 10194 5
= 2186 10195
imp 10196 89
all 10197
imp 10198 89
imp 10199 89
imp 10193 10200
imp 10201 89
imp 10202 605
imp 588 10203
all 10204
all 10205
imp 824 10139
imp 817 10207
imp 10206 10208
all 10209
all 10210
all 10211
all 10212
= 2315 802
imp 10214 89
all 10215
imp 10216 89
imp 10217 89
imp 799 10218
imp 10219 89
imp 10220 605
imp 588 10221
all 10222
all 10223
= 2051 598
imp 10225 89
all 10226
imp 10227 89
imp 10228 89
imp 595 10229
imp 10230 89
imp 824 10231
imp 817 10232
imp 10224 10233
all 10234
all 10235
all 10236
all 10237
all 10238
spec 833 272 1919
spec 10239 132 10240
spec 10213 117 10241
spec 10187 17 10242
spec 10148 1286 10243
spec 10124 5 10244
spec 10096 1 10245
mp 10086 10246 1919
mp 5969 10247 1919
mp 271 10248 1919
mp 9770 10085 10249
mp 9974 10031 10250
intro 10251
= 25 767
imp 10253 89
all 10254
imp 10255 89
imp 4986 89
imp 10257 5578
imp 126 10258
spec 215 5 1919
spec 10259 596 10260
spec 6401 596 6402
mp 5969 10262 1919
mp 10256 10261 10263
mp 9959 10264 1919
mp 1170 10252 10265
mp 1104 1919 10266
intro 10267
* 17 1239
s 10269
+ 10270 1
s 6
* 10272 132
s 10273
= 10271 10274
imp 10275 89
all 10276
imp 10277 89
* 1 10274
+ 10279 10269
= 272 10280
imp 10281 89
all 10282
imp 10283 89
imp 10284 89
imp 10278 10285
imp 10286 89
subst 1705 5 596 1919 4507
* 7169 132
s 10289
= 1242 10290
imp 10291 89
all 10292
imp 10293 89
* 1 10290
+ 10295 1240
= 272 10296
imp 10297 89
all 10298
imp 10299 89
imp 10300 89
imp 10294 10301
imp 10302 89
* 2711 117
s 10304
= 7 10305
imp 10306 89
all 10307
imp 10308 89
* 1 10305
+ 10310 5
= 132 10311
imp 10312 89
all 10313
imp 10314 89
imp 10315 89
imp 10309 10316
imp 10317 89
= 6745 10305
imp 10319 89
all 10320
imp 10321 89
+ 10310 596
= 132 10323
imp 10324 89
all 10325
imp 10326 89
imp 10327 89
imp 10322 10328
imp 10329 89
+ 2711 1
* 2825 132
s 10332
= 10331 10333
imp 10334 89
all 10335
imp 10336 89
* 1 10333
+ 10338 767
= 272 10339
imp 10340 89
all 10341
imp 10342 89
imp 10343 89
imp 10337 10344
imp 10345 89
= 7 10333
imp 10347 89
all 10348
imp 10349 89
+ 10338 5
= 272 10351
imp 10352 89
all 10353
imp 10354 89
imp 10355 89
imp 10350 10356
imp 10357 89
= 596 1
imp 10358 10359
imp 10346 10360
* 2894 272
s 10362
= 174 10363
imp 10364 89
all 10365
imp 10366 89
* 1 10363
+ 10368 17
= 589 10369
imp 10370 89
all 10371
imp 10372 89
imp 10373 89
imp 10367 10374
imp 10375 89
= 7 10363
imp 10377 89
all 10378
imp 10379 89
+ 10368 5
= 589 10381
imp 10382 89
all 10383
imp 10384 89
imp 10385 89
imp 10380 10386
imp 10387 89
imp 10388 109
imp 10376 10389
all 10390
= 174 10037
imp 10392 89
all 10393
imp 10394 89
+ 10042 17
= 596 10396
imp 10397 89
all 10398
imp 10399 89
imp 10400 89
imp 10395 10401
imp 10402 89
imp 10050 109
imp 10403 10404
all 10405
all 10406
= 767 539
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
imp 537 10412
imp 10413 89
= 767 694
imp 10415 89
all 10416
imp 10417 89
imp 10418 89
imp 693 10419
imp 10420 89
imp 10421 109
imp 10414 10422
all 10423
all 10424
all 10425
spec 707 117 1919
spec 10426 17 10427
spec 10407 596 10428
spec 10391 589 10429
spec 10361 1 10430
* 2711 272
s 10432
= 6745 10433
imp 10434 89
all 10435
imp 10436 89
* 1 10433
+ 10438 596
= 589 10439
imp 10440 89
all 10441
imp 10442 89
imp 10443 89
imp 10437 10444
imp 10445 89
= 10331 2711
imp 10447 89
all 10448
imp 10449 89
+ 2825 1
= 10451 2825
imp 10452 89
all 10453
imp 10454 89
* 2825 589
s 10456
= 7 10457
imp 10458 89
all 10459
imp 10460 89
* 1 10457
+ 10462 5
= 596 10463
imp 10464 89
all 10465
imp 10466 89
imp 10467 89
imp 10461 10468
imp 10469 89
imp 10470 10358
imp 10455 10471
spec 10020 596 1919
spec 10472 589 10473
spec 97 1286 1919
mp 10450 10474 10475
mp 10446 10476 1919
mp 10330 10431 10477
= 174 502
imp 10479 89
all 10480
imp 10481 89
* 1 502
+ 10483 17
= 272 10484
imp 10485 89
all 10486
imp 10487 89
imp 10488 89
imp 10482 10489
imp 10490 89
subst 10491 5 596 1919 1919
mp 10318 10478 10492
subst 10303 589 1 10493 1919
subst 10287 596 5 10288 10494
mp 1104 1919 10495
intro 10496
mp 9959 10268 10497
intro 10498
dne 10499
intro 10500
intro 10501
gen 10502
gen 10503
mp 8751 1919 10504
mp 9745 10505 1919
intro 10506
mp 9748 9957 10507
intro 10508
mp 9751 9914 10509
intro 10510
mp 9912 9913 10511
intro 10512
intro 10513
mp 9774 1919 1919
intro 10515
intro 10516
mp 9776 1919 10517
intro 10518
dne 10519
mp 9774 10514 10520
intro 10521
mp 9745 1919 1919
intro 10523
intro 10524
mp 9776 1919 10525
intro 10526
dne 10527
mp 9745 10522 10528
intro 10529
mp 9777 10530 1919
mp 9878 1919 10531
intro 10532
gen 10533
mp 9779 1919 10534
intro 10535
dne 10536
mp 9848 1919 10537
intro 10538
gen 10539
mp 9782 9821 10540
intro 10541
dne 10542
intro 10543
mp 756 1919 1919
intro 10545
intro 10546
mp 855 1919 10547
intro 10548
dne 10549
mp 756 10544 10550
intro 10551
mp 853 1919 1919
intro 10553
intro 10554
mp 855 1919 10555
intro 10556
dne 10557
mp 853 10552 10558
intro 10559
mp 856 1919 1919
intro 10561
intro 10562
mp 858 1919 10563
intro 10564
dne 10565
mp 856 10560 10566
intro 10567
mp 858 1919 9406
intro 10569
dne 10570
mp 252 10568 10571
intro 10572
mp 859 10573 1919
mp 9757 1919 10574
intro 10575
gen 10576
mp 861 1919 10577
intro 10578
dne 10579
mp 9730 1919 10580
intro 10581
gen 10582
mp 864 1919 10583
intro 10584
dne 10585
intro 10586
gen 10587
gen 10588
gen 10589
mp 908 9703 10590
intro 10591
* 376 596
s 10593
= 7 10594
imp 10595 89
all 10596
imp 10597 89
* 1 10594
+ 10599 5
= 767 10600
imp 10601 89
all 10602
imp 10603 89
imp 10604 89
imp 10598 10605
imp 10606 89
imp 10607 89
all 10608
imp 809 89
all 10610
imp 10611 89
= 1239 264
imp 10613 89
all 10614
imp 10615 89
imp 10616 89
imp 262 10617
imp 10618 89
imp 10619 89
all 10620
imp 10621 89
all 10622
spec 413 589 1919
spec 10623 272 10624
spec 10612 5 10625
= 174 10594
imp 10627 89
all 10628
imp 10629 89
+ 10599 17
= 767 10631
imp 10632 89
all 10633
imp 10634 89
imp 10635 89
imp 10630 10636
imp 10637 89
* 638 767
s 10639
= 7 10640
imp 10641 89
all 10642
imp 10643 89
* 1 10640
+ 10645 5
= 800 10646
imp 10647 89
all 10648
imp 10649 89
imp 10650 89
imp 10644 10651
imp 10652 89
* 638 589
s 10654
= 174 10655
imp 10656 89
all 10657
imp 10658 89
* 1 10655
+ 10660 17
= 596 10661
imp 10662 89
all 10663
imp 10664 89
imp 10665 89
imp 10659 10666
imp 10667 89
= 7 10655
imp 10669 89
all 10670
imp 10671 89
+ 10660 5
= 596 10673
imp 10674 89
all 10675
imp 10676 89
imp 10677 89
imp 10672 10678
imp 10679 89
imp 10680 109
imp 10668 10681
* 640 596
s 10683
= 174 10684
imp 10685 89
all 10686
imp 10687 89
* 1 10684
+ 10689 17
= 767 10690
imp 10691 89
all 10692
imp 10693 89
imp 10694 89
imp 10688 10695
imp 10696 89
= 7 10684
imp 10698 89
all 10699
imp 10700 89
+ 10689 5
= 767 10702
imp 10703 89
all 10704
imp 10705 89
imp 10706 89
imp 10701 10707
imp 10708 89
imp 10709 109
imp 10697 10710
all 10711
* 376 767
s 10713
= 174 10714
imp 10715 89
all 10716
imp 10717 89
* 1 10714
+ 10719 17
= 800 10720
imp 10721 89
all 10722
imp 10723 89
imp 10724 89
imp 10718 10725
imp 10726 89
= 7 10714
imp 10728 89
all 10729
imp 10730 89
+ 10719 5
= 800 10732
imp 10733 89
all 10734
imp 10735 89
imp 10736 89
imp 10731 10737
imp 10738 89
imp 10739 109
imp 10727 10740
all 10741
all 10742
= 1239 539
imp 10744 89
all 10745
imp 10746 89
imp 10747 89
imp 537 10748
imp 10749 89
= 1239 694
imp 10751 89
all 10752
imp 10753 89
imp 10754 89
imp 693 10755
imp 10756 89
imp 10757 109
imp 10750 10758
all 10759
all 10760
all 10761
spec 707 272 1919
spec 10762 132 10763
spec 10743 17 10764
spec 10712 1 10765
spec 10682 5 10766
= 742 132
imp 10768 89
all 10769
imp 10770 89
= 639 272
imp 10772 89
all 10773
imp 10774 89
imp 10653 10680
imp 10775 10776
imp 760 10117
all 10778
spec 10779 17 1919
spec 10777 1 10780
mp 10771 10781 1919
mp 10607 10782 1919
mp 9111 10767 10783
mp 9294 10784 1919
subst 10653 1 5 10785 1919
mp 10638 1919 10786
intro 10787
gen 10788
mp 10609 10626 10789
intro 10790
dne 10791
intro 10792
intro 10793
intro 10794
gen 10795
gen 10796
gen 10797
gen 10798
gen 10799
gen 10800
gen 10801
mp 834 10592 10802
intro 10803
imp 441 361
imp 322 10805
all 10806
+ 272 17
+ 10808 1
= 10809 5
imp 10810 89
all 10811
imp 10812 89
imp 10813 89
imp 10807 10814
imp 10815 89
imp 10816 89
imp 322 10817
imp 10818 89
imp 10819 89
all 10820
+ 589 117
+ 10822 1
= 10823 5
imp 10824 89
all 10825
imp 10826 89
imp 10827 89
imp 364 10828
imp 10829 89
imp 10830 89
imp 322 10831
imp 10832 89
imp 10833 89
all 10834
imp 10835 89
spec 374 118 1919
spec 10836 5 10837
imp 809 271
imp 1001 10839
all 10840
all 10841
imp 10842 89
imp 1071 10843
imp 10844 89
imp 10845 89
all 10846
imp 10847 89
imp 10848 89
all 10849
imp 10850 89
imp 776 727
imp 760 10852
all 10853
all 10854
imp 10855 89
all 10856
imp 4142 361
imp 322 10858
all 10859
= 1577 5
imp 10861 89
all 10862
imp 10863 89
imp 809 727
imp 1001 10865
all 10866
all 10867
imp 10868 89
all 10869
imp 10870 89
imp 10864 10871
imp 10860 10872
imp 322 10873
imp 10116 727
imp 588 10875
all 10876
all 10877
imp 10878 89
all 10879
imp 10880 89
imp 4234 10881
imp 364 10882
imp 322 10883
all 10884
= 1583 598
imp 10886 89
all 10887
imp 10888 89
imp 10889 89
imp 595 10890
imp 10891 89
imp 10892 727
imp 588 10893
all 10894
all 10895
imp 10896 89
all 10897
imp 10898 89
imp 9161 10899
imp 364 10900
imp 322 10901
all 10902
all 10903
spec 740 132 1919
spec 10904 117 10905
spec 10885 17 10906
spec 10874 1 10907
mp 322 10908 1919
mp 10807 10909 1919
= 1334 10808
imp 10911 89
all 10912
imp 10913 89
= 1577 10822
imp 10915 89
all 10916
imp 10917 89
imp 10827 10864
imp 10918 10919
imp 113 4234
imp 4198 10921
all 10922
spec 130 132 1919
spec 10923 8419 10924
spec 10920 1 10925
= 8419 8419
spec 10912 5 1919
refl 8419
law 10929
mp 10927 10928 10930
intro 10931
mp 10914 10926 10932
mp 10813 10933 1919
mp 3613 10910 10934
imp 10116 271
imp 1170 10936
all 10937
all 10938
imp 10939 89
imp 2805 10940
imp 10941 89
imp 10942 89
all 10943
imp 10944 89
imp 10945 89
all 10946
imp 10947 89
s 6429
= 639 10949
imp 10950 89
all 10951
imp 10952 89
* 1 10949
+ 10954 132
= 5 10955
imp 10956 89
all 10957
imp 10958 89
imp 10959 89
imp 10953 10960
imp 10961 89
= 132 9763
imp 10963 89
all 10964
imp 10965 89
imp 10966 89
imp 9761 10967
imp 10968 89
= 117 9763
imp 10970 89
all 10971
imp 10972 89
imp 10973 89
imp 9761 10974
imp 10975 89
imp 10969 10976
imp 1001 10977
all 10978
all 10979
imp 10980 89
imp 10962 10981
imp 10982 89
imp 10983 89
all 10984
imp 4142 493
imp 322 10986
all 10987
= 8 589
imp 10989 89
all 10990
imp 10991 89
imp 10992 574
imp 322 10993
all 10994
* 866 132
s 10996
= 174 10997
imp 10998 89
all 10999
imp 11000 89
* 1 10997
+ 11002 17
= 5 11003
imp 11004 89
all 11005
imp 11006 89
imp 11007 89
imp 11001 11008
imp 11009 89
= 272 598
imp 11011 89
all 11012
imp 11013 89
imp 11014 89
imp 595 11015
imp 11016 89
imp 11017 612
imp 1170 11018
all 11019
all 11020
imp 11021 89
imp 11010 11022
imp 11023 89
imp 11024 89
all 11025
imp 11026 89
imp 357 11027
imp 10995 11028
imp 570 11029
imp 357 445
imp 322 11031
all 11032
= 5 9287
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
imp 9286 11038
imp 11039 89
= 589 769
imp 11041 89
all 11042
imp 11043 89
imp 11044 89
imp 766 11045
imp 11046 89
= 117 769
imp 11048 89
all 11049
imp 11050 89
imp 11051 89
imp 766 11052
imp 11053 89
imp 11047 11054
imp 588 11055
all 11056
all 11057
imp 11058 89
imp 11040 11059
imp 11060 89
imp 11061 89
all 11062
imp 11063 89
imp 441 11064
imp 11033 11065
imp 437 11066
all 11067
spec 628 1 1919
spec 627 5 11069
spec 11068 117 11070
spec 11030 17 11071
mp 318 11072 1919
mp 10988 11073 1919
= 10823 17
imp 11075 89
all 11076
imp 11077 89
= 118 10822
imp 11079 89
all 11080
imp 11081 89
+ 596 132
= 133 11083
imp 11084 89
all 11085
imp 11086 89
+ 11083 1
= 11088 5
imp 11089 89
all 11090
imp 11091 89
imp 11092 712
imp 11087 11093
imp 113 3613
imp 4381 11095
all 11096
spec 130 17 1919
spec 11097 10808 11098
spec 11094 5 11099
+ 17 272
= 11101 10808
spec 11080 272 1919
spec 8371 272 8372
mp 11102 11103 11104
intro 11105
mp 11082 11100 11106
mp 11078 11107 1919
mp 122 11074 11108
= 6731 1288
imp 11110 89
all 11111
imp 11112 89
+ 1293 589
= 17 11114
imp 11115 89
all 11116
imp 11117 89
imp 11118 89
imp 11113 11119
imp 11120 89
imp 10139 271
imp 1282 11122
all 11123
all 11124
imp 11125 89
imp 11121 11126
imp 11127 89
imp 11128 89
all 11129
imp 11130 89
imp 11131 89
all 11132
imp 11133 89
spec 11132 1 1919
imp 809 10976
imp 1001 11136
all 11137
all 11138
imp 11139 89
imp 10962 11140
imp 11141 89
spec 10943 17 1919
mp 10962 1919 1919
= 272 10043
imp 11145 89
all 11146
imp 11147 89
imp 11148 89
imp 10041 11149
imp 11150 89
= 132 10043
imp 11152 89
all 11153
imp 11154 89
imp 11155 89
imp 10041 11156
imp 11157 89
imp 11151 11158
imp 9157 11159
= 272 769
imp 11161 89
all 11162
imp 11163 89
imp 11164 89
imp 766 11165
imp 11166 89
imp 11047 11167
imp 1282 11168
all 11169
spec 11170 5 1919
spec 11160 1 11171
mp 1001 11172 1919
* 376 800
s 11174
= 7 11175
imp 11176 89
all 11177
imp 11178 89
* 1 11175
+ 11180 5
= 1239 11181
imp 11182 89
all 11183
imp 11184 89
imp 11185 89
imp 11179 11186
imp 11187 89
imp 11188 11151
imp 9157 11189
imp 10139 11047
imp 1282 11191
all 11192
spec 11193 5 1919
spec 11190 1 11194
mp 1001 11195 1919
mp 809 11196 1919
mp 10969 11173 11197
intro 11198
intro 11199
gen 11200
gen 11201
mp 11139 11144 11202
intro 11203
mp 11142 11143 11204
intro 11205
mp 10945 11135 11206
intro 11207
intro 11208
mp 10980 1919 1919
intro 11210
intro 11211
mp 10982 1919 11212
intro 11213
dne 11214
mp 10980 11209 11215
intro 11216
intro 11144
intro 11218
mp 10982 1919 11219
intro 11220
dne 11221
mp 10962 11217 11222
intro 11223
mp 10983 11224 1919
mp 11134 1919 11225
intro 11226
gen 11227
mp 10985 11109 11228
intro 11229
dne 11230
mp 10948 1919 11231
intro 11232
gen 11233
mp 10857 10935 11234
intro 11235
dne 11236
intro 11237
mp 10813 1919 1919
intro 11239
intro 11240
mp 10815 1919 11241
intro 11242
dne 11243
mp 10813 11238 11244
intro 11245
mp 10807 1919 1919
intro 11247
intro 11248
mp 10815 1919 11249
intro 11250
dne 11251
mp 10807 11246 11252
intro 11253
mp 10816 1919 1919
intro 11255
intro 11256
mp 10818 1919 11257
intro 11258
dne 11259
mp 10816 11254 11260
intro 11261
mp 322 1919 1919
intro 11263
intro 11264
mp 10818 1919 11265
intro 11266
dne 11267
mp 322 11262 11268
intro 11269
mp 10819 11270 1919
mp 10851 1919 11271
intro 11272
gen 11273
mp 10821 10838 11274
intro 11275
dne 11276
gen 11277
gen 11278
gen 11279
gen 11280
mp 793 10804 11281
intro 11282
= 174 132
imp 11284 89
all 11285
imp 11286 89
imp 776 10976
imp 11287 11288
all 11289
all 11290
imp 11291 89
all 11292
imp 11293 89
imp 357 11294
all 11295
= 25 17
imp 11297 89
all 11298
imp 11299 89
spec 11295 5 1919
spec 97 5 1919
mp 11300 11301 11302
intro 11303
= 174 638
imp 11305 89
all 11306
imp 11307 89
imp 11308 11288
all 11309
all 11310
imp 11311 89
all 11312
imp 11313 89
imp 500 11314
imp 11295 11315
all 11316
= 2 17
imp 11318 89
all 11319
imp 11320 89
imp 256 728
all 11322
all 11323
imp 11324 89
all 11325
imp 11326 89
imp 11321 11327
ind 11295
= 0 264
imp 11330 89
all 11331
imp 11332 89
imp 11333 89
imp 262 11334
imp 11335 89
imp 9770 11336
imp 256 11337
all 11338
all 11339
spec 11325 0 1919
= 174 17
imp 11342 89
all 11343
imp 11344 89
spec 186 5 1919
= 742 0
imp 11347 89
all 11348
imp 11349 89
imp 102 5578
imp 11350 11351
spec 9174 0 9175
spec 11352 5 11353
mp 256 11354 1919
spec 102 5 1919
mp 11321 11355 11356
mp 11345 11346 11357
intro 11358
dne 11359
intro 11360
intro 11361
gen 11362
gen 11363
mp 11340 11341 11364
intro 11365
intro 11366
mp 11328 11329 11367
mp 357 1919 1919
= 174 640
imp 11370 89
all 11371
imp 11372 89
imp 809 612
imp 11373 11374
all 11375
all 11376
imp 11377 89
all 11378
imp 11379 89
imp 10050 89
all 11381
imp 776 89
all 11383
imp 11384 89
= 800 264
imp 11386 89
all 11387
imp 11388 89
imp 11389 89
imp 262 11390
imp 11391 89
imp 11392 89
all 11393
imp 11394 89
all 11395
spec 413 272 1919
spec 11396 132 11397
spec 11385 5 11398
imp 10116 11054
imp 870 11400
all 11401
all 11402
imp 11403 89
all 11404
imp 11405 89
* 638 272
s 11407
= 174 11408
imp 11409 89
all 11410
imp 11411 89
* 1 11408
+ 11413 17
= 5 11414
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
imp 11412 11419
imp 11420 89
imp 11167 11054
imp 760 11422
all 11423
all 11424
imp 11425 89
imp 11421 11426
imp 11427 89
imp 11428 89
all 11429
= 309 272
imp 11431 89
all 11432
imp 11433 89
imp 4142 1569
imp 322 11435
all 11436
* 640 589
s 11438
= 174 11439
imp 11440 89
all 11441
imp 11442 89
* 1 11439
+ 11444 17
= 5 11445
imp 11446 89
all 11447
imp 11448 89
imp 11449 89
imp 11443 11450
imp 11451 89
= 589 802
imp 11453 89
all 11454
imp 11455 89
imp 11456 89
imp 799 11457
imp 11458 89
= 117 802
imp 11460 89
all 11461
imp 11462 89
imp 11463 89
imp 799 11464
imp 11465 89
imp 11459 11466
imp 1001 11467
all 11468
all 11469
imp 11470 89
imp 11452 11471
imp 11472 89
imp 11473 89
all 11474
imp 11475 89
imp 4142 11476
imp 11437 11477
imp 11434 11478
= 309 589
imp 11480 89
all 11481
imp 11482 89
imp 357 2036
imp 322 11484
all 11485
= 5 10631
imp 11487 89
all 11488
imp 11489 89
imp 11490 89
imp 10630 11491
imp 11492 89
= 596 10109
imp 11494 89
all 11495
imp 11496 89
imp 11497 89
imp 10107 11498
imp 11499 89
= 117 10109
imp 11501 89
all 11502
imp 11503 89
imp 11504 89
imp 10107 11505
imp 11506 89
imp 11500 11507
imp 588 11508
all 11509
all 11510
imp 11511 89
imp 11493 11512
imp 11513 89
imp 11514 89
all 11515
imp 11516 89
imp 10992 11517
imp 11486 11518
imp 11483 11519
all 11520
= 767 598
imp 11522 89
all 11523
imp 11524 89
imp 11525 89
imp 595 11526
imp 11527 89
imp 11528 612
imp 588 11529
all 11530
all 11531
imp 11532 89
imp 584 11533
imp 11534 89
imp 11535 89
all 11536
imp 11537 89
imp 357 11538
imp 577 11539
imp 570 11540
all 11541
all 11542
spec 628 5 1919
spec 11543 117 11544
spec 11521 17 11545
spec 11479 1 11546
mp 437 11547 1919
= 8 596
imp 11549 89
all 11550
imp 11551 89
imp 11552 1569
imp 322 11553
spec 11554 1 1919
mp 322 11555 1919
= 25 272
imp 11557 89
all 11558
imp 11559 89
imp 3613 113
imp 11560 11561
spec 130 1 1919
spec 129 117 11563
spec 11562 272 11564
mp 441 11565 1919
mp 3272 11566 1919
mp 10992 11556 11567
intro 11568
intro 11569
gen 11570
mp 448 11548 11571
= 2044 132
imp 11573 89
all 11574
imp 11575 89
imp 9161 113
imp 10256 11577
spec 129 589 11563
spec 11578 117 11579
* 638 596
s 11581
= 7 11582
imp 11583 89
all 11584
imp 11585 89
* 1 11582
+ 11587 5
= 767 11588
imp 11589 89
all 11590
imp 11591 89
imp 11592 89
imp 11586 11593
imp 11594 89
= 8 767
imp 11596 89
all 11597
imp 11598 89
imp 11595 11599
= 8 800
imp 11601 89
all 11602
imp 11603 89
imp 809 11604
all 11605
= 8 1239
imp 11607 89
all 11608
imp 11609 89
imp 10619 11610
all 11611
all 11612
spec 633 589 1919
spec 11613 272 11614
spec 11606 17 11615
spec 11600 1 11616
mp 10050 11617 1919
mp 11552 11580 11618
mp 11576 11619 1919
mp 441 11572 11620
imp 10139 11466
imp 6031 11622
all 11623
all 11624
imp 11625 89
all 11626
imp 11627 89
spec 11626 1 1919
= 5 272
imp 11630 89
= 742 596
imp 11632 89
all 11633
imp 11634 89
= 589 10732
imp 11636 89
all 11637
imp 11638 89
imp 11639 89
imp 10731 11640
imp 11641 89
= 132 10732
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
imp 10731 11647
imp 11648 89
imp 11642 11649
imp 11635 11650
= 272 10109
imp 11652 89
all 11653
imp 11654 89
imp 11655 89
imp 10107 11656
imp 11657 89
imp 11500 11658
imp 1170 11659
all 11660
spec 11661 5 1919
spec 11651 1 11662
mp 760 11663 1919
* 376 1239
s 11665
= 7 11666
imp 11667 89
all 11668
imp 11669 89
* 1 11666
+ 11671 5
= 1583 11672
imp 11673 89
all 11674
imp 11675 89
imp 11676 89
imp 11670 11677
imp 11678 89
imp 11679 11642
imp 11635 11680
imp 10163 11500
imp 1170 11682
all 11683
spec 11684 5 1919
spec 11681 1 11685
mp 760 11686 1919
mp 10116 11687 1919
mp 11167 11664 11688
intro 11689
= 25 589
imp 11691 89
all 11692
imp 11693 89
spec 10259 272 10260
spec 6401 272 6402
mp 870 11696 1919
mp 11694 11695 11697
mp 11631 11698 1919
mp 760 11690 11699
mp 11054 1919 11700
intro 11701
* 6 767
s 11703
= 174 11704
imp 11705 89
all 11706
imp 11707 89
* 1 11704
+ 11709 17
= 132 11710
imp 11711 89
all 11712
imp 11713 89
imp 11714 89
imp 11708 11715
imp 11716 89
subst 1705 5 272 1919 4507
* 866 800
s 11719
= 7 11720
imp 11721 89
all 11722
imp 11723 89
* 1 11720
+ 11725 5
= 1239 11726
imp 11727 89
all 11728
imp 11729 89
imp 11730 89
imp 11724 11731
imp 11732 89
* 1286 767
s 11734
= 7 11735
imp 11736 89
all 11737
imp 11738 89
* 1 11735
+ 11740 5
= 132 11741
imp 11742 89
all 11743
imp 11744 89
imp 11745 89
imp 11739 11746
imp 11747 89
= 639 11720
imp 11749 89
all 11750
imp 11751 89
+ 11725 132
= 1239 11753
imp 11754 89
all 11755
imp 11756 89
imp 11757 89
imp 11752 11758
imp 11759 89
* 1286 1239
s 11761
= 2793 11762
imp 11763 89
all 11764
imp 11765 89
* 1 11762
+ 11767 272
= 1583 11768
imp 11769 89
all 11770
imp 11771 89
imp 11772 89
imp 11766 11773
imp 11774 89
= 7 11762
imp 11776 89
all 11777
imp 11778 89
+ 11767 5
= 1583 11780
imp 11781 89
all 11782
imp 11783 89
imp 11784 89
imp 11779 11785
imp 11786 89
imp 11787 4143
imp 11775 11788
* 2711 1583
s 11790
= 174 11791
imp 11792 89
all 11793
imp 11794 89
* 1 11791
+ 11796 17
= 2051 11797
imp 11798 89
all 11799
imp 11800 89
imp 11801 89
imp 11795 11802
imp 11803 89
= 7 11791
imp 11805 89
all 11806
imp 11807 89
+ 11796 5
= 2051 11809
imp 11810 89
all 11811
imp 11812 89
imp 11813 89
imp 11808 11814
imp 11815 89
imp 11816 109
imp 11804 11817
all 11818
* 376 2051
s 11820
= 174 11821
imp 11822 89
all 11823
imp 11824 89
* 1 11821
+ 11826 17
= 2186 11827
imp 11828 89
all 11829
imp 11830 89
imp 11831 89
imp 11825 11832
imp 11833 89
= 7 11821
imp 11835 89
all 11836
imp 11837 89
+ 11826 5
= 2186 11839
imp 11840 89
all 11841
imp 11842 89
imp 11843 89
imp 11838 11844
imp 11845 89
imp 11846 109
imp 11834 11847
all 11848
all 11849
= 2315 539
imp 11851 89
all 11852
imp 11853 89
imp 11854 89
imp 537 11855
imp 11856 89
= 2315 694
imp 11858 89
all 11859
imp 11860 89
imp 11861 89
imp 693 11862
imp 11863 89
imp 11864 109
imp 11857 11865
all 11866
all 11867
all 11868
spec 707 800 1919
spec 11869 767 11870
spec 11850 272 11871
spec 11819 117 11872
spec 11789 1 11873
mp 11760 11874 1919
mp 11733 11875 1919
subst 11748 117 1 11876 1919
intro 11877
* 6 1239
s 11879
= 174 11880
imp 11881 89
all 11882
imp 11883 89
* 1 11880
+ 11885 17
= 1583 11886
imp 11887 89
all 11888
imp 11889 89
imp 11890 89
imp 11884 11891
imp 11892 89
refl 272
law 11894
subst 2037 272 5 11718 11895
subst 11893 5 272 11896 1919
mp 11733 11878 11897
subst 11717 272 5 11718 11898
mp 11054 1919 11899
intro 11900
mp 11631 11702 11901
intro 11902
dne 11903
intro 11904
intro 11905
gen 11906
gen 11907
mp 11403 11629 11908
intro 11909
intro 11910
mp 11425 1919 1919
intro 11912
intro 11913
mp 11427 1919 11914
intro 11915
dne 11916
mp 11425 11911 11917
intro 11918
mp 11421 1919 1919
intro 11920
intro 11921
mp 11427 1919 11922
intro 11923
dne 11924
mp 11421 11919 11925
intro 11926
mp 11428 11927 1919
mp 11628 1919 11928
intro 11929
gen 11930
mp 11430 11621 11931
intro 11932
dne 11933
mp 11406 1919 11934
intro 11935
gen 11936
mp 11382 11399 11937
intro 11938
dne 11939
mp 11380 1919 11940
intro 11941
gen 11942
mp 11293 11369 11943
intro 11944
dne 11945
intro 11946
= 25 173
imp 11948 89
all 11949
imp 11950 89
imp 191 113
imp 11951 11952
spec 129 198 11563
spec 11953 17 11954
spec 107 1 1919
mp 107 11955 11956
mp 500 11957 1919
mp 357 11947 11958
intro 11959
intro 11960
gen 11961
mp 11317 11368 11962
mp 11296 11304 11963
intro 11964
intro 11965
intro 11966
gen 11967
gen 11968
gen 11969
gen 11970
mp 741 11283 11971
intro 11972
+ 547 5
= 11974 272
imp 11975 89
all 11976
imp 11977 89
imp 11978 89
imp 693 11979
imp 11980 89
+ 547 17
= 11982 272
imp 11983 89
all 11984
imp 11985 89
imp 11986 89
imp 537 11987
imp 11988 89
= 742 11408
imp 11990 89
all 11991
imp 11992 89
* 11408 1
+ 11994 117
= 11995 589
imp 11996 89
all 11997
imp 11998 89
imp 11999 89
imp 11993 12000
imp 12001 89
= 7 11408
imp 12003 89
all 12004
imp 12005 89
+ 11994 5
= 12007 589
imp 12008 89
all 12009
imp 12010 89
imp 12011 89
imp 12006 12012
imp 12013 89
imp 12014 4986
imp 12002 12015
* 11439 1
+ 12017 17
= 12018 596
imp 12019 89
all 12020
imp 12021 89
imp 12022 89
imp 11443 12023
imp 12024 89
= 7 11439
imp 12026 89
all 12027
imp 12028 89
+ 12017 5
= 12030 596
imp 12031 89
all 12032
imp 12033 89
imp 12034 89
imp 12029 12035
imp 12036 89
imp 12037 109
imp 12025 12038
all 12039
= 664 767
imp 12041 89
all 12042
imp 12043 89
imp 12044 89
imp 663 12045
imp 12046 89
= 382 767
imp 12048 89
all 12049
imp 12050 89
imp 12051 89
imp 380 12052
imp 12053 89
imp 12054 109
imp 12047 12055
all 12056
all 12057
spec 683 132 1919
spec 12058 257 12059
spec 12040 5 12060
spec 12016 1 12061
+ 11413 5
= 589 12063
imp 12064 89
all 12065
imp 12066 89
imp 12067 89
imp 12006 12068
imp 12069 89
imp 12070 12014
* 591 1
+ 12072 5
= 12073 596
imp 12074 89
all 12075
imp 12076 89
imp 12077 89
imp 595 12078
imp 12079 89
imp 605 12080
all 12081
= 767 264
imp 12083 89
all 12084
imp 12085 89
imp 12086 89
imp 262 12087
imp 12088 89
= 396 767
imp 12090 89
all 12091
imp 12092 89
imp 12093 89
imp 262 12094
imp 12095 89
imp 12089 12096
all 12097
all 12098
spec 688 132 1919
spec 12099 117 12100
spec 12082 17 12101
spec 12071 5 12102
mp 546 12103 1919
mp 11989 12062 12104
spec 12071 1 12102
mp 701 12106 1919
mp 11981 12105 12107
intro 12108
intro 12109
gen 12110
gen 12111
gen 12112
gen 12113
gen 12114
mp 708 11973 12115
intro 12116
mp 262 1919 1919
intro 12118
intro 12119
mp 270 1919 12120
intro 12121
dne 12122
mp 262 1919 12123
mp 268 1919 1919
intro 12125
intro 12126
mp 270 1919 12127
intro 12128
dne 12129
spec 11984 1 1919
* 505 5
+ 12132 17
= 12133 1
refl 132
law 12135
subst 1570 132 264 1919 12136
= 12133 42
= 547 538
spec 66 258 1919
spec 12139 1 12140
refl 396
law 12142
subst 12138 395 263 12141 12143
subst 12134 264 132 12137 12144
mp 397 12131 12145
intro 12146
mp 11986 1919 12147
intro 12148
gen 12149
mp 267 12130 12150
intro 12151
dne 12152
mp 400 12124 12153
intro 12154
intro 12155
gen 12156
gen 12157
gen 12158
gen 12159
mp 689 12117 12160
intro 12161
imp 650 89
all 12163
+ 645 17
= 646 12165
= 6680 8370
imp 12167 3846
= 8349 13
imp 12169 3891
all 12170
spec 46 117 1919
spec 12171 17 12172
spec 12168 645 12173
+ 8970 132
= 12175 1
= 589 1
* 640 1
+ 12178 117
+ 8970 117
= 12179 12180
imp 357 4986
imp 126 12182
spec 219 5 1919
spec 12183 1 12184
= 742 640
imp 12186 89
all 12187
imp 12188 89
= 639 866
imp 12190 89
all 12191
imp 12192 89
+ 1021 117
= 12194 589
+ 12178 132
= 12196 589
imp 12197 209
imp 12195 12198
imp 12193 12199
= 2793 1286
imp 12201 89
all 12202
imp 12203 89
+ 1174 132
= 12205 596
* 866 1
+ 12207 272
= 12208 596
imp 12209 209
imp 12206 12210
imp 12204 12211
all 12212
= 6731 2711
imp 12214 89
all 12215
imp 12216 89
+ 1287 272
= 12218 767
* 1286 1
+ 12220 17
= 12221 767
imp 12222 209
imp 12219 12223
imp 12217 12224
all 12225
all 12226
= 639 2825
imp 12228 89
all 12229
imp 12230 89
+ 2712 117
= 12232 800
* 2711 1
+ 12234 17
= 12235 800
imp 12236 209
imp 12233 12237
imp 12231 12238
all 12239
all 12240
all 12241
= 646 1239
= 649 1239
imp 12244 209
imp 12243 12245
imp 644 12246
all 12247
all 12248
all 12249
all 12250
spec 658 272 1919
spec 12251 132 12252
spec 12242 17 12253
spec 12227 117 12254
spec 12213 1 12255
spec 12200 5 12256
mp 12189 12257 1919
mp 650 12258 1919
mp 647 12259 1919
mp 113 12185 12260
= 2793 866
imp 12262 89
all 12263
imp 12264 89
= 12175 589
= 12179 589
imp 12267 357
imp 12266 12268
imp 12265 12269
= 6731 1286
imp 12271 89
all 12272
imp 12273 89
+ 1174 272
= 12275 596
+ 12207 132
= 12277 596
imp 12278 209
imp 12276 12279
imp 12274 12280
all 12281
= 6745 2711
imp 12283 89
all 12284
imp 12285 89
+ 1287 589
= 12287 767
imp 12288 12223
imp 12286 12289
all 12290
all 12291
spec 12242 117 12253
spec 12292 17 12293
spec 12282 5 12294
spec 12270 1 12295
mp 644 12296 1919
mp 647 12297 1919
mp 650 12298 1919
mp 209 12261 12299
subst 1705 5 1 12300 4507
subst 4830 1 5 12301 4998
refl 12165
law 12303
subst 12181 5 1 12302 12304
= 1 12194
refl 649
law 12307
subst 12306 649 272 1919 12308
subst 12177 649 12165 12305 12309
subst 12176 272 12165 12310 1919
mp 12166 12174 12311
mp 3765 1919 12312
intro 12313
gen 12314
mp 12164 1919 12315
intro 12316
dne 12317
mp 37 1919 12318
intro 12319
gen 12320
mp 667 1919 12321
intro 12322
dne 12323
intro 12324
mp 675 1919 1919
intro 12326
intro 12327
mp 677 1919 12328
intro 12329
dne 12330
mp 675 12325 12331
intro 12332
mp 380 1919 1919
intro 12334
intro 12335
mp 677 1919 12336
intro 12337
dne 12338
mp 380 12333 12339
intro 12340
mp 678 12341 1919
intro 12342
mp 668 1919 1919
intro 12344
intro 12345
mp 670 1919 12346
intro 12347
dne 12348
mp 668 12343 12349
intro 12350
mp 663 1919 1919
intro 12352
intro 12353
mp 670 1919 12354
intro 12355
dne 12356
mp 663 12351 12357
intro 12358
mp 671 12359 1919
intro 12360
intro 12361
gen 12362
gen 12363
gen 12364
gen 12365
mp 684 12162 12366
intro 12367
s 12175
+ 12369 1
= 12370 12175
imp 12371 89
all 12372
imp 12373 89
spec 186 646 1919
+ 12194 1
= 12376 12175
imp 12377 89
all 12378
imp 12379 89
= 12370 12194
imp 12381 89
all 12382
imp 12383 89
+ 9332 272
s 12385
+ 12386 1
+ 6736 132
= 12387 12388
imp 12389 89
all 12390
imp 12391 89
+ 12388 1
= 12393 5
imp 12394 89
all 12395
imp 12396 89
= 12387 5
imp 12398 89
all 12399
imp 12400 89
imp 12397 12401
imp 12392 12402
* 1286 132
+ 12404 589
s 12405
+ 12406 1
= 12407 17
imp 12408 89
all 12409
imp 12410 89
= 12407 5
imp 12412 89
all 12413
imp 12414 89
imp 113 12415
imp 12411 12416
all 12417
s 646
spec 130 12419 1919
spec 12418 649 12420
spec 12403 646 12421
+ 8970 640
+ 12423 1
= 12424 12194
imp 12425 89
all 12426
imp 12427 89
= 12370 12423
imp 12429 89
all 12430
imp 12431 89
+ 9332 866
= 12387 12433
imp 12434 89
all 12435
imp 12436 89
+ 12433 1
= 12438 5
imp 12439 89
all 12440
imp 12441 89
imp 12442 12401
imp 12437 12443
+ 645 638
spec 12418 12445 12420
spec 12444 649 12446
+ 8970 638
+ 12448 1
= 12449 12423
imp 12450 89
all 12451
imp 12452 89
= 12370 12448
imp 12454 89
all 12455
imp 12456 89
+ 9332 640
= 12387 12458
imp 12459 89
all 12460
imp 12461 89
+ 12458 1
= 12463 5
imp 12464 89
all 12465
imp 12466 89
imp 12467 12401
imp 12462 12468
+ 645 376
spec 12418 12470 12420
spec 12469 12445 12471
= 12419 12470
= 12369 1
imp 12474 12401
spec 115 12419 1919
spec 12475 12470 12476
= 1 12448
addS 645 117
law 12479
refl 12470
law 12481
subst 12478 12470 12419 12480 12482
mp 12473 12477 12483
mp 12457 12472 12484
+ 8970 1
= 12486 8970
imp 12487 89
all 12488
imp 12489 89
+ 9332 1
= 12491 9332
imp 12492 89
all 12493
imp 12494 89
= 2793 5
imp 12496 89
all 12497
imp 12498 89
+ 9332 5
= 12463 12500
imp 12501 89
all 12502
imp 12503 89
imp 12499 12504
imp 12495 12505
+ 12404 1
= 12507 12404
imp 12508 89
all 12509
imp 12510 89
+ 12404 17
+ 12512 1
+ 12404 5
= 12513 12514
imp 12515 89
all 12516
imp 12517 89
imp 113 12518
imp 12511 12519
all 12520
+ 10432 1
= 12522 117
imp 12523 89
all 12524
imp 12525 89
+ 10432 17
+ 12527 1
= 12528 140
imp 12529 89
all 12530
imp 12531 89
imp 113 12532
imp 12526 12533
all 12534
all 12535
spec 149 645 1919
spec 12536 645 12537
spec 12521 376 12538
spec 12506 638 12539
spec 97 645 1919
mp 12490 12540 12541
mp 644 12542 1919
mp 12453 12485 12543
mp 12432 12447 12544
+ 1021 1
= 12546 12194
imp 12547 89
all 12548
imp 12549 89
= 12424 1021
imp 12551 89
all 12552
imp 12553 89
= 12438 6736
imp 12555 89
all 12556
imp 12557 89
= 6737 5
imp 12559 89
all 12560
imp 12561 89
imp 12562 12442
imp 12558 12563
+ 12404 1286
+ 12565 1
= 12566 17
imp 12567 89
all 12568
imp 12569 89
= 12566 5
imp 12571 89
all 12572
imp 12573 89
imp 113 12574
imp 12570 12575
all 12576
spec 130 12445 1919
spec 12577 648 12578
spec 12564 649 12579
* 640 173
+ 12581 1
= 12582 1021
imp 12583 89
all 12584
imp 12585 89
= 12424 12581
imp 12587 89
all 12588
imp 12589 89
* 866 376
= 12438 12591
imp 12592 89
all 12593
imp 12594 89
+ 12591 1
= 12596 5
imp 12597 89
all 12598
imp 12599 89
imp 12600 12442
imp 12595 12601
* 638 6
spec 12577 12603 12578
spec 12602 648 12604
= 12445 12603
= 12423 1
imp 12607 12442
spec 115 12445 1919
spec 12608 12603 12609
= 1 12581
mulS 638 5
law 12612
refl 12603
law 12614
subst 12611 12603 12445 12613 12615
mp 12606 12610 12616
mp 12590 12605 12617
= 12596 1174
imp 12619 89
all 12620
imp 12621 89
imp 5578 12622
imp 9331 12623
= 6745 1286
imp 12625 89
all 12626
imp 12627 89
= 6751 1287
imp 12629 89
all 12630
imp 12631 89
imp 113 12632
imp 12628 12633
all 12634
= 10331 117
imp 12636 89
all 12637
imp 12638 89
* 2711 17
+ 12640 1
= 12641 153
imp 12642 89
all 12643
imp 12644 89
imp 113 12645
imp 12639 12646
all 12647
all 12648
spec 162 638 1919
spec 12649 638 12650
spec 12635 6 12651
spec 12624 1 12652
mp 9327 12653 9365
mp 191 12654 1919
mp 12586 12618 12655
mp 12554 12580 12656
= 649 649
spec 12548 17 1919
mp 12658 12659 12308
intro 12660
mp 12550 12657 12661
mp 12428 12545 12662
mp 12384 12422 12663
= 649 646
= 12194 1
imp 12666 12397
spec 115 649 1919
spec 12667 646 12668
= 1 12175
refl 646
law 12671
subst 12670 646 272 1919 12672
subst 12666 272 646 12673 1919
mp 12665 12669 12674
mp 12380 12664 12675
mp 12374 12375 12676
intro 12677
imp 209 89
spec 636 1 1919
spec 635 5 12680
mp 12679 12681 1919
mp 191 12678 12682
intro 12683
dne 12684
intro 12685
intro 12686
intro 12687
gen 12688
gen 12689
gen 12690
gen 12691
gen 12692
gen 12693
mp 659 12368 12694
intro 12695
imp 4830 89
spec 215 1 1919
spec 214 5 12698
imp 365 357
spec 211 5 1919
spec 12700 1 12701
mp 205 12702 1919
mp 209 12699 12703
subst 4830 1 5 1919 4998
mp 109 4989 12705
mp 113 1919 12706
intro 12707
mp 12697 12704 12708
intro 12709
gen 12710
gen 12711
mp 637 12696 12712
intro 12713
+ 5 263
= 12715 132
spec 11558 263 1919
* 5 505
+ 17 12718
= 12719 1
= 25 42
spec 15 5 1919
spec 12721 263 12722
subst 12720 264 132 12137 12723
mp 12716 12717 12724
intro 12725
mp 11560 1919 12726
intro 12727
gen 12728
mp 267 12130 12729
intro 12730
dne 12731
intro 12732
gen 12733
gen 12734
gen 12735
gen 12736
mp 634 12714 12737
intro 12738
* 6 272
s 12740
* 12741 1
* 11408 17
s 12743
= 12742 12744
imp 12745 89
all 12746
imp 12747 89
imp 6389 12748
all 12749
imp 12750 89
all 12751
imp 209 445
imp 322 12753
all 12754
* 6 589
s 12756
* 12757 1
* 10037 17
s 12759
= 12758 12760
imp 12761 89
all 12762
imp 12763 89
imp 500 12764
all 12765
imp 12766 89
all 12767
imp 12768 89
imp 12755 12769
imp 437 12770
spec 519 17 1919
spec 12771 5 12772
mp 570 12773 1919
mp 577 12774 1919
+ 11413 117
= 5 12776
imp 12777 89
all 12778
imp 12779 89
imp 12780 89
imp 11993 12781
imp 12782 89
imp 776 11054
imp 760 12784
all 12785
all 12786
imp 12787 89
imp 12783 12788
imp 12789 89
imp 12790 89
all 12791
imp 12792 89
s 12132
* 504 272
+ 12795 17
* 12794 12796
+ 272 12797
= 12798 539
imp 12799 89
all 12800
imp 12801 89
imp 12802 89
imp 537 12803
imp 12804 89
* 11439 117
s 12806
* 11438 596
+ 12808 132
* 12807 12809
+ 596 12810
= 12811 598
imp 12812 89
all 12813
imp 12814 89
imp 12815 89
imp 595 12816
imp 12817 89
imp 605 12818
imp 588 12819
all 12820
all 12821
imp 12822 89
imp 12805 12823
imp 12824 89
s 395
* 257 132
+ 12827 5
* 12826 12828
+ 132 12829
spec 12791 12830 1919
= 25 504
imp 12832 89
all 12833
imp 12834 89
imp 126 6400
spec 180 5 1919
spec 12836 257 12837
= 133 504
imp 12839 89
all 12840
imp 12841 89
imp 3613 126
imp 3268 12843
imp 113 712
imp 1319 12845
all 12846
spec 130 5 1919
spec 12847 117 12848
spec 12844 257 12849
mp 4138 12850 1919
+ 9935 1
= 12852 504
imp 12853 89
all 12854
imp 12855 89
= 133 9935
imp 12857 89
all 12858
imp 12859 89
* 51 272
= 1334 12861
imp 12862 89
all 12863
imp 12864 89
+ 12861 1
= 12866 5
imp 12867 89
all 12868
imp 12869 89
imp 12870 3613
imp 12865 12871
imp 113 10864
imp 4180 12873
all 12874
spec 130 117 1919
spec 12875 5787 12876
spec 12872 257 12877
= 117 5787
imp 4143 3613
spec 115 117 1919
spec 12880 5787 12881
= 1 9935
spec 56 117 1919
refl 5787
law 12885
subst 12883 5787 117 12884 12886
mp 12879 12882 12887
mp 12860 12878 12888
= 133 132
imp 12890 89
all 12891
imp 12892 89
= 309 376
imp 12894 89
all 12895
imp 12896 89
= 309 638
imp 12898 89
all 12899
imp 12900 89
= 12866 645
imp 12902 89
all 12903
imp 12904 89
imp 3613 12905
imp 12901 12906
= 309 640
imp 12908 89
all 12909
imp 12910 89
+ 5709 1
= 12912 1021
imp 12913 89
all 12914
imp 12915 89
imp 113 12916
imp 12911 12917
all 12918
= 12912 153
imp 12920 89
all 12921
imp 12922 89
imp 113 12923
imp 570 12924
all 12925
all 12926
spec 162 51 1919
spec 12927 173 12928
spec 12919 117 12929
spec 12907 117 12930
spec 313 17 1919
mp 12897 12931 12932
spec 97 117 1919
mp 12893 12933 12934
mp 12856 12889 12935
mp 12842 12851 12936
mp 12835 12838 12937
mp 537 1919 12938
* 1 12828
+ 12940 132
* 12941 258
+ 12942 5
= 12830 12943
spec 12800 12941 1919
s 547
* 12946 12796
+ 272 12947
* 1 12796
+ 12949 272
* 12950 505
+ 12951 17
= 12948 12952
s 11994
* 11407 589
+ 12955 5
* 12954 12956
+ 589 12957
* 1 12956
+ 12959 589
* 12960 11408
+ 12961 5
= 12958 12962
all 12963
s 12017
* 11438 17
+ 12966 5
* 12965 12967
+ 17 12968
* 1 12967
+ 12970 17
* 12971 11439
+ 12972 5
= 12969 12973
all 12974
all 12975
spec 532 257 1919
spec 12976 132 12977
spec 12964 5 12978
spec 12953 1 12979
mp 12944 12945 12980
intro 12981
mp 12802 12939 12982
intro 12983
mp 12805 1919 12984
= 12072 12810
imp 12986 89
all 12987
imp 12988 89
* 10594 1
= 12990 5
imp 12991 89
all 12992
imp 12993 89
+ 767 5
= 12995 10631
imp 12996 89
all 12997
imp 12998 89
imp 12999 89
imp 10630 13000
imp 13001 89
imp 12994 13002
imp 10638 13003
+ 12955 117
* 12744 13005
= 174 10640
imp 13007 89
all 13008
imp 13009 89
+ 10645 17
= 800 13011
imp 13012 89
all 13013
imp 13014 89
imp 13015 89
imp 13010 13016
imp 13017 89
* 10640 1
= 13019 5
imp 13020 89
all 13021
imp 13022 89
+ 800 5
= 13024 13011
imp 13025 89
all 13026
imp 13027 89
imp 13028 89
imp 13010 13029
imp 13030 89
imp 13023 13031
imp 13018 13032
all 13033
= 174 11175
imp 13035 89
all 13036
imp 13037 89
+ 11180 17
= 1239 13039
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
imp 13038 13044
imp 13045 89
* 11175 1
= 13047 5
imp 13048 89
all 13049
imp 13050 89
+ 1239 5
= 13052 13039
imp 13053 89
all 13054
imp 13055 89
imp 13056 89
imp 13038 13057
imp 13058 89
imp 13051 13059
imp 13046 13060
all 13061
all 13062
= 1583 539
imp 13064 89
all 13065
imp 13066 89
imp 13067 89
imp 537 13068
imp 13069 89
+ 1583 5
= 13071 539
imp 13072 89
all 13073
imp 13074 89
imp 13075 89
imp 537 13076
imp 13077 89
imp 551 13078
imp 13070 13079
all 13080
all 13081
all 13082
spec 565 589 1919
spec 13083 272 13084
spec 13063 5 13085
spec 13034 1 13086
spec 13004 13006 13087
mp 605 13088 1919
= 12072 12807
imp 13090 89
all 13091
imp 13092 89
* 866 596
s 13094
* 13095 132
s 13096
= 12990 13097
imp 13098 89
all 13099
imp 13100 89
* 13097 5
= 12990 13102
imp 13103 89
all 13104
imp 13105 89
imp 13101 13106
= 13019 17
imp 13108 89
all 13109
imp 13110 89
= 13019 69
imp 13112 89
all 13113
imp 13114 89
imp 13111 13115
all 13116
spec 342 12741 1919
spec 13117 12744 13118
spec 13107 13005 13119
= 7 589
imp 13121 89
all 13122
imp 13123 89
* 6 596
s 13125
* 13126 1
= 13127 13097
imp 13128 89
all 13129
imp 13130 89
imp 13124 13131
spec 13132 5 1919
mp 588 13133 1919
mp 13093 13120 13134
mp 12989 13089 13135
intro 13136
intro 13137
gen 13138
gen 13139
mp 12822 12985 13140
intro 13141
mp 12825 12831 13142
intro 13143
mp 12793 1919 13144
intro 13145
gen 13146
mp 12752 12775 13147
intro 13148
dne 13149
intro 13150
intro 13151
intro 13152
gen 13153
gen 13154
gen 13155
gen 13156
mp 629 12739 13157
intro 13158
mp 537 1919 1919
intro 13160
intro 13161
mp 545 1919 13162
intro 13163
dne 13164
mp 537 1919 13165
mp 543 1919 1919
intro 13167
intro 13168
mp 545 1919 13169
intro 13170
dne 13171
+ 589 17
= 13173 12776
imp 13174 89
all 13175
imp 13176 89
= 11994 17
imp 13178 89
all 13179
+ 596 117
+ 11444 132
= 13181 13182
imp 13183 89
all 13184
imp 13185 89
* 8 11408
+ 13187 117
= 13173 13188
spec 13184 8 1919
* 18 11439
+ 13191 132
= 8370 13192
* 5 11408
+ 13194 117
refl 589
law 13196
subst 2172 589 13195 1919 13197
* 17 11439
+ 13199 132
+ 13200 1
= 13201 13192
* 11439 5
= 1 13203
refl 11994
law 13205
subst 13204 11994 17 1919 13206
subst 1510 17 11994 13207 8856
+ 13200 13203
= 13209 1
* 1 7465
* 5 7465
+ 273 117
+ 13212 13213
+ 5 13214
+ 7456 13215
+ 13211 13216
+ 1 13217
= 1 13192
= 13192 1
+ 13212 273
+ 5 13221
+ 7456 13222
+ 13211 13223
+ 1 13224
+ 13225 117
* 272 589
* 5 13227
* 17 13227
+ 13229 8847
+ 17 13230
+ 927 13231
+ 13228 13232
+ 5 13233
+ 13234 132
= 13235 1
+ 13224 117
+ 1 13237
+ 13233 132
+ 5 13239
= 13240 8
= 13239 1
+ 13223 117
+ 13211 13243
+ 13232 132
+ 13228 13245
+ 13228 1
= 13246 13247
= 13245 1
+ 13222 117
+ 7456 13250
+ 13231 132
+ 927 13252
+ 927 1
= 13253 13254
= 13252 1
+ 13221 117
+ 5 13257
+ 13230 132
+ 17 13259
= 13260 25
+ 13230 1
+ 8847 1
+ 13229 13263
= 13262 13264
* 589 596
* 117 13266
+ 13267 5
+ 13268 1
+ 13267 8
= 13269 13270
all 13271
spec 23 13212 1919
spec 13272 273 13273
spec 13265 117 13274
refl 13258
law 13276
subst 13261 13257 13214 13275 13277
+ 13231 1
+ 17 13262
= 13279 13280
+ 117 8
= 164 13282
all 13283
spec 23 5 1919
spec 13284 13221 13285
spec 13281 117 13286
subst 13256 13258 13215 13278 13287
refl 13251
law 13289
subst 13255 13250 13215 13288 13290
+ 13232 1
+ 927 13279
= 13292 13293
+ 6975 5
+ 13295 1
+ 6975 8
= 13296 13297
all 13298
spec 23 7456 1919
spec 13299 13222 13300
spec 13294 117 13301
subst 13249 13251 13216 13291 13302
refl 13244
law 13304
subst 13248 13243 13216 13303 13305
+ 13233 1
+ 13228 13292
= 13307 13308
* 17 13266
+ 13310 5
+ 13311 1
+ 13310 8
= 13312 13313
all 13314
spec 23 13211 1919
spec 13315 13223 13316
spec 13309 117 13317
subst 13242 13244 13217 13306 13318
refl 13238
law 13320
subst 13241 13237 13217 13319 13321
+ 13234 1
+ 5 13307
= 13323 13324
spec 23 1 1919
spec 22 13224 13326
spec 13325 117 13327
subst 13236 13238 13218 13322 13328
= 13192 6680
= 13191 1
+ 7465 272
+ 51 13332
* 13 13333
+ 5 17
+ 13227 589
+ 51 13336
* 13335 13337
= 13338 1
+ 13211 7456
+ 1 13340
+ 13341 13222
+ 13228 927
+ 5 13343
+ 13344 13231
= 13345 1
+ 13340 13222
+ 1 13347
+ 13343 13231
+ 5 13349
= 13350 8
+ 13343 1
+ 13228 13254
= 13352 13353
spec 13315 7456 13316
spec 13354 13222 13355
refl 13348
law 13357
subst 13351 13347 13224 13356 13358
+ 13344 1
+ 5 13352
= 13360 13361
spec 22 13340 13326
spec 13362 13222 13363
subst 13346 13348 13225 13359 13364
* 1 13333
* 5 13333
+ 13366 13367
* 5 13337
* 17 13337
+ 13369 13370
= 13371 1
+ 13341 13367
+ 13344 13370
= 13374 13360
= 13370 1
* 5 51
* 5 13332
+ 13377 13378
* 17 51
* 17 13336
+ 13380 13381
= 13382 1
+ 5 13378
+ 17 13381
= 13385 25
+ 13227 1
* 17 13387
+ 13229 70
= 13388 13389
* 117 8
+ 153 331
= 13391 13392
all 13393
spec 74 5 1919
spec 13394 7465 13395
spec 13390 272 13396
refl 13384
law 13398
subst 13386 13378 13221 13397 13399
+ 1 13381
= 13382 13401
refl 13379
law 13403
subst 13402 13377 5 8080 13404
subst 13383 13384 13222 13400 13405
* 17 309
+ 13380 70
= 13407 13408
spec 13394 51 13395
spec 13409 13332 13410
subst 13376 13379 13222 13406 13411
refl 13373
law 13413
subst 13375 13367 13222 13412 13414
+ 1 13370
= 13371 13416
= 13369 1
* 1 13332
+ 52 13419
* 5 13336
+ 13377 13421
= 13422 1
+ 1 13419
+ 5 13421
= 13425 8
* 5 13387
+ 13228 59
= 13427 13428
spec 74 1 1919
spec 73 7465 13430
spec 13429 272 13431
refl 13424
law 13433
subst 13426 13419 13340 13432 13434
+ 1 13421
= 13422 13436
spec 53 1 1919
refl 13420
law 13439
subst 13437 52 1 13438 13440
subst 13423 13424 13341 13435 13441
* 5 309
+ 13377 59
= 13443 13444
spec 73 51 13430
spec 13445 13332 13446
subst 13418 13420 13341 13442 13447
refl 13368
law 13449
subst 13417 13366 13341 13448 13450
subst 13372 13373 13342 13415 13451
* 13335 1
+ 59 70
= 13453 13454
spec 80 1 1919
spec 79 5 13456
spec 13455 13333 13457
subst 13339 13368 13342 13452 13458
subst 13339 13342 13225 13365 13459
* 13 11408
* 13335 11439
= 13462 13453
= 11439 1
+ 13332 51
+ 13336 51
= 13466 1
+ 51 272
+ 7465 13468
+ 13227 309
+ 51 13387
= 13470 13471
+ 13266 8
+ 13266 1
+ 5 13474
= 13473 13475
all 13476
spec 34 7465 1919
spec 13477 51 13478
spec 13472 272 13479
+ 7465 8409
+ 589 51
+ 13227 13482
= 13483 13387
+ 1 589
= 1577 13485
spec 15 272 1919
spec 13486 51 13487
refl 13481
law 13489
subst 13484 8409 13468 13488 13490
+ 13336 1
+ 13227 1577
= 13492 13493
+ 13266 5
+ 13495 1
= 13496 13473
all 13497
spec 23 7465 1919
spec 13498 272 13499
spec 13494 51 13500
subst 13467 13481 13469 13491 13501
subst 13467 13469 13333 13480 13502
s 13332
= 1 13466
+ 13332 0
s 13506
+ 13336 0
s 13508
= 13509 198
add0 13332
law 13511
refl 13507
law 13513
subst 13510 13506 13332 13512 13514
addS 13332 0
law 13516
subst 13467 13507 13504 13515 13517
refl 13465
law 13519
subst 13505 13465 13504 13518 13520
= 11439 198
= 11438 1
* 6646 272
* 13468 589
= 13525 1
+ 272 7465
spec 13486 7465 13487
+ 12861 7465
* 51 589
+ 13530 13227
+ 1 13227
= 13531 13532
spec 56 272 1919
refl 13529
law 13535
subst 13533 12861 272 13534 13536
* 13468 1
+ 55 1273
= 13538 13539
spec 6672 132 6673
spec 13540 272 13541
subst 13526 13529 13527 13537 13542
subst 13526 13527 13332 13528 13543
= 11438 6066
= 640 1
= 1 8409
= 8409 1
= 8005 198
add0 132
law 13550
refl 6690
law 13552
subst 13549 6689 132 13551 13553
addS 132 0
law 13555
subst 13548 6690 638 13554 13556
refl 6684
law 13558
subst 13547 6684 638 13557 13559
subst 13546 6684 6646 8412 13560
refl 11407
law 13562
subst 13545 638 6646 13561 13563
subst 13523 13524 13332 13544 13564
refl 11408
law 13566
subst 13522 11407 13332 13565 13567
subst 13464 13504 13465 13521 13568
subst 13464 13465 13333 13503 13569
refl 13461
law 13571
subst 13463 11408 13333 13570 13572
= 13191 11444
spec 12721 1 12722
refl 13187
law 13576
subst 13574 8 13 13575 13577
subst 13331 13461 13334 13573 13578
subst 13331 13334 13225 13460 13579
refl 13188
law 13581
subst 13330 13187 13225 13580 13582
subst 13220 13226 13218 13329 13583
subst 13219 13188 13218 13584 13582
+ 13215 13341
+ 8847 132
+ 13229 13587
+ 17 13588
+ 13589 13344
= 13590 1
+ 7456 13214
+ 13211 13592
+ 1 13593
+ 5 13594
+ 927 13588
+ 13228 13596
+ 5 13597
+ 17 13598
= 13599 1
+ 5 13593
+ 1 13601
+ 17 13597
+ 5 13603
= 13604 8
= 13603 1
+ 5 13592
+ 13211 13607
+ 17 13596
+ 13228 13609
= 13610 13247
+ 17 13254
+ 927 25
= 13612 13613
+ 5 118
= 13282 13615
all 13616
spec 34 5 1919
spec 13617 7456 13618
spec 13614 13214 13619
refl 13608
law 13621
subst 13611 13607 13216 13620 13622
+ 17 13247
+ 13228 25
= 13624 13625
spec 13617 13211 13618
spec 13626 13592 13627
subst 13606 13608 13217 13623 13628
refl 13602
law 13630
subst 13605 13601 13217 13629 13631
spec 13617 1 13618
spec 32 13593 13633
subst 13600 13602 13218 13632 13634
+ 13214 13341
+ 5 13636
+ 13588 13344
+ 17 13638
= 13639 25
= 13638 1
+ 7456 13213
+ 13211 13642
+ 1 13643
+ 13212 13644
+ 927 13587
+ 13228 13646
+ 5 13647
+ 13229 13648
= 13649 1
+ 13212 13643
+ 1 13651
+ 13229 13647
+ 5 13653
= 13654 8
= 13653 1
+ 13212 13642
+ 13211 13657
+ 13229 13646
+ 13228 13659
= 13660 13247
+ 13229 13254
+ 13229 1
+ 927 13663
= 13662 13664
+ 13267 1
+ 5 13666
= 13270 13667
all 13668
spec 34 13212 1919
spec 13669 7456 13670
spec 13665 13213 13671
refl 13658
law 13673
subst 13661 13657 13592 13672 13674
+ 13229 13247
+ 13228 13663
= 13676 13677
spec 13669 13211 13670
spec 13678 13642 13679
subst 13656 13658 13593 13675 13680
refl 13652
law 13682
subst 13655 13651 13593 13681 13683
+ 13229 8
+ 5 13663
= 13685 13686
spec 13669 1 13670
spec 13687 13643 13688
subst 13650 13652 13594 13684 13689
+ 13213 13341
+ 13212 13691
+ 13587 13344
+ 13229 13693
= 13694 13663
= 13693 1
+ 7456 117
+ 13211 13697
+ 1 13698
+ 273 13699
+ 927 132
+ 13228 13701
+ 5 13702
+ 8847 13703
= 13704 1
+ 273 13698
+ 1 13706
+ 8847 13702
+ 5 13708
= 13709 8
= 13708 1
+ 273 13697
+ 13211 13712
+ 8847 13701
+ 13228 13714
= 13715 13247
+ 8847 13254
+ 927 13263
= 13717 13718
+ 9657 8
+ 9657 1
+ 5 13721
= 13720 13722
all 13723
spec 34 273 1919
spec 13724 7456 13725
spec 13719 117 13726
refl 13713
law 13728
subst 13716 13712 13642 13727 13729
+ 8847 13247
+ 13228 13263
= 13731 13732
spec 13724 13211 13725
spec 13733 13697 13734
subst 13711 13713 13643 13730 13735
refl 13707
law 13737
subst 13710 13706 13643 13736 13738
+ 8847 8
+ 5 13263
= 13740 13741
spec 13724 1 13725
spec 13742 13698 13743
subst 13705 13707 13644 13739 13744
+ 117 13341
+ 273 13746
+ 132 13344
+ 8847 13748
= 13749 13263
= 13748 1
+ 117 13340
+ 1 13752
+ 132 13343
+ 5 13754
= 13755 8
= 13754 1
+ 117 7456
+ 13211 13758
+ 132 927
+ 13228 13760
= 13761 13247
spec 6681 7456 6682
refl 13759
law 13764
subst 13762 13758 13697 13763 13765
+ 132 13247
+ 13228 133
= 13767 13768
+ 272 8
+ 5 1334
= 13770 13771
all 13772
spec 34 117 1919
spec 13773 13211 13774
spec 13769 7456 13775
subst 13757 13759 13698 13766 13776
refl 13753
law 13778
subst 13756 13752 13698 13777 13779
spec 13773 1 13774
spec 8403 13340 13781
subst 13751 13753 13699 13780 13782
refl 13747
law 13784
subst 13750 13746 13699 13783 13785
+ 13587 1
+ 8847 133
= 13787 13788
+ 9657 5
+ 13790 1
= 13791 13720
all 13792
spec 23 273 1919
spec 13793 117 13794
spec 13789 13341 13795
subst 13696 13747 13700 13786 13796
subst 13696 13700 13644 13745 13797
refl 13692
law 13799
subst 13695 13691 13644 13798 13800
+ 13588 1
+ 13229 13787
= 13802 13803
spec 13272 13213 13273
spec 13804 13341 13805
subst 13641 13692 13645 13801 13806
subst 13641 13645 13594 13690 13807
refl 13637
law 13809
subst 13640 13636 13594 13808 13810
+ 13589 1
+ 17 13802
= 13812 13813
spec 13284 13214 13285
spec 13814 13341 13815
subst 13591 13637 13595 13811 13816
subst 13591 13595 13218 13635 13817
+ 13215 11994
+ 13589 13203
= 13820 13812
= 13203 1
* 13333 1
* 13337 5
= 13824 1
* 13332 1
+ 55 13826
* 13336 5
+ 238 13828
= 13829 1
+ 1 13826
+ 5 13828
= 13832 8
= 13828 1
+ 7509 1273
* 13227 5
+ 13836 5812
= 13837 1
+ 13211 1273
+ 13228 5812
= 13840 13247
= 1623 6066
spec 66 272 1919
spec 13842 1 13843
refl 13839
law 13845
subst 13841 1273 7456 13844 13846
+ 1 5812
= 13837 13848
= 13836 1
* 132 7456
* 272 927
= 13852 1
* 3850 272
* 273 1
* 5 1273
= 13855 13856
spec 85 132 6166
spec 13857 272 13858
* 1418 272
* 5804 589
= 13861 6066
spec 7457 1 7458
refl 13860
law 13864
subst 13862 1418 3850 13863 13865
= 1 13861
spec 9584 1 9585
spec 7494 272 13868
subst 13867 13860 13851 13869 13865
subst 13853 13860 13854 13866 13870
subst 13853 13854 13211 13859 13871
* 272 5812
= 13873 1273
refl 7510
law 13875
subst 13874 1273 7456 13844 13876
* 13227 1
* 272 1623
= 13878 13879
spec 9584 272 9585
spec 13880 1 13881
subst 13850 7510 13851 13877 13882
subst 13850 13851 13211 13872 13883
refl 13835
law 13885
subst 13849 7509 13211 13884 13886
subst 13838 13839 13340 13847 13887
* 13336 1
+ 13878 1623
= 13889 13890
* 13495 1
* 13266 1
+ 13893 59
= 13892 13894
all 13895
spec 80 7465 1919
spec 13896 272 13897
spec 13891 1 13898
subst 13834 13835 13340 13888 13899
refl 13831
law 13901
subst 13833 13826 13340 13900 13902
+ 1 13828
= 13829 13904
refl 13827
law 13906
subst 13905 55 1 5673 13907
subst 13830 13831 13341 13903 13908
* 13337 1
+ 55 13889
= 13910 13911
spec 6672 13332 6673
spec 13912 1 13913
subst 13825 13827 13341 13909 13914
= 13203 64
subst 13916 11408 13333 13570 13206
subst 13822 13823 13341 13915 13917
refl 13819
law 13919
subst 13821 11994 13341 13918 13920
+ 1 13203
= 13209 13922
= 13200 1
= 13200 6680
= 13199 1
= 13199 70
refl 13194
law 13928
subst 13927 11408 13333 13570 13929
subst 13926 13367 13222 13412 13930
refl 13195
law 13932
subst 13925 13194 13222 13931 13933
subst 13924 13250 13215 13288 13934
+ 13195 11994
refl 13936
law 13937
subst 13923 13195 13215 13935 13938
subst 13210 13819 13586 13921 13939
subst 13210 13586 13218 13818 13940
subst 13210 13218 13188 13585 13941
subst 13202 11994 17 13208 13942
subst 13193 13195 589 13198 13943
mp 13189 13190 13944
intro 13945
mp 13186 1919 13946
intro 13947
gen 13948
mp 13180 1919 13949
intro 13950
dne 13951
mp 13177 1919 13952
intro 13953
gen 13954
mp 542 13172 13955
intro 13956
dne 13957
mp 556 13166 13958
intro 13959
intro 13960
intro 13961
gen 13962
gen 13963
gen 13964
gen 13965
gen 13966
mp 566 13159 13967
intro 13968
+ 7451 17
* 743 13970
+ 117 13971
= 13972 1
* 1 6493
* 1 6981
* 117 117
* 17 13976
* 1 13977
+ 17 6981
+ 5 13979
+ 13978 13980
+ 13975 13981
+ 13974 13982
+ 64 13983
* 5 13970
+ 13985 117
* 13986 638
+ 13987 17
= 1 13988
= 13988 1
+ 13978 13979
+ 13975 13991
+ 13974 13992
+ 64 13993
+ 13994 5
* 5 6498
* 132 132
* 117 13997
* 5 13998
+ 117 7461
+ 13999 14000
+ 7462 14001
+ 13996 14002
+ 6141 14003
+ 14004 17
= 14005 1
+ 13993 5
+ 64 14007
+ 14003 17
+ 6141 14009
+ 6141 1
= 14010 14011
= 14009 1
+ 13992 5
+ 13974 14014
+ 14002 17
+ 13996 14016
+ 13996 1
= 14017 14018
= 14016 1
+ 13991 5
+ 13975 14021
+ 14001 17
+ 7462 14023
+ 7462 1
= 14024 14025
= 14023 1
+ 13979 5
+ 13978 14028
+ 14000 17
+ 13999 14030
+ 13999 1
= 14031 14032
= 14030 1
+ 5 6981
+ 17 14035
+ 117 25
+ 17 118
= 14037 14038
spec 8404 5 8405
spec 14039 6981 14040
+ 6981 5
+ 17 14042
+ 7461 17
+ 117 14044
= 14045 118
+ 7461 1
+ 1 7461
= 14047 14048
spec 15 6981 1919
spec 14049 5 14050
refl 14043
law 14052
subst 14046 14042 14035 14051 14053
+ 14000 1
+ 117 14047
= 14055 14056
spec 8422 6981 8423
spec 14057 5 14058
subst 14034 14043 14036 14054 14059
subst 14034 14036 13980 14041 14060
refl 14029
law 14062
subst 14033 14028 13980 14061 14063
+ 14001 1
+ 13999 14055
= 14065 14066
* 272 272
* 132 14068
* 17 14069
+ 14070 5
+ 14071 1
+ 14070 8
= 14072 14073
all 14074
spec 23 13978 1919
spec 14075 13979 14076
spec 14067 5 14077
subst 14027 14029 13981 14064 14078
refl 14022
law 14080
subst 14026 14021 13981 14079 14081
+ 14002 1
+ 7462 14065
= 14083 14084
* 17 7465
+ 14086 5
+ 14087 1
+ 14086 8
= 14088 14089
all 14090
spec 23 13975 1919
spec 14091 13991 14092
spec 14085 5 14093
subst 14020 14022 13982 14082 14094
refl 14015
law 14096
subst 14019 14014 13982 14095 14097
+ 14003 1
+ 13996 14083
= 14099 14100
* 17 874
+ 14102 5
+ 14103 1
+ 14102 8
= 14104 14105
all 14106
spec 23 13974 1919
spec 14107 13992 14108
spec 14101 5 14109
subst 14013 14015 13983 14098 14110
refl 14008
law 14112
subst 14012 14007 13983 14111 14113
+ 14004 1
+ 6141 14099
= 14115 14116
+ 14042 1
+ 6981 8
= 14118 14119
all 14120
spec 23 64 1919
spec 14121 13993 14122
spec 14117 5 14123
subst 14006 14008 13984 14114 14124
= 13988 42
= 13987 1
+ 13975 17
+ 64 14128
* 14129 6644
+ 7462 117
+ 6141 14131
* 14132 6646
= 14133 1
+ 64 13974
+ 14135 13992
+ 6141 13996
+ 14137 1
+ 6141 14018
= 14138 14139
spec 14121 13974 14122
spec 14140 13992 14141
* 64 6644
* 14128 6644
+ 14143 14144
* 6141 6646
* 14131 6646
+ 14146 14147
= 14148 1
+ 14135 14144
+ 14137 14147
= 14151 14138
= 14147 1
+ 13975 13978
+ 14154 13979
+ 7462 13999
+ 14156 1
+ 7462 14032
= 14157 14158
spec 14091 13978 14092
spec 14159 13979 14160
* 13975 6644
* 17 6644
+ 14162 14163
* 7462 6646
* 117 6646
+ 14165 14166
= 14167 1
+ 14154 14163
+ 14156 14166
= 14170 14157
= 14166 1
+ 13380 6981
* 117 51
+ 14174 7461
= 14175 14048
spec 53 17 1919
refl 14173
law 14178
subst 14176 13380 17 14177 14179
* 117 309
+ 14174 331
= 14181 14182
* 132 8
+ 5765 1418
= 14184 14185
all 14186
spec 74 17 1919
spec 14187 51 14188
spec 14183 117 14189
subst 14172 14173 13979 14180 14190
refl 14169
law 14192
subst 14171 14163 13979 14191 14193
+ 1 14166
= 14167 14195
= 14165 1
* 13975 51
* 13975 117
+ 14198 14199
* 7462 51
* 7462 132
+ 14201 14202
= 14203 1
+ 13975 14199
+ 7462 14202
= 14206 14025
= 14202 1
* 6981 117
* 1 14209
* 7461 132
* 5 14211
= 14212 59
* 7461 1
* 117 1418
= 14214 14215
all 8292
spec 86 17 1919
spec 14217 117 14218
spec 14216 117 14219
refl 14210
law 14221
subst 14213 14209 13977 14220 14222
* 7462 1
* 5 14214
= 14224 14225
spec 85 6981 6166
spec 14226 117 14227
subst 14208 14210 13978 14223 14228
refl 14205
law 14230
subst 14207 14199 13978 14229 14231
+ 1 14202
= 14203 14233
spec 53 13975 1919
refl 14200
law 14236
subst 14234 14198 13975 14235 14237
subst 14204 14205 14154 14232 14238
* 7462 309
+ 14201 14224
= 14240 14241
* 14086 8
* 14086 5
* 14086 1
+ 14244 14245
= 14243 14246
all 14247
spec 74 13975 1919
spec 14248 51 14249
spec 14242 117 14250
subst 14197 14200 14154 14239 14251
refl 14164
law 14253
subst 14196 14162 14154 14252 14254
subst 14168 14169 14155 14194 14255
* 14131 1
+ 14224 331
= 14257 14258
* 14087 1
+ 14245 59
= 14260 14261
all 14262
spec 80 13975 1919
spec 14263 17 14264
spec 14259 6644 14265
subst 14153 14164 14155 14256 14266
subst 14153 14155 13992 14161 14267
refl 14150
law 14269
subst 14152 14144 13992 14268 14270
+ 1 14147
= 14148 14272
= 14146 1
* 64 51
* 64 117
+ 14275 14276
* 6141 51
* 6141 132
+ 14278 14279
= 14280 1
+ 64 14276
+ 6141 14279
= 14283 14011
* 6141 1
* 5 70
= 14285 14286
spec 85 5 6166
spec 14287 117 14288
refl 14282
law 14290
subst 14284 14276 13974 14289 14291
+ 1 14279
= 14280 14293
spec 53 64 1919
refl 14277
law 14296
subst 14294 14275 64 14295 14297
subst 14281 14282 14135 14292 14298
* 6141 309
+ 14278 14285
= 14300 14301
* 6981 8
* 6981 5
* 6981 1
+ 14304 14305
= 14303 14306
all 14307
spec 74 64 1919
spec 14308 51 14309
spec 14302 117 14310
subst 14274 14277 14135 14299 14311
refl 14145
law 14313
subst 14273 14143 14135 14312 14314
subst 14149 14150 14136 14271 14315
* 14132 1
+ 14285 14257
= 14317 14318
* 14042 1
+ 14305 59
= 14320 14321
all 14322
spec 80 64 1919
spec 14323 14128 14324
spec 14319 6644 14325
subst 14134 14145 14136 14316 14326
subst 14134 14136 13994 14142 14327
* 14129 376
* 14132 638
= 14330 14317
refl 14329
law 14332
subst 14331 376 6644 6703 14333
* 1 638
= 13987 14335
= 13986 1
+ 64 13975
+ 14338 17
+ 6141 7462
+ 14340 1
+ 6141 14025
= 14341 14342
spec 14121 13975 14122
spec 14343 17 14344
= 13986 8370
= 13985 1
* 1 14035
* 5 25
+ 6141 59
= 14349 14350
spec 73 5 13430
spec 14351 6981 14352
= 13985 59
= 13970 1
= 13970 42
spec 6505 17 6506
refl 522
law 14358
subst 14356 426 6981 14357 14359
subst 14355 14042 14035 14051 14360
refl 525
law 14362
subst 14354 522 14035 14361 14363
subst 14347 14348 14338 14353 14364
refl 526
law 14366
subst 14346 525 14338 14365 14367
subst 14337 14339 14129 14345 14368
refl 527
law 14370
subst 14336 526 14129 14369 14371
subst 14127 14329 14130 14334 14372
subst 14127 14130 13994 14328 14373
refl 528
law 14375
subst 14126 527 13994 14374 14376
subst 13990 13995 13984 14125 14377
subst 13989 528 13984 14378 14376
+ 13978 14035
+ 13975 14380
+ 13974 14381
+ 64 14382
+ 17 14383
+ 17 7461
+ 13999 14385
+ 7462 14386
+ 13996 14387
+ 6141 14388
+ 117 14389
= 14390 1
+ 17 14382
+ 64 14392
+ 117 14388
+ 6141 14394
= 14395 14011
= 14394 1
+ 17 14381
+ 13974 14398
+ 117 14387
+ 13996 14400
= 14401 14018
= 14400 1
+ 17 14380
+ 13975 14404
+ 117 14386
+ 7462 14406
= 14407 14025
= 14406 1
+ 13978 14036
+ 117 14385
+ 13999 14411
= 14412 14032
refl 14410
law 14414
subst 14413 14036 13980 14041 14415
+ 117 14032
+ 13999 118
= 14417 14418
spec 8404 13978 8405
spec 14419 14035 14420
subst 14409 14410 13981 14416 14421
refl 14405
law 14423
subst 14408 14404 13981 14422 14424
+ 117 14025
+ 7462 118
= 14426 14427
spec 8404 13975 8405
spec 14428 14380 14429
subst 14403 14405 13982 14425 14430
refl 14399
law 14432
subst 14402 14398 13982 14431 14433
+ 117 14018
+ 13996 118
= 14435 14436
spec 8404 13974 8405
spec 14437 14381 14438
subst 14397 14399 13983 14434 14439
refl 14393
law 14441
subst 14396 14392 13983 14440 14442
+ 117 14011
+ 6141 118
= 14444 14445
spec 8404 64 8405
spec 14446 14382 14447
subst 14391 14393 13984 14443 14448
= 13972 118
= 13971 1
+ 1 1048
+ 51 14452
* 14453 14035
+ 5 7468
+ 51 14455
* 14456 14385
= 14457 1
+ 13974 14154
+ 64 14459
+ 14035 14460
+ 13996 14156
+ 6141 14462
+ 14385 14463
= 14464 1
+ 13978 6981
+ 13975 14466
+ 13974 14467
+ 64 14468
+ 5 14469
+ 13999 7461
+ 7462 14471
+ 13996 14472
+ 6141 14473
+ 17 14474
= 14475 1
+ 5 14468
+ 64 14477
+ 17 14473
+ 6141 14479
= 14480 14011
= 14479 1
+ 5 14467
+ 13974 14483
+ 17 14472
+ 13996 14485
= 14486 14018
= 14485 1
+ 5 14466
+ 13975 14489
+ 17 14471
+ 7462 14491
= 14492 14025
+ 17 14032
+ 13999 25
= 14494 14495
spec 13617 13978 13618
spec 14496 6981 14497
refl 14490
law 14499
subst 14493 14489 14380 14498 14500
+ 17 14025
+ 7462 25
= 14502 14503
spec 13617 13975 13618
spec 14504 14466 14505
subst 14488 14490 14381 14501 14506
refl 14484
law 14508
subst 14487 14483 14381 14507 14509
+ 17 14018
+ 13996 25
= 14511 14512
spec 13617 13974 13618
spec 14513 14467 14514
subst 14482 14484 14382 14510 14515
refl 14478
law 14517
subst 14481 14477 14382 14516 14518
+ 17 14011
+ 6141 25
= 14520 14521
spec 13617 64 13618
spec 14522 14468 14523
subst 14476 14478 14383 14519 14524
+ 6981 14460
+ 5 14526
+ 7461 14463
+ 17 14528
= 14529 25
= 14528 1
+ 6981 14459
+ 64 14532
+ 7461 14462
+ 6141 14534
= 14535 14011
= 14534 1
+ 6981 14154
+ 13974 14538
+ 7461 14156
+ 13996 14540
= 14541 14018
= 14540 1
+ 6981 13978
+ 13975 14544
+ 7461 13999
+ 7462 14546
= 14547 14025
spec 14049 13978 14050
refl 14545
law 14550
subst 14548 14544 14466 14549 14551
+ 7461 14025
+ 7462 14047
= 14553 14554
+ 7465 8
+ 7465 1
+ 5 14557
= 14556 14558
all 14559
spec 34 6981 1919
spec 14560 13975 14561
spec 14555 13978 14562
subst 14543 14545 14467 14552 14563
refl 14539
law 14565
subst 14542 14538 14467 14564 14566
+ 7461 14018
+ 13996 14047
= 14568 14569
spec 14560 13974 14561
spec 14570 14154 14571
subst 14537 14539 14468 14567 14572
refl 14533
law 14574
subst 14536 14532 14468 14573 14575
+ 7461 14011
+ 6141 14047
= 14577 14578
spec 14560 64 14561
spec 14579 14459 14580
subst 14531 14533 14469 14576 14581
refl 14527
law 14583
subst 14530 14526 14469 14582 14584
+ 14385 1
+ 17 14047
= 14586 14587
spec 13284 6981 13285
spec 14588 14460 14589
subst 14465 14527 14470 14585 14590
subst 14465 14470 14383 14525 14591
* 51 14035
* 14452 14035
+ 14593 14594
* 51 14385
* 14455 14385
+ 14596 14597
= 14598 1
+ 14035 14594
+ 14385 14597
= 14601 14586
= 14597 1
+ 13974 13978
+ 14338 14604
+ 13996 13999
+ 14340 14606
= 14607 1
+ 13975 14604
+ 64 14609
+ 7462 14606
+ 6141 14611
= 14612 14011
+ 7462 14018
+ 13996 14025
= 14614 14615
+ 14086 1
+ 5 14617
= 14089 14618
all 14619
spec 34 13975 1919
spec 14620 13974 14621
spec 14616 13978 14622
refl 14610
law 14624
subst 14613 14609 14459 14623 14625
spec 14343 14604 14344
subst 14608 14610 14460 14626 14627
* 1048 14035
+ 14348 14629
* 5 14385
* 7468 14385
+ 14631 14632
= 14633 1
+ 14338 14629
+ 14340 14632
= 14636 14341
= 14632 1
* 1048 5
* 1048 6981
+ 14639 14640
* 7468 17
* 7468 7461
+ 14642 14643
= 14644 1
+ 13974 14640
+ 13996 14643
= 14647 14018
= 14643 1
* 117 6981
* 1 14650
* 132 7461
* 5 14652
= 14653 59
= 14652 1
* 426 117
* 7451 132
= 14657 3850
refl 14656
law 14659
subst 14658 426 6981 14357 14660
= 1 14657
* 7451 1
* 132 331
= 14663 14664
spec 7495 17 7496
spec 14665 117 14666
subst 14662 14656 14650 14667 14660
subst 14655 14656 14209 14661 14668
subst 14655 14209 13977 14220 14669
refl 14651
law 14671
subst 14654 14650 13977 14670 14672
spec 8281 6981 8282
subst 14649 14651 13978 14673 14674
refl 14646
law 14676
subst 14648 14640 13978 14675 14677
+ 1 14643
= 14644 14679
= 14642 1
* 1 153
* 5 151
= 14683 59
refl 14682
law 14685
subst 14684 153 6493 6507 14686
spec 8281 5 8282
subst 14681 14682 13974 14687 14688
refl 14641
law 14690
subst 14680 14639 13974 14689 14691
subst 14645 14646 14604 14678 14692
* 7468 25
+ 14642 8279
= 14694 14695
* 7470 8
* 7470 5
* 7470 1
+ 14698 14699
= 14697 14700
all 14701
spec 74 1048 1919
spec 14702 5 14703
spec 14696 6981 14704
subst 14638 14641 14604 14693 14705
refl 14635
law 14707
subst 14637 14629 14604 14706 14708
+ 1 14632
= 14633 14710
refl 14630
law 14712
subst 14711 14348 14338 14353 14713
subst 14634 14635 14605 14709 14714
* 14455 1
+ 59 8279
= 14716 14717
spec 79 1048 13456
spec 14718 14035 14719
subst 14603 14630 14605 14715 14720
subst 14603 14605 14460 14628 14721
refl 14600
law 14723
subst 14602 14594 14460 14722 14724
+ 1 14597
= 14598 14726
= 14596 1
* 51 6981
+ 238 14729
* 51 7461
+ 5709 14731
= 14732 1
+ 5 14729
+ 17 14731
= 14735 25
spec 56 6981 1919
refl 14734
law 14738
subst 14736 14729 6981 14737 14739
+ 1 14731
= 14732 14741
refl 14730
law 14743
subst 14742 238 5 6660 14744
subst 14733 14734 14035 14740 14745
* 51 25
+ 5709 55
= 14747 14748
* 51 8
+ 238 55
= 14750 14751
all 14752
spec 74 51 1919
spec 14753 5 14754
spec 14749 6981 14755
subst 14728 14730 14035 14746 14756
refl 14595
law 14758
subst 14727 14593 14035 14757 14759
subst 14599 14600 14461 14725 14760
* 14456 1
+ 55 14716
= 14762 14763
spec 6672 14452 6673
spec 14764 14035 14765
subst 14458 14595 14461 14761 14766
subst 14458 14461 14383 14592 14767
* 14453 522
* 14456 13970
= 14770 14762
refl 14769
law 14772
subst 14771 522 14035 14361 14773
* 1 13970
= 13971 14775
= 743 1
+ 14452 51
+ 14455 51
= 14779 1
+ 51 1048
+ 1 14781
+ 5 309
+ 51 8
= 14783 14784
spec 34 1 1919
spec 33 51 14786
spec 14785 1048 14787
+ 1048 51
+ 1 14789
+ 7468 51
+ 5 14791
= 14792 8
+ 7468 1
+ 1 7468
= 14794 14795
spec 15 1048 1919
spec 14796 51 14797
refl 14790
law 14799
subst 14793 14789 14781 14798 14800
+ 14455 1
+ 5 14794
= 14802 14803
spec 22 1048 13326
spec 14804 51 14805
subst 14780 14790 14782 14801 14806
subst 14780 14782 14453 14788 14807
s 14452
= 1 14779
+ 14452 0
s 14811
+ 14455 0
s 14813
= 14814 198
add0 14452
law 14816
refl 14812
law 14818
subst 14815 14811 14452 14817 14819
addS 14452 0
law 14821
subst 14780 14812 14809 14820 14822
refl 14778
law 14824
subst 14810 14778 14809 14823 14825
= 743 198
= 645 1
* 6644 1
* 6646 5
= 14830 1
+ 55 331
+ 238 5765
= 14833 1
+ 1 331
+ 5 5765
= 14836 8
refl 14835
law 14838
subst 14837 331 1048 8285 14839
+ 1 5765
= 14833 14841
refl 14832
law 14843
subst 14842 55 1 5673 14844
subst 14834 14835 14452 14840 14845
spec 6667 1 6674
subst 14831 14832 14452 14846 14847
= 645 64
refl 381
law 14850
subst 14849 376 6644 6703 14851
subst 14828 14829 14452 14848 14852
refl 521
law 14854
subst 14827 381 14452 14853 14855
subst 14777 14809 14778 14826 14856
subst 14777 14778 14453 14808 14857
refl 523
law 14859
subst 14776 521 14453 14858 14860
subst 14451 14769 14454 14774 14861
subst 14451 14454 14383 14768 14862
refl 524
law 14864
subst 14450 523 14383 14863 14865
subst 13973 14384 13984 14449 14866
subst 13973 13984 528 14379 14867
gen 14868
gen 14869
gen 14870
gen 14871
mp 533 13969 14872
intro 14873
imp 500 12748
all 14875
imp 14876 89
all 14877
imp 14878 89
imp 209 14879
all 14880
spec 14880 1 1919
mp 97 14882 5869
intro 14883
imp 380 12748
all 14885
imp 14886 89
all 14887
imp 14888 89
imp 456 14889
imp 14880 14890
all 14891
imp 5564 511
all 14893
imp 14894 89
all 14895
imp 14896 89
imp 102 14897
ind 14880
* 6 117
s 14900
* 14901 1
* 258 0
s 14903
= 14902 14904
imp 14905 89
all 14906
imp 14907 89
imp 5564 14908
all 14909
spec 14895 0 1919
mp 14910 14911 5592
intro 14912
intro 14913
mp 14898 14899 14914
spec 11953 5 11954
mp 107 14916 11956
mp 456 14917 1919
mp 209 1919 14918
= 7 638
imp 14920 89
all 14921
imp 14922 89
* 11439 17
s 14924
= 12758 14925
imp 14926 89
all 14927
imp 14928 89
imp 14923 14929
all 14930
imp 14931 89
all 14932
imp 14933 89
* 461 5
= 14935 12954
imp 14936 89
all 14937
imp 14938 89
imp 14939 89
all 14940
= 118 117
imp 14942 89
all 14943
imp 14944 89
* 591 5
= 14946 12965
imp 14947 89
all 14948
imp 14949 89
imp 14950 89
all 14951
imp 14952 89
imp 6389 14953
imp 12893 14954
imp 11437 14955
imp 11434 14956
imp 10992 2036
imp 322 14958
all 14959
* 762 5
s 12990
= 14961 14962
imp 14963 89
all 14964
imp 14965 89
imp 14966 89
all 14967
imp 14968 89
imp 456 14969
imp 11560 14970
imp 14960 14971
imp 11483 14972
all 14973
= 309 596
imp 14975 89
all 14976
imp 14977 89
imp 441 2171
imp 322 14979
all 14980
* 795 5
* 10714 1
s 14983
= 14982 14984
imp 14985 89
all 14986
imp 14987 89
imp 14988 89
all 14989
imp 14990 89
imp 456 14991
imp 452 14992
imp 14981 14993
imp 14978 14994
all 14995
all 14996
spec 477 117 1919
spec 14997 17 14998
spec 14974 17 14999
spec 14957 5 15000
mp 437 15001 1919
mp 448 15002 1919
spec 97 17 1919
mp 14945 15003 15004
mp 817 15005 1919
= 7 640
imp 15007 89
all 15008
imp 15009 89
* 13095 17
s 15011
= 13127 15012
imp 15013 89
all 15014
imp 15015 89
imp 15010 15016
all 15017
imp 15018 89
all 15019
imp 15020 89
= 7 866
imp 15022 89
all 15023
imp 15024 89
* 11704 1
* 11735 17
s 15027
= 15026 15028
imp 15029 89
all 15030
imp 15031 89
imp 15025 15032
all 15033
imp 15034 89
all 15035
imp 15036 89
* 132 15012
+ 15038 17
* 13095 15039
s 15040
= 13127 15041
imp 15042 89
all 15043
imp 15044 89
imp 15010 15045
all 15046
* 17 12954
+ 15048 1
spec 15035 15049 1919
* 795 1
= 15051 5
imp 15052 89
all 15053
imp 15054 89
s 13203
* 12807 15056
* 117 15056
+ 15058 5
* 11439 15059
s 15060
= 1 15041
* 13095 1
s 15063
* 132 15064
+ 15065 1
* 13095 15066
s 15067
* 13097 15064
= 15068 15069
* 11735 1
s 15071
* 5 15072
+ 15073 1
* 11735 15074
s 15075
* 11735 5
s 15077
* 15078 15072
= 15076 15079
all 15080
spec 488 11439 1919
spec 15081 117 15082
spec 15070 5 15083
refl 15061
law 15085
subst 15062 15061 15057 15084 15086
imp 1888 89
* 13097 15012
= 13127 15089
imp 15090 89
all 15091
imp 15092 89
* 11735 272
s 15094
= 15051 15095
imp 15096 89
all 15097
imp 15098 89
* 15095 5
= 15051 15100
imp 15101 89
all 15102
imp 15103 89
imp 15099 15104
= 13047 17
imp 15106 89
all 15107
imp 15108 89
= 13047 69
imp 15110 89
all 15111
imp 15112 89
imp 15109 15113
all 15114
* 198 589
s 15116
spec 342 15117 1919
spec 15115 12807 15118
spec 15105 15056 15119
= 15026 15095
imp 15121 89
all 15122
imp 15123 89
imp 13124 15124
spec 15125 1 1919
spec 214 132 12698
spec 345 1 1919
spec 344 132 15128
mp 15010 15129 1919
mp 4142 15127 15130
mp 15088 15131 1919
mp 5839 15126 15132
mp 13131 15120 15133
mp 15093 1919 15134
intro 15135
* 11735 117
s 15137
* 15095 15138
= 15026 15139
imp 15140 89
all 15141
imp 15142 89
subst 4830 1 132 1919 4998
* 866 767
s 15145
* 15146 1
= 15147 5
imp 15148 89
all 15149
imp 15150 89
* 15056 12807
= 1 15089
* 13097 1
* 1 13097
= 15154 15155
spec 66 12807 1919
spec 15156 15056 15157
refl 15057
law 15159
subst 15153 15057 15152 15158 15160
* 10684 1
= 15162 15012
imp 15163 89
all 15164
imp 15165 89
= 15147 15138
imp 15167 89
all 15168
imp 15169 89
* 15138 5
= 15147 15171
imp 15172 89
all 15173
imp 15174 89
imp 15170 15175
* 1286 800
s 15177
* 15178 1
= 15179 17
imp 15180 89
all 15181
imp 15182 89
= 15179 69
imp 15184 89
all 15185
imp 15186 89
imp 15183 15187
all 15188
spec 342 10655 1919
spec 15189 15056 15190
spec 15176 12807 15191
* 10655 17
= 15193 15056
spec 15164 17 1919
mp 15194 15195 1919
intro 15196
mp 15166 15192 15197
subst 15151 15152 15057 15161 15198
subst 15143 132 1 15144 15199
mp 15093 1919 15200
intro 15201
mp 15088 15136 15202
intro 15203
dne 15204
subst 15055 15057 15061 15087 15205
intro 15206
gen 15207
mp 15047 15050 15208
intro 15209
mp 15037 1919 15210
intro 15211
gen 15212
mp 14938 1919 15213
intro 15214
dne 15215
mp 15021 1919 15216
intro 15217
gen 15218
mp 14941 15006 15219
intro 15220
dne 15221
mp 14934 1919 15222
intro 15223
gen 15224
mp 14878 14919 15225
intro 15226
dne 15227
intro 15228
intro 15229
gen 15230
mp 14892 14915 15231
mp 14881 14884 15232
intro 15233
intro 15234
gen 15235
gen 15236
mp 520 14874 15237
intro 15238
* 17 6459
+ 15240 5
* 117 15241
s 15242
= 15243 1
* 17 17
* 5 15245
* 1 15246
+ 1369 6141
+ 15247 15248
+ 51 15249
s 426
* 15251 6459
= 1 15252
= 15252 1
+ 51 6141
+ 51 1369
* 15255 15256
+ 51 6981
* 15258 6494
= 15259 1
+ 15247 6141
+ 15256 15261
* 5 13977
+ 15263 6981
+ 6494 15264
= 15265 1
+ 1369 15261
+ 51 15267
+ 6493 15264
+ 51 15269
= 15270 309
+ 15263 1
+ 6493 15272
+ 6493 1
+ 15263 15274
= 15273 15275
+ 6498 8
+ 5 6499
= 15277 15278
all 15279
spec 34 1369 1919
spec 15280 15247 15281
spec 15276 6141 15282
refl 15268
law 15284
subst 15271 15267 15249 15283 15285
+ 6494 1
+ 51 15274
= 15287 15288
+ 6668 1
= 15290 14784
all 15291
spec 23 51 1919
spec 15292 1369 15293
spec 15289 15261 15294
subst 15266 15268 15250 15286 15295
* 51 15256
* 6141 15256
+ 15297 15298
* 51 6494
* 6981 6494
+ 15300 15301
= 15302 1
+ 15256 15298
+ 6494 15301
= 15305 15287
= 15301 1
+ 6141 15247
+ 6981 1
+ 1 6981
= 15309 15310
spec 15 6141 1919
spec 15311 15247 15312
* 6141 1369
+ 14278 15314
* 6981 51
* 6981 6493
+ 15316 15317
= 15318 1
+ 6141 15314
+ 6981 15317
= 15321 15309
= 15317 1
* 1 15245
* 5 15324
* 5 13976
* 17 15326
= 15327 1
* 64 15245
spec 14287 15245 14288
* 59 15245
* 69 13976
* 1 13976
= 15332 15333
= 70 1369
spec 66 5 1919
spec 15335 1 15336
refl 15331
law 15338
subst 15334 59 64 15337 15339
= 1 15332
spec 7480 1 7481
spec 84 15245 15342
subst 15341 15331 15325 15343 15339
subst 15328 15331 15329 15340 15344
subst 15328 15329 15247 15330 15345
* 17 1369
* 5 15347
* 117 6493
* 17 15349
= 15350 70
= 15349 1
* 1369 17
* 6493 1
* 5 331
= 15354 15355
spec 85 17 6166
spec 15356 17 15357
* 70 17
* 153 117
= 15360 1048
= 331 1048
spec 66 17 1919
spec 15362 1 15363
refl 15359
law 15365
subst 15361 70 1369 15364 15366
= 1 15360
spec 14217 1 14218
spec 7479 17 15369
subst 15368 15359 15347 15370 15366
subst 15352 15359 15353 15367 15371
subst 15352 15353 15324 15358 15372
refl 15348
law 15374
subst 15351 15347 15324 15373 15375
* 17 331
= 14305 15377
spec 7480 17 7481
spec 15378 1369 15379
subst 15323 15348 15325 15376 15380
subst 15323 15325 15247 15346 15381
refl 15320
law 15383
subst 15322 15314 15247 15382 15384
+ 1 15317
= 15318 15386
spec 53 6141 1919
refl 15315
law 15389
subst 15387 14278 6141 15388 15390
subst 15319 15320 15308 15385 15391
* 6981 309
+ 15316 14305
= 15393 15394
* 7461 8
+ 7464 14214
= 15396 15397
all 15398
spec 74 6141 1919
spec 15399 51 15400
spec 15395 1369 15401
subst 15307 15315 15308 15392 15402
subst 15307 15308 15261 15313 15403
refl 15304
law 15405
subst 15306 15298 15261 15404 15406
+ 1 15301
= 15302 15408
= 15300 1
* 51 51
* 51 1369
+ 15411 15412
* 51 6493
+ 15411 15414
= 15415 1
+ 51 15412
+ 51 15414
= 15418 309
spec 56 1369 1919
refl 15417
law 15421
subst 15419 15412 1369 15420 15422
+ 1 15414
= 15415 15424
spec 56 51 1919
refl 15413
law 15427
subst 15425 15411 51 15426 15428
subst 15416 15417 15256 15423 15429
* 51 309
+ 15411 55
= 15431 15432
spec 14753 51 14754
spec 15433 1369 15434
subst 15410 15413 15256 15430 15435
refl 15299
law 15437
subst 15409 15297 15256 15436 15438
subst 15303 15304 15262 15407 15439
* 15258 1
+ 55 14305
= 15441 15442
spec 6672 6141 6673
spec 15443 15256 15444
subst 15260 15299 15262 15440 15445
subst 15260 15262 15250 15296 15446
* 15255 479
* 15258 6459
= 15449 15441
= 6459 1
+ 1369 51
+ 1 6493
= 15274 15453
spec 15 1369 1919
spec 15454 51 15455
s 1369
= 1 6497
= 6497 1
+ 1369 0
s 15460
= 6518 198
add0 1369
law 15463
refl 15461
law 15465
subst 15462 15460 1369 15464 15466
addS 1369 0
law 15468
subst 15459 15461 15457 15467 15469
refl 15452
law 15471
subst 15458 15452 15457 15470 15472
= 6459 198
refl 479
law 15475
subst 15474 70 1369 15364 15476
subst 15451 15457 15452 15473 15477
subst 15451 15452 15256 15456 15478
refl 15448
law 15480
subst 15450 479 15256 15479 15481
* 1 6459
= 15252 15483
= 15251 1
+ 6141 51
spec 15311 51 15312
s 6141
+ 6981 51
= 1 15489
= 15489 1
+ 6141 0
s 15492
+ 6981 0
s 15494
= 15495 198
add0 6141
law 15497
refl 15493
law 15499
subst 15496 15492 6141 15498 15500
addS 6141 0
law 15502
subst 15491 15493 15488 15501 15503
refl 15486
law 15505
subst 15490 15486 15488 15504 15506
= 15251 198
spec 15362 5 15363
refl 484
law 15510
subst 15508 69 6141 15509 15511
subst 15485 15488 15486 15507 15512
subst 15485 15486 15255 15487 15513
refl 485
law 15515
subst 15484 484 15255 15514 15516
subst 15254 15448 15257 15482 15517
subst 15254 15257 15250 15447 15518
subst 15253 485 15250 15519 15516
+ 15249 51
+ 6493 6981
+ 15263 15522
+ 15523 51
= 15524 1
+ 51 15248
+ 15247 15526
+ 15263 309
+ 51 15272
= 15528 15529
* 17 13998
+ 15531 8
+ 15531 1
+ 5 15533
= 15532 15534
all 15535
spec 34 15247 1919
spec 15536 51 15537
spec 15530 15248 15538
+ 15248 51
+ 15247 15540
+ 15522 51
+ 15263 15542
= 15543 15272
= 15542 1
+ 1369 15255
+ 6493 309
= 15547 15288
spec 15280 51 15281
spec 15548 6141 15549
+ 1369 15486
+ 6493 15489
= 15552 15274
refl 15551
law 15554
subst 15553 15486 15255 15487 15555
+ 15522 1
+ 6493 15309
= 15557 15558
+ 6498 5
+ 15560 1
= 15561 15277
all 15562
spec 23 1369 1919
spec 15563 6141 15564
spec 15559 51 15565
subst 15545 15551 15546 15556 15566
subst 15545 15546 15526 15550 15567
refl 15541
law 15569
subst 15544 15540 15526 15568 15570
+ 15523 1
+ 15263 15557
= 15572 15573
+ 15531 5
+ 15575 1
= 15576 15532
all 15577
spec 23 15247 1919
spec 15578 15248 15579
spec 15574 51 15580
subst 15525 15541 15527 15571 15581
subst 15525 15527 15250 15539 15582
s 15249
= 1 15524
+ 15249 0
s 15586
+ 15523 0
s 15588
= 15589 198
add0 15249
law 15591
refl 15587
law 15593
subst 15590 15586 15249 15592 15594
addS 15249 0
law 15596
subst 15525 15587 15584 15595 15597
refl 15521
law 15599
subst 15585 15521 15584 15598 15600
= 15243 198
= 15242 1
* 1 6141
+ 15604 5
+ 1 15605
* 17 15606
* 5 6981
+ 15608 17
+ 5 15609
* 117 15610
= 15611 1
* 17 15605
+ 70 15613
* 117 15609
+ 153 15615
= 15616 1
+ 1369 15613
+ 6493 15615
= 15619 15274
= 15615 1
* 17 15604
+ 15622 69
* 117 15608
+ 15624 426
= 15625 1
+ 15247 69
+ 15263 426
= 15628 15272
refl 15627
law 15630
subst 15629 69 6141 15509 15631
+ 1 426
= 15625 15633
= 15624 1
* 17 6141
* 1 15636
* 5 14650
= 15638 59
= 14650 1
* 6141 17
spec 15378 17 15379
* 69 17
= 14656 1048
refl 15643
law 15645
subst 15644 69 6141 15509 15646
= 1 14656
* 117 70
= 1225 15649
spec 14217 5 14218
spec 15650 17 15651
subst 15648 15643 15636 15652 15646
subst 15640 15643 15641 15647 15653
subst 15640 15641 15246 15642 15654
refl 15637
law 15656
subst 15639 15636 15246 15655 15657
* 1369 6141
spec 15356 6141 15357
* 70 6141
* 153 6981
= 15662 13975
refl 15661
law 15664
subst 15663 70 1369 15364 15665
= 1 15662
spec 7479 6141 15369
subst 15667 15661 15622 15668 15665
subst 15635 15661 15659 15666 15669
subst 15635 15659 15637 15660 15670
subst 15635 15637 15247 15658 15671
refl 15623
law 15673
subst 15634 15622 15247 15672 15674
subst 15626 15627 15261 15632 15675
+ 15608 1
* 117 15677
+ 15624 331
= 15678 15679
spec 14187 15604 14188
spec 15680 5 15681
subst 15621 15623 15261 15676 15682
refl 15618
law 15684
subst 15620 15613 15261 15683 15685
+ 1 15615
= 15616 15687
refl 15614
law 15689
subst 15688 70 1369 15364 15690
subst 15617 15618 15267 15686 15691
spec 14187 1 14188
spec 13393 15605 15693
subst 15612 15614 15267 15692 15694
subst 15612 15267 15249 15283 15695
= 15242 331
= 15241 1
+ 15605 1
+ 15609 5
= 15700 1
+ 15604 13
+ 15608 8
+ 5 15677
= 15703 15704
* 17 7461
+ 15706 8
+ 15706 1
+ 5 15708
= 15707 15709
all 15710
spec 34 15604 1919
spec 15711 1 15712
spec 15705 5 15713
+ 15604 8
+ 15608 18
= 15716 15677
refl 15715
law 15718
subst 15717 8 13 13575 15719
+ 15609 1
+ 15608 25
= 15721 15722
+ 15706 5
+ 15724 1
= 15725 15707
all 15726
spec 23 15604 1919
spec 15727 5 15728
spec 15723 1 15729
subst 15701 15715 15702 15720 15730
subst 15701 15702 15606 15714 15731
= 15241 13
= 15240 1
* 5 15256
* 17 6494
= 15736 1
+ 5 15604
spec 12721 15604 12722
* 5 1369
+ 13377 15740
* 17 6493
+ 13380 15742
= 15743 1
+ 5 15740
+ 17 15742
= 15746 25
= 15742 1
* 64 17
spec 14287 17 14288
* 59 17
* 69 117
= 15752 1048
refl 15751
law 15754
subst 15753 59 64 15337 15755
= 1 15752
spec 84 17 15342
subst 15757 15751 15740 15758 15755
subst 15748 15751 15749 15756 15759
subst 15748 15749 15604 15750 15760
refl 15745
law 15762
subst 15747 15740 15604 15761 15763
+ 1 15742
= 15743 15765
refl 15741
law 15767
subst 15766 13377 5 8080 15768
subst 15744 15745 15738 15764 15769
spec 13409 1369 13410
subst 15737 15741 15738 15770 15771
subst 15737 15738 15605 15739 15772
= 15240 70
refl 480
law 15775
subst 15774 479 15256 15479 15776
subst 15734 15735 15605 15773 15777
refl 481
law 15779
subst 15733 480 15605 15778 15780
subst 15698 15699 15606 15732 15781
refl 482
law 15783
subst 15697 481 15606 15782 15784
subst 15603 15607 15249 15696 15785
refl 483
law 15787
subst 15602 482 15249 15786 15788
subst 15244 15584 15521 15601 15789
subst 15244 15521 15250 15583 15790
subst 15244 15250 485 15520 15791
gen 15792
gen 15793
gen 15794
mp 489 15239 15795
intro 15796
* 10037 5
* 10655 1
s 15799
= 15798 15800
imp 15801 89
all 15802
imp 15803 89
imp 15804 89
all 15805
imp 15806 89
= 58 272
imp 15808 89
all 15809
spec 11436 198 1919
spec 313 1 1919
mp 313 15811 15812
= 118 132
imp 15814 89
all 15815
imp 15816 89
imp 712 191
imp 11287 15818
spec 5581 17 5582
spec 15819 117 15820
+ 198 5
= 15822 17
spec 498 5 1919
+ 6 17
= 15825 1
+ 51 13
+ 173 5
= 1 15828
= 15828 1
+ 8342 5
= 15831 1
+ 51 18
= 15833 309
refl 14784
law 15835
subst 15834 8 13 13575 15836
+ 8342 1
+ 51 25
= 15838 15839
spec 15292 5 15293
spec 15840 1 15841
subst 15832 14784 15827 15837 15842
= 15828 13
= 173 1
spec 12721 51 12722
= 1 8369
= 8369 1
= 8376 198
add0 5
law 15850
refl 5741
law 15852
subst 15849 5740 5 15851 15853
addS 5 0
law 15855
subst 15848 5741 6 15854 15856
refl 5735
law 15858
subst 15847 5735 6 15857 15859
subst 15845 5735 6668 15846 15860
refl 7
law 15862
subst 15844 6 6668 15861 15863
subst 15830 15290 15827 15843 15864
subst 15829 7 15827 15865 15863
+ 309 5
spec 15292 1 15293
spec 15291 5 15868
= 15825 42
refl 15822
law 15871
subst 15870 198 309 5761 15872
subst 15826 15867 15827 15869 15873
subst 15826 15827 7 15866 15874
subst 15826 7 17 1919 15875
mp 15823 15824 15876
intro 15877
mp 500 15821 15878
mp 15817 15879 1919
mp 6389 15813 15880
* 11582 5
s 15162
= 15882 15883
imp 15884 89
all 15885
imp 15886 89
imp 15887 89
all 15888
imp 15889 89
* 10037 1
* 10036 10036
* 10036 15892
s 15893
= 15891 15894
imp 15895 89
all 15896
= 309 10036
imp 15898 89
all 15899
imp 15900 89
spec 424 457 1919
= 309 645
imp 15903 89
all 15904
imp 15905 89
imp 322 15906
imp 12901 15907
spec 329 173 1919
spec 15908 272 15909
mp 12897 15910 12932
mp 11483 15911 1919
mp 15901 15902 15912
* 640 767
s 15914
* 15915 5
s 15147
= 15916 15917
imp 15918 89
all 15919
imp 15920 89
imp 15921 89
all 15922
imp 15923 89
* 638 11581
* 6419 15925
+ 15926 5
* 11582 15927
= 15928 15883
imp 15929 89
all 15930
imp 15931 89
* 376 10036
* 5215 15933
+ 15934 1
spec 15922 15935 1919
* 10037 15935
* 10655 15934
s 15938
= 15937 15939
spec 15930 15934 1919
= 15928 1
* 10037 15934
+ 15943 15891
* 11582 15926
+ 15945 15882
= 15946 1
+ 15943 15894
* 11581 11581
* 11581 15949
s 15950
+ 15945 15951
= 15952 1
* 590 15934
s 15954
+ 15943 15955
* 10593 15926
s 15957
+ 15945 15958
= 15959 1
+ 10037 590
* 15961 15934
s 15962
+ 11582 10593
* 15964 15926
s 15965
* 1 15926
s 15967
= 15966 15968
= 1 10684
= 10684 1
+ 376 173
* 15972 589
s 15973
+ 638 376
* 15975 596
s 15976
= 15977 1
+ 10036 590
s 15979
= 1 15964
+ 11582 1
+ 11581 1
s 15983
= 15982 15984
spec 11 10036 1919
spec 15985 590 15986
refl 15961
law 15988
subst 15981 15961 15980 15987 15989
= 15977 198
* 15975 1
+ 648 381
= 15992 15993
+ 640 5
* 15995 1
+ 12178 59
= 15996 15997
all 15998
spec 80 376 1919
spec 15999 173 16000
spec 15994 589 16001
refl 15974
law 16003
subst 15991 15973 15979 16002 16004
subst 15978 15980 15961 15990 16005
s 6156
= 10684 16007
+ 376 17
s 16009
= 1 15975
addS 376 17
law 16012
refl 15972
law 16014
subst 16011 15972 16010 16013 16015
= 640 198
+ 638 117
= 1 16018
refl 16009
law 16020
subst 16019 16009 132 1919 16021
refl 638
law 16023
subst 16017 132 16009 16022 16024
subst 13546 16010 15972 16016 16025
refl 10655
law 16027
subst 16008 638 15972 16026 16028
subst 15971 15974 15961 16006 16029
subst 15970 10655 15961 16030 16028
refl 15963
law 16032
subst 15969 15961 10655 16031 16033
+ 15943 15954
s 16035
+ 15945 15957
s 16037
= 16038 198
= 1 15965
* 15964 1
* 11582 1
* 10593 1
+ 16042 16043
= 16041 16044
+ 15915 5
* 16046 1
* 15915 1
+ 16048 59
= 16047 16049
all 16050
spec 80 10037 1919
spec 16051 590 16052
spec 16045 15934 16053
refl 15962
law 16055
subst 16040 15962 16035 16054 16056
refl 16036
law 16058
subst 16039 16035 15962 16057 16059
addS 15943 15954
law 16061
subst 15960 16036 15963 16060 16062
subst 15960 15963 15939 16034 16063
+ 15945 198
= 15952 16065
= 1 15957
= 15957 1
* 173 5215
* 589 15933
* 16069 16070
* 596 15925
* 1 16072
= 16073 15950
* 376 6419
= 1 16075
= 16075 1
* 173 5
* 376 16078
* 376 17
* 638 16080
= 16081 648
refl 16079
law 16083
subst 16082 16078 589 1919 16084
+ 15608 6493
+ 6141 16086
+ 5 16087
= 1 16081
= 16081 1
+ 5 6141
* 6644 16091
* 6646 13979
= 16093 1
+ 16091 16086
+ 13979 1
+ 17 15309
= 16096 16097
spec 13284 6141 13285
spec 16098 16086 16099
* 51 16091
* 117 16091
+ 16101 16102
* 51 13979
* 132 13979
+ 16104 16105
= 16106 1
+ 16091 16102
+ 13979 16105
= 16109 16096
= 16105 1
+ 6493 15608
spec 6501 15608 6502
* 117 6141
+ 153 16114
* 132 6981
+ 151 16116
= 16117 1
+ 6493 16114
+ 6498 16116
= 16120 6499
= 16116 1
* 5 426
* 17 7451
= 16124 70
refl 16123
law 16126
subst 16125 426 6981 14357 16127
* 6493 17
spec 7476 17 7482
* 153 17
* 151 117
= 16132 1048
refl 16131
law 16134
subst 16133 153 6493 6507 16135
= 1 16132
spec 7491 17 7497
subst 16137 16131 16114 16138 16135
subst 16122 16131 16129 16136 16139
subst 16122 16129 16123 16130 16140
subst 16122 16123 15608 16128 16141
refl 16119
law 16143
subst 16121 16114 15608 16142 16144
+ 1 16116
= 16117 16146
refl 16115
law 16148
subst 16147 153 6493 6507 16149
subst 16118 16119 16112 16145 16150
* 132 25
+ 151 1418
= 16152 16153
* 272 8
+ 5804 1273
= 16155 16156
all 16157
spec 74 117 1919
spec 16158 5 16159
spec 16154 6141 16160
subst 16111 16115 16112 16151 16161
subst 16111 16112 16086 16113 16162
refl 16108
law 16164
subst 16110 16102 16086 16163 16165
+ 1 16105
= 16106 16167
= 16104 1
* 51 6141
+ 238 16170
+ 5709 14729
= 16172 1
+ 5 16170
+ 17 14729
= 16175 25
spec 56 6141 1919
refl 16174
law 16178
subst 16176 16170 6141 16177 16179
+ 1 14729
= 16172 16181
refl 16171
law 16183
subst 16182 238 5 6660 16184
subst 16173 16174 16091 16180 16185
spec 14749 6141 14755
subst 16169 16171 16091 16186 16187
refl 16103
law 16189
subst 16168 16101 16091 16188 16190
subst 16107 16108 16095 16166 16191
spec 6667 16091 6674
subst 16094 16103 16095 16192 16193
subst 16094 16095 16088 16100 16194
* 6644 16078
* 6646 16080
= 16197 6665
= 16080 1
* 8342 5
* 6644 17
= 16201 1
+ 238 69
+ 5709 426
= 16204 1
+ 5 69
+ 17 426
= 16207 25
refl 16206
law 16209
subst 16208 69 6141 15509 16210
= 16204 15633
refl 16203
law 16213
subst 16212 238 5 6660 16214
subst 16205 16206 16091 16211 16215
= 14829 14832
spec 6672 17 6673
spec 16217 5 16218
subst 16202 16203 16091 16216 16219
= 16080 1369
refl 16078
law 16222
subst 16221 173 8342 8387 16223
subst 16199 16200 16091 16220 16224
refl 16196
law 16226
subst 16198 16078 16091 16225 16227
* 1 16080
= 16081 16229
subst 16230 376 6644 6703 16084
subst 16090 16196 16092 16228 16231
subst 16090 16092 16088 16195 16232
subst 16089 16079 16088 16233 16084
* 8342 6641
+ 17 6498
* 6644 16236
= 16237 1
+ 6141 15608
+ 6641 16239
+ 6981 15706
+ 16236 16241
= 16242 1
+ 6493 16239
+ 5 16244
+ 6498 16241
+ 17 16246
= 16247 25
= 16246 1
+ 6141 16112
+ 6498 15706
+ 6981 16251
= 16252 15309
refl 16250
law 16254
subst 16253 16112 16086 16113 16255
+ 6498 15309
+ 6981 6499
= 16257 16258
+ 874 8
+ 874 1
+ 5 16261
= 16260 16262
all 16263
spec 34 6493 1919
spec 16264 6141 16265
spec 16259 15608 16266
subst 16249 16250 16087 16256 16267
refl 16245
law 16269
subst 16248 16244 16087 16268 16270
+ 16236 1
+ 17 6499
= 16272 16273
spec 13284 6493 13285
spec 16274 16239 16275
subst 16243 16245 16088 16271 16276
* 51 6641
* 17 6641
+ 16278 16279
* 51 16236
* 117 16236
+ 16281 16282
= 16283 1
+ 6641 16279
+ 16236 16282
= 16286 16272
= 16282 1
+ 69 15742
* 117 6498
+ 426 16290
= 16291 1
+ 6141 15742
+ 6981 16290
= 16294 15309
= 16290 1
* 6141 117
spec 15378 117 15379
* 426 132
= 16299 3850
refl 15752
law 16301
subst 16300 69 6141 15509 16302
= 1 16299
spec 15650 117 15651
subst 16304 15752 15742 16305 16302
subst 16296 15752 16297 16303 16306
subst 16296 16297 15608 16298 16307
refl 16293
law 16309
subst 16295 15742 15608 16308 16310
+ 1 16290
= 16291 16312
refl 16289
law 16314
subst 16313 69 6141 15509 16315
subst 16292 16293 16239 16311 16316
* 117 25
+ 426 331
= 16318 16319
spec 14187 5 14188
spec 16320 6493 16321
subst 16288 16289 16239 16317 16322
refl 16285
law 16324
subst 16287 16279 16239 16323 16325
+ 1 16282
= 16283 16327
= 16281 1
+ 238 15414
* 51 6498
+ 5709 16331
= 16332 1
+ 5 15414
+ 17 16331
= 16335 25
spec 56 6493 1919
refl 16334
law 16338
subst 16336 15414 6493 16337 16339
+ 1 16331
= 16332 16341
refl 16330
law 16343
subst 16342 238 5 6660 16344
subst 16333 16334 6641 16340 16345
spec 14749 6493 14755
subst 16329 16330 6641 16346 16347
refl 16280
law 16349
subst 16328 16278 6641 16348 16350
subst 16284 16285 16240 16326 16351
spec 16217 6641 16218
subst 16238 16280 16240 16352 16353
subst 16238 16240 16088 16277 16354
* 8342 5215
* 6644 6419
= 16357 14829
refl 16356
law 16359
subst 16358 5215 6641 6707 16360
* 1 6419
= 16075 16362
refl 16069
law 16364
subst 16363 173 8342 8387 16365
subst 16077 16356 16235 16361 16366
subst 16077 16235 16088 16355 16367
subst 16077 16088 16079 16234 16368
subst 16077 16079 10036 16085 16369
subst 16076 16069 10036 16370 16365
* 11581 1
= 16372 15950
= 1 16072
= 16072 1
* 589 376
* 16376 10036
* 596 638
* 16378 11581
* 1 11581
= 16379 16380
spec 6157 376 6158
refl 16377
law 16383
subst 16381 16376 10036 16382 16384
= 1 16379
* 16378 1
* 596 648
= 16387 16388
spec 6185 376 6186
spec 16389 10036 16390
subst 16386 16377 16070 16391 16384
subst 16375 16377 15892 16385 16392
refl 16070
law 16394
subst 16374 16070 15892 16393 16395
refl 15893
law 16397
subst 16373 15892 16070 16396 16398
subst 16074 10036 16069 16371 16399
* 6419 1
* 10593 16401
* 16075 2091
= 16402 16403
* 10639 59
* 645 2226
= 16405 16406
all 16407
* 8970 59
* 1021 70
= 16409 16410
all 16411
all 16412
spec 432 173 1919
spec 16413 589 16414
spec 16408 5215 16415
spec 16404 15933 16416
subst 16068 16071 15893 16400 16417
refl 15954
law 16419
subst 16067 15954 15893 16418 16420
refl 15948
law 16422
subst 16066 15893 15954 16421 16423
subst 15953 15956 15939 16064 16424
+ 15945 1
= 15946 16426
refl 15944
law 16428
subst 16427 15891 15894 1919 16429
subst 15947 15948 15939 16425 16430
+ 15926 1
* 11582 16432
+ 15945 16042
= 16433 16434
* 15915 8
+ 15916 16048
= 16436 16437
all 16438
spec 74 10037 1919
spec 16439 15934 16440
spec 16435 1 16441
subst 15942 15944 15939 16431 16442
mp 15940 15941 16443
intro 16444
mp 15932 15936 16445
intro 16446
mp 15924 1919 16447
intro 16448
gen 16449
mp 15897 15913 16450
intro 16451
dne 16452
mp 15890 1919 16453
intro 16454
gen 16455
mp 15810 15881 16456
intro 16457
dne 16458
mp 15807 1919 16459
intro 16460
gen 16461
mp 455 1919 16462
intro 16463
dne 16464
intro 16465
intro 16466
intro 16467
intro 16468
gen 16469
gen 16470
gen 16471
gen 16472
mp 478 15797 16473
intro 16474
* 7451 69
= 16476 1
* 117 83
* 117 69
* 132 16479
= 16480 1
* 117 14286
* 151 153
= 1 16483
spec 7491 70 7497
refl 428
law 16486
subst 16484 428 16482 16485 16487
= 16480 1418
= 16479 1
* 17 153
= 1 16491
= 16491 1
= 16491 70
refl 14286
law 16495
subst 16494 70 1369 15364 16496
subst 16493 15740 15604 15761 16497
subst 16492 14286 15604 16498 16496
* 17 64
= 16114 1
* 1 69
= 16123 59
refl 16502
law 16504
subst 16503 69 6141 15509 16505
* 1369 5
spec 15356 5 15357
* 70 5
= 16131 1369
refl 16509
law 16511
subst 16510 70 1369 15364 16512
= 1 16131
spec 7479 5 15369
subst 16514 16509 16500 16515 16512
subst 16501 16509 16507 16513 16516
subst 16501 16507 16502 16508 16517
subst 16501 16502 15604 16506 16518
= 16479 331
refl 83
law 16521
subst 16520 59 64 15337 16522
subst 16490 16500 15604 16519 16523
subst 16490 15604 14286 16499 16524
refl 16478
law 16526
subst 16489 83 14286 16525 16527
subst 16481 16482 428 16488 16528
spec 14665 59 14666
subst 16477 16478 428 16529 16530
gen 16531
gen 16532
gen 16533
gen 16534
mp 433 16475 16535
intro 16536
spec 415 1 1919
mp 322 16538 1919
* 173 1
* 17 15245
s 16541
= 16540 16542
imp 16543 89
all 16544
imp 16545 89
s 59
* 6 16547
= 16548 419
spec 16544 16547 1919
s 64
* 198 16551
* 1 1
* 1 16553
s 16554
= 16552 16555
subst 1705 5 198 1919 4507
* 6 5
s 16558
* 10272 16559
= 16560 1
+ 16553 16554
+ 16553 16562
+ 16553 16563
+ 1 16564
+ 1 16565
+ 1 16566
+ 51 16567
+ 51 16568
* 198 198
* 198 16570
s 16571
* 6 6
* 6 16573
s 16574
= 1 16575
= 16575 1
+ 16568 51
+ 417 418
+ 417 16579
+ 417 16580
+ 5 16581
+ 5 16582
+ 5 16583
+ 51 16584
+ 16585 51
= 16586 1
+ 16567 51
+ 51 16588
+ 16584 51
+ 51 16590
= 16591 309
= 16590 1
+ 51 16566
+ 1 16594
spec 14785 16566 14787
+ 16566 51
+ 1 16597
+ 16583 51
+ 5 16599
= 16600 8
= 16599 1
+ 51 16565
+ 1 16603
spec 14785 16565 14787
+ 16565 51
+ 1 16606
+ 16582 51
+ 5 16608
= 16609 8
= 16608 1
+ 51 16564
+ 1 16612
spec 14785 16564 14787
+ 16564 51
+ 1 16615
+ 16581 51
+ 5 16617
= 16618 8
= 16617 1
+ 51 16563
+ 16553 16621
+ 417 309
+ 417 1
+ 51 16624
= 16623 16625
+ 15245 8
+ 15245 1
+ 5 16628
= 16627 16629
all 16630
spec 34 16553 1919
spec 16631 51 16632
spec 16626 16563 16633
+ 16563 51
+ 16553 16635
+ 16580 51
+ 417 16637
= 16638 16624
= 16637 1
+ 51 16562
+ 16553 16641
spec 16626 16562 16633
+ 16562 51
+ 16553 16644
+ 16579 51
+ 417 16646
= 16647 16624
= 16646 1
+ 51 16554
+ 16553 16650
spec 16626 16554 16633
+ 16554 51
+ 16553 16653
+ 418 51
+ 417 16655
= 16656 16624
+ 418 1
+ 1 418
= 16658 16659
spec 15 16554 1919
spec 16660 51 16661
refl 16654
law 16663
subst 16657 16653 16650 16662 16664
+ 16579 1
+ 417 16658
= 16666 16667
+ 15245 5
+ 16669 1
= 16670 16627
all 16671
spec 23 16553 1919
spec 16672 16554 16673
spec 16668 51 16674
subst 16649 16654 16651 16665 16675
subst 16649 16651 16641 16652 16676
refl 16645
law 16678
subst 16648 16644 16641 16677 16679
+ 16580 1
+ 417 16666
= 16681 16682
spec 16672 16562 16673
spec 16683 51 16684
subst 16640 16645 16642 16680 16685
subst 16640 16642 16621 16643 16686
refl 16636
law 16688
subst 16639 16635 16621 16687 16689
+ 16581 1
+ 417 16681
= 16691 16692
spec 16672 16563 16673
spec 16693 51 16694
subst 16620 16636 16622 16690 16695
subst 16620 16622 16612 16634 16696
refl 16616
law 16698
subst 16619 16615 16612 16697 16699
+ 16582 1
+ 5 16691
= 16701 16702
spec 22 16564 13326
spec 16703 51 16704
subst 16611 16616 16613 16700 16705
subst 16611 16613 16603 16614 16706
refl 16607
law 16708
subst 16610 16606 16603 16707 16709
+ 16583 1
+ 5 16701
= 16711 16712
spec 22 16565 13326
spec 16713 51 16714
subst 16602 16607 16604 16710 16715
subst 16602 16604 16594 16605 16716
refl 16598
law 16718
subst 16601 16597 16594 16717 16719
+ 16584 1
+ 5 16711
= 16721 16722
spec 22 16566 13326
spec 16723 51 16724
subst 16593 16598 16595 16720 16725
subst 16593 16595 16568 16596 16726
refl 16589
law 16728
subst 16592 16588 16568 16727 16729
+ 16585 1
+ 51 16721
= 16731 16732
spec 15292 16567 15293
spec 16733 51 16734
subst 16587 16589 16569 16730 16735
s 16568
= 1 16586
+ 16568 0
s 16739
+ 16585 0
s 16741
= 16742 198
add0 16568
law 16744
refl 16740
law 16746
subst 16743 16739 16568 16745 16747
addS 16568 0
law 16749
subst 16587 16740 16737 16748 16750
refl 16578
law 16752
subst 16738 16578 16737 16751 16753
= 16575 198
= 16574 1
+ 1 16553
+ 1 16757
+ 51 16758
* 309 16759
+ 5 417
+ 5 16761
+ 51 16762
* 6668 16763
= 16764 1
+ 1 16563
+ 16759 16766
+ 5 16580
+ 16763 16768
= 16769 1
+ 16758 16766
+ 51 16771
+ 16762 16768
+ 51 16773
= 16774 309
= 16773 1
+ 16757 16766
+ 1 16777
+ 16761 16768
+ 5 16779
= 16780 8
= 16779 1
+ 16553 16766
+ 1 16783
+ 417 16768
+ 5 16785
= 16786 8
+ 417 8
+ 5 16624
= 16788 16789
spec 16631 1 16632
spec 16790 16563 16791
refl 16784
law 16793
subst 16787 16783 16565 16792 16794
+ 16761 1
= 16796 16789
spec 22 16553 13326
spec 16797 16766 16798
subst 16782 16784 16566 16795 16799
refl 16778
law 16801
subst 16781 16777 16566 16800 16802
+ 16762 1
+ 5 16796
= 16804 16805
spec 22 16757 13326
spec 16806 16766 16807
subst 16776 16778 16567 16803 16808
refl 16772
law 16810
subst 16775 16771 16567 16809 16811
+ 16763 1
+ 51 16804
= 16813 16814
spec 15292 16758 15293
spec 16815 16766 16816
subst 16770 16772 16568 16812 16817
* 51 16759
* 1 16759
+ 16819 16820
* 51 16763
* 5 16763
+ 16822 16823
= 16824 1
+ 16759 16820
+ 16763 16823
= 16827 16813
= 16823 1
* 1 16758
+ 52 16830
* 5 16762
+ 13377 16832
= 16833 1
+ 1 16830
+ 5 16832
= 16836 8
= 16832 1
* 1 16757
+ 16553 16839
* 5 16761
+ 417 16841
= 16842 16624
* 5 8
+ 417 59
= 16844 16845
spec 73 1 13430
spec 16846 16553 16847
refl 16840
law 16849
subst 16843 16839 16562 16848 16850
spec 16846 16757 16847
subst 16838 16840 16563 16851 16852
refl 16835
law 16854
subst 16837 16830 16563 16853 16855
+ 1 16832
= 16833 16857
refl 16831
law 16859
subst 16858 52 1 13438 16860
subst 16834 16835 16766 16856 16861
spec 13445 16758 13446
subst 16829 16831 16766 16862 16863
refl 16826
law 16865
subst 16828 16820 16766 16864 16866
+ 1 16823
= 16824 16868
= 16822 1
* 51 16758
+ 15411 16871
* 51 16762
+ 15411 16873
= 16874 1
+ 51 16871
+ 51 16873
= 16877 309
= 16873 1
* 51 16757
+ 55 16880
* 51 16761
+ 238 16882
= 16883 1
+ 1 16880
+ 5 16882
= 16886 8
= 16882 1
* 51 16553
+ 55 16889
* 51 417
+ 238 16891
= 16892 1
+ 1 16889
+ 5 16891
= 16895 8
spec 56 16553 1919
refl 16894
law 16898
subst 16896 16889 16553 16897 16899
+ 1 16891
= 16892 16901
refl 16890
law 16903
subst 16902 55 1 5673 16904
subst 16893 16894 16757 16900 16905
spec 14753 1 14754
spec 14752 16553 16907
subst 16888 16890 16757 16906 16908
refl 16885
law 16910
subst 16887 16880 16757 16909 16911
+ 1 16882
= 16883 16913
refl 16881
law 16915
subst 16914 55 1 5673 16916
subst 16884 16885 16758 16912 16917
spec 14752 16757 16907
subst 16879 16881 16758 16918 16919
refl 16876
law 16921
subst 16878 16871 16758 16920 16922
+ 1 16873
= 16874 16924
refl 16872
law 16926
subst 16925 15411 51 15426 16927
subst 16875 16876 16759 16923 16928
spec 15433 16758 15434
subst 16870 16872 16759 16929 16930
refl 16821
law 16932
subst 16869 16819 16759 16931 16933
subst 16825 16826 16767 16867 16934
spec 6672 1 6673
spec 6671 16759 16936
subst 16765 16821 16767 16935 16937
subst 16765 16767 16568 16818 16938
* 309 16570
* 6668 16573
= 16941 6669
= 16573 1
* 309 309
* 6668 6668
= 16945 1
+ 309 16757
spec 15291 16757 15868
* 1 309
+ 15431 16949
* 51 6668
* 5 6668
+ 16951 16952
= 16953 1
+ 309 16949
+ 6668 16952
= 16956 15290
= 16952 1
+ 52 16553
+ 13377 417
+ 1 417
= 16960 16961
refl 16959
law 16963
subst 16962 52 1 13438 16964
spec 13445 1 13446
subst 16958 16959 16757 16965 16966
refl 16955
law 16968
subst 16957 16949 16757 16967 16969
+ 1 16952
= 16953 16971
= 16951 1
+ 15411 238
= 16974 1
+ 51 55
+ 51 238
= 16977 309
refl 16976
law 16979
subst 16978 55 1 5673 16980
+ 1 238
= 16974 16982
refl 15432
law 16984
subst 16983 15411 51 15426 16985
subst 16975 16976 309 16981 16986
spec 15433 1 15434
subst 16973 15432 309 16987 16988
refl 16950
law 16990
subst 16972 15431 309 16989 16991
subst 16954 16955 16947 16970 16992
spec 6671 309 16936
subst 16946 16950 16947 16993 16994
subst 16946 16947 16759 16948 16995
* 309 198
* 6668 6
= 16998 6669
refl 16997
law 17000
subst 16999 198 309 5761 17001
* 1 6
= 16573 17003
refl 16570
law 17005
subst 17004 198 309 5761 17006
subst 16943 16997 16944 17002 17007
subst 16943 16944 16759 16996 17008
refl 16940
law 17010
subst 16942 16570 16759 17009 17011
* 1 16573
= 16574 17013
refl 16571
law 17015
subst 17014 198 309 5761 17016
subst 16756 16940 16760 17012 17017
subst 16756 16760 16568 16939 17018
refl 16572
law 17020
subst 16755 16571 16568 17019 17021
subst 16577 16737 16578 16754 17022
subst 16577 16578 16569 16736 17023
subst 16576 16572 16569 17024 17021
+ 51 309
+ 51 16757
* 17026 17027
+ 51 6668
+ 51 16761
* 17029 17030
= 17031 1
+ 1 16766
+ 51 17033
+ 17027 17034
+ 5 16768
+ 51 17036
+ 17030 17037
= 17038 1
+ 16757 17034
+ 51 17040
+ 16761 17037
+ 51 17042
= 17043 309
= 17042 1
+ 16553 17034
+ 1 17046
+ 417 17037
+ 5 17048
= 17049 8
= 17048 1
+ 16553 17033
+ 51 17052
+ 417 17036
+ 51 17054
= 17055 309
= 17054 1
spec 16790 16766 16791
subst 17057 16784 16566 16795 17058
refl 17053
law 17060
subst 17056 17052 16566 17059 17061
spec 16626 17033 16633
subst 17051 17053 16594 17062 17063
refl 17047
law 17065
subst 17050 17046 16594 17064 17066
spec 16797 17034 16798
subst 17045 17047 16595 17067 17068
subst 17045 16595 16568 16596 17069
refl 17041
law 17071
subst 17044 17040 16568 17070 17072
+ 17030 1
+ 51 16796
= 17074 17075
spec 15292 16757 15293
spec 17076 17034 17077
subst 17039 17041 16569 17073 17078
* 51 17027
* 309 17027
+ 17080 17081
* 51 17030
* 6668 17030
+ 17083 17084
= 17085 1
+ 17027 17081
+ 17030 17084
= 17088 17074
= 17084 1
+ 1 16562
+ 17027 17091
+ 5 16579
+ 17030 17093
= 17094 1
+ 16757 17091
+ 51 17096
+ 16761 17093
+ 51 17098
= 17099 309
= 17098 1
+ 16553 17091
+ 1 17102
+ 417 17093
+ 5 17104
= 17105 8
spec 16790 16562 16791
refl 17103
law 17108
subst 17106 17102 16766 17107 17109
spec 16797 17091 16798
subst 17101 17103 17033 17110 17111
refl 17097
law 17113
subst 17100 17096 17033 17112 17114
spec 17076 17091 17077
subst 17095 17097 17034 17115 17116
* 1 17027
+ 17080 17118
* 5 17030
+ 17083 17120
= 17121 1
+ 17027 17118
+ 17030 17120
= 17124 17074
= 17120 1
+ 52 16839
+ 13377 16841
= 17128 1
+ 1 16839
+ 5 16841
= 17131 8
refl 17130
law 17133
subst 17132 16839 16562 16848 17134
+ 1 16841
= 17128 17136
refl 17127
law 17138
subst 17137 52 1 13438 17139
subst 17129 17130 17091 17135 17140
spec 13445 16757 13446
subst 17126 17127 17091 17141 17142
refl 17123
law 17144
subst 17125 17118 17091 17143 17145
+ 1 17120
= 17121 17147
= 17083 1
+ 15411 16880
+ 15411 16882
= 17151 1
+ 51 16880
+ 51 16882
= 17154 309
refl 17153
law 17156
subst 17155 16880 16757 16909 17157
= 17151 16913
refl 17150
law 17160
subst 17159 15411 51 15426 17161
subst 17152 17153 17027 17158 17162
spec 15433 16757 15434
subst 17149 17150 17027 17163 17164
refl 17119
law 17166
subst 17148 17080 17027 17165 17167
subst 17122 17123 17092 17146 17168
spec 6671 17027 16936
subst 17090 17119 17092 17169 17170
subst 17090 17092 17034 17117 17171
refl 17087
law 17173
subst 17089 17081 17034 17172 17174
+ 1 17084
= 17085 17176
refl 17082
law 17178
subst 17177 17080 17027 17165 17179
subst 17086 17087 17035 17175 17180
* 17029 1
+ 55 6669
= 17182 17183
spec 6672 309 6673
spec 17184 17027 17185
subst 17032 17082 17035 17181 17186
subst 17032 17035 16569 17079 17187
* 198 1
s 17189
* 17026 17190
* 17029 16559
= 17192 17182
= 16559 1
+ 16757 51
+ 16761 51
= 17196 1
+ 51 16553
+ 1 17198
spec 14785 16553 14787
+ 16553 51
+ 1 17201
+ 417 51
+ 5 17203
= 17204 8
= 16624 16961
spec 15 16553 1919
spec 17206 51 17207
refl 17202
law 17209
subst 17205 17201 17198 17208 17210
spec 16797 51 16798
subst 17197 17202 17199 17211 17212
subst 17197 17199 17027 17200 17213
s 16757
= 1 17196
+ 16757 0
s 17217
+ 16761 0
s 17219
= 17220 198
add0 16757
law 17222
refl 17218
law 17224
subst 17221 17217 16757 17223 17225
addS 16757 0
law 17227
subst 17197 17218 17215 17226 17228
refl 17195
law 17230
subst 17216 17195 17215 17229 17231
= 16559 198
= 16558 1
* 309 1
* 6668 5
= 17236 1
+ 55 16553
+ 238 417
= 17239 16961
refl 17238
law 17241
subst 17240 55 1 5673 17242
spec 6671 1 16936
subst 17237 17238 16757 17243 17244
= 16558 64
refl 17189
law 17247
subst 17246 198 309 5761 17248
subst 17234 17235 16757 17245 17249
refl 17190
law 17251
subst 17233 17189 16757 17250 17252
subst 17194 17215 17195 17232 17253
subst 17194 17195 17027 17214 17254
refl 17191
law 17256
subst 17193 17190 17027 17255 17257
* 1 16559
= 16560 17259
s 198
= 10272 1
+ 309 51
+ 6668 51
= 17264 1
+ 51 5732
+ 51 5735
= 17267 309
refl 17266
law 17269
subst 17268 5732 309 5734 17270
spec 15291 51 15868
subst 17265 17266 17026 17271 17272
s 309
= 1 17264
+ 309 0
s 17276
+ 6668 0
s 17278
= 17279 198
add0 309
law 17281
refl 17277
law 17283
subst 17280 17276 309 17282 17284
addS 309 0
law 17286
subst 17265 17277 17274 17285 17287
refl 17263
law 17289
subst 17275 17263 17274 17288 17290
= 10272 198
refl 17261
law 17293
subst 17292 198 309 5761 17294
subst 17262 17274 17263 17291 17295
subst 17262 17263 17026 17273 17296
* 17261 17190
refl 17298
law 17299
subst 17260 17261 17026 17297 17300
subst 16561 17191 17028 17258 17301
subst 16561 17028 16569 17188 17302
subst 16561 16569 16572 17025 17303
subst 16556 198 5 16557 17304
mp 16549 16550 17305
intro 17306
mp 16546 1919 17307
intro 17308
gen 17309
mp 201 16539 17310
intro 17311
dne 17312
intro 17313
gen 17314
mp 425 16537 17315
intro 17316
spec 203 1 1919
imp 322 5846
spec 194 0 1919
spec 17319 1 17320
mp 322 17321 1919
mp 5845 17322 5853
intro 17323
mp 197 17318 17324
intro 17325
gen 17326
mp 416 17317 17327
intro 17328
imp 403 89
all 17330
= 11974 17
imp 17332 89
all 17333
imp 17334 89
imp 17335 89
imp 693 17336
imp 17337 89
imp 17338 89
all 17339
imp 17340 89
* 198 5
spec 393 17342 1919
spec 17341 17 17343
imp 701 89
all 17345
imp 17346 89
spec 17345 1 1919
imp 11981 701
* 458 1
+ 17350 5
= 17351 589
imp 17352 89
all 17353
imp 17354 89
imp 17355 89
imp 9761 17356
imp 17357 89
imp 17358 9770
all 17359
= 396 596
imp 17361 89
all 17362
imp 17363 89
imp 17364 89
imp 262 17365
imp 17366 89
= 596 264
imp 17368 89
all 17369
imp 17370 89
imp 17371 89
imp 262 17372
imp 17373 89
imp 17367 17374
all 17375
all 17376
spec 407 117 1919
spec 17377 17 17378
spec 17360 5 17379
spec 17349 1 17380
mp 403 17381 1919
mp 271 17348 17382
intro 17383
mp 17347 1919 17384
intro 17385
gen 17386
mp 17331 17344 17387
intro 17388
dne 17389
gen 17390
gen 17391
gen 17392
mp 414 17329 17393
intro 17394
mp 402 1919 12120
intro 17396
dne 17397
mp 262 1919 17398
mp 400 1919 1919
intro 17400
intro 17401
mp 402 1919 17402
intro 17403
dne 17404
spec 541 1 1919
= 1 12133
subst 17407 396 132 1919 12143
subst 6203 396 264 12144 17408
mp 265 17406 17409
intro 17410
mp 543 1919 17411
intro 17412
gen 17413
mp 399 17405 17414
intro 17415
dne 17416
mp 268 17399 17417
intro 17418
intro 17419
gen 17420
gen 17421
gen 17422
gen 17423
mp 408 17395 17424
intro 17425
= 382 173
imp 17427 89
all 17428
imp 17429 89
imp 17430 89
imp 380 17431
imp 17432 89
imp 17433 89
all 17434
imp 17435 89
imp 392 17436
all 17437
+ 16540 5
= 17439 0
imp 17440 89
all 17441
imp 17442 89
imp 17443 89
imp 5548 17444
imp 17445 89
imp 17446 89
all 17447
imp 17448 89
ind 392
+ 58 0
= 17451 0
imp 17452 89
all 17453
imp 17454 89
imp 17455 89
imp 313 17456
imp 17457 89
spec 17447 0 1919
mp 313 1919 15812
* 198 0
+ 17461 0
= 17462 0
spec 17453 0 1919
* 6 0
+ 17465 0
= 17466 1
mul0 198
law 17468
add0 17461
law 17470
subst 17467 17461 0 17469 17471
mp 17463 17464 17472
intro 17473
mp 17455 17460 17474
intro 17475
mp 17458 17459 17476
intro 17477
mp 17449 17450 17478
+ 648 5
= 17480 376
imp 17481 89
all 17482
imp 17483 89
imp 17484 89
imp 14923 17485
imp 17486 89
imp 17487 89
all 17488
imp 17489 89
mp 386 1919 1919
intro 17491
intro 17492
mp 388 1919 17493
intro 17494
dne 17495
+ 12178 5
= 17497 638
imp 17498 89
all 17499
imp 17500 89
imp 17501 89
imp 15010 17502
imp 17503 89
imp 17504 89
all 17505
imp 17506 89
= 6 376
imp 17508 89
= 9975 638
imp 17510 89
all 17511
imp 17512 89
+ 648 173
= 17514 376
imp 17515 89
all 17516
imp 17517 89
imp 17518 89
imp 17513 17519
imp 17520 89
spec 17505 6 1919
imp 15845 89
= 9980 5
imp 17524 89
all 17525
imp 17526 89
imp 17523 17527
imp 5578 17528
spec 215 6 1919
spec 17529 376 17530
mp 11308 17531 1919
mp 17509 17532 1919
mp 17513 1919 17533
+ 381 6
= 17535 173
spec 17516 1 1919
+ 645 173
= 17538 1
s 382
s 12165
= 17541 198
refl 17540
law 17543
subst 17542 382 17 1919 17544
addS 381 5
law 17546
subst 17539 17540 173 17545 17547
mp 17536 17537 17548
intro 17549
mp 17518 17534 17550
intro 17551
mp 17521 17522 17552
intro 17553
mp 17507 1919 17554
intro 17555
+ 648 0
= 17557 376
imp 17558 89
all 17559
imp 17560 89
imp 17561 89
imp 12901 17562
imp 17563 89
spec 17505 0 1919
spec 313 117 1919
mp 12901 1919 17566
* 376 198
+ 17568 0
= 17569 173
spec 17559 198 1919
+ 12603 0
= 17572 1
+ 381 376
= 12445 1
+ 64 1
+ 64 173
= 17576 17577
= 1 638
= 1 173
refl 6
law 17581
subst 17580 6 376 1919 17582
refl 376
law 17584
subst 17579 376 6 17583 17585
+ 58 6
refl 17587
law 17588
subst 17578 6 376 17586 17589
subst 17575 17535 173 17548 17590
mulS 376 1
law 17592
add0 17568
law 17594
subst 17573 17568 17574 17593 17595
subst 17573 17574 173 17591 17596
mp 17570 17571 17597
intro 17598
mp 17561 17567 17599
intro 17600
mp 17564 17565 17601
intro 17602
mp 17507 1919 17603
intro 17604
mp 17509 17556 17605
intro 17606
dne 17607
mp 17507 1919 17608
intro 17609
gen 17610
mp 385 17496 17611
intro 17612
dne 17613
intro 17614
mp 388 1919 12336
intro 17616
dne 17617
mp 380 17615 17618
mp 17490 1919 17619
intro 17620
gen 17621
mp 391 1919 17622
intro 17623
dne 17624
intro 17625
gen 17626
mp 17438 17479 17627
gen 17628
mp 394 17426 17629
intro 17630
= 8 376
imp 17632 89
all 17633
imp 17634 89
imp 17635 361
imp 322 17636
all 17637
imp 17638 365
imp 17639 89
imp 17640 89
imp 322 17641
imp 17642 89
imp 17643 89
all 17644
imp 17645 89
imp 373 17646
all 17647
imp 221 89
all 17649
imp 17650 89
imp 17651 361
imp 322 17652
all 17653
imp 17654 205
imp 17655 89
imp 17656 89
imp 322 17657
imp 17658 89
imp 17659 89
all 17660
imp 17661 89
ind 373
= 59 173
imp 17664 89
all 17665
imp 17666 89
imp 17651 17667
imp 322 17668
all 17669
imp 107 89
imp 17670 17671
imp 17672 89
imp 17673 89
imp 313 17674
imp 17675 89
spec 17660 198 1919
= 309 0
imp 17678 89
all 17679
imp 17680 89
spec 186 0 1919
imp 113 322
imp 318 17683
all 17684
spec 130 51 1919
spec 17685 1 17686
spec 17684 0 17687
mp 322 17688 1919
mp 17651 17689 1919
mp 17681 17682 17690
intro 17691
dne 17692
intro 17693
intro 17694
gen 17695
mp 17670 1919 17696
mp 107 17697 11956
intro 17698
mp 17673 17460 17699
intro 17700
mp 17676 17677 17701
intro 17702
mp 17662 17663 17703
= 8 638
imp 17705 89
all 17706
imp 17707 89
imp 17708 361
imp 322 17709
all 17710
imp 712 89
imp 17711 17712
imp 17713 89
imp 17714 89
imp 322 17715
imp 17716 89
imp 17717 89
all 17718
imp 17719 89
* 5 173
= 309 17721
imp 17722 89
all 17723
imp 17724 89
* 17 376
= 59 17726
imp 17727 89
all 17728
imp 17729 89
imp 17635 17730
imp 322 17731
all 17732
= 118 17721
imp 17734 89
all 17735
imp 17736 89
imp 17737 89
imp 17733 17738
imp 17739 89
imp 17740 89
imp 17725 17741
imp 17742 89
spec 17718 17003 1919
= 309 173
imp 17745 89
all 17746
imp 17747 89
spec 329 1 1919
spec 328 6 17749
mp 322 17750 1919
spec 313 5 1919
mp 17748 17751 17752
mp 17725 1919 17753
imp 17580 89
= 70 117
imp 17756 89
all 17757
imp 17758 89
= 70 153
imp 17760 89
all 17761
imp 17762 89
imp 17759 17763
spec 342 1 1919
spec 341 5 17765
spec 17764 173 17766
imp 441 493
imp 322 17768
spec 17769 1 1919
mp 322 17770 1919
spec 344 17 15128
spec 214 173 12698
mp 17635 17773 1919
mp 17755 17774 1919
mp 380 17772 17775
mp 357 17771 17776
mp 361 17767 17777
mp 17730 1919 17778
intro 17779
= 64 17721
spec 17728 5 1919
= 1369 17726
subst 4830 1 173 1919 4998
* 1 376
= 381 17785
spec 66 173 1919
spec 17786 5 17787
subst 17783 173 1 17784 17788
mp 17781 17782 17789
intro 17790
mp 17730 1919 17791
intro 17792
mp 17755 17780 17793
intro 17794
dne 17795
intro 17796
intro 17797
gen 17798
mp 17733 1919 17799
= 8 17721
imp 17801 89
all 17802
imp 17803 89
spec 11097 1 11098
spec 12846 17003 17805
mp 126 17806 1919
spec 352 1 1919
spec 351 6 17808
mp 17748 17809 17752
mp 17804 17807 17810
mp 17737 17800 17811
intro 17812
mp 17740 17754 17813
intro 17814
mp 17743 17744 17815
intro 17816
intro 17817
mp 126 1919 1919
intro 17819
intro 17820
mp 366 1919 17821
intro 17822
dne 17823
mp 126 17818 17824
intro 17825
mp 364 1919 1919
intro 17827
intro 17828
mp 366 1919 17829
intro 17830
dne 17831
mp 364 17826 17832
intro 17833
mp 367 1919 1919
intro 17835
intro 17836
mp 369 1919 17837
intro 17838
dne 17839
mp 367 17834 17840
intro 17841
mp 369 1919 11265
intro 17843
dne 17844
mp 322 17842 17845
intro 17846
mp 370 17847 1919
mp 17720 1919 17848
intro 17849
gen 17850
mp 372 1919 17851
intro 17852
dne 17853
intro 17854
gen 17855
mp 17648 17704 17856
gen 17857
mp 375 17631 17858
intro 17859
+ 13380 1
= 17861 69
imp 17862 89
all 17863
imp 17864 89
= 25 13380
imp 17866 89
all 17867
imp 17868 89
= 118 14174
imp 17870 89
all 17871
imp 17872 89
+ 14174 1
= 17874 5
imp 17875 89
all 17876
imp 17877 89
imp 17878 126
imp 17873 17879
spec 12847 13377 12848
spec 17880 59 17881
= 5 13377
spec 4987 13377 4988
= 1 13380
refl 13377
law 17886
subst 17885 13377 5 8080 17887
mp 17883 17884 17888
mp 17869 17882 17889
= 17874 153
imp 17891 89
all 17892
imp 17893 89
imp 322 17894
imp 14945 17895
= 152 5765
imp 17897 89
all 17898
imp 17899 89
imp 113 17900
imp 12893 17901
all 17902
= 5780 153
imp 17904 89
all 17905
imp 17906 89
imp 113 17907
imp 4163 17908
all 17909
all 17910
spec 162 5 1919
spec 17911 5 17912
spec 17903 51 17913
spec 17896 1 17914
mp 11300 17915 11302
mp 322 17916 1919
mp 17865 17890 17917
intro 17918
gen 17919
gen 17920
mp 353 17860 17921
intro 17922
+ 8369 1
= 17924 5735
imp 17925 89
all 17926
imp 17927 89
= 8420 18
imp 17929 89
all 17930
imp 17931 89
imp 17932 1319
all 17933
spec 171 5 1919
spec 17934 1 17935
spec 169 51 17936
= 174 5735
imp 17938 89
all 17939
imp 17940 89
= 17924 173
imp 17942 89
all 17943
imp 17944 89
+ 6679 1
= 17946 376
imp 17947 89
all 17948
imp 17949 89
= 17946 5
imp 17951 89
all 17952
imp 17953 89
imp 5578 17954
imp 17950 17955
+ 6684 1
= 17957 17
imp 17958 89
all 17959
imp 17960 89
= 17957 5
imp 17962 89
all 17963
imp 17964 89
imp 113 17965
imp 17961 17966
all 17967
spec 130 5735 1919
spec 17968 6 17969
spec 17956 5732 17970
= 5735 6
imp 15848 17954
spec 115 5735 1919
spec 17973 6 17974
subst 17580 6 6668 15861 17582
subst 15848 6668 6 17976 15846
mp 17972 17975 17977
mp 17945 17971 17978
= 7 5735
imp 17980 89
all 17981
imp 17982 89
= 742 173
imp 17984 89
all 17985
imp 17986 89
imp 191 5578
imp 17987 17988
spec 9174 198 9175
spec 17989 5732 17990
mp 178 17991 1919
= 198 5732
spec 5727 5732 5728
subst 5736 5732 309 5734 5752
subst 5726 309 5732 17995 5761
mp 17993 17994 17996
mp 17983 17992 17997
mp 17941 17979 17998
mp 17928 17937 17999
intro 18000
gen 18001
gen 18002
mp 346 17923 18003
intro 18004
= 1418 426
imp 18006 89
all 18007
imp 18008 89
* 117 64
= 18010 69
spec 18007 64 1919
* 132 6141
= 18013 1
* 331 5
* 5765 17
= 18016 1369
refl 18015
law 18018
subst 18017 331 17 1919 18019
= 1 18016
spec 8292 5 8293
subst 18021 18015 18010 18022 18019
subst 18014 18015 69 18020 18023
mp 18011 18012 18024
intro 18025
mp 18009 1919 18026
intro 18027
gen 18028
mp 334 1919 18029
intro 18030
dne 18031
intro 18032
gen 18033
gen 18034
gen 18035
mp 343 18005 18036
intro 18037
+ 15411 1
= 18039 69
imp 18040 89
all 18041
imp 18042 89
= 309 15411
imp 18044 89
all 18045
imp 18046 89
= 18039 5
imp 18048 89
all 18049
imp 18050 89
imp 18051 322
imp 18047 18052
spec 17685 15411 17686
spec 18053 59 18054
= 51 15411
= 51 1
imp 18057 322
spec 115 51 1919
spec 18058 15411 18059
= 1 15411
refl 15411
law 18062
subst 18061 15411 51 15426 18063
mp 18056 18060 18064
mp 18047 18055 18065
= 18039 153
imp 18067 89
all 18068
imp 18069 89
imp 322 18070
imp 570 18071
= 12912 5765
imp 18073 89
all 18074
imp 18075 89
imp 113 18076
imp 437 18077
all 18078
spec 12927 5 12928
spec 18079 51 18080
spec 18072 1 18081
mp 318 18082 1919
mp 322 18083 1919
mp 18043 18066 18084
intro 18085
intro 18086
gen 18087
gen 18088
mp 330 18038 18089
intro 18090
imp 102 313
spec 180 0 1919
spec 18092 1 18093
mp 102 18094 5586
gen 18095
mp 314 18091 18096
intro 18097
= 51 245
imp 18099 89
all 18100
imp 18101 89
imp 18102 89
imp 243 18103
imp 18104 89
= 51 264
imp 18106 89
all 18107
imp 18108 89
imp 18109 89
imp 262 18110
imp 18111 89
s 7468
+ 18113 1
= 18114 278
imp 18115 89
all 18116
imp 18117 89
+ 283 7468
= 51 18119
imp 18120 89
all 18121
imp 18122 89
imp 18123 89
imp 18118 18124
imp 18125 89
imp 18112 18126
imp 256 18127
all 18128
all 18129
imp 18105 89
imp 18130 18131
imp 18132 89
imp 18133 89
imp 18105 18134
imp 18135 89
imp 18136 89
all 18137
imp 18138 89
spec 305 51 1919
s 15411
= 237 18141
imp 18142 89
all 18143
imp 18144 89
* 1 18141
+ 18146 51
= 51 18147
imp 18148 89
all 18149
imp 18150 89
imp 18151 89
imp 18145 18152
imp 18153 89
* 173 51
s 18155
= 7 18156
imp 18157 89
all 18158
imp 18159 89
* 1 18156
+ 18161 5
= 51 18162
imp 18163 89
all 18164
imp 18165 89
imp 18166 89
imp 18160 18167
imp 18168 89
+ 6513 1
* 276 51
s 18171
= 18170 18172
imp 18173 89
all 18174
imp 18175 89
* 1 18172
+ 18177 6493
= 51 18178
imp 18179 89
all 18180
imp 18181 89
imp 18182 89
imp 18176 18183
imp 18184 89
imp 18169 18185
imp 256 18186
all 18187
all 18188
imp 18154 89
imp 18189 18190
imp 18191 89
imp 18192 89
imp 18154 18193
imp 18194 89
spec 18137 51 1919
+ 236 0
= 18197 18141
spec 18143 0 1919
= 18197 1
+ 51 51
= 1 18141
= 18141 1
= 1 18201
= 18201 1
+ 51 0
s 18206
= 18207 198
add0 51
law 18209
refl 18207
law 18211
subst 18208 18206 51 18210 18212
addS 51 0
law 18214
subst 18205 18207 236 18213 18215
refl 18201
law 18217
subst 18204 18201 236 18216 18218
= 18141 198
refl 18141
law 18221
subst 18220 15411 51 15426 18222
subst 18203 236 18201 18219 18223
subst 18202 18141 18201 18224 18222
+ 18201 0
add0 18201
law 18227
= 18197 5738
refl 18197
law 18230
subst 18229 236 18201 18219 18231
subst 18200 18226 18201 18228 18232
subst 18200 18201 18141 18225 18233
mp 18198 18199 18234
intro 18235
mp 18145 1919 18236
* 0 18141
+ 18238 51
= 51 18239
spec 18149 0 1919
= 1 18239
= 18239 1
+ 0 51
spec 3 51 1919
= 18239 5732
= 18238 1
* 0 18201
spec 49 18201 1919
= 18238 48
refl 18238
law 18251
subst 18250 18141 18201 18224 18252
subst 18247 18248 0 18249 18253
refl 18239
law 18255
subst 18246 18238 0 18254 18256
subst 18243 18244 51 18245 18257
subst 18242 18239 51 18258 18256
mp 18240 18241 18259
intro 18260
mp 18151 18237 18261
intro 18262
mp 18154 1919 18263
mp 18189 1919 11364
mp 18154 18265 18263
intro 18266
mp 18192 18264 18267
intro 18268
mp 18195 18196 18269
intro 18270
mp 18139 18140 18271
intro 18272
gen 18273
mp 308 18098 18274
intro 18275
imp 122 89
= 226 225
= 225 7436
= 17 117
imp 18279 18280
imp 15817 18281
= 7436 226
imp 18283 1838
imp 1319 18284
all 18285
spec 231 5 1919
spec 18286 17 18287
spec 18282 1 18288
imp 17712 441
spec 211 17 1919
spec 18290 5 18291
mp 18277 18292 1919
mp 452 18289 18293
* 117 6
= 1 18295
refl 225
law 18297
subst 18296 225 226 1919 18298
mp 18278 18294 18299
subst 1705 5 17 18300 4507
mp 37 1919 18301
intro 18302
= 7436 225
imp 18304 3765
imp 137 18305
* 132 198
= 18307 226
= 132 5
imp 18308 18309
imp 4381 18310
all 18311
spec 231 17 1919
spec 18312 5 18313
spec 18306 1 18314
mp 122 18315 1919
mp 227 18316 1919
mp 37 1919 18317
intro 18318
mp 18277 18303 18319
intro 18320
dne 18321
intro 18322
gen 18323
gen 18324
gen 18325
mp 235 18276 18326
intro 18327
= 17003 0
= 132 133
= 1 6689
refl 6687
law 18332
subst 18331 6687 117 6693 18333
subst 18330 0 1 5853 18334
subst 4143 118 17 1919 18335
intro 18336
= 17576 0
= 14011 0
imp 18339 196
spec 223 64 1919
spec 18340 1 18341
+ 6141 5
= 18343 1
= 1 17721
mulS 1 5
law 18346
refl 17003
law 18348
subst 18345 17003 17576 18347 18349
subst 18344 17003 0 1919 18350
mp 18338 18342 18351
mp 196 18337 18352
intro 18353
+ 18295 17003
+ 18295 0
= 18355 18356
+ 1 17721
= 18358 5738
= 17721 0
imp 18359 18360
+ 1 17726
= 18362 13
= 17726 5
imp 18363 18364
all 18365
spec 46 17003 1919
spec 18366 0 18367
spec 18361 18295 18368
* 132 173
+ 18370 17721
= 18371 1
* 118 6
* 8419 173
= 18374 1
* 17 6
* 117 173
= 18377 1
+ 18370 0
= 1 18379
add0 18295
law 18381
refl 18356
law 18383
subst 18380 18356 18295 18382 18384
= 1 18370
refl 18295
law 18387
subst 18386 18295 18376 1919 18388
subst 18378 18295 18356 18385 18389
* 1 173
= 18374 18391
refl 18373
law 18393
subst 18392 118 17 1919 18394
subst 18375 18376 18356 18390 18395
+ 6493 117
+ 64 18397
+ 1 18398
= 1 18374
* 8370 6668
+ 5 132
* 18402 8342
= 18403 1
+ 1 64
+ 18405 18397
+ 16091 1
+ 5 14011
= 18407 18408
spec 22 64 13326
spec 18409 18397 18410
* 1 6668
* 117 6668
+ 18412 18413
* 5 8342
* 132 8342
+ 18415 18416
= 18417 1
+ 18405 18413
+ 16091 18416
= 18420 18407
= 18416 1
+ 117 6493
spec 6681 6493 6682
+ 14174 153
* 132 51
+ 18426 151
= 18427 1
+ 117 153
+ 132 151
= 18430 133
refl 18429
law 18432
subst 18431 153 6493 6507 18433
= 18427 6658
spec 53 117 1919
refl 18425
law 18437
subst 18435 14174 117 18436 18438
subst 18428 18429 18423 18434 18439
* 132 309
+ 18426 1418
= 18441 18442
spec 16158 51 16159
spec 18443 5 18444
subst 18422 18425 18423 18440 18445
subst 18422 18423 18397 18424 18446
refl 18419
law 18448
subst 18421 18413 18397 18447 18449
+ 1 18416
= 18417 18451
= 18415 1
+ 52 64
+ 13377 6141
+ 1 6141
= 18455 18456
refl 18454
law 18458
subst 18457 52 1 13438 18459
spec 13445 5 13446
subst 18453 18454 18405 18460 18461
refl 18414
law 18463
subst 18452 18412 18405 18462 18464
subst 18418 18419 18406 18450 18465
* 18402 1
+ 59 1418
= 18467 18468
spec 79 117 13456
spec 18469 6668 18470
subst 18404 18414 18406 18466 18471
subst 18404 18406 18399 18411 18472
* 8370 6
* 18402 173
= 18475 18467
refl 18474
law 18477
subst 18476 6 6668 15861 18478
spec 6681 1 6682
subst 18392 118 8370 18480 18394
subst 18375 18474 18401 18479 18481
subst 18375 18401 18399 18473 18482
subst 18400 18373 18399 18483 18394
+ 18397 18405
+ 6498 132
+ 18486 16091
= 18487 1
+ 64 117
+ 1 18489
+ 6493 18490
+ 6141 132
+ 5 18492
+ 6498 18493
= 18494 1
+ 6493 18489
+ 1 18496
+ 6498 18492
+ 5 18498
= 18499 8
+ 6498 14011
+ 6141 6499
= 18501 18502
spec 16264 64 16265
spec 18503 117 18504
refl 18497
law 18506
subst 18500 18496 18398 18505 18507
spec 16264 1 16265
spec 15279 18489 18509
subst 18495 18497 18399 18508 18510
+ 117 18405
+ 6493 18512
+ 132 16091
+ 6498 18514
= 18515 6499
= 18514 1
+ 117 64
+ 1 18518
+ 132 6141
+ 5 18520
= 18521 8
spec 6681 64 6682
refl 18519
law 18524
subst 18522 18518 18489 18523 18525
spec 8403 64 13781
subst 18517 18519 18490 18526 18527
refl 18513
law 18529
subst 18516 18512 18490 18528 18530
+ 18486 1
+ 6498 133
= 18532 18533
+ 874 5
+ 18535 1
= 18536 16260
all 18537
spec 23 6493 1919
spec 18538 117 18539
spec 18534 18405 18540
subst 18488 18513 18491 18531 18541
subst 18488 18491 18399 18511 18542
+ 18397 17003
+ 18486 17721
= 18545 18532
= 17721 1
= 17721 59
subst 18548 6 6668 15861 18349
subst 18547 18412 18405 18462 18549
refl 18544
law 18551
subst 18546 17003 18405 18550 18552
= 18371 18358
= 18370 1
= 18370 1418
subst 18556 6 6668 15861 18388
subst 18555 18413 18397 18447 18557
refl 18355
law 18559
subst 18554 18295 18397 18558 18560
subst 18372 18544 18485 18553 18561
subst 18372 18485 18399 18543 18562
subst 18372 18399 18373 18484 18563
subst 18372 18373 18356 18396 18564
mp 18357 18369 18565
mp 18329 18354 18566
mp 3765 1919 18567
intro 18568
gen 18569
mp 121 1919 18570
intro 18571
dne 18572
intro 18573
intro 18574
gen 18575
gen 18576
gen 18577
mp 232 18328 18578
intro 18579
+ 5 198
= 18581 0
= 198 0
imp 18582 18583
imp 222 18584
all 18585
= 5738 0
imp 18587 1755
ind 222
mp 18588 18589 4889
= 9 0
nz 8
law 18592
s 18
= 18594 1
+ 17 6
= 1 18596
addS 5 1
law 18598
refl 18581
law 18600
subst 18597 18581 9 18599 18601
subst 18595 18581 0 1919 18602
mp 18591 18593 18603
intro 18604
dne 18605
intro 18606
intro 18607
gen 18608
mp 18586 18590 18609
gen 18610
mp 224 18580 18611
intro 18612
spec 9174 1 9175
spec 5580 5 18614
spec 10259 1 10260
mp 113 18616 1919
mp 192 18617 1919
mp 191 18615 18618
mp 209 18619 1919
mp 11345 11346 18620
intro 18621
dne 18622
intro 18623
intro 18624
gen 18625
gen 18626
mp 220 18613 18627
intro 18628
mp 197 17318 1919
spec 1447 1 1919
+ 638 5
= 18632 1
= 1 138
refl 140
law 18635
subst 18634 140 17 1919 18636
subst 1510 17 140 18637 8856
= 18632 133
+ 51 8370
+ 117 198
+ 132 6
= 1 18642
= 18642 1
+ 132 6668
= 18645 1
+ 51 8419
= 18647 309
refl 8399
law 18649
subst 18648 118 8370 18480 18650
+ 132 309
+ 51 133
= 18652 18653
spec 13773 51 13774
spec 18654 1 18655
subst 18646 8399 18640 18651 18656
= 18642 133
refl 18641
law 18659
subst 18658 198 309 5761 18660
subst 18644 8398 18640 18657 18661
subst 18643 18641 18640 18662 18660
+ 6644 1
+ 6646 5
= 18665 1
+ 6646 1
= 18667 18653
spec 15292 117 15293
spec 18668 1 18669
subst 18666 8399 18640 18651 18670
= 18632 13
refl 742
law 18673
subst 18672 376 6644 6703 18674
subst 18633 18664 18640 18671 18675
subst 18633 18640 18641 18663 18676
subst 18639 198 5 16557 18677
subst 18633 140 17 18638 18678
mp 5571 18631 18679
intro 18680
mp 1449 1919 18681
intro 18682
gen 18683
mp 201 18630 18684
intro 18685
dne 18686
mp 5574 1919 18687
intro 18688
= 117 118
subst 18690 0 1 5853 8118
subst 9457 25 5 1919 18691
mp 37 1919 18692
intro 18693
dne 18694
mp 5574 1919 18695
intro 18696
mp 197 18689 18697
intro 18698
dne 18699
mp 5574 1919 18700
intro 18701
gen 18702
mp 112 1919 18703
intro 18704
dne 18705
intro 18706
intro 18707
gen 18708
gen 18709
mp 216 18629 18710
intro 18711
imp 191 89
= 8 173
imp 18714 89
all 18715
imp 18716 89
imp 18713 18717
all 18718
imp 211 18719
all 18720
imp 102 89
imp 18722 17651
all 18723
ind 211
mp 102 1919 5586
intro 18726
dne 18727
intro 18728
gen 18729
mp 18724 18725 18730
= 25 376
imp 18732 89
all 18733
imp 18734 89
spec 180 1 1919
spec 179 17 18736
spec 18290 1 1919
= 639 6
imp 18739 89
all 18740
imp 18741 89
imp 712 18742
spec 180 17 1919
spec 18743 1 18744
mp 126 18745 1919
subst 9171 198 5 16557 18746
mp 5574 1919 18747
intro 18748
mp 365 18738 18749
mp 357 18737 18750
subst 17708 198 5 16557 18751
mp 18735 1919 18752
intro 18753
gen 18754
mp 201 18630 18755
intro 18756
dne 18757
mp 18717 1919 18758
intro 18759
spec 102 6 1919
subst 17635 0 1 5853 18761
mp 18717 1919 18762
intro 18763
mp 197 18760 18764
intro 18765
dne 18766
intro 18767
gen 18768
intro 18769
gen 18770
mp 18721 18731 18771
mp 212 18712 18772
intro 18773
imp 18583 89
= 6 198
imp 18776 89
all 18777
imp 18778 89
imp 18775 18779
imp 203 18780
all 18781
= 0 198
imp 18783 89
all 18784
imp 18785 89
imp 1764 18786
ind 203
dne 4675
intro 18789
mp 18787 18788 18790
= 198 198
spec 18777 1 1919
refl 198
law 18794
mp 18792 18793 18795
intro 18796
intro 18797
intro 18798
gen 18799
mp 18782 18791 18800
mp 204 18774 18801
intro 18802
mp 191 18615 1919
spec 115 1 1919
spec 114 5 18805
subst 1705 5 1 1919 4507
mp 4830 18806 18807
mp 209 18804 18808
mp 11345 11346 18809
intro 18810
intro 18811
gen 18812
gen 18813
mp 195 18803 18814
intro 18815
nz 1
law 18817
= 18581 5740
+ 1 6
= 18820 5738
= 6 0
imp 18821 18822
+ 1 173
= 18824 13
= 173 5
imp 18825 18826
all 18827
spec 46 198 1919
spec 18828 0 18829
spec 18823 5 18830
= 18596 1
= 1 8112
refl 5740
law 18834
subst 18833 5740 5 15851 18835
subst 15830 5 5740 18836 1919
+ 17 6668
= 18838 1
+ 17 309
= 18840 15839
spec 13617 51 13618
spec 18841 1 18842
subst 18839 14784 15827 15837 18843
= 18596 25
subst 18845 198 309 5761 18601
subst 18832 14783 15827 18844 18846
subst 18832 15827 7 15866 18847
subst 18832 7 5740 18837 18848
mp 18819 18831 18849
mp 18583 18818 18850
mp 89 1919 18851
intro 18852
gen 18853
mp 184 1919 18854
intro 18855
dne 18856
intro 18857
gen 18858
mp 187 18816 18859
intro 18860
spec 17985 1 1919
+ 376 5
= 18863 198
= 1 140
refl 25
law 18866
subst 18865 25 5 1919 18867
subst 1705 5 25 18868 4507
= 18863 1
+ 51 42
s 25
s 140
= 1 18873
= 18873 1
+ 42 51
+ 5 117
+ 18877 51
= 18878 1
+ 1 8342
spec 14785 17 14787
+ 1 8369
+ 5 6679
= 18883 8
refl 18882
law 18885
subst 18884 8369 8342 8373 18886
+ 18877 1
= 18888 13615
spec 22 17 13326
spec 18889 51 18890
subst 18879 18882 18880 18887 18891
subst 18879 18880 18871 18881 18892
s 42
= 1 18878
+ 42 0
s 18896
+ 18877 0
s 18898
= 18899 198
add0 42
law 18901
refl 18897
law 18903
subst 18900 18896 42 18902 18904
addS 42 0
law 18906
subst 18879 18897 18894 18905 18907
refl 18876
law 18909
subst 18895 18876 18894 18908 18910
= 18873 198
spec 8371 1 8372
refl 18872
law 18914
subst 18912 25 42 18913 18915
subst 18875 18894 18876 18911 18916
subst 18875 18876 18871 18893 18917
subst 18874 18872 18871 18918 18915
+ 6644 5
= 18920 1
+ 51 140
= 18922 309
refl 15839
law 18924
subst 18923 25 42 18913 18925
= 18664 8399
spec 15292 17 15293
spec 18927 1 18928
subst 18921 15839 18871 18926 18929
= 18863 13
refl 174
law 18932
subst 18931 173 8342 8387 18933
subst 18870 15838 18871 18930 18934
subst 18870 18871 18872 18919 18935
subst 18864 25 5 18869 18936
mp 175 18862 18937
intro 18938
mp 17987 1919 18939
intro 18940
gen 18941
mp 112 1919 18942
intro 18943
dne 18944
intro 18945
gen 18946
gen 18947
mp 181 18861 18948
intro 18949
spec 135 1 1919
+ 118 5
= 18952 18
= 8420 118
= 8419 117
imp 18954 18955
= 10809 8
= 10808 5
imp 18957 18958
all 18959
spec 40 118 1919
spec 18960 17 18961
spec 18956 5 18962
+ 8419 17
= 18964 1
+ 1 18877
+ 138 5
= 1 18967
= 18967 1
+ 8337 5
= 18970 1
+ 5 8370
spec 32 117 13633
+ 17 8419
= 18974 25
refl 13615
law 18976
subst 18975 118 8370 18480 18977
+ 8337 1
+ 17 133
= 18979 18980
spec 13284 117 13285
spec 18981 1 18982
subst 18971 13615 18972 18978 18983
subst 18971 18972 18966 18973 18984
= 18967 13
spec 6681 5 6682
refl 164
law 18988
subst 18986 140 18877 18987 18989
subst 18969 18888 18966 18985 18990
subst 18968 164 18966 18991 18989
+ 8370 5
+ 18402 17
= 18994 1
+ 1 140
+ 5 138
= 18997 8
refl 18996
law 18999
subst 18998 140 18877 18987 19000
+ 18402 1
= 19002 8402
spec 22 117 13326
spec 19003 5 19004
subst 18995 18996 18966 19001 19005
= 18964 42
refl 18952
law 19008
subst 19007 118 8370 18480 19009
subst 18965 18993 18966 19006 19010
subst 18965 18966 164 18992 19011
subst 18965 164 18 1919 19012
mp 18953 18963 19013
mp 119 18951 19014
intro 19015
mp 137 1919 19016
intro 19017
gen 19018
mp 167 1919 19019
intro 19020
dne 19021
intro 19022
gen 19023
gen 19024
gen 19025
mp 172 18950 19026
intro 19027
= 6585 151
imp 19029 89
all 19030
imp 19031 89
= 6597 1128
imp 19033 89
all 19034
imp 19035 89
+ 6493 1418
+ 1128 19037
= 19038 151
spec 19034 19037 1919
+ 6498 64
+ 6445 19041
= 19042 1048
= 1 13173
refl 552
law 19045
subst 19044 552 132 1919 19046
subst 1570 132 552 19047 12136
* 13173 5
+ 6498 19049
+ 6445 19050
* 13173 1
= 19051 19052
= 1 8419
refl 118
law 19055
subst 19054 118 17 1919 19056
subst 1510 17 118 19057 8856
= 19051 1
+ 6493 874
+ 7456 19060
+ 64 19061
* 552 118
* 13173 8419
= 1 19064
= 19064 1
+ 5 272
* 19067 8370
+ 17 589
* 19069 18402
= 19070 1
+ 64 6493
+ 7456 874
+ 19072 19073
+ 6141 6498
+ 927 9704
+ 19075 19076
= 19077 1
+ 6493 19073
+ 64 19079
+ 6498 19076
+ 6141 19081
= 19082 14011
+ 6498 13254
+ 927 6499
= 19084 19085
spec 16264 7456 16265
spec 19086 874 19087
refl 19080
law 19089
subst 19083 19079 19061 19088 19090
+ 19075 1
= 19092 18502
spec 14121 6493 14122
spec 19093 19073 19094
subst 19078 19080 19062 19091 19095
* 5 8370
* 272 8370
+ 19097 19098
* 17 18402
* 589 18402
+ 19100 19101
= 19102 1
+ 19072 19098
+ 19075 19101
= 19105 19092
= 19101 1
+ 1273 1128
+ 5812 6445
= 19109 1
+ 7456 1128
+ 927 6445
= 19112 13254
spec 13842 117 13843
refl 19111
law 19115
subst 19113 1128 874 19114 19116
+ 1 6445
= 19109 19118
refl 19108
law 19120
subst 19119 1273 7456 13844 19121
subst 19110 19111 19073 19117 19122
* 589 8
+ 5812 1623
= 19124 19125
* 596 8
+ 6170 2091
= 19127 19128
all 19129
spec 74 272 1919
spec 19130 1 19131
spec 19126 117 19132
subst 19107 19108 19073 19123 19133
refl 19104
law 19135
subst 19106 19098 19073 19134 19136
+ 1 19101
= 19102 19138
= 19100 1
+ 59 6493
+ 69 6498
= 19142 6500
refl 19141
law 19144
subst 19143 59 64 15337 19145
spec 13394 1 13395
spec 72 117 19147
subst 19140 19141 19072 19146 19148
refl 19099
law 19150
subst 19139 19097 19072 19149 19151
subst 19103 19104 19074 19137 19152
* 19069 1
+ 70 1623
= 19154 19155
* 140 1
+ 331 59
= 19157 19158
all 19159
spec 80 5 1919
spec 19160 272 19161
spec 19156 8370 19162
subst 19071 19099 19074 19153 19163
subst 19071 19074 19062 19096 19164
* 19067 118
* 19069 8419
= 19167 19154
refl 19166
law 19169
subst 19168 118 8370 18480 19170
* 1 8419
= 19064 19172
spec 13486 5 13487
refl 19063
law 19175
subst 19173 552 19067 19174 19176
subst 19066 19166 19068 19171 19177
subst 19066 19068 19062 19165 19178
subst 19065 19063 19062 19179 19176
+ 7456 6493
+ 64 19181
+ 874 19182
+ 927 6498
+ 6141 19184
+ 9704 19185
= 19186 1
+ 874 19181
+ 64 19188
+ 9704 19184
+ 6141 19190
= 19191 14011
= 19190 1
+ 874 6493
+ 7456 19194
+ 9704 6498
+ 927 19196
= 19197 13254
+ 9704 1
+ 1 9704
= 19199 19200
spec 15 874 1919
spec 19201 6493 19202
refl 19195
law 19204
subst 19198 19194 19060 19203 19205
+ 9704 13254
+ 927 19199
= 19207 19208
+ 9731 8
+ 9731 1
+ 5 19211
= 19210 19212
all 19213
spec 34 874 1919
spec 19214 7456 19215
spec 19209 6493 19216
subst 19193 19195 19061 19206 19217
refl 19189
law 19219
subst 19192 19188 19061 19218 19220
+ 9704 14011
+ 6141 19199
= 19222 19223
spec 19214 64 19215
spec 19224 19181 19225
subst 19187 19189 19062 19221 19226
* 552 1
+ 6493 19228
+ 874 19229
+ 9704 19050
= 19231 19199
= 19050 1
+ 64 7456
+ 6493 19234
+ 6141 927
+ 6498 19236
= 19237 1
+ 6493 7456
+ 64 19239
+ 6498 927
+ 6141 19241
= 19242 14011
spec 6501 7456 6502
refl 19240
law 19245
subst 19243 19239 19181 19244 19246
spec 18503 7456 18504
subst 19238 19240 19182 19247 19248
= 19050 6499
= 19049 1
* 19067 1
* 19069 5
= 19253 1
+ 59 1273
+ 69 5812
= 19256 1
+ 64 1273
+ 6141 5812
= 19259 14011
refl 19258
law 19261
subst 19260 1273 7456 13844 19262
= 19256 13848
refl 19255
law 19265
subst 19264 59 64 15337 19266
subst 19257 19258 19234 19263 19267
spec 19156 1 19162
subst 19254 19255 19234 19268 19269
= 19049 64
refl 19228
law 19272
subst 19271 552 19067 19174 19273
subst 19251 19252 19234 19270 19274
refl 19229
law 19276
subst 19250 19228 19234 19275 19277
subst 19233 19235 19182 19249 19278
refl 19230
law 19280
subst 19232 19229 19182 19279 19281
+ 1 19050
= 19051 19283
+ 1128 19229
refl 19285
law 19286
subst 19284 1128 874 19114 19287
subst 19059 19230 19183 19282 19288
subst 19059 19183 19062 19227 19289
subst 19059 19062 19063 19180 19290
subst 19053 118 17 19058 19291
subst 19043 552 132 19048 19292
mp 19039 19040 19293
intro 19294
mp 19036 1919 19295
intro 19296
gen 19297
mp 121 1919 19298
intro 19299
dne 19300
mp 19032 1919 19301
intro 19302
gen 19303
mp 136 1919 19304
intro 19305
dne 19306
intro 19307
intro 19308
gen 19309
gen 19310
gen 19311
gen 19312
mp 163 19028 19313
intro 19314
+ 8334 1
= 19316 138
imp 19317 89
all 19318
imp 19319 89
+ 1131 1
= 19321 8334
imp 19322 89
all 19323
imp 19324 89
+ 8334 8
= 19326 138
spec 19323 8 1919
+ 1131 18
= 19329 8370
+ 13173 1
= 19329 19331
= 19329 1
+ 5 8394
+ 1 19334
+ 552 118
+ 13173 8419
= 1 19337
= 19337 1
+ 19067 8370
+ 19069 18402
= 19341 1
+ 1 8394
+ 5 19343
spec 32 8394 13633
+ 272 8370
+ 5 19346
+ 589 18402
+ 17 19348
= 19349 25
= 19348 1
+ 1 8334
+ 5 1131
= 19353 8
spec 13486 117 13487
refl 19352
law 19356
subst 19354 8334 8394 19355 19357
+ 596 8
+ 5 2044
= 19359 19360
all 19361
spec 34 272 1919
spec 19362 1 19363
spec 8361 117 19364
subst 19351 19352 19343 19358 19365
refl 19347
law 19367
subst 19350 19346 19343 19366 19368
+ 19069 1
+ 17 1577
= 19370 19371
spec 13284 272 13285
spec 19372 8370 19373
subst 19342 19347 19344 19369 19374
subst 19342 19344 19335 19345 19375
+ 19067 118
+ 19069 8419
= 19378 19370
refl 19377
law 19380
subst 19379 118 8370 18480 19381
+ 1 8419
= 19337 19383
refl 19336
law 19385
subst 19384 552 19067 19174 19386
subst 19339 19377 19340 19382 19387
subst 19339 19340 19335 19376 19388
subst 19338 19336 19335 19389 19386
+ 8394 13
+ 132 589
+ 19392 13335
= 19393 1
+ 1 19067
+ 117 19395
+ 5 19069
+ 132 19397
= 19398 1
+ 117 19067
+ 1 19400
+ 132 19069
+ 5 19402
= 19403 8
+ 132 25
= 19405 18980
spec 13773 5 13774
spec 19406 272 19407
refl 19401
law 19409
subst 19404 19400 19334 19408 19410
spec 8403 19067 13781
subst 19399 19401 19335 19411 19412
+ 272 13
+ 117 19414
+ 589 13335
+ 132 19416
= 19417 133
= 19416 1
+ 1 552
+ 5 13173
= 19421 8
refl 19420
law 19423
subst 19422 552 19067 19174 19424
spec 8361 5 19364
subst 19419 19420 19395 19425 19426
refl 19415
law 19428
subst 19418 19414 19395 19427 19429
+ 19392 1
+ 132 1577
= 19431 19432
+ 552 1
= 19434 13770
all 19435
spec 23 117 1919
spec 19436 272 19437
spec 19433 13 19438
subst 19394 19415 19396 19430 19439
subst 19394 19396 19335 19413 19440
+ 8394 8
+ 19392 18
= 19443 19431
refl 19442
law 19445
subst 19444 8 13 13575 19446
+ 1 18
= 19329 19448
refl 19326
law 19450
subst 19449 8334 8394 19355 19451
subst 19333 19442 19391 19447 19452
subst 19333 19391 19335 19441 19453
subst 19333 19335 19336 19390 19454
subst 19332 118 17 19058 19455
subst 19330 552 132 19048 19456
mp 19327 19328 19457
intro 19458
mp 19325 1919 19459
intro 19460
gen 19461
mp 121 1919 19462
intro 19463
dne 19464
mp 19320 1919 19465
intro 19466
gen 19467
mp 136 1919 19468
intro 19469
dne 19470
intro 19471
intro 19472
gen 19473
gen 19474
gen 19475
gen 19476
mp 150 19315 19477
intro 19478
= 8401 17
spec 4161 8 1919
+ 272 18
= 19482 1
= 19482 13
= 1 10808
subst 19485 8419 117 1919 10930
subst 1888 117 8419 19486 6206
+ 1 18402
+ 10808 5
= 1 19489
= 19489 1
+ 11101 5
= 19492 1
+ 5 6680
spec 32 132 13633
+ 17 552
= 19496 25
spec 8350 1 8351
refl 8402
law 19499
subst 19497 133 6680 19498 19500
+ 11101 1
+ 17 1334
= 19502 19503
spec 13284 132 13285
spec 19504 1 19505
subst 19493 8402 19494 19501 19506
subst 19493 19494 19488 19495 19507
= 19489 13
spec 8350 5 8351
refl 8420
law 19511
subst 19509 8419 18402 19510 19512
subst 19491 19002 19488 19508 19513
subst 19490 8420 19488 19514 19512
+ 132 13
+ 272 13335
= 19517 1
+ 5 10808
= 19519 8
refl 19383
law 19521
subst 19520 8419 18402 19510 19522
spec 8362 1 8363
spec 13772 5 19524
subst 19518 19383 19488 19523 19525
= 19482 1334
refl 8401
law 19528
subst 19527 8 13 13575 19529
subst 19483 19516 19488 19526 19530
subst 19483 19488 8420 19515 19531
subst 19484 8419 117 19487 19532
subst 19483 118 17 19058 19533
mp 19480 19481 19534
intro 19535
mp 4163 1919 19536
intro 19537
gen 19538
mp 121 1919 19539
intro 19540
dne 19541
mp 1319 1919 19542
intro 19543
gen 19544
mp 121 1919 19545
intro 19546
dne 19547
intro 19548
intro 19549
gen 19550
gen 19551
gen 19552
mp 131 19479 19553
intro 19554
= 5740 1
spec 111 0 1919
= 8112 1
subst 19558 5 1 1919 15851
mp 19556 19557 19559
intro 19560
intro 19561
gen 19562
gen 19563
mp 116 19555 19564
intro 19565
= 5732 198
spec 105 51 1919
= 1 6
subst 19569 198 309 5761 18795
subst 5737 309 198 19570 5734
mp 19567 19568 19571
intro 19572
gen 19573
mp 108 19566 19574
intro 19575
spec 100 1 1919
spec 3 1 1919
mp 3 19577 19578
intro 19579
gen 19580
mp 103 19576 19581
intro 19582
= 5738 1
spec 95 0 1919
mp 19584 19585 5744
intro 19586
gen 19587
mp 98 19583 19588
intro 19589
spec 90 1 1919
mp 56 19591 5673
intro 19592
gen 19593
mp 93 19590 19594
intro 19595
* 69 198
* 17 226
= 19597 19598
imp 84 19599
all 19600
* 59 0
* 1 0
* 5 19603
= 19602 19604
ind 84
* 69 0
= 19607 1
* 5 0
* 17 0
= 19610 70
= 1 19609
mul0 1
law 19613
refl 19603
law 19615
subst 19612 19603 0 19614 19616
refl 19609
law 19618
subst 19611 0 19603 19617 19619
= 1 19610
mul0 5
law 19622
subst 19621 19609 0 19623 19619
subst 5845 19609 19604 19620 19624
mul0 59
law 19626
subst 19608 0 19604 19625 19627
mp 19605 19606 19628
* 426 6
= 19630 1
+ 82 69
* 426 5
+ 19633 426
= 19634 1
+ 83 69
+ 16479 426
= 19637 1
+ 59 5
* 17 19639
+ 69 17
* 117 19641
= 19642 331
= 1 18376
mulS 5 1
law 19645
refl 226
law 19647
subst 19644 226 19639 19646 19648
refl 19640
law 19650
subst 19643 19639 226 19649 19651
= 1 19642
+ 69 1
* 117 19654
+ 16479 331
= 19655 19656
spec 14187 59 14188
spec 19657 5 19658
subst 19653 19640 19636 19659 19651
subst 19638 19640 19598 19652 19660
= 19634 15633
refl 19632
law 19663
subst 19662 82 83 1919 19664
subst 19635 19636 19598 19661 19665
mulS 69 1
law 19667
subst 19631 19632 19598 19666 19668
intro 19669
gen 19670
mp 19601 19629 19671
gen 19672
gen 19673
mp 87 19596 19674
intro 19675
+ 117 17
* 19677 5
= 19678 1
* 1 18
* 5 19677
= 19681 1
+ 1369 64
+ 6493 6141
= 19684 1
+ 70 64
+ 153 6141
+ 153 1
= 19687 19688
spec 66 1 1919
spec 65 5 19690
refl 19686
law 19692
subst 19689 64 59 19691 19693
= 19684 18456
spec 65 17 19690
refl 19683
law 19697
subst 19695 1369 70 19696 19698
subst 19685 19686 77 19694 19699
* 5 118
+ 6493 59
= 19701 19702
spec 73 17 13430
spec 19703 5 19704
subst 19682 19683 77 19700 19705
* 19677 1
* 1 19677
= 19707 19708
spec 66 18 1919
spec 19709 1 19710
subst 19679 19680 77 19706 19711
gen 19712
gen 19713
gen 19714
mp 81 19676 19715
intro 19716
* 17 18581
+ 69 225
= 19718 19719
imp 72 19720
all 19721
* 5 5738
+ 59 19609
= 19723 19724
ind 72
* 17 5740
= 19727 1
= 69 1
+ 59 0
+ 69 0
= 19731 19654
refl 19730
law 19733
subst 19732 0 19609 19624 19734
= 1 19731
add0 59
law 19737
subst 19736 19730 59 19738 19734
subst 19729 19730 19724 19735 19739
= 19727 70
refl 19723
law 19742
subst 19741 5738 1 5744 19743
subst 19728 59 19724 19740 19744
mp 19725 19726 19745
* 117 18596
= 19747 1
* 17 9
* 117 18594
= 19750 1
+ 68 17
* 117 18
+ 19753 117
= 19754 1
+ 71 17
+ 426 153
+ 19757 117
= 19758 1
+ 70 17
+ 69 19760
+ 153 117
+ 426 19762
+ 426 1
= 19763 19764
mulS 17 1
law 19766
subst 18296 225 19760 19767 18298
refl 19761
law 19769
subst 19765 19760 225 19768 19770
+ 19757 1
+ 426 19688
= 19772 19773
+ 7451 5
+ 19775 1
+ 7451 8
= 19776 19777
all 19778
spec 23 69 1919
spec 19779 70 19780
spec 19774 17 19781
subst 19759 19761 19719 19771 19782
= 19754 8370
refl 19752
law 19785
subst 19784 68 71 1919 19786
subst 19755 19756 19719 19783 19787
mulS 17 8
law 19789
subst 19751 19752 19719 19788 19790
= 19747 331
refl 19718
law 19793
subst 19792 18581 9 18599 19794
subst 19748 19749 19719 19791 19795
intro 19796
gen 19797
mp 19722 19746 19798
gen 19799
gen 19800
mp 75 19717 19801
intro 19802
= 226 17342
imp 65 19804
all 19805
= 19603 48
ind 65
= 19609 1
* 0 5
= 1 19810
spec 49 1 1919
refl 48
law 19813
subst 19811 48 0 19812 19814
subst 19809 0 48 19815 19614
mp 19807 19808 19816
= 18376 1
= 19641 1
+ 64 5
* 6 17
= 1 19821
spec 62 1 1919
spec 61 5 19823
refl 17342
law 19825
subst 19822 17342 19820 19824 19826
= 19641 42
refl 19639
law 19829
subst 19828 59 64 1919 19830
subst 19819 19820 17342 19827 19831
subst 19818 19639 17342 19832 19646
intro 19833
gen 19834
mp 19806 19817 19835
gen 19836
mp 67 19803 19837
intro 19838
* 6 198
+ 226 198
= 19840 19841
imp 61 19842
all 19843
+ 19603 0
= 17461 19845
ind 61
= 17465 1
+ 19609 0
= 1 19849
add0 19603
law 19851
refl 19845
law 19853
subst 19850 19845 19603 19852 19854
subst 5845 19603 19845 19855 19617
subst 19848 0 19845 19856 17469
mp 19846 19847 19857
* 173 6
= 19859 1
+ 16078 173
= 19861 1
+ 60 6
+ 69 5
+ 19864 173
= 19865 1
+ 60 5
s 19867
+ 19864 17
s 19869
= 19870 1
+ 19639 1
s 19872
+ 19641 5
s 19874
= 19875 1
+ 19639 198
+ 19641 6
= 19878 18820
refl 19877
law 19880
subst 19879 19639 226 19649 19881
= 1 19878
addS 19639 1
law 19884
subst 19883 19877 19873 19885 19881
subst 19876 19877 19841 19882 19886
= 19870 198
+ 19864 1
+ 19654 5
= 19889 19890
+ 522 1
+ 19764 5
= 19892 19893
all 19894
spec 29 59 1919
spec 19895 1 19896
spec 19891 5 19897
refl 19868
law 19899
subst 19888 19867 19872 19898 19900
subst 19871 19873 19841 19887 19901
addS 60 5
law 19903
subst 19866 19868 19841 19902 19904
= 19861 18824
subst 19906 58 60 1919 17589
subst 19862 19863 19841 19905 19907
mulS 6 1
law 19909
subst 19860 17587 19841 19908 19910
intro 19911
gen 19912
mp 19844 19858 19913
gen 19914
mp 63 19839 19915
intro 19916
* 51 198
= 19918 198
imp 56 19919
all 19920
* 51 0
= 19922 0
ind 56
mul0 51
law 19925
mp 19923 19924 19926
* 51 6
= 19928 1
+ 55 51
+ 238 51
= 19931 1
+ 55 0
s 19933
+ 238 0
s 19935
= 19936 1
subst 5754 55 1 1919 5756
= 19936 198
add0 55
law 19940
refl 19934
law 19942
subst 19939 19933 55 19941 19943
subst 19937 5722 198 19938 19944
addS 55 0
law 19946
subst 19932 19934 198 19945 19947
mulS 51 1
law 19949
subst 19929 19930 198 19948 19950
intro 19951
gen 19952
mp 19921 19927 19953
mp 57 19917 19954
intro 19955
= 13377 1
+ 19603 1
+ 19609 5
= 19959 1
= 19959 13
refl 19958
law 19962
subst 19961 19603 0 19614 19963
subst 19960 2 1 19578 19964
mulS 1 0
law 19966
subst 19957 19958 1 19965 19967
gen 19968
mp 54 19956 19969
intro 19970
* 0 198
= 19972 0
imp 49 19973
all 19974
* 0 0
= 19976 0
ind 49
mul0 0
law 19979
mp 19977 19978 19980
* 0 6
= 19982 1
+ 48 0
+ 19810 0
= 19985 1
add0 48
law 19987
subst 19986 48 0 1919 19988
mulS 0 1
law 19990
subst 19983 19984 0 19989 19991
intro 19992
gen 19993
mp 19975 19981 19994
mp 50 19971 19995
intro 19996
= 118 25
imp 19998 3765
= 133 8
imp 20000 18309
all 20001
spec 40 17 1919
spec 20002 5 20003
spec 19999 1 20004
= 140 1
= 18877 1
spec 14 5 5733
subst 20007 13 8 20008 1919
subst 20006 42 8 20009 18913
mp 36 20005 20010
intro 20011
gen 20012
gen 20013
gen 20014
mp 47 19997 20015
intro 20016
+ 17 198
= 20018 18581
imp 20019 37
imp 38 20020
all 20021
= 5740 5738
imp 20023 109
ind 38
subst 19558 5738 1 5744 1919
subst 4986 5740 1 20026 18836
intro 20027
mp 20024 20025 20028
= 18872 9
inj 25 8
law 20031
+ 117 6
= 20033 1
subst 20034 18581 9 18599 1919
= 1 20033
addS 17 1
law 20037
refl 20018
law 20039
subst 20036 20018 18872 20038 20040
subst 18875 20018 9 20035 20041
mp 20030 20032 20042
mp 36 1919 20043
intro 20044
intro 20045
gen 20046
mp 20022 20029 20047
gen 20048
gen 20049
mp 41 20017 20050
intro 20051
+ 117 18
= 20053 1
+ 19677 5
= 20055 1
+ 13335 1
+ 17 117
+ 20058 1
= 20059 14038
spec 13284 17 13285
spec 20060 1 20061
= 20055 13
spec 8371 5 8372
refl 19
law 20065
subst 20063 18 13335 20064 20066
subst 20056 20057 31 20062 20067
= 1 20055
+ 19677 1
= 20070 14037
spec 8422 5 8423
spec 20071 1 20072
subst 20069 19 20 20073 20066
subst 20054 19 31 20068 20074
gen 20075
gen 20076
gen 20077
mp 35 20052 20078
intro 20079
+ 17 13
+ 140 17
= 1 20082
spec 8422 1 8423
spec 13283 5 20084
refl 26
law 20086
subst 20083 26 20081 20085 20087
= 20053 118
refl 20
law 20090
subst 20089 8 13 13575 20091
subst 20054 20081 26 20088 20092
subst 20056 20 26 20093 20073
gen 20094
gen 20095
gen 20096
mp 30 20080 20097
intro 20098
+ 18 198
+ 17 18581
= 20100 20101
imp 21 20102
all 20103
+ 8 0
+ 5 5738
= 20105 20106
ind 21
+ 18 0
= 20109 1
= 18 25
= 1 5740
refl 5738
law 20113
subst 20112 5738 1 5744 20114
refl 8
law 20116
subst 20111 1 5738 20115 20117
add0 8
law 20119
subst 20110 8 20106 20118 20120
mp 20107 20108 20121
+ 19677 6
= 20123 1
s 19
s 20055
= 20126 1
s 20
s 20053
= 20129 1
+ 17 9
+ 117 18594
= 20132 118
refl 20131
law 20134
subst 20133 9 18581 18602 20135
= 1 20132
addS 17 8
law 20138
subst 20137 20131 20128 20139 20135
subst 20130 20131 20101 20136 20140
= 20126 198
refl 20125
law 20143
subst 20142 19 20 1919 20144
subst 20127 20128 20101 20141 20145
addS 18 1
law 20147
subst 20124 20125 20101 20146 20148
intro 20149
gen 20150
mp 20104 20122 20151
gen 20152
gen 20153
mp 24 20099 20154
intro 20155
= 18581 15822
imp 14 20157
all 20158
= 5738 2
ind 14
+ 0 5
= 1 20162
refl 2
law 20164
subst 20163 2 1 19578 20165
subst 19556 1 2 20166 5744
mp 20160 20161 20167
s 13
= 1 15825
spec 11 1 1919
spec 10 5 20171
subst 20170 15822 20169 20172 15872
= 18594 198
refl 9
law 20175
subst 20174 8 13 1919 20176
subst 18595 20169 15822 20173 20177
subst 18832 9 15822 20178 18599
intro 20179
gen 20180
mp 20159 20168 20181
gen 20182
mp 16 20156 20183
intro 20184
+ 6 198
s 18581
= 20186 20187
imp 10 20188
all 20189
+ 198 0
= 20191 5739
ind 10
+ 6 0
= 20194 1
subst 18776 1 5738 20115 18795
add0 198
law 20197
subst 20195 198 5739 20196 20198
mp 20192 20193 20199
+ 173 6
= 20201 1
s 7
s 15828
= 20204 1
s 9
s 18594
= 20207 198
refl 20206
law 20209
subst 20208 9 18581 18602 20210
= 20204 198
refl 20203
law 20213
subst 20212 7 9 1919 20214
subst 20205 20206 20187 20211 20215
addS 6 1
law 20217
subst 20202 20203 20187 20216 20218
intro 20219
gen 20220
mp 20190 20200 20221
gen 20222
mp 12 20185 20223
intro 20224
+ 0 198
= 20226 198
imp 3 20227
all 20228
+ 0 0
= 20230 0
ind 3
add0 0
law 20233
mp 20231 20232 20234
+ 0 6
= 20236 1
s 2
s 20162
= 20239 198
refl 20238
law 20241
subst 20240 2 1 1919 20242
addS 0 1
law 20244
subst 20237 20238 198 20243 20245
intro 20246
gen 20247
mp 20229 20235 20248
mp 4 20225 20249"
run_cmd GcdFactorMeta.Checked.install ``target ``certificate `GcdFactorReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ GcdFactorKernel.Derives .pa [] target :=
  (GcdFactorKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : GcdFactorKernel.Env) : GcdFactorKernel.Holds ρ target :=
  GcdFactorKernel.accept_sound verified ρ
theorem paConsistent : ¬ GcdFactorKernel.Derives .pa [] .bot := GcdFactorKernel.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (((n2 = 0) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n3) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3)))) → False)) → False) → (((((∀ n7 : Nat, (((n2 * n7) = n0) → False)) → False) → (((((∀ n7 : Nat, (((n2 * n7) = n1) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n1) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n2) → False)) → False)))) → False)) → False) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n3) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3)))) → False)) → False) → ((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n3 + n8) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n0 = 0) → (n4 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n4) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n3)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n4) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n4) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n0) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n3) → False)) → False) → (((n0 = 0) → False) → (((∀ n8 : Nat, (((n3 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n3) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3)))) → False)) → False) → False) → (n4 = 0)) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n3) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3)))) → False)) → False) → ((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n3 + n8) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → (((((n1 = 0) → (n5 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n3)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n1) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n3) → False)) → False) → (((n1 = 0) → False) → (((∀ n8 : Nat, (((n3 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n3) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3)))) → False)) → False) → False) → (n5 = 0)) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n3) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3)))) → False)) → False) → ((∀ n7 : Nat, ((((((∀ n8 : Nat, (((n3 + n8) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → (((((n2 = 0) → (n6 = 0)) → (((((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n6) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n3)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n8 * n7) = n2) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n3) → False)) → False) → (((n2 = 0) → False) → (((∀ n8 : Nat, (((n3 * n8) = n7) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n3) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3)))) → False)) → False) → False) → (n6 = 0)) → False)) → False) → ((((∀ n7 : Nat, (((n6 + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, (((n6 + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 + n8) = n4) → False)) → False) → (((∀ n8 : Nat, (((n7 + n8) = n5) → False)) → False) → ((∀ n8 : Nat, (((n7 + n8) = n6) → False)) → False)))) → False)) → False) → False)) → False)))))))))))))))) :=
  GcdFactorKernel.export_negative verified GcdFactorKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (((n2 = 0) → False) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n3)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n3)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3))))) → (((∃ n7 : Nat, ((n2 * n7) = n0)) ∧ ((∃ n7 : Nat, ((n2 * n7) = n1)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n1)) → (∃ n8 : Nat, ((n7 * n8) = n2))))))) → (((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n3)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n3)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3))))) → (∃ n7 : Nat, (((∃ n8 : Nat, ((n3 + n8) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n0 = 0) → (n4 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n4)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n3)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n3))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n4) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n4) * n10))) + n8)))))))) ∧ ((n8 * n7) = n0))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n3)) → (((n0 = 0) → False) → ((∃ n8 : Nat, ((n3 * n8) = n7)) → False)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n3)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n3)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3))))) → False) → (n4 = 0))) → (((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n3)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n3)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3))))) → (∃ n7 : Nat, (((∃ n8 : Nat, ((n3 + n8) = (Nat.succ 0))) → (n5 = 0)) ∧ (((n1 = 0) → (n5 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n3)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n3))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ ((n8 * n7) = n1))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n3)) → (((n1 = 0) → False) → ((∃ n8 : Nat, ((n3 * n8) = n7)) → False)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n3)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n3)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3))))) → False) → (n5 = 0))) → (((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n3)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n3)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3))))) → (∃ n7 : Nat, (((∃ n8 : Nat, ((n3 + n8) = (Nat.succ 0))) → (n6 = 0)) ∧ (((n2 = 0) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n6)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n3)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n3))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)))))))) ∧ ((n8 * n7) = n2))) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n3)) → (((n2 = 0) → False) → ((∃ n8 : Nat, ((n3 * n8) = n7)) → False)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n3)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n3)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n3))))) → False) → (n6 = 0))) → ((∃ n7 : Nat, ((n6 + n7) = n4)) ∧ ((∃ n7 : Nat, ((n6 + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 + n8) = n4)) → ((∃ n8 : Nat, ((n7 + n8) = n5)) → (∃ n8 : Nat, ((n7 + n8) = n6)))))))))))))))))))))) :=
  GcdFactorKernel.export_correct verified GcdFactorKernel.emptyEnv em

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
end GcdFactorReplay
