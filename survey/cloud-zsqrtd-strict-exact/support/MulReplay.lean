-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact MulReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace QuadMulKernel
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

end QuadMulKernel



namespace QuadMulKernel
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

end QuadMulKernel



namespace QuadMulKernel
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

end QuadMulKernel



namespace QuadMulKernel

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

end QuadMulKernel



namespace QuadMulKernel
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

end QuadMulKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace QuadMulKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``QuadMulKernel.Term.var
  | "z" => some ``QuadMulKernel.Term.zero
  | "s" => some ``QuadMulKernel.Term.succ
  | "+" => some ``QuadMulKernel.Term.add
  | "*" => some ``QuadMulKernel.Term.mul
  | "bot" => some ``QuadMulKernel.Form.bot
  | "=" => some ``QuadMulKernel.Form.eq
  | "in" => some ``QuadMulKernel.Form.mem
  | "imp" => some ``QuadMulKernel.Form.imp
  | "all" => some ``QuadMulKernel.Form.allN
  | "allS" => some ``QuadMulKernel.Form.allS
  | "refl" => some ``QuadMulKernel.Law.refl
  | "inj" => some ``QuadMulKernel.Law.injective
  | "nz" => some ``QuadMulKernel.Law.nonzero
  | "add0" => some ``QuadMulKernel.Law.addZero
  | "addS" => some ``QuadMulKernel.Law.addSucc
  | "mul0" => some ``QuadMulKernel.Law.mulZero
  | "mulS" => some ``QuadMulKernel.Law.mulSucc
  | "?" => some ``QuadMulKernel.Proof.hole
  | "hyp" => some ``QuadMulKernel.Proof.hyp
  | "law" => some ``QuadMulKernel.Proof.law
  | "intro" => some ``QuadMulKernel.Proof.intro
  | "mp" => some ``QuadMulKernel.Proof.app
  | "dne" => some ``QuadMulKernel.Proof.dne
  | "gen" => some ``QuadMulKernel.Proof.genN
  | "genS" => some ``QuadMulKernel.Proof.genS
  | "spec" => some ``QuadMulKernel.Proof.specN
  | "specS" => some ``QuadMulKernel.Proof.specS
  | "subst" => some ``QuadMulKernel.Proof.subst
  | "ind" => some ``QuadMulKernel.Proof.ind
  | "comp" => some ``QuadMulKernel.Proof.comp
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

end QuadMulKernel.Export



namespace QuadMulMeta.Direct
open QuadMulKernel Lean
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
  | term (t : QuadMulKernel.Term)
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

def termM : QuadMulKernel.Term → M Expr
  | .var n => do aM ``QuadMulKernel.Term.var #[← natM n]
  | .zero => cM ``QuadMulKernel.Term.zero
  | .succ x => do aM ``QuadMulKernel.Term.succ #[← termM x]
  | .add x y => do aM ``QuadMulKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``QuadMulKernel.Term.mul #[← termM x,← termM y]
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

end QuadMulMeta.Direct

open QuadMulKernel Lean
namespace QuadMulMeta.Checked
open QuadMulMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (QuadMulKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : QuadMulKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : QuadMulKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end QuadMulMeta.Checked

namespace QuadMulMeta.Checked
open QuadMulKernel Lean Direct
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
end QuadMulMeta.Checked



namespace MulReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : QuadMulKernel.Form :=
  peanis_table% "v n5
v n3
* 0 1
v n4
v n2
* 3 4
+ 2 5
v n1
* 6 7
* 3 1
* 0 4
+ 9 10
v n0
* 11 12
+ 8 13
* 1 7
* 4 12
+ 15 16
* 3 17
* 4 7
* 1 12
+ 19 20
* 0 21
+ 18 22
+ 14 23
* 11 7
* 6 12
+ 25 26
* 0 17
* 3 21
+ 28 29
+ 27 30
= 24 31
all 32
all 33
all 34
all 35
all 36
all 37
* 12 1
* 7 4
+ 39 40
+ 17 41
* 7 1
* 12 4
+ 43 44
+ 21 45
= 42 46
all 47
all 48
all 49
all 50
+ 1 7
* 0 52
+ 4 12
* 3 54
+ 53 55
* 3 7
* 0 12
+ 57 58
+ 11 59
+ 56 60
* 3 52
* 0 54
+ 62 63
* 0 7
* 3 12
+ 65 66
+ 6 67
+ 64 68
= 61 69
all 70
all 71
all 72
all 73
all 74
all 75
+ 0 1
* 77 7
+ 3 4
* 79 12
+ 78 80
+ 59 21
+ 81 82
* 79 7
* 77 12
+ 84 85
+ 67 17
+ 86 87
= 83 88
all 89
all 90
all 91
all 92
all 93
all 94
z
* 96 7
* 96 12
+ 97 98
+ 99 96
= 100 100
all 101
all 102
* 7 96
* 12 96
+ 104 105
+ 106 96
+ 105 104
+ 108 96
= 107 109
all 110
all 111
s 96
* 113 7
+ 114 98
+ 115 12
* 113 12
+ 97 117
+ 118 7
= 116 119
all 120
all 121
* 7 113
+ 123 105
+ 124 12
* 12 113
+ 126 104
+ 127 7
= 125 128
all 129
all 130
+ 20 19
+ 132 17
+ 16 15
+ 134 21
= 133 135
all 136
all 137
all 138
all 139
+ 21 17
+ 17 21
= 141 142
all 143
all 144
all 145
all 146
+ 54 52
+ 52 54
= 148 149
all 150
all 151
all 152
all 153
bot
imp 154 155
imp 147 156
imp 157 155
imp 158 155
imp 140 159
imp 160 155
imp 161 155
imp 131 162
imp 163 155
imp 164 155
imp 122 165
imp 166 155
imp 167 155
imp 112 168
imp 169 155
imp 170 155
imp 103 171
imp 172 155
imp 173 155
imp 95 174
imp 175 155
imp 176 155
imp 76 177
imp 178 155
imp 179 155
imp 51 180
imp 181 155
imp 182 155
imp 38 183
imp 184 155"
noncomputable def certificate : QuadMulKernel.Proof :=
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
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
v n5
v n3
* 76 77
v n4
* 79 17
+ 78 80
* 81 5
* 79 77
* 76 17
+ 83 84
* 85 1
+ 82 86
* 77 5
+ 88 58
* 79 89
* 77 1
+ 57 91
* 76 92
+ 90 93
+ 87 94
* 85 5
* 81 1
+ 96 97
* 76 89
* 79 92
+ 99 100
+ 98 101
= 95 102
all 103
all 104
all 105
all 106
all 107
all 108
* 1 77
* 5 17
+ 110 111
+ 89 112
* 5 77
* 1 17
+ 114 115
+ 92 116
= 113 117
all 118
all 119
all 120
all 121
+ 77 5
* 76 123
* 79 25
+ 124 125
* 79 5
* 76 1
+ 127 128
+ 85 129
+ 126 130
* 79 123
* 76 25
+ 132 133
* 76 5
* 79 1
+ 135 136
+ 81 137
+ 134 138
= 131 139
all 140
all 141
all 142
all 143
all 144
all 145
+ 76 77
* 147 5
+ 79 17
* 149 1
+ 148 150
+ 129 92
+ 151 152
* 149 5
* 147 1
+ 154 155
+ 137 89
+ 156 157
= 153 158
all 159
all 160
all 161
all 162
all 163
all 164
* 0 5
+ 166 36
+ 167 0
= 168 168
all 169
all 170
* 5 0
* 1 0
+ 172 173
+ 174 0
+ 173 172
+ 176 0
= 175 177
all 178
all 179
* 39 5
+ 181 36
+ 182 1
+ 166 43
+ 184 5
= 183 185
all 186
all 187
* 5 39
+ 189 173
+ 190 1
+ 40 172
+ 192 5
= 191 193
all 194
all 195
+ 91 57
+ 197 89
+ 58 88
+ 199 92
= 198 200
all 201
all 202
all 203
all 204
+ 92 89
+ 89 92
= 206 207
all 208
all 209
all 210
all 211
+ 25 123
+ 123 25
= 213 214
all 215
all 216
all 217
all 218
bot
imp 219 220
imp 212 221
imp 222 220
imp 223 220
imp 205 224
imp 225 220
imp 226 220
imp 196 227
imp 228 220
imp 229 220
imp 188 230
imp 231 220
imp 232 220
imp 180 233
imp 234 220
imp 235 220
imp 171 236
imp 237 220
imp 238 220
imp 165 239
imp 240 220
imp 241 220
imp 146 242
imp 243 220
imp 244 220
imp 122 245
imp 246 220
hyp
v n6
* 249 79
+ 250 78
* 251 17
* 76 79
* 249 77
+ 253 254
* 255 1
+ 252 256
+ 80 91
* 76 258
* 77 17
+ 260 136
* 249 261
+ 259 262
+ 257 263
* 255 17
* 251 1
+ 265 266
* 249 258
* 76 261
+ 268 269
+ 267 270
= 264 271
v n7
* 273 76
+ 274 250
* 275 5
* 249 76
* 273 79
+ 277 278
* 279 1
+ 276 280
* 249 137
* 273 129
+ 282 283
+ 281 284
* 279 5
* 275 1
+ 286 287
* 273 137
* 249 129
+ 289 290
+ 288 291
= 285 292
all 293
v n8
* 295 249
* 273 17
+ 296 297
* 298 5
* 273 249
* 295 17
+ 300 301
* 302 1
+ 299 303
* 249 5
+ 305 58
* 273 306
* 249 1
+ 57 308
* 295 309
+ 307 310
+ 304 311
* 302 5
* 298 1
+ 313 314
* 295 306
* 273 309
+ 316 317
+ 315 318
= 312 319
all 320
all 321
v n9
* 323 77
+ 324 301
* 325 5
* 295 77
* 323 17
+ 327 328
* 329 1
+ 326 330
* 295 89
* 323 92
+ 332 333
+ 331 334
* 329 5
* 325 1
+ 336 337
* 323 89
* 295 92
+ 339 340
+ 338 341
= 335 342
all 343
all 344
all 345
v n10
* 347 77
+ 348 80
* 349 5
* 347 17
+ 83 351
* 352 1
+ 350 353
* 347 92
+ 90 355
+ 354 356
* 352 5
* 349 1
+ 358 359
* 347 89
+ 361 100
+ 360 362
= 357 363
all 364
all 365
all 366
all 367
spec 108 76 248
spec 368 79 369
spec 346 77 370
spec 322 17 371
spec 294 5 372
spec 272 1 373
gen 374
gen 375
gen 376
gen 377
gen 378
gen 379
mp 109 248 380
* 1 79
* 17 77
+ 382 383
+ 258 384
* 17 79
+ 386 110
+ 261 387
= 385 388
* 1 76
* 5 79
+ 390 391
+ 137 392
* 5 76
+ 394 382
+ 129 395
= 393 396
all 397
* 1 249
+ 399 111
+ 306 400
* 5 249
+ 402 115
+ 309 403
= 401 404
all 405
all 406
spec 121 77 248
spec 407 17 408
spec 398 5 409
spec 389 1 410
gen 411
gen 412
gen 413
gen 414
mp 122 248 415
* 249 149
+ 77 1
* 76 418
+ 417 419
+ 84 308
+ 255 421
+ 420 422
* 76 149
* 249 418
+ 424 425
* 249 17
+ 427 128
+ 251 428
+ 426 429
= 423 430
+ 76 5
* 273 432
+ 79 1
* 249 434
+ 433 435
* 273 1
+ 305 437
+ 279 438
+ 436 439
* 249 432
* 273 434
+ 441 442
* 273 5
+ 444 308
+ 275 445
+ 443 446
= 440 447
all 448
+ 249 5
* 295 450
* 273 25
+ 451 452
* 295 1
+ 444 454
+ 302 455
+ 453 456
* 273 450
* 295 25
+ 458 459
* 295 5
+ 461 437
+ 298 462
+ 460 463
= 457 464
all 465
all 466
* 323 123
+ 468 459
* 323 1
+ 461 470
+ 329 471
+ 469 472
* 295 123
* 323 25
+ 474 475
* 323 5
+ 477 454
+ 325 478
+ 476 479
= 473 480
all 481
all 482
all 483
* 347 123
+ 485 125
* 347 1
+ 127 487
+ 352 488
+ 486 489
* 347 25
+ 132 491
* 347 5
+ 493 136
+ 349 494
+ 492 495
= 490 496
all 497
all 498
all 499
all 500
spec 145 76 248
spec 501 79 502
spec 484 77 503
spec 467 17 504
spec 449 5 505
spec 431 1 506
gen 507
gen 508
gen 509
gen 510
gen 511
gen 512
mp 146 248 513
+ 249 79
* 515 17
+ 516 155
+ 421 261
+ 517 518
* 147 17
* 515 1
+ 520 521
+ 428 258
+ 522 523
= 519 524
+ 273 76
* 526 5
+ 527 521
+ 438 129
+ 528 529
* 515 5
* 526 1
+ 531 532
+ 445 137
+ 533 534
= 530 535
all 536
+ 295 249
* 538 5
+ 273 17
* 540 1
+ 539 541
+ 455 309
+ 542 543
* 540 5
* 538 1
+ 545 546
+ 462 306
+ 547 548
= 544 549
all 550
all 551
+ 323 77
* 553 5
+ 295 17
* 555 1
+ 554 556
+ 471 92
+ 557 558
* 555 5
* 553 1
+ 560 561
+ 478 89
+ 562 563
= 559 564
all 565
all 566
all 567
+ 347 77
* 569 5
+ 570 150
+ 488 92
+ 571 572
* 569 1
+ 154 574
+ 494 89
+ 575 576
= 573 577
all 578
all 579
all 580
all 581
spec 164 76 248
spec 582 79 583
spec 568 77 584
spec 552 17 585
spec 537 5 586
spec 525 1 587
gen 588
gen 589
gen 590
gen 591
gen 592
gen 593
mp 165 248 594
* 0 17
+ 596 36
+ 597 0
= 598 598
spec 170 5 248
spec 599 1 600
gen 601
gen 602
mp 171 248 603
* 17 0
+ 605 173
+ 606 0
+ 173 605
+ 608 0
= 607 609
spec 179 5 248
spec 610 1 611
gen 612
gen 613
mp 180 248 614
* 39 17
+ 616 36
+ 617 1
+ 596 43
+ 619 17
= 618 620
spec 187 5 248
spec 621 1 622
gen 623
gen 624
mp 188 248 625
* 17 39
+ 627 173
+ 628 1
+ 40 605
+ 630 17
= 629 631
spec 195 5 248
spec 632 1 633
gen 634
gen 635
mp 196 248 636
+ 136 260
+ 638 258
+ 91 80
+ 640 261
= 639 641
+ 128 127
+ 643 137
+ 136 135
+ 645 129
= 644 646
all 647
+ 308 57
+ 649 306
+ 58 305
+ 651 309
= 650 652
all 653
all 654
spec 204 77 248
spec 655 17 656
spec 648 5 657
spec 642 1 658
gen 659
gen 660
gen 661
gen 662
mp 205 248 663
+ 261 258
+ 258 261
= 665 666
+ 129 137
+ 137 129
= 668 669
all 670
+ 309 306
+ 306 309
= 672 673
all 674
all 675
spec 211 77 248
spec 676 17 677
spec 671 5 678
spec 667 1 679
gen 680
gen 681
gen 682
gen 683
mp 212 248 684
+ 418 149
+ 149 418
= 686 687
+ 434 432
+ 432 434
= 689 690
all 691
+ 25 450
+ 450 25
= 693 694
all 695
all 696
spec 218 77 248
spec 697 17 698
spec 692 5 699
spec 688 1 700
gen 701
gen 702
gen 703
gen 704
mp 219 685 705
intro 706
mp 223 664 707
intro 708
mp 226 637 709
intro 710
mp 229 626 711
intro 712
mp 232 615 713
intro 714
mp 235 604 715
intro 716
mp 238 595 717
intro 718
mp 241 514 719
intro 720
mp 244 416 721
intro 722
mp 247 381 723
intro 724
intro 725
+ 123 149
= 727 1
+ 17 77
+ 5 729
+ 1 730
+ 149 123
= 1 732
= 732 1
+ 5 77
+ 1 17
+ 735 736
+ 17 79
+ 738 735
= 739 1
+ 1 729
+ 5 741
+ 77 8
+ 5 418
= 743 744
all 745
spec 34 5 248
spec 746 1 747
spec 32 729 748
+ 77 736
+ 5 750
+ 79 735
+ 17 752
= 753 25
= 752 1
+ 77 17
+ 1 756
+ 79 77
+ 5 758
= 759 8
+ 1 79
= 434 761
spec 15 77 248
spec 762 17 763
refl 757
law 765
subst 760 756 729 764 766
+ 79 8
+ 5 434
= 768 769
+ 76 8
+ 76 1
+ 5 772
= 771 773
all 774
spec 34 77 248
spec 775 1 776
spec 770 17 777
subst 755 757 741 767 778
refl 751
law 780
subst 754 750 741 779 781
+ 738 1
+ 17 434
= 783 784
+ 123 1
= 786 743
all 787
spec 23 5 248
spec 788 77 789
spec 785 736 790
subst 740 751 742 782 791
subst 740 742 731 749 792
+ 735 25
+ 738 123
= 795 783
+ 1 77
= 418 797
spec 15 17 248
spec 798 1 799
refl 794
law 801
subst 796 25 736 800 802
+ 1 123
= 732 804
spec 762 5 763
refl 214
law 807
subst 805 123 735 806 808
subst 734 794 737 803 809
subst 734 737 731 793 810
subst 733 214 731 811 808
+ 736 735
+ 735 738
= 814 1
+ 17 735
+ 1 816
+ 77 738
+ 5 818
= 819 8
+ 77 25
+ 17 418
= 821 822
all 770
spec 34 17 248
spec 824 5 825
spec 823 77 826
refl 817
law 828
subst 820 816 730 827 829
+ 735 1
= 831 744
spec 23 1 248
spec 22 17 833
spec 832 735 834
subst 815 817 731 830 835
+ 736 123
+ 735 149
= 838 831
refl 837
law 840
subst 839 123 735 806 841
+ 1 149
= 727 843
refl 213
law 845
subst 844 25 736 800 846
subst 728 837 813 842 847
subst 728 813 731 836 848
subst 728 731 214 812 849
gen 850
gen 851
gen 852
gen 853
mp 219 726 854
intro 855
+ 260 127
+ 80 88
+ 857 858
= 859 1
+ 111 114
+ 110 861
+ 115 862
+ 858 857
= 1 864
= 864 1
+ 115 114
+ 867 112
+ 114 386
+ 391 383
+ 869 870
= 871 1
+ 114 112
+ 115 873
+ 386 870
+ 114 875
+ 114 1
= 876 877
= 875 1
+ 114 111
+ 110 880
+ 386 383
+ 391 882
+ 391 1
= 883 884
+ 386 1
+ 1 386
= 886 887
spec 15 114 248
spec 888 111 889
refl 881
law 891
subst 885 880 861 890 892
+ 386 884
+ 391 886
= 894 895
* 77 76
+ 897 8
+ 897 1
+ 5 899
= 898 900
all 901
spec 34 114 248
spec 902 110 903
spec 896 111 904
subst 879 881 862 893 905
refl 874
law 907
subst 878 873 862 906 908
+ 869 1
+ 114 886
= 910 911
+ 386 5
+ 913 1
+ 386 8
= 914 915
all 916
spec 23 115 248
spec 917 114 918
spec 912 112 919
subst 872 874 863 909 920
+ 867 92
+ 869 857
= 923 910
= 857 1
+ 111 110
+ 383 1
+ 1 383
= 927 928
spec 15 111 248
spec 929 110 930
+ 111 91
+ 383 127
= 933 927
= 136 382
spec 54 77 248
spec 935 1 936
refl 932
law 938
subst 934 91 110 937 939
+ 1 127
= 857 941
= 91 110
spec 54 17 248
spec 943 5 944
refl 92
law 946
subst 942 57 111 945 947
subst 925 932 926 940 948
subst 925 926 112 931 949
refl 922
law 951
subst 924 92 112 950 952
+ 1 857
= 864 954
= 858 1
spec 888 115 889
+ 114 58
+ 386 88
= 959 886
spec 943 1 944
refl 958
law 962
subst 960 58 115 961 963
+ 1 88
= 858 965
spec 935 5 936
refl 89
law 968
subst 966 88 114 967 969
subst 956 958 116 964 970
subst 956 116 867 957 971
refl 207
law 973
subst 955 89 867 972 974
subst 866 922 868 953 975
subst 866 868 863 921 976
subst 865 207 863 977 974
+ 112 867
+ 870 869
= 980 1
+ 115 861
+ 110 982
+ 391 877
+ 114 884
= 984 985
* 17 76
+ 987 8
+ 987 1
+ 5 989
= 988 990
all 991
spec 34 110 248
spec 992 115 993
spec 986 861 994
+ 111 867
+ 110 996
+ 383 869
+ 391 998
= 999 884
+ 383 877
+ 114 927
= 1001 1002
* 77 79
+ 1004 8
+ 1004 1
+ 5 1006
= 1005 1007
all 1008
spec 34 111 248
spec 1009 115 1010
spec 1003 114 1011
refl 997
law 1013
subst 1000 996 982 1012 1014
+ 870 1
+ 391 927
= 1016 1017
+ 987 5
+ 1019 1
= 1020 988
all 1021
spec 23 110 248
spec 1022 111 1023
spec 1018 867 1024
subst 981 997 983 1015 1025
subst 981 983 863 995 1026
+ 112 89
+ 870 858
= 1029 1016
refl 1028
law 1031
subst 1030 89 867 972 1032
+ 1 858
= 859 1034
refl 206
law 1036
subst 1035 92 112 950 1037
subst 860 1028 979 1033 1038
subst 860 979 863 1027 1039
subst 860 863 207 978 1040
gen 1041
gen 1042
gen 1043
gen 1044
mp 212 856 1045
intro 1046
+ 127 260
+ 1048 858
= 1049 1
+ 88 80
+ 1051 857
= 1 1052
= 1052 1
= 1052 954
= 1051 1
+ 115 88
+ 114 80
= 1058 877
refl 1057
law 1060
subst 1059 88 114 967 1061
+ 1 80
= 1051 1063
refl 199
law 1065
subst 1064 58 115 961 1066
subst 1056 1057 867 1062 1067
refl 200
law 1069
subst 1055 199 867 1068 1070
subst 1054 922 868 953 1071
subst 1054 868 863 921 1072
subst 1053 200 863 1073 1070
= 1049 1034
= 1048 1
+ 110 57
+ 391 260
= 1078 884
refl 1077
law 1080
subst 1079 57 111 945 1081
+ 1 260
= 1048 1083
refl 197
law 1085
subst 1084 91 110 937 1086
subst 1076 1077 112 1082 1087
refl 198
law 1089
subst 1075 197 112 1088 1090
subst 1050 1028 979 1033 1091
subst 1050 979 863 1027 1092
subst 1050 863 200 1074 1093
gen 1094
gen 1095
gen 1096
gen 1097
mp 205 1047 1098
intro 1099
+ 627 172
+ 1101 5
= 1102 1
+ 189 605
+ 1104 17
= 1 1105
= 1105 736
= 1104 1
+ 1 0
add0 1
law 1110
+ 1 172
+ 5 605
= 1113 8
mul0 5
law 1115
refl 1112
law 1117
subst 1114 172 0 1116 1118
+ 1 605
= 1104 1120
spec 41 1 248
refl 192
law 1123
subst 1121 40 1 1122 1124
subst 1108 1112 1109 1119 1125
subst 1108 1109 1 1111 1126
refl 193
law 1128
subst 1107 192 1 1127 1129
subst 1106 193 13 1130 1129
= 25 736
spec 15 5 248
spec 1132 1 1133
= 1102 13
= 1101 1
+ 5 0
add0 5
law 1138
+ 5 173
+ 17 172
= 1141 25
mul0 1
law 1143
refl 1140
law 1145
subst 1142 173 0 1144 1146
= 1101 1112
spec 41 5 248
refl 190
law 1150
subst 1148 189 5 1149 1151
subst 1136 1140 1137 1147 1152
subst 1136 1137 5 1139 1153
refl 191
law 1155
subst 1135 190 5 1154 1156
subst 1103 8 13 1134 1157
subst 1103 13 193 1131 1158
gen 1159
gen 1160
mp 196 1100 1161
intro 1162
+ 616 166
+ 1164 5
= 1165 1
+ 596 181
+ 1167 17
= 1 1168
= 1168 736
= 1167 1
spec 3 1 248
+ 0 43
+ 0 181
= 1174 2
spec 44 1 248
refl 1173
law 1177
subst 1175 43 1 1176 1178
+ 1 181
= 1167 1180
spec 37 5 248
refl 184
law 1183
subst 1181 166 0 1182 1184
subst 1171 1173 2 1179 1185
subst 1171 2 1 1172 1186
refl 185
law 1188
subst 1170 184 1 1187 1189
subst 1169 185 13 1190 1189
= 1165 13
= 1164 1
+ 5 36
+ 17 166
= 1195 25
spec 37 1 248
refl 1194
law 1198
subst 1196 36 0 1197 1199
+ 1 166
= 1164 1201
spec 44 5 248
refl 182
law 1204
subst 1202 181 5 1203 1205
subst 1193 1194 1137 1200 1206
subst 1193 1137 5 1139 1207
refl 183
law 1209
subst 1192 182 5 1208 1210
subst 1166 8 13 1134 1211
subst 1166 13 185 1191 1212
gen 1213
gen 1214
mp 188 1163 1215
intro 1216
+ 605 172
+ 1218 0
= 1219 1
+ 172 605
+ 1221 0
= 1 1222
= 1222 1
+ 0 0
add0 0
law 1226
= 1222 1109
= 1221 1
+ 0 172
+ 0 605
= 1231 2
refl 1230
law 1233
subst 1232 172 0 1116 1234
= 1221 1120
refl 176
law 1237
subst 1236 173 0 1144 1238
subst 1229 1230 1225 1235 1239
subst 1229 1225 0 1227 1240
refl 177
law 1242
subst 1228 176 0 1241 1243
subst 1224 1225 0 1227 1244
subst 1223 177 0 1245 1243
= 1219 1109
= 1218 1
+ 0 173
= 1230 2
refl 1249
law 1251
subst 1250 173 0 1144 1252
= 1218 1112
refl 174
law 1255
subst 1254 172 0 1116 1256
subst 1248 1249 1225 1253 1257
subst 1248 1225 0 1227 1258
refl 175
law 1260
subst 1247 174 0 1259 1261
subst 1220 1225 0 1227 1262
subst 1220 0 177 1246 1263
gen 1264
gen 1265
mp 180 1217 1266
intro 1267
refl 168
law 1269
gen 1270
gen 1271
mp 171 1268 1272
intro 1273
+ 516 148
+ 84 305
+ 1276 857
+ 1275 1277
= 1278 1
+ 391 394
+ 114 1280
+ 111 1281
+ 390 1282
+ 382 1283
+ 110 1284
+ 115 1285
+ 520 531
+ 427 135
+ 1288 858
+ 1287 1289
= 1 1290
= 1290 1
+ 111 391
+ 390 1293
+ 110 1294
+ 114 394
+ 382 1296
+ 115 1297
+ 1295 1298
+ 383 987
+ 402 1300
+ 391 1301
* 17 249
+ 386 1303
+ 394 1304
+ 114 1305
+ 1302 1306
= 1307 1
+ 115 1284
+ 110 1309
spec 986 1284 994
+ 1294 1298
+ 110 1312
+ 1301 1306
+ 391 1314
= 1315 884
= 1314 1
+ 382 1282
+ 115 1318
+ 390 1319
+ 987 1303
+ 386 1321
+ 383 1322
+ 394 1323
+ 114 1324
+ 402 1325
= 1326 1
+ 390 1318
+ 115 1328
+ 402 1324
+ 114 1330
= 1331 877
+ 394 1
+ 402 1333
+ 402 1
+ 394 1335
= 1334 1336
* 17 273
+ 1338 8
+ 1338 1
+ 5 1340
= 1339 1341
all 1342
spec 34 390 248
spec 1343 382 1344
spec 1337 1282 1345
refl 1329
law 1347
subst 1332 1328 1284 1346 1348
+ 402 877
+ 114 1335
= 1350 1351
spec 1343 115 1344
spec 1352 1318 1353
subst 1327 1329 1309 1349 1354
+ 1293 1298
+ 390 1356
+ 1300 1306
+ 402 1358
= 1359 1335
= 1358 1
+ 382 1281
+ 115 1362
+ 111 1363
+ 394 1322
+ 114 1365
+ 383 1366
= 1367 1
+ 111 1362
+ 115 1369
+ 383 1365
+ 114 1371
= 1372 877
+ 383 1333
+ 394 927
= 1374 1375
spec 1009 382 1010
spec 1376 1281 1377
refl 1370
law 1379
subst 1373 1369 1318 1378 1380
spec 1003 1362 1011
subst 1368 1370 1319 1381 1382
+ 391 1298
+ 111 1384
+ 987 1306
+ 383 1386
= 1387 927
= 1386 1
+ 391 1297
+ 115 1390
+ 987 1305
+ 114 1392
= 1393 877
= 1392 1
+ 391 1296
+ 382 1396
+ 987 1304
+ 394 1398
= 1399 1333
+ 987 886
+ 386 989
= 1401 1402
* 77 249
+ 1404 8
+ 1404 1
+ 5 1406
= 1405 1407
all 1408
spec 34 391 248
spec 1409 114 1410
spec 1403 394 1411
refl 1397
law 1413
subst 1400 1396 1281 1412 1414
+ 987 1333
+ 394 989
= 1416 1417
spec 1409 382 1410
spec 1418 1296 1419
subst 1395 1397 1362 1415 1420
refl 1391
law 1422
subst 1394 1390 1362 1421 1423
+ 987 877
+ 114 989
= 1425 1426
spec 1409 115 1410
spec 1427 1297 1428
subst 1389 1391 1363 1424 1429
refl 1385
law 1431
subst 1388 1384 1363 1430 1432
+ 1300 1
+ 383 989
= 1434 1435
+ 1004 5
+ 1437 1
= 1438 1005
all 1439
spec 23 111 248
spec 1440 391 1441
spec 1436 1298 1442
subst 1361 1385 1364 1433 1443
subst 1361 1364 1319 1383 1444
refl 1357
law 1446
subst 1360 1356 1319 1445 1447
+ 1301 1
+ 402 1434
= 1449 1450
+ 1338 5
+ 1452 1
= 1453 1339
all 1454
spec 23 390 248
spec 1455 1293 1456
spec 1451 1298 1457
subst 1317 1357 1320 1448 1458
subst 1317 1320 1309 1355 1459
refl 1313
law 1461
subst 1316 1312 1309 1460 1462
+ 1302 1
+ 391 1449
= 1464 1465
spec 1022 1294 1023
spec 1466 1298 1467
subst 1308 1313 1310 1463 1468
subst 1308 1310 1286 1311 1469
+ 1295 157
+ 1302 1289
= 1472 1464
= 1289 1
+ 382 394
+ 1475 867
+ 394 1303
+ 1477 869
= 1478 1
+ 115 1296
+ 382 1480
+ 394 877
+ 114 1333
= 1482 1483
+ 1303 8
+ 1303 1
+ 5 1486
= 1485 1487
all 1488
spec 34 382 248
spec 1489 115 1490
spec 1484 1296 1491
+ 394 867
+ 382 1493
+ 1303 869
+ 394 1495
= 1496 1333
= 1495 1
+ 394 114
+ 115 1499
+ 1303 386
+ 114 1501
= 1502 877
+ 1 1303
= 1486 1504
spec 15 394 248
spec 1505 114 1506
refl 1500
law 1508
subst 1503 1499 1296 1507 1509
+ 1303 877
+ 114 1486
= 1511 1512
* 77 273
+ 1514 8
+ 1514 1
+ 5 1516
= 1515 1517
all 1518
spec 34 394 248
spec 1519 115 1520
spec 1513 114 1521
subst 1498 1500 1480 1510 1522
refl 1494
law 1524
subst 1497 1493 1480 1523 1525
+ 1477 1
+ 394 1486
= 1527 1528
+ 1303 5
+ 1530 1
= 1531 1485
all 1532
spec 23 382 248
spec 1533 394 1534
spec 1529 867 1535
subst 1479 1494 1481 1526 1536
subst 1479 1481 1298 1492 1537
+ 1475 89
+ 1477 858
= 1540 1527
refl 1539
law 1542
subst 1541 89 867 972 1543
= 1289 1034
= 1288 1
spec 1505 382 1506
+ 394 136
+ 1303 135
= 1549 1486
= 128 390
spec 54 79 248
spec 1551 1 1552
refl 1548
law 1554
subst 1550 136 382 1553 1555
+ 1 135
= 1288 1557
= 308 399
spec 54 76 248
spec 1559 5 1560
refl 137
law 1562
subst 1558 135 394 1561 1563
subst 1546 1548 395 1556 1564
subst 1546 395 1475 1547 1565
refl 157
law 1567
subst 1545 137 1475 1566 1568
subst 1474 1539 1476 1544 1569
subst 1474 1476 1298 1538 1570
refl 1471
law 1572
subst 1473 157 1298 1571 1573
+ 1 1289
= 1290 1575
= 1287 1
+ 110 390
+ 1293 1578
+ 391 402
+ 1300 1580
= 1581 1
+ 110 392
+ 111 1583
+ 402 987
+ 391 1585
+ 383 1586
= 1587 1
+ 111 392
+ 110 1589
+ 383 1585
+ 391 1591
= 1592 884
+ 383 1335
+ 402 927
= 1594 1595
spec 1009 390 1010
spec 1596 391 1597
refl 1590
law 1599
subst 1593 1589 1294 1598 1600
+ 383 884
= 1602 1017
spec 1009 110 1010
spec 1603 392 1604
subst 1588 1590 1295 1601 1605
+ 391 1578
+ 111 1607
+ 987 1580
+ 383 1609
= 1610 927
= 1609 1
+ 391 390
+ 110 1613
+ 987 402
+ 391 1615
= 1616 884
+ 1 987
= 989 1618
spec 15 391 248
spec 1619 390 1620
refl 1614
law 1622
subst 1617 1613 392 1621 1623
+ 987 884
+ 391 989
= 1625 1626
spec 1409 110 1410
spec 1627 390 1628
subst 1612 1614 1583 1624 1629
refl 1608
law 1631
subst 1611 1607 1583 1630 1632
spec 1436 1578 1442
subst 1582 1608 1584 1633 1634
subst 1582 1584 1295 1606 1635
+ 1293 155
+ 1300 531
= 1638 1434
= 531 1
+ 77 76
* 1641 1
+ 79 249
* 1643 5
= 1644 1
+ 91 128
+ 127 305
= 1647 1
+ 110 128
+ 391 305
= 1650 884
spec 1559 1 1560
refl 1649
law 1653
subst 1651 128 390 1652 1654
+ 1 305
= 1647 1656
refl 1646
law 1658
subst 1657 91 110 937 1659
subst 1648 1649 1578 1655 1660
* 1643 1
+ 136 308
= 1662 1663
* 432 1
+ 128 47
= 1665 1666
all 1667
spec 68 77 248
spec 1668 76 1669
spec 1664 1 1670
subst 1645 1646 1578 1661 1671
= 531 52
+ 249 1
+ 1 249
= 1674 1675
spec 15 76 248
spec 1676 77 1677
refl 155
law 1679
subst 1673 147 1641 1678 1680
subst 1640 1642 1578 1672 1681
refl 1637
law 1683
subst 1639 155 1578 1682 1684
+ 1 531
= 1287 1686
= 520 1
* 738 5
* 1641 17
= 1690 1
+ 57 127
+ 260 84
= 1693 1
+ 111 127
+ 383 84
= 1696 927
spec 1551 5 1552
refl 1695
law 1699
subst 1697 127 391 1698 1700
+ 1 84
= 1693 1702
refl 1692
law 1704
subst 1703 57 111 945 1705
subst 1694 1695 1293 1701 1706
= 1642 1646
+ 79 5
* 1709 1
+ 136 47
= 1710 1711
all 1712
spec 68 17 248
spec 1713 79 1714
spec 1708 5 1715
subst 1691 1692 1293 1707 1716
= 520 115
+ 1 76
= 772 1719
spec 15 79 248
spec 1720 17 1721
refl 154
law 1723
subst 1718 149 738 1722 1724
subst 1688 1689 1293 1717 1725
refl 156
law 1727
subst 1687 154 1293 1726 1728
subst 1577 1637 1579 1685 1729
subst 1577 1579 1295 1636 1730
refl 158
law 1732
subst 1576 156 1295 1731 1733
subst 1292 1471 1299 1574 1734
subst 1292 1299 1286 1470 1735
subst 1291 158 1286 1736 1733
+ 1298 1295
+ 1306 1302
= 1739 1
+ 1297 1295
+ 115 1741
+ 1305 1302
+ 114 1743
= 1744 877
= 1743 1
+ 110 1283
+ 382 1747
+ 394 884
+ 391 1333
= 1749 1750
spec 1489 110 1490
spec 1751 1283 1752
+ 1296 1295
+ 382 1754
+ 1304 1302
+ 394 1756
= 1757 1333
= 1756 1
+ 111 1280
+ 390 1760
+ 110 1761
+ 114 1762
+ 383 1321
+ 402 1764
+ 391 1765
+ 386 1766
= 1767 1
+ 114 1761
+ 110 1769
+ 386 1765
+ 391 1771
= 1772 884
= 1771 1
+ 114 1760
+ 390 1775
+ 386 1764
+ 402 1777
= 1778 1335
+ 386 927
+ 383 886
= 1780 1781
spec 902 111 903
spec 1782 1280 1783
refl 1776
law 1785
subst 1779 1775 1282 1784 1786
+ 386 1335
+ 402 886
= 1788 1789
spec 902 390 903
spec 1790 1760 1791
subst 1774 1776 1283 1787 1792
refl 1770
law 1794
subst 1773 1769 1283 1793 1795
spec 896 1761 904
subst 1768 1770 1747 1796 1797
+ 394 1295
+ 114 1799
+ 1303 1302
+ 386 1801
= 1802 886
= 1801 1
+ 394 1294
+ 110 1805
+ 1303 1301
+ 391 1807
= 1808 884
= 1807 1
+ 394 1293
+ 390 1811
+ 1303 1300
+ 402 1813
= 1814 1335
= 1813 1
+ 394 391
+ 111 1817
+ 1303 987
+ 383 1819
= 1820 927
spec 1505 391 1506
refl 1818
law 1823
subst 1821 1817 1280 1822 1824
+ 1303 927
+ 383 1486
= 1826 1827
spec 1519 111 1520
spec 1828 391 1829
subst 1816 1818 1760 1825 1830
refl 1812
law 1832
subst 1815 1811 1760 1831 1833
+ 1303 1335
+ 402 1486
= 1835 1836
spec 1519 390 1520
spec 1837 1293 1838
subst 1810 1812 1761 1834 1839
refl 1806
law 1841
subst 1809 1805 1761 1840 1842
+ 1303 884
+ 391 1486
= 1844 1845
spec 1519 110 1520
spec 1846 1294 1847
subst 1804 1806 1762 1843 1848
refl 1800
law 1850
subst 1803 1799 1762 1849 1851
+ 1304 1
+ 386 1486
= 1853 1854
+ 897 5
+ 1856 1
= 1857 898
all 1858
spec 23 114 248
spec 1859 394 1860
spec 1855 1295 1861
subst 1759 1800 1763 1852 1862
subst 1759 1763 1747 1798 1863
refl 1755
law 1865
subst 1758 1754 1747 1864 1866
+ 1305 1
+ 394 1853
= 1868 1869
spec 1533 1296 1534
spec 1870 1295 1871
subst 1746 1755 1748 1867 1872
subst 1746 1748 1285 1753 1873
refl 1742
law 1875
subst 1745 1741 1285 1874 1876
+ 1306 1
+ 114 1868
= 1878 1879
spec 917 1297 918
spec 1880 1295 1881
subst 1740 1742 1286 1877 1882
+ 1298 152
+ 1306 1277
= 1885 1878
= 1277 1
+ 392 112
+ 1585 870
= 1889 1
+ 110 1293
+ 390 1891
+ 402 884
+ 391 1335
= 1893 1894
spec 1343 110 1344
spec 1895 1293 1896
+ 391 112
+ 390 1898
+ 987 870
+ 402 1900
= 1901 1335
= 1900 1
+ 391 111
+ 110 1904
+ 987 383
+ 391 1906
= 1907 884
spec 1619 111 1620
refl 1905
law 1910
subst 1908 1904 1293 1909 1911
spec 1627 111 1628
subst 1903 1905 1891 1912 1913
refl 1899
law 1915
subst 1902 1898 1891 1914 1916
+ 1585 1
+ 402 989
= 1918 1919
spec 1455 391 1456
spec 1920 112 1921
subst 1890 1899 1892 1917 1922
subst 1890 1892 1295 1897 1923
+ 392 92
+ 1585 857
= 1926 1918
refl 1925
law 1928
subst 1927 92 112 950 1929
= 1277 954
= 1276 1
+ 391 128
+ 987 305
= 1934 989
refl 1933
law 1936
subst 1935 128 390 1652 1937
= 1276 1656
refl 129
law 1940
subst 1939 127 391 1698 1941
subst 1932 1933 1613 1938 1942
subst 1932 1613 392 1621 1943
refl 152
law 1945
subst 1931 129 392 1944 1946
subst 1887 1925 1888 1930 1947
subst 1887 1888 1295 1924 1948
refl 1884
law 1950
subst 1886 152 1295 1949 1951
+ 1 1277
= 1278 1953
= 1275 1
+ 115 382
+ 1296 1956
+ 1304 1296
= 1958 1
+ 115 1475
+ 114 1960
+ 114 1477
+ 386 1962
= 1963 1
+ 114 1475
+ 115 1965
+ 386 1477
+ 114 1967
= 1968 877
+ 386 1333
+ 394 886
= 1970 1971
spec 902 382 903
spec 1972 394 1973
refl 1966
law 1975
subst 1969 1965 1297 1974 1976
+ 386 877
= 1978 911
spec 902 115 903
spec 1979 1475 1980
subst 1964 1966 1298 1977 1981
+ 394 1956
+ 114 1983
+ 1303 1296
+ 386 1985
= 1986 886
= 1985 1
+ 115 395
+ 1303 394
+ 114 1990
= 1991 877
refl 1989
law 1993
subst 1992 395 1475 1547 1994
spec 1513 382 1521
subst 1988 1989 1960 1995 1996
refl 1984
law 1998
subst 1987 1983 1960 1997 1999
spec 1855 1956 1861
subst 1959 1984 1961 2000 2001
subst 1959 1961 1298 1982 2002
+ 1296 150
+ 1304 148
= 2005 1853
= 148 1
* 738 1
* 1641 5
= 2009 1
+ 58 136
+ 88 135
= 2012 1
+ 115 136
+ 114 135
= 2015 877
refl 2014
law 2017
subst 2016 136 382 1553 2018
= 2012 1557
refl 2011
law 2021
subst 2020 58 115 961 2022
subst 2013 2014 1956 2019 2023
spec 1708 1 1715
subst 2010 2011 1956 2024 2025
= 148 52
refl 150
law 2028
subst 2027 149 738 1722 2029
subst 2007 2008 1956 2026 2030
refl 2004
law 2032
subst 2006 150 1956 2031 2033
+ 1 148
= 1275 2035
= 516 1
* 1643 17
= 2038 1
+ 80 427
= 2040 1
+ 386 427
= 2042 886
refl 2015
law 2044
subst 2043 135 394 1561 2045
+ 1 427
= 2040 2047
refl 2012
law 2049
subst 2048 88 114 967 2050
subst 2041 2015 1296 2046 2051
spec 1664 5 1670
subst 2039 2012 1296 2052 2053
= 516 115
refl 148
law 2056
subst 2055 147 1641 1678 2057
subst 2037 2009 1296 2054 2058
refl 151
law 2060
subst 2036 148 1296 2059 2061
subst 1955 2004 1957 2034 2062
subst 1955 1957 1298 2003 2063
refl 153
law 2065
subst 1954 151 1298 2064 2066
subst 1279 1884 1738 1952 2067
subst 1279 1738 1286 1883 2068
subst 1279 1286 158 1737 2069
gen 2070
gen 2071
gen 2072
gen 2073
gen 2074
gen 2075
mp 165 1274 2076
intro 2077
+ 417 124
+ 255 1276
+ 2079 2080
= 2081 1
+ 1004 897
+ 987 2083
+ 386 2084
+ 394 2085
+ 391 2086
+ 390 2087
+ 382 2088
* 249 123
+ 424 2090
+ 251 1288
+ 2091 2092
= 1 2093
= 2093 1
+ 987 1004
+ 391 2096
+ 390 2097
+ 386 897
+ 394 2099
+ 382 2100
+ 2098 2101
* 79 76
+ 1404 2103
+ 987 2104
+ 402 2105
* 79 249
+ 897 2107
+ 1303 2108
+ 394 2109
+ 2106 2110
= 2111 1
+ 382 2087
+ 390 2113
spec 1337 2087 1345
+ 2097 2101
+ 390 2116
+ 2105 2110
+ 402 2118
= 2119 1335
= 2118 1
+ 382 2086
+ 391 2122
spec 1418 2086 1419
+ 2096 2101
+ 391 2125
+ 2104 2110
+ 987 2127
= 2128 989
= 2127 1
+ 386 2083
+ 394 2131
+ 382 2132
+ 987 2133
+ 2103 2107
+ 897 2135
+ 1303 2136
+ 394 2137
+ 1404 2138
= 2139 1
+ 987 2132
+ 382 2141
+ 1404 2137
+ 394 2143
= 2144 1333
= 2143 1
+ 987 2131
+ 394 2147
+ 1404 2136
+ 1303 2149
= 2150 1486
+ 1404 899
+ 897 1406
= 2152 2153
* 79 273
+ 2155 8
+ 2155 1
+ 5 2157
= 2156 2158
all 2159
spec 34 987 248
spec 2160 386 2161
spec 2154 2083 2162
refl 2148
law 2164
subst 2151 2147 2085 2163 2165
+ 1404 1486
+ 1303 1406
= 2167 2168
spec 2160 394 2161
spec 2169 2131 2170
subst 2146 2148 2086 2166 2171
refl 2142
law 2173
subst 2145 2141 2086 2172 2174
+ 1404 1333
+ 394 1406
= 2176 2177
spec 2160 382 2161
spec 2178 2132 2179
subst 2140 2142 2122 2175 2180
+ 1004 2101
+ 987 2182
+ 2103 2110
+ 1404 2184
= 2185 1406
= 2184 1
+ 1004 2100
+ 382 2188
+ 2103 2109
+ 394 2190
= 2191 1333
= 2190 1
+ 1004 2099
+ 394 2194
+ 2103 2108
+ 1303 2196
= 2197 1486
+ 2103 899
+ 2103 1
+ 897 2200
= 2199 2201
* 76 249
+ 2203 8
+ 2203 1
+ 5 2205
= 2204 2206
all 2207
spec 34 1004 248
spec 2208 386 2209
spec 2202 897 2210
refl 2195
law 2212
subst 2198 2194 2131 2211 2213
+ 2103 1486
+ 1303 2200
= 2215 2216
spec 2208 394 2209
spec 2217 2099 2218
subst 2193 2195 2132 2214 2219
refl 2189
law 2221
subst 2192 2188 2132 2220 2222
+ 2103 1333
+ 394 2200
= 2224 2225
spec 2208 382 2209
spec 2226 2100 2227
subst 2187 2189 2133 2223 2228
refl 2183
law 2230
subst 2186 2182 2133 2229 2231
+ 2104 1
+ 1404 2200
= 2233 2234
+ 2155 5
+ 2236 1
= 2237 2156
all 2238
spec 23 987 248
spec 2239 1004 2240
spec 2235 2101 2241
subst 2130 2183 2134 2232 2242
subst 2130 2134 2122 2181 2243
refl 2126
law 2245
subst 2129 2125 2122 2244 2246
+ 2105 1
+ 987 2233
= 2248 2249
+ 1404 5
+ 2251 1
= 2252 1405
all 2253
spec 23 391 248
spec 2254 2096 2255
spec 2250 2101 2256
subst 2121 2126 2123 2247 2257
subst 2121 2123 2113 2124 2258
refl 2117
law 2260
subst 2120 2116 2113 2259 2261
+ 2106 1
+ 402 2248
= 2263 2264
spec 1455 2097 1456
spec 2265 2101 2266
subst 2112 2117 2114 2262 2267
subst 2112 2114 2089 2115 2268
+ 2098 138
+ 2106 2092
= 2271 2263
= 2092 1
+ 2099 1475
+ 2108 1477
= 2275 1
+ 394 897
+ 382 2277
+ 386 2278
+ 1303 2107
+ 394 2280
+ 897 2281
= 2282 1
+ 386 2277
+ 382 2284
+ 897 2280
+ 394 2286
= 2287 1333
+ 897 1486
+ 1303 899
= 2289 2290
+ 2107 8
+ 2107 1
+ 5 2293
= 2292 2294
all 2295
spec 34 386 248
spec 2296 394 2297
spec 2291 897 2298
refl 2285
law 2300
subst 2288 2284 2100 2299 2301
+ 897 1333
+ 394 899
= 2303 2304
spec 2296 382 2297
spec 2305 2277 2306
subst 2283 2285 2101 2302 2307
+ 897 1475
+ 386 2309
+ 2107 1477
+ 897 2311
= 2312 899
= 2311 1
+ 897 394
+ 382 2315
+ 2107 1303
+ 394 2317
= 2318 1333
+ 1 2107
= 2293 2320
spec 15 897 248
spec 2321 394 2322
refl 2316
law 2324
subst 2319 2315 2277 2323 2325
+ 2107 1333
+ 394 2293
= 2327 2328
* 76 273
+ 2330 8
+ 2330 1
+ 5 2332
= 2331 2333
all 2334
spec 34 897 248
spec 2335 382 2336
spec 2329 394 2337
subst 2314 2316 2278 2326 2338
refl 2310
law 2340
subst 2313 2309 2278 2339 2341
+ 2108 1
+ 897 2293
= 2343 2344
+ 2107 5
+ 2346 1
= 2347 2292
all 2348
spec 23 386 248
spec 2349 897 2350
spec 2345 1475 2351
subst 2276 2310 2279 2342 2352
subst 2276 2279 2101 2308 2353
+ 2099 137
+ 2108 1288
= 2356 2343
refl 2355
law 2358
subst 2357 137 1475 1566 2359
+ 1 1288
= 2092 2361
= 251 1
+ 897 386
spec 2321 386 2322
+ 897 80
+ 2107 78
= 2367 2293
spec 1551 17 1552
refl 2366
law 2370
subst 2368 80 386 2369 2371
+ 1 78
= 251 2373
spec 1559 77 1560
refl 81
law 2376
subst 2374 78 897 2375 2377
subst 2363 2366 2364 2372 2378
subst 2363 2364 2099 2365 2379
refl 138
law 2381
subst 2362 81 2099 2380 2382
subst 2273 2355 2274 2360 2383
subst 2273 2274 2101 2354 2384
refl 2270
law 2386
subst 2272 138 2101 2385 2387
+ 1 2092
= 2093 2389
= 2091 1
+ 391 1004
+ 390 987
+ 2392 2393
+ 987 2103
+ 402 1404
+ 2395 2396
= 2397 1
+ 390 2096
+ 391 2399
+ 987 1335
= 2401 1919
spec 1409 390 1410
spec 2402 2096 2403
+ 1004 2393
+ 391 2405
+ 2103 2396
+ 987 2407
= 2408 989
= 2407 1
+ 1004 987
+ 390 2411
+ 2103 1404
+ 402 2413
= 2414 1335
+ 1 2103
= 2200 2416
spec 15 1004 248
spec 2417 987 2418
refl 2412
law 2420
subst 2415 2411 2096 2419 2421
+ 2103 1335
+ 402 2200
= 2423 2424
spec 2208 390 2209
spec 2425 987 2426
subst 2410 2412 2399 2422 2427
refl 2406
law 2429
subst 2409 2405 2399 2428 2430
+ 2395 1
+ 987 2200
= 2432 2433
spec 2254 1004 2255
spec 2434 2393 2435
subst 2398 2406 2400 2431 2436
subst 2398 2400 2098 2404 2437
+ 2392 133
+ 2395 2090
= 2440 2432
= 2090 1
* 76 736
* 249 735
= 2444 1
+ 128 84
+ 305 254
= 2447 1
+ 390 84
+ 402 254
= 2450 1335
spec 1559 17 1560
refl 2449
law 2453
subst 2451 84 987 2452 2454
+ 1 254
= 2447 2456
refl 2446
law 2458
subst 2457 128 390 1652 2459
subst 2448 2449 2393 2455 2460
* 249 8
+ 305 308
= 2462 2463
* 273 8
+ 444 437
= 2465 2466
all 2467
spec 62 76 248
spec 2468 1 2469
spec 2464 17 2470
subst 2445 2446 2393 2461 2471
= 2090 308
refl 133
law 2474
subst 2473 25 736 800 2475
subst 2442 2443 2393 2472 2476
refl 2439
law 2478
subst 2441 133 2393 2477 2479
+ 1 2090
= 2091 2481
= 424 1
* 79 735
* 76 738
= 2485 1
+ 127 83
+ 84 253
= 2488 1
+ 391 83
+ 987 253
= 2491 989
spec 1551 77 1552
refl 2490
law 2494
subst 2492 83 1004 2493 2495
+ 1 253
= 2488 2497
refl 2487
law 2499
subst 2498 127 391 1698 2500
subst 2489 2490 2392 2496 2501
+ 84 128
= 133 2503
all 2464
spec 62 79 248
spec 2505 5 2506
spec 2504 77 2507
subst 2486 2487 2392 2502 2508
= 424 128
refl 132
law 2511
subst 2510 123 735 806 2512
subst 2483 2484 2392 2509 2513
refl 134
law 2515
subst 2482 132 2392 2514 2516
subst 2391 2439 2394 2480 2517
subst 2391 2394 2098 2438 2518
refl 139
law 2520
subst 2390 134 2098 2519 2521
subst 2095 2270 2102 2388 2522
subst 2095 2102 2089 2269 2523
subst 2094 139 2089 2524 2521
+ 2101 2098
+ 2110 2106
= 2527 1
+ 2100 2098
+ 382 2529
+ 2109 2106
+ 394 2531
= 2532 1333
= 2531 1
+ 391 2085
+ 390 2535
+ 394 2536
+ 1404 2135
+ 897 2538
+ 987 2539
+ 402 2540
+ 1303 2541
= 2542 1
+ 394 2535
+ 390 2544
+ 1303 2540
+ 402 2546
= 2547 1335
+ 1303 989
+ 987 1486
= 2549 2550
spec 1519 391 1520
spec 2551 2085 2552
refl 2545
law 2554
subst 2548 2544 2087 2553 2555
spec 1837 2535 1838
subst 2543 2545 2088 2556 2557
+ 2099 2098
+ 394 2559
+ 2108 2106
+ 1303 2561
= 2562 1486
= 2561 1
+ 391 2084
+ 390 2565
+ 386 2566
+ 987 2538
+ 402 2568
+ 897 2569
= 2570 1
+ 386 2565
+ 390 2572
+ 897 2568
+ 402 2574
= 2575 1335
+ 897 989
+ 987 899
= 2577 2578
spec 2296 391 2297
spec 2579 2084 2580
refl 2573
law 2582
subst 2576 2572 2535 2581 2583
+ 897 1335
+ 402 899
= 2585 2586
spec 2296 390 2297
spec 2587 2565 2588
subst 2571 2573 2536 2584 2589
+ 897 2098
+ 386 2591
+ 2107 2106
+ 897 2593
= 2594 899
= 2593 1
+ 897 2097
+ 390 2597
+ 2107 2105
+ 402 2599
= 2600 1335
= 2599 1
+ 897 2096
+ 391 2603
+ 2107 2104
+ 987 2605
= 2606 989
= 2605 1
+ 897 1004
+ 987 2609
+ 2107 2103
+ 1404 2611
= 2612 1406
spec 2321 1004 2322
refl 2610
law 2615
subst 2613 2609 2083 2614 2616
+ 2107 1406
+ 1404 2293
= 2618 2619
spec 2335 987 2336
spec 2620 1004 2621
subst 2608 2610 2084 2617 2622
refl 2604
law 2624
subst 2607 2603 2084 2623 2625
+ 2107 989
+ 987 2293
= 2627 2628
spec 2335 391 2336
spec 2629 2096 2630
subst 2602 2604 2565 2626 2631
refl 2598
law 2633
subst 2601 2597 2565 2632 2634
+ 2107 1335
+ 402 2293
= 2636 2637
spec 2335 390 2336
spec 2638 2097 2639
subst 2596 2598 2566 2635 2640
refl 2592
law 2642
subst 2595 2591 2566 2641 2643
spec 2345 2098 2351
subst 2564 2592 2567 2644 2645
subst 2564 2567 2536 2590 2646
refl 2560
law 2648
subst 2563 2559 2536 2647 2649
+ 2109 1
+ 1303 2343
= 2651 2652
+ 1514 5
+ 2654 1
= 2655 1515
all 2656
spec 23 394 248
spec 2657 2099 2658
spec 2653 2098 2659
subst 2534 2560 2537 2650 2660
subst 2534 2537 2088 2558 2661
refl 2530
law 2663
subst 2533 2529 2088 2662 2664
+ 2110 1
+ 394 2651
= 2666 2667
spec 1533 2100 1534
spec 2668 2098 2669
subst 2528 2530 2089 2665 2670
+ 2101 130
+ 2110 2080
= 2673 2666
= 2080 1
+ 2096 392
+ 2104 1585
= 2677 1
+ 390 2392
+ 987 2679
+ 402 2395
+ 1404 2681
= 2682 1
+ 987 2392
+ 390 2684
+ 1404 2395
+ 402 2686
= 2687 1335
+ 1404 989
+ 987 1406
= 2689 2690
spec 2160 391 2161
spec 2691 1004 2692
refl 2685
law 2694
subst 2688 2684 2097 2693 2695
+ 1404 1335
+ 402 1406
= 2697 2698
spec 2160 390 2161
spec 2699 2392 2700
subst 2683 2685 2098 2696 2701
+ 1004 392
+ 987 2703
+ 2103 1585
+ 1404 2705
= 2706 1406
= 2705 1
+ 1004 391
+ 390 2709
+ 2103 987
+ 402 2711
= 2712 1335
spec 2417 391 2418
refl 2710
law 2715
subst 2713 2709 2392 2714 2716
spec 2425 391 2426
subst 2708 2710 2679 2717 2718
refl 2704
law 2720
subst 2707 2703 2679 2719 2721
spec 2235 392 2241
subst 2678 2704 2680 2722 2723
subst 2678 2680 2098 2702 2724
+ 2096 129
+ 2104 1276
= 2727 2233
refl 2726
law 2729
subst 2728 129 392 1944 2730
+ 1 1276
= 2080 2732
= 255 1
+ 1004 84
+ 2103 254
= 2736 2200
refl 2735
law 2738
subst 2737 84 987 2452 2739
= 255 2456
refl 85
law 2742
subst 2741 83 1004 2493 2743
subst 2734 2735 2411 2740 2744
subst 2734 2411 2096 2419 2745
refl 130
law 2747
subst 2733 85 2096 2746 2748
subst 2675 2726 2676 2731 2749
subst 2675 2676 2098 2725 2750
refl 2672
law 2752
subst 2674 130 2098 2751 2753
+ 1 2080
= 2081 2755
= 2079 1
+ 382 386
+ 2277 2758
+ 2280 2277
= 2760 1
+ 382 2099
+ 394 2762
+ 1303 1333
= 2764 1528
spec 1519 382 1520
spec 2765 2099 2766
+ 897 2758
+ 394 2768
+ 2107 2277
+ 1303 2770
= 2771 1486
= 2770 1
+ 382 2364
+ 2107 897
+ 394 2775
= 2776 1333
refl 2774
law 2778
subst 2777 2364 2099 2365 2779
spec 2329 386 2337
subst 2773 2774 2762 2780 2781
refl 2769
law 2783
subst 2772 2768 2762 2782 2784
+ 2280 1
+ 1303 2293
= 2786 2787
spec 2657 897 2658
spec 2788 2758 2789
subst 2761 2769 2763 2785 2790
subst 2761 2763 2101 2767 2791
+ 2277 125
+ 2280 124
= 2794 2786
= 124 1
* 79 736
* 76 735
= 2798 1
+ 136 80
+ 135 78
= 2801 1
+ 382 80
+ 394 78
= 2804 1333
refl 2803
law 2806
subst 2805 80 386 2369 2807
= 2801 2373
refl 2800
law 2810
subst 2809 136 382 1553 2811
subst 2802 2803 2758 2808 2812
* 76 8
+ 135 128
= 2814 2815
spec 2505 1 2506
spec 2816 17 2817
subst 2799 2800 2758 2813 2818
= 124 128
refl 125
law 2821
subst 2820 25 736 800 2822
subst 2796 2797 2758 2819 2823
refl 2793
law 2825
subst 2795 125 2758 2824 2826
+ 1 124
= 2079 2828
= 417 1
* 249 738
= 2831 1
+ 427 250
= 2833 1
+ 1303 250
= 2835 1486
refl 2804
law 2837
subst 2836 78 897 2375 2838
+ 1 250
= 2833 2840
refl 2801
law 2842
subst 2841 135 394 1561 2843
subst 2834 2804 2277 2839 2844
* 249 25
+ 427 308
= 2846 2847
spec 2468 5 2469
spec 2848 77 2849
subst 2832 2801 2277 2845 2850
= 417 308
refl 124
law 2853
subst 2852 123 735 806 2854
subst 2830 2798 2277 2851 2855
refl 126
law 2857
subst 2829 124 2277 2856 2858
subst 2757 2793 2759 2827 2859
subst 2757 2759 2101 2792 2860
refl 131
law 2862
subst 2756 126 2101 2861 2863
subst 2082 2672 2526 2754 2864
subst 2082 2526 2089 2671 2865
subst 2082 2089 139 2525 2866
gen 2867
gen 2868
gen 2869
gen 2870
gen 2871
gen 2872
mp 146 2078 2873
intro 2874
+ 858 870
= 2876 1
+ 386 114
+ 857 2878
= 1 2879
= 2879 1
+ 112 116
+ 870 2878
= 2883 1016
refl 2882
law 2885
subst 2884 116 867 957 2886
+ 1 2878
= 2879 2888
refl 117
law 2890
subst 2889 92 112 950 2891
subst 2881 2882 979 2887 2892
subst 2881 979 863 1027 2893
subst 2880 117 863 2894 2891
+ 1 870
= 2876 2896
refl 113
law 2898
subst 2897 89 867 972 2899
subst 2877 868 863 921 2900
subst 2877 863 117 2895 2901
gen 2902
gen 2903
gen 2904
gen 2905
mp 122 2875 2906
intro 2907
* 255 5
+ 252 2909
* 76 858
* 249 857
+ 2911 2912
+ 2910 2913
= 2914 1
* 1 386
* 1 987
* 1 1004
* 1 897
* 5 386
* 5 987
* 5 1004
* 5 897
+ 2922 2923
+ 2921 2924
+ 2920 2925
+ 2919 2926
+ 2918 2927
+ 2917 2928
+ 2916 2929
* 251 5
+ 265 2931
* 249 858
* 76 857
+ 2933 2934
+ 2932 2935
= 1 2936
= 2936 1
+ 2921 2922
+ 2919 2939
+ 2916 2940
+ 2920 2923
+ 2918 2942
+ 2917 2943
+ 2941 2944
* 5 2107
* 17 1404
* 17 2103
+ 2947 2948
+ 2946 2949
+ 2923 2950
* 5 1404
* 5 2103
* 17 897
* 17 2107
+ 2954 2955
+ 2953 2956
+ 2952 2957
+ 2951 2958
= 2959 1
+ 2940 2944
+ 2916 2961
+ 2950 2958
+ 2923 2963
+ 2923 1
= 2964 2965
= 2963 1
+ 2918 2926
+ 2917 2968
+ 2919 2969
+ 2948 2955
+ 2947 2971
+ 2954 2972
+ 2953 2973
+ 2952 2974
+ 2946 2975
= 2976 1
+ 2919 2968
+ 2917 2978
+ 2946 2974
+ 2952 2980
+ 2952 1
= 2981 2982
+ 2953 1
+ 2946 2984
+ 2946 1
+ 2953 2986
= 2985 2987
* 17 2330
+ 2989 8
+ 2989 1
+ 5 2991
= 2990 2992
all 2993
spec 34 2919 248
spec 2994 2918 2995
spec 2988 2926 2996
refl 2979
law 2998
subst 2983 2978 2928 2997 2999
+ 2946 2982
+ 2952 2986
= 3001 3002
spec 2994 2917 2995
spec 3003 2968 3004
subst 2977 2979 2929 3000 3005
+ 2939 2944
+ 2919 3007
+ 2949 2958
+ 2946 3009
= 3010 2986
= 3009 1
+ 2920 2924
+ 2918 3013
+ 2917 3014
+ 2921 3015
+ 2954 2971
+ 2953 3017
+ 2952 3018
+ 2947 3019
= 3020 1
+ 2921 3014
+ 2917 3022
+ 2947 3018
+ 2952 3024
= 3025 2982
= 3024 1
+ 2921 3013
+ 2918 3028
+ 2947 3017
+ 2953 3030
= 3031 2984
+ 2954 1
+ 2947 3033
+ 2947 1
+ 2954 3035
= 3034 3036
* 77 2155
+ 3038 8
+ 3038 1
+ 5 3040
= 3039 3041
all 3042
spec 34 2921 248
spec 3043 2920 3044
spec 3037 2924 3045
refl 3029
law 3047
subst 3032 3028 2926 3046 3048
+ 2947 2984
+ 2953 3035
= 3050 3051
spec 3043 2918 3044
spec 3052 3013 3053
subst 3027 3029 2968 3049 3054
refl 3023
law 3056
subst 3026 3022 2968 3055 3057
+ 2947 2982
+ 2952 3035
= 3059 3060
spec 3043 2917 3044
spec 3061 3014 3062
subst 3021 3023 2969 3058 3063
+ 2922 2944
+ 2921 3065
+ 2948 2958
+ 2947 3067
= 3068 3035
= 3067 1
+ 2922 2943
+ 2917 3071
+ 2948 2957
+ 2952 3073
= 3074 2982
= 3073 1
+ 2922 2942
+ 2918 3077
+ 2948 2956
+ 2953 3079
= 3080 2984
+ 2948 3033
+ 2948 1
+ 2954 3083
= 3082 3084
* 77 2203
+ 3086 8
+ 3086 1
+ 5 3088
= 3087 3089
all 3090
spec 34 2922 248
spec 3091 2920 3092
spec 3085 2923 3093
refl 3078
law 3095
subst 3081 3077 3013 3094 3096
+ 2948 2984
+ 2953 3083
= 3098 3099
spec 3091 2918 3092
spec 3100 2942 3101
subst 3076 3078 3014 3097 3102
refl 3072
law 3104
subst 3075 3071 3014 3103 3105
+ 2948 2982
+ 2952 3083
= 3107 3108
spec 3091 2917 3092
spec 3109 2943 3110
subst 3070 3072 3015 3106 3111
refl 3066
law 3113
subst 3069 3065 3015 3112 3114
+ 2949 1
+ 2947 3083
= 3116 3117
+ 3038 5
+ 3119 1
= 3120 3039
all 3121
spec 23 2921 248
spec 3122 2922 3123
spec 3118 2944 3124
subst 3012 3066 3016 3115 3125
subst 3012 3016 2969 3064 3126
refl 3008
law 3128
subst 3011 3007 2969 3127 3129
+ 2950 1
+ 2946 3116
= 3131 3132
+ 2989 5
+ 3134 1
= 3135 2990
all 3136
spec 23 2919 248
spec 3137 2939 3138
spec 3133 2944 3139
subst 2967 3008 2970 3130 3140
subst 2967 2970 2929 3006 3141
refl 2962
law 3143
subst 2966 2961 2929 3142 3144
+ 2951 1
+ 2923 3131
= 3146 3147
+ 2955 5
+ 3149 1
+ 2955 8
= 3150 3151
all 3152
spec 23 2916 248
spec 3153 2940 3154
spec 3148 2944 3155
subst 2960 2962 2930 3145 3156
+ 2941 101
+ 2951 2935
= 3159 3146
= 2935 1
+ 2917 2923
+ 2918 2920
+ 3162 3163
+ 2952 2955
+ 2953 2954
+ 3165 3166
= 3167 1
+ 2923 3163
+ 2917 3169
+ 2955 3166
+ 2952 3171
= 3172 2982
= 3171 1
+ 2923 2920
+ 2918 3175
+ 2955 2954
+ 2953 3177
= 3178 2984
+ 2955 1
+ 1 2955
= 3180 3181
spec 15 2923 248
spec 3182 2920 3183
refl 3176
law 3185
subst 3179 3175 2942 3184 3186
+ 2955 2984
+ 2953 3180
= 3188 3189
* 77 2330
+ 3191 8
+ 3191 1
+ 5 3193
= 3192 3194
all 3195
spec 34 2923 248
spec 3196 2918 3197
spec 3190 2920 3198
subst 3174 3176 2943 3187 3199
refl 3170
law 3201
subst 3173 3169 2943 3200 3202
+ 3165 1
+ 2952 3180
= 3204 3205
* 17 2155
+ 3207 5
+ 3208 1
+ 3207 8
= 3209 3210
all 3211
spec 23 2917 248
spec 3212 2923 3213
spec 3206 3163 3214
subst 3168 3170 2944 3203 3215
+ 3162 100
+ 3165 2934
= 3218 3204
= 2934 1
* 79 112
* 76 870
= 3222 1
* 79 110
* 79 111
+ 3224 3225
* 76 391
* 76 383
+ 3227 3228
= 3229 1
+ 2918 3225
+ 2953 3228
= 3232 2984
= 3228 1
* 5 80
* 17 78
= 3236 58
refl 3235
law 3238
subst 3237 80 386 2369 3239
* 391 17
* 987 1
* 17 128
= 3242 3243
* 88 1
* 77 47
= 3245 3246
all 3247
spec 74 5 248
spec 3248 79 3249
spec 3244 17 3250
* 127 17
* 84 77
= 3253 110
refl 3252
law 3255
subst 3254 127 391 1698 3256
= 1 3253
* 84 1
* 76 58
= 3259 3260
* 305 1
* 249 47
= 3262 3263
all 3264
spec 74 79 248
spec 3265 5 3266
spec 3261 17 3267
subst 3258 3252 3225 3268 3256
subst 3234 3252 3241 3257 3269
subst 3234 3241 3235 3251 3270
subst 3234 3235 2920 3240 3271
refl 3231
law 3273
subst 3233 3225 2920 3272 3274
+ 1 3228
= 3229 3276
= 3227 1
* 1 83
* 5 253
= 3280 47
refl 3279
law 3282
subst 3281 83 1004 2493 3283
* 382 77
* 394 1
* 5 128
= 3286 3287
spec 74 1 248
spec 73 79 3289
spec 3288 77 3290
* 136 77
* 135 79
= 3293 382
refl 3292
law 3295
subst 3294 136 382 1553 3296
= 1 3293
* 135 1
* 76 47
= 3299 3300
spec 3265 1 3266
spec 3301 77 3302
subst 3298 3292 3224 3303 3296
subst 3278 3292 3285 3297 3304
subst 3278 3285 3279 3291 3305
subst 3278 3279 2918 3284 3306
refl 3226
law 3308
subst 3277 3224 2918 3307 3309
subst 3230 3231 3163 3275 3310
* 76 884
+ 3227 128
= 3312 3313
spec 2505 110 2506
spec 3314 111 3315
subst 3223 3226 3163 3311 3316
= 2934 128
refl 100
law 3319
subst 3318 92 112 950 3320
subst 3220 3221 3163 3317 3321
refl 3217
law 3323
subst 3219 100 3163 3322 3324
+ 1 2934
= 2935 3326
= 2933 1
* 76 867
* 249 869
= 3330 1
* 76 115
* 76 114
+ 3332 3333
* 249 114
* 249 386
+ 3335 3336
= 3337 1
+ 2917 3333
+ 2952 3336
= 3340 2982
= 3336 1
* 5 78
* 17 250
= 3344 58
refl 3343
law 3346
subst 3345 78 897 2375 3347
* 394 77
* 1303 1
* 17 308
= 3350 3351
spec 3248 76 3249
spec 3352 77 3353
* 135 77
* 427 79
= 3356 382
refl 3355
law 3358
subst 3357 135 394 1561 3359
= 1 3356
* 427 1
* 249 58
= 3362 3363
* 444 1
* 273 47
= 3365 3366
all 3367
spec 74 76 248
spec 3368 5 3369
spec 3364 77 3370
subst 3361 3355 3333 3371 3359
subst 3342 3355 3349 3360 3372
subst 3342 3349 3343 3354 3373
subst 3342 3343 2923 3348 3374
refl 3339
law 3376
subst 3341 3333 2923 3375 3377
+ 1 3336
= 3337 3379
= 3335 1
* 1 84
* 5 254
= 3383 47
refl 3382
law 3385
subst 3384 84 987 2452 3386
* 390 17
* 402 1
* 5 308
= 3389 3390
spec 73 76 3289
spec 3391 17 3392
* 128 17
* 305 77
= 3395 110
refl 3394
law 3397
subst 3396 128 390 1652 3398
= 1 3395
spec 3368 1 3369
spec 3264 17 3401
subst 3400 3394 3332 3402 3398
subst 3381 3394 3388 3399 3403
subst 3381 3388 3382 3393 3404
subst 3381 3382 2917 3387 3405
refl 3334
law 3407
subst 3380 3332 2917 3406 3408
subst 3338 3339 3162 3378 3409
* 249 877
+ 3335 308
= 3411 3412
spec 2468 115 2469
spec 3413 114 3414
subst 3331 3334 3162 3410 3415
= 2933 308
refl 99
law 3418
subst 3417 89 867 972 3419
subst 3328 3329 3162 3416 3420
refl 101
law 3422
subst 3327 99 3162 3421 3423
subst 3161 3217 3164 3325 3424
subst 3161 3164 2944 3216 3425
refl 3158
law 3427
subst 3160 101 2944 3426 3428
+ 1 2935
= 2936 3430
= 2932 1
+ 2916 2919
+ 2939 3433
+ 2923 2946
+ 2949 3435
= 3436 1
+ 2919 2922
+ 2916 3438
+ 2921 3439
+ 2946 2948
+ 2923 3441
+ 2947 3442
= 3443 1
+ 2921 3438
+ 2916 3445
+ 2947 3441
+ 2923 3447
= 3448 2965
+ 2947 2986
+ 2946 3035
= 3450 3451
spec 3043 2919 3044
spec 3452 2922 3453
refl 3446
law 3455
subst 3449 3445 2940 3454 3456
+ 2947 2965
+ 2923 3035
= 3458 3459
spec 3043 2916 3044
spec 3460 3438 3461
subst 3444 3446 2941 3457 3462
+ 2922 3433
+ 2921 3464
+ 2948 3435
+ 2947 3466
= 3467 3035
= 3466 1
+ 2922 2919
+ 2916 3470
+ 2948 2946
+ 2923 3472
= 3473 2965
+ 1 2948
= 3083 3475
spec 15 2922 248
spec 3476 2919 3477
refl 3471
law 3479
subst 3474 3470 3438 3478 3480
+ 2948 2965
+ 2923 3083
= 3482 3483
spec 3091 2916 3092
spec 3484 2919 3485
subst 3469 3471 3439 3481 3486
refl 3465
law 3488
subst 3468 3464 3439 3487 3489
spec 3118 3433 3124
subst 3437 3465 3440 3490 3491
subst 3437 3440 2941 3463 3492
+ 2939 97
+ 2949 2931
= 3495 3116
= 2931 1
* 2099 1
* 2108 5
= 3499 1
* 386 1
* 897 1
+ 3501 3502
* 897 5
* 2107 5
+ 3504 3505
= 3506 1
+ 2916 3502
+ 2923 3505
= 3509 2965
= 3505 1
* 77 390
* 79 402
= 3513 1
* 110 76
* 391 1
* 5 136
= 3516 3517
spec 73 77 3289
spec 3518 76 3519
* 91 76
* 127 249
= 3522 399
refl 3521
law 3524
subst 3523 91 110 937 3525
= 1 3522
* 127 1
* 79 47
= 3528 3529
all 3301
spec 74 77 248
spec 3531 1 3532
spec 3530 76 3533
subst 3527 3521 3512 3534 3525
subst 3514 3521 3515 3526 3535
subst 3514 3515 2919 3520 3536
* 77 128
* 79 305
= 3539 136
refl 3538
law 3541
subst 3540 128 390 1652 3542
* 2107 1
* 79 308
= 3544 3545
spec 3531 76 3532
spec 3546 1 3547
subst 3511 3538 3512 3543 3548
subst 3511 3512 2919 3537 3549
refl 3508
law 3551
subst 3510 3502 2919 3550 3552
+ 1 3505
= 3506 3554
= 3504 1
* 17 382
* 77 394
= 3558 1
* 115 79
* 114 1
* 5 91
= 3561 3562
spec 73 17 3289
spec 3563 79 3564
* 58 79
* 88 76
= 3567 390
refl 3566
law 3569
subst 3568 58 115 961 3570
= 1 3567
all 3530
spec 74 17 248
spec 3573 1 3574
spec 3247 79 3575
subst 3572 3566 3557 3576 3570
subst 3559 3566 3560 3571 3577
subst 3559 3560 2916 3565 3578
* 17 136
* 77 135
= 3581 91
refl 3580
law 3583
subst 3582 136 382 1553 3584
= 3502 3538
spec 3573 79 3574
spec 3586 1 3587
subst 3556 3580 3557 3585 3588
subst 3556 3557 2916 3579 3589
refl 3503
law 3591
subst 3555 3501 2916 3590 3592
subst 3507 3508 3433 3553 3593
* 2108 1
+ 3502 3544
= 3595 3596
* 2346 1
+ 3544 47
= 3598 3599
all 3600
spec 68 386 248
spec 3601 897 3602
spec 3597 1 3603
subst 3500 3503 3433 3594 3604
= 2931 52
refl 97
law 3607
subst 3606 81 2099 2380 3608
subst 3497 3498 3433 3605 3609
refl 3494
law 3611
subst 3496 97 3433 3610 3612
+ 1 2931
= 2932 3614
= 265 1
* 2096 5
* 2104 17
= 3618 1
* 987 5
* 1004 5
+ 3620 3621
* 1404 17
* 2103 17
+ 3623 3624
= 3625 1
+ 2921 3621
+ 2947 3624
= 3628 3035
= 3624 1
* 77 391
* 79 987
= 3632 1
* 114 79
= 3501 3580
spec 3248 77 3249
spec 3635 79 3636
* 88 79
* 80 76
= 3639 390
refl 3638
law 3641
subst 3640 88 114 967 3642
= 1 3639
* 80 1
* 79 58
= 3645 3646
spec 3531 5 3532
spec 3647 79 3648
subst 3644 3638 3631 3649 3642
subst 3633 3638 3634 3643 3650
subst 3633 3634 2922 3637 3651
* 77 127
* 79 84
= 3654 136
refl 3653
law 3656
subst 3655 127 391 1698 3657
* 2103 1
* 79 128
= 3659 3660
spec 3531 79 3532
spec 3661 5 3662
subst 3630 3653 3631 3658 3663
subst 3630 3631 2922 3652 3664
refl 3627
law 3666
subst 3629 3621 2922 3665 3667
+ 1 3624
= 3625 3669
= 3623 1
* 17 394
* 77 1303
= 3673 1
* 111 76
* 383 1
* 17 91
= 3676 3677
spec 3248 17 3249
spec 3678 76 3679
* 57 76
* 260 249
= 3682 399
refl 3681
law 3684
subst 3683 57 111 945 3685
= 1 3682
* 260 1
* 77 58
= 3688 3689
spec 3573 5 3574
spec 3690 76 3691
subst 3687 3681 3672 3692 3685
subst 3674 3681 3675 3686 3693
subst 3674 3675 2921 3680 3694
* 17 135
* 77 427
= 3697 91
refl 3696
law 3699
subst 3698 135 394 1561 3700
* 1404 1
* 77 308
= 3702 3703
spec 3573 76 3574
spec 3704 5 3705
subst 3671 3696 3672 3701 3706
subst 3671 3672 2921 3695 3707
refl 3622
law 3709
subst 3670 3620 2921 3708 3710
subst 3626 3627 2939 3668 3711
* 2104 1
+ 3702 3659
= 3713 3714
* 2236 1
* 2155 1
+ 3717 47
= 3716 3718
all 3719
spec 68 987 248
spec 3720 1004 3721
spec 3715 5 3722
subst 3619 3622 2939 3712 3723
= 265 115
refl 96
law 3726
subst 3725 85 2096 2746 3727
subst 3616 3617 2939 3724 3728
refl 98
law 3730
subst 3615 96 2939 3729 3731
subst 3432 3494 3434 3613 3732
subst 3432 3434 2941 3493 3733
refl 102
law 3735
subst 3431 98 2941 3734 3736
subst 2938 3158 2945 3429 3737
subst 2938 2945 2930 3157 3738
subst 2937 102 2930 3739 3736
+ 2944 2941
+ 2958 2951
= 3742 1
+ 2916 2928
+ 2917 3744
+ 2952 2965
+ 2923 2982
= 3746 3747
+ 3207 1
+ 5 3749
= 3210 3750
all 3751
spec 34 2917 248
spec 3752 2916 3753
spec 3748 2928 3754
+ 2943 2941
+ 2917 3756
+ 2957 2951
+ 2952 3758
= 3759 2982
= 3758 1
+ 2916 2927
+ 2918 3762
+ 2953 2965
+ 2923 2984
= 3764 3765
* 17 2203
+ 3767 8
+ 3767 1
+ 5 3769
= 3768 3770
all 3771
spec 34 2918 248
spec 3772 2916 3773
spec 3766 2927 3774
+ 2942 2941
+ 2918 3776
+ 2956 2951
+ 2953 3778
= 3779 2984
= 3778 1
+ 2919 2925
+ 2916 3782
+ 2920 3783
+ 2946 2972
+ 2923 3785
+ 2954 3786
= 3787 1
+ 2920 3782
+ 2916 3789
+ 2954 3785
+ 2923 3791
= 3792 2965
+ 2954 2986
+ 2946 3033
= 3794 3795
* 77 2107
+ 3797 8
+ 3797 1
+ 5 3799
= 3798 3800
all 3801
spec 34 2920 248
spec 3802 2919 3803
spec 3796 2925 3804
refl 3790
law 3806
subst 3793 3789 2927 3805 3807
+ 2954 2965
+ 2923 3033
= 3809 3810
spec 3802 2916 3803
spec 3811 3782 3812
subst 3788 3790 3762 3808 3813
+ 2923 2941
+ 2920 3815
+ 2955 2951
+ 2954 3817
= 3818 3033
= 3817 1
+ 2923 2940
+ 2916 3821
+ 2955 2950
+ 2923 3823
= 3824 2965
= 3823 1
+ 2923 2939
+ 2919 3827
+ 2955 2949
+ 2946 3829
= 3830 2986
= 3829 1
+ 2923 2922
+ 2921 3833
+ 2955 2948
+ 2947 3835
= 3836 3035
spec 3182 2922 3183
refl 3834
law 3839
subst 3837 3833 2924 3838 3840
+ 2955 3035
+ 2947 3180
= 3842 3843
spec 3196 2921 3197
spec 3844 2922 3845
subst 3832 3834 2925 3841 3846
refl 3828
law 3848
subst 3831 3827 2925 3847 3849
+ 2955 2986
+ 2946 3180
= 3851 3852
spec 3196 2919 3197
spec 3853 2939 3854
subst 3826 3828 3782 3850 3855
refl 3822
law 3857
subst 3825 3821 3782 3856 3858
+ 2955 2965
+ 2923 3180
= 3860 3861
spec 3196 2916 3197
spec 3862 2940 3863
subst 3820 3822 3783 3859 3864
refl 3816
law 3866
subst 3819 3815 3783 3865 3867
+ 2956 1
+ 2954 3180
= 3869 3870
+ 3797 5
+ 3872 1
= 3873 3798
all 3874
spec 23 2920 248
spec 3875 2923 3876
spec 3871 2941 3877
subst 3781 3816 3784 3868 3878
subst 3781 3784 3762 3814 3879
refl 3777
law 3881
subst 3780 3776 3762 3880 3882
+ 2957 1
+ 2953 3869
= 3884 3885
+ 3767 5
+ 3887 1
= 3888 3768
all 3889
spec 23 2918 248
spec 3890 2942 3891
spec 3886 2941 3892
subst 3761 3777 3763 3883 3893
subst 3761 3763 3744 3775 3894
refl 3757
law 3896
subst 3760 3756 3744 3895 3897
+ 2958 1
+ 2952 3884
= 3899 3900
spec 3212 2943 3213
spec 3901 2941 3902
subst 3743 3757 3745 3898 3903
subst 3743 3745 2930 3755 3904
+ 2944 94
+ 2958 2913
= 3907 3899
= 2913 1
+ 2916 2922
+ 2919 2921
+ 3910 3911
+ 2923 2948
+ 2946 2947
+ 3913 3914
= 3915 1
+ 2922 3911
+ 2916 3917
+ 2948 3914
+ 2923 3919
= 3920 2965
= 3919 1
+ 2922 2921
+ 2919 3923
+ 2948 2947
+ 2946 3925
= 3926 2986
spec 3476 2921 3477
refl 3924
law 3929
subst 3927 3923 2939 3928 3930
+ 2948 2986
+ 2946 3083
= 3932 3933
spec 3091 2919 3092
spec 3934 2921 3935
subst 3922 3924 2940 3931 3936
refl 3918
law 3938
subst 3921 3917 2940 3937 3939
+ 3913 1
= 3941 3483
spec 3153 2922 3154
spec 3942 3911 3943
subst 3916 3918 2941 3940 3944
+ 3910 93
+ 3913 2912
= 3947 3941
= 2912 1
* 76 112
* 249 870
= 3951 1
* 76 110
* 76 111
+ 3953 3954
* 249 391
* 249 383
+ 3956 3957
= 3958 1
+ 2919 3954
+ 2946 3957
= 3961 2986
= 3957 1
* 5 84
* 17 254
= 3965 58
refl 3964
law 3967
subst 3966 84 987 2452 3968
* 394 17
spec 3352 17 3353
* 135 17
* 427 77
= 3973 110
refl 3972
law 3975
subst 3974 135 394 1561 3976
= 1 3973
spec 3364 17 3370
subst 3978 3972 3954 3979 3976
subst 3963 3972 3970 3977 3980
subst 3963 3970 3964 3971 3981
subst 3963 3964 2921 3969 3982
refl 3960
law 3984
subst 3962 3954 2921 3983 3985
+ 1 3957
= 3958 3987
= 3956 1
* 1 78
* 5 250
= 3991 47
refl 3990
law 3993
subst 3992 78 897 2375 3994
* 390 77
spec 3391 77 3392
* 128 77
* 305 79
= 3999 382
refl 3998
law 4001
subst 4000 128 390 1652 4002
= 1 3999
spec 3264 77 3401
subst 4004 3998 3953 4005 4002
subst 3989 3998 3996 4003 4006
subst 3989 3996 3990 3997 4007
subst 3989 3990 2919 3995 4008
refl 3955
law 4010
subst 3988 3953 2919 4009 4011
subst 3959 3960 3911 3986 4012
* 249 884
+ 3956 308
= 4014 4015
spec 2468 110 2469
spec 4016 111 4017
subst 3952 3955 3911 4013 4018
= 2912 308
refl 93
law 4021
subst 4020 92 112 950 4022
subst 3949 3950 3911 4019 4023
refl 3946
law 4025
subst 3948 93 3911 4024 4026
+ 1 2912
= 2913 4028
= 2911 1
* 79 867
* 76 869
= 4032 1
* 79 115
* 79 114
+ 4034 4035
* 76 386
+ 3333 4037
= 4038 1
+ 2916 4035
+ 2923 4037
= 4041 2965
= 4037 1
* 5 83
* 17 253
= 4045 58
refl 4044
law 4047
subst 4046 83 1004 2493 4048
* 391 77
spec 3244 77 3250
* 127 77
* 84 79
= 4053 382
refl 4052
law 4055
subst 4054 127 391 1698 4056
= 1 4053
spec 3261 77 3267
subst 4058 4052 4035 4059 4056
subst 4043 4052 4050 4057 4060
subst 4043 4050 4044 4051 4061
subst 4043 4044 2922 4049 4062
refl 4040
law 4064
subst 4042 4035 2922 4063 4065
+ 1 4037
= 4038 4067
= 3333 1
* 1 80
= 3343 47
refl 4070
law 4072
subst 4071 80 386 2369 4073
* 382 17
spec 3288 17 3290
* 136 17
= 3355 110
refl 4077
law 4079
subst 4078 136 382 1553 4080
= 1 3355
spec 3301 17 3302
subst 4082 4077 4034 4083 4080
subst 4069 4077 4075 4081 4084
subst 4069 4075 4070 4076 4085
subst 4069 4070 2916 4074 4086
refl 4036
law 4088
subst 4068 4034 2916 4087 4089
subst 4039 4040 3910 4066 4090
* 76 877
+ 3333 128
= 4092 4093
spec 2505 115 2506
spec 4094 114 4095
subst 4033 4036 3910 4091 4096
= 2911 128
refl 90
law 4099
subst 4098 89 867 972 4100
subst 4030 4031 3910 4097 4101
refl 94
law 4103
subst 4029 90 3910 4102 4104
subst 3909 3946 3912 4027 4105
subst 3909 3912 2941 3945 4106
refl 3906
law 4108
subst 3908 94 2941 4107 4109
+ 1 2913
= 2914 4111
= 2910 1
+ 2917 2918
+ 2942 4114
+ 2952 2953
+ 2956 4116
= 4117 1
+ 2918 2923
+ 2917 4119
+ 2920 4120
+ 2953 2955
+ 2952 4122
+ 2954 4123
= 4124 1
+ 2920 4119
+ 2917 4126
+ 2954 4122
+ 2952 4128
= 4129 2982
+ 2954 2984
+ 2953 3033
= 4131 4132
spec 3802 2918 3803
spec 4133 2923 4134
refl 4127
law 4136
subst 4130 4126 2943 4135 4137
+ 2954 2982
+ 2952 3033
= 4139 4140
spec 3802 2917 3803
spec 4141 4119 4142
subst 4125 4127 2944 4138 4143
+ 2923 4114
+ 2920 4145
+ 2955 4116
+ 2954 4147
= 4148 3033
= 4147 1
+ 2923 2918
+ 2917 4151
+ 2955 2953
+ 2952 4153
= 4154 2982
spec 3182 2918 3183
refl 4152
law 4157
subst 4155 4151 4119 4156 4158
+ 2955 2982
= 4160 3205
spec 3196 2917 3197
spec 4161 2918 4162
subst 4150 4152 4120 4159 4163
refl 4146
law 4165
subst 4149 4145 4120 4164 4166
spec 3871 4114 3877
subst 4118 4146 4121 4167 4168
subst 4118 4121 2944 4144 4169
+ 2942 86
+ 2956 2909
= 4172 3869
= 2909 1
* 2096 1
* 2104 5
= 4176 1
* 1004 1
+ 3242 4178
* 1404 5
* 2103 5
+ 4180 4181
= 4182 1
+ 2917 4178
+ 2952 4181
= 4185 2982
= 4181 1
* 77 382
* 79 394
= 4189 1
* 110 79
spec 3518 79 3519
* 91 79
* 127 76
= 4194 390
refl 4193
law 4196
subst 4195 91 110 937 4197
= 1 4194
spec 3530 79 3533
subst 4199 4193 4188 4200 4197
subst 4190 4193 4191 4198 4201
subst 4190 4191 2918 4192 4202
* 77 136
* 79 135
= 4205 136
refl 4204
law 4207
subst 4206 136 382 1553 4208
spec 3661 1 3662
subst 4187 4204 4188 4209 4210
subst 4187 4188 2918 4203 4211
refl 4184
law 4213
subst 4186 4178 2918 4212 4214
+ 1 4181
= 4182 4216
= 4180 1
* 17 390
* 77 402
= 4220 1
* 115 76
spec 3563 76 3564
* 58 76
* 88 249
= 4225 399
refl 4224
law 4227
subst 4226 58 115 961 4228
= 1 4225
spec 3247 76 3575
subst 4230 4224 4219 4231 4228
subst 4221 4224 4222 4229 4232
subst 4221 4222 2917 4223 4233
* 77 305
= 4235 91
refl 3243
law 4237
subst 4236 128 390 1652 4238
spec 3704 1 3705
subst 4218 3243 4219 4239 4240
subst 4218 4219 2917 4234 4241
refl 4179
law 4243
subst 4217 3242 2917 4242 4244
subst 4183 4184 4114 4215 4245
spec 3715 1 3722
subst 4177 4179 4114 4246 4247
= 2909 52
refl 86
law 4250
subst 4249 85 2096 2746 4251
subst 4174 4175 4114 4248 4252
refl 4171
law 4254
subst 4173 86 4114 4253 4255
+ 1 2909
= 2910 4257
= 252 1
* 2099 5
* 2108 17
= 4261 1
* 386 5
+ 4263 3504
* 897 17
* 2107 17
+ 4265 4266
= 4267 1
+ 2920 3504
+ 2954 4266
= 4270 3033
= 4266 1
* 79 1303
= 4273 1
* 114 76
spec 3635 76 3636
* 80 249
= 4277 399
refl 3567
law 4279
subst 4278 88 114 967 4280
= 1 4277
spec 3647 76 3648
subst 4282 3567 3558 4283 4280
subst 4274 3567 4275 4281 4284
subst 4274 4275 2923 4276 4285
* 79 427
= 4287 136
refl 3581
law 4289
subst 4288 135 394 1561 4290
spec 3546 5 3547
subst 4272 3581 3558 4291 4292
subst 4272 3558 2923 4286 4293
refl 4269
law 4295
subst 4271 3504 2923 4294 4296
+ 1 4266
= 4267 4298
= 4265 1
* 17 391
* 77 987
= 4302 1
* 111 79
spec 3678 79 3679
* 57 79
* 260 76
= 4307 390
refl 4306
law 4309
subst 4308 57 111 945 4310
= 1 4307
spec 3690 79 3691
subst 4312 4306 4301 4313 4310
subst 4303 4306 4304 4311 4314
subst 4303 4304 2920 4305 4315
* 17 127
* 77 84
= 4318 91
refl 4317
law 4320
subst 4319 127 391 1698 4321
spec 3586 5 3587
subst 4300 4317 4301 4322 4323
subst 4300 4301 2920 4316 4324
refl 4264
law 4326
subst 4299 4263 2920 4325 4327
subst 4268 4269 2942 4297 4328
spec 3597 5 3603
subst 4262 4264 2942 4329 4330
= 252 115
refl 82
law 4333
subst 4332 81 2099 2380 4334
subst 4259 4260 2942 4331 4335
refl 87
law 4337
subst 4258 82 2942 4336 4338
subst 4113 4171 4115 4256 4339
subst 4113 4115 2944 4170 4340
refl 95
law 4342
subst 4112 87 2944 4341 4343
subst 2915 3906 3741 4110 4344
subst 2915 3741 2930 3905 4345
subst 2915 2930 102 3740 4346
gen 4347
gen 4348
gen 4349
gen 4350
gen 4351
gen 4352
mp 109 2908 4353
intro 4354
s 1
* 57 4356
* 5 4356
* 17 4358
= 4357 4359
imp 72 4360
all 4361
* 47 0
* 5 173
= 4363 4364
ind 72
* 57 0
= 4367 1
= 0 1
= 605 58
= 1 172
refl 173
law 4372
subst 4371 173 0 1144 4373
refl 172
law 4375
subst 4370 0 173 4374 4376
= 1 605
subst 4378 172 0 1116 4376
subst 4369 172 4364 4377 4379
mul0 47
law 4381
subst 4368 0 4364 4380 4382
mp 4365 4366 4383
* 260 6
= 4385 1
+ 70 57
* 260 5
+ 4388 260
= 4389 1
+ 71 57
* 77 57
+ 4392 260
= 4393 1
+ 47 5
* 17 4395
+ 57 17
* 77 4397
= 4398 91
* 17 6
= 1 4400
mulS 5 1
law 4402
refl 4358
law 4404
subst 4401 4358 4395 4403 4405
refl 4396
law 4407
subst 4399 4395 4358 4406 4408
= 1 4398
+ 57 1
* 77 4411
+ 4392 91
= 4412 4413
* 79 8
+ 127 136
= 4415 4416
all 4417
spec 62 17 248
spec 4418 47 4419
spec 4414 5 4420
subst 4410 4396 4391 4421 4408
subst 4394 4396 4359 4409 4422
= 4389 1083
refl 4387
law 4425
subst 4424 70 71 248 4426
subst 4390 4391 4359 4423 4427
mulS 57 1
law 4429
subst 4386 4387 4359 4428 4430
intro 4431
gen 4432
mp 4362 4384 4433
gen 4434
gen 4435
mp 75 4355 4436
intro 4437
* 756 5
= 4439 1
* 1 18
* 5 756
= 4442 1
+ 115 52
= 880 1
+ 58 52
+ 88 111
+ 88 1
= 4447 4448
spec 54 1 248
spec 53 5 4450
refl 4446
law 4452
subst 4449 52 47 4451 4453
+ 1 111
= 880 4455
spec 53 17 4450
refl 4444
law 4458
subst 4456 115 58 4457 4459
subst 4445 4446 65 4454 4460
* 5 418
+ 114 47
= 4462 4463
spec 62 1 248
spec 61 17 4465
spec 4464 5 4466
subst 4443 4444 65 4461 4467
* 756 1
* 1 756
= 4469 4470
spec 54 18 248
spec 4471 1 4472
subst 4440 4441 65 4468 4473
gen 4474
gen 4475
gen 4476
mp 69 4438 4477
intro 4478
+ 5 4356
* 17 4480
* 17 4356
+ 57 4482
= 4481 4483
imp 60 4484
all 4485
* 5 1109
+ 47 172
= 4487 4488
ind 60
* 17 1137
= 4491 1
= 57 1
+ 47 0
+ 57 0
= 4495 4411
refl 4494
law 4497
subst 4496 0 172 4379 4498
= 1 4495
add0 47
law 4501
subst 4500 4494 47 4502 4498
subst 4493 4494 4488 4499 4503
= 4491 58
refl 4487
law 4506
subst 4505 1109 1 1111 4507
subst 4492 47 4488 4504 4508
mp 4489 4490 4509
+ 17 6
* 77 4511
= 4512 1
* 17 9
s 18
* 77 4515
= 4516 1
+ 56 17
* 77 18
+ 4519 77
= 4520 1
+ 59 17
+ 260 88
+ 4523 77
= 4524 1
+ 58 17
+ 57 4526
+ 88 77
+ 260 4528
+ 260 1
= 4529 4530
* 77 6
= 1 4532
mulS 17 1
law 4534
refl 4482
law 4536
subst 4533 4482 4526 4535 4537
refl 4527
law 4539
subst 4531 4526 4482 4538 4540
+ 4523 1
+ 260 4448
= 4542 4543
+ 83 5
+ 4545 1
+ 83 8
= 4546 4547
all 4548
spec 23 57 248
spec 4549 58 4550
spec 4544 17 4551
subst 4525 4527 4483 4541 4552
= 4520 797
refl 4518
law 4555
subst 4554 56 59 248 4556
subst 4521 4522 4483 4553 4557
mulS 17 8
law 4559
subst 4517 4518 4483 4558 4560
= 4512 91
addS 5 1
law 4563
refl 4481
law 4565
subst 4562 4480 9 4564 4566
subst 4513 4514 4483 4561 4567
intro 4568
gen 4569
mp 4486 4510 4570
gen 4571
gen 4572
mp 63 4479 4573
intro 4574
* 4356 5
= 4358 4576
imp 53 4577
all 4578
= 173 36
ind 53
= 172 1
= 1 166
refl 36
law 4584
subst 4583 36 0 1197 4585
subst 4582 0 36 4586 1144
mp 4580 4581 4587
= 4400 1
= 4397 1
+ 52 5
* 6 17
= 1 4592
spec 50 1 248
spec 49 5 4594
refl 4576
law 4596
subst 4593 4576 4591 4595 4597
= 4397 736
refl 4395
law 4600
subst 4599 47 52 248 4601
subst 4590 4591 4576 4598 4602
subst 4589 4395 4576 4603 4403
intro 4604
gen 4605
mp 4579 4588 4606
gen 4607
mp 55 4575 4608
intro 4609
* 6 4356
+ 4358 4356
= 4611 4612
imp 49 4613
all 4614
* 4356 0
+ 173 0
= 4616 4617
ind 49
* 6 0
= 4620 1
+ 172 0
= 1 4622
add0 173
law 4624
refl 4617
law 4626
subst 4623 4617 173 4625 4627
subst 4369 173 4617 4628 4374
mul0 4356
law 4630
subst 4621 0 4617 4629 4631
mp 4618 4619 4632
s 17
* 4634 6
= 4635 1
+ 46 6
* 4634 5
+ 4638 4634
= 4639 1
+ 48 6
+ 57 5
+ 4642 4634
= 4643 1
+ 48 5
s 4645
+ 4642 17
s 4647
= 4648 1
+ 4395 1
s 4650
+ 4397 5
s 4652
= 4653 1
+ 4395 4356
+ 4397 6
+ 1 6
= 4656 4657
refl 4655
law 4659
subst 4658 4395 4358 4406 4660
= 1 4656
addS 4395 1
law 4663
subst 4662 4655 4651 4664 4660
subst 4654 4655 4612 4661 4665
= 4648 4356
+ 4642 1
+ 4411 5
= 4668 4669
+ 260 5
+ 4671 1
+ 4530 5
= 4672 4673
all 4674
spec 29 47 248
spec 4675 1 4676
spec 4670 5 4677
refl 4646
law 4679
subst 4667 4645 4650 4678 4680
subst 4649 4651 4612 4666 4681
addS 48 5
law 4683
subst 4644 4646 4612 4682 4684
+ 1 4634
= 4639 4686
refl 4637
law 4688
subst 4687 46 48 248 4689
subst 4640 4641 4612 4685 4690
mulS 6 1
law 4692
subst 4636 4637 4612 4691 4693
intro 4694
gen 4695
mp 4615 4633 4696
gen 4697
mp 51 4610 4698
intro 4699
* 39 4356
= 4701 4356
imp 44 4702
all 4703
* 39 0
= 4705 0
ind 44
mul0 39
law 4708
mp 4706 4707 4709
* 39 6
= 4711 1
+ 43 39
+ 181 39
= 4714 1
+ 43 0
s 4716
+ 181 0
s 4718
= 4719 1
s 43
s 181
= 4722 4356
refl 4721
law 4724
subst 4723 43 1 248 4725
= 4719 4356
add0 43
law 4728
refl 4717
law 4730
subst 4727 4716 43 4729 4731
subst 4720 4721 4356 4726 4732
addS 43 0
law 4734
subst 4715 4717 4356 4733 4735
mulS 39 1
law 4737
subst 4712 4713 4356 4736 4738
intro 4739
gen 4740
mp 4704 4710 4741
mp 45 4700 4742
intro 4743
= 189 1
+ 173 1
+ 172 5
= 4747 1
= 4747 13
refl 4746
law 4750
subst 4749 173 0 1144 4751
subst 4748 2 1 1172 4752
mulS 1 0
law 4754
subst 4745 4746 1 4753 4755
gen 4756
mp 42 4744 4757
intro 4758
* 0 4356
= 4760 0
imp 37 4761
all 4762
* 0 0
= 4764 0
ind 37
mul0 0
law 4767
mp 4765 4766 4768
* 0 6
= 4770 1
+ 36 0
+ 166 0
= 4773 1
add0 36
law 4775
subst 4774 36 0 248 4776
mulS 0 1
law 4778
subst 4771 4772 0 4777 4779
intro 4780
gen 4781
mp 4763 4769 4782
mp 38 4759 4783
intro 4784
+ 77 18
= 4786 1
+ 756 5
= 4788 1
+ 5 17
+ 4790 1
+ 729 1
= 4792 822
spec 788 17 789
spec 4793 1 4794
= 4788 13
spec 798 5 799
refl 19
law 4798
subst 4796 18 4790 4797 4799
subst 4789 4791 31 4795 4800
= 1 4788
+ 756 1
= 4803 821
+ 1709 1
= 4805 768
all 4806
spec 23 17 248
spec 4807 5 4808
spec 4804 1 4809
subst 4802 19 20 4810 4799
subst 4787 19 31 4801 4811
gen 4812
gen 4813
gen 4814
mp 35 4785 4815
intro 4816
+ 17 13
+ 123 17
= 1 4819
spec 4807 1 4808
spec 787 5 4821
refl 26
law 4823
subst 4820 26 4818 4822 4824
= 4786 418
refl 20
law 4827
subst 4826 8 13 1134 4828
subst 4787 4818 26 4825 4829
subst 4789 20 26 4830 4810
gen 4831
gen 4832
gen 4833
mp 30 4817 4834
intro 4835
+ 18 4356
+ 17 4480
= 4837 4838
imp 21 4839
all 4840
+ 8 0
+ 5 1109
= 4842 4843
ind 21
+ 18 0
= 4846 1
= 18 25
= 1 1137
refl 1109
law 4850
subst 4849 1109 1 1111 4851
refl 8
law 4853
subst 4848 1 1109 4852 4854
add0 8
law 4856
subst 4847 8 4843 4855 4857
mp 4844 4845 4858
+ 756 6
= 4860 1
s 19
s 4788
= 4863 1
s 20
s 4786
= 4866 1
+ 17 9
+ 77 4515
= 4869 418
= 1 4511
refl 4480
law 4872
subst 4871 4480 9 4564 4873
refl 4868
law 4875
subst 4870 9 4480 4874 4876
= 1 4869
addS 17 8
law 4879
subst 4878 4868 4865 4880 4876
subst 4867 4868 4838 4877 4881
= 4863 4356
refl 4862
law 4884
subst 4883 19 20 248 4885
subst 4864 4865 4838 4882 4886
addS 18 1
law 4888
subst 4861 4862 4838 4887 4889
intro 4890
gen 4891
mp 4841 4859 4892
gen 4893
gen 4894
mp 24 4836 4895
intro 4896
+ 4356 5
= 4480 4898
imp 14 4899
all 4900
= 1109 2
ind 14
= 1137 1
+ 0 5
= 1 4905
refl 2
law 4907
subst 4906 2 1 1172 4908
subst 4904 1 2 4909 1111
mp 4902 4903 4910
= 4511 1
= 4515 1
s 13
+ 6 17
= 1 4915
spec 11 1 248
spec 10 5 4917
refl 4898
law 4919
subst 4916 4898 4914 4918 4920
= 4515 4356
refl 9
law 4923
subst 4922 8 13 248 4924
subst 4913 4914 4898 4921 4925
subst 4912 9 4898 4926 4564
intro 4927
gen 4928
mp 4901 4911 4929
gen 4930
mp 16 4897 4931
intro 4932
+ 6 4356
s 4480
= 4934 4935
imp 10 4936
all 4937
+ 4356 0
s 1109
= 4939 4940
ind 10
+ 6 0
= 4943 1
= 6 4356
refl 4356
law 4946
subst 4945 1 1109 4852 4947
add0 4356
law 4949
subst 4944 4356 4940 4948 4950
mp 4941 4942 4951
+ 4634 6
= 4953 1
s 7
+ 4634 5
s 4956
= 4957 1
s 9
s 4515
= 4960 4356
refl 4959
law 4962
subst 4961 9 4480 4874 4963
= 4957 4356
refl 4955
law 4966
subst 4965 7 9 248 4967
subst 4958 4959 4935 4964 4968
addS 6 1
law 4970
subst 4954 4955 4935 4969 4971
intro 4972
gen 4973
mp 4938 4952 4974
gen 4975
mp 12 4933 4976
intro 4977
+ 0 4356
= 4979 4356
imp 3 4980
all 4981
= 1225 0
ind 3
mp 4983 4984 1227
+ 0 6
= 4986 1
s 2
s 4905
= 4989 4356
refl 4988
law 4991
subst 4990 2 1 248 4992
addS 0 1
law 4994
subst 4987 4988 4356 4993 4995
intro 4996
gen 4997
mp 4982 4985 4998
mp 4 4978 4999"
run_cmd QuadMulMeta.Checked.install ``target ``certificate `MulReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ QuadMulKernel.Derives .pa [] target :=
  (QuadMulKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : QuadMulKernel.Env) : QuadMulKernel.Holds ρ target :=
  QuadMulKernel.accept_sound verified ρ
theorem paConsistent : ¬ QuadMulKernel.Derives .pa [] .bot := QuadMulKernel.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n0 * n2) + (n1 * n3)) * n4) + (((n1 * n2) + (n0 * n3)) * n5)) + ((n1 * ((n2 * n4) + (n3 * n5))) + (n0 * ((n3 * n4) + (n2 * n5))))) = (((((n1 * n2) + (n0 * n3)) * n4) + (((n0 * n2) + (n1 * n3)) * n5)) + ((n0 * ((n2 * n4) + (n3 * n5))) + (n1 * ((n3 * n4) + (n2 * n5)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n2) + (n1 * n3)) + ((n3 * n0) + (n2 * n1))) = (((n1 * n2) + (n0 * n3)) + ((n2 * n0) + (n3 * n1)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n0 * (n2 + n4)) + (n1 * (n3 + n5))) + (((n1 * n2) + (n0 * n3)) + ((n1 * n4) + (n0 * n5)))) = (((n1 * (n2 + n4)) + (n0 * (n3 + n5))) + (((n0 * n2) + (n1 * n3)) + ((n0 * n4) + (n1 * n5))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 + n2) * n4) + ((n1 + n3) * n5)) + (((n1 * n4) + (n0 * n5)) + ((n3 * n4) + (n2 * n5)))) = ((((n1 + n3) * n4) + ((n0 + n2) * n5)) + (((n0 * n4) + (n1 * n5)) + ((n2 * n4) + (n3 * n5))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((0 * n0) + (0 * n1)) + 0) = (((0 * n0) + (0 * n1)) + 0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 * 0) + (n1 * 0)) + 0) = (((n1 * 0) + (n0 * 0)) + 0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ 0) * n0) + (0 * n1)) + n1) = (((0 * n0) + ((Nat.succ 0) * n1)) + n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 * (Nat.succ 0)) + (n1 * 0)) + n1) = (((n1 * (Nat.succ 0)) + (n0 * 0)) + n0)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n3) + (n1 * n2)) + ((n0 * n2) + (n1 * n3))) = (((n1 * n3) + (n0 * n2)) + ((n1 * n2) + (n0 * n3)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n1 * n2) + (n0 * n3)) + ((n0 * n2) + (n1 * n3))) = (((n0 * n2) + (n1 * n3)) + ((n1 * n2) + (n0 * n3)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 + n3) + (n0 + n2)) = ((n0 + n2) + (n1 + n3))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  QuadMulKernel.export_negative verified QuadMulKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n0 * n2) + (n1 * n3)) * n4) + (((n1 * n2) + (n0 * n3)) * n5)) + ((n1 * ((n2 * n4) + (n3 * n5))) + (n0 * ((n3 * n4) + (n2 * n5))))) = (((((n1 * n2) + (n0 * n3)) * n4) + (((n0 * n2) + (n1 * n3)) * n5)) + ((n0 * ((n2 * n4) + (n3 * n5))) + (n1 * ((n3 * n4) + (n2 * n5)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n2) + (n1 * n3)) + ((n3 * n0) + (n2 * n1))) = (((n1 * n2) + (n0 * n3)) + ((n2 * n0) + (n3 * n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((n0 * (n2 + n4)) + (n1 * (n3 + n5))) + (((n1 * n2) + (n0 * n3)) + ((n1 * n4) + (n0 * n5)))) = (((n1 * (n2 + n4)) + (n0 * (n3 + n5))) + (((n0 * n2) + (n1 * n3)) + ((n0 * n4) + (n1 * n5))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 + n2) * n4) + ((n1 + n3) * n5)) + (((n1 * n4) + (n0 * n5)) + ((n3 * n4) + (n2 * n5)))) = ((((n1 + n3) * n4) + ((n0 + n2) * n5)) + (((n0 * n4) + (n1 * n5)) + ((n2 * n4) + (n3 * n5))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((0 * n0) + (0 * n1)) + 0) = (((0 * n0) + (0 * n1)) + 0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 * 0) + (n1 * 0)) + 0) = (((n1 * 0) + (n0 * 0)) + 0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ 0) * n0) + (0 * n1)) + n1) = (((0 * n0) + ((Nat.succ 0) * n1)) + n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((((n0 * (Nat.succ 0)) + (n1 * 0)) + n1) = (((n1 * (Nat.succ 0)) + (n0 * 0)) + n0)))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n0 * n3) + (n1 * n2)) + ((n0 * n2) + (n1 * n3))) = (((n1 * n3) + (n0 * n2)) + ((n1 * n2) + (n0 * n3)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((n1 * n2) + (n0 * n3)) + ((n0 * n2) + (n1 * n3))) = (((n0 * n2) + (n1 * n3)) + ((n1 * n2) + (n0 * n3)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n1 + n3) + (n0 + n2)) = ((n0 + n2) + (n1 + n3))))))))))))))))) :=
  QuadMulKernel.export_correct verified QuadMulKernel.emptyEnv em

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
end MulReplay
