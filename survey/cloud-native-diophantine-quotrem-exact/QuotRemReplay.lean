-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact QuotRemReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace QuotRemKernel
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

end QuotRemKernel



namespace QuotRemKernel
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

end QuotRemKernel



namespace QuotRemKernel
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

end QuotRemKernel



namespace QuotRemKernel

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

end QuotRemKernel



namespace QuotRemKernel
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

end QuotRemKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace QuotRemKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``QuotRemKernel.Term.var
  | "z" => some ``QuotRemKernel.Term.zero
  | "s" => some ``QuotRemKernel.Term.succ
  | "+" => some ``QuotRemKernel.Term.add
  | "*" => some ``QuotRemKernel.Term.mul
  | "bot" => some ``QuotRemKernel.Form.bot
  | "=" => some ``QuotRemKernel.Form.eq
  | "in" => some ``QuotRemKernel.Form.mem
  | "imp" => some ``QuotRemKernel.Form.imp
  | "all" => some ``QuotRemKernel.Form.allN
  | "allS" => some ``QuotRemKernel.Form.allS
  | "refl" => some ``QuotRemKernel.Law.refl
  | "inj" => some ``QuotRemKernel.Law.injective
  | "nz" => some ``QuotRemKernel.Law.nonzero
  | "add0" => some ``QuotRemKernel.Law.addZero
  | "addS" => some ``QuotRemKernel.Law.addSucc
  | "mul0" => some ``QuotRemKernel.Law.mulZero
  | "mulS" => some ``QuotRemKernel.Law.mulSucc
  | "?" => some ``QuotRemKernel.Proof.hole
  | "hyp" => some ``QuotRemKernel.Proof.hyp
  | "law" => some ``QuotRemKernel.Proof.law
  | "intro" => some ``QuotRemKernel.Proof.intro
  | "mp" => some ``QuotRemKernel.Proof.app
  | "dne" => some ``QuotRemKernel.Proof.dne
  | "gen" => some ``QuotRemKernel.Proof.genN
  | "genS" => some ``QuotRemKernel.Proof.genS
  | "spec" => some ``QuotRemKernel.Proof.specN
  | "specS" => some ``QuotRemKernel.Proof.specS
  | "subst" => some ``QuotRemKernel.Proof.subst
  | "ind" => some ``QuotRemKernel.Proof.ind
  | "comp" => some ``QuotRemKernel.Proof.comp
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

end QuotRemKernel.Export



namespace QuotRemMeta.Direct
open QuotRemKernel Lean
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
  | term (t : QuotRemKernel.Term)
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

def termM : QuotRemKernel.Term → M Expr
  | .var n => do aM ``QuotRemKernel.Term.var #[← natM n]
  | .zero => cM ``QuotRemKernel.Term.zero
  | .succ x => do aM ``QuotRemKernel.Term.succ #[← termM x]
  | .add x y => do aM ``QuotRemKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``QuotRemKernel.Term.mul #[← termM x,← termM y]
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

end QuotRemMeta.Direct

open QuotRemKernel Lean
namespace QuotRemMeta.Checked
open QuotRemMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (QuotRemKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : QuotRemKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : QuotRemKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end QuotRemMeta.Checked

namespace QuotRemMeta.Checked
open QuotRemKernel Lean Direct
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
end QuotRemMeta.Checked



namespace QuotRemReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : QuotRemKernel.Form :=
  peanis_table% "v n1
s 0
s 1
v n0
+ 2 3
v n2
s 5
= 4 6
bot
imp 7 8
all 9
imp 10 8
+ 1 3
= 12 5
imp 13 8
all 14
imp 15 8
imp 11 16
all 17
all 18
+ 6 3
v n5
= 20 21
imp 22 8
all 23
imp 24 8
= 12 21
imp 26 8
all 27
imp 28 8
v n4
v n3
* 30 31
+ 32 0
* 30 5
+ 34 3
= 33 35
= 31 5
= 0 3
imp 38 8
imp 37 39
imp 40 8
imp 36 41
imp 41 36
imp 43 8
imp 42 44
imp 45 8
imp 29 46
imp 25 47
all 48
all 49
all 50
all 51
all 52
imp 53 8
imp 19 54
imp 55 8"
noncomputable def certificate : QuotRemKernel.Proof :=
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
= 2 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 5 1
= 25 5
imp 89 83
all 90
imp 91 83
imp 88 92
all 93
all 94
v n3
+ 96 1
= 97 17
imp 98 83
all 99
imp 100 83
= 97 5
imp 102 83
all 103
imp 104 83
imp 92 105
imp 101 106
all 107
all 108
all 109
+ 96 5
+ 111 1
= 112 18
imp 113 83
all 114
imp 115 83
imp 116 101
all 117
all 118
all 119
s 17
+ 121 1
= 122 6
imp 123 83
all 124
imp 125 83
imp 92 126
all 127
all 128
= 7 5
imp 130 83
all 131
imp 132 83
imp 133 83
all 134
= 122 5
imp 136 83
all 137
imp 138 83
imp 88 83
imp 139 140
all 141
all 142
= 1 0
imp 144 83
s 1
= 5 146
imp 147 83
all 148
imp 149 83
imp 145 150
all 151
imp 92 83
= 8 17
imp 154 83
all 155
imp 156 83
imp 153 157
all 158
all 159
imp 140 139
imp 92 161
all 162
all 163
imp 126 92
all 165
all 166
v n5
= 122 168
imp 169 83
all 170
imp 171 83
= 7 168
imp 173 83
all 174
imp 175 83
v n4
* 177 96
+ 178 5
* 177 17
+ 180 1
= 179 181
= 96 17
imp 183 140
imp 184 83
imp 182 185
imp 185 182
imp 187 83
imp 186 188
imp 189 83
imp 176 190
imp 172 191
all 192
all 193
all 194
all 195
all 196
s 6
+ 198 1
= 199 121
imp 200 83
all 201
imp 202 83
= 7 17
imp 204 83
all 205
imp 206 83
imp 203 207
all 208
all 209
hyp
s 121
+ 212 1
= 213 6
imp 214 83
all 215
imp 216 83
imp 217 139
spec 166 146 211
spec 218 5 219
mp 203 220 211
intro 221
gen 222
gen 223
mp 210 211 224
mp 183 211 211
+ 178 1
= 179 227
+ 1 96
= 229 13
= 96 5
imp 230 231
all 232
spec 46 5 211
spec 233 1 234
spec 44 178 235
* 168 177
+ 237 17
= 238 1
* 168 1
+ 240 5
+ 237 5
= 241 242
= 1 96
= 1 177
refl 96
law 246
subst 245 96 17 211 247
refl 17
law 249
subst 244 17 96 248 250
refl 227
law 252
subst 243 96 17 251 253
subst 239 181 227 254 211
mp 228 236 255
mp 88 226 256
intro 257
intro 258
+ 177 1
= 260 96
imp 261 83
all 262
imp 263 83
imp 264 83
= 97 177
imp 266 83
all 267
imp 268 83
= 17 96
imp 270 83
s 96
+ 272 1
= 273 177
imp 274 83
all 275
imp 276 83
* 168 96
+ 278 5
s 279
+ 280 1
= 281 238
imp 282 83
all 283
imp 284 83
= 181 179
v n6
* 287 177
+ 288 17
s 289
+ 290 1
= 291 5
imp 292 83
all 293
imp 294 83
= 279 1
imp 296 83
imp 295 297
spec 142 181 211
spec 298 179 299
mp 285 300 211
= 1 238
refl 179
law 303
subst 302 179 181 211 304
mp 286 301 305
intro 306
* 287 168
+ 308 96
= 291 309
imp 310 83
all 311
imp 312 83
s 177
+ 314 1
= 315 168
imp 316 83
all 317
v n7
* 319 168
+ 320 96
s 321
+ 322 1
* 319 287
+ 324 177
= 323 325
imp 326 83
all 327
imp 328 83
* 287 1
+ 5 330
+ 331 96
+ 290 332
= 333 309
spec 327 332 211
* 319 5
+ 17 336
+ 337 177
+ 322 338
* 319 1
+ 340 177
= 339 341
= 1 287
s 168
+ 344 5
= 1 345
refl 315
law 347
subst 346 315 168 211 348
refl 168
law 350
subst 343 168 315 349 351
* 1 168
+ 353 96
s 354
+ 17 64
+ 356 177
+ 355 357
* 1 345
+ 359 177
= 358 360
+ 121 5
= 1 319
+ 272 17
= 1 364
refl 362
law 366
subst 365 362 287 211 367
refl 287
law 369
subst 363 287 362 368 370
* 364 168
+ 372 96
s 373
* 364 5
+ 17 375
+ 376 177
+ 374 377
= 378 1
* 1 17
* 5 177
* 17 177
+ 96 177
+ 382 383
+ 17 384
+ 381 385
+ 5 386
+ 380 387
+ 64 388
+ 1 389
+ 51 390
* 362 315
+ 392 96
* 364 345
+ 394 177
= 1 395
= 395 1
+ 382 177
+ 17 398
+ 381 399
+ 5 400
+ 380 401
+ 64 402
+ 1 403
+ 51 404
+ 405 96
* 5 17
* 5 96
* 17 168
* 96 168
+ 410 168
+ 96 411
+ 409 412
+ 17 413
+ 408 414
+ 407 415
+ 5 416
+ 51 417
+ 418 177
= 419 1
+ 404 96
+ 51 421
+ 417 177
+ 51 423
+ 51 1
= 424 425
= 423 1
+ 403 96
+ 1 428
+ 416 177
+ 5 430
= 431 8
= 430 1
+ 402 96
+ 64 434
+ 415 177
+ 407 436
+ 407 1
= 437 438
= 436 1
+ 401 96
+ 380 441
+ 414 177
+ 408 443
+ 408 1
= 444 445
= 443 1
+ 400 96
+ 5 448
+ 413 177
+ 17 450
= 451 25
= 450 1
+ 399 96
+ 381 454
+ 412 177
+ 409 456
+ 409 1
= 457 458
= 456 1
+ 398 96
+ 17 461
+ 411 177
+ 96 463
= 464 97
= 463 1
+ 177 96
+ 382 467
+ 168 177
+ 410 469
+ 410 1
= 470 471
+ 168 1
+ 1 168
= 473 474
spec 15 177 211
spec 475 96 476
refl 468
law 478
subst 472 467 383 477 479
+ 411 1
+ 410 473
= 481 482
* 177 287
+ 484 5
+ 485 1
+ 484 8
= 486 487
all 488
spec 23 382 211
spec 489 177 490
spec 483 96 491
subst 466 468 384 480 492
refl 462
law 494
subst 465 461 384 493 495
+ 412 1
+ 96 481
= 497 498
+ 177 5
+ 500 1
+ 177 8
= 501 502
all 503
spec 23 17 211
spec 504 398 505
spec 499 96 506
subst 460 462 385 496 507
refl 455
law 509
subst 459 454 385 508 510
+ 413 1
+ 409 497
= 512 513
* 96 287
+ 515 5
+ 516 1
+ 515 8
= 517 518
all 519
spec 23 381 211
spec 520 399 521
spec 514 96 522
subst 453 455 386 511 523
refl 449
law 525
subst 452 448 386 524 526
+ 414 1
+ 17 512
= 528 529
+ 96 8
= 112 531
all 532
spec 23 5 211
spec 533 400 534
spec 530 96 535
subst 447 449 387 527 536
refl 442
law 538
subst 446 441 387 537 539
+ 415 1
+ 408 528
= 541 542
+ 382 5
+ 544 1
+ 382 8
= 545 546
all 547
spec 23 380 211
spec 548 401 549
spec 543 96 550
subst 440 442 388 540 551
refl 435
law 553
subst 439 434 388 552 554
+ 416 1
+ 407 541
= 556 557
* 17 96
+ 559 5
+ 560 1
+ 559 8
= 561 562
all 563
spec 23 64 211
spec 564 402 565
spec 558 96 566
subst 433 435 389 555 567
refl 429
law 569
subst 432 428 389 568 570
+ 417 1
+ 5 556
= 572 573
spec 23 1 211
spec 22 403 575
spec 574 96 576
subst 427 429 390 571 577
refl 422
law 579
subst 426 421 390 578 580
+ 418 1
+ 51 572
= 582 583
+ 51 5
+ 585 1
+ 51 8
= 586 587
all 588
spec 23 51 211
spec 589 404 590
spec 584 96 591
subst 420 422 391 581 592
+ 1 177
= 395 594
= 394 1
+ 5 17
+ 51 597
+ 51 594
* 598 599
+ 17 96
+ 51 601
+ 5 168
+ 51 603
* 602 604
= 605 1
+ 17 382
+ 381 607
+ 5 608
+ 380 609
+ 64 610
+ 599 611
+ 96 410
+ 409 613
+ 17 614
+ 408 615
+ 407 616
+ 604 617
= 618 1
+ 594 611
+ 51 620
+ 603 617
+ 51 622
= 623 425
= 622 1
+ 177 611
+ 1 626
+ 168 617
+ 5 628
= 629 8
= 628 1
+ 177 610
+ 64 632
+ 168 616
+ 407 634
= 635 438
= 634 1
+ 177 609
+ 380 638
+ 168 615
+ 408 640
= 641 445
= 640 1
+ 177 608
+ 5 644
+ 168 614
+ 17 646
= 647 25
= 646 1
+ 177 607
+ 381 650
+ 168 613
+ 409 652
= 653 458
= 652 1
+ 177 382
+ 17 656
+ 168 410
+ 96 658
= 659 97
spec 475 382 476
refl 657
law 662
subst 660 656 398 661 663
+ 168 97
+ 96 473
= 665 666
+ 287 8
+ 287 1
+ 5 669
= 668 670
all 671
spec 34 177 211
spec 672 17 673
spec 667 382 674
subst 655 657 399 664 675
refl 651
law 677
subst 654 650 399 676 678
+ 168 458
+ 409 473
= 680 681
spec 672 381 673
spec 682 607 683
subst 649 651 400 679 684
refl 645
law 686
subst 648 644 400 685 687
+ 168 25
+ 17 473
= 689 690
spec 672 5 673
spec 691 608 692
subst 643 645 401 688 693
refl 639
law 695
subst 642 638 401 694 696
+ 168 445
+ 408 473
= 698 699
spec 672 380 673
spec 700 609 701
subst 637 639 402 697 702
refl 633
law 704
subst 636 632 402 703 705
+ 168 438
+ 407 473
= 707 708
spec 672 64 673
spec 709 610 710
subst 631 633 403 706 711
refl 627
law 713
subst 630 626 403 712 714
+ 603 1
+ 5 473
= 716 717
spec 22 177 575
spec 718 611 719
subst 625 627 404 715 720
refl 621
law 722
subst 624 620 404 721 723
+ 604 1
+ 51 716
= 725 726
spec 589 594 590
spec 727 611 728
subst 619 621 405 724 729
* 51 599
* 597 599
+ 731 732
* 51 604
* 601 604
+ 734 735
= 736 1
+ 599 732
+ 604 735
= 739 725
= 735 1
+ 5 381
+ 64 742
+ 380 607
+ 743 744
+ 17 409
+ 407 746
+ 408 613
+ 747 748
= 749 1
+ 742 744
+ 64 751
+ 746 748
+ 407 753
= 754 438
= 753 1
+ 380 608
+ 5 757
+ 17 445
+ 408 25
= 759 760
+ 5 97
= 531 762
all 763
spec 34 5 211
spec 764 380 765
spec 761 608 766
+ 381 744
+ 5 768
+ 409 748
+ 17 770
= 771 25
+ 409 445
+ 408 458
= 773 774
+ 515 1
+ 5 776
= 518 777
all 778
spec 34 381 211
spec 779 380 780
spec 775 607 781
refl 769
law 783
subst 772 768 757 782 784
+ 746 1
+ 17 458
= 786 787
spec 533 381 534
spec 788 744 789
subst 756 769 758 785 790
subst 756 758 610 767 791
refl 752
law 793
subst 755 751 610 792 794
+ 747 1
+ 407 786
= 796 797
spec 564 742 565
spec 798 744 799
subst 750 752 611 795 800
* 5 599
* 17 599
+ 802 803
* 17 604
* 96 604
+ 805 806
= 807 1
+ 743 803
+ 747 806
= 810 796
= 806 1
+ 380 382
+ 17 813
+ 96 445
+ 408 97
= 815 816
+ 5 260
= 502 818
all 819
spec 34 17 211
spec 820 380 821
spec 817 382 822
* 17 51
* 17 594
+ 824 825
* 96 51
* 96 603
+ 827 828
= 829 1
+ 17 825
+ 96 828
= 832 97
= 828 1
+ 70 382
* 96 5
+ 836 410
+ 1 410
= 837 838
* 96 1
* 1 96
= 840 841
spec 66 17 211
spec 842 1 843
refl 835
law 845
subst 839 70 380 844 846
* 96 8
+ 836 840
= 848 849
* 177 8
* 177 5
* 177 1
+ 852 853
= 851 854
all 855
spec 74 17 211
spec 856 1 857
spec 850 177 858
subst 834 835 813 847 859
refl 831
law 861
subst 833 825 813 860 862
+ 1 828
= 829 864
spec 53 17 211
refl 826
law 867
subst 865 824 17 866 868
subst 830 831 814 863 869
* 96 425
+ 827 840
= 871 872
spec 856 51 857
spec 873 594 874
subst 812 826 814 870 875
subst 812 814 744 823 876
refl 809
law 878
subst 811 803 744 877 879
+ 1 806
= 807 881
= 805 1
+ 64 381
+ 5 884
+ 17 438
+ 407 25
= 886 887
spec 764 64 765
spec 888 381 889
* 5 51
* 5 594
+ 891 892
* 17 603
+ 824 894
= 895 1
+ 5 892
+ 17 894
= 898 25
= 894 1
+ 59 381
+ 69 409
+ 1 409
= 902 903
= 70 380
spec 66 5 211
spec 905 1 906
refl 901
law 908
subst 904 59 64 907 909
all 850
spec 74 5 211
spec 911 1 912
spec 72 177 913
subst 900 901 884 910 914
refl 897
law 916
subst 899 892 884 915 917
+ 1 894
= 895 919
spec 53 5 211
refl 893
law 922
subst 920 891 5 921 923
subst 896 897 885 918 924
* 17 425
+ 824 70
= 926 927
spec 911 51 912
spec 928 594 929
subst 883 893 885 925 930
subst 883 885 743 890 931
refl 804
law 933
subst 882 802 743 932 934
subst 808 809 745 880 935
* 601 1
+ 70 840
= 937 938
* 111 1
+ 840 59
= 940 941
all 942
spec 80 5 211
spec 943 17 944
spec 939 599 945
subst 741 804 745 936 946
subst 741 745 611 801 947
refl 738
law 949
subst 740 732 611 948 950
+ 1 735
= 736 952
= 734 1
* 51 51
* 51 594
+ 955 956
* 51 603
+ 955 958
= 959 1
+ 51 956
+ 51 958
= 962 425
= 958 1
* 51 177
+ 55 965
* 51 5
* 51 168
+ 967 968
= 969 1
+ 1 965
+ 5 968
= 972 8
spec 56 177 211
refl 971
law 975
subst 973 965 177 974 976
+ 1 968
= 969 978
spec 56 1 211
refl 966
law 981
subst 979 55 1 980 982
subst 970 971 594 977 983
* 51 8
+ 967 55
= 985 986
all 987
spec 74 51 211
spec 988 1 989
spec 987 177 990
subst 964 966 594 984 991
refl 961
law 993
subst 963 956 594 992 994
+ 1 958
= 959 996
spec 56 51 211
refl 957
law 999
subst 997 955 51 998 1000
subst 960 961 599 995 1001
* 51 425
+ 955 55
= 1003 1004
spec 988 51 989
spec 1005 594 1006
subst 954 957 599 1002 1007
refl 733
law 1009
subst 953 731 599 1008 1010
subst 737 738 612 951 1011
* 602 1
+ 55 937
= 1013 1014
* 585 1
+ 55 59
= 1016 1017
all 1018
spec 80 51 211
spec 1019 597 1020
spec 1015 599 1021
subst 606 733 612 1012 1022
subst 606 612 405 730 1023
* 598 315
* 602 345
= 1026 1013
= 345 1
+ 51 177
+ 1029 1
+ 51 168
+ 1031 5
= 1032 1
+ 51 260
+ 168 5
+ 51 1035
= 1036 425
spec 475 1 476
refl 1034
law 1039
subst 1037 260 594 1038 1040
+ 1031 1
+ 51 473
= 1042 1043
spec 589 177 590
spec 1044 1 1045
subst 1033 1034 599 1041 1046
= 345 13
= 344 1
+ 177 51
spec 475 51 476
+ 168 51
= 1 1052
= 1052 1
+ 177 0
s 1055
+ 168 0
s 1057
= 1058 146
add0 177
law 1060
refl 1056
law 1062
subst 1059 1055 177 1061 1063
addS 177 0
law 1065
subst 1054 1056 314 1064 1066
refl 1050
law 1068
subst 1053 1050 314 1067 1069
subst 1049 1050 1029 1051 1070
subst 1048 314 1029 1071 348
subst 1028 1030 599 1047 1072
refl 1025
law 1074
subst 1027 315 599 1073 1075
= 394 359
= 364 1
+ 51 17
+ 1079 5
+ 51 96
+ 1081 17
= 1082 1
+ 51 18
+ 96 17
+ 51 1085
= 1086 425
= 97 229
spec 15 17 211
spec 1088 5 1089
refl 1084
law 1091
subst 1087 18 597 1090 1092
+ 1081 1
+ 51 97
= 1094 1095
spec 589 17 590
spec 1096 5 1097
subst 1083 1084 598 1093 1098
= 364 42
= 272 1
+ 17 51
spec 1088 51 1089
+ 96 51
= 1 1104
= 1104 1
+ 17 0
s 1107
+ 96 0
s 1109
= 1110 146
add0 17
law 1112
refl 1108
law 1114
subst 1111 1107 17 1113 1115
addS 17 0
law 1117
subst 1106 1108 121 1116 1118
refl 1102
law 1120
subst 1105 1102 121 1119 1121
subst 1101 1102 1079 1103 1122
subst 1100 121 1079 1123 367
subst 1078 1080 598 1099 1124
refl 392
law 1126
subst 1077 362 598 1125 1127
subst 596 1025 600 1076 1128
subst 596 600 405 1024 1129
refl 393
law 1131
subst 595 392 405 1130 1132
subst 397 406 391 593 1133
subst 396 393 391 1134 1132
+ 51 400
+ 5 96
+ 380 1137
+ 64 1138
+ 1 1139
+ 1136 1140
+ 51 413
+ 17 177
+ 408 1143
+ 407 1144
+ 5 1145
+ 1142 1146
= 1147 1
+ 400 1140
+ 51 1149
+ 413 1146
+ 51 1151
= 1152 425
= 1151 1
+ 5 385
+ 380 1155
+ 64 1156
+ 1 1157
+ 381 1158
+ 177 168
+ 410 1160
+ 96 1161
+ 17 1162
+ 408 1163
+ 407 1164
+ 5 1165
+ 409 1166
= 1167 1
+ 381 1157
+ 1 1169
+ 409 1165
+ 5 1171
= 1172 8
= 1171 1
+ 381 1156
+ 64 1175
+ 409 1164
+ 407 1177
= 1178 438
= 1177 1
+ 381 1155
+ 380 1181
+ 409 1163
+ 408 1183
= 1184 445
+ 409 25
= 1186 787
spec 779 5 780
spec 1187 385 1188
refl 1182
law 1190
subst 1185 1181 387 1189 1191
spec 775 1155 781
subst 1180 1182 388 1192 1193
refl 1176
law 1195
subst 1179 1175 388 1194 1196
+ 409 438
+ 407 458
= 1198 1199
spec 779 64 780
spec 1200 1156 1201
subst 1174 1176 389 1197 1202
refl 1170
law 1204
subst 1173 1169 389 1203 1205
+ 409 8
+ 5 458
= 1207 1208
spec 779 1 780
spec 1209 1157 1210
subst 1168 1170 390 1206 1211
+ 399 1140
+ 381 1213
+ 412 1146
+ 409 1215
= 1216 458
= 1215 1
+ 5 384
+ 380 1219
+ 64 1220
+ 1 1221
+ 17 1222
+ 17 1161
+ 408 1224
+ 407 1225
+ 5 1226
+ 96 1227
= 1228 1
+ 17 1221
+ 1 1230
+ 96 1226
+ 5 1232
= 1233 8
= 1232 1
+ 17 1220
+ 64 1236
+ 96 1225
+ 407 1238
= 1239 438
= 1238 1
+ 17 1219
+ 380 1242
+ 96 1224
+ 408 1244
= 1245 445
+ 96 25
+ 17 97
= 1247 1248
spec 820 5 821
spec 1249 384 1250
refl 1243
law 1252
subst 1246 1242 1155 1251 1253
spec 817 1219 822
subst 1241 1243 1156 1254 1255
refl 1237
law 1257
subst 1240 1236 1156 1256 1258
+ 96 438
+ 407 97
= 1260 1261
spec 820 64 821
spec 1262 1220 1263
subst 1235 1237 1157 1259 1264
refl 1231
law 1266
subst 1234 1230 1157 1265 1267
spec 820 1 821
spec 763 1221 1269
subst 1229 1231 1158 1268 1270
+ 398 1140
+ 17 1272
+ 411 1146
+ 96 1274
= 1275 97
= 1274 1
+ 5 383
+ 380 1278
+ 64 1279
+ 1 1280
+ 382 1281
+ 17 1160
+ 408 1283
+ 407 1284
+ 5 1285
+ 410 1286
= 1287 1
+ 382 1280
+ 1 1289
+ 410 1285
+ 5 1291
= 1292 8
= 1291 1
+ 382 1279
+ 64 1295
+ 410 1284
+ 407 1297
= 1298 438
= 1297 1
+ 382 1278
+ 380 1301
+ 410 1283
+ 408 1303
= 1304 445
+ 410 25
+ 17 471
= 1306 1307
+ 484 1
+ 5 1309
= 487 1310
all 1311
spec 34 382 211
spec 1312 5 1313
spec 1308 383 1314
refl 1302
law 1316
subst 1305 1301 1219 1315 1317
+ 410 445
+ 408 471
= 1319 1320
spec 1312 380 1313
spec 1321 1278 1322
subst 1300 1302 1220 1318 1323
refl 1296
law 1325
subst 1299 1295 1220 1324 1326
+ 410 438
+ 407 471
= 1328 1329
spec 1312 64 1313
spec 1330 1279 1331
subst 1294 1296 1221 1327 1332
refl 1290
law 1334
subst 1293 1289 1221 1333 1335
+ 410 8
+ 5 471
= 1337 1338
spec 1312 1 1313
spec 1339 1280 1340
subst 1288 1290 1222 1336 1341
+ 177 1140
+ 382 1343
+ 168 1146
+ 410 1345
= 1346 471
= 1345 1
+ 177 1139
+ 1 1349
+ 168 1145
+ 5 1351
= 1352 8
= 1351 1
+ 177 1138
+ 64 1355
+ 168 1144
+ 407 1357
= 1358 438
= 1357 1
+ 177 1137
+ 380 1361
+ 168 1143
+ 408 1363
= 1364 445
= 1363 1
+ 5 467
+ 17 469
= 1368 25
refl 1367
law 1370
subst 1369 467 383 477 1371
spec 691 96 692
subst 1366 1367 1278 1372 1373
refl 1362
law 1375
subst 1365 1361 1278 1374 1376
spec 700 1137 701
subst 1360 1362 1279 1377 1378
refl 1356
law 1380
subst 1359 1355 1279 1379 1381
spec 709 1138 710
subst 1354 1356 1280 1382 1383
refl 1350
law 1385
subst 1353 1349 1280 1384 1386
+ 168 8
= 1388 717
spec 672 1 673
spec 1389 1139 1390
subst 1348 1350 1281 1387 1391
refl 1344
law 1393
subst 1347 1343 1281 1392 1394
spec 483 1140 491
subst 1277 1344 1282 1395 1396
subst 1277 1282 1222 1342 1397
refl 1273
law 1399
subst 1276 1272 1222 1398 1400
spec 499 1140 506
subst 1218 1273 1223 1401 1402
subst 1218 1223 1158 1271 1403
refl 1214
law 1405
subst 1217 1213 1158 1404 1406
spec 514 1140 522
subst 1154 1214 1159 1407 1408
subst 1154 1159 390 1212 1409
refl 1150
law 1411
subst 1153 1149 390 1410 1412
+ 1142 1
+ 51 512
= 1414 1415
spec 589 400 590
spec 1416 1140 1417
subst 1148 1150 391 1413 1418
* 362 1
+ 5 1420
+ 1421 96
+ 1136 1422
+ 1142 377
= 1424 1414
= 377 1
+ 380 5
+ 64 1427
+ 1 1428
+ 1429 96
+ 408 17
+ 407 1431
+ 5 1432
+ 1433 177
= 1434 1
+ 1428 96
+ 1 1436
+ 1432 177
+ 5 1438
= 1439 8
= 1438 1
+ 1427 96
+ 64 1442
+ 1431 177
+ 407 1444
= 1445 438
+ 1431 1
= 1447 760
spec 548 5 549
spec 1448 96 1449
refl 1443
law 1451
subst 1446 1442 1138 1450 1452
+ 1432 1
+ 407 1447
= 1454 1455
spec 564 1427 565
spec 1456 96 1457
subst 1441 1443 1139 1453 1458
refl 1437
law 1460
subst 1440 1436 1139 1459 1461
+ 1433 1
+ 5 1454
= 1463 1464
spec 22 1428 575
spec 1465 96 1466
subst 1435 1437 1140 1462 1467
= 377 594
= 376 1
+ 64 380
+ 1 1471
+ 5 1472
+ 407 408
+ 5 1474
+ 17 1475
= 1476 1
+ 5 1471
+ 1 1478
+ 17 1474
+ 5 1480
= 1481 8
= 1480 1
+ 5 380
+ 64 1484
+ 17 408
+ 407 1486
= 1487 438
= 25 42
spec 15 5 211
spec 1489 380 1490
refl 1485
law 1492
subst 1488 1484 1427 1491 1493
spec 888 380 889
subst 1483 1485 1428 1494 1495
refl 1479
law 1497
subst 1482 1478 1428 1496 1498
spec 764 1 765
spec 32 1471 1500
subst 1477 1479 1429 1499 1501
= 376 25
= 375 1
* 598 1
* 602 5
= 1506 1
* 597 1
+ 55 1508
* 601 5
+ 967 1510
= 1511 1
+ 1 1508
+ 5 1510
= 1514 8
= 1510 1
+ 59 70
+ 69 836
= 1518 1
+ 64 70
+ 407 836
= 1521 438
refl 1520
law 1523
subst 1522 70 380 844 1524
+ 1 836
= 1518 1526
refl 1517
law 1528
subst 1527 59 64 907 1529
subst 1519 1520 1471 1525 1530
spec 939 1 945
subst 1516 1517 1471 1531 1532
refl 1513
law 1534
subst 1515 1508 1471 1533 1535
+ 1 1510
= 1511 1537
refl 1509
law 1539
subst 1538 55 1 980 1540
subst 1512 1513 1472 1536 1541
spec 1015 1 1021
subst 1507 1509 1472 1542 1543
= 375 64
refl 1420
law 1546
subst 1545 362 598 1125 1547
subst 1504 1505 1472 1544 1548
refl 1421
law 1550
subst 1503 1420 1472 1549 1551
subst 1470 1473 1429 1502 1552
refl 1422
law 1554
subst 1469 1421 1429 1553 1555
subst 1426 1430 1140 1468 1556
refl 1423
law 1558
subst 1425 1422 1140 1557 1559
+ 1 377
= 378 1561
* 362 177
+ 1563 17
s 1564
= 374 1
+ 400 51
+ 413 51
= 1568 1
+ 51 399
+ 381 1570
+ 409 425
+ 51 458
= 1572 1573
spec 779 51 780
spec 1574 399 1575
+ 399 51
+ 381 1577
+ 412 51
+ 409 1579
= 1580 458
= 1579 1
+ 51 398
+ 17 1583
+ 96 425
= 1585 1095
spec 820 51 821
spec 1586 398 1587
+ 398 51
+ 17 1589
+ 411 51
+ 96 1591
= 1592 97
= 1591 1
+ 382 1029
+ 410 425
+ 51 471
= 1596 1597
spec 1312 51 1313
spec 1598 177 1599
+ 382 1050
+ 410 1052
= 1602 471
refl 1601
law 1604
subst 1603 1050 1029 1051 1605
spec 483 51 491
subst 1594 1601 1595 1606 1607
subst 1594 1595 1583 1600 1608
refl 1590
law 1610
subst 1593 1589 1583 1609 1611
spec 499 51 506
subst 1582 1590 1584 1612 1613
subst 1582 1584 1570 1588 1614
refl 1578
law 1616
subst 1581 1577 1570 1615 1617
spec 514 51 522
subst 1569 1578 1571 1618 1619
subst 1569 1571 1136 1576 1620
s 400
= 1 1568
+ 400 0
s 1624
+ 413 0
s 1626
= 1627 146
add0 400
law 1629
refl 1625
law 1631
subst 1628 1624 400 1630 1632
addS 400 0
law 1634
subst 1569 1625 1622 1633 1635
refl 1567
law 1637
subst 1623 1567 1622 1636 1638
= 374 146
= 373 1
+ 381 398
+ 1642 17
+ 409 411
+ 1644 96
= 1645 1
+ 398 17
+ 381 1647
+ 411 96
+ 409 1649
= 1650 458
= 1649 1
+ 382 1143
+ 410 97
+ 96 471
= 1654 1655
spec 1312 17 1313
spec 1656 177 1657
+ 177 17
+ 382 1659
+ 168 96
+ 410 1661
= 1662 471
spec 475 17 476
refl 1660
law 1665
subst 1663 1659 1143 1664 1666
spec 483 17 491
subst 1652 1660 1653 1667 1668
subst 1652 1653 399 1658 1669
refl 1648
law 1671
subst 1651 1647 399 1670 1672
+ 1644 1
+ 409 481
= 1674 1675
spec 520 398 521
spec 1676 17 1677
subst 1646 1648 400 1673 1678
= 373 229
= 372 1
* 598 177
* 602 168
= 1683 1
+ 381 382
+ 177 1685
+ 409 410
+ 168 1687
= 1688 1
+ 381 656
+ 409 658
= 1691 458
refl 1690
law 1693
subst 1692 656 398 661 1694
spec 682 382 683
subst 1689 1690 1642 1695 1696
* 597 177
+ 965 1698
* 601 168
+ 968 1700
= 1701 1
+ 177 1698
+ 168 1700
= 1704 473
spec 939 177 945
refl 1703
law 1707
subst 1705 1698 1685 1706 1708
+ 1 1700
= 1701 1710
refl 1699
law 1712
subst 1711 965 177 974 1713
subst 1702 1703 1686 1709 1714
spec 1015 177 1021
subst 1684 1699 1686 1715 1716
subst 1684 1686 1642 1697 1717
= 372 353
refl 1563
law 1720
subst 1719 362 598 1125 1721
subst 1681 1682 1642 1718 1722
refl 1564
law 1724
subst 1680 1563 1642 1723 1725
subst 1641 1643 400 1679 1726
refl 1565
law 1728
subst 1640 1564 400 1727 1729
subst 1566 1622 1567 1639 1730
subst 1566 1567 1136 1621 1731
+ 1565 1422
refl 1733
law 1734
subst 1562 1565 1136 1732 1735
subst 379 1423 1141 1560 1736
subst 379 1141 391 1419 1737
subst 379 391 393 1135 1738
subst 361 362 287 371 1739
subst 342 315 168 352 1740
mp 334 335 1741
intro 1742
mp 329 211 1743
intro 1744
gen 1745
mp 318 211 1746
intro 1747
dne 1748
mp 313 211 1749
intro 1750
gen 1751
mp 175 211 1752
intro 1753
dne 1754
mp 285 307 1755
intro 1756
= 260 5
imp 1758 83
all 1759
imp 1760 83
= 96 1
imp 1762 83
= 315 5
imp 1764 83
all 1765
imp 1766 83
imp 1763 1767
imp 1761 1768
spec 163 17 211
spec 1769 96 1770
mp 269 1771 211
mp 271 1772 211
mp 277 1757 1773
intro 1774
subst 244 17 96 211 250
mp 183 211 1776
intro 1777
mp 271 1775 1778
intro 1779
= 473 5
imp 1781 83
all 1782
imp 1783 83
imp 1784 83
= 8 168
imp 1786 83
all 1787
imp 1788 83
imp 1785 1789
spec 159 96 211
spec 1790 17 1791
mp 265 1792 211
mp 269 1780 1793
mp 83 211 1794
intro 1795
= 315 96
imp 1797 83
all 1798
imp 1799 83
s 238
+ 1801 1
= 1802 279
imp 1803 83
all 1804
imp 1805 83
s 309
+ 1807 1
= 1808 5
imp 1809 83
all 1810
imp 1811 83
imp 239 83
imp 1812 1813
spec 142 179 211
spec 1814 181 1815
mp 1806 1816 211
mp 182 1817 211
intro 1818
= 1808 289
imp 1820 83
all 1821
imp 1822 83
+ 344 1
= 1824 177
imp 1825 83
all 1826
s 325
+ 1828 1
= 1829 321
imp 1830 83
all 1831
imp 1832 83
+ 331 17
+ 1807 1834
= 1835 289
spec 1831 1834 211
+ 337 96
+ 1828 1838
+ 340 96
= 1839 1840
= 1 168
s 287
+ 1843 5
= 1 1844
refl 1824
law 1846
subst 1845 1824 177 211 1847
refl 177
law 1849
subst 1842 177 1824 1848 1850
* 1 287
+ 1852 177
s 1853
+ 356 96
+ 1854 1855
* 1 1844
+ 1857 96
= 1856 1858
+ 272 5
+ 314 17
= 1 1861
refl 1860
law 1863
subst 1862 1860 287 211 1864
subst 363 287 1860 1865 370
* 1861 287
+ 1867 177
s 1868
* 1861 5
+ 17 1870
+ 1871 96
+ 1869 1872
= 1873 1
* 5 168
+ 17 412
+ 1875 1876
+ 5 1877
+ 841 1878
+ 64 1879
+ 1 1880
+ 51 1881
* 1860 1824
+ 1883 17
* 1861 1844
+ 1885 96
= 1 1886
= 1886 1
+ 1875 412
+ 5 1889
+ 841 1890
+ 64 1891
+ 1 1892
+ 51 1893
+ 1894 17
* 17 287
+ 484 287
+ 177 1897
+ 1896 1898
+ 17 1899
+ 381 1900
+ 407 1901
+ 5 1902
+ 51 1903
+ 1904 96
= 1905 1
+ 1893 17
+ 51 1907
+ 1903 96
+ 51 1909
= 1910 425
= 1909 1
+ 1892 17
+ 1 1913
+ 1902 96
+ 5 1915
= 1916 8
= 1915 1
+ 1891 17
+ 64 1919
+ 1901 96
+ 407 1921
= 1922 438
= 1921 1
+ 1890 17
+ 841 1925
+ 1900 96
+ 381 1927
+ 381 1
= 1928 1929
= 1927 1
+ 1889 17
+ 5 1932
+ 1899 96
+ 17 1934
= 1935 25
= 1934 1
+ 412 17
+ 1875 1938
+ 1898 96
+ 1896 1940
+ 1896 1
= 1941 1942
= 1940 1
+ 17 411
+ 96 1945
+ 177 97
+ 96 260
= 1947 1948
all 1389
spec 34 96 211
spec 1950 17 1951
spec 1949 411 1952
+ 411 17
+ 96 1954
+ 1897 96
+ 177 1956
= 1957 260
= 1956 1
+ 17 168
+ 410 1960
+ 484 97
+ 96 1309
= 1962 1963
* 168 319
+ 1965 8
+ 1965 1
+ 5 1967
= 1966 1968
all 1969
spec 34 410 211
spec 1970 17 1971
spec 1964 168 1972
+ 168 17
+ 410 1974
+ 287 96
+ 484 1976
= 1977 1309
+ 1 287
= 669 1979
spec 15 168 211
spec 1980 17 1981
refl 1975
law 1983
subst 1978 1974 1960 1982 1984
+ 1897 1
+ 484 669
= 1986 1987
+ 1965 5
+ 1989 1
= 1990 1966
all 1991
spec 23 410 211
spec 1992 168 1993
spec 1988 17 1994
subst 1959 1975 1961 1985 1995
subst 1959 1961 1945 1973 1996
refl 1955
law 1998
subst 1958 1954 1945 1997 1999
+ 1898 1
+ 177 1986
= 2001 2002
+ 1035 1
= 2004 1388
all 2005
spec 23 96 211
spec 2006 411 2007
spec 2003 17 2008
subst 1944 1955 1946 2000 2009
subst 1944 1946 1876 1953 2010
refl 1939
law 2012
subst 1943 1938 1876 2011 2013
+ 1899 1
+ 1896 2001
= 2015 2016
* 96 319
+ 2018 5
+ 2019 1
+ 2018 8
= 2020 2021
all 2022
spec 23 1875 211
spec 2023 412 2024
spec 2017 17 2025
subst 1937 1939 1877 2014 2026
refl 1933
law 2028
subst 1936 1932 1877 2027 2029
+ 1900 1
+ 17 2015
= 2031 2032
spec 533 1889 534
spec 2033 17 2034
subst 1931 1933 1878 2030 2035
refl 1926
law 2037
subst 1930 1925 1878 2036 2038
+ 1901 1
+ 381 2031
= 2040 2041
+ 409 5
+ 2043 1
= 2044 1207
all 2045
spec 23 841 211
spec 2046 1890 2047
spec 2042 17 2048
subst 1924 1926 1879 2039 2049
refl 1920
law 2051
subst 1923 1919 1879 2050 2052
+ 1902 1
+ 407 2040
= 2054 2055
spec 564 1891 565
spec 2056 17 2057
subst 1918 1920 1880 2053 2058
refl 1914
law 2060
subst 1917 1913 1880 2059 2061
+ 1903 1
+ 5 2054
= 2063 2064
spec 22 1892 575
spec 2065 17 2066
subst 1912 1914 1881 2062 2067
refl 1908
law 2069
subst 1911 1907 1881 2068 2070
+ 1904 1
+ 51 2063
= 2072 2073
spec 589 1893 590
spec 2074 17 2075
subst 1906 1908 1882 2071 2076
= 1886 229
= 1885 1
+ 51 1137
+ 51 474
* 2080 2081
+ 51 1143
+ 5 287
+ 51 2084
* 2083 2085
= 2086 1
+ 1875 613
+ 5 2088
+ 841 2089
+ 64 2090
+ 2081 2091
+ 177 484
+ 1896 2093
+ 17 2094
+ 381 2095
+ 407 2096
+ 2085 2097
= 2098 1
+ 474 2091
+ 51 2100
+ 2084 2097
+ 51 2102
= 2103 425
= 2102 1
+ 168 2091
+ 1 2106
+ 287 2097
+ 5 2108
= 2109 8
= 2108 1
+ 168 2090
+ 64 2112
+ 287 2096
+ 407 2114
= 2115 438
= 2114 1
+ 168 2089
+ 841 2118
+ 287 2095
+ 381 2120
= 2121 1929
= 2120 1
+ 168 2088
+ 5 2124
+ 287 2094
+ 17 2126
= 2127 25
= 2126 1
+ 1875 652
+ 287 2093
+ 1896 2131
= 2132 1942
= 2131 1
+ 287 484
+ 177 2135
= 2136 260
spec 1980 410 1981
refl 659
law 2139
subst 2137 658 411 2138 2140
+ 287 260
+ 177 669
= 2142 2143
+ 319 8
+ 319 1
+ 5 2146
= 2145 2147
all 2148
spec 34 168 211
spec 2149 96 2150
spec 2144 410 2151
subst 2134 659 412 2141 2152
refl 2130
law 2154
subst 2133 652 412 2153 2155
+ 287 1942
+ 1896 669
= 2157 2158
spec 2149 1875 2150
spec 2159 613 2160
subst 2129 2130 1889 2156 2161
refl 2125
law 2163
subst 2128 2124 1889 2162 2164
+ 287 25
+ 17 669
= 2166 2167
spec 2149 5 2150
spec 2168 2088 2169
subst 2123 2125 1890 2165 2170
refl 2119
law 2172
subst 2122 2118 1890 2171 2173
+ 287 1929
+ 381 669
= 2175 2176
spec 2149 841 2150
spec 2177 2089 2178
subst 2117 2119 1891 2174 2179
refl 2113
law 2181
subst 2116 2112 1891 2180 2182
+ 287 438
+ 407 669
= 2184 2185
spec 2149 64 2150
spec 2186 2090 2187
subst 2111 2113 1892 2183 2188
refl 2107
law 2190
subst 2110 2106 1892 2189 2191
+ 2084 1
= 2193 670
spec 22 168 575
spec 2194 2091 2195
subst 2105 2107 1893 2192 2196
refl 2101
law 2198
subst 2104 2100 1893 2197 2199
+ 2085 1
+ 51 2193
= 2201 2202
spec 589 474 590
spec 2203 2091 2204
subst 2099 2101 1894 2200 2205
* 51 2081
* 1137 2081
+ 2207 2208
* 51 2085
* 1143 2085
+ 2210 2211
= 2212 1
+ 2081 2208
+ 2085 2211
= 2215 2201
= 2211 1
+ 5 1875
+ 64 2218
+ 841 613
+ 2219 2220
+ 17 1896
+ 407 2222
+ 381 2093
+ 2223 2224
= 2225 1
+ 2218 2220
+ 64 2227
+ 2222 2224
+ 407 2229
= 2230 438
= 2229 1
+ 841 2088
+ 5 2233
+ 17 1929
+ 381 25
= 2235 2236
spec 764 841 765
spec 2237 2088 2238
+ 1875 2220
+ 5 2240
+ 1896 2224
+ 17 2242
= 2243 25
+ 1896 1929
+ 381 1942
= 2245 2246
+ 2018 1
+ 5 2248
= 2021 2249
all 2250
spec 34 1875 211
spec 2251 841 2252
spec 2247 613 2253
refl 2241
law 2255
subst 2244 2240 2233 2254 2256
+ 2222 1
+ 17 1942
= 2258 2259
spec 533 1875 534
spec 2260 2220 2261
subst 2232 2241 2234 2257 2262
subst 2232 2234 2090 2239 2263
refl 2228
law 2265
subst 2231 2227 2090 2264 2266
+ 2223 1
+ 407 2258
= 2268 2269
spec 564 2218 565
spec 2270 2220 2271
subst 2226 2228 2091 2267 2272
* 5 2081
* 96 2081
+ 2274 2275
* 17 2085
* 177 2085
+ 2277 2278
= 2279 1
+ 2219 2275
+ 2223 2278
= 2282 2268
= 2278 1
+ 841 410
+ 96 2285
+ 177 1929
+ 381 260
= 2287 2288
spec 1950 841 1951
spec 2289 410 2290
* 96 474
+ 827 2292
* 177 51
* 177 2084
+ 2294 2295
= 2296 1
+ 96 2292
+ 177 2295
= 2299 260
= 2295 1
+ 840 410
+ 852 484
+ 1 484
= 2303 2304
* 1 177
= 853 2306
spec 66 96 211
spec 2307 1 2308
refl 2302
law 2310
subst 2305 840 841 2309 2311
* 168 8
* 168 5
+ 2314 240
= 2313 2315
all 2316
spec 74 96 211
spec 2317 1 2318
spec 855 168 2319
subst 2301 2302 2285 2312 2320
refl 2298
law 2322
subst 2300 2292 2285 2321 2323
+ 1 2295
= 2296 2325
spec 53 96 211
refl 2293
law 2328
subst 2326 827 96 2327 2329
subst 2297 2298 2286 2324 2330
* 177 425
+ 2294 853
= 2332 2333
spec 2317 51 2318
spec 2334 474 2335
subst 2284 2293 2286 2331 2336
subst 2284 2286 2220 2291 2337
refl 2281
law 2339
subst 2283 2275 2220 2338 2340
+ 1 2278
= 2279 2342
= 2277 1
+ 64 1875
+ 5 2345
spec 888 1875 889
* 5 474
+ 891 2348
* 17 2084
+ 824 2350
= 2351 1
+ 5 2348
+ 17 2350
= 2354 25
= 2350 1
+ 59 1875
+ 69 1896
+ 1 1896
= 2358 2359
refl 2357
law 2361
subst 2360 59 64 907 2362
spec 72 168 913
subst 2356 2357 2345 2363 2364
refl 2353
law 2366
subst 2355 2348 2345 2365 2367
+ 1 2350
= 2351 2369
refl 2349
law 2371
subst 2370 891 5 921 2372
subst 2352 2353 2346 2368 2373
spec 928 474 929
subst 2344 2349 2346 2374 2375
subst 2344 2346 2219 2347 2376
refl 2276
law 2378
subst 2343 2274 2219 2377 2379
subst 2280 2281 2221 2341 2380
* 1143 1
+ 70 853
= 2382 2383
spec 943 96 944
spec 2384 2081 2385
subst 2217 2276 2221 2381 2386
subst 2217 2221 2091 2273 2387
refl 2214
law 2389
subst 2216 2208 2091 2388 2390
+ 1 2211
= 2212 2392
= 2210 1
* 51 474
+ 955 2395
* 51 2084
+ 955 2397
= 2398 1
+ 51 2395
+ 51 2397
= 2401 425
= 2397 1
+ 55 968
* 51 287
+ 967 2405
= 2406 1
+ 5 2405
= 2408 8
spec 56 168 211
refl 978
law 2411
subst 2409 968 168 2410 2412
+ 1 2405
= 2406 2414
refl 2404
law 2416
subst 2415 55 1 980 2417
subst 2407 978 474 2413 2418
spec 987 168 990
subst 2403 2404 474 2419 2420
refl 2400
law 2422
subst 2402 2395 474 2421 2423
+ 1 2397
= 2398 2425
refl 2396
law 2427
subst 2426 955 51 998 2428
subst 2399 2400 2081 2424 2429
spec 1005 474 1006
subst 2394 2396 2081 2430 2431
refl 2209
law 2433
subst 2393 2207 2081 2432 2434
subst 2213 2214 2092 2391 2435
* 2083 1
+ 55 2382
= 2437 2438
spec 1019 1137 1020
spec 2439 2081 2440
subst 2087 2209 2092 2436 2441
subst 2087 2092 1894 2206 2442
* 2080 1824
* 2083 1844
= 2445 2437
= 1844 1
+ 51 287
+ 2448 5
= 2449 1
+ 287 5
+ 51 2451
= 2452 425
spec 1980 1 1981
refl 1043
law 2455
subst 2453 473 474 2454 2456
+ 2448 1
+ 51 669
= 2458 2459
spec 589 168 590
spec 2460 1 2461
subst 2450 1043 2081 2457 2462
= 1844 13
= 1843 1
spec 1980 51 1981
+ 287 51
= 1 2467
= 2467 1
+ 287 0
s 2470
= 2471 146
add0 168
law 2473
refl 1058
law 2475
subst 2472 1057 168 2474 2476
addS 168 0
law 2478
subst 2469 1058 344 2477 2479
refl 1052
law 2481
subst 2468 1052 344 2480 2482
subst 2465 1052 1031 2466 2483
subst 2464 344 1031 2484 1847
subst 2447 1042 2081 2463 2485
refl 2444
law 2487
subst 2446 1824 2081 2486 2488
= 1885 1857
= 1861 1
+ 1081 5
+ 1029 17
= 2493 1
+ 51 111
+ 51 1659
= 2496 425
= 260 594
spec 15 96 211
spec 2498 5 2499
refl 2495
law 2501
subst 2497 111 1137 2500 2502
= 1030 1034
spec 589 96 590
spec 2504 5 2505
subst 2494 2495 2080 2503 2506
= 1861 42
= 314 1
spec 2498 51 2499
= 1 1050
= 1050 1
= 1056 146
add0 96
law 2514
refl 1110
law 2516
subst 2513 1109 96 2515 2517
addS 96 0
law 2519
subst 2512 1110 272 2518 2520
refl 1104
law 2522
subst 2511 1104 272 2521 2523
subst 2509 1104 1081 2510 2524
subst 2508 272 1081 2525 1864
subst 2491 2492 2080 2507 2526
refl 1883
law 2528
subst 2490 1860 2080 2527 2529
subst 2079 2444 2082 2489 2530
subst 2079 2082 1894 2443 2531
refl 1884
law 2533
subst 2078 1883 1894 2532 2534
subst 1888 1895 1882 2077 2535
subst 1887 1884 1882 2536 2534
+ 51 1889
+ 841 597
+ 64 2539
+ 1 2540
+ 2538 2541
+ 51 1899
+ 381 601
+ 407 2544
+ 5 2545
+ 2543 2546
= 2547 1
+ 1889 2541
+ 51 2549
+ 1899 2546
+ 51 2551
= 2552 425
= 2551 1
+ 5 1876
+ 841 2555
+ 64 2556
+ 1 2557
+ 1875 2558
+ 96 1898
+ 17 2560
+ 381 2561
+ 407 2562
+ 5 2563
+ 1896 2564
= 2565 1
+ 1875 2557
+ 1 2567
+ 1896 2563
+ 5 2569
= 2570 8
= 2569 1
+ 1875 2556
+ 64 2573
+ 1896 2562
+ 407 2575
= 2576 438
= 2575 1
+ 1875 2555
+ 841 2579
+ 1896 2561
+ 381 2581
= 2582 1929
+ 1896 25
= 2584 2259
spec 2251 5 2252
spec 2585 1876 2586
refl 2580
law 2588
subst 2583 2579 1878 2587 2589
spec 2247 2555 2253
subst 2578 2580 1879 2590 2591
refl 2574
law 2593
subst 2577 2573 1879 2592 2594
+ 1896 438
+ 407 1942
= 2596 2597
spec 2251 64 2252
spec 2598 2556 2599
subst 2572 2574 1880 2595 2600
refl 2568
law 2602
subst 2571 2567 1880 2601 2603
+ 1896 8
+ 5 1942
= 2605 2606
spec 2251 1 2252
spec 2607 2557 2608
subst 2566 2568 1881 2604 2609
+ 412 2541
+ 1875 2611
+ 1898 2546
+ 1896 2613
= 2614 1942
= 2613 1
+ 5 1945
+ 841 2617
+ 64 2618
+ 1 2619
+ 96 2620
+ 96 1897
+ 17 2622
+ 381 2623
+ 407 2624
+ 5 2625
+ 177 2626
= 2627 1
+ 96 2619
+ 1 2629
+ 177 2625
+ 5 2631
= 2632 8
= 2631 1
+ 96 2618
+ 64 2635
+ 177 2624
+ 407 2637
= 2638 438
= 2637 1
+ 96 2617
+ 841 2641
+ 177 2623
+ 381 2643
= 2644 1929
= 2643 1
+ 5 1946
+ 177 2622
+ 17 2648
= 2649 25
refl 2647
law 2651
subst 2650 1946 1876 1953 2652
+ 177 25
+ 17 260
= 2654 2655
spec 1950 5 1951
spec 2656 1945 2657
subst 2646 2647 2555 2653 2658
refl 2642
law 2660
subst 2645 2641 2555 2659 2661
spec 2289 2617 2290
subst 2640 2642 2556 2662 2663
refl 2636
law 2665
subst 2639 2635 2556 2664 2666
+ 177 438
+ 407 260
= 2668 2669
spec 1950 64 1951
spec 2670 2618 2671
subst 2634 2636 2557 2667 2672
refl 2630
law 2674
subst 2633 2629 2557 2673 2675
spec 1950 1 1951
spec 819 2619 2677
subst 2628 2630 2558 2676 2678
+ 411 2541
+ 96 2680
+ 1897 2546
+ 177 2682
= 2683 260
= 2682 1
+ 5 1960
+ 841 2686
+ 64 2687
+ 1 2688
+ 410 2689
+ 96 287
+ 17 2691
+ 381 2692
+ 407 2693
+ 5 2694
+ 484 2695
= 2696 1
+ 410 2688
+ 1 2698
+ 484 2694
+ 5 2700
= 2701 8
= 2700 1
+ 410 2687
+ 64 2704
+ 484 2693
+ 407 2706
= 2707 438
= 2706 1
+ 410 2686
+ 841 2710
+ 484 2692
+ 381 2712
= 2713 1929
= 2712 1
+ 5 1961
+ 484 2691
+ 17 2717
= 2718 25
refl 2716
law 2720
subst 2719 1961 1945 1973 2721
+ 484 25
+ 17 1309
= 2723 2724
spec 1970 5 1971
spec 2725 1960 2726
subst 2715 2716 2617 2722 2727
refl 2711
law 2729
subst 2714 2710 2617 2728 2730
+ 484 1929
+ 381 1309
= 2732 2733
spec 1970 841 1971
spec 2734 2686 2735
subst 2709 2711 2618 2731 2736
refl 2705
law 2738
subst 2708 2704 2618 2737 2739
+ 484 438
+ 407 1309
= 2741 2742
spec 1970 64 1971
spec 2743 2687 2744
subst 2703 2705 2619 2740 2745
refl 2699
law 2747
subst 2702 2698 2619 2746 2748
spec 1970 1 1971
spec 1311 2688 2750
subst 2697 2699 2620 2749 2751
+ 168 2541
+ 410 2753
+ 287 2546
+ 484 2755
= 2756 1309
= 2755 1
+ 168 2540
+ 1 2759
+ 287 2545
+ 5 2761
= 2762 8
= 2761 1
+ 168 2539
+ 64 2765
+ 287 2544
+ 407 2767
= 2768 438
= 2767 1
+ 168 597
+ 841 2771
+ 287 601
+ 381 2773
= 2774 1929
= 2773 1
+ 5 1974
+ 17 1976
= 2778 25
refl 2777
law 2780
subst 2779 1974 1960 1982 2781
spec 2168 17 2169
subst 2776 2777 2686 2782 2783
refl 2772
law 2785
subst 2775 2771 2686 2784 2786
spec 2177 597 2178
subst 2770 2772 2687 2787 2788
refl 2766
law 2790
subst 2769 2765 2687 2789 2791
spec 2186 2539 2187
subst 2764 2766 2688 2792 2793
refl 2760
law 2795
subst 2763 2759 2688 2794 2796
spec 2149 1 2150
spec 671 2540 2798
subst 2758 2760 2689 2797 2799
refl 2754
law 2801
subst 2757 2753 2689 2800 2802
spec 1988 2541 1994
subst 2685 2754 2690 2803 2804
subst 2685 2690 2620 2752 2805
refl 2681
law 2807
subst 2684 2680 2620 2806 2808
spec 2003 2541 2008
subst 2616 2681 2621 2809 2810
subst 2616 2621 2558 2679 2811
refl 2612
law 2813
subst 2615 2611 2558 2812 2814
spec 2017 2541 2025
subst 2554 2612 2559 2815 2816
subst 2554 2559 1881 2610 2817
refl 2550
law 2819
subst 2553 2549 1881 2818 2820
+ 2543 1
+ 51 2015
= 2822 2823
spec 589 1889 590
spec 2824 2541 2825
subst 2548 2550 1882 2821 2826
* 1860 1
+ 5 2828
+ 2829 17
+ 2538 2830
+ 2543 1872
= 2832 2822
= 1872 1
+ 841 5
+ 64 2835
+ 1 2836
+ 2837 17
+ 381 17
+ 407 2839
+ 5 2840
+ 2841 96
= 2842 1
+ 2836 17
+ 1 2844
+ 2840 96
+ 5 2846
= 2847 8
= 2846 1
+ 2835 17
+ 64 2850
+ 2839 96
+ 407 2852
= 2853 438
+ 2839 1
= 2855 2236
spec 2046 5 2047
spec 2856 17 2857
refl 2851
law 2859
subst 2854 2850 2539 2858 2860
+ 2840 1
+ 407 2855
= 2862 2863
spec 564 2835 565
spec 2864 17 2865
subst 2849 2851 2540 2861 2866
refl 2845
law 2868
subst 2848 2844 2540 2867 2869
+ 2841 1
+ 5 2862
= 2871 2872
spec 22 2836 575
spec 2873 17 2874
subst 2843 2845 2541 2870 2875
= 1872 229
= 1871 1
+ 64 841
+ 1 2879
+ 5 2880
+ 407 381
+ 5 2882
+ 17 2883
= 2884 1
+ 5 2879
+ 1 2886
+ 17 2882
+ 5 2888
= 2889 8
= 2888 1
+ 5 841
+ 64 2892
+ 17 381
+ 407 2894
= 2895 438
spec 1489 841 1490
refl 2893
law 2898
subst 2896 2892 2835 2897 2899
spec 888 841 889
subst 2891 2893 2836 2900 2901
refl 2887
law 2903
subst 2890 2886 2836 2902 2904
spec 32 2879 1500
subst 2885 2887 2837 2905 2906
= 1871 25
= 1870 1
* 2080 1
* 2083 5
= 2911 1
* 1137 1
+ 55 2913
* 1143 5
+ 967 2915
= 2916 1
+ 1 2913
+ 5 2915
= 2919 8
= 2915 1
+ 59 840
+ 69 852
= 2923 1
+ 64 840
+ 407 852
= 2926 438
refl 2925
law 2928
subst 2927 840 841 2309 2929
+ 1 852
= 2923 2931
refl 2922
law 2933
subst 2932 59 64 907 2934
subst 2924 2925 2879 2930 2935
spec 2384 1 2385
subst 2921 2922 2879 2936 2937
refl 2918
law 2939
subst 2920 2913 2879 2938 2940
+ 1 2915
= 2916 2942
refl 2914
law 2944
subst 2943 55 1 980 2945
subst 2917 2918 2880 2941 2946
spec 2439 1 2440
subst 2912 2914 2880 2947 2948
= 1870 64
refl 2828
law 2951
subst 2950 1860 2080 2527 2952
subst 2909 2910 2880 2949 2953
refl 2829
law 2955
subst 2908 2828 2880 2954 2956
subst 2878 2881 2837 2907 2957
refl 2830
law 2959
subst 2877 2829 2837 2958 2960
subst 2834 2838 2541 2876 2961
refl 2831
law 2963
subst 2833 2830 2541 2962 2964
+ 1 1872
= 1873 2966
* 1860 168
+ 2968 96
s 2969
= 1869 1
+ 1889 51
+ 1899 51
= 2973 1
+ 51 412
+ 1875 2975
+ 1896 425
+ 51 1942
= 2977 2978
spec 2251 51 2252
spec 2979 412 2980
+ 1875 1579
+ 1898 51
+ 1896 2983
= 2984 1942
= 2983 1
+ 51 411
+ 96 2987
+ 177 425
= 2989 1034
spec 1950 51 1951
spec 2990 411 2991
+ 1897 51
+ 177 2993
= 2994 260
= 2993 1
+ 410 1031
+ 484 425
+ 51 1309
= 2998 2999
spec 1970 51 1971
spec 3000 168 3001
+ 484 2467
= 3003 1309
refl 1602
law 3005
subst 3004 1052 1031 2466 3006
spec 1988 51 1994
subst 2996 1602 2997 3007 3008
subst 2996 2997 2987 3002 3009
refl 1592
law 3011
subst 2995 1591 2987 3010 3012
spec 2003 51 2008
subst 2986 1592 2988 3013 3014
subst 2986 2988 2975 2992 3015
refl 2982
law 3017
subst 2985 1579 2975 3016 3018
spec 2017 51 2025
subst 2974 2982 2976 3019 3020
subst 2974 2976 2538 2981 3021
s 1889
= 1 2973
+ 1889 0
s 3025
+ 1899 0
s 3027
= 3028 146
add0 1889
law 3030
refl 3026
law 3032
subst 3029 3025 1889 3031 3033
addS 1889 0
law 3035
subst 2974 3026 3023 3034 3036
refl 2972
law 3038
subst 3024 2972 3023 3037 3039
= 1869 146
= 1868 1
+ 1875 411
+ 3043 96
+ 1896 1897
+ 3045 177
= 3046 1
+ 1875 1649
+ 1897 177
+ 1896 3049
= 3050 1942
= 3049 1
+ 96 168
+ 410 3053
+ 484 260
+ 177 1309
= 3055 3056
spec 1970 96 1971
spec 3057 168 3058
+ 287 177
+ 484 3060
= 3061 1309
spec 1980 96 1981
refl 1662
law 3064
subst 3062 1661 3053 3063 3065
spec 1988 96 1994
subst 3052 1662 3054 3066 3067
subst 3052 3054 412 3059 3068
refl 3048
law 3070
subst 3051 1649 412 3069 3071
+ 3045 1
+ 1896 1986
= 3073 3074
spec 2023 411 2024
spec 3075 96 3076
subst 3047 3048 1889 3072 3077
= 1868 594
= 1867 1
* 2080 168
* 2083 287
= 3082 1
+ 1875 410
+ 168 3084
+ 1896 484
+ 287 3086
= 3087 1
+ 1875 658
+ 1896 2135
= 3090 1942
refl 3089
law 3092
subst 3091 658 411 2138 3093
spec 2159 410 2160
subst 3088 3089 3043 3094 3095
* 1137 168
+ 968 3097
* 1143 287
+ 2405 3099
= 3100 1
+ 168 3097
+ 287 3099
= 3103 669
spec 2384 168 2385
refl 3102
law 3106
subst 3104 3097 3084 3105 3107
+ 1 3099
= 3100 3109
refl 3098
law 3111
subst 3110 968 168 2410 3112
subst 3101 3102 3085 3108 3113
spec 2439 168 2440
subst 3083 3098 3085 3114 3115
subst 3083 3085 3043 3096 3116
= 1867 1852
refl 2968
law 3119
subst 3118 1860 2080 2527 3120
subst 3080 3081 3043 3117 3121
refl 2969
law 3123
subst 3079 2968 3043 3122 3124
subst 3042 3044 1889 3078 3125
refl 2970
law 3127
subst 3041 2969 1889 3126 3128
subst 2971 3023 2972 3040 3129
subst 2971 2972 2538 3022 3130
+ 2970 2830
refl 3132
law 3133
subst 2967 2970 2538 3131 3134
subst 1874 2831 2542 2965 3135
subst 1874 2542 1882 2827 3136
subst 1874 1882 1884 2537 3137
subst 1859 1860 287 1866 3138
subst 1841 1824 177 1851 3139
mp 1836 1837 3140
intro 3141
mp 1833 211 3142
intro 3143
gen 3144
mp 1827 211 3145
intro 3146
dne 3147
mp 1823 211 3148
intro 3149
gen 3150
mp 171 211 3151
intro 3152
dne 3153
mp 1806 1819 3154
intro 3155
imp 183 83
= 177 1
imp 3158 83
= 1824 5
imp 3160 83
all 3161
imp 3162 83
imp 3159 3163
imp 1784 3164
spec 163 96 211
spec 3165 17 3166
mp 264 3167 211
mp 3157 3168 211
mp 1800 3156 3169
mp 83 211 3170
intro 3171
mp 265 1796 3172
intro 3173
dne 3174
intro 3175
dne 3176
mp 183 259 3177
intro 3178
mp 186 211 3179
+ 240 17
= 3181 279
+ 278 1
= 3183 279
= 1 17
refl 5
law 3186
subst 3185 5 1 211 3187
refl 181
law 3189
subst 3184 1 5 3188 3190
subst 3182 17 96 248 3191
intro 3192
mp 88 211 211
intro 3194
intro 3195
mp 184 211 3196
intro 3197
dne 3198
mp 88 3193 3199
intro 3200
intro 226
intro 3202
mp 184 211 3203
intro 3204
dne 3205
mp 183 3201 3206
intro 3207
mp 187 3180 3208
intro 3209
intro 3210
intro 3211
gen 3212
gen 3213
gen 3214
gen 3215
gen 3216
mp 197 225 3217
intro 3218
intro 3219
+ 1102 1
+ 5 51
= 3221 3222
imp 3223 83
all 3224
imp 3225 83
= 501 18
imp 3227 83
all 3228
imp 3229 83
= 260 17
imp 3231 83
all 3232
imp 3233 83
imp 3230 3234
all 3235
spec 119 5 211
spec 3236 1 3237
spec 117 51 3238
= 122 3222
imp 3240 83
all 3241
imp 3242 83
= 3221 121
imp 3244 83
all 3245
imp 3246 83
+ 1104 1
= 3248 272
imp 3249 83
all 3250
imp 3251 83
= 273 5
imp 3253 83
all 3254
imp 3255 83
= 3248 5
imp 3257 83
all 3258
imp 3259 83
imp 3256 3260
imp 3252 3261
+ 1 51
+ 1050 1
= 3264 17
imp 3265 83
all 3266
imp 3267 83
= 3264 5
imp 3269 83
all 3270
imp 3271 83
imp 92 3272
imp 3268 3273
all 3274
spec 109 3222 211
spec 3275 6 3276
spec 3262 3263 3277
= 3222 6
= 1102 1
imp 3280 3260
spec 94 3222 211
spec 3281 6 3282
= 1 121
= 121 1
spec 1489 51 1490
= 1 1102
+ 5 0
s 3288
= 1108 146
add0 5
law 3291
refl 3289
law 3293
subst 3290 3288 5 3292 3294
addS 5 0
law 3296
subst 3280 3289 6 3295 3297
refl 3222
law 3299
subst 3287 3222 6 3298 3300
subst 3285 3222 585 3286 3301
refl 6
law 3303
subst 3284 6 585 3302 3304
subst 3280 585 6 3305 3286
mp 3279 3283 3306
mp 3247 3278 3307
= 7 3222
imp 3309 83
all 3310
imp 3311 83
= 273 121
imp 3313 83
all 3314
imp 3315 83
imp 139 3256
imp 3316 3317
= 315 17
imp 3319 83
all 3320
imp 3321 83
imp 92 1767
imp 3322 3323
all 3324
spec 109 6 211
spec 3325 146 3326
spec 3318 3263 3327
mp 126 3328 211
= 146 3263
= 6 1
imp 3331 139
spec 94 146 211
spec 3332 3263 3333
= 1 3222
spec 15 1 211
spec 14 51 3336
refl 3263
law 3338
subst 3335 3263 425 3337 3339
= 3222 1
+ 1 0
s 3342
= 3289 146
add0 1
law 3345
refl 3343
law 3347
subst 3344 3342 1 3346 3348
addS 1 0
law 3350
subst 3341 3343 146 3349 3351
subst 3335 3263 146 3352 3339
subst 3331 3263 425 3337 3353
subst 3331 425 3263 3340 3354
mp 3330 3334 3355
mp 3312 3329 3356
mp 3243 3308 3357
mp 3226 3239 3358
intro 3359
gen 3360
gen 3361
mp 167 3220 3362
intro 3363
= 273 17
imp 3365 83
all 3366
imp 3367 83
spec 151 1 211
mp 145 3369 211
spec 1798 1 211
+ 314 5
= 3372 1
= 1 1659
refl 111
law 3375
subst 3374 111 17 211 3376
subst 244 17 111 3377 250
= 3372 260
subst 3185 5 146 211 3187
+ 51 229
+ 96 146
+ 177 6
= 1 3383
= 3383 1
+ 177 585
= 3386 1
+ 51 500
= 3388 425
spec 2498 1 2499
refl 1095
law 3391
subst 3389 97 229 3390 3392
spec 2990 1 2991
subst 3387 1095 3381 3393 3394
= 3383 260
refl 3382
law 3397
subst 3396 146 425 3354 3398
subst 3385 1585 3381 3395 3399
subst 3384 3382 3381 3400 3398
+ 1029 5
= 3402 1
spec 2504 1 2505
subst 3403 1095 3381 3393 3404
= 3372 13
refl 273
law 3407
subst 3406 272 1081 2525 3408
subst 3373 1094 3381 3405 3409
subst 3373 3381 3382 3401 3410
subst 3379 146 5 3380 3411
subst 3373 111 17 3378 3412
mp 3365 3371 3413
intro 3414
mp 1800 211 3415
intro 3416
gen 3417
mp 149 3370 3418
intro 3419
dne 3420
mp 3368 211 3421
intro 3422
= 96 97
= 1 5
refl 1
law 3426
subst 3425 1 0 211 3427
= 1 1109
refl 1107
law 3430
subst 3429 1107 17 1113 3431
subst 3424 0 1 3428 3432
subst 1762 25 5 211 3433
mp 37 211 3434
intro 3435
dne 3436
mp 3368 211 3437
intro 3438
mp 145 3423 3439
intro 3440
dne 3441
mp 3368 211 3442
intro 3443
gen 3444
mp 91 211 3445
intro 3446
dne 3447
intro 3448
intro 3449
gen 3450
gen 3451
mp 164 3364 3452
intro 3453
imp 139 83
= 8 121
imp 3456 83
all 3457
imp 3458 83
imp 3455 3459
all 3460
imp 159 3461
all 3462
imp 86 83
= 8 0
imp 3465 83
all 3466
imp 3467 83
imp 3464 3468
all 3469
ind 159
spec 86 1 211
mp 86 211 3472
intro 3473
dne 3474
intro 3475
gen 3476
mp 3470 3471 3477
= 25 272
imp 3479 83
all 3480
imp 3481 83
= 8 314
imp 3483 83
all 3484
imp 3485 83
= 8 96
imp 3487 83
all 3488
imp 3489 83
spec 128 1 211
spec 127 17 3491
imp 105 83
imp 1761 83
= 8 177
imp 3495 83
all 3496
imp 3497 83
imp 3494 3498
spec 3499 1 211
= 315 6
imp 3501 83
all 3502
imp 3503 83
imp 1761 3504
spec 128 17 211
spec 3505 1 3506
mp 105 3507 211
subst 1767 146 5 3380 3508
mp 3368 211 3509
intro 3510
mp 3493 3500 3511
mp 3490 3492 3512
subst 3486 146 5 3380 3513
mp 3482 211 3514
intro 3515
gen 3516
mp 149 3370 3517
intro 3518
dne 3519
mp 3459 211 3520
intro 3521
= 8 272
imp 3523 83
all 3524
imp 3525 83
spec 86 6 211
subst 3526 0 1 3428 3527
mp 3459 211 3528
intro 3529
mp 145 3522 3530
intro 3531
dne 3532
intro 3533
gen 3534
intro 3535
gen 3536
mp 3463 3478 3537
mp 160 3454 3538
intro 3539
= 146 0
imp 3541 83
= 6 146
imp 3543 83
all 3544
imp 3545 83
imp 3542 3546
imp 151 3547
all 3548
= 0 0
imp 3550 83
= 0 146
imp 3552 83
all 3553
imp 3554 83
imp 3551 3555
ind 151
refl 0
law 3558
mp 3550 211 3559
intro 3560
dne 3561
intro 3562
mp 3556 3557 3563
= 146 146
spec 3544 1 211
refl 146
law 3567
mp 3565 3566 3568
intro 3569
intro 3570
intro 3571
gen 3572
mp 3549 3564 3573
mp 152 3540 3574
intro 3575
= 122 17
imp 3577 83
all 3578
imp 3579 83
spec 134 5 211
imp 92 3256
imp 3368 3582
spec 3325 1 3326
spec 3583 5 3584
mp 139 3585 211
spec 94 1 211
spec 93 5 3587
mp 3425 3588 3188
mp 157 3586 3589
mp 3580 3581 3590
intro 3591
intro 3592
gen 3593
gen 3594
mp 143 3576 3595
intro 3596
nz 1
law 3598
+ 5 146
= 3600 3288
+ 1 6
= 3602 3342
= 6 0
imp 3603 3604
+ 1 121
= 3606 13
= 121 5
imp 3607 3608
all 3609
spec 46 146 211
spec 3610 0 3611
spec 3605 5 3612
+ 17 6
= 3614 1
= 362 1
= 1 1107
refl 3288
law 3618
subst 3617 3288 5 3292 3619
subst 3616 5 3288 3620 211
+ 51 13
= 1 362
= 1080 1
= 1084 425
spec 1489 1 1490
refl 587
law 3627
subst 3625 8 13 3626 3628
+ 1079 1
+ 51 25
= 3630 3631
spec 589 5 590
spec 3632 1 3633
subst 3624 587 3622 3629 3634
= 362 13
refl 7
law 3637
subst 3636 6 585 3302 3638
subst 3616 586 3622 3635 3639
subst 3623 7 3622 3640 3638
+ 5 425
+ 17 585
= 3643 1
+ 17 425
= 3645 3631
spec 764 51 765
spec 3646 1 3647
subst 3644 587 3622 3629 3648
= 3614 25
refl 3600
law 3651
subst 3650 146 425 3354 3652
subst 3615 3642 3622 3649 3653
subst 3615 3622 7 3641 3654
subst 3615 7 3288 3621 3655
mp 3601 3613 3656
mp 3541 3599 3657
mp 83 211 3658
intro 3659
gen 3660
mp 132 211 3661
intro 3662
dne 3663
intro 3664
gen 3665
mp 135 3597 3666
intro 3667
spec 3314 1 211
= 1860 146
= 1 111
refl 25
law 3672
subst 3671 25 5 211 3673
subst 3185 5 25 3674 3187
= 1860 1
+ 51 42
s 25
s 111
= 1 3679
= 3679 1
+ 42 51
+ 1137 51
= 3683 1
+ 1 1079
= 3642 587
spec 34 1 211
spec 33 51 3687
spec 3686 17 3688
+ 1 1102
+ 5 1104
= 3691 8
refl 3690
law 3693
subst 3692 1102 1079 1103 3694
+ 1137 1
= 3696 762
spec 22 17 575
spec 3697 51 3698
subst 3684 3690 3685 3695 3699
subst 3684 3685 3677 3689 3700
s 42
= 1 3683
+ 42 0
s 3704
+ 1137 0
s 3706
= 3707 146
add0 42
law 3709
refl 3705
law 3711
subst 3708 3704 42 3710 3712
addS 42 0
law 3714
subst 3684 3705 3702 3713 3715
refl 3682
law 3717
subst 3703 3682 3702 3716 3718
= 3679 146
spec 1088 1 1089
refl 3678
law 3722
subst 3720 25 42 3721 3723
subst 3681 3702 3682 3719 3724
subst 3681 3682 3677 3701 3725
subst 3680 3678 3677 3726 3723
= 2492 1
= 2495 425
refl 3631
law 3730
subst 3729 25 42 3721 3731
spec 1096 1 1097
subst 3728 3631 3677 3732 3733
= 1860 13
refl 122
law 3736
subst 3735 121 1079 1123 3737
subst 3676 3630 3677 3734 3738
subst 3676 3677 3678 3727 3739
subst 3670 25 5 3675 3740
mp 123 3669 3741
intro 3742
mp 3316 211 3743
intro 3744
gen 3745
mp 91 211 3746
intro 3747
dne 3748
intro 3749
gen 3750
gen 3751
mp 129 3668 3752
intro 3753
spec 262 1 211
+ 97 5
= 3756 18
= 501 97
= 500 96
imp 3758 3759
+ 1974 1
= 3761 8
= 1974 5
imp 3762 3763
all 3764
spec 40 97 211
spec 3765 17 3766
spec 3760 5 3767
+ 500 17
= 3769 1
+ 1 1137
+ 1659 5
= 1 3772
= 3772 1
+ 1143 5
= 3775 1
+ 5 229
spec 32 96 1500
+ 17 500
= 3779 25
refl 762
law 3781
subst 3780 97 229 3390 3782
+ 1143 1
= 3784 2655
spec 533 96 534
spec 3785 1 3786
subst 3776 762 3777 3783 3787
subst 3776 3777 3771 3778 3788
= 3772 13
refl 112
law 3791
subst 3790 111 1137 2500 3792
subst 3774 3696 3771 3789 3793
subst 3773 112 3771 3794 3792
+ 229 5
+ 5 177
+ 3797 17
= 3798 1
+ 1 111
+ 5 1659
= 3801 8
refl 3800
law 3803
subst 3802 111 1137 2500 3804
+ 3797 1
= 3806 818
spec 22 96 575
spec 3807 5 3808
subst 3799 3800 3771 3805 3809
= 3769 42
refl 3756
law 3812
subst 3811 97 229 3390 3813
subst 3770 3796 3771 3810 3814
subst 3770 3771 112 3795 3815
subst 3770 112 18 211 3816
mp 3757 3768 3817
mp 98 3755 3818
intro 3819
mp 264 211 3820
intro 3821
gen 3822
mp 115 211 3823
intro 3824
dne 3825
intro 3826
gen 3827
gen 3828
gen 3829
mp 120 3754 3830
intro 3831
= 473 96
imp 3833 83
all 3834
imp 3835 83
= 502 17
spec 3834 8 211
+ 168 18
= 3839 1
= 1 500
refl 97
law 3842
subst 3841 97 17 211 3843
subst 244 17 97 3844 250
= 3839 13
= 1 1974
refl 500
law 3848
subst 3847 500 96 211 3849
subst 245 96 500 3850 247
+ 1 3797
+ 1974 5
= 1 3853
= 3853 1
+ 1960 5
= 3856 1
+ 5 594
spec 32 177 1500
+ 17 1035
= 3860 25
refl 818
law 3862
subst 3861 260 594 1038 3863
+ 1960 1
= 3865 690
spec 533 177 534
spec 3866 1 3867
subst 3857 818 3858 3864 3868
subst 3857 3858 3852 3859 3869
= 3853 13
spec 475 5 476
refl 501
law 3873
subst 3871 500 3797 3872 3874
subst 3855 3806 3852 3870 3875
subst 3854 501 3852 3876 3874
+ 177 13
= 2771 1
+ 1 500
= 2777 8
refl 3880
law 3882
subst 3881 500 3797 3872 3883
spec 1389 5 1390
subst 3879 3880 3852 3884 3885
= 3839 473
refl 502
law 3888
subst 3887 8 13 3626 3889
subst 3840 3878 3852 3886 3890
subst 3840 3852 501 3877 3891
subst 3846 500 96 3851 3892
subst 3840 97 17 3845 3893
mp 3837 3838 3894
intro 3895
mp 3836 211 3896
intro 3897
gen 3898
mp 100 211 3899
intro 3900
dne 3901
mp 3234 211 3902
intro 3903
gen 3904
mp 100 211 3905
intro 3906
dne 3907
intro 3908
intro 3909
gen 3910
gen 3911
gen 3912
mp 110 3832 3913
intro 3914
= 3288 1
spec 90 0 211
= 1107 1
subst 3918 5 1 211 3292
mp 3916 3917 3919
intro 3920
intro 3921
gen 3922
gen 3923
mp 95 3915 3924
intro 3925
spec 84 1 211
spec 3 1 211
mp 3 3927 3928
intro 3929
gen 3930
mp 87 3926 3931
intro 3932
* 1085 5
= 3934 1
* 1 18
* 5 1085
= 3937 1
+ 380 64
+ 408 407
= 3940 1
+ 70 64
+ 836 407
+ 836 1
= 3943 3944
spec 66 1 211
spec 65 5 3946
refl 3942
law 3948
subst 3945 64 59 3947 3949
+ 1 407
= 3940 3951
spec 65 17 3946
refl 3939
law 3954
subst 3952 380 70 3953 3955
subst 3941 3942 77 3950 3956
* 5 97
+ 408 59
= 3958 3959
spec 74 1 211
spec 73 17 3961
spec 3960 5 3962
subst 3938 3939 77 3957 3963
* 1085 1
* 1 1085
= 3965 3966
spec 66 18 211
spec 3967 1 3968
subst 3935 3936 77 3964 3969
gen 3970
gen 3971
gen 3972
mp 81 3933 3973
intro 3974
* 17 3600
* 17 146
+ 69 3977
= 3976 3978
imp 72 3979
all 3980
* 5 3342
* 5 0
+ 59 3983
= 3982 3984
ind 72
* 17 3288
= 3987 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 3991 3992
* 17 0
= 1 3994
mul0 5
law 3996
refl 3983
law 3998
subst 3995 3983 0 3997 3999
refl 3990
law 4001
subst 3993 0 3983 4000 4002
= 1 3991
add0 59
law 4005
subst 4004 3990 59 4006 4002
subst 3989 3990 3984 4003 4007
= 3987 70
refl 3982
law 4010
subst 4009 3342 1 3346 4011
subst 3988 59 3984 4008 4012
mp 3985 3986 4013
* 96 3614
= 4015 1
* 17 9
s 18
* 96 4018
= 4019 1
+ 68 17
* 96 18
+ 4022 96
= 4023 1
+ 71 17
* 96 17
+ 4026 836
+ 4027 96
= 4028 1
+ 70 17
+ 69 4030
+ 836 96
+ 4026 4032
+ 4026 1
= 4033 4034
* 96 6
= 1 4036
mulS 17 1
law 4038
refl 3977
law 4040
subst 4037 3977 4030 4039 4041
refl 4031
law 4043
subst 4035 4030 3977 4042 4044
+ 4027 1
+ 4026 3944
= 4046 4047
+ 179 1
+ 178 8
= 4049 4050
all 4051
spec 23 69 211
spec 4052 70 4053
spec 4048 17 4054
subst 4029 4031 3978 4045 4055
= 4023 229
refl 4021
law 4058
subst 4057 68 71 211 4059
subst 4024 4025 3978 4056 4060
mulS 17 8
law 4062
subst 4020 4021 3978 4061 4063
= 4015 840
addS 5 1
law 4066
refl 3976
law 4068
subst 4065 3600 9 4067 4069
subst 4016 4017 3978 4064 4070
intro 4071
gen 4072
mp 3981 4014 4073
gen 4074
gen 4075
mp 75 3975 4076
intro 4077
* 5 146
* 146 5
= 4079 4080
imp 65 4081
all 4082
* 1 0
= 4084 48
ind 65
= 3983 1
* 0 5
= 1 4088
spec 49 1 211
refl 48
law 4091
subst 4089 48 0 4090 4092
mul0 1
law 4094
subst 4087 0 48 4093 4095
mp 4085 4086 4096
* 17 6
= 4098 1
+ 59 5
+ 69 17
= 4101 1
+ 64 5
* 6 17
= 1 4104
spec 62 1 211
spec 61 5 4106
refl 4080
law 4108
subst 4105 4080 4103 4107 4109
= 4101 42
refl 4100
law 4112
subst 4111 59 64 211 4113
subst 4102 4103 4080 4110 4114
mulS 5 1
law 4116
subst 4099 4100 4080 4115 4117
intro 4118
gen 4119
mp 4083 4097 4120
gen 4121
mp 67 4078 4122
intro 4123
* 6 146
+ 4079 146
= 4125 4126
imp 61 4127
all 4128
* 146 0
+ 4084 0
= 4130 4131
ind 61
* 6 0
= 4134 1
= 0 1
+ 3983 0
= 1 4137
add0 4084
law 4139
refl 4131
law 4141
subst 4138 4131 4084 4140 4142
= 1 3983
refl 4084
law 4145
subst 4144 4084 0 4095 4146
subst 4136 4084 4131 4143 4147
mul0 146
law 4149
subst 4135 0 4131 4148 4150
mp 4132 4133 4151
* 121 6
= 4153 1
+ 58 6
* 121 5
+ 4156 121
= 4157 1
+ 60 6
+ 69 5
+ 4160 121
= 4161 1
+ 60 5
s 4163
+ 4160 17
s 4165
= 4166 1
+ 4100 1
s 4168
+ 4101 5
s 4170
= 4171 1
+ 4100 146
+ 4101 6
= 4174 3602
= 1 4098
refl 4079
law 4177
subst 4176 4079 4100 4117 4178
refl 4173
law 4180
subst 4175 4100 4079 4179 4181
= 1 4174
addS 4100 1
law 4184
subst 4183 4173 4169 4185 4181
subst 4172 4173 4126 4182 4186
= 4166 146
+ 4160 1
+ 3992 5
= 4189 4190
+ 4026 5
+ 4192 1
+ 4034 5
= 4193 4194
all 4195
spec 29 59 211
spec 4196 1 4197
spec 4191 5 4198
refl 4164
law 4200
subst 4188 4163 4168 4199 4201
subst 4167 4169 4126 4187 4202
addS 60 5
law 4204
subst 4162 4164 4126 4203 4205
= 4157 3606
refl 4155
law 4208
subst 4207 58 60 211 4209
subst 4158 4159 4126 4206 4210
mulS 6 1
law 4212
subst 4154 4155 4126 4211 4213
intro 4214
gen 4215
mp 4129 4152 4216
gen 4217
mp 63 4124 4218
intro 4219
* 51 146
= 4221 146
imp 56 4222
all 4223
* 51 0
= 4225 0
ind 56
mul0 51
law 4228
mp 4226 4227 4229
* 51 6
= 4231 1
+ 55 51
+ 967 51
= 4234 1
+ 55 0
s 4236
+ 967 0
s 4238
= 4239 1
s 55
s 967
= 4242 146
refl 4241
law 4244
subst 4243 55 1 211 4245
= 4239 146
add0 55
law 4248
refl 4237
law 4250
subst 4247 4236 55 4249 4251
subst 4240 4241 146 4246 4252
addS 55 0
law 4254
subst 4235 4237 146 4253 4255
mulS 51 1
law 4257
subst 4232 4233 146 4256 4258
intro 4259
gen 4260
mp 4224 4230 4261
mp 57 4220 4262
intro 4263
= 891 1
+ 4084 1
+ 3983 5
= 4267 1
= 4267 13
refl 4266
law 4270
subst 4269 4084 0 4095 4271
subst 4268 2 1 3928 4272
mulS 1 0
law 4274
subst 4265 4266 1 4273 4275
gen 4276
mp 54 4264 4277
intro 4278
* 0 146
= 4280 0
imp 49 4281
all 4282
* 0 0
= 4284 0
ind 49
mul0 0
law 4287
mp 4285 4286 4288
* 0 6
= 4290 1
+ 48 0
+ 4088 0
= 4293 1
add0 48
law 4295
subst 4294 48 0 211 4296
mulS 0 1
law 4298
subst 4291 4292 0 4297 4299
intro 4300
gen 4301
mp 4283 4289 4302
mp 50 4279 4303
intro 4304
= 97 25
imp 4306 183
= 260 8
= 177 5
imp 4308 4309
all 4310
spec 40 17 211
spec 4311 5 4312
spec 4307 1 4313
= 111 1
= 1137 1
spec 14 5 3336
subst 4316 13 8 4317 211
subst 4315 42 8 4318 3721
mp 36 4314 4319
intro 4320
gen 4321
gen 4322
gen 4323
mp 47 4305 4324
intro 4325
+ 17 146
= 4327 3600
imp 4328 37
imp 38 4329
all 4330
= 3288 3342
imp 4332 88
ind 38
= 17 1
subst 3918 3342 1 3346 211
subst 4335 3288 1 4336 3620
intro 4337
mp 4333 4334 4338
= 3678 9
inj 25 8
law 4341
+ 96 6
= 4343 1
subst 4344 3600 9 4067 211
= 1 4343
addS 17 1
law 4347
refl 4327
law 4349
subst 4346 4327 3678 4348 4350
subst 3681 4327 9 4345 4351
mp 4340 4342 4352
mp 36 211 4353
intro 4354
intro 4355
gen 4356
mp 4331 4339 4357
gen 4358
gen 4359
mp 41 4326 4360
intro 4361
+ 96 18
= 4363 1
+ 1085 5
= 4365 1
+ 597 1
+ 601 1
= 4368 1248
spec 533 17 534
spec 4369 1 4370
= 4365 13
refl 19
law 4373
subst 4372 18 597 1090 4374
subst 4366 4367 31 4371 4375
= 1 4365
+ 1085 1
= 4378 1247
spec 504 5 505
spec 4379 1 4380
subst 4377 19 20 4381 4374
subst 4364 19 31 4376 4382
gen 4383
gen 4384
gen 4385
mp 35 4362 4386
intro 4387
+ 17 13
+ 111 17
= 1 4390
spec 504 1 505
spec 532 5 4392
refl 26
law 4394
subst 4391 26 4389 4393 4395
= 4363 97
refl 20
law 4398
subst 4397 8 13 3626 4399
subst 4364 4389 26 4396 4400
subst 4366 20 26 4401 4381
gen 4402
gen 4403
gen 4404
mp 30 4388 4405
intro 4406
+ 18 146
+ 17 3600
= 4408 4409
imp 21 4410
all 4411
+ 8 0
+ 5 3342
= 4413 4414
ind 21
+ 18 0
= 4417 1
= 18 25
= 1 3288
refl 3342
law 4421
subst 4420 3342 1 3346 4422
refl 8
law 4424
subst 4419 1 3342 4423 4425
add0 8
law 4427
subst 4418 8 4414 4426 4428
mp 4415 4416 4429
+ 1085 6
= 4431 1
s 19
s 4365
= 4434 1
s 20
s 4363
= 4437 1
+ 17 9
+ 96 4018
= 4440 97
= 1 3614
subst 4442 3600 9 4067 3652
refl 4439
law 4444
subst 4441 9 3600 4443 4445
= 1 4440
addS 17 8
law 4448
subst 4447 4439 4436 4449 4445
subst 4438 4439 4409 4446 4450
= 4434 146
refl 4433
law 4453
subst 4452 19 20 211 4454
subst 4435 4436 4409 4451 4455
addS 18 1
law 4457
subst 4432 4433 4409 4456 4458
intro 4459
gen 4460
mp 4412 4430 4461
gen 4462
gen 4463
mp 24 4407 4464
intro 4465
+ 146 5
= 3600 4467
imp 14 4468
all 4469
= 3342 2
ind 14
+ 0 5
= 1 4473
refl 2
law 4475
subst 4474 2 1 3928 4476
subst 3916 1 2 4477 3346
mp 4471 4472 4478
= 4018 1
s 13
+ 6 17
= 1 4482
spec 11 1 211
spec 10 5 4484
refl 4467
law 4486
subst 4483 4467 4481 4485 4487
= 4018 146
refl 9
law 4490
subst 4489 8 13 211 4491
subst 4480 4481 4467 4488 4492
subst 3615 9 4467 4493 4067
intro 4494
gen 4495
mp 4470 4479 4496
gen 4497
mp 16 4466 4498
intro 4499
+ 6 146
s 3600
= 4501 4502
imp 10 4503
all 4504
+ 146 0
= 4506 3343
ind 10
+ 6 0
= 4509 1
subst 3543 1 3342 4423 3568
add0 146
law 4512
subst 4510 146 3343 4511 4513
mp 4507 4508 4514
+ 121 6
= 4516 1
s 7
s 362
= 4519 1
s 9
s 4018
= 4522 146
refl 4521
law 4524
subst 4523 9 3600 4443 4525
= 4519 146
refl 4518
law 4528
subst 4527 7 9 211 4529
subst 4520 4521 4502 4526 4530
addS 6 1
law 4532
subst 4517 4518 4502 4531 4533
intro 4534
gen 4535
mp 4505 4515 4536
gen 4537
mp 12 4500 4538
intro 4539
+ 0 146
= 4541 146
imp 3 4542
all 4543
+ 0 0
= 4545 0
ind 3
add0 0
law 4548
mp 4546 4547 4549
+ 0 6
= 4551 1
s 2
s 4473
= 4554 146
refl 4553
law 4556
subst 4555 2 1 211 4557
addS 0 1
law 4559
subst 4552 4553 146 4558 4560
intro 4561
gen 4562
mp 4544 4550 4563
mp 4 4540 4564"
run_cmd QuotRemMeta.Checked.install ``target ``certificate `QuotRemReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ QuotRemKernel.Derives .pa [] target :=
  (QuotRemKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : QuotRemKernel.Env) : QuotRemKernel.Holds ρ target :=
  QuotRemKernel.accept_sound verified ρ
theorem paConsistent : ¬ QuotRemKernel.Derives .pa [] .bot := QuotRemKernel.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0)) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False)))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n0) → False)) → False) → ((((((n0 * n1) + n3) = ((n0 * n2) + n4)) → (((n1 = n2) → ((n3 = n4) → False)) → False)) → (((((n1 = n2) → ((n3 = n4) → False)) → False) → (((n0 * n1) + n3) = ((n0 * n2) + n4))) → False)) → False)))))))) → False)) → False) :=
  QuotRemKernel.export_negative verified QuotRemKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ n1)) + n2) = (Nat.succ n0))) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n0)) → (((((n0 * n1) + n3) = ((n0 * n2) + n4)) → ((n1 = n2) ∧ (n3 = n4))) ∧ (((n1 = n2) ∧ (n3 = n4)) → (((n0 * n1) + n3) = ((n0 * n2) + n4)))))))))))) :=
  QuotRemKernel.export_correct verified QuotRemKernel.emptyEnv em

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
end QuotRemReplay
