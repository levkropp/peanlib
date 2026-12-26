-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact ComplementReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace ComplementKernel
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

end ComplementKernel



namespace ComplementKernel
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

end ComplementKernel



namespace ComplementKernel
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

end ComplementKernel



namespace ComplementKernel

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

end ComplementKernel



namespace ComplementKernel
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

end ComplementKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace ComplementKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``ComplementKernel.Term.var
  | "z" => some ``ComplementKernel.Term.zero
  | "s" => some ``ComplementKernel.Term.succ
  | "+" => some ``ComplementKernel.Term.add
  | "*" => some ``ComplementKernel.Term.mul
  | "bot" => some ``ComplementKernel.Form.bot
  | "=" => some ``ComplementKernel.Form.eq
  | "in" => some ``ComplementKernel.Form.mem
  | "imp" => some ``ComplementKernel.Form.imp
  | "all" => some ``ComplementKernel.Form.allN
  | "allS" => some ``ComplementKernel.Form.allS
  | "refl" => some ``ComplementKernel.Law.refl
  | "inj" => some ``ComplementKernel.Law.injective
  | "nz" => some ``ComplementKernel.Law.nonzero
  | "add0" => some ``ComplementKernel.Law.addZero
  | "addS" => some ``ComplementKernel.Law.addSucc
  | "mul0" => some ``ComplementKernel.Law.mulZero
  | "mulS" => some ``ComplementKernel.Law.mulSucc
  | "?" => some ``ComplementKernel.Proof.hole
  | "hyp" => some ``ComplementKernel.Proof.hyp
  | "law" => some ``ComplementKernel.Proof.law
  | "intro" => some ``ComplementKernel.Proof.intro
  | "mp" => some ``ComplementKernel.Proof.app
  | "dne" => some ``ComplementKernel.Proof.dne
  | "gen" => some ``ComplementKernel.Proof.genN
  | "genS" => some ``ComplementKernel.Proof.genS
  | "spec" => some ``ComplementKernel.Proof.specN
  | "specS" => some ``ComplementKernel.Proof.specS
  | "subst" => some ``ComplementKernel.Proof.subst
  | "ind" => some ``ComplementKernel.Proof.ind
  | "comp" => some ``ComplementKernel.Proof.comp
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

end ComplementKernel.Export



namespace ComplementMeta.Direct
open ComplementKernel Lean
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
  | term (t : ComplementKernel.Term)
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

def termM : ComplementKernel.Term → M Expr
  | .var n => do aM ``ComplementKernel.Term.var #[← natM n]
  | .zero => cM ``ComplementKernel.Term.zero
  | .succ x => do aM ``ComplementKernel.Term.succ #[← termM x]
  | .add x y => do aM ``ComplementKernel.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``ComplementKernel.Term.mul #[← termM x,← termM y]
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

end ComplementMeta.Direct

open ComplementKernel Lean
namespace ComplementMeta.Checked
open ComplementMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (ComplementKernel.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : ComplementKernel.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : ComplementKernel.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end ComplementMeta.Checked

namespace ComplementMeta.Checked
open ComplementKernel Lean Direct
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
end ComplementMeta.Checked



namespace ComplementReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : ComplementKernel.Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
* 1 4
s 10
= 3 11
imp 12 6
all 13
imp 14 6
v n2
* 2 11
+ 17 0
= 16 18
imp 19 6
all 20
imp 21 6
imp 22 6
imp 15 23
imp 24 6
v n3
s 26
+ 27 2
v n6
= 28 29
imp 30 6
all 31
imp 32 6
s 16
+ 34 2
v n4
* 27 36
s 37
= 35 38
imp 39 6
all 40
imp 41 6
v n5
* 2 38
+ 44 16
= 43 45
imp 46 6
all 47
imp 48 6
imp 49 6
imp 42 50
imp 51 6
s 4
+ 53 2
s 27
* 55 36
s 56
= 54 57
imp 58 6
all 59
imp 60 6
* 2 57
+ 62 4
= 43 63
imp 64 6
all 65
imp 66 6
imp 67 6
imp 61 68
imp 69 6
= 2 4
imp 71 6
= 3 26
imp 73 6
all 74
imp 75 6
* 26 2
= 77 29
imp 78 6
all 79
imp 80 6
+ 4 16
= 2 82
imp 83 6
imp 81 84
imp 85 6
imp 86 6
imp 76 87
imp 88 6
imp 72 89
imp 70 90
imp 52 91
imp 33 92
all 93
all 94
all 95
* 27 4
s 97
= 28 98
imp 99 6
all 100
imp 101 6
* 2 98
+ 103 26
= 16 104
imp 105 6
all 106
imp 107 6
imp 108 6
imp 102 109
imp 110 6
imp 111 6
imp 96 112
imp 113 6
imp 114 6
imp 25 115
imp 116 6
imp 117 6
all 118
imp 119 6
imp 120 6
all 121
imp 122 6
imp 123 6
imp 9 124
imp 125 6
imp 126 6
= 2 0
imp 128 6
v n7
= 28 130
imp 131 6
all 132
imp 133 6
= 77 130
imp 135 6
all 136
imp 137 6
imp 138 84
imp 139 6
imp 140 6
imp 76 141
imp 142 6
imp 72 143
imp 70 144
imp 52 145
imp 134 146
all 147
all 148
all 149
s 36
* 151 4
s 152
= 28 153
imp 154 6
all 155
imp 156 6
* 2 153
+ 158 26
= 16 159
imp 160 6
all 161
imp 162 6
imp 163 6
imp 157 164
imp 165 6
imp 166 6
imp 150 167
imp 168 6
imp 169 6
imp 25 170
imp 171 6
imp 172 6
all 173
imp 174 6
imp 175 6
all 176
imp 177 6
imp 178 72
all 179
imp 129 180
imp 127 181
imp 181 127
imp 183 6
imp 182 184
imp 185 6
all 186
= 35 29
imp 188 6
all 189
imp 190 6
* 34 130
s 192
= 54 193
imp 194 6
all 195
imp 196 6
v n8
* 2 193
+ 199 4
= 198 200
imp 201 6
all 202
imp 203 6
imp 204 6
imp 197 205
imp 206 6
* 34 26
s 208
= 54 209
imp 210 6
all 211
imp 212 6
* 2 209
+ 214 4
= 36 215
imp 216 6
all 217
imp 218 6
imp 219 6
imp 213 220
imp 221 6
imp 207 222
imp 191 223
all 224
all 225
imp 226 6
imp 166 227
imp 228 6
imp 229 6
all 230
imp 231 6
imp 232 6
all 233
imp 234 6
all 235
all 236
all 237
all 238
imp 239 6
imp 187 240
imp 241 6"
noncomputable def certificate : ComplementKernel.Proof :=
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
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
+ 51 1
= 216 5
imp 217 89
all 218
imp 219 89
* 51 5
s 221
= 216 222
imp 223 89
all 224
imp 225 89
* 1 222
+ 227 0
= 17 228
imp 229 89
all 230
imp 231 89
imp 232 89
imp 226 233
imp 234 89
s 112
+ 236 1
v n6
= 237 238
imp 239 89
all 240
imp 241 89
* 236 127
s 243
= 169 244
imp 245 89
all 246
imp 247 89
v n5
* 1 244
+ 250 17
= 249 251
imp 252 89
all 253
imp 254 89
imp 255 89
imp 248 256
imp 257 89
s 236
* 259 127
s 260
= 7 261
imp 262 89
all 263
imp 264 89
* 1 261
+ 266 5
= 249 267
imp 268 89
all 269
imp 270 89
imp 271 89
imp 265 272
imp 273 89
= 1 5
imp 275 89
= 216 112
imp 277 89
all 278
imp 279 89
* 112 1
= 281 238
imp 282 89
all 283
imp 284 89
+ 5 17
= 1 286
imp 287 89
imp 285 288
imp 289 89
imp 290 89
imp 280 291
imp 292 89
imp 276 293
imp 274 294
imp 258 295
imp 242 296
all 297
all 298
all 299
* 236 5
s 301
= 237 302
imp 303 89
all 304
imp 305 89
* 1 302
+ 307 112
= 17 308
imp 309 89
all 310
imp 311 89
imp 312 89
imp 306 313
imp 314 89
imp 315 89
imp 300 316
imp 317 89
imp 318 89
imp 235 319
imp 320 89
imp 321 89
all 322
imp 323 89
imp 324 89
all 325
imp 326 89
imp 327 89
imp 220 328
imp 329 89
imp 330 89
v n7
= 237 332
imp 333 89
all 334
imp 335 89
= 281 332
imp 337 89
all 338
imp 339 89
imp 340 288
imp 341 89
imp 342 89
imp 280 343
imp 344 89
imp 276 345
imp 274 346
imp 258 347
imp 336 348
all 349
all 350
all 351
s 127
* 353 5
s 354
= 237 355
imp 356 89
all 357
imp 358 89
* 1 355
+ 360 112
= 17 361
imp 362 89
all 363
imp 364 89
imp 365 89
imp 359 366
imp 367 89
imp 368 89
imp 352 369
imp 370 89
imp 371 89
imp 235 372
imp 373 89
imp 374 89
all 375
imp 376 89
imp 377 89
all 378
imp 379 89
imp 380 276
all 381
imp 192 382
imp 331 383
imp 383 331
imp 385 89
imp 384 386
imp 387 89
all 388
= 216 6
imp 390 89
all 391
imp 392 89
all 393
= 216 17
imp 395 89
all 396
imp 397 89
= 216 69
imp 399 89
all 400
imp 401 89
imp 220 402
imp 398 403
all 404
all 405
= 281 17
imp 407 89
all 408
imp 409 89
= 281 69
imp 411 89
all 412
imp 413 89
imp 410 414
all 415
all 416
all 417
imp 173 108
all 419
all 420
= 25 69
imp 422 89
all 423
imp 424 89
imp 220 425
all 426
all 427
= 8 112
imp 429 89
all 430
imp 431 89
= 59 17
imp 433 89
all 434
imp 435 89
imp 432 436
imp 220 437
all 438
imp 121 89
imp 439 440
imp 441 89
imp 442 89
imp 220 443
imp 444 89
imp 445 89
all 446
imp 447 89
all 448
all 449
= 7 236
imp 451 89
all 452
imp 453 89
* 236 1
+ 455 5
= 456 17
imp 457 89
all 458
imp 459 89
imp 460 89
imp 454 461
imp 462 89
imp 463 89
all 464
imp 465 89
all 466
all 467
* 168 112
s 469
= 7 470
imp 471 89
all 472
imp 473 89
* 470 1
+ 475 5
= 476 127
imp 477 89
all 478
imp 479 89
imp 480 89
imp 474 481
imp 482 89
* 1 470
+ 484 5
= 127 485
imp 486 89
all 487
imp 488 89
imp 489 89
imp 474 490
imp 491 89
imp 483 492
all 493
all 494
all 495
all 496
imp 492 89
all 498
imp 499 89
all 500
all 501
all 502
imp 220 197
all 504
* 5 5
* 5 506
s 507
= 58 508
imp 509 89
all 510
imp 511 89
imp 220 512
all 513
* 112 17
* 515 59
* 148 70
= 516 517
all 518
all 519
all 520
all 521
= 216 127
imp 523 89
all 524
imp 525 89
= 8 127
imp 527 89
all 528
imp 529 89
= 59 249
imp 531 89
all 532
imp 533 89
imp 530 534
imp 220 535
all 536
= 25 112
imp 538 89
all 539
imp 540 89
= 7 17
imp 542 89
all 543
imp 544 89
* 168 249
s 546
* 547 5
* 236 249
s 549
* 550 1
s 551
= 548 552
imp 553 89
all 554
imp 555 89
imp 556 89
all 557
imp 558 89
imp 545 559
imp 541 560
imp 537 561
imp 526 562
all 563
all 564
all 565
all 566
s 70
* 5 568
+ 569 1
* 17 570
s 571
s 69
* 573 568
= 572 574
all 575
all 576
all 577
= 59 112
imp 579 89
all 580
imp 581 89
imp 204 582
imp 220 583
all 584
= 7 112
imp 586 89
all 587
imp 588 89
* 6 127
s 590
* 591 1
* 244 17
s 593
= 592 594
imp 595 89
all 596
imp 597 89
imp 589 598
all 599
imp 600 89
all 601
imp 602 89
imp 585 603
imp 398 604
all 605
all 606
s 455
+ 515 5
* 608 609
+ 17 610
* 1 609
+ 612 17
* 613 236
+ 614 5
= 611 615
all 616
all 617
all 618
all 619
* 244 1
= 621 5
imp 622 89
all 623
imp 624 89
+ 249 5
= 626 251
imp 627 89
all 628
imp 629 89
imp 630 89
imp 248 631
imp 632 89
imp 625 633
imp 258 634
all 635
all 636
all 637
all 638
all 639
= 59 127
imp 641 89
all 642
imp 643 89
imp 432 644
imp 220 645
all 646
= 5 251
imp 648 89
all 649
imp 650 89
imp 651 89
imp 248 652
imp 653 89
= 169 249
imp 655 89
all 656
imp 657 89
* 168 238
s 659
= 7 660
imp 661 89
all 662
imp 663 89
* 1 660
+ 665 5
= 332 666
imp 667 89
all 668
imp 669 89
imp 670 89
imp 664 671
imp 672 89
= 112 666
imp 674 89
all 675
imp 676 89
imp 677 89
imp 664 678
imp 679 89
imp 673 680
imp 658 681
all 682
all 683
imp 684 89
imp 654 685
imp 686 89
imp 687 89
all 688
imp 689 89
imp 432 690
imp 647 691
imp 280 692
all 693
all 694
all 695
all 696
imp 492 530
all 698
all 699
all 700
all 701
imp 200 545
all 703
all 704
+ 353 1
s 249
= 706 707
imp 708 89
all 709
imp 710 89
+ 354 112
= 712 249
* 353 1
+ 714 17
= 715 249
imp 716 204
imp 713 717
imp 711 718
all 719
all 720
all 721
all 722
all 723
all 724
= 169 236
imp 726 89
all 727
imp 728 89
+ 455 17
= 730 127
imp 731 89
all 732
imp 733 89
imp 734 89
imp 729 735
imp 736 89
= 456 127
imp 738 89
all 739
imp 740 89
imp 741 89
imp 454 742
imp 743 89
imp 744 104
imp 737 745
all 746
all 747
all 748
all 749
imp 492 483
all 751
all 752
all 753
all 754
= 7 244
imp 756 89
all 757
imp 758 89
+ 250 5
= 249 760
imp 761 89
all 762
imp 763 89
imp 764 89
imp 759 765
imp 766 89
imp 767 104
imp 258 768
all 769
all 770
all 771
all 772
all 773
= 128 5
imp 775 89
all 776
imp 777 89
* 168 127
s 779
= 7 780
imp 781 89
all 782
imp 783 89
* 1 780
+ 785 5
= 112 786
imp 787 89
all 788
imp 789 89
imp 790 89
imp 784 791
imp 792 89
imp 673 793
imp 658 794
all 795
all 796
imp 797 89
all 798
imp 799 89
imp 778 800
imp 439 801
imp 220 802
all 803
all 804
all 805
all 806
= 169 238
imp 808 89
all 809
imp 810 89
* 168 332
s 812
= 7 813
imp 814 89
all 815
imp 816 89
v n8
* 1 813
+ 819 5
= 818 820
imp 821 89
all 822
imp 823 89
imp 824 89
imp 817 825
imp 826 89
imp 827 492
imp 811 828
all 829
all 830
imp 831 89
imp 368 832
imp 833 89
imp 834 89
all 835
imp 836 89
imp 837 89
all 838
imp 839 89
all 840
all 841
all 842
all 843
hyp
mp 389 845 845
mp 844 846 845
intro 847
intro 848
imp 530 436
imp 220 850
all 851
+ 249 17
+ 853 1
= 854 5
imp 855 89
all 856
imp 857 89
imp 858 89
imp 852 859
imp 860 89
imp 861 89
imp 220 862
imp 863 89
imp 864 89
all 865
+ 238 112
+ 867 1
= 868 5
imp 869 89
all 870
imp 871 89
imp 872 89
imp 439 873
imp 874 89
imp 875 89
imp 220 876
imp 877 89
imp 878 89
all 879
imp 880 89
spec 449 113 845
spec 881 5 882
* 707 5
s 884
= 706 885
imp 886 89
all 887
imp 888 89
* 1 885
+ 890 127
= 17 891
imp 892 89
all 893
imp 894 89
imp 895 89
imp 889 896
imp 897 89
= 169 332
imp 899 89
all 900
imp 901 89
* 168 818
s 903
= 7 904
imp 905 89
all 906
imp 907 89
v n9
* 1 904
+ 910 5
= 909 911
imp 912 89
all 913
imp 914 89
imp 915 89
imp 908 916
imp 917 89
imp 918 492
imp 902 919
all 920
all 921
imp 922 89
imp 898 923
imp 924 89
imp 925 89
all 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 827 793
imp 811 932
all 933
all 934
imp 935 89
all 936
+ 249 1
= 938 5
imp 939 89
all 940
imp 941 89
= 8 249
imp 943 89
all 944
imp 945 89
imp 946 436
imp 220 947
all 948
+ 238 1
= 950 5
imp 951 89
all 952
imp 953 89
imp 918 793
imp 902 955
all 956
all 957
imp 958 89
all 959
imp 960 89
imp 954 961
imp 949 962
imp 220 963
+ 332 1
= 965 5
imp 966 89
all 967
imp 968 89
* 168 909
s 970
= 7 971
imp 972 89
all 973
imp 974 89
v n10
* 1 971
+ 977 5
= 976 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 975 983
imp 984 89
imp 985 793
imp 658 986
all 987
all 988
imp 989 89
all 990
imp 991 89
imp 969 992
imp 439 993
imp 220 994
all 995
+ 818 1
= 997 5
imp 998 89
all 999
imp 1000 89
v n11
= 1002 666
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
imp 664 1007
imp 1008 89
imp 1009 793
imp 658 1010
all 1011
all 1012
imp 1013 89
all 1014
imp 1015 89
imp 1001 1016
imp 439 1017
imp 220 1018
all 1019
all 1020
spec 806 127 845
spec 1021 112 1022
spec 996 17 1023
spec 964 1 1024
mp 220 1025 845
mp 852 1026 845
= 938 853
imp 1028 89
all 1029
imp 1030 89
= 950 867
imp 1032 89
all 1033
imp 1034 89
imp 872 954
imp 1035 1036
= 965 17
imp 1038 89
all 1039
imp 1040 89
imp 108 969
imp 1041 1042
all 1043
+ 127 5
spec 125 127 845
spec 1044 1045 1046
spec 1037 1 1047
= 1045 1045
spec 1029 5 845
refl 1045
law 1051
mp 1049 1050 1052
intro 1053
mp 1031 1048 1054
mp 858 1055 845
mp 942 1027 1056
+ 707 1
s 238
* 1059 5
s 1060
= 1058 1061
imp 1062 89
all 1063
imp 1064 89
* 1 1061
+ 1066 249
= 17 1067
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
imp 1065 1072
imp 1073 89
= 169 818
imp 1075 89
all 1076
imp 1077 89
imp 985 492
imp 1078 1079
all 1080
all 1081
imp 1082 89
imp 1074 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
* 707 112
s 1092
= 706 1093
imp 1094 89
all 1095
imp 1096 89
* 1 1093
+ 1098 127
= 5 1099
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
imp 1097 1104
imp 1105 89
= 7 547
imp 1107 89
all 1108
imp 1109 89
* 1 547
+ 1111 5
= 127 1112
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
imp 1110 1117
imp 1118 89
= 112 1112
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
imp 1110 1124
imp 1125 89
imp 1119 1126
imp 902 1127
all 1128
all 1129
imp 1130 89
imp 1106 1131
imp 1132 89
imp 1133 89
all 1134
imp 946 582
imp 220 1136
all 1137
= 8 238
imp 1139 89
all 1140
imp 1141 89
imp 1142 644
imp 220 1143
all 1144
* 1059 127
s 1146
= 169 1147
imp 1148 89
all 1149
imp 1150 89
* 1 1147
+ 1152 17
= 5 1153
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
imp 1151 1158
imp 1159 89
= 249 666
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
imp 664 1165
imp 1166 89
imp 1167 680
imp 1078 1168
all 1169
all 1170
imp 1171 89
imp 1160 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
imp 432 1177
imp 1145 1178
imp 280 1179
imp 432 534
imp 220 1181
all 1182
= 169 550
imp 1184 89
all 1185
imp 1186 89
* 1 550
+ 1188 17
= 5 1189
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
imp 1187 1194
imp 1195 89
= 238 820
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
imp 817 1201
imp 1202 89
= 112 820
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
imp 817 1208
imp 1209 89
imp 1203 1210
imp 658 1211
all 1212
all 1213
imp 1214 89
imp 1196 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 530 1220
imp 1183 1221
imp 526 1222
all 1223
spec 696 1 845
spec 695 5 1225
spec 1224 112 1226
spec 1180 17 1227
mp 398 1228 845
mp 1138 1229 845
= 868 17
imp 1231 89
all 1232
imp 1233 89
= 113 867
imp 1235 89
all 1236
imp 1237 89
+ 332 127
= 128 1239
imp 1240 89
all 1241
imp 1242 89
+ 1239 1
= 1244 5
imp 1245 89
all 1246
imp 1247 89
imp 1248 778
imp 1243 1249
= 938 17
imp 1251 89
all 1252
imp 1253 89
imp 108 942
imp 1254 1255
all 1256
spec 125 17 845
spec 1257 853 1258
spec 1250 5 1259
+ 17 249
= 1261 853
spec 1236 249 845
+ 1 112
= 113 1264
spec 15 17 845
spec 1265 249 1266
mp 1262 1263 1267
intro 1268
mp 1238 1260 1269
mp 1234 1270 845
mp 117 1230 1271
+ 1059 1
s 332
* 1274 5
s 1275
= 1273 1276
imp 1277 89
all 1278
imp 1279 89
* 1 1276
+ 1281 238
= 17 1282
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
imp 1280 1287
imp 1288 89
= 169 909
imp 1290 89
all 1291
imp 1292 89
* 168 976
s 1294
= 7 1295
imp 1296 89
all 1297
imp 1298 89
* 1 1295
+ 1300 5
= 1002 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 1299 1306
imp 1307 89
imp 1308 492
imp 1293 1309
all 1310
all 1311
imp 1312 89
imp 1289 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
all 1319
imp 1320 89
spec 1319 1 845
imp 918 1126
imp 902 1323
all 1324
all 1325
imp 1326 89
imp 1106 1327
imp 1328 89
spec 1086 17 845
mp 1106 845 845
= 237 818
imp 1332 89
all 1333
imp 1334 89
* 236 238
s 1336
= 7 1337
imp 1338 89
all 1339
imp 1340 89
* 1 1337
+ 1342 5
= 249 1343
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
imp 1341 1348
imp 1349 89
= 127 1343
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
imp 1341 1355
imp 1356 89
imp 1350 1357
imp 1335 1358
= 249 820
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 817 1364
imp 1365 89
imp 1203 1366
imp 1293 1367
all 1368
spec 1369 5 845
spec 1359 1 1370
mp 902 1371 845
* 236 909
s 1373
= 7 1374
imp 1375 89
all 1376
imp 1377 89
* 1 1374
+ 1379 5
= 976 1380
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
imp 1378 1385
imp 1386 89
imp 1387 1350
imp 1335 1388
imp 1308 1203
imp 1293 1390
all 1391
spec 1392 5 845
spec 1389 1 1393
mp 902 1394 845
mp 918 1395 845
mp 1119 1372 1396
intro 1397
intro 1398
gen 1399
gen 1400
mp 1326 1331 1401
intro 1402
mp 1329 1330 1403
intro 1404
mp 1088 1322 1405
intro 1406
intro 1407
mp 1130 845 845
intro 1409
intro 1410
mp 1132 845 1411
intro 1412
dne 1413
mp 1130 1408 1414
intro 1415
intro 1331
intro 1417
mp 1132 845 1418
intro 1419
dne 1420
mp 1106 1416 1421
intro 1422
mp 1133 1423 845
mp 1321 845 1424
intro 1425
gen 1426
mp 1135 1272 1427
intro 1428
dne 1429
mp 1091 845 1430
intro 1431
gen 1432
mp 937 1057 1433
intro 1434
dne 1435
intro 1436
mp 858 845 845
intro 1438
intro 1439
mp 860 845 1440
intro 1441
dne 1442
mp 858 1437 1443
intro 1444
mp 852 845 845
intro 1446
intro 1447
mp 860 845 1448
intro 1449
dne 1450
mp 852 1445 1451
intro 1452
mp 861 845 845
intro 1454
intro 1455
mp 863 845 1456
intro 1457
dne 1458
mp 861 1453 1459
intro 1460
mp 220 845 845
intro 1462
intro 1463
mp 863 845 1464
intro 1465
dne 1466
mp 220 1461 1467
intro 1468
mp 864 1469 845
mp 931 845 1470
intro 1471
gen 1472
mp 866 883 1473
intro 1474
dne 1475
gen 1476
gen 1477
gen 1478
gen 1479
mp 844 849 1480
intro 1481
= 169 127
imp 1483 89
all 1484
imp 1485 89
imp 827 1126
imp 1486 1487
all 1488
all 1489
imp 1490 89
all 1491
imp 1492 89
imp 432 1493
all 1494
= 25 17
imp 1496 89
all 1497
imp 1498 89
spec 1494 5 845
spec 92 5 845
mp 1499 1500 1501
intro 1502
= 169 353
imp 1504 89
all 1505
imp 1506 89
imp 1507 1487
all 1508
all 1509
imp 1510 89
all 1511
imp 1512 89
imp 589 1513
imp 1494 1514
all 1515
= 2 17
imp 1517 89
all 1518
imp 1519 89
= 169 0
imp 1521 89
all 1522
imp 1523 89
imp 1524 794
all 1525
all 1526
imp 1527 89
all 1528
imp 1529 89
imp 1520 1530
ind 1494
= 238 1112
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
imp 1110 1537
imp 1538 89
= 0 485
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
imp 474 1544
imp 1545 89
imp 1539 1546
imp 1524 1547
all 1548
all 1549
spec 1528 0 845
= 169 17
imp 1552 89
all 1553
imp 1554 89
spec 181 5 845
= 237 0
imp 1557 89
all 1558
imp 1559 89
= 237 5
imp 1561 89
all 1562
imp 1563 89
imp 97 1564
imp 1560 1565
= 706 17
imp 1567 89
all 1568
imp 1569 89
= 706 5
imp 1571 89
all 1572
imp 1573 89
imp 108 1574
imp 1570 1575
all 1576
spec 125 6 845
spec 1577 0 1578
spec 1566 5 1579
mp 1524 1580 845
spec 97 5 845
mp 1520 1581 1582
mp 1555 1556 1583
intro 1584
dne 1585
intro 1586
intro 1587
gen 1588
gen 1589
mp 1550 1551 1590
intro 1591
intro 1592
mp 1531 1532 1593
mp 432 845 845
= 169 707
imp 1596 89
all 1597
imp 1598 89
imp 918 680
imp 1599 1600
all 1601
all 1602
imp 1603 89
all 1604
imp 1605 89
= 332 1343
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
imp 1341 1611
imp 1612 89
imp 1613 89
all 1614
imp 827 89
all 1616
imp 1617 89
= 909 485
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
imp 474 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
all 1628
spec 502 249 845
spec 1629 127 1630
spec 1618 5 1631
= 169 1059
imp 1633 89
all 1634
imp 1635 89
imp 985 1210
imp 1636 1637
all 1638
all 1639
imp 1640 89
all 1641
imp 1642 89
* 353 249
s 1644
= 169 1645
imp 1646 89
all 1647
imp 1648 89
* 1 1645
+ 1650 17
= 5 1651
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
imp 1649 1656
imp 1657 89
imp 1366 1210
imp 811 1659
all 1660
all 1661
imp 1662 89
imp 1658 1663
imp 1664 89
imp 1665 89
all 1666
= 216 249
imp 1668 89
all 1669
imp 1670 89
= 59 238
imp 1672 89
all 1673
imp 1674 89
imp 946 1675
imp 220 1676
all 1677
* 707 238
s 1679
= 169 1680
imp 1681 89
all 1682
imp 1683 89
* 1 1680
+ 1685 17
= 5 1686
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
imp 1684 1691
imp 1692 89
= 238 911
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
imp 908 1698
imp 1699 89
= 112 911
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
imp 908 1705
imp 1706 89
imp 1700 1707
imp 902 1708
all 1709
all 1710
imp 1711 89
imp 1693 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 946 1717
imp 1678 1718
imp 1671 1719
= 216 238
imp 1721 89
all 1722
imp 1723 89
= 59 332
imp 1725 89
all 1726
imp 1727 89
imp 432 1728
imp 220 1729
all 1730
* 236 332
s 1732
= 169 1733
imp 1734 89
all 1735
imp 1736 89
* 1 1733
+ 1738 17
= 5 1739
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
imp 1737 1744
imp 1745 89
= 332 978
imp 1747 89
all 1748
imp 1749 89
imp 1750 89
imp 975 1751
imp 1752 89
= 112 978
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
imp 975 1758
imp 1759 89
imp 1753 1760
imp 658 1761
all 1762
all 1763
imp 1764 89
imp 1746 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
imp 1142 1770
imp 1731 1771
imp 1724 1772
all 1773
= 818 666
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
imp 664 1779
imp 1780 89
imp 1781 680
imp 658 1782
all 1783
all 1784
imp 1785 89
imp 654 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 432 1791
imp 647 1792
imp 280 1793
all 1794
all 1795
spec 696 5 845
spec 1796 112 1797
spec 1774 17 1798
spec 1720 1 1799
mp 526 1800 845
= 8 332
imp 1802 89
all 1803
imp 1804 89
imp 1805 1675
imp 220 1806
spec 1807 1 845
mp 220 1808 845
= 128 238
imp 1810 89
all 1811
imp 1812 89
= 25 249
imp 1814 89
all 1815
imp 1816 89
imp 942 108
imp 1817 1818
spec 125 1 845
spec 124 112 1820
spec 1819 249 1821
mp 530 1822 845
mp 1813 1823 845
mp 1142 1809 1824
intro 1825
intro 1826
gen 1827
mp 537 1801 1828
= 965 127
imp 1830 89
all 1831
imp 1832 89
= 25 818
imp 1834 89
all 1835
imp 1836 89
imp 1001 108
imp 1837 1838
spec 124 238 1820
spec 1839 112 1840
* 353 332
s 1842
= 7 1843
imp 1844 89
all 1845
imp 1846 89
* 1 1843
+ 1848 5
= 818 1849
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
imp 1847 1854
imp 1855 89
= 8 818
imp 1857 89
all 1858
imp 1859 89
imp 1856 1860
= 8 909
imp 1862 89
all 1863
imp 1864 89
imp 918 1865
all 1866
= 976 485
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
imp 474 1872
imp 1873 89
= 8 976
imp 1875 89
all 1876
imp 1877 89
imp 1874 1878
all 1879
all 1880
spec 701 238 845
spec 1881 249 1882
spec 1867 17 1883
spec 1861 1 1884
mp 1613 1885 845
mp 1805 1841 1886
mp 1833 1887 845
mp 530 1829 1888
= 169 1274
imp 1890 89
all 1891
imp 1892 89
imp 1308 1707
imp 1893 1894
all 1895
all 1896
imp 1897 89
all 1898
imp 1899 89
spec 1898 1 845
= 5 249
imp 1902 89
* 236 818
s 1904
= 7 1905
imp 1906 89
all 1907
imp 1908 89
* 1 1905
+ 1910 5
= 238 1911
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
imp 1909 1916
imp 1917 89
= 127 1911
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
imp 1909 1923
imp 1924 89
imp 1918 1925
imp 336 1926
= 249 978
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
imp 975 1932
imp 1933 89
imp 1753 1934
imp 1078 1935
all 1936
spec 1937 5 845
spec 1927 1 1938
mp 811 1939 845
* 236 976
s 1941
= 7 1942
imp 1943 89
all 1944
imp 1945 89
* 1 1942
+ 1947 5
= 1002 1948
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
imp 1946 1953
imp 1954 89
imp 1955 1918
imp 336 1956
* 168 1002
s 1958
= 7 1959
imp 1960 89
all 1961
imp 1962 89
v n12
* 1 1959
+ 1965 5
= 1964 1966
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
imp 1963 1971
imp 1972 89
imp 1973 1753
imp 1078 1974
all 1975
spec 1976 5 845
spec 1957 1 1977
mp 811 1978 845
mp 985 1979 845
mp 1366 1940 1980
intro 1981
= 25 238
imp 1983 89
all 1984
imp 1985 89
= 17 1
imp 1987 89
imp 1988 1564
imp 121 1989
spec 210 5 845
spec 1990 249 1991
= 237 6
imp 1993 89
all 1994
imp 1995 89
imp 1996 121
spec 420 5 845
spec 1997 249 1998
mp 1636 1999 845
mp 1986 1992 2000
mp 1903 2001 845
mp 811 1982 2002
mp 1210 845 2003
intro 2004
* 6 818
s 2006
= 169 2007
imp 2008 89
all 2009
imp 2010 89
* 1 2007
+ 2012 17
= 127 2013
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
imp 2011 2018
imp 2019 89
= 1 17
refl 5
law 2022
subst 2021 5 249 845 2023
* 1059 909
s 2025
= 7 2026
imp 2027 89
all 2028
imp 2029 89
* 1 2026
+ 2031 5
= 976 2032
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
imp 2030 2037
imp 2038 89
* 1274 818
s 2040
= 7 2041
imp 2042 89
all 2043
imp 2044 89
* 1 2041
+ 2046 5
= 127 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
imp 2045 2052
imp 2053 89
= 706 2026
imp 2055 89
all 2056
imp 2057 89
+ 2031 127
= 976 2059
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
imp 2058 2064
imp 2065 89
* 1274 976
s 2067
= 1058 2068
imp 2069 89
all 2070
imp 2071 89
* 1 2068
+ 2073 249
= 1002 2074
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 2072 2079
imp 2080 89
= 7 2068
imp 2082 89
all 2083
imp 2084 89
+ 2073 5
= 1002 2086
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
imp 2085 2091
imp 2092 89
= 127 1
imp 2093 2094
imp 2081 2095
s 818
* 2097 1002
s 2098
= 169 2099
imp 2100 89
all 2101
imp 2102 89
* 1 2099
+ 2104 17
= 1964 2105
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
imp 2103 2110
imp 2111 89
= 7 2099
imp 2113 89
all 2114
imp 2115 89
+ 2104 5
= 1964 2117
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
imp 2116 2122
imp 2123 89
imp 2124 104
imp 2112 2125
all 2126
* 236 1964
s 2128
= 169 2129
imp 2130 89
all 2131
imp 2132 89
v n13
* 1 2129
+ 2135 17
= 2134 2136
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
imp 2133 2141
imp 2142 89
= 7 2129
imp 2144 89
all 2145
imp 2146 89
+ 2135 5
= 2134 2148
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
imp 2147 2153
imp 2154 89
imp 2155 104
imp 2143 2156
all 2157
all 2158
v n14
= 2160 251
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
imp 248 2165
imp 2166 89
= 2160 760
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
imp 759 2172
imp 2173 89
imp 2174 104
imp 2167 2175
all 2176
all 2177
all 2178
spec 773 909 845
spec 2179 818 2180
spec 2159 249 2181
spec 2127 112 2182
spec 2096 1 2183
mp 2066 2184 845
mp 2039 2185 845
subst 2054 112 1 2186 845
intro 2187
* 6 976
s 2189
= 169 2190
imp 2191 89
all 2192
imp 2193 89
* 1 2190
+ 2195 17
= 1002 2196
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
imp 2194 2201
imp 2202 89
= 1 238
refl 249
law 2205
subst 2204 249 5 2024 2206
subst 2203 5 249 2207 845
mp 2039 2188 2208
subst 2020 249 5 2024 2209
mp 1210 845 2210
intro 2211
mp 1903 2005 2212
intro 2213
dne 2214
intro 2215
intro 2216
gen 2217
gen 2218
mp 1640 1901 2219
intro 2220
intro 2221
mp 1662 845 845
intro 2223
intro 2224
mp 1664 845 2225
intro 2226
dne 2227
mp 1662 2222 2228
intro 2229
mp 1658 845 845
intro 2231
intro 2232
mp 1664 845 2233
intro 2234
dne 2235
mp 1658 2230 2236
intro 2237
mp 1665 2238 845
mp 1900 845 2239
intro 2240
gen 2241
mp 1667 1889 2242
intro 2243
dne 2244
mp 1643 845 2245
intro 2246
gen 2247
mp 1615 1632 2248
intro 2249
dne 2250
mp 1606 845 2251
intro 2252
gen 2253
mp 1492 1595 2254
intro 2255
dne 2256
intro 2257
= 25 168
imp 2259 89
all 2260
imp 2261 89
imp 186 108
imp 2262 2263
spec 124 193 1820
spec 2264 17 2265
spec 102 1 845
mp 102 2266 2267
mp 589 2268 845
mp 432 2258 2269
intro 2270
intro 2271
gen 2272
mp 1516 1594 2273
mp 1495 1503 2274
intro 2275
intro 2276
intro 2277
gen 2278
gen 2279
gen 2280
gen 2281
mp 807 1482 2282
intro 2283
+ 621 5
= 2285 249
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
imp 759 2290
imp 2291 89
+ 621 17
= 2293 249
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
imp 248 2298
imp 2299 89
= 237 1645
imp 2301 89
all 2302
imp 2303 89
* 1645 1
+ 2305 112
= 2306 238
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
imp 2304 2311
imp 2312 89
= 7 1645
imp 2314 89
all 2315
imp 2316 89
+ 2305 5
= 2318 238
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
imp 2317 2323
imp 2324 89
imp 2325 1987
imp 2313 2326
* 1680 1
+ 2328 17
= 2329 332
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
imp 1684 2334
imp 2335 89
= 7 1680
imp 2337 89
all 2338
imp 2339 89
+ 2328 5
= 2341 332
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
imp 2340 2346
imp 2347 89
imp 2348 104
imp 2336 2349
all 2350
= 730 818
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
imp 729 2356
imp 2357 89
= 456 818
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
imp 454 2363
imp 2364 89
imp 2365 104
imp 2358 2366
all 2367
all 2368
spec 749 127 845
spec 2369 469 2370
spec 2351 5 2371
spec 2327 1 2372
+ 1650 5
= 238 2374
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
imp 2317 2379
imp 2380 89
imp 2381 2325
* 660 1
+ 2383 5
= 2384 332
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
imp 664 2389
imp 2390 89
imp 673 2391
all 2392
= 818 485
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
imp 474 2398
imp 2399 89
= 476 818
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
imp 474 2405
imp 2406 89
imp 2400 2407
all 2408
all 2409
spec 754 127 845
spec 2410 112 2411
spec 2393 17 2412
spec 2382 5 2413
mp 258 2414 845
mp 2300 2373 2415
spec 2382 1 2413
mp 767 2417 845
mp 2292 2416 2418
intro 2419
intro 2420
gen 2421
gen 2422
gen 2423
gen 2424
gen 2425
mp 774 2284 2426
intro 2427
mp 474 845 845
intro 2429
intro 2430
mp 491 845 2431
intro 2432
dne 2433
mp 474 845 2434
mp 489 845 845
intro 2436
intro 2437
mp 491 845 2438
intro 2439
dne 2440
spec 2295 1 845
* 244 5
+ 2443 17
= 2444 1
= 1 249
refl 127
law 2447
subst 2446 127 485 845 2448
= 2444 42
= 621 250
spec 66 470 845
spec 2451 1 2452
refl 476
law 2454
subst 2450 475 484 2453 2455
subst 2445 485 127 2449 2456
mp 477 2442 2457
intro 2458
mp 2297 845 2459
intro 2460
gen 2461
mp 488 2441 2462
intro 2463
dne 2464
mp 480 2435 2465
intro 2466
intro 2467
gen 2468
gen 2469
gen 2470
gen 2471
mp 755 2428 2472
intro 2473
imp 716 89
all 2475
= 112 17
+ 354 17
= 712 2478
+ 1 127
= 2480 1264
= 127 112
imp 2481 2482
+ 1 249
= 2484 13
= 249 5
imp 2485 2486
all 2487
spec 46 112 845
spec 2488 17 2489
spec 2483 354 2490
* 707 17
+ 2492 127
= 2493 1
= 238 1
* 707 1
+ 2496 112
+ 2492 112
= 2497 2498
imp 432 1987
imp 121 2500
spec 214 5 845
spec 2501 1 2502
= 237 707
imp 2504 89
all 2505
imp 2506 89
= 706 1059
imp 2508 89
all 2509
imp 2510 89
+ 884 112
= 2512 238
+ 2496 127
= 2514 238
imp 2515 204
imp 2513 2516
imp 2511 2517
= 1058 1274
imp 2519 89
all 2520
imp 2521 89
+ 1060 127
= 2523 332
* 1059 1
+ 2525 249
= 2526 332
imp 2527 204
imp 2524 2528
imp 2522 2529
all 2530
= 1273 2097
imp 2532 89
all 2533
imp 2534 89
+ 1275 249
= 2536 818
* 1274 1
+ 2538 17
= 2539 818
imp 2540 204
imp 2537 2541
imp 2535 2542
all 2543
all 2544
s 909
= 706 2546
imp 2547 89
all 2548
imp 2549 89
* 2097 5
+ 2551 112
= 2552 909
* 2097 1
+ 2554 17
= 2555 909
imp 2556 204
imp 2553 2557
imp 2550 2558
all 2559
all 2560
all 2561
= 712 976
= 715 976
imp 2564 204
imp 2563 2565
imp 711 2566
all 2567
all 2568
all 2569
all 2570
spec 724 249 845
spec 2571 127 2572
spec 2562 17 2573
spec 2545 112 2574
spec 2531 1 2575
spec 2518 5 2576
mp 2507 2577 845
mp 716 2578 845
mp 713 2579 845
mp 108 2503 2580
= 1058 1059
imp 2582 89
all 2583
imp 2584 89
= 2493 238
= 2497 238
imp 2587 432
imp 2586 2588
imp 2585 2589
= 1273 1274
imp 2591 89
all 2592
imp 2593 89
+ 1060 249
= 2595 332
+ 2525 127
= 2597 332
imp 2598 204
imp 2596 2599
imp 2594 2600
all 2601
+ 1274 1
= 2603 2097
imp 2604 89
all 2605
imp 2606 89
+ 1275 238
= 2608 818
imp 2609 2541
imp 2607 2610
all 2611
all 2612
spec 2562 112 2573
spec 2613 17 2614
spec 2602 5 2615
spec 2590 1 2616
mp 711 2617 845
mp 713 2618 845
mp 716 2619 845
mp 204 2581 2620
subst 2021 5 1 2621 2023
refl 1
law 2623
subst 275 1 5 2622 2624
refl 2478
law 2626
subst 2499 5 1 2625 2627
= 1 2512
refl 715
law 2630
subst 2629 715 249 845 2631
subst 2495 715 2478 2628 2632
subst 2494 249 2478 2633 845
mp 2479 2491 2634
mp 2477 845 2635
intro 2636
gen 2637
mp 2476 845 2638
intro 2639
dne 2640
mp 37 845 2641
intro 2642
gen 2643
mp 733 845 2644
intro 2645
dne 2646
intro 2647
mp 741 845 845
intro 2649
intro 2650
mp 743 845 2651
intro 2652
dne 2653
mp 741 2648 2654
intro 2655
mp 454 845 845
intro 2657
intro 2658
mp 743 845 2659
intro 2660
dne 2661
mp 454 2656 2662
intro 2663
mp 744 2664 845
intro 2665
mp 734 845 845
intro 2667
intro 2668
mp 736 845 2669
intro 2670
dne 2671
mp 734 2666 2672
intro 2673
mp 729 845 845
intro 2675
intro 2676
mp 736 845 2677
intro 2678
dne 2679
mp 729 2674 2680
intro 2681
mp 737 2682 845
intro 2683
intro 2684
gen 2685
gen 2686
gen 2687
gen 2688
mp 750 2474 2689
intro 2690
s 2493
+ 2692 1
= 2693 2493
imp 2694 89
all 2695
imp 2696 89
spec 181 712 845
+ 2512 1
= 2699 2493
imp 2700 89
all 2701
imp 2702 89
= 2693 2512
imp 2704 89
all 2705
imp 2706 89
* 1059 112
+ 2708 249
s 2709
+ 2710 1
* 1059 17
+ 2712 127
= 2711 2713
imp 2714 89
all 2715
imp 2716 89
+ 2713 1
= 2718 5
imp 2719 89
all 2720
imp 2721 89
= 2711 5
imp 2723 89
all 2724
imp 2725 89
imp 2722 2726
imp 2717 2727
* 1274 127
+ 2729 238
s 2730
+ 2731 1
= 2732 17
imp 2733 89
all 2734
imp 2735 89
= 2732 5
imp 2737 89
all 2738
imp 2739 89
imp 108 2740
imp 2736 2741
all 2742
s 712
spec 125 2744 845
spec 2743 715 2745
spec 2728 712 2746
+ 2492 707
+ 2748 1
= 2749 2512
imp 2750 89
all 2751
imp 2752 89
= 2693 2748
imp 2754 89
all 2755
imp 2756 89
+ 2708 1059
= 2711 2758
imp 2759 89
all 2760
imp 2761 89
+ 2758 1
= 2763 5
imp 2764 89
all 2765
imp 2766 89
imp 2767 2726
imp 2762 2768
+ 354 353
spec 2743 2770 2745
spec 2769 715 2771
+ 2492 353
+ 2773 1
= 2774 2748
imp 2775 89
all 2776
imp 2777 89
= 2693 2773
imp 2779 89
all 2780
imp 2781 89
+ 2708 707
= 2711 2783
imp 2784 89
all 2785
imp 2786 89
+ 2783 1
= 2788 5
imp 2789 89
all 2790
imp 2791 89
imp 2792 2726
imp 2787 2793
+ 354 236
spec 2743 2795 2745
spec 2794 2770 2796
= 2744 2795
= 2692 1
imp 2799 2726
spec 110 2744 845
spec 2800 2795 2801
= 1 2773
addS 354 112
law 2804
refl 2795
law 2806
subst 2803 2795 2744 2805 2807
mp 2798 2802 2808
mp 2782 2797 2809
+ 2492 1
= 2811 2492
imp 2812 89
all 2813
imp 2814 89
+ 2708 1
= 2816 2708
imp 2817 89
all 2818
imp 2819 89
= 1058 5
imp 2821 89
all 2822
imp 2823 89
+ 2708 5
= 2788 2825
imp 2826 89
all 2827
imp 2828 89
imp 2824 2829
imp 2820 2830
+ 2729 1
= 2832 2729
imp 2833 89
all 2834
imp 2835 89
+ 2729 17
+ 2837 1
+ 2729 5
= 2838 2839
imp 2840 89
all 2841
imp 2842 89
imp 108 2843
imp 2836 2844
all 2845
* 2097 249
+ 2847 1
= 2848 112
imp 2849 89
all 2850
imp 2851 89
+ 2847 17
+ 2853 1
= 2854 135
imp 2855 89
all 2856
imp 2857 89
imp 108 2858
imp 2852 2859
all 2860
all 2861
spec 144 354 845
spec 2862 354 2863
spec 2846 236 2864
spec 2831 353 2865
spec 92 354 845
mp 2815 2866 2867
mp 711 2868 845
mp 2778 2810 2869
mp 2757 2772 2870
+ 884 1
= 2872 2512
imp 2873 89
all 2874
imp 2875 89
= 2749 884
imp 2877 89
all 2878
imp 2879 89
= 2763 2712
imp 2881 89
all 2882
imp 2883 89
+ 2712 1
= 2885 5
imp 2886 89
all 2887
imp 2888 89
imp 2889 2767
imp 2884 2890
+ 2729 1274
+ 2892 1
= 2893 17
imp 2894 89
all 2895
imp 2896 89
= 2893 5
imp 2898 89
all 2899
imp 2900 89
imp 108 2901
imp 2897 2902
all 2903
spec 125 2770 845
spec 2904 714 2905
spec 2891 715 2906
* 707 168
+ 2908 1
= 2909 884
imp 2910 89
all 2911
imp 2912 89
= 2749 2908
imp 2914 89
all 2915
imp 2916 89
* 1059 236
= 2763 2918
imp 2919 89
all 2920
imp 2921 89
+ 2918 1
= 2923 5
imp 2924 89
all 2925
imp 2926 89
imp 2927 2767
imp 2922 2928
* 353 6
spec 2904 2930 2905
spec 2929 714 2931
= 2770 2930
= 2748 1
imp 2934 2767
spec 110 2770 845
spec 2935 2930 2936
= 1 2908
mulS 353 5
law 2939
refl 2930
law 2941
subst 2938 2930 2770 2940 2942
mp 2933 2937 2943
mp 2917 2932 2944
= 1058 707
imp 2946 89
all 2947
imp 2948 89
= 1273 1059
imp 2950 89
all 2951
imp 2952 89
= 2923 1060
imp 2954 89
all 2955
imp 2956 89
imp 1564 2957
imp 2953 2958
= 2603 1274
imp 2960 89
all 2961
imp 2962 89
* 1274 17
+ 2964 1
= 2965 1275
imp 2966 89
all 2967
imp 2968 89
imp 108 2969
imp 2963 2970
all 2971
+ 2097 1
= 2973 112
imp 2974 89
all 2975
imp 2976 89
* 2097 17
+ 2978 1
= 2979 148
imp 2980 89
all 2981
imp 2982 89
imp 108 2983
imp 2977 2984
all 2985
all 2986
spec 157 353 845
spec 2987 353 2988
spec 2972 6 2989
spec 2959 1 2990
spec 92 353 845
mp 2949 2991 2992
mp 186 2993 845
mp 2913 2945 2994
mp 2880 2907 2995
= 715 715
spec 2874 17 845
mp 2997 2998 2631
intro 2999
mp 2876 2996 3000
mp 2753 2871 3001
mp 2707 2747 3002
= 715 712
= 2512 1
imp 3005 2722
spec 110 715 845
spec 3006 712 3007
= 1 2493
refl 712
law 3010
subst 3009 712 249 845 3011
subst 3005 249 712 3012 845
mp 3004 3008 3013
mp 2703 3003 3014
mp 2697 2698 3015
intro 3016
imp 204 89
spec 704 1 845
spec 703 5 3019
mp 3018 3020 845
mp 186 3017 3021
intro 3022
dne 3023
intro 3024
intro 3025
intro 3026
gen 3027
gen 3028
gen 3029
gen 3030
gen 3031
gen 3032
mp 725 2691 3033
intro 3034
spec 210 1 845
spec 209 5 3036
imp 440 432
spec 206 5 845
spec 3038 1 3039
mp 200 3040 845
mp 204 3037 3041
imp 1987 121
spec 110 5 845
spec 3043 1 3044
subst 275 1 5 845 2624
mp 104 3045 3046
mp 108 845 3047
intro 3048
mp 276 3042 3049
intro 3050
gen 3051
gen 3052
mp 705 3035 3053
intro 3054
+ 5 484
= 3056 127
spec 1815 484 845
* 5 244
+ 17 3059
= 3060 1
= 25 42
spec 15 5 845
spec 3062 484 3063
subst 3061 485 127 2449 3064
mp 3057 3058 3065
intro 3066
mp 1817 845 3067
intro 3068
gen 3069
mp 488 2441 3070
intro 3071
dne 3072
intro 3073
gen 3074
gen 3075
gen 3076
gen 3077
mp 702 3055 3078
intro 3079
= 7 127
imp 3081 89
all 3082
imp 3083 89
* 6 249
s 3085
* 3086 1
* 1645 17
s 3088
= 3087 3089
imp 3090 89
all 3091
imp 3092 89
imp 3084 3093
all 3094
imp 3095 89
all 3096
imp 204 534
imp 220 3098
all 3099
* 6 238
s 3101
* 3102 1
* 1337 17
s 3104
= 3103 3105
imp 3106 89
all 3107
imp 3108 89
imp 589 3109
all 3110
imp 3111 89
all 3112
imp 3113 89
imp 3100 3114
imp 526 3115
spec 606 17 845
spec 3116 5 3117
mp 280 3118 845
mp 647 3119 845
+ 1650 112
= 5 3121
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
imp 2304 3126
imp 3127 89
imp 827 1210
imp 811 3129
all 3130
all 3131
imp 3132 89
imp 3128 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
s 2443
* 243 249
+ 3140 17
* 3139 3141
+ 249 3142
= 3143 251
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
imp 248 3148
imp 3149 89
* 1680 112
s 3151
* 1679 332
+ 3153 127
* 3152 3154
+ 332 3155
= 3156 666
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
imp 664 3161
imp 3162 89
imp 673 3163
imp 658 3164
all 3165
all 3166
imp 3167 89
imp 3150 3168
imp 3169 89
s 475
* 469 127
+ 3172 5
* 3171 3173
+ 127 3174
spec 3136 3175 845
= 25 243
imp 3177 89
all 3178
imp 3179 89
imp 121 1996
spec 175 5 845
spec 3181 469 3182
= 128 243
imp 3184 89
all 3185
imp 3186 89
= 25 127
imp 3188 89
all 3189
imp 3190 89
= 113 249
imp 3192 89
all 3193
imp 3194 89
imp 942 121
imp 3195 3196
= 128 17
imp 3198 89
all 3199
imp 3200 89
imp 108 778
imp 3201 3202
all 3203
spec 125 5 845
spec 3204 112 3205
spec 3197 469 3206
mp 3191 3207 845
* 51 127
+ 3209 1
= 3210 243
imp 3211 89
all 3212
imp 3213 89
= 128 3209
imp 3215 89
all 3216
imp 3217 89
* 51 249
= 938 3219
imp 3220 89
all 3221
imp 3222 89
+ 3219 1
= 3224 5
imp 3225 89
all 3226
imp 3227 89
imp 3228 942
imp 3223 3229
= 950 17
imp 3231 89
all 3232
imp 3233 89
imp 108 954
imp 3234 3235
all 3236
* 51 112
spec 125 112 845
spec 3237 3238 3239
spec 3230 469 3240
= 112 3238
imp 2094 942
spec 110 112 845
spec 3243 3238 3244
= 1 3209
spec 56 112 845
refl 3238
law 3248
subst 3246 3238 112 3247 3249
mp 3242 3245 3250
mp 3218 3241 3251
= 128 127
imp 3253 89
all 3254
imp 3255 89
= 216 236
imp 3257 89
all 3258
imp 3259 89
= 216 353
imp 3261 89
all 3262
imp 3263 89
= 3224 354
imp 3265 89
all 3266
imp 3267 89
imp 942 3268
imp 3264 3269
= 216 707
imp 3271 89
all 3272
imp 3273 89
* 51 17
+ 3275 1
= 3276 884
imp 3277 89
all 3278
imp 3279 89
imp 108 3280
imp 3274 3281
all 3282
= 3276 148
imp 3284 89
all 3285
imp 3286 89
imp 108 3287
imp 280 3288
all 3289
all 3290
spec 157 51 845
spec 3291 168 3292
spec 3283 112 3293
spec 3270 112 3294
spec 393 17 845
mp 3260 3295 3296
spec 92 112 845
mp 3256 3297 3298
mp 3214 3252 3299
mp 3187 3208 3300
mp 3180 3183 3301
mp 248 845 3302
* 1 3173
+ 3304 127
* 3305 470
+ 3306 5
= 3175 3307
spec 3145 3305 845
s 621
* 3310 3141
+ 249 3311
* 1 3141
+ 3313 249
* 3314 244
+ 3315 17
= 3312 3316
s 2305
* 1644 238
+ 3319 5
* 3318 3320
+ 238 3321
* 1 3320
+ 3323 238
* 3324 1645
+ 3325 5
= 3322 3326
all 3327
s 2328
* 1679 17
+ 3330 5
* 3329 3331
+ 17 3332
* 1 3331
+ 3334 17
* 3335 1680
+ 3336 5
= 3333 3337
all 3338
all 3339
spec 619 469 845
spec 3340 127 3341
spec 3328 5 3342
spec 3317 1 3343
mp 3308 3309 3344
intro 3345
mp 3147 3303 3346
intro 3347
mp 3150 845 3348
= 2383 3155
imp 3350 89
all 3351
imp 3352 89
= 818 1739
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
imp 1737 3358
imp 3359 89
* 1733 1
= 3361 5
imp 3362 89
all 3363
imp 3364 89
+ 818 5
= 3366 1739
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
imp 1737 3371
imp 3372 89
imp 3365 3373
imp 3360 3374
+ 3319 112
* 3089 3376
* 353 818
s 3378
= 169 3379
imp 3380 89
all 3381
imp 3382 89
* 1 3379
+ 3384 17
= 909 3385
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
imp 3383 3390
imp 3391 89
* 3379 1
= 3393 5
imp 3394 89
all 3395
imp 3396 89
+ 909 5
= 3398 3385
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
imp 3383 3403
imp 3404 89
imp 3397 3405
imp 3392 3406
all 3407
= 169 1374
imp 3409 89
all 3410
imp 3411 89
+ 1379 17
= 976 3413
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
imp 3412 3418
imp 3419 89
* 1374 1
= 3421 5
imp 3422 89
all 3423
imp 3424 89
+ 976 5
= 3426 3413
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
imp 3412 3431
imp 3432 89
imp 3425 3433
imp 3420 3434
all 3435
all 3436
= 1002 251
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
imp 248 3442
imp 3443 89
+ 1002 5
= 3445 251
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
imp 248 3450
imp 3451 89
imp 625 3452
imp 3444 3453
all 3454
all 3455
all 3456
spec 639 238 845
spec 3457 249 3458
spec 3437 5 3459
spec 3408 1 3460
spec 3375 3377 3461
mp 673 3462 845
= 2383 3152
imp 3464 89
all 3465
imp 3466 89
* 1059 332
s 3468
* 3469 127
s 3470
= 3361 3471
imp 3472 89
all 3473
imp 3474 89
* 3471 5
= 3361 3476
imp 3477 89
all 3478
imp 3479 89
imp 3475 3480
= 3393 17
imp 3482 89
all 3483
imp 3484 89
= 3393 69
imp 3486 89
all 3487
imp 3488 89
imp 3485 3489
all 3490
spec 417 3086 845
spec 3491 3089 3492
spec 3481 3376 3493
= 7 238
imp 3495 89
all 3496
imp 3497 89
* 6 332
s 3499
* 3500 1
= 3501 3471
imp 3502 89
all 3503
imp 3504 89
imp 3498 3505
spec 3506 5 845
mp 658 3507 845
mp 3467 3494 3508
mp 3353 3463 3509
intro 3510
intro 3511
gen 3512
gen 3513
mp 3167 3349 3514
intro 3515
mp 3170 3176 3516
intro 3517
mp 3138 845 3518
intro 3519
gen 3520
mp 3097 3120 3521
intro 3522
dne 3523
intro 3524
intro 3525
intro 3526
gen 3527
gen 3528
gen 3529
gen 3530
mp 697 3080 3531
intro 3532
mp 248 845 845
intro 3534
intro 3535
mp 257 845 3536
intro 3537
dne 3538
mp 248 845 3539
mp 255 845 845
intro 3541
intro 3542
mp 257 845 3543
intro 3544
dne 3545
+ 238 17
= 3547 3121
imp 3548 89
all 3549
imp 3550 89
= 2305 17
imp 3552 89
all 3553
+ 332 112
+ 1685 127
= 3555 3556
imp 3557 89
all 3558
imp 3559 89
* 8 1645
+ 3561 112
= 3547 3562
spec 3558 8 845
* 18 1680
+ 3565 127
= 1264 3566
* 5 1645
+ 3568 112
= 1 332
refl 238
law 3571
subst 3570 238 3569 845 3572
* 17 1680
+ 3574 127
+ 3575 1
= 3576 3566
= 1 112
* 1680 5
= 1 3579
refl 2305
law 3581
subst 3580 2305 17 845 3582
refl 17
law 3584
subst 3578 17 2305 3583 3585
+ 3575 3579
= 3587 1
* 127 249
* 1 3589
* 1 249
* 5 3589
* 5 249
+ 3593 112
+ 3592 3594
+ 5 3595
+ 3591 3596
+ 3590 3597
+ 1 3598
= 1 3566
= 3566 1
+ 3592 3593
+ 5 3602
+ 3591 3603
+ 3590 3604
+ 1 3605
+ 3606 112
* 249 238
* 5 3608
* 5 238
* 17 3608
* 17 238
+ 3611 3612
+ 17 3613
+ 3610 3614
+ 3609 3615
+ 5 3616
+ 3617 127
= 3618 1
+ 3605 112
+ 1 3620
+ 3616 127
+ 5 3622
= 3623 8
= 3622 1
+ 3604 112
+ 3590 3626
+ 3615 127
+ 3609 3628
+ 3609 1
= 3629 3630
= 3628 1
+ 3603 112
+ 3591 3633
+ 3614 127
+ 3610 3635
+ 3610 1
= 3636 3637
= 3635 1
+ 3602 112
+ 5 3640
+ 3613 127
+ 17 3642
= 3643 25
+ 3613 1
+ 3612 1
+ 3611 3646
= 3645 3647
* 238 332
* 112 3649
+ 3650 5
+ 3651 1
+ 3650 8
= 3652 3653
all 3654
spec 23 3592 845
spec 3655 3593 3656
spec 3648 112 3657
refl 3641
law 3659
subst 3644 3640 3595 3658 3660
+ 3614 1
+ 17 3645
= 3662 3663
+ 112 8
= 159 3665
all 3666
spec 23 5 845
spec 3667 3602 3668
spec 3664 112 3669
subst 3639 3641 3596 3661 3670
refl 3634
law 3672
subst 3638 3633 3596 3671 3673
+ 3615 1
+ 3610 3662
= 3675 3676
* 17 332
+ 3678 5
+ 3679 1
+ 3678 8
= 3680 3681
all 3682
spec 23 3591 845
spec 3683 3603 3684
spec 3677 112 3685
subst 3632 3634 3597 3674 3686
refl 3627
law 3688
subst 3631 3626 3597 3687 3689
+ 3616 1
+ 3609 3675
= 3691 3692
* 17 3649
+ 3694 5
+ 3695 1
+ 3694 8
= 3696 3697
all 3698
spec 23 3590 845
spec 3699 3604 3700
spec 3693 112 3701
subst 3625 3627 3598 3690 3702
refl 3621
law 3704
subst 3624 3620 3598 3703 3705
+ 3617 1
+ 5 3691
= 3707 3708
spec 23 1 845
spec 22 3605 3710
spec 3709 112 3711
subst 3619 3621 3599 3706 3712
= 3566 2480
= 3565 1
+ 3589 249
+ 51 3716
* 13 3717
+ 3608 238
+ 51 3719
* 286 3720
= 3721 1
+ 3590 3591
+ 1 3723
+ 3724 3603
+ 3609 3610
+ 5 3726
+ 3727 3614
= 3728 1
+ 3723 3603
+ 1 3730
+ 3726 3614
+ 5 3732
= 3733 8
+ 3726 1
+ 3609 3637
= 3735 3736
spec 3699 3591 3700
spec 3737 3603 3738
refl 3731
law 3740
subst 3734 3730 3605 3739 3741
+ 3727 1
+ 5 3735
= 3743 3744
spec 22 3723 3710
spec 3745 3603 3746
subst 3729 3731 3606 3742 3747
* 1 3717
* 5 3717
+ 3749 3750
* 5 3720
* 17 3720
+ 3752 3753
= 3754 1
+ 3724 3750
+ 3727 3753
= 3757 3743
= 3753 1
* 5 51
* 5 3716
+ 3760 3761
* 17 51
* 17 3719
+ 3763 3764
= 3765 1
+ 5 3761
+ 17 3764
= 3768 25
+ 3608 1
* 17 3770
+ 3611 70
= 3771 3772
* 112 8
+ 148 281
= 3774 3775
all 3776
spec 74 5 845
spec 3777 3589 3778
spec 3773 249 3779
refl 3767
law 3781
subst 3769 3761 3602 3780 3782
+ 1 3764
= 3765 3784
spec 53 5 845
refl 3762
law 3787
subst 3785 3760 5 3786 3788
subst 3766 3767 3603 3783 3789
* 17 216
+ 3763 70
= 3791 3792
spec 3777 51 3778
spec 3793 3716 3794
subst 3759 3762 3603 3790 3795
refl 3756
law 3797
subst 3758 3750 3603 3796 3798
+ 1 3753
= 3754 3800
= 3752 1
* 1 3716
+ 52 3803
* 5 3719
+ 3760 3805
= 3806 1
+ 1 3803
+ 5 3805
= 3809 8
* 5 3770
+ 3609 59
= 3811 3812
spec 74 1 845
spec 73 3589 3814
spec 3813 249 3815
refl 3808
law 3817
subst 3810 3803 3723 3816 3818
+ 1 3805
= 3806 3820
spec 53 1 845
refl 3804
law 3823
subst 3821 52 1 3822 3824
subst 3807 3808 3724 3819 3825
* 5 216
+ 3760 59
= 3827 3828
spec 73 51 3814
spec 3829 3716 3830
subst 3802 3804 3724 3826 3831
refl 3751
law 3833
subst 3801 3749 3724 3832 3834
subst 3755 3756 3725 3799 3835
* 286 1
+ 59 70
= 3837 3838
spec 80 1 845
spec 79 5 3840
spec 3839 3717 3841
subst 3722 3751 3725 3836 3842
subst 3722 3725 3606 3748 3843
* 13 1645
* 286 1680
= 3846 3837
= 1680 1
+ 3716 51
+ 3719 51
= 3850 1
+ 51 249
+ 3589 3852
+ 3608 216
+ 51 3770
= 3854 3855
+ 3649 8
+ 3649 1
+ 5 3858
= 3857 3859
all 3860
spec 34 3589 845
spec 3861 51 3862
spec 3856 249 3863
+ 249 51
+ 3589 3865
+ 238 51
+ 3608 3867
= 3868 3770
+ 1 238
= 950 3870
spec 15 249 845
spec 3871 51 3872
refl 3866
law 3874
subst 3869 3865 3852 3873 3875
+ 3719 1
+ 3608 950
= 3877 3878
+ 3649 5
+ 3880 1
= 3881 3857
all 3882
spec 23 3589 845
spec 3883 249 3884
spec 3879 51 3885
subst 3851 3866 3853 3876 3886
subst 3851 3853 3717 3864 3887
s 3716
= 1 3850
+ 3716 0
s 3891
+ 3719 0
s 3893
= 3894 193
add0 3716
law 3896
refl 3892
law 3898
subst 3895 3891 3716 3897 3899
addS 3716 0
law 3901
subst 3851 3892 3889 3900 3902
refl 3849
law 3904
subst 3890 3849 3889 3903 3905
= 1680 193
= 1679 1
+ 51 127
* 3909 249
* 3852 238
= 3911 1
+ 249 3589
spec 3871 3589 3872
+ 3219 3589
* 51 238
+ 3916 3608
+ 1 3608
= 3917 3918
spec 56 249 845
refl 3915
law 3921
subst 3919 3219 249 3920 3922
* 3852 1
* 249 1
+ 55 3925
= 3924 3926
+ 51 5
* 3928 1
+ 55 59
= 3929 3930
all 3931
spec 80 51 845
spec 3932 127 3933
spec 3927 249 3934
subst 3912 3915 3913 3923 3935
subst 3912 3913 3716 3914 3936
* 1 238
= 1679 3938
= 707 1
+ 127 51
= 938 2484
spec 15 127 845
spec 3942 51 3943
= 1 3865
= 3865 1
+ 127 0
s 3947
+ 249 0
s 3949
= 3950 193
add0 127
law 3952
refl 3948
law 3954
subst 3951 3947 127 3953 3955
addS 127 0
law 3957
subst 3946 3948 353 3956 3958
refl 3941
law 3960
subst 3945 3941 353 3959 3961
subst 3940 3941 3909 3944 3962
refl 1644
law 3964
subst 3939 353 3909 3963 3965
subst 3908 3910 3716 3937 3966
refl 1645
law 3968
subst 3907 1644 3716 3967 3969
subst 3848 3889 3849 3906 3970
subst 3848 3849 3717 3888 3971
refl 3845
law 3973
subst 3847 1645 3717 3972 3974
= 3565 1685
spec 3062 1 3063
refl 3561
law 3978
subst 3976 8 13 3977 3979
subst 3715 3845 3718 3975 3980
subst 3715 3718 3606 3844 3981
refl 3562
law 3983
subst 3714 3561 3606 3982 3984
subst 3601 3607 3599 3713 3985
subst 3600 3562 3599 3986 3984
+ 3596 3724
+ 3612 127
+ 3611 3989
+ 17 3990
+ 3991 3727
= 3992 1
+ 3591 3595
+ 3590 3994
+ 1 3995
+ 5 3996
+ 3610 3990
+ 3609 3998
+ 5 3999
+ 17 4000
= 4001 1
+ 5 3995
+ 1 4003
+ 17 3999
+ 5 4005
= 4006 8
= 4005 1
+ 5 3994
+ 3590 4009
+ 17 3998
+ 3609 4011
= 4012 3630
+ 17 3637
+ 3610 25
= 4014 4015
+ 5 113
= 3665 4017
all 4018
spec 34 5 845
spec 4019 3591 4020
spec 4016 3595 4021
refl 4010
law 4023
subst 4013 4009 3597 4022 4024
+ 17 3630
+ 3609 25
= 4026 4027
spec 4019 3590 4020
spec 4028 3994 4029
subst 4008 4010 3598 4025 4030
refl 4004
law 4032
subst 4007 4003 3598 4031 4033
spec 4019 1 4020
spec 32 3995 4035
subst 4002 4004 3599 4034 4036
+ 3595 3724
+ 5 4038
+ 3990 3727
+ 17 4040
= 4041 25
= 4040 1
+ 3591 3594
+ 3590 4044
+ 1 4045
+ 3592 4046
+ 3610 3989
+ 3609 4048
+ 5 4049
+ 3611 4050
= 4051 1
+ 3592 4045
+ 1 4053
+ 3611 4049
+ 5 4055
= 4056 8
= 4055 1
+ 3592 4044
+ 3590 4059
+ 3611 4048
+ 3609 4061
= 4062 3630
+ 3611 3637
+ 3611 1
+ 3610 4065
= 4064 4066
+ 3650 1
+ 5 4068
= 3653 4069
all 4070
spec 34 3592 845
spec 4071 3591 4072
spec 4067 3594 4073
refl 4060
law 4075
subst 4063 4059 3994 4074 4076
+ 3611 3630
+ 3609 4065
= 4078 4079
spec 4071 3590 4072
spec 4080 4044 4081
subst 4058 4060 3995 4077 4082
refl 4054
law 4084
subst 4057 4053 3995 4083 4085
+ 3611 8
+ 5 4065
= 4087 4088
spec 4071 1 4072
spec 4089 4045 4090
subst 4052 4054 3996 4086 4091
+ 3594 3724
+ 3592 4093
+ 3989 3727
+ 3611 4095
= 4096 4065
= 4095 1
+ 3591 112
+ 3590 4099
+ 1 4100
+ 3593 4101
+ 3610 127
+ 3609 4103
+ 5 4104
+ 3612 4105
= 4106 1
+ 3593 4100
+ 1 4108
+ 3612 4104
+ 5 4110
= 4111 8
= 4110 1
+ 3593 4099
+ 3590 4114
+ 3612 4103
+ 3609 4116
= 4117 3630
+ 3612 3637
+ 3610 3646
= 4119 4120
* 112 332
+ 4122 8
+ 4122 1
+ 5 4124
= 4123 4125
all 4126
spec 34 3593 845
spec 4127 3591 4128
spec 4121 112 4129
refl 4115
law 4131
subst 4118 4114 4044 4130 4132
+ 3612 3630
+ 3609 3646
= 4134 4135
spec 4127 3590 4128
spec 4136 4099 4137
subst 4113 4115 4045 4133 4138
refl 4109
law 4140
subst 4112 4108 4045 4139 4141
+ 3612 8
+ 5 3646
= 4143 4144
spec 4127 1 4128
spec 4145 4100 4146
subst 4107 4109 4046 4142 4147
+ 112 3724
+ 3593 4149
+ 127 3727
+ 3612 4151
= 4152 3646
= 4151 1
+ 112 3723
+ 1 4155
+ 127 3726
+ 5 4157
= 4158 8
= 4157 1
+ 112 3591
+ 3590 4161
+ 127 3610
+ 3609 4163
= 4164 3630
= 128 2480
spec 15 112 845
spec 4166 3591 4167
refl 4162
law 4169
subst 4165 4161 4099 4168 4170
+ 127 3630
+ 3609 128
= 4172 4173
+ 249 8
+ 5 938
= 4175 4176
all 4177
spec 34 112 845
spec 4178 3590 4179
spec 4174 3591 4180
subst 4160 4162 4100 4171 4181
refl 4156
law 4183
subst 4159 4155 4100 4182 4184
+ 127 8
+ 5 128
= 4186 4187
spec 4178 1 4179
spec 4188 3723 4189
subst 4154 4156 4101 4185 4190
refl 4150
law 4192
subst 4153 4149 4101 4191 4193
+ 3989 1
+ 3612 128
= 4195 4196
+ 4122 5
+ 4198 1
= 4199 4123
all 4200
spec 23 3593 845
spec 4201 112 4202
spec 4197 3724 4203
subst 4098 4150 4102 4194 4204
subst 4098 4102 4046 4148 4205
refl 4094
law 4207
subst 4097 4093 4046 4206 4208
+ 3990 1
+ 3611 4195
= 4210 4211
spec 3655 3594 3656
spec 4212 3724 4213
subst 4043 4094 4047 4209 4214
subst 4043 4047 3996 4092 4215
refl 4039
law 4217
subst 4042 4038 3996 4216 4218
+ 3991 1
+ 17 4210
= 4220 4221
spec 3667 3595 3668
spec 4222 3724 4223
subst 3993 4039 3997 4219 4224
subst 3993 3997 3599 4037 4225
+ 3596 2305
+ 3991 3579
= 4228 4220
= 3579 1
* 3717 1
* 3720 5
= 4232 1
* 3716 1
+ 55 4234
* 3719 5
+ 221 4236
= 4237 1
+ 1 4234
+ 5 4236
= 4240 8
= 4236 1
* 3589 1
+ 4243 3925
* 3608 5
* 238 5
+ 4245 4246
= 4247 1
+ 3590 3925
+ 3609 4246
= 4250 3630
* 238 1
= 4252 3938
spec 66 249 845
spec 4253 1 4254
refl 4249
law 4256
subst 4251 3925 3591 4255 4257
+ 1 4246
= 4247 4259
= 4245 1
* 127 3591
* 249 3610
= 4263 1
* 1 127
* 4265 249
* 3593 1
* 5 3925
= 4267 4268
spec 86 1 845
spec 85 127 4270
spec 4269 249 4271
* 127 1
* 4273 249
* 249 5
* 4275 238
= 4276 3938
= 3925 3591
spec 66 127 845
spec 4278 1 4279
refl 4274
law 4281
subst 4277 4273 4265 4280 4282
= 1 4276
* 4275 1
* 249 59
= 4285 4286
* 4246 1
* 238 59
= 4288 4289
all 4290
spec 86 127 845
spec 4291 1 4292
spec 4287 249 4293
subst 4284 4274 4262 4294 4282
subst 4264 4274 4266 4283 4295
subst 4264 4266 3590 4272 4296
* 127 3925
* 249 4246
= 4299 3925
refl 4298
law 4301
subst 4300 3925 3591 4255 4302
* 3608 1
* 249 4252
= 4304 4305
spec 4291 249 4292
spec 4306 1 4307
subst 4261 4298 4262 4303 4308
subst 4261 4262 3590 4297 4309
refl 4244
law 4311
subst 4260 4243 3590 4310 4312
subst 4248 4249 3723 4258 4313
* 3719 1
+ 4304 4252
= 4315 4316
* 3880 1
* 3649 1
+ 4319 59
= 4318 4320
all 4321
spec 80 3589 845
spec 4322 249 4323
spec 4317 1 4324
subst 4242 4244 3723 4314 4325
refl 4239
law 4327
subst 4241 4234 3723 4326 4328
+ 1 4236
= 4237 4330
spec 56 1 845
refl 4235
law 4333
subst 4331 55 1 4332 4334
subst 4238 4239 3724 4329 4335
* 3720 1
+ 55 4315
= 4337 4338
spec 3932 3716 3933
spec 4339 1 4340
subst 4233 4235 3724 4336 4341
= 3579 64
subst 4343 1645 3717 3972 3582
subst 4230 4231 3724 4342 4344
refl 4227
law 4346
subst 4229 2305 3724 4345 4347
+ 1 3579
= 3587 4349
= 3575 1
= 3575 2480
= 3574 1
= 3574 70
refl 3568
law 4355
subst 4354 1645 3717 3972 4356
subst 4353 3750 3603 3796 4357
refl 3569
law 4359
subst 4352 3568 3603 4358 4360
subst 4351 3633 3596 3671 4361
+ 3569 2305
refl 4363
law 4364
subst 4350 3569 3596 4362 4365
subst 3588 4227 3988 4348 4366
subst 3588 3988 3599 4226 4367
subst 3588 3599 3562 3987 4368
subst 3577 2305 17 3586 4369
subst 3567 3569 238 3573 4370
mp 3563 3564 4371
intro 4372
mp 3560 845 4373
intro 4374
gen 4375
mp 3554 845 4376
intro 4377
dne 4378
mp 3551 845 4379
intro 4380
gen 4381
mp 254 3546 4382
intro 4383
dne 4384
mp 630 3540 4385
intro 4386
intro 4387
intro 4388
gen 4389
gen 4390
gen 4391
gen 4392
gen 4393
mp 640 3533 4394
intro 4395
* 127 112
+ 4397 17
* 355 4398
+ 112 4399
= 4400 1
* 5 112
* 1 4402
* 17 112
* 1 4404
* 112 112
* 17 4406
* 1 4407
+ 17 4404
+ 5 4409
+ 4408 4410
+ 4405 4411
+ 4403 4412
+ 64 4413
* 5 4398
+ 4415 112
* 4416 353
+ 4417 17
= 1 4418
= 4418 1
+ 4408 4409
+ 4405 4421
+ 4403 4422
+ 64 4423
+ 4424 5
* 5 17
* 17 127
* 5 4427
* 112 127
* 5 4429
* 127 127
* 112 4431
* 5 4432
+ 112 4429
+ 4433 4434
+ 4430 4435
+ 4428 4436
+ 4426 4437
+ 4438 17
= 4439 1
+ 4423 5
+ 64 4441
+ 4437 17
+ 4426 4443
+ 4426 1
= 4444 4445
= 4443 1
+ 4422 5
+ 4403 4448
+ 4436 17
+ 4428 4450
+ 4428 1
= 4451 4452
= 4450 1
+ 4421 5
+ 4405 4455
+ 4435 17
+ 4430 4457
+ 4430 1
= 4458 4459
= 4457 1
+ 4409 5
+ 4408 4462
+ 4434 17
+ 4433 4464
+ 4433 1
= 4465 4466
= 4464 1
+ 5 4404
+ 17 4469
+ 112 25
+ 17 113
= 4471 4472
all 4188
spec 34 17 845
spec 4474 5 4475
spec 4473 4404 4476
+ 4404 5
+ 17 4478
+ 4429 17
+ 112 4480
= 4481 113
+ 4429 1
+ 1 4429
= 4483 4484
spec 15 4404 845
spec 4485 5 4486
refl 4479
law 4488
subst 4482 4478 4469 4487 4489
+ 4434 1
+ 112 4483
= 4491 4492
+ 1045 1
= 4494 4186
all 4495
spec 23 17 845
spec 4496 4404 4497
spec 4493 5 4498
subst 4468 4479 4470 4490 4499
subst 4468 4470 4410 4477 4500
refl 4463
law 4502
subst 4467 4462 4410 4501 4503
+ 4435 1
+ 4433 4491
= 4505 4506
* 249 249
* 127 4508
* 17 4509
+ 4510 5
+ 4511 1
+ 4510 8
= 4512 4513
all 4514
spec 23 4408 845
spec 4515 4409 4516
spec 4507 5 4517
subst 4461 4463 4411 4504 4518
refl 4456
law 4520
subst 4460 4455 4411 4519 4521
+ 4436 1
+ 4430 4505
= 4523 4524
* 17 3589
+ 4526 5
+ 4527 1
+ 4526 8
= 4528 4529
all 4530
spec 23 4405 845
spec 4531 4421 4532
spec 4525 5 4533
subst 4454 4456 4412 4522 4534
refl 4449
law 4536
subst 4453 4448 4412 4535 4537
+ 4437 1
+ 4428 4523
= 4539 4540
* 112 249
* 17 4542
+ 4543 5
+ 4544 1
+ 4543 8
= 4545 4546
all 4547
spec 23 4403 845
spec 4548 4422 4549
spec 4541 5 4550
subst 4447 4449 4413 4538 4551
refl 4442
law 4553
subst 4446 4441 4413 4552 4554
+ 4438 1
+ 4426 4539
= 4556 4557
+ 4478 1
+ 4404 8
= 4559 4560
all 4561
spec 23 64 845
spec 4562 4423 4563
spec 4558 5 4564
subst 4440 4442 4414 4555 4565
= 4418 42
= 4417 1
+ 4405 17
+ 64 4569
+ 51 112
* 4570 4571
+ 4430 112
+ 4426 4573
* 4574 3909
= 4575 1
+ 64 4403
+ 4577 4422
+ 4426 4428
+ 4579 1
+ 4426 4452
= 4580 4581
spec 4562 4403 4563
spec 4582 4422 4583
* 64 4571
* 4569 4571
+ 4585 4586
* 4426 3909
* 4573 3909
+ 4588 4589
= 4590 1
+ 4577 4586
+ 4579 4589
= 4593 4580
= 4589 1
+ 4405 4408
+ 4596 4409
+ 4430 4433
+ 4598 1
+ 4430 4466
= 4599 4600
spec 4531 4408 4532
spec 4601 4409 4602
* 4405 4571
* 17 4571
+ 4604 4605
* 4430 3909
* 112 3909
+ 4607 4608
= 4609 1
+ 4596 4605
+ 4598 4608
= 4612 4599
= 4608 1
+ 3763 4404
* 112 51
+ 4616 4429
= 4617 4484
spec 53 17 845
refl 4615
law 4620
subst 4618 3763 17 4619 4621
* 112 216
+ 4616 281
= 4623 4624
* 127 8
* 127 5
+ 4627 4273
= 4626 4628
all 4629
spec 74 17 845
spec 4630 51 4631
spec 4625 112 4632
subst 4614 4615 4409 4622 4633
refl 4611
law 4635
subst 4613 4605 4409 4634 4636
+ 1 4608
= 4609 4638
= 4607 1
* 4405 51
* 4405 112
+ 4641 4642
* 4430 51
* 4430 127
+ 4644 4645
= 4646 1
+ 4405 4642
+ 4430 4645
= 4649 4459
= 4645 1
* 4404 112
* 1 4652
* 4429 127
* 5 4654
= 4655 59
* 4429 1
* 112 4273
= 4657 4658
* 4627 1
* 127 59
= 4660 4661
all 4662
spec 86 17 845
spec 4663 112 4664
spec 4659 112 4665
refl 4653
law 4667
subst 4656 4652 4407 4666 4668
* 4430 1
* 5 4657
= 4670 4671
spec 85 4404 4270
spec 4672 112 4673
subst 4651 4653 4408 4669 4674
refl 4648
law 4676
subst 4650 4642 4408 4675 4677
+ 1 4645
= 4646 4679
spec 53 4405 845
refl 4643
law 4682
subst 4680 4641 4405 4681 4683
subst 4647 4648 4596 4678 4684
* 4430 216
+ 4644 4670
= 4686 4687
* 4526 8
* 4526 5
* 4526 1
+ 4690 4691
= 4689 4692
all 4693
spec 74 4405 845
spec 4694 51 4695
spec 4688 112 4696
subst 4640 4643 4596 4685 4697
refl 4606
law 4699
subst 4639 4604 4596 4698 4700
subst 4610 4611 4597 4637 4701
* 4573 1
+ 4670 281
= 4703 4704
* 4527 1
+ 4691 59
= 4706 4707
all 4708
spec 80 4405 845
spec 4709 17 4710
spec 4705 4571 4711
subst 4595 4606 4597 4702 4712
subst 4595 4597 4422 4603 4713
refl 4592
law 4715
subst 4594 4586 4422 4714 4716
+ 1 4589
= 4590 4718
= 4588 1
* 64 51
* 64 112
+ 4721 4722
* 4426 51
* 4426 127
+ 4724 4725
= 4726 1
+ 64 4722
+ 4426 4725
= 4729 4445
* 4426 1
* 5 70
= 4731 4732
spec 85 5 4270
spec 4733 112 4734
refl 4728
law 4736
subst 4730 4722 4403 4735 4737
+ 1 4725
= 4726 4739
spec 53 64 845
refl 4723
law 4742
subst 4740 4721 64 4741 4743
subst 4727 4728 4577 4738 4744
* 4426 216
+ 4724 4731
= 4746 4747
* 4404 8
* 4404 5
* 4404 1
+ 4750 4751
= 4749 4752
all 4753
spec 74 64 845
spec 4754 51 4755
spec 4748 112 4756
subst 4720 4723 4577 4745 4757
refl 4587
law 4759
subst 4719 4585 4577 4758 4760
subst 4591 4592 4578 4717 4761
* 4574 1
+ 4731 4703
= 4763 4764
* 4478 1
+ 4751 59
= 4766 4767
all 4768
spec 80 64 845
spec 4769 4569 4770
spec 4765 4571 4771
subst 4576 4587 4578 4762 4772
subst 4576 4578 4424 4584 4773
* 4570 236
* 4574 353
= 4776 4763
= 353 1
+ 112 51
spec 4166 51 4167
= 1 3941
= 3941 1
+ 112 0
s 4783
= 3948 193
add0 112
law 4786
refl 4784
law 4788
subst 4785 4783 112 4787 4789
addS 112 0
law 4791
subst 4782 4784 236 4790 4792
refl 4779
law 4794
subst 4781 4779 236 4793 4795
subst 4778 4779 4571 4780 4796
refl 4775
law 4798
subst 4777 236 4571 4797 4799
* 1 353
= 4417 4801
= 4416 1
+ 64 4405
+ 4804 17
+ 4426 4430
+ 4806 1
+ 4426 4459
= 4807 4808
spec 4562 4405 4563
spec 4809 17 4810
= 4416 1264
= 4415 1
* 1 4469
* 5 25
+ 4426 59
= 4815 4816
spec 73 5 3814
spec 4817 4404 4818
= 4415 59
= 4398 1
= 4398 42
= 4273 4265
spec 66 112 845
spec 4823 17 4824
refl 609
law 4826
subst 4822 515 4404 4825 4827
subst 4821 4478 4469 4487 4828
refl 612
law 4830
subst 4820 609 4469 4829 4831
subst 4813 4814 4804 4819 4832
refl 613
law 4834
subst 4812 612 4804 4833 4835
subst 4803 4805 4570 4811 4836
refl 614
law 4838
subst 4802 613 4570 4837 4839
subst 4568 4775 4572 4800 4840
subst 4568 4572 4424 4774 4841
refl 615
law 4843
subst 4567 614 4424 4842 4844
subst 4420 4425 4414 4566 4845
subst 4419 615 4414 4846 4844
+ 4408 4469
+ 4405 4848
+ 4403 4849
+ 64 4850
+ 17 4851
+ 17 4429
+ 4433 4853
+ 4430 4854
+ 4428 4855
+ 4426 4856
+ 112 4857
= 4858 1
+ 17 4850
+ 64 4860
+ 112 4856
+ 4426 4862
= 4863 4445
= 4862 1
+ 17 4849
+ 4403 4866
+ 112 4855
+ 4428 4868
= 4869 4452
= 4868 1
+ 17 4848
+ 4405 4872
+ 112 4854
+ 4430 4874
= 4875 4459
= 4874 1
+ 4408 4470
+ 112 4853
+ 4433 4879
= 4880 4466
refl 4878
law 4882
subst 4881 4470 4410 4477 4883
+ 112 4466
+ 4433 113
= 4885 4886
spec 4474 4408 4475
spec 4887 4469 4888
subst 4877 4878 4411 4884 4889
refl 4873
law 4891
subst 4876 4872 4411 4890 4892
+ 112 4459
+ 4430 113
= 4894 4895
spec 4474 4405 4475
spec 4896 4848 4897
subst 4871 4873 4412 4893 4898
refl 4867
law 4900
subst 4870 4866 4412 4899 4901
+ 112 4452
+ 4428 113
= 4903 4904
spec 4474 4403 4475
spec 4905 4849 4906
subst 4865 4867 4413 4902 4907
refl 4861
law 4909
subst 4864 4860 4413 4908 4910
+ 112 4445
+ 4426 113
= 4912 4913
spec 4474 64 4475
spec 4914 4850 4915
subst 4859 4861 4414 4911 4916
= 4400 113
= 4399 1
* 1 112
+ 1 4920
+ 51 4921
* 4922 4469
* 5 127
+ 5 4924
+ 51 4925
* 4926 4853
= 4927 1
+ 4403 4596
+ 64 4929
+ 4469 4930
+ 4428 4598
+ 4426 4932
+ 4853 4933
= 4934 1
+ 4408 4404
+ 4405 4936
+ 4403 4937
+ 64 4938
+ 5 4939
+ 4433 4429
+ 4430 4941
+ 4428 4942
+ 4426 4943
+ 17 4944
= 4945 1
+ 5 4938
+ 64 4947
+ 17 4943
+ 4426 4949
= 4950 4445
= 4949 1
+ 5 4937
+ 4403 4953
+ 17 4942
+ 4428 4955
= 4956 4452
= 4955 1
+ 5 4936
+ 4405 4959
+ 17 4941
+ 4430 4961
= 4962 4459
+ 17 4466
+ 4433 25
= 4964 4965
spec 4019 4408 4020
spec 4966 4404 4967
refl 4960
law 4969
subst 4963 4959 4848 4968 4970
+ 17 4459
+ 4430 25
= 4972 4973
spec 4019 4405 4020
spec 4974 4936 4975
subst 4958 4960 4849 4971 4976
refl 4954
law 4978
subst 4957 4953 4849 4977 4979
+ 17 4452
+ 4428 25
= 4981 4982
spec 4019 4403 4020
spec 4983 4937 4984
subst 4952 4954 4850 4980 4985
refl 4948
law 4987
subst 4951 4947 4850 4986 4988
+ 17 4445
+ 4426 25
= 4990 4991
spec 4019 64 4020
spec 4992 4938 4993
subst 4946 4948 4851 4989 4994
+ 4404 4930
+ 5 4996
+ 4429 4933
+ 17 4998
= 4999 25
= 4998 1
+ 4404 4929
+ 64 5002
+ 4429 4932
+ 4426 5004
= 5005 4445
= 5004 1
+ 4404 4596
+ 4403 5008
+ 4429 4598
+ 4428 5010
= 5011 4452
= 5010 1
+ 4404 4408
+ 4405 5014
+ 4429 4433
+ 4430 5016
= 5017 4459
spec 4485 4408 4486
refl 5015
law 5020
subst 5018 5014 4936 5019 5021
+ 4429 4459
+ 4430 4483
= 5023 5024
+ 3589 8
+ 3589 1
+ 5 5027
= 5026 5028
all 5029
spec 34 4404 845
spec 5030 4405 5031
spec 5025 4408 5032
subst 5013 5015 4937 5022 5033
refl 5009
law 5035
subst 5012 5008 4937 5034 5036
+ 4429 4452
+ 4428 4483
= 5038 5039
spec 5030 4403 5031
spec 5040 4596 5041
subst 5007 5009 4938 5037 5042
refl 5003
law 5044
subst 5006 5002 4938 5043 5045
+ 4429 4445
+ 4426 4483
= 5047 5048
spec 5030 64 5031
spec 5049 4929 5050
subst 5001 5003 4939 5046 5051
refl 4997
law 5053
subst 5000 4996 4939 5052 5054
+ 4853 1
+ 17 4483
= 5056 5057
spec 3667 4404 3668
spec 5058 4930 5059
subst 4935 4997 4940 5055 5060
subst 4935 4940 4851 4995 5061
* 51 4469
* 4921 4469
+ 5063 5064
* 51 4853
* 4925 4853
+ 5066 5067
= 5068 1
+ 4469 5064
+ 4853 5067
= 5071 5056
= 5067 1
+ 4403 4408
+ 4804 5074
+ 4428 4433
+ 4806 5076
= 5077 1
+ 4405 5074
+ 64 5079
+ 4430 5076
+ 4426 5081
= 5082 4445
+ 4430 4452
+ 4428 4459
= 5084 5085
+ 4526 1
+ 5 5087
= 4529 5088
all 5089
spec 34 4405 845
spec 5090 4403 5091
spec 5086 4408 5092
refl 5080
law 5094
subst 5083 5079 4929 5093 5095
spec 4809 5074 4810
subst 5078 5080 4930 5096 5097
* 4920 4469
+ 4814 5099
* 5 4853
* 4924 4853
+ 5101 5102
= 5103 1
+ 4804 5099
+ 4806 5102
= 5106 4807
= 5102 1
* 4920 5
* 4920 4404
+ 5109 5110
* 4924 17
* 4924 4429
+ 5112 5113
= 5114 1
+ 4403 5110
+ 4428 5113
= 5117 4452
= 5113 1
* 112 4404
* 1 5120
* 127 4429
* 5 5122
= 5123 59
= 5122 1
* 515 112
* 4397 127
= 5127 4265
refl 5126
law 5129
subst 5128 515 4404 4825 5130
= 1 5127
* 4397 1
* 127 281
= 5133 5134
all 4287
spec 86 112 845
spec 5136 17 5137
spec 5135 112 5138
subst 5132 5126 5120 5139 5130
subst 5125 5126 4652 5131 5140
subst 5125 4652 4407 4666 5141
refl 5121
law 5143
subst 5124 5120 4407 5142 5144
* 4924 1
* 5 4273
= 5146 5147
spec 85 112 4270
spec 5148 4404 5149
subst 5119 5121 4408 5145 5150
refl 5116
law 5152
subst 5118 5110 4408 5151 5153
+ 1 5113
= 5114 5155
= 5112 1
* 1 148
* 5 146
= 5159 59
spec 4823 5 4824
refl 5158
law 5162
subst 5160 148 4402 5161 5163
spec 5148 5 5149
subst 5157 5158 4403 5164 5165
refl 5111
law 5167
subst 5156 5109 4403 5166 5168
subst 5115 5116 5074 5154 5169
* 4924 25
+ 5112 5146
= 5171 5172
* 17 249
* 5174 8
* 5174 5
* 5174 1
+ 5176 5177
= 5175 5178
all 5179
spec 74 4920 845
spec 5180 5 5181
spec 5173 4404 5182
subst 5108 5111 5074 5170 5183
refl 5105
law 5185
subst 5107 5099 5074 5184 5186
+ 1 5102
= 5103 5188
refl 5100
law 5190
subst 5189 4814 4804 4819 5191
subst 5104 5105 5075 5187 5192
* 4925 1
+ 59 5146
= 5194 5195
spec 79 4920 3840
spec 5196 4469 5197
subst 5073 5100 5075 5193 5198
subst 5073 5075 4930 5098 5199
refl 5070
law 5201
subst 5072 5064 4930 5200 5202
+ 1 5067
= 5068 5204
= 5066 1
* 51 4404
+ 221 5207
* 51 4429
+ 3275 5209
= 5210 1
+ 5 5207
+ 17 5209
= 5213 25
spec 56 4404 845
refl 5212
law 5216
subst 5214 5207 4404 5215 5217
+ 1 5209
= 5210 5219
spec 56 5 845
refl 5208
law 5222
subst 5220 221 5 5221 5223
subst 5211 5212 4469 5218 5224
* 51 25
+ 3275 55
= 5226 5227
* 51 8
+ 221 55
= 5229 5230
all 5231
spec 74 51 845
spec 5232 5 5233
spec 5228 4404 5234
subst 5206 5208 4469 5225 5235
refl 5065
law 5237
subst 5205 5063 4469 5236 5238
subst 5069 5070 4931 5203 5239
* 4926 1
+ 55 5194
= 5241 5242
spec 3932 4921 3933
spec 5243 4469 5244
subst 4928 5065 4931 5240 5245
subst 4928 4931 4851 5062 5246
* 4922 609
* 4926 4398
= 5249 5241
refl 5248
law 5251
subst 5250 609 4469 4829 5252
* 1 4398
= 4399 5254
= 355 1
+ 4921 51
+ 4925 51
= 5258 1
+ 51 4920
+ 1 5260
+ 5 216
+ 51 8
= 5262 5263
spec 34 1 845
spec 33 51 5265
spec 5264 4920 5266
+ 4920 51
+ 1 5268
+ 4924 51
+ 5 5270
= 5271 8
+ 4924 1
+ 1 4924
= 5273 5274
spec 15 4920 845
spec 5275 51 5276
refl 5269
law 5278
subst 5272 5268 5260 5277 5279
+ 4925 1
+ 5 5273
= 5281 5282
spec 22 4920 3710
spec 5283 51 5284
subst 5259 5269 5261 5280 5285
subst 5259 5261 4922 5267 5286
s 4921
= 1 5258
+ 4921 0
s 5290
+ 4925 0
s 5292
= 5293 193
add0 4921
law 5295
refl 5291
law 5297
subst 5294 5290 4921 5296 5298
addS 4921 0
law 5300
subst 5259 5291 5288 5299 5301
refl 5257
law 5303
subst 5289 5257 5288 5302 5304
= 355 193
= 354 1
* 4571 1
* 3909 5
= 5309 1
+ 55 281
+ 221 4627
= 5312 1
+ 1 281
+ 5 4627
= 5315 8
spec 4823 1 4824
refl 5314
law 5318
subst 5316 281 4920 5317 5319
+ 1 4627
= 5312 5321
refl 5311
law 5323
subst 5322 55 1 4332 5324
subst 5313 5314 4921 5320 5325
* 3909 1
+ 55 4273
= 5327 5328
spec 3932 112 3933
spec 5329 1 5330
subst 5310 5311 4921 5326 5331
= 354 64
refl 455
law 5334
subst 5333 236 4571 4797 5335
subst 5307 5308 4921 5332 5336
refl 608
law 5338
subst 5306 455 4921 5337 5339
subst 5256 5288 5257 5305 5340
subst 5256 5257 4922 5287 5341
refl 610
law 5343
subst 5255 608 4922 5342 5344
subst 4919 5248 4923 5253 5345
subst 4919 4923 4851 5247 5346
refl 611
law 5348
subst 4918 610 4851 5347 5349
subst 4401 4852 4414 4917 5350
subst 4401 4414 615 4847 5351
gen 5352
gen 5353
gen 5354
gen 5355
mp 620 4396 5356
intro 5357
imp 589 3093
all 5359
imp 5360 89
all 5361
imp 5362 89
imp 204 5363
all 5364
spec 5364 1 845
spec 92 1 845
mp 92 5366 5367
intro 5368
imp 454 3093
all 5370
imp 5371 89
all 5372
imp 5373 89
imp 545 5374
imp 5364 5375
all 5376
= 7 0
imp 5378 89
all 5379
imp 5380 89
imp 5381 598
all 5382
imp 5383 89
all 5384
imp 5385 89
imp 97 5386
ind 5364
* 6 112
s 5389
* 5390 1
* 470 0
s 5392
= 5391 5393
imp 5394 89
all 5395
imp 5396 89
imp 5381 5397
all 5398
spec 5384 0 845
spec 181 1 845
imp 97 186
imp 1524 5402
= 237 17
imp 5404 89
all 5405
imp 5406 89
imp 108 1564
imp 5407 5408
all 5409
spec 125 193 845
spec 5410 0 5411
spec 5403 1 5412
mp 5381 5413 845
spec 97 1 845
mp 97 5414 5415
mp 180 5401 5416
intro 5417
dne 5418
intro 5419
gen 5420
mp 5399 5400 5421
intro 5422
intro 5423
mp 5387 5388 5424
spec 2264 5 2265
mp 102 5426 2267
mp 545 5427 845
mp 204 845 5428
= 7 353
imp 5430 89
all 5431
imp 5432 89
* 1680 17
s 5434
= 3103 5435
imp 5436 89
all 5437
imp 5438 89
imp 5433 5439
all 5440
imp 5441 89
all 5442
imp 5443 89
* 550 5
= 5445 3318
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
all 5450
= 169 112
imp 5452 89
all 5453
imp 5454 89
= 113 112
imp 5456 89
all 5457
imp 5458 89
* 660 5
= 5460 3329
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 3084 5467
imp 3256 5468
imp 1678 5469
imp 1671 5470
imp 1142 1728
imp 220 5472
all 5473
* 813 5
s 3361
= 5475 5476
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
imp 545 5483
imp 1817 5484
imp 5474 5485
imp 1724 5486
all 5487
= 216 332
imp 5489 89
all 5490
imp 5491 89
= 59 818
imp 5493 89
all 5494
imp 5495 89
imp 530 5496
imp 220 5497
all 5498
* 904 5
* 1905 1
s 5501
= 5500 5502
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
imp 545 5509
imp 541 5510
imp 5499 5511
imp 5492 5512
all 5513
all 5514
spec 566 112 845
spec 5515 17 5516
spec 5488 17 5517
spec 5471 5 5518
mp 526 5519 845
mp 537 5520 845
spec 92 17 845
mp 5459 5521 5522
mp 5455 5523 845
= 7 707
imp 5525 89
all 5526
imp 5527 89
* 3469 17
s 5529
= 3501 5530
imp 5531 89
all 5532
imp 5533 89
imp 5528 5534
all 5535
imp 5536 89
all 5537
imp 5538 89
= 7 1059
imp 5540 89
all 5541
imp 5542 89
* 2007 1
* 2041 17
s 5545
= 5544 5546
imp 5547 89
all 5548
imp 5549 89
imp 5543 5550
all 5551
imp 5552 89
all 5553
imp 5554 89
* 127 5530
+ 5556 17
* 3469 5557
s 5558
= 3501 5559
imp 5560 89
all 5561
imp 5562 89
imp 5528 5563
all 5564
* 17 3318
+ 5566 1
spec 5553 5567 845
* 904 1
= 5569 5
imp 5570 89
all 5571
imp 5572 89
s 3579
* 3152 5574
* 112 5574
+ 5576 5
* 1680 5577
s 5578
= 1 5559
* 3469 1
s 5581
* 127 5582
+ 5583 1
* 3469 5584
s 5585
* 3471 5582
= 5586 5587
* 2041 1
s 5589
* 5 5590
+ 5591 1
* 2041 5592
s 5593
* 2041 5
s 5595
* 5596 5590
= 5594 5597
all 5598
spec 577 1680 845
spec 5599 112 5600
spec 5588 5 5601
refl 5579
law 5603
subst 5580 5579 5575 5602 5604
= 1 127
imp 5606 89
* 3471 5530
= 3501 5608
imp 5609 89
all 5610
imp 5611 89
* 2041 249
s 5613
= 5569 5614
imp 5615 89
all 5616
imp 5617 89
* 5614 5
= 5569 5619
imp 5620 89
all 5621
imp 5622 89
imp 5618 5623
= 3421 17
imp 5625 89
all 5626
imp 5627 89
= 3421 69
imp 5629 89
all 5630
imp 5631 89
imp 5628 5632
all 5633
* 193 238
s 5635
spec 417 5636 845
spec 5634 3152 5637
spec 5624 5574 5638
= 7 249
imp 5640 89
all 5641
imp 5642 89
= 5544 5614
imp 5644 89
all 5645
imp 5646 89
imp 3498 5647
spec 5648 1 845
spec 209 127 3036
spec 420 1 845
spec 419 127 5651
mp 5528 5652 845
mp 946 5650 5653
mp 5607 5654 845
mp 5643 5649 5655
mp 3505 5639 5656
mp 5612 845 5657
intro 5658
* 2041 112
s 5660
* 5614 5661
= 5544 5662
imp 5663 89
all 5664
imp 5665 89
subst 275 1 127 845 2624
* 1059 818
s 5668
* 5669 1
= 5670 5
imp 5671 89
all 5672
imp 5673 89
* 5574 3152
= 1 5608
* 3471 1
* 1 3471
= 5677 5678
spec 66 3152 845
spec 5679 5574 5680
refl 5575
law 5682
subst 5676 5575 5675 5681 5683
* 707 332
s 5685
* 5686 1
= 5687 5530
imp 5688 89
all 5689
imp 5690 89
= 5670 5661
imp 5692 89
all 5693
imp 5694 89
* 5661 5
= 5670 5696
imp 5697 89
all 5698
imp 5699 89
imp 5695 5700
* 1274 909
s 5702
* 5703 1
= 5704 17
imp 5705 89
all 5706
imp 5707 89
= 5704 69
imp 5709 89
all 5710
imp 5711 89
imp 5708 5712
all 5713
* 353 238
s 5715
spec 417 5716 845
spec 5714 5574 5717
spec 5701 3152 5718
* 5716 17
= 5720 5574
spec 5689 17 845
mp 5721 5722 845
intro 5723
mp 5691 5719 5724
subst 5674 5675 5575 5684 5725
subst 5666 127 1 5667 5726
mp 5612 845 5727
intro 5728
mp 5607 5659 5729
intro 5730
dne 5731
subst 5573 5575 5579 5605 5732
intro 5733
gen 5734
mp 5565 5568 5735
intro 5736
mp 5555 845 5737
intro 5738
gen 5739
mp 5448 845 5740
intro 5741
dne 5742
mp 5539 845 5743
intro 5744
gen 5745
mp 5451 5524 5746
intro 5747
dne 5748
mp 5444 845 5749
intro 5750
gen 5751
mp 5362 5429 5752
intro 5753
dne 5754
intro 5755
intro 5756
gen 5757
mp 5377 5425 5758
mp 5365 5369 5759
intro 5760
intro 5761
gen 5762
gen 5763
mp 607 5358 5764
intro 5765
s 148
* 17 5767
+ 5768 5
* 112 5769
s 5770
= 5771 1
* 17 17
* 5 5773
* 1 5774
* 1 17
+ 5776 4426
+ 5775 5777
+ 51 5778
s 515
* 5780 5767
= 1 5781
= 5781 1
+ 51 4426
+ 51 5776
* 5784 5785
+ 51 4404
+ 51 4402
* 5787 5788
= 5789 1
+ 5775 4426
+ 5785 5791
* 5 4407
+ 5793 4404
+ 5788 5794
= 5795 1
+ 5776 5791
+ 51 5797
+ 4402 5794
+ 51 5799
= 5800 216
+ 5793 1
+ 4402 5802
+ 4402 1
+ 5793 5804
= 5803 5805
+ 4427 8
+ 4427 1
+ 5 5808
= 5807 5809
all 5810
spec 34 5776 845
spec 5811 5775 5812
spec 5806 4426 5813
refl 5798
law 5815
subst 5801 5797 5778 5814 5816
+ 5788 1
+ 51 5804
= 5818 5819
+ 3928 1
= 5821 5263
all 5822
spec 23 51 845
spec 5823 5776 5824
spec 5820 5791 5825
subst 5796 5798 5779 5817 5826
* 51 5785
* 4426 5785
+ 5828 5829
* 51 5788
* 4404 5788
+ 5831 5832
= 5833 1
+ 5785 5829
+ 5788 5832
= 5836 5818
= 5832 1
+ 4426 5775
+ 4404 1
+ 1 4404
= 5840 5841
spec 15 4426 845
spec 5842 5775 5843
* 4426 5776
+ 4724 5845
* 4404 51
* 4404 4402
+ 5847 5848
= 5849 1
+ 4426 5845
+ 4404 5848
= 5852 5840
= 5848 1
* 1 5773
* 5 5855
* 5 4406
* 17 5857
= 5858 1
* 64 5773
spec 4733 5773 4734
* 59 5773
* 69 4406
* 1 4406
= 5863 5864
= 70 5776
spec 66 5 845
spec 5866 1 5867
refl 5862
law 5869
subst 5865 59 64 5868 5870
= 1 5863
* 148 1
* 112 59
= 5873 5874
all 5875
spec 86 5 845
spec 5876 1 5877
spec 84 5773 5878
subst 5872 5862 5856 5879 5870
subst 5859 5862 5860 5871 5880
subst 5859 5860 5775 5861 5881
* 17 5776
* 5 5883
* 112 4402
* 17 5885
= 5886 70
= 5885 1
* 5776 17
* 4402 1
* 5 281
= 5890 5891
spec 85 17 4270
spec 5892 17 5893
* 70 17
* 148 112
= 5896 4920
= 281 4920
spec 66 17 845
spec 5898 1 5899
refl 5895
law 5901
subst 5897 70 5776 5900 5902
= 1 5896
spec 4663 1 4664
spec 5875 17 5905
subst 5904 5895 5883 5906 5902
subst 5888 5895 5889 5903 5907
subst 5888 5889 5855 5894 5908
refl 5884
law 5910
subst 5887 5883 5855 5909 5911
* 17 281
= 4751 5913
spec 5876 17 5877
spec 5914 5776 5915
subst 5854 5884 5856 5912 5916
subst 5854 5856 5775 5882 5917
refl 5851
law 5919
subst 5853 5845 5775 5918 5920
+ 1 5848
= 5849 5922
spec 53 4426 845
refl 5846
law 5925
subst 5923 4724 4426 5924 5926
subst 5850 5851 5839 5921 5927
* 4404 216
+ 5847 4751
= 5929 5930
* 4429 8
* 4429 5
+ 5933 4657
= 5932 5934
all 5935
spec 74 4426 845
spec 5936 51 5937
spec 5931 5776 5938
subst 5838 5846 5839 5928 5939
subst 5838 5839 5791 5844 5940
refl 5835
law 5942
subst 5837 5829 5791 5941 5943
+ 1 5832
= 5833 5945
= 5831 1
* 51 51
* 51 5776
+ 5948 5949
* 51 4402
+ 5948 5951
= 5952 1
+ 51 5949
+ 51 5951
= 5955 216
spec 56 5776 845
refl 5954
law 5958
subst 5956 5949 5776 5957 5959
+ 1 5951
= 5952 5961
spec 56 51 845
refl 5950
law 5964
subst 5962 5948 51 5963 5965
subst 5953 5954 5785 5960 5966
* 51 216
+ 5948 55
= 5968 5969
spec 5232 51 5233
spec 5970 5776 5971
subst 5947 5950 5785 5967 5972
refl 5830
law 5974
subst 5946 5828 5785 5973 5975
subst 5834 5835 5792 5944 5976
* 5787 1
+ 55 4751
= 5978 5979
spec 3932 4426 3933
spec 5980 5785 5981
subst 5790 5830 5792 5977 5982
subst 5790 5792 5779 5827 5983
* 5784 568
* 5787 5767
= 5986 5978
= 5767 1
+ 5776 51
+ 1 4402
= 5804 5990
spec 15 5776 845
spec 5991 51 5992
s 5776
+ 4402 51
= 1 5995
= 5995 1
+ 5776 0
s 5998
+ 4402 0
s 6000
= 6001 193
add0 5776
law 6003
refl 5999
law 6005
subst 6002 5998 5776 6004 6006
addS 5776 0
law 6008
subst 5997 5999 5994 6007 6009
refl 5989
law 6011
subst 5996 5989 5994 6010 6012
= 5767 193
refl 568
law 6015
subst 6014 70 5776 5900 6016
subst 5988 5994 5989 6013 6017
subst 5988 5989 5785 5993 6018
refl 5985
law 6020
subst 5987 568 5785 6019 6021
* 1 5767
= 5781 6023
= 5780 1
+ 4426 51
spec 5842 51 5843
s 4426
+ 4404 51
= 1 6029
= 6029 1
+ 4426 0
s 6032
+ 4404 0
s 6034
= 6035 193
add0 4426
law 6037
refl 6033
law 6039
subst 6036 6032 4426 6038 6040
addS 4426 0
law 6042
subst 6031 6033 6028 6041 6043
refl 6026
law 6045
subst 6030 6026 6028 6044 6046
= 5780 193
spec 5898 5 5899
refl 573
law 6050
subst 6048 69 4426 6049 6051
subst 6025 6028 6026 6047 6052
subst 6025 6026 5784 6027 6053
refl 574
law 6055
subst 6024 573 5784 6054 6056
subst 5783 5985 5786 6022 6057
subst 5783 5786 5779 5984 6058
subst 5782 574 5779 6059 6056
+ 5778 51
+ 4402 4404
+ 5793 6062
+ 6063 51
= 6064 1
+ 51 5777
+ 5775 6066
+ 5793 216
+ 51 5802
= 6068 6069
* 17 4432
+ 6071 8
+ 6071 1
+ 5 6073
= 6072 6074
all 6075
spec 34 5775 845
spec 6076 51 6077
spec 6070 5777 6078
+ 5777 51
+ 5775 6080
+ 6062 51
+ 5793 6082
= 6083 5802
= 6082 1
+ 5776 5784
+ 4402 216
= 6087 5819
spec 5811 51 5812
spec 6088 4426 6089
+ 5776 6026
+ 4402 6029
= 6092 5804
refl 6091
law 6094
subst 6093 6026 5784 6027 6095
+ 6062 1
+ 4402 5840
= 6097 6098
+ 4427 5
+ 6100 1
= 6101 5807
all 6102
spec 23 5776 845
spec 6103 4426 6104
spec 6099 51 6105
subst 6085 6091 6086 6096 6106
subst 6085 6086 6066 6090 6107
refl 6081
law 6109
subst 6084 6080 6066 6108 6110
+ 6063 1
+ 5793 6097
= 6112 6113
+ 6071 5
+ 6115 1
= 6116 6072
all 6117
spec 23 5775 845
spec 6118 5777 6119
spec 6114 51 6120
subst 6065 6081 6067 6111 6121
subst 6065 6067 5779 6079 6122
s 5778
= 1 6064
+ 5778 0
s 6126
+ 6063 0
s 6128
= 6129 193
add0 5778
law 6131
refl 6127
law 6133
subst 6130 6126 5778 6132 6134
addS 5778 0
law 6136
subst 6065 6127 6124 6135 6137
refl 6061
law 6139
subst 6125 6061 6124 6138 6140
= 5771 193
= 5770 1
* 1 4426
+ 6144 5
+ 1 6145
* 17 6146
* 5 4404
+ 6148 17
+ 5 6149
* 112 6150
= 6151 1
* 17 6145
+ 70 6153
* 112 6149
+ 148 6155
= 6156 1
+ 5776 6153
+ 4402 6155
= 6159 5804
= 6155 1
* 17 6144
+ 6162 69
* 112 6148
+ 6164 515
= 6165 1
+ 5775 69
+ 5793 515
= 6168 5802
refl 6167
law 6170
subst 6169 69 4426 6049 6171
+ 1 515
= 6165 6173
= 6164 1
* 17 4426
* 1 6176
* 5 5120
= 6178 59
= 5120 1
* 4426 17
spec 5914 17 5915
* 69 17
= 5126 4920
refl 6183
law 6185
subst 6184 69 4426 6049 6186
= 1 5126
* 515 1
* 112 70
= 6189 6190
spec 4663 5 4664
spec 6191 17 6192
subst 6188 6183 6176 6193 6186
subst 6180 6183 6181 6187 6194
subst 6180 6181 5774 6182 6195
refl 6177
law 6197
subst 6179 6176 5774 6196 6198
* 5776 4426
spec 5892 4426 5893
* 70 4426
* 148 4404
= 6203 4405
refl 6202
law 6205
subst 6204 70 5776 5900 6206
= 1 6203
spec 5875 4426 5905
subst 6208 6202 6162 6209 6206
subst 6175 6202 6200 6207 6210
subst 6175 6200 6177 6201 6211
subst 6175 6177 5775 6199 6212
refl 6163
law 6214
subst 6174 6162 5775 6213 6215
subst 6166 6167 5791 6172 6216
+ 6148 1
* 112 6218
+ 6164 281
= 6219 6220
spec 4630 6144 4631
spec 6221 5 6222
subst 6161 6163 5791 6217 6223
refl 6158
law 6225
subst 6160 6153 5791 6224 6226
+ 1 6155
= 6156 6228
refl 6154
law 6230
subst 6229 70 5776 5900 6231
subst 6157 6158 5797 6227 6232
spec 4630 1 4631
spec 3776 6145 6234
subst 6152 6154 5797 6233 6235
subst 6152 5797 5778 5814 6236
= 5770 281
= 5769 1
+ 6145 1
+ 6149 5
= 6241 1
+ 6144 13
+ 6148 8
+ 5 6218
= 6244 6245
* 17 4429
+ 6247 8
+ 6247 1
+ 5 6249
= 6248 6250
all 6251
spec 34 6144 845
spec 6252 1 6253
spec 6246 5 6254
+ 6144 8
+ 6148 18
= 6257 6218
refl 6256
law 6259
subst 6258 8 13 3977 6260
+ 6149 1
+ 6148 25
= 6262 6263
+ 6247 5
+ 6265 1
= 6266 6248
all 6267
spec 23 6144 845
spec 6268 5 6269
spec 6264 1 6270
subst 6242 6256 6243 6261 6271
subst 6242 6243 6146 6255 6272
= 5769 13
= 5768 1
* 5 5785
* 17 5788
= 6277 1
+ 5 6144
spec 3062 6144 3063
* 5 5776
+ 3760 6281
* 17 4402
+ 3763 6283
= 6284 1
+ 5 6281
+ 17 6283
= 6287 25
= 6283 1
* 64 17
spec 4733 17 4734
* 59 17
* 69 112
= 6293 4920
refl 6292
law 6295
subst 6294 59 64 5868 6296
= 1 6293
spec 84 17 5878
subst 6298 6292 6281 6299 6296
subst 6289 6292 6290 6297 6300
subst 6289 6290 6144 6291 6301
refl 6286
law 6303
subst 6288 6281 6144 6302 6304
+ 1 6283
= 6284 6306
refl 6282
law 6308
subst 6307 3760 5 3786 6309
subst 6285 6286 6279 6305 6310
spec 3793 5776 3794
subst 6278 6282 6279 6311 6312
subst 6278 6279 6145 6280 6313
= 5768 70
refl 569
law 6316
subst 6315 568 5785 6019 6317
subst 6275 6276 6145 6314 6318
refl 570
law 6320
subst 6274 569 6145 6319 6321
subst 6239 6240 6146 6273 6322
refl 571
law 6324
subst 6238 570 6146 6323 6325
subst 6143 6147 5778 6237 6326
refl 572
law 6328
subst 6142 571 5778 6327 6329
subst 5772 6124 6061 6141 6330
subst 5772 6061 5779 6123 6331
subst 5772 5779 574 6060 6332
gen 6333
gen 6334
gen 6335
mp 578 5766 6336
intro 6337
* 1337 5
* 5716 1
s 6340
= 6339 6341
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
= 58 249
imp 6349 89
all 6350
spec 1677 193 845
spec 393 1 845
mp 393 6352 6353
= 113 127
imp 6355 89
all 6356
imp 6357 89
imp 778 186
imp 1486 6359
spec 5410 17 5411
spec 6360 112 6361
+ 193 5
= 6363 17
spec 587 5 845
+ 6 17
= 6366 1
+ 51 13
+ 168 5
= 1 6369
= 6369 1
+ 51 17
+ 6372 5
= 6373 1
+ 51 18
= 6375 216
refl 5263
law 6377
subst 6376 8 13 3977 6378
+ 6372 1
+ 51 25
= 6380 6381
spec 5823 5 5824
spec 6382 1 6383
subst 6374 5263 6368 6379 6384
= 6369 13
= 168 1
+ 5 51
spec 3062 51 3063
+ 17 51
= 1 6390
= 6390 1
+ 5 0
s 6393
+ 17 0
s 6395
= 6396 193
add0 5
law 6398
refl 6394
law 6400
subst 6397 6393 5 6399 6401
addS 5 0
law 6403
subst 6392 6394 6 6402 6404
refl 6388
law 6406
subst 6391 6388 6 6405 6407
subst 6387 6388 3928 6389 6408
refl 7
law 6410
subst 6386 6 3928 6409 6411
subst 6371 5821 6368 6385 6412
subst 6370 7 6368 6413 6411
+ 216 5
spec 5823 1 5824
spec 5822 5 6416
= 6366 42
= 6 1
+ 1 51
spec 15 1 845
spec 14 51 6421
= 1 6388
= 6388 1
+ 1 0
s 6425
= 6394 193
add0 1
law 6428
refl 6426
law 6430
subst 6427 6425 1 6429 6431
addS 1 0
law 6433
subst 6424 6426 193 6432 6434
refl 6420
law 6436
subst 6423 6420 193 6435 6437
subst 6419 6420 216 6422 6438
refl 6363
law 6440
subst 6418 193 216 6439 6441
subst 6367 6415 6368 6417 6442
subst 6367 6368 7 6414 6443
subst 6367 7 17 845 6444
mp 6364 6365 6445
intro 6446
mp 589 6362 6447
mp 6358 6448 845
mp 3084 6354 6449
* 1843 5
s 5687
= 6451 6452
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
all 6457
imp 6458 89
* 1337 1
* 1336 1336
* 1336 6461
s 6462
= 6460 6463
imp 6464 89
all 6465
= 216 1336
imp 6467 89
all 6468
imp 6469 89
spec 513 546 845
= 216 354
imp 6472 89
all 6473
imp 6474 89
imp 220 6475
imp 3264 6476
spec 405 168 845
spec 6477 249 6478
mp 3260 6479 3296
mp 1724 6480 845
mp 6470 6471 6481
* 707 818
s 6483
* 6484 5
s 5670
= 6485 6486
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
* 353 17
* 353 1842
* 6494 6495
+ 6496 5
* 1843 6497
= 6498 6452
imp 6499 89
all 6500
imp 6501 89
* 236 1336
* 301 6503
+ 6504 1
spec 6491 6505 845
* 1337 6505
* 5716 6504
s 6508
= 6507 6509
spec 6500 6504 845
= 6498 1
* 1337 6504
+ 6513 6460
* 1843 6496
+ 6515 6451
= 6516 1
+ 6513 6463
* 1842 1842
* 1842 6519
s 6520
+ 6515 6521
= 6522 1
* 659 6504
s 6524
+ 6513 6525
* 1732 6496
s 6527
+ 6515 6528
= 6529 1
+ 1337 659
* 6531 6504
s 6532
+ 1843 1732
* 6534 6496
s 6535
* 1 6496
s 6537
= 6536 6538
= 1 5686
= 5686 1
+ 236 168
* 6542 238
s 6543
+ 353 236
* 6545 332
s 6546
= 6547 1
+ 1336 659
s 6549
= 1 6534
+ 1843 1
+ 1842 1
s 6553
= 6552 6554
spec 11 1336 845
spec 6555 659 6556
refl 6531
law 6558
subst 6551 6531 6550 6557 6559
= 6547 193
* 6545 1
+ 714 455
= 6562 6563
+ 707 5
* 6565 1
+ 2496 59
= 6566 6567
all 6568
spec 80 236 845
spec 6569 168 6570
spec 6564 238 6571
refl 6544
law 6573
subst 6561 6543 6549 6572 6574
subst 6548 6550 6531 6560 6575
* 1 332
s 6577
= 5686 6578
+ 236 17
s 6580
= 1 6545
addS 236 17
law 6583
refl 6542
law 6585
subst 6582 6542 6581 6584 6586
= 707 193
+ 353 112
= 1 6589
refl 6580
law 6591
subst 6590 6580 127 845 6592
refl 353
law 6594
subst 6588 127 6580 6593 6595
subst 3940 6581 6542 6587 6596
refl 5716
law 6598
subst 6579 353 6542 6597 6599
subst 6541 6544 6531 6576 6600
subst 6540 5716 6531 6601 6599
refl 6533
law 6603
subst 6539 6531 5716 6602 6604
+ 6513 6524
s 6606
+ 6515 6527
s 6608
= 6609 193
= 1 6535
* 6534 1
* 1843 1
* 1732 1
+ 6613 6614
= 6612 6615
+ 6484 5
* 6617 1
* 6484 1
+ 6619 59
= 6618 6620
all 6621
spec 80 1337 845
spec 6622 659 6623
spec 6616 6504 6624
refl 6532
law 6626
subst 6611 6532 6606 6625 6627
refl 6607
law 6629
subst 6610 6606 6532 6628 6630
addS 6513 6524
law 6632
subst 6530 6607 6533 6631 6633
subst 6530 6533 6509 6605 6634
+ 6515 193
= 6522 6636
= 1 6527
= 6527 1
* 168 301
* 238 6503
* 6640 6641
* 332 6495
* 1 6643
= 6644 6520
* 236 6494
= 1 6646
= 6646 1
* 168 5
* 236 6649
* 236 17
* 353 6651
= 6652 714
refl 6650
law 6654
subst 6653 6649 238 845 6655
+ 6148 4402
+ 4426 6657
+ 5 6658
= 1 6652
= 6652 1
+ 5 4426
* 4571 6662
* 3909 4409
= 6664 1
+ 6662 6657
+ 4409 1
+ 17 5840
= 6667 6668
spec 3667 4426 3668
spec 6669 6657 6670
* 51 6662
* 112 6662
+ 6672 6673
* 51 4409
* 127 4409
+ 6675 6676
= 6677 1
+ 6662 6673
+ 4409 6676
= 6680 6667
= 6676 1
+ 4402 6148
+ 1 4427
= 5808 6684
spec 15 4402 845
spec 6685 6148 6686
* 112 4426
+ 148 6688
* 127 4404
+ 146 6690
= 6691 1
+ 4402 6688
+ 4427 6690
= 6694 5808
= 6690 1
* 5 515
* 17 4397
= 6698 70
refl 6697
law 6700
subst 6699 515 4404 4825 6701
* 4402 17
* 4427 1
* 17 4273
= 6704 6705
spec 5876 112 5877
spec 6706 17 6707
* 148 17
* 146 112
= 6710 4920
refl 6709
law 6712
subst 6711 148 4402 5161 6713
= 1 6710
* 146 1
* 127 70
= 6716 6717
spec 5136 5 5137
spec 6718 17 6719
subst 6715 6709 6688 6720 6713
subst 6696 6709 6703 6714 6721
subst 6696 6703 6697 6708 6722
subst 6696 6697 6148 6702 6723
refl 6693
law 6725
subst 6695 6688 6148 6724 6726
+ 1 6690
= 6691 6728
refl 6689
law 6730
subst 6729 148 4402 5161 6731
subst 6692 6693 6683 6727 6732
* 127 25
+ 146 4273
= 6734 6735
* 249 8
+ 4275 3925
= 6737 6738
all 6739
spec 74 112 845
spec 6740 5 6741
spec 6736 4426 6742
subst 6682 6689 6683 6733 6743
subst 6682 6683 6657 6687 6744
refl 6679
law 6746
subst 6681 6673 6657 6745 6747
+ 1 6676
= 6677 6749
= 6675 1
* 51 4426
+ 221 6752
+ 3275 5207
= 6754 1
+ 5 6752
+ 17 5207
= 6757 25
spec 56 4426 845
refl 6756
law 6760
subst 6758 6752 4426 6759 6761
+ 1 5207
= 6754 6763
refl 6753
law 6765
subst 6764 221 5 5221 6766
subst 6755 6756 6662 6762 6767
spec 5228 4426 5234
subst 6751 6753 6662 6768 6769
refl 6674
law 6771
subst 6750 6672 6662 6770 6772
subst 6678 6679 6666 6748 6773
spec 5329 6662 5330
subst 6665 6674 6666 6774 6775
subst 6665 6666 6659 6671 6776
* 4571 6649
* 3909 6651
= 6779 5327
= 6651 1
* 6372 5
* 4571 17
= 6783 1
+ 221 69
+ 3275 515
= 6786 1
+ 5 69
+ 17 515
= 6789 25
refl 6788
law 6791
subst 6790 69 4426 6049 6792
= 6786 6173
refl 6785
law 6795
subst 6794 221 5 5221 6796
subst 6787 6788 6662 6793 6797
= 5308 5311
spec 3932 17 3933
spec 6799 5 6800
subst 6784 6785 6662 6798 6801
= 6651 5776
= 236 1
spec 1265 51 1266
= 1 4779
= 4779 1
= 4784 193
add0 17
law 6809
refl 6396
law 6811
subst 6808 6395 17 6810 6812
addS 17 0
law 6814
subst 6807 6396 168 6813 6815
refl 6390
law 6817
subst 6806 6390 168 6816 6818
subst 6804 6390 6372 6805 6819
refl 6649
law 6821
subst 6803 168 6372 6820 6822
subst 6781 6782 6662 6802 6823
refl 6778
law 6825
subst 6780 6649 6662 6824 6826
* 1 6651
= 6652 6828
subst 6829 236 4571 4797 6655
subst 6661 6778 6663 6827 6830
subst 6661 6663 6659 6777 6831
subst 6660 6650 6659 6832 6655
+ 5 4402
* 6372 6834
+ 17 4427
* 4571 6836
= 6837 1
+ 4426 6148
+ 6834 6839
+ 4404 6247
+ 6836 6841
= 6842 1
+ 4402 6839
+ 5 6844
+ 4427 6841
+ 17 6846
= 6847 25
= 6846 1
+ 4426 6683
+ 4427 6247
+ 4404 6851
= 6852 5840
refl 6850
law 6854
subst 6853 6683 6657 6687 6855
+ 4427 5840
+ 4404 5808
= 6857 6858
+ 4542 8
+ 4542 1
+ 5 6861
= 6860 6862
all 6863
spec 34 4402 845
spec 6864 4426 6865
spec 6859 6148 6866
subst 6849 6850 6658 6856 6867
refl 6845
law 6869
subst 6848 6844 6658 6868 6870
+ 6836 1
+ 17 5808
= 6872 6873
spec 3667 4402 3668
spec 6874 6839 6875
subst 6843 6845 6659 6871 6876
* 51 6834
* 17 6834
+ 6878 6879
* 51 6836
* 112 6836
+ 6881 6882
= 6883 1
+ 6834 6879
+ 6836 6882
= 6886 6872
= 6882 1
+ 69 6283
* 112 4427
+ 515 6890
= 6891 1
+ 4426 6283
+ 4404 6890
= 6894 5840
= 6890 1
* 4426 112
spec 5914 112 5915
* 515 127
= 6899 4265
refl 6293
law 6901
subst 6900 69 4426 6049 6902
= 1 6899
spec 6191 112 6192
subst 6904 6293 6283 6905 6902
subst 6896 6293 6897 6903 6906
subst 6896 6897 6148 6898 6907
refl 6893
law 6909
subst 6895 6283 6148 6908 6910
+ 1 6890
= 6891 6912
refl 6889
law 6914
subst 6913 69 4426 6049 6915
subst 6892 6893 6839 6911 6916
* 112 25
+ 515 281
= 6918 6919
spec 4630 5 4631
spec 6920 4402 6921
subst 6888 6889 6839 6917 6922
refl 6885
law 6924
subst 6887 6879 6839 6923 6925
+ 1 6882
= 6883 6927
= 6881 1
+ 221 5951
* 51 4427
+ 3275 6931
= 6932 1
+ 5 5951
+ 17 6931
= 6935 25
spec 56 4402 845
refl 6934
law 6938
subst 6936 5951 4402 6937 6939
+ 1 6931
= 6932 6941
refl 6930
law 6943
subst 6942 221 5 5221 6944
subst 6933 6934 6834 6940 6945
spec 5228 4402 5234
subst 6929 6930 6834 6946 6947
refl 6880
law 6949
subst 6928 6878 6834 6948 6950
subst 6884 6885 6840 6926 6951
spec 6799 6834 6800
subst 6838 6880 6840 6952 6953
subst 6838 6840 6659 6877 6954
* 6372 301
* 4571 6494
= 6957 5308
= 6494 1
* 4571 5
* 3909 17
= 6961 1
+ 221 148
+ 3275 146
= 6964 1
+ 5 148
+ 17 146
= 6967 25
refl 6966
law 6969
subst 6968 148 4402 5161 6970
+ 1 146
= 6964 6972
refl 6963
law 6974
subst 6973 221 5 5221 6975
subst 6965 6966 6834 6971 6976
spec 5329 5 5330
subst 6962 6963 6834 6977 6978
= 6494 5776
refl 301
law 6981
subst 6980 236 4571 4797 6982
subst 6959 6960 6834 6979 6983
refl 6956
law 6985
subst 6958 301 6834 6984 6986
* 1 6494
= 6646 6988
refl 6640
law 6990
subst 6989 168 6372 6820 6991
subst 6648 6956 6835 6987 6992
subst 6648 6835 6659 6955 6993
subst 6648 6659 6650 6833 6994
subst 6648 6650 1336 6656 6995
subst 6647 6640 1336 6996 6991
* 1842 1
= 6998 6520
= 1 6643
= 6643 1
* 238 236
* 7002 1336
* 332 353
* 7004 1842
* 1 1842
= 7005 7006
* 332 1
= 7008 6577
spec 66 238 845
spec 7009 236 7010
refl 7003
law 7012
subst 7007 7002 1336 7011 7013
= 1 7005
* 7004 1
* 332 714
= 7016 7017
* 818 5
* 7019 1
* 818 59
= 7020 7021
all 7022
spec 86 238 845
spec 7023 236 7024
spec 7018 1336 7025
subst 7015 7003 6641 7026 7013
subst 7001 7003 6461 7014 7027
refl 6641
law 7029
subst 7000 6641 6461 7028 7030
refl 6462
law 7032
subst 6999 6461 6641 7031 7033
subst 6645 1336 6640 6997 7034
* 6494 1
* 1732 7036
* 6646 7008
= 7037 7038
* 3378 59
* 818 1
* 354 7041
= 7040 7042
all 7043
* 2492 59
* 884 70
= 7045 7046
all 7047
all 7048
spec 521 168 845
spec 7049 238 7050
spec 7044 301 7051
spec 7039 6503 7052
subst 6639 6642 6462 7035 7053
refl 6524
law 7055
subst 6638 6524 6462 7054 7056
refl 6518
law 7058
subst 6637 6462 6524 7057 7059
subst 6523 6526 6509 6635 7060
+ 6515 1
= 6516 7062
refl 6514
law 7064
subst 7063 6460 6463 845 7065
subst 6517 6518 6509 7061 7066
+ 6496 1
* 1843 7068
+ 6515 6613
= 7069 7070
* 6484 8
+ 6485 6619
= 7072 7073
all 7074
spec 74 1337 845
spec 7075 6504 7076
spec 7071 1 7077
subst 6512 6514 6509 7067 7078
mp 6510 6511 7079
intro 7080
mp 6502 6506 7081
intro 7082
mp 6493 845 7083
intro 7084
gen 7085
mp 6466 6482 7086
intro 7087
dne 7088
mp 6459 845 7089
intro 7090
gen 7091
mp 6351 6450 7092
intro 7093
dne 7094
mp 6348 845 7095
intro 7096
gen 7097
mp 544 845 7098
intro 7099
dne 7100
intro 7101
intro 7102
intro 7103
intro 7104
gen 7105
gen 7106
gen 7107
gen 7108
mp 567 6338 7109
intro 7110
* 4397 69
= 7112 1
* 112 83
* 112 69
* 127 7115
= 7116 1
* 112 4732
* 146 148
= 1 7119
spec 6718 70 6719
refl 517
law 7122
subst 7120 517 7118 7121 7123
= 7116 4273
= 7115 1
* 17 148
= 1 7127
= 7127 1
= 7127 70
refl 4732
law 7131
subst 7130 70 5776 5900 7132
subst 7129 6281 6144 6302 7133
subst 7128 4732 6144 7134 7132
* 17 64
= 6688 1
* 1 69
= 6697 59
refl 7138
law 7140
subst 7139 69 4426 6049 7141
* 5776 5
spec 5892 5 5893
* 70 5
= 6709 5776
refl 7145
law 7147
subst 7146 70 5776 5900 7148
= 1 6709
spec 5875 5 5905
subst 7150 7145 7136 7151 7148
subst 7137 7145 7143 7149 7152
subst 7137 7143 7138 7144 7153
subst 7137 7138 6144 7142 7154
= 7115 281
refl 83
law 7157
subst 7156 59 64 5868 7158
subst 7126 7136 6144 7155 7159
subst 7126 6144 4732 7135 7160
refl 7114
law 7162
subst 7125 83 4732 7161 7163
subst 7117 7118 517 7124 7164
spec 5135 59 5138
subst 7113 7114 517 7165 7166
gen 7167
gen 7168
gen 7169
gen 7170
mp 522 7111 7171
intro 7172
spec 504 1 845
mp 220 7174 845
* 168 1
* 17 5773
s 7177
= 7176 7178
imp 7179 89
all 7180
imp 7181 89
s 59
* 6 7183
= 7184 508
spec 7180 7183 845
s 64
* 193 7187
* 1 1
* 1 7189
s 7190
= 7188 7191
subst 2021 5 193 845 2023
s 6
* 6 5
s 7195
* 7194 7196
= 7197 1
+ 7189 7190
+ 7189 7199
+ 7189 7200
+ 1 7201
+ 1 7202
+ 1 7203
+ 51 7204
+ 51 7205
* 193 193
* 193 7207
s 7208
* 6 6
* 6 7210
s 7211
= 1 7212
= 7212 1
+ 7205 51
+ 506 507
+ 506 7216
+ 506 7217
+ 5 7218
+ 5 7219
+ 5 7220
+ 51 7221
+ 7222 51
= 7223 1
+ 7204 51
+ 51 7225
+ 7221 51
+ 51 7227
= 7228 216
= 7227 1
+ 51 7203
+ 1 7231
spec 5264 7203 5266
+ 7203 51
+ 1 7234
+ 7220 51
+ 5 7236
= 7237 8
= 7236 1
+ 51 7202
+ 1 7240
spec 5264 7202 5266
+ 7202 51
+ 1 7243
+ 7219 51
+ 5 7245
= 7246 8
= 7245 1
+ 51 7201
+ 1 7249
spec 5264 7201 5266
+ 7201 51
+ 1 7252
+ 7218 51
+ 5 7254
= 7255 8
= 7254 1
+ 51 7200
+ 7189 7258
+ 506 216
+ 506 1
+ 51 7261
= 7260 7262
+ 5773 8
+ 5773 1
+ 5 7265
= 7264 7266
all 7267
spec 34 7189 845
spec 7268 51 7269
spec 7263 7200 7270
+ 7200 51
+ 7189 7272
+ 7217 51
+ 506 7274
= 7275 7261
= 7274 1
+ 51 7199
+ 7189 7278
spec 7263 7199 7270
+ 7199 51
+ 7189 7281
+ 7216 51
+ 506 7283
= 7284 7261
= 7283 1
+ 51 7190
+ 7189 7287
spec 7263 7190 7270
+ 7190 51
+ 7189 7290
+ 507 51
+ 506 7292
= 7293 7261
+ 507 1
+ 1 507
= 7295 7296
spec 15 7190 845
spec 7297 51 7298
refl 7291
law 7300
subst 7294 7290 7287 7299 7301
+ 7216 1
+ 506 7295
= 7303 7304
+ 5773 5
+ 7306 1
= 7307 7264
all 7308
spec 23 7189 845
spec 7309 7190 7310
spec 7305 51 7311
subst 7286 7291 7288 7302 7312
subst 7286 7288 7278 7289 7313
refl 7282
law 7315
subst 7285 7281 7278 7314 7316
+ 7217 1
+ 506 7303
= 7318 7319
spec 7309 7199 7310
spec 7320 51 7321
subst 7277 7282 7279 7317 7322
subst 7277 7279 7258 7280 7323
refl 7273
law 7325
subst 7276 7272 7258 7324 7326
+ 7218 1
+ 506 7318
= 7328 7329
spec 7309 7200 7310
spec 7330 51 7331
subst 7257 7273 7259 7327 7332
subst 7257 7259 7249 7271 7333
refl 7253
law 7335
subst 7256 7252 7249 7334 7336
+ 7219 1
+ 5 7328
= 7338 7339
spec 22 7201 3710
spec 7340 51 7341
subst 7248 7253 7250 7337 7342
subst 7248 7250 7240 7251 7343
refl 7244
law 7345
subst 7247 7243 7240 7344 7346
+ 7220 1
+ 5 7338
= 7348 7349
spec 22 7202 3710
spec 7350 51 7351
subst 7239 7244 7241 7347 7352
subst 7239 7241 7231 7242 7353
refl 7235
law 7355
subst 7238 7234 7231 7354 7356
+ 7221 1
+ 5 7348
= 7358 7359
spec 22 7203 3710
spec 7360 51 7361
subst 7230 7235 7232 7357 7362
subst 7230 7232 7205 7233 7363
refl 7226
law 7365
subst 7229 7225 7205 7364 7366
+ 7222 1
+ 51 7358
= 7368 7369
spec 5823 7204 5824
spec 7370 51 7371
subst 7224 7226 7206 7367 7372
s 7205
= 1 7223
+ 7205 0
s 7376
+ 7222 0
s 7378
= 7379 193
add0 7205
law 7381
refl 7377
law 7383
subst 7380 7376 7205 7382 7384
addS 7205 0
law 7386
subst 7224 7377 7374 7385 7387
refl 7215
law 7389
subst 7375 7215 7374 7388 7390
= 7212 193
= 7211 1
+ 1 7189
+ 1 7394
+ 51 7395
* 216 7396
+ 5 506
+ 5 7398
+ 51 7399
* 3928 7400
= 7401 1
+ 1 7200
+ 7396 7403
+ 5 7217
+ 7400 7405
= 7406 1
+ 7395 7403
+ 51 7408
+ 7399 7405
+ 51 7410
= 7411 216
= 7410 1
+ 7394 7403
+ 1 7414
+ 7398 7405
+ 5 7416
= 7417 8
= 7416 1
+ 7189 7403
+ 1 7420
+ 506 7405
+ 5 7422
= 7423 8
+ 506 8
+ 5 7261
= 7425 7426
spec 7268 1 7269
spec 7427 7200 7428
refl 7421
law 7430
subst 7424 7420 7202 7429 7431
+ 7398 1
= 7433 7426
spec 22 7189 3710
spec 7434 7403 7435
subst 7419 7421 7203 7432 7436
refl 7415
law 7438
subst 7418 7414 7203 7437 7439
+ 7399 1
+ 5 7433
= 7441 7442
spec 22 7394 3710
spec 7443 7403 7444
subst 7413 7415 7204 7440 7445
refl 7409
law 7447
subst 7412 7408 7204 7446 7448
+ 7400 1
+ 51 7441
= 7450 7451
spec 5823 7395 5824
spec 7452 7403 7453
subst 7407 7409 7205 7449 7454
* 51 7396
* 1 7396
+ 7456 7457
* 51 7400
* 5 7400
+ 7459 7460
= 7461 1
+ 7396 7457
+ 7400 7460
= 7464 7450
= 7460 1
* 1 7395
+ 52 7467
* 5 7399
+ 3760 7469
= 7470 1
+ 1 7467
+ 5 7469
= 7473 8
= 7469 1
* 1 7394
+ 7189 7476
* 5 7398
+ 506 7478
= 7479 7261
* 5 8
+ 506 59
= 7481 7482
spec 73 1 3814
spec 7483 7189 7484
refl 7477
law 7486
subst 7480 7476 7199 7485 7487
spec 7483 7394 7484
subst 7475 7477 7200 7488 7489
refl 7472
law 7491
subst 7474 7467 7200 7490 7492
+ 1 7469
= 7470 7494
refl 7468
law 7496
subst 7495 52 1 3822 7497
subst 7471 7472 7403 7493 7498
spec 3829 7395 3830
subst 7466 7468 7403 7499 7500
refl 7463
law 7502
subst 7465 7457 7403 7501 7503
+ 1 7460
= 7461 7505
= 7459 1
* 51 7395
+ 5948 7508
* 51 7399
+ 5948 7510
= 7511 1
+ 51 7508
+ 51 7510
= 7514 216
= 7510 1
* 51 7394
+ 55 7517
* 51 7398
+ 221 7519
= 7520 1
+ 1 7517
+ 5 7519
= 7523 8
= 7519 1
* 51 7189
+ 55 7526
* 51 506
+ 221 7528
= 7529 1
+ 1 7526
+ 5 7528
= 7532 8
spec 56 7189 845
refl 7531
law 7535
subst 7533 7526 7189 7534 7536
+ 1 7528
= 7529 7538
refl 7527
law 7540
subst 7539 55 1 4332 7541
subst 7530 7531 7394 7537 7542
spec 5232 1 5233
spec 5231 7189 7544
subst 7525 7527 7394 7543 7545
refl 7522
law 7547
subst 7524 7517 7394 7546 7548
+ 1 7519
= 7520 7550
refl 7518
law 7552
subst 7551 55 1 4332 7553
subst 7521 7522 7395 7549 7554
spec 5231 7394 7544
subst 7516 7518 7395 7555 7556
refl 7513
law 7558
subst 7515 7508 7395 7557 7559
+ 1 7510
= 7511 7561
refl 7509
law 7563
subst 7562 5948 51 5963 7564
subst 7512 7513 7396 7560 7565
spec 5970 7395 5971
subst 7507 7509 7396 7566 7567
refl 7458
law 7569
subst 7506 7456 7396 7568 7570
subst 7462 7463 7404 7504 7571
spec 3932 1 3933
spec 3931 7396 7573
subst 7402 7458 7404 7572 7574
subst 7402 7404 7205 7455 7575
* 216 7207
* 3928 7210
= 7578 3929
= 7210 1
* 216 216
* 3928 3928
= 7582 1
+ 216 7394
spec 5822 7394 6416
* 1 216
+ 5968 7586
* 51 3928
* 5 3928
+ 7588 7589
= 7590 1
+ 216 7586
+ 3928 7589
= 7593 5821
= 7589 1
+ 52 7189
+ 3760 506
+ 1 506
= 7597 7598
refl 7596
law 7600
subst 7599 52 1 3822 7601
spec 3829 1 3830
subst 7595 7596 7394 7602 7603
refl 7592
law 7605
subst 7594 7586 7394 7604 7606
+ 1 7589
= 7590 7608
= 7588 1
+ 5948 221
= 7611 1
+ 51 55
+ 51 221
= 7614 216
refl 7613
law 7616
subst 7615 55 1 4332 7617
+ 1 221
= 7611 7619
refl 5969
law 7621
subst 7620 5948 51 5963 7622
subst 7612 7613 216 7618 7623
spec 5970 1 5971
subst 7610 5969 216 7624 7625
refl 7587
law 7627
subst 7609 5968 216 7626 7628
subst 7591 7592 7584 7607 7629
spec 3931 216 7573
subst 7583 7587 7584 7630 7631
subst 7583 7584 7396 7585 7632
* 216 193
* 3928 6
= 7635 3929
refl 7634
law 7637
subst 7636 193 216 6439 7638
* 1 6
= 7210 7640
refl 7207
law 7642
subst 7641 193 216 6439 7643
subst 7580 7634 7581 7639 7644
subst 7580 7581 7396 7633 7645
refl 7577
law 7647
subst 7579 7207 7396 7646 7648
* 1 7210
= 7211 7650
refl 7208
law 7652
subst 7651 193 216 6439 7653
subst 7393 7577 7397 7649 7654
subst 7393 7397 7205 7576 7655
refl 7209
law 7657
subst 7392 7208 7205 7656 7658
subst 7214 7374 7215 7391 7659
subst 7214 7215 7206 7373 7660
subst 7213 7209 7206 7661 7658
+ 51 216
+ 51 7394
* 7663 7664
+ 51 3928
+ 51 7398
* 7666 7667
= 7668 1
+ 1 7403
+ 51 7670
+ 7664 7671
+ 5 7405
+ 51 7673
+ 7667 7674
= 7675 1
+ 7394 7671
+ 51 7677
+ 7398 7674
+ 51 7679
= 7680 216
= 7679 1
+ 7189 7671
+ 1 7683
+ 506 7674
+ 5 7685
= 7686 8
= 7685 1
+ 7189 7670
+ 51 7689
+ 506 7673
+ 51 7691
= 7692 216
= 7691 1
spec 7427 7403 7428
subst 7694 7421 7203 7432 7695
refl 7690
law 7697
subst 7693 7689 7203 7696 7698
spec 7263 7670 7270
subst 7688 7690 7231 7699 7700
refl 7684
law 7702
subst 7687 7683 7231 7701 7703
spec 7434 7671 7435
subst 7682 7684 7232 7704 7705
subst 7682 7232 7205 7233 7706
refl 7678
law 7708
subst 7681 7677 7205 7707 7709
+ 7667 1
+ 51 7433
= 7711 7712
spec 5823 7394 5824
spec 7713 7671 7714
subst 7676 7678 7206 7710 7715
* 51 7664
* 216 7664
+ 7717 7718
* 51 7667
* 3928 7667
+ 7720 7721
= 7722 1
+ 7664 7718
+ 7667 7721
= 7725 7711
= 7721 1
+ 1 7199
+ 7664 7728
+ 5 7216
+ 7667 7730
= 7731 1
+ 7394 7728
+ 51 7733
+ 7398 7730
+ 51 7735
= 7736 216
= 7735 1
+ 7189 7728
+ 1 7739
+ 506 7730
+ 5 7741
= 7742 8
spec 7427 7199 7428
refl 7740
law 7745
subst 7743 7739 7403 7744 7746
spec 7434 7728 7435
subst 7738 7740 7670 7747 7748
refl 7734
law 7750
subst 7737 7733 7670 7749 7751
spec 7713 7728 7714
subst 7732 7734 7671 7752 7753
* 1 7664
+ 7717 7755
* 5 7667
+ 7720 7757
= 7758 1
+ 7664 7755
+ 7667 7757
= 7761 7711
= 7757 1
+ 52 7476
+ 3760 7478
= 7765 1
+ 1 7476
+ 5 7478
= 7768 8
refl 7767
law 7770
subst 7769 7476 7199 7485 7771
+ 1 7478
= 7765 7773
refl 7764
law 7775
subst 7774 52 1 3822 7776
subst 7766 7767 7728 7772 7777
spec 3829 7394 3830
subst 7763 7764 7728 7778 7779
refl 7760
law 7781
subst 7762 7755 7728 7780 7782
+ 1 7757
= 7758 7784
= 7720 1
+ 5948 7517
+ 5948 7519
= 7788 1
+ 51 7517
+ 51 7519
= 7791 216
refl 7790
law 7793
subst 7792 7517 7394 7546 7794
= 7788 7550
refl 7787
law 7797
subst 7796 5948 51 5963 7798
subst 7789 7790 7664 7795 7799
spec 5970 7394 5971
subst 7786 7787 7664 7800 7801
refl 7756
law 7803
subst 7785 7717 7664 7802 7804
subst 7759 7760 7729 7783 7805
spec 3931 7664 7573
subst 7727 7756 7729 7806 7807
subst 7727 7729 7671 7754 7808
refl 7724
law 7810
subst 7726 7718 7671 7809 7811
+ 1 7721
= 7722 7813
refl 7719
law 7815
subst 7814 7717 7664 7802 7816
subst 7723 7724 7672 7812 7817
* 7666 1
+ 55 3929
= 7819 7820
spec 3932 216 3933
spec 7821 7664 7822
subst 7669 7719 7672 7818 7823
subst 7669 7672 7206 7716 7824
* 193 1
s 7826
* 7663 7827
* 7666 7196
= 7829 7819
= 7196 1
+ 7394 51
+ 7398 51
= 7833 1
+ 51 7189
+ 1 7835
spec 5264 7189 5266
+ 7189 51
+ 1 7838
+ 506 51
+ 5 7840
= 7841 8
= 7261 7598
spec 15 7189 845
spec 7843 51 7844
refl 7839
law 7846
subst 7842 7838 7835 7845 7847
spec 7434 51 7435
subst 7834 7839 7836 7848 7849
subst 7834 7836 7664 7837 7850
s 7394
= 1 7833
+ 7394 0
s 7854
+ 7398 0
s 7856
= 7857 193
add0 7394
law 7859
refl 7855
law 7861
subst 7858 7854 7394 7860 7862
addS 7394 0
law 7864
subst 7834 7855 7852 7863 7865
refl 7832
law 7867
subst 7853 7832 7852 7866 7868
= 7196 193
= 7195 1
* 216 1
* 3928 5
= 7873 1
+ 55 7189
+ 221 506
= 7876 7598
refl 7875
law 7878
subst 7877 55 1 4332 7879
spec 3931 1 7573
subst 7874 7875 7394 7880 7881
= 7195 64
refl 7826
law 7884
subst 7883 193 216 6439 7885
subst 7871 7872 7394 7882 7886
refl 7827
law 7888
subst 7870 7826 7394 7887 7889
subst 7831 7852 7832 7869 7890
subst 7831 7832 7664 7851 7891
refl 7828
law 7893
subst 7830 7827 7664 7892 7894
* 1 7196
= 7197 7896
s 193
= 7194 1
+ 216 51
+ 3928 51
= 7901 1
+ 51 6420
+ 51 6388
= 7904 216
refl 7903
law 7906
subst 7905 6420 216 6422 7907
spec 5822 51 6416
subst 7902 7903 7663 7908 7909
s 216
= 1 7901
+ 216 0
s 7913
+ 3928 0
s 7915
= 7916 193
add0 216
law 7918
refl 7914
law 7920
subst 7917 7913 216 7919 7921
addS 216 0
law 7923
subst 7902 7914 7911 7922 7924
refl 7900
law 7926
subst 7912 7900 7911 7925 7927
= 7194 193
refl 7898
law 7930
subst 7929 193 216 6439 7931
subst 7899 7911 7900 7928 7932
subst 7899 7900 7663 7910 7933
* 7898 7827
refl 7935
law 7936
subst 7897 7898 7663 7934 7937
subst 7198 7828 7665 7895 7938
subst 7198 7665 7206 7825 7939
subst 7198 7206 7209 7662 7940
subst 7192 193 5 7193 7941
mp 7185 7186 7942
intro 7943
mp 7182 845 7944
intro 7945
gen 7946
mp 196 7175 7947
intro 7948
dne 7949
intro 7950
gen 7951
mp 514 7173 7952
intro 7953
spec 198 1 845
= 0 1
imp 7956 89
imp 220 7957
spec 189 0 845
spec 7958 1 7959
mp 220 7960 845
subst 275 1 0 845 2624
mp 7956 7961 7962
intro 7963
mp 192 7955 7964
intro 7965
gen 7966
mp 505 7954 7967
intro 7968
imp 483 89
all 7970
= 2285 17
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
imp 759 7976
imp 7977 89
imp 7978 89
all 7979
imp 7980 89
* 193 5
spec 467 7982 845
spec 7981 17 7983
imp 767 89
all 7985
imp 7986 89
spec 7985 1 845
imp 2292 767
* 547 1
+ 7990 5
= 7991 238
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
imp 1110 7996
imp 7997 89
imp 7998 1539
all 7999
= 476 332
imp 8001 89
all 8002
imp 8003 89
imp 8004 89
imp 474 8005
imp 8006 89
= 332 485
imp 8008 89
all 8009
imp 8010 89
imp 8011 89
imp 474 8012
imp 8013 89
imp 8007 8014
all 8015
all 8016
spec 496 112 845
spec 8017 17 8018
spec 8000 5 8019
spec 7989 1 8020
mp 483 8021 845
mp 492 7988 8022
intro 8023
mp 7987 845 8024
intro 8025
gen 8026
mp 7971 7984 8027
intro 8028
dne 8029
gen 8030
gen 8031
gen 8032
mp 503 7969 8033
intro 8034
mp 482 845 2431
intro 8036
dne 8037
mp 474 845 8038
mp 480 845 845
intro 8040
intro 8041
mp 482 845 8042
intro 8043
dne 8044
spec 253 1 845
= 249 1
= 1 2444
subst 8048 476 127 845 2455
subst 8047 476 485 2456 8049
mp 486 8046 8050
intro 8051
mp 255 845 8052
intro 8053
gen 8054
mp 479 8045 8055
intro 8056
dne 8057
mp 489 8039 8058
intro 8059
intro 8060
gen 8061
gen 8062
gen 8063
gen 8064
mp 497 8035 8065
intro 8066
= 456 168
imp 8068 89
all 8069
imp 8070 89
imp 8071 89
imp 454 8072
imp 8073 89
imp 8074 89
all 8075
imp 8076 89
imp 466 8077
all 8078
= 7 168
imp 8080 89
all 8081
imp 8082 89
+ 7176 5
= 8084 0
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
imp 8083 8089
imp 8090 89
imp 8091 89
all 8092
imp 8093 89
ind 466
+ 58 0
= 8096 0
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
imp 393 8101
imp 8102 89
spec 8092 0 845
mp 393 845 6353
* 193 0
+ 8106 0
= 8107 0
spec 8098 0 845
* 6 0
+ 8110 0
= 8111 1
mul0 193
law 8113
add0 8106
law 8115
subst 8112 8106 0 8114 8116
mp 8108 8109 8117
intro 8118
mp 8100 8105 8119
intro 8120
mp 8103 8104 8121
intro 8122
mp 8094 8095 8123
+ 714 5
= 8125 236
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
imp 5433 8130
imp 8131 89
imp 8132 89
all 8133
imp 8134 89
mp 460 845 845
intro 8136
intro 8137
mp 462 845 8138
intro 8139
dne 8140
+ 2496 5
= 8142 353
imp 8143 89
all 8144
imp 8145 89
imp 8146 89
imp 5528 8147
imp 8148 89
imp 8149 89
all 8150
imp 8151 89
= 6 236
imp 8153 89
s 168
+ 8155 1
= 8156 353
imp 8157 89
all 8158
imp 8159 89
+ 714 168
= 8161 236
imp 8162 89
all 8163
imp 8164 89
imp 8165 89
imp 8160 8166
imp 8167 89
spec 8150 6 845
imp 6387 89
+ 259 1
= 8171 5
imp 8172 89
all 8173
imp 8174 89
imp 8170 8175
imp 1564 8176
spec 210 6 845
spec 8177 236 8178
mp 1507 8179 845
mp 8154 8180 845
mp 8160 845 8181
+ 455 6
= 8183 168
spec 8163 1 845
+ 354 168
= 8186 1
s 456
s 2478
= 8189 193
refl 8188
law 8191
subst 8190 456 17 845 8192
addS 455 5
law 8194
subst 8187 8188 168 8193 8195
mp 8184 8185 8196
intro 8197
mp 8165 8182 8198
intro 8199
mp 8168 8169 8200
intro 8201
mp 8152 845 8202
intro 8203
+ 714 0
= 8205 236
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
imp 3264 8210
imp 8211 89
spec 8150 0 845
spec 393 112 845
mp 3264 845 8214
* 236 193
+ 8216 0
= 8217 168
spec 8207 193 845
+ 2930 0
= 8220 1
+ 455 236
= 2770 1
+ 64 1
+ 64 168
= 8224 8225
= 1 353
= 1 168
refl 6
law 8229
subst 8228 6 236 845 8230
refl 236
law 8232
subst 8227 236 6 8231 8233
+ 58 6
refl 8235
law 8236
subst 8226 6 236 8234 8237
subst 8223 8183 168 8196 8238
mulS 236 1
law 8240
add0 8216
law 8242
subst 8221 8216 8222 8241 8243
subst 8221 8222 168 8239 8244
mp 8218 8219 8245
intro 8246
mp 8209 8215 8247
intro 8248
mp 8212 8213 8249
intro 8250
mp 8152 845 8251
intro 8252
mp 8154 8204 8253
intro 8254
dne 8255
mp 8152 845 8256
intro 8257
gen 8258
mp 459 8141 8259
intro 8260
dne 8261
intro 8262
mp 462 845 2659
intro 8264
dne 8265
mp 454 8263 8266
mp 8135 845 8267
intro 8268
gen 8269
mp 465 845 8270
intro 8271
dne 8272
intro 8273
gen 8274
mp 8079 8124 8275
gen 8276
mp 468 8067 8277
intro 8278
= 8 236
imp 8280 89
all 8281
imp 8282 89
imp 8283 436
imp 220 8284
all 8285
imp 8286 440
imp 8287 89
imp 8288 89
imp 220 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 448 8294
all 8295
= 8 0
imp 8297 89
all 8298
imp 8299 89
imp 8300 436
imp 220 8301
all 8302
imp 8303 200
imp 8304 89
imp 8305 89
imp 220 8306
imp 8307 89
imp 8308 89
all 8309
imp 8310 89
ind 448
= 59 168
imp 8313 89
all 8314
imp 8315 89
imp 8300 8316
imp 220 8317
all 8318
imp 102 89
imp 8319 8320
imp 8321 89
imp 8322 89
imp 393 8323
imp 8324 89
spec 8309 193 845
= 216 0
imp 8327 89
all 8328
imp 8329 89
spec 181 0 845
imp 108 220
imp 398 8332
all 8333
spec 125 51 845
spec 8334 1 8335
spec 8333 0 8336
mp 220 8337 845
mp 8300 8338 845
mp 8330 8331 8339
intro 8340
dne 8341
intro 8342
intro 8343
gen 8344
mp 8319 845 8345
mp 102 8346 2267
intro 8347
mp 8322 8105 8348
intro 8349
mp 8325 8326 8350
intro 8351
mp 8311 8312 8352
= 8 353
imp 8354 89
all 8355
imp 8356 89
imp 8357 436
imp 220 8358
all 8359
imp 778 89
imp 8360 8361
imp 8362 89
imp 8363 89
imp 220 8364
imp 8365 89
imp 8366 89
all 8367
imp 8368 89
* 5 168
= 216 8370
imp 8371 89
all 8372
imp 8373 89
* 17 236
= 59 8375
imp 8376 89
all 8377
imp 8378 89
imp 8283 8379
imp 220 8380
all 8381
= 113 8370
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
imp 8382 8387
imp 8388 89
imp 8389 89
imp 8374 8390
imp 8391 89
spec 8367 7640 845
= 216 168
imp 8394 89
all 8395
imp 8396 89
spec 405 1 845
spec 404 6 8398
mp 220 8399 845
spec 393 5 845
mp 8397 8400 8401
mp 8374 845 8402
imp 8228 89
= 70 112
imp 8405 89
all 8406
imp 8407 89
= 70 148
imp 8409 89
all 8410
imp 8411 89
imp 8408 8412
spec 417 1 845
spec 416 5 8414
spec 8413 168 8415
imp 530 582
imp 220 8417
spec 8418 1 845
mp 220 8419 845
spec 419 17 5651
spec 209 168 3036
mp 8283 8422 845
mp 8404 8423 845
mp 454 8421 8424
mp 432 8420 8425
mp 436 8416 8426
mp 8379 845 8427
intro 8428
= 64 8370
spec 8377 5 845
= 5776 8375
subst 275 1 168 845 2624
* 1 236
= 455 8434
spec 66 168 845
spec 8435 5 8436
subst 8432 168 1 8433 8437
mp 8430 8431 8438
intro 8439
mp 8379 845 8440
intro 8441
mp 8404 8429 8442
intro 8443
dne 8444
intro 8445
intro 8446
gen 8447
mp 8382 845 8448
= 8 8370
imp 8450 89
all 8451
imp 8452 89
spec 1257 1 1258
spec 3203 7640 8454
mp 121 8455 845
spec 427 1 845
spec 426 6 8457
mp 8397 8458 8401
mp 8453 8456 8459
mp 8386 8449 8460
intro 8461
mp 8389 8403 8462
intro 8463
mp 8392 8393 8464
intro 8465
intro 8466
mp 121 845 845
intro 8468
intro 8469
mp 441 845 8470
intro 8471
dne 8472
mp 121 8467 8473
intro 8474
mp 439 845 845
intro 8476
intro 8477
mp 441 845 8478
intro 8479
dne 8480
mp 439 8475 8481
intro 8482
mp 442 845 845
intro 8484
intro 8485
mp 444 845 8486
intro 8487
dne 8488
mp 442 8483 8489
intro 8490
mp 444 845 1464
intro 8492
dne 8493
mp 220 8491 8494
intro 8495
mp 445 8496 845
mp 8369 845 8497
intro 8498
gen 8499
mp 447 845 8500
intro 8501
dne 8502
intro 8503
gen 8504
mp 8296 8353 8505
gen 8506
mp 450 8279 8507
intro 8508
+ 3763 1
= 8510 69
imp 8511 89
all 8512
imp 8513 89
= 25 3763
imp 8515 89
all 8516
imp 8517 89
= 113 4616
imp 8519 89
all 8520
imp 8521 89
+ 4616 1
= 8523 5
imp 8524 89
all 8525
imp 8526 89
imp 8527 121
imp 8522 8528
spec 3204 3760 3205
spec 8529 59 8530
= 5 3760
spec 3043 3760 3044
= 1 3763
refl 3760
law 8535
subst 8534 3760 5 3786 8536
mp 8532 8533 8537
mp 8518 8531 8538
= 8523 148
imp 8540 89
all 8541
imp 8542 89
imp 220 8543
imp 5459 8544
= 147 4627
imp 8546 89
all 8547
imp 8548 89
imp 108 8549
imp 3256 8550
all 8551
= 938 112
imp 8553 89
all 8554
imp 8555 89
* 249 17
+ 8557 1
= 8558 148
imp 8559 89
all 8560
imp 8561 89
imp 108 8562
imp 8556 8563
all 8564
all 8565
spec 157 5 845
spec 8566 5 8567
spec 8552 51 8568
spec 8545 1 8569
mp 1499 8570 1501
mp 220 8571 845
mp 8514 8539 8572
intro 8573
gen 8574
gen 8575
mp 428 8509 8576
intro 8577
+ 6390 1
= 8579 6388
imp 8580 89
all 8581
imp 8582 89
= 4494 18
imp 8584 89
all 8585
imp 8586 89
imp 8587 3201
all 8588
spec 166 5 845
spec 8589 1 8590
spec 164 51 8591
= 169 6388
imp 8593 89
all 8594
imp 8595 89
= 8579 168
imp 8597 89
all 8598
imp 8599 89
+ 4779 1
= 8601 236
imp 8602 89
all 8603
imp 8604 89
= 8601 5
imp 8606 89
all 8607
imp 8608 89
imp 1564 8609
imp 8605 8610
+ 3941 1
= 8612 17
imp 8613 89
all 8614
imp 8615 89
= 8612 5
imp 8617 89
all 8618
imp 8619 89
imp 108 8620
imp 8616 8621
all 8622
spec 125 6388 845
spec 8623 6 8624
spec 8611 6420 8625
= 6388 6
imp 6392 8609
spec 110 6388 845
spec 8628 6 8629
subst 8228 6 3928 6409 8230
subst 6392 3928 6 8631 6389
mp 8627 8630 8632
mp 8600 8626 8633
= 7 6388
imp 8635 89
all 8636
imp 8637 89
= 237 168
imp 8639 89
all 8640
imp 8641 89
imp 186 1564
imp 8642 8643
spec 1577 193 1578
spec 8644 6420 8645
mp 173 8646 845
= 193 6420
imp 6419 186
spec 110 193 845
spec 8649 6420 8650
subst 6423 6420 216 6422 6437
subst 6419 216 6420 8652 6439
mp 8648 8651 8653
mp 8638 8647 8654
mp 8596 8634 8655
mp 8583 8592 8656
intro 8657
gen 8658
gen 8659
mp 421 8578 8660
intro 8661
= 4273 515
imp 8663 89
all 8664
imp 8665 89
* 112 64
= 8667 69
spec 8664 64 845
* 127 4426
= 8670 1
* 281 5
* 4627 17
= 8673 5776
refl 8672
law 8675
subst 8674 281 17 845 8676
= 1 8673
spec 5136 1 5137
spec 4662 5 8679
subst 8678 8672 8667 8680 8676
subst 8671 8672 69 8677 8681
mp 8668 8669 8682
intro 8683
mp 8666 845 8684
intro 8685
gen 8686
mp 409 845 8687
intro 8688
dne 8689
intro 8690
gen 8691
gen 8692
gen 8693
mp 418 8662 8694
intro 8695
+ 5948 1
= 8697 69
imp 8698 89
all 8699
imp 8700 89
= 216 5948
imp 8702 89
all 8703
imp 8704 89
= 8697 5
imp 8706 89
all 8707
imp 8708 89
imp 8709 220
imp 8705 8710
spec 8334 5948 8335
spec 8711 59 8712
= 51 5948
= 51 1
imp 8715 220
spec 110 51 845
spec 8716 5948 8717
= 1 5948
refl 5948
law 8720
subst 8719 5948 51 5963 8721
mp 8714 8718 8722
mp 8705 8713 8723
= 8697 148
imp 8725 89
all 8726
imp 8727 89
imp 220 8728
imp 280 8729
= 3276 4627
imp 8731 89
all 8732
imp 8733 89
imp 108 8734
imp 526 8735
all 8736
spec 3291 5 3292
spec 8737 51 8738
spec 8730 1 8739
mp 398 8740 845
mp 220 8741 845
mp 8701 8724 8742
intro 8743
intro 8744
gen 8745
gen 8746
mp 406 8696 8747
intro 8748
imp 97 393
spec 175 0 845
spec 8750 1 8751
mp 97 8752 5415
gen 8753
mp 394 8749 8754
intro 8755
= 706 355
imp 8757 89
all 8758
imp 8759 89
+ 360 127
= 17 8761
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
imp 8760 8766
imp 8767 89
imp 8768 89
imp 352 8769
imp 8770 89
imp 8771 89
imp 235 8772
imp 8773 89
imp 8774 89
all 8775
imp 8776 89
imp 8777 89
all 8778
imp 8779 89
imp 8780 89
imp 398 8781
imp 8782 89
= 0 5
imp 8784 89
imp 7957 220
imp 97 8786
spec 210 0 845
spec 8787 5 8788
mp 1520 8789 1582
= 5 0
refl 0
law 8792
subst 191 0 5 845 8793
mp 8791 845 8794
intro 8795
mp 8785 8790 8796
mp 398 845 8797
= 281 818
imp 8799 89
all 8800
imp 8801 89
imp 8802 288
imp 8803 89
imp 8804 89
imp 280 8805
imp 8806 89
imp 276 8807
imp 274 8808
imp 258 8809
imp 1335 8810
all 8811
all 8812
all 8813
= 237 885
imp 8815 89
all 8816
imp 8817 89
+ 890 112
= 17 8819
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
imp 8818 8824
imp 8825 89
imp 8826 89
imp 8814 8827
imp 8828 89
imp 8829 89
imp 235 8830
imp 8831 89
imp 8832 89
all 8833
imp 8834 89
imp 8835 89
all 8836
imp 8837 89
subst 8838 1 5 845 845
mp 8780 8798 8839
intro 8840
mp 8783 845 8841
intro 8842
intro 8843
gen 8844
intro 8845
intro 8846
mp 384 845 8847
= 1 1
mp 192 845 7964
spec 381 1 8850
mp 327 8851 845
mp 8849 8852 2624
intro 8853
mp 327 845 845
intro 8855
intro 8856
mp 329 845 8857
intro 8858
dne 8859
mp 327 8854 8860
intro 8861
mp 329 845 1464
intro 8863
dne 8864
mp 220 8862 8865
intro 8866
mp 330 8867 845
intro 8868
intro 8869
mp 385 8848 8870
intro 8871
gen 8872
mp 389 8756 8873
intro 8874
spec 1577 1 1578
spec 5409 5 8876
spec 1990 1 1991
mp 108 8878 845
mp 187 8879 845
mp 186 8877 8880
mp 204 8881 845
mp 1555 1556 8882
intro 8883
dne 8884
intro 8885
intro 8886
gen 8887
gen 8888
mp 215 8875 8889
intro 8890
mp 192 7955 845
= 706 112
imp 8893 89
all 8894
imp 8895 89
spec 8894 1 845
+ 353 5
= 8898 1
= 1 133
refl 135
law 8901
subst 8900 135 17 845 8902
subst 3578 17 135 8903 3585
= 8898 128
+ 51 1264
+ 112 193
+ 127 6
= 1 8908
= 8908 1
+ 112 216
+ 127 3928
= 8912 1
+ 51 113
+ 51 1045
= 8915 216
spec 4166 1 4167
refl 8914
law 8918
subst 8916 113 1264 8917 8919
+ 127 216
+ 51 128
= 8921 8922
spec 4178 51 4179
spec 8923 1 8924
subst 8913 8914 8906 8920 8925
= 8908 128
refl 8907
law 8928
subst 8927 193 216 6439 8929
subst 8910 8911 8906 8926 8930
subst 8909 8907 8906 8931 8929
+ 4571 1
+ 3909 5
= 8934 1
+ 3909 1
= 8936 8922
spec 5823 112 5824
spec 8937 1 8938
subst 8935 8914 8906 8920 8939
= 8898 13
refl 237
law 8942
subst 8941 236 4571 4797 8943
subst 8899 8933 8906 8940 8944
subst 8899 8906 8907 8932 8945
subst 8905 193 5 7193 8946
subst 8899 135 17 8904 8947
mp 5404 8897 8948
intro 8949
mp 8896 845 8950
intro 8951
gen 8952
mp 196 8892 8953
intro 8954
dne 8955
mp 5407 845 8956
intro 8957
= 112 1
= 112 113
= 1 4783
refl 6395
law 8962
subst 8961 6395 17 6810 8963
subst 8960 0 1 7962 8964
subst 8959 25 5 845 8965
mp 37 845 8966
intro 8967
dne 8968
mp 5407 845 8969
intro 8970
mp 192 8958 8971
intro 8972
dne 8973
mp 5407 845 8974
intro 8975
gen 8976
mp 107 845 8977
intro 8978
dne 8979
intro 8980
intro 8981
gen 8982
gen 8983
mp 211 8891 8984
intro 8985
imp 186 89
= 8 168
imp 8988 89
all 8989
imp 8990 89
imp 8987 8991
all 8992
imp 206 8993
all 8994
imp 97 89
imp 8996 8300
all 8997
ind 206
mp 97 845 5415
intro 9000
dne 9001
intro 9002
gen 9003
mp 8998 8999 9004
= 25 236
imp 9006 89
all 9007
imp 9008 89
spec 175 1 845
spec 174 17 9010
imp 8361 530
spec 9012 1 845
= 706 6
imp 9014 89
all 9015
imp 9016 89
imp 778 9017
spec 175 17 845
spec 9018 1 9019
mp 121 9020 845
subst 1574 193 5 7193 9021
mp 5407 845 9022
intro 9023
mp 440 9013 9024
mp 432 9011 9025
subst 8357 193 5 7193 9026
mp 9009 845 9027
intro 9028
gen 9029
mp 196 8892 9030
intro 9031
dne 9032
mp 8991 845 9033
intro 9034
spec 97 6 845
subst 8283 0 1 7962 9036
mp 8991 845 9037
intro 9038
mp 192 9035 9039
intro 9040
dne 9041
intro 9042
gen 9043
intro 9044
gen 9045
mp 8995 9005 9046
mp 207 8986 9047
intro 9048
= 193 0
imp 9050 89
= 6 193
imp 9052 89
all 9053
imp 9054 89
imp 9051 9055
imp 198 9056
all 9057
= 0 0
imp 9059 89
= 0 193
imp 9061 89
all 9062
imp 9063 89
imp 9060 9064
ind 198
mp 9059 845 8793
intro 9067
dne 9068
intro 9069
mp 9065 9066 9070
= 193 193
spec 9053 1 845
refl 193
law 9074
mp 9072 9073 9075
intro 9076
intro 9077
intro 9078
gen 9079
mp 9058 9071 9080
mp 199 9049 9081
intro 9082
mp 186 8877 845
spec 110 1 845
spec 109 5 9085
subst 2021 5 1 845 2023
mp 275 9086 9087
mp 204 9084 9088
mp 1555 1556 9089
intro 9090
intro 9091
gen 9092
gen 9093
mp 190 9083 9094
intro 9095
nz 1
law 9097
+ 5 193
= 9099 6393
+ 1 6
= 9101 6425
= 6 0
imp 9102 9103
+ 1 168
= 9105 13
= 168 5
imp 9106 9107
all 9108
spec 46 193 845
spec 9109 0 9110
spec 9104 5 9111
+ 17 6
= 9113 1
= 1 6395
refl 6393
law 9116
subst 9115 6393 5 6399 9117
subst 6371 5 6393 9118 845
+ 17 3928
= 9120 1
+ 17 216
= 9122 6381
spec 4019 51 4020
spec 9123 1 9124
subst 9121 5263 6368 6379 9125
= 9113 25
refl 9099
law 9128
subst 9127 193 216 6439 9129
subst 9114 5262 6368 9126 9130
subst 9114 6368 7 6414 9131
subst 9114 7 6393 9119 9132
mp 9100 9112 9133
mp 9050 9098 9134
mp 89 845 9135
intro 9136
gen 9137
mp 179 845 9138
intro 9139
dne 9140
intro 9141
gen 9142
mp 182 9096 9143
intro 9144
spec 8640 1 845
+ 236 5
= 9147 193
= 1 135
refl 25
law 9150
subst 9149 25 5 845 9151
subst 2021 5 25 9152 2023
= 9147 1
+ 51 42
s 25
s 135
= 1 9157
= 9157 1
+ 42 51
+ 5 112
+ 9161 51
= 9162 1
+ 1 6372
spec 5264 17 5266
+ 1 6390
+ 5 4779
= 9167 8
refl 9166
law 9169
subst 9168 6390 6372 6805 9170
+ 9161 1
= 9172 4017
spec 22 17 3710
spec 9173 51 9174
subst 9163 9166 9164 9171 9175
subst 9163 9164 9155 9165 9176
s 42
= 1 9162
+ 42 0
s 9180
+ 9161 0
s 9182
= 9183 193
add0 42
law 9185
refl 9181
law 9187
subst 9184 9180 42 9186 9188
addS 42 0
law 9190
subst 9163 9181 9178 9189 9191
refl 9160
law 9193
subst 9179 9160 9178 9192 9194
= 9157 193
spec 1265 1 1266
refl 9156
law 9198
subst 9196 25 42 9197 9199
subst 9159 9178 9160 9195 9200
subst 9159 9160 9155 9177 9201
subst 9158 9156 9155 9202 9199
+ 4571 5
= 9204 1
+ 51 135
= 9206 216
refl 6381
law 9208
subst 9207 25 42 9197 9209
= 8933 8914
spec 5823 17 5824
spec 9211 1 9212
subst 9205 6381 9155 9210 9213
= 9147 13
refl 169
law 9216
subst 9215 168 6372 6820 9217
subst 9154 6380 9155 9214 9218
subst 9154 9155 9156 9203 9219
subst 9148 25 5 9153 9220
mp 170 9146 9221
intro 9222
mp 8642 845 9223
intro 9224
gen 9225
mp 107 845 9226
intro 9227
dne 9228
intro 9229
gen 9230
gen 9231
mp 176 9145 9232
intro 9233
spec 130 1 845
+ 113 5
= 9236 18
= 4494 113
= 1045 112
imp 9238 9239
= 854 8
= 853 5
imp 9241 9242
all 9243
spec 40 113 845
spec 9244 17 9245
spec 9240 5 9246
+ 1045 17
= 9248 1
+ 1 9161
+ 133 5
= 1 9251
= 9251 1
+ 17 127
+ 9254 5
= 9255 1
+ 5 1264
spec 32 112 4035
+ 17 1045
= 9259 25
refl 4017
law 9261
subst 9260 113 1264 8917 9262
+ 9254 1
+ 17 128
= 9264 9265
spec 3667 112 3668
spec 9266 1 9267
subst 9256 4017 9257 9263 9268
subst 9256 9257 9250 9258 9269
= 9251 13
spec 4166 5 4167
refl 159
law 9273
subst 9271 135 9161 9272 9274
subst 9253 9172 9250 9270 9275
subst 9252 159 9250 9276 9274
+ 1264 5
+ 5 127
+ 9279 17
= 9280 1
+ 1 135
+ 5 133
= 9283 8
refl 9282
law 9285
subst 9284 135 9161 9272 9286
+ 9279 1
= 9288 4187
spec 22 112 3710
spec 9289 5 9290
subst 9281 9282 9250 9287 9291
= 9248 42
refl 9236
law 9294
subst 9293 113 1264 8917 9295
subst 9249 9278 9250 9292 9296
subst 9249 9250 159 9277 9297
subst 9249 159 18 845 9298
mp 9237 9247 9299
mp 114 9235 9300
intro 9301
mp 132 845 9302
intro 9303
gen 9304
mp 162 845 9305
intro 9306
dne 9307
intro 9308
gen 9309
gen 9310
gen 9311
mp 167 9234 9312
intro 9313
* 249 112
+ 9315 1
= 9316 146
imp 9317 89
all 9318
imp 9319 89
* 238 127
+ 9321 1
= 9322 9315
imp 9323 89
all 9324
imp 9325 89
+ 4402 4273
+ 9315 9327
= 9328 146
spec 9324 9327 845
+ 4427 64
+ 9321 9331
= 9332 4920
= 1 3547
refl 626
law 9335
subst 9334 626 127 845 9336
subst 2446 127 626 9337 2448
* 3547 5
+ 4427 9339
+ 9321 9340
* 3547 1
= 9341 9342
= 1 1045
refl 113
law 9345
subst 9344 113 17 845 9346
subst 3578 17 113 9347 3585
= 9341 1
+ 4402 4542
+ 3591 9350
+ 64 9351
* 626 113
* 3547 1045
= 1 9354
= 9354 1
+ 5 249
* 9357 1264
+ 17 238
* 9359 9279
= 9360 1
+ 64 4402
+ 3591 4542
+ 9362 9363
+ 4426 4427
* 127 238
+ 3610 9366
+ 9365 9367
= 9368 1
+ 4402 9363
+ 64 9370
+ 4427 9367
+ 4426 9372
= 9373 4445
+ 4427 3637
+ 3610 5808
= 9375 9376
spec 6864 3591 6865
spec 9377 4542 9378
refl 9371
law 9380
subst 9374 9370 9351 9379 9381
+ 9365 1
+ 4426 5808
= 9383 9384
spec 4562 4402 4563
spec 9385 9363 9386
subst 9369 9371 9352 9382 9387
* 5 1264
* 249 1264
+ 9389 9390
* 17 9279
* 238 9279
+ 9392 9393
= 9394 1
+ 9362 9390
+ 9365 9393
= 9397 9383
= 9393 1
+ 3925 9315
+ 4246 9321
= 9401 1
+ 3591 9315
+ 3610 9321
= 9404 3637
spec 4253 112 4254
refl 9403
law 9407
subst 9405 9315 4542 9406 9408
+ 1 9321
= 9401 9410
refl 9400
law 9412
subst 9411 3925 3591 4255 9413
subst 9402 9403 9363 9409 9414
* 238 8
+ 4246 4252
= 9416 9417
* 332 8
* 332 5
+ 9420 7008
= 9419 9421
all 9422
spec 74 249 845
spec 9423 1 9424
spec 9418 112 9425
subst 9399 9400 9363 9415 9426
refl 9396
law 9428
subst 9398 9390 9363 9427 9429
+ 1 9393
= 9394 9431
= 9392 1
+ 59 4402
+ 69 4427
= 9435 6684
refl 9434
law 9437
subst 9436 59 64 5868 9438
spec 3777 1 3778
spec 72 112 9440
subst 9433 9434 9362 9439 9441
refl 9391
law 9443
subst 9432 9389 9362 9442 9444
subst 9395 9396 9364 9430 9445
* 9359 1
+ 70 4252
= 9447 9448
* 135 1
+ 281 59
= 9450 9451
all 9452
spec 80 5 845
spec 9453 249 9454
spec 9449 1264 9455
subst 9361 9391 9364 9446 9456
subst 9361 9364 9352 9388 9457
* 9357 113
* 9359 1045
= 9460 9447
refl 9459
law 9462
subst 9461 113 1264 8917 9463
* 1 1045
= 9354 9465
spec 3871 5 3872
refl 9353
law 9468
subst 9466 626 9357 9467 9469
subst 9356 9459 9358 9464 9470
subst 9356 9358 9352 9458 9471
subst 9355 9353 9352 9472 9469
+ 3591 4402
+ 64 9474
+ 4542 9475
+ 3610 4427
+ 4426 9477
+ 9366 9478
= 9479 1
+ 4542 9474
+ 64 9481
+ 9366 9477
+ 4426 9483
= 9484 4445
= 9483 1
+ 4542 4402
+ 3591 9487
+ 9366 4427
+ 3610 9489
= 9490 3637
+ 9366 1
+ 1 9366
= 9492 9493
spec 15 4542 845
spec 9494 4402 9495
refl 9488
law 9497
subst 9491 9487 9350 9496 9498
+ 9366 3637
+ 3610 9492
= 9500 9501
* 249 332
+ 9503 8
+ 9503 1
+ 5 9505
= 9504 9506
all 9507
spec 34 4542 845
spec 9508 3591 9509
spec 9502 4402 9510
subst 9486 9488 9351 9499 9511
refl 9482
law 9513
subst 9485 9481 9351 9512 9514
+ 9366 4445
+ 4426 9492
= 9516 9517
spec 9508 64 9509
spec 9518 9474 9519
subst 9480 9482 9352 9515 9520
* 626 1
+ 4402 9522
+ 4542 9523
+ 9366 9340
= 9525 9492
= 9340 1
+ 64 3591
+ 4402 9528
+ 4426 3610
+ 4427 9530
= 9531 1
+ 4402 3591
+ 64 9533
+ 4427 3610
+ 4426 9535
= 9536 4445
spec 6685 3591 6686
refl 9534
law 9539
subst 9537 9533 9474 9538 9540
+ 4427 4445
= 9542 9384
spec 6864 64 6865
spec 9543 3591 9544
subst 9532 9534 9475 9541 9545
= 9340 5808
= 9339 1
* 9357 1
* 9359 5
= 9550 1
+ 59 3925
+ 69 4246
= 9553 1
+ 64 3925
+ 4426 4246
= 9556 4445
refl 9555
law 9558
subst 9557 3925 3591 4255 9559
= 9553 4259
refl 9552
law 9562
subst 9561 59 64 5868 9563
subst 9554 9555 9528 9560 9564
spec 9449 1 9455
subst 9551 9552 9528 9565 9566
= 9339 64
refl 9522
law 9569
subst 9568 626 9357 9467 9570
subst 9548 9549 9528 9567 9571
refl 9523
law 9573
subst 9547 9522 9528 9572 9574
subst 9527 9529 9475 9546 9575
refl 9524
law 9577
subst 9526 9523 9475 9576 9578
+ 1 9340
= 9341 9580
+ 9315 9523
refl 9582
law 9583
subst 9581 9315 4542 9406 9584
subst 9349 9524 9476 9579 9585
subst 9349 9476 9352 9521 9586
subst 9349 9352 9353 9473 9587
subst 9343 113 17 9348 9588
subst 9333 626 127 9338 9589
mp 9329 9330 9590
intro 9591
mp 9326 845 9592
intro 9593
gen 9594
mp 116 845 9595
intro 9596
dne 9597
mp 9320 845 9598
intro 9599
gen 9600
mp 131 845 9601
intro 9602
dne 9603
intro 9604
intro 9605
gen 9606
gen 9607
gen 9608
gen 9609
mp 158 9314 9610
intro 9611
+ 249 112
+ 9613 1
= 9614 133
imp 9615 89
all 9616
imp 9617 89
+ 238 127
+ 9619 1
= 9620 9613
imp 9621 89
all 9622
imp 9623 89
+ 9613 8
= 9625 133
spec 9622 8 845
+ 9619 18
= 9628 1264
+ 3547 1
= 9628 9630
= 9628 1
+ 112 249
+ 5 9633
+ 1 9634
+ 626 113
+ 3547 1045
= 1 9637
= 9637 1
+ 9357 1264
+ 9359 9279
= 9641 1
+ 1 9633
+ 5 9643
spec 32 9633 4035
+ 249 1264
+ 5 9646
+ 238 9279
+ 17 9648
= 9649 25
= 9648 1
+ 1 9613
+ 5 9619
= 9653 8
spec 3871 112 3872
refl 9652
law 9656
subst 9654 9613 9633 9655 9657
+ 238 8
+ 5 950
= 9659 9660
+ 332 8
+ 5 965
= 9662 9663
all 9664
spec 34 249 845
spec 9665 1 9666
spec 9661 112 9667
subst 9651 9652 9643 9658 9668
refl 9647
law 9670
subst 9650 9646 9643 9669 9671
+ 9359 1
+ 17 950
= 9673 9674
spec 3667 249 3668
spec 9675 1264 9676
subst 9642 9647 9644 9672 9677
subst 9642 9644 9635 9645 9678
+ 9357 113
+ 9359 1045
= 9681 9673
refl 9680
law 9683
subst 9682 113 1264 8917 9684
+ 1 1045
= 9637 9686
refl 9636
law 9688
subst 9687 626 9357 9467 9689
subst 9639 9680 9640 9685 9690
subst 9639 9640 9635 9679 9691
subst 9638 9636 9635 9692 9689
+ 9633 13
+ 127 238
+ 9695 286
= 9696 1
+ 1 9357
+ 112 9698
+ 5 9359
+ 127 9700
= 9701 1
+ 112 9357
+ 1 9703
+ 127 9359
+ 5 9705
= 9706 8
+ 127 25
= 9708 9265
spec 4178 5 4179
spec 9709 249 9710
refl 9704
law 9712
subst 9707 9703 9634 9711 9713
spec 4188 9357 4189
subst 9702 9704 9635 9714 9715
+ 249 13
+ 112 9717
+ 238 286
+ 127 9719
= 9720 128
= 9719 1
+ 1 626
+ 5 3547
= 9724 8
refl 9723
law 9726
subst 9725 626 9357 9467 9727
spec 9661 5 9667
subst 9722 9723 9698 9728 9729
refl 9718
law 9731
subst 9721 9717 9698 9730 9732
+ 9695 1
+ 127 950
= 9734 9735
+ 626 1
= 9737 4175
all 9738
spec 23 112 845
spec 9739 249 9740
spec 9736 13 9741
subst 9697 9718 9699 9733 9742
subst 9697 9699 9635 9716 9743
+ 9633 8
+ 9695 18
= 9746 9734
refl 9745
law 9748
subst 9747 8 13 3977 9749
+ 1 18
= 9628 9751
refl 9625
law 9753
subst 9752 9613 9633 9655 9754
subst 9632 9745 9694 9750 9755
subst 9632 9694 9635 9744 9756
subst 9632 9635 9636 9693 9757
subst 9631 113 17 9348 9758
subst 9629 626 127 9338 9759
mp 9626 9627 9760
intro 9761
mp 9624 845 9762
intro 9763
gen 9764
mp 116 845 9765
intro 9766
dne 9767
mp 9618 845 9768
intro 9769
gen 9770
mp 131 845 9771
intro 9772
dne 9773
intro 9774
intro 9775
gen 9776
gen 9777
gen 9778
gen 9779
mp 145 9612 9780
intro 9781
= 4186 17
spec 8554 8 845
+ 249 18
= 9785 1
= 9785 13
= 1 853
subst 9788 1045 112 845 1052
refl 112
law 9790
subst 5606 112 1045 9789 9791
+ 1 9279
+ 853 5
= 1 9794
= 9794 1
+ 1261 5
= 9797 1
+ 5 2480
spec 32 127 4035
+ 17 626
= 9801 25
spec 3942 1 3943
refl 4187
law 9804
subst 9802 128 2480 9803 9805
+ 1261 1
+ 17 938
= 9807 9808
spec 3667 127 3668
spec 9809 1 9810
subst 9798 4187 9799 9806 9811
subst 9798 9799 9793 9800 9812
= 9794 13
spec 3942 5 3943
refl 4494
law 9816
subst 9814 1045 9279 9815 9817
subst 9796 9288 9793 9813 9818
subst 9795 4494 9793 9819 9817
+ 127 13
+ 249 286
= 9822 1
+ 5 853
= 9824 8
refl 9686
law 9826
subst 9825 1045 9279 9815 9827
all 9661
spec 34 127 845
spec 9829 1 9830
spec 4177 5 9831
subst 9823 9686 9793 9828 9832
= 9785 938
refl 4186
law 9835
subst 9834 8 13 3977 9836
subst 9786 9821 9793 9833 9837
subst 9786 9793 4494 9820 9838
subst 9787 1045 112 9792 9839
subst 9786 113 17 9348 9840
mp 9783 9784 9841
intro 9842
mp 8556 845 9843
intro 9844
gen 9845
mp 116 845 9846
intro 9847
dne 9848
mp 3201 845 9849
intro 9850
gen 9851
mp 116 845 9852
intro 9853
dne 9854
intro 9855
intro 9856
gen 9857
gen 9858
gen 9859
mp 126 9782 9860
intro 9861
= 6393 1
spec 106 0 845
= 6395 1
subst 9865 5 1 845 6399
mp 9863 9864 9866
intro 9867
intro 9868
gen 9869
gen 9870
mp 111 9862 9871
intro 9872
= 6420 193
spec 100 51 845
= 1 6
subst 9876 193 216 6439 9075
subst 6424 216 193 9877 6422
mp 9874 9875 9878
intro 9879
gen 9880
mp 103 9873 9881
intro 9882
spec 95 1 845
spec 3 1 845
mp 3 9884 9885
intro 9886
gen 9887
mp 98 9883 9888
intro 9889
= 6425 1
spec 90 0 845
mp 9891 9892 6429
intro 9893
gen 9894
mp 93 9890 9895
intro 9896
* 69 193
* 5 193
* 17 9899
= 9898 9900
imp 84 9901
all 9902
* 59 0
* 1 0
* 5 9905
= 9904 9906
ind 84
* 69 0
= 9909 1
* 5 0
* 17 0
= 9912 70
= 1 9911
mul0 1
law 9915
refl 9905
law 9917
subst 9914 9905 0 9916 9918
refl 9911
law 9920
subst 9913 0 9905 9919 9921
= 1 9912
mul0 5
law 9924
subst 9923 9911 0 9925 9921
subst 7956 9911 9906 9922 9926
mul0 59
law 9928
subst 9910 0 9906 9927 9929
mp 9907 9908 9930
* 515 6
= 9932 1
+ 82 69
* 515 5
+ 9935 515
= 9936 1
+ 83 69
+ 7115 515
= 9939 1
+ 59 5
* 17 9941
+ 69 17
* 112 9943
= 9944 281
* 17 6
= 1 9946
mulS 5 1
law 9948
refl 9899
law 9950
subst 9947 9899 9941 9949 9951
refl 9942
law 9953
subst 9945 9941 9899 9952 9954
= 1 9944
+ 69 1
* 112 9957
+ 7115 281
= 9958 9959
spec 4630 59 4631
spec 9960 5 9961
subst 9956 9942 9938 9962 9954
subst 9940 9942 9900 9955 9963
= 9936 6173
refl 9934
law 9966
subst 9965 82 83 845 9967
subst 9937 9938 9900 9964 9968
mulS 69 1
law 9970
subst 9933 9934 9900 9969 9971
intro 9972
gen 9973
mp 9903 9931 9974
gen 9975
gen 9976
mp 87 9897 9977
intro 9978
+ 112 17
* 9980 5
= 9981 1
* 1 18
* 5 9980
= 9984 1
+ 5776 64
+ 4402 4426
= 9987 1
+ 70 64
+ 148 4426
+ 148 1
= 9990 9991
spec 66 1 845
spec 65 5 9993
refl 9989
law 9995
subst 9992 64 59 9994 9996
+ 1 4426
= 9987 9998
spec 65 17 9993
refl 9986
law 10001
subst 9999 5776 70 10000 10002
subst 9988 9989 77 9997 10003
* 5 113
+ 4402 59
= 10005 10006
spec 73 17 3814
spec 10007 5 10008
subst 9985 9986 77 10004 10009
* 9980 1
* 1 9980
= 10011 10012
spec 66 18 845
spec 10013 1 10014
subst 9982 9983 77 10010 10015
gen 10016
gen 10017
gen 10018
mp 81 9979 10019
intro 10020
* 17 9099
* 17 193
+ 69 10023
= 10022 10024
imp 72 10025
all 10026
* 5 6425
+ 59 9911
= 10028 10029
ind 72
* 17 6393
= 10032 1
= 69 1
+ 59 0
+ 69 0
= 10036 9957
refl 10035
law 10038
subst 10037 0 9911 9926 10039
= 1 10036
add0 59
law 10042
subst 10041 10035 59 10043 10039
subst 10034 10035 10029 10040 10044
= 10032 70
refl 10028
law 10047
subst 10046 6425 1 6429 10048
subst 10033 59 10029 10045 10049
mp 10030 10031 10050
* 112 9113
= 10052 1
* 17 9
s 18
* 112 10055
= 10056 1
+ 68 17
* 112 18
+ 10059 112
= 10060 1
+ 71 17
+ 515 148
+ 10063 112
= 10064 1
+ 70 17
+ 69 10066
+ 148 112
+ 515 10068
+ 515 1
= 10069 10070
* 112 6
= 1 10072
mulS 17 1
law 10074
refl 10023
law 10076
subst 10073 10023 10066 10075 10077
refl 10067
law 10079
subst 10071 10066 10023 10078 10080
+ 10063 1
+ 515 9991
= 10082 10083
+ 4397 5
+ 10085 1
+ 4397 8
= 10086 10087
all 10088
spec 23 69 845
spec 10089 70 10090
spec 10084 17 10091
subst 10065 10067 10024 10081 10092
= 10060 1264
refl 10058
law 10095
subst 10094 68 71 845 10096
subst 10061 10062 10024 10093 10097
mulS 17 8
law 10099
subst 10057 10058 10024 10098 10100
= 10052 281
addS 5 1
law 10103
refl 10022
law 10105
subst 10102 9099 9 10104 10106
subst 10053 10054 10024 10101 10107
intro 10108
gen 10109
mp 10027 10051 10110
gen 10111
gen 10112
mp 75 10021 10113
intro 10114
= 9899 7982
imp 65 10116
all 10117
= 9905 48
ind 65
= 9911 1
* 0 5
= 1 10122
spec 49 1 845
refl 48
law 10125
subst 10123 48 0 10124 10126
subst 10121 0 48 10127 9916
mp 10119 10120 10128
= 9946 1
= 9943 1
+ 64 5
* 6 17
= 1 10133
spec 62 1 845
spec 61 5 10135
refl 7982
law 10137
subst 10134 7982 10132 10136 10138
= 9943 42
refl 9941
law 10141
subst 10140 59 64 845 10142
subst 10131 10132 7982 10139 10143
subst 10130 9941 7982 10144 9949
intro 10145
gen 10146
mp 10118 10129 10147
gen 10148
mp 67 10115 10149
intro 10150
* 6 193
+ 9899 193
= 10152 10153
imp 61 10154
all 10155
+ 9905 0
= 8106 10157
ind 61
= 8110 1
+ 9911 0
= 1 10161
add0 9905
law 10163
refl 10157
law 10165
subst 10162 10157 9905 10164 10166
subst 7956 9905 10157 10167 9919
subst 10160 0 10157 10168 8114
mp 10158 10159 10169
* 168 6
= 10171 1
+ 6649 168
= 10173 1
+ 60 6
+ 69 5
+ 10176 168
= 10177 1
+ 60 5
s 10179
+ 10176 17
s 10181
= 10182 1
+ 9941 1
s 10184
+ 9943 5
s 10186
= 10187 1
+ 9941 193
+ 9943 6
= 10190 9101
refl 10189
law 10192
subst 10191 9941 9899 9952 10193
= 1 10190
addS 9941 1
law 10196
subst 10195 10189 10185 10197 10193
subst 10188 10189 10153 10194 10198
= 10182 193
+ 10176 1
+ 9957 5
= 10201 10202
+ 609 1
+ 10070 5
= 10204 10205
all 10206
spec 29 59 845
spec 10207 1 10208
spec 10203 5 10209
refl 10180
law 10211
subst 10200 10179 10184 10210 10212
subst 10183 10185 10153 10199 10213
addS 60 5
law 10215
subst 10178 10180 10153 10214 10216
= 10173 9105
subst 10218 58 60 845 8237
subst 10174 10175 10153 10217 10219
mulS 6 1
law 10221
subst 10172 8235 10153 10220 10222
intro 10223
gen 10224
mp 10156 10170 10225
gen 10226
mp 63 10151 10227
intro 10228
* 51 193
= 10230 193
imp 56 10231
all 10232
* 51 0
= 10234 0
ind 56
mul0 51
law 10237
mp 10235 10236 10238
* 51 6
= 10240 1
+ 55 51
+ 221 51
= 10243 1
+ 55 0
s 10245
+ 221 0
s 10247
= 10248 1
s 55
= 222 193
refl 10250
law 10252
subst 10251 55 1 845 10253
= 10248 193
add0 55
law 10256
refl 10246
law 10258
subst 10255 10245 55 10257 10259
subst 10249 10250 193 10254 10260
addS 55 0
law 10262
subst 10244 10246 193 10261 10263
mulS 51 1
law 10265
subst 10241 10242 193 10264 10266
intro 10267
gen 10268
mp 10233 10239 10269
mp 57 10229 10270
intro 10271
= 3760 1
+ 9905 1
+ 9911 5
= 10275 1
= 10275 13
refl 10274
law 10278
subst 10277 9905 0 9916 10279
subst 10276 2 1 9885 10280
mulS 1 0
law 10282
subst 10273 10274 1 10281 10283
gen 10284
mp 54 10272 10285
intro 10286
* 0 193
= 10288 0
imp 49 10289
all 10290
* 0 0
= 10292 0
ind 49
mul0 0
law 10295
mp 10293 10294 10296
* 0 6
= 10298 1
+ 48 0
+ 10122 0
= 10301 1
add0 48
law 10303
subst 10302 48 0 845 10304
mulS 0 1
law 10306
subst 10299 10300 0 10305 10307
intro 10308
gen 10309
mp 10291 10297 10310
mp 50 10287 10311
intro 10312
= 113 25
imp 10314 2477
= 128 8
= 127 5
imp 10316 10317
all 10318
spec 40 17 845
spec 10319 5 10320
spec 10315 1 10321
= 135 1
= 9161 1
spec 14 5 6421
subst 10324 13 8 10325 845
subst 10323 42 8 10326 9197
mp 36 10322 10327
intro 10328
gen 10329
gen 10330
gen 10331
mp 47 10313 10332
intro 10333
+ 17 193
= 10335 9099
imp 10336 37
imp 38 10337
all 10338
= 6393 6425
imp 10340 104
ind 38
subst 9865 6425 1 6429 845
subst 1987 6393 1 10343 9118
intro 10344
mp 10341 10342 10345
= 9156 9
inj 25 8
law 10348
+ 112 6
= 10350 1
subst 10351 9099 9 10104 845
= 1 10350
addS 17 1
law 10354
refl 10335
law 10356
subst 10353 10335 9156 10355 10357
subst 9159 10335 9 10352 10358
mp 10347 10349 10359
mp 36 845 10360
intro 10361
intro 10362
gen 10363
mp 10339 10346 10364
gen 10365
gen 10366
mp 41 10334 10367
intro 10368
+ 112 18
= 10370 1
+ 9980 5
= 10372 1
+ 286 1
+ 17 112
+ 10375 1
= 10376 4472
spec 3667 17 3668
spec 10377 1 10378
= 10372 13
spec 1265 5 1266
refl 19
law 10382
subst 10380 18 286 10381 10383
subst 10373 10374 31 10379 10384
= 1 10372
+ 9980 1
= 10387 4471
spec 4496 5 4497
spec 10388 1 10389
subst 10386 19 20 10390 10383
subst 10371 19 31 10385 10391
gen 10392
gen 10393
gen 10394
mp 35 10369 10395
intro 10396
+ 17 13
+ 135 17
= 1 10399
spec 4496 1 4497
spec 3666 5 10401
refl 26
law 10403
subst 10400 26 10398 10402 10404
= 10370 113
refl 20
law 10407
subst 10406 8 13 3977 10408
subst 10371 10398 26 10405 10409
subst 10373 20 26 10410 10390
gen 10411
gen 10412
gen 10413
mp 30 10397 10414
intro 10415
+ 18 193
+ 17 9099
= 10417 10418
imp 21 10419
all 10420
+ 8 0
+ 5 6425
= 10422 10423
ind 21
+ 18 0
= 10426 1
= 18 25
= 1 6393
refl 6425
law 10430
subst 10429 6425 1 6429 10431
refl 8
law 10433
subst 10428 1 6425 10432 10434
add0 8
law 10436
subst 10427 8 10423 10435 10437
mp 10424 10425 10438
+ 9980 6
= 10440 1
s 19
s 10372
= 10443 1
s 20
s 10370
= 10446 1
+ 17 9
+ 112 10055
= 10449 113
= 1 9113
subst 10451 9099 9 10104 9129
refl 10448
law 10453
subst 10450 9 9099 10452 10454
= 1 10449
addS 17 8
law 10457
subst 10456 10448 10445 10458 10454
subst 10447 10448 10418 10455 10459
= 10443 193
refl 10442
law 10462
subst 10461 19 20 845 10463
subst 10444 10445 10418 10460 10464
addS 18 1
law 10466
subst 10441 10442 10418 10465 10467
intro 10468
gen 10469
mp 10421 10439 10470
gen 10471
gen 10472
mp 24 10416 10473
intro 10474
= 9099 6363
imp 14 10476
all 10477
= 6425 2
ind 14
+ 0 5
= 1 10481
refl 2
law 10483
subst 10482 2 1 9885 10484
subst 9863 1 2 10485 6429
mp 10479 10480 10486
= 10055 1
s 13
= 1 6366
spec 11 1 845
spec 10 5 10491
subst 10490 6363 10489 10492 6441
= 10055 193
refl 9
law 10495
subst 10494 8 13 845 10496
subst 10488 10489 6363 10493 10497
subst 9114 9 6363 10498 10104
intro 10499
gen 10500
mp 10478 10487 10501
gen 10502
mp 16 10475 10503
intro 10504
+ 6 193
s 9099
= 10506 10507
imp 10 10508
all 10509
+ 193 0
= 10511 6426
ind 10
+ 6 0
= 10514 1
subst 9052 1 6425 10432 9075
add0 193
law 10517
subst 10515 193 6426 10516 10518
mp 10512 10513 10519
+ 168 6
= 10521 1
s 7
s 6369
= 10524 1
s 9
s 10055
= 10527 193
refl 10526
law 10529
subst 10528 9 9099 10452 10530
= 10524 193
refl 10523
law 10533
subst 10532 7 9 845 10534
subst 10525 10526 10507 10531 10535
addS 6 1
law 10537
subst 10522 10523 10507 10536 10538
intro 10539
gen 10540
mp 10510 10520 10541
gen 10542
mp 12 10505 10543
intro 10544
+ 0 193
= 10546 193
imp 3 10547
all 10548
+ 0 0
= 10550 0
ind 3
add0 0
law 10553
mp 10551 10552 10554
+ 0 6
= 10556 1
s 2
s 10481
= 10559 193
refl 10558
law 10561
subst 10560 2 1 845 10562
addS 0 1
law 10564
subst 10557 10558 193 10563 10565
intro 10566
gen 10567
mp 10549 10555 10568
mp 4 10545 10569"
run_cmd ComplementMeta.Checked.install ``target ``certificate `ComplementReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ ComplementKernel.Derives .pa [] target :=
  (ComplementKernel.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : ComplementKernel.Env) : ComplementKernel.Holds ρ target :=
  ComplementKernel.accept_sound verified ρ
theorem paConsistent : ¬ ComplementKernel.Derives .pa [] .bot := ComplementKernel.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, ((((((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n5)) → False)) → False) → False)) → False) → (((n5 = n4) → False) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → (((((∀ n6 : Nat, (((n3 * n6) = n0) → False)) → False) → ((n5 = (n4 + n3)) → False)) → False) → False)) → False)))))))) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ n0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ n0) * n2))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False) → (((n0 = 0) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → (((n6 = n5) → False) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, (((n4 * n7) = n0) → False)) → False) → ((n6 = (n5 + n4)) → False)) → False) → False)) → False)))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n1 = n0) → False))))) → (((((n0 = 0) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → (((n6 = n5) → False) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n4) → False)) → False) → (((((∀ n7 : Nat, (((n4 * n7) = n0) → False)) → False) → ((n6 = (n5 + n4)) → False)) → False) → False)) → False)))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n1 = n0) → False)))) → (((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n5)) → False)) → False) → False)) → False) → (((n5 = n4) → False) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → (((((∀ n6 : Nat, (((n3 * n6) = n0) → False)) → False) → ((n5 = (n4 + n3)) → False)) → False) → False)) → False)))))))) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ n0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ n0) * n2))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) :=
  ComplementKernel.export_negative verified ComplementKernel.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, ((((((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) ∧ (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n5)))) → (((n5 = n4) → False) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) ∧ ((∃ n6 : Nat, ((n3 * n6) = n0)) ∧ (n5 = (n4 + n3))))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ n0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ n0) * n2))) + n0))))))))) → False) → (((n0 = 0) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → (((n6 = n5) → False) → ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n4)) ∧ ((∃ n7 : Nat, ((n4 * n7) = n0)) ∧ (n6 = (n5 + n4))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → ((n1 = n0) → False))))) → ((((n0 = 0) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → (((n6 = n5) → False) → ((∃ n7 : Nat, (((Nat.succ 0) + n7) = n4)) ∧ ((∃ n7 : Nat, ((n4 * n7) = n0)) ∧ (n6 = (n5 + n4))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → ((n1 = n0) → False)))) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) ∧ (∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n5)))) → (((n5 = n4) → False) → ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) ∧ ((∃ n6 : Nat, ((n3 * n6) = n0)) ∧ (n5 = (n4 + n3))))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ n0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ n0) * n2))) + n0))))))))))) → False)) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))))))))))))))) :=
  ComplementKernel.export_correct verified ComplementKernel.emptyEnv em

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
end ComplementReplay
