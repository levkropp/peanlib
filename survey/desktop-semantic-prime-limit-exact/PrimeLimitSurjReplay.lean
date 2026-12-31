-- Self-contained PrimeLimitSurjKernel certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace PrimeLimitSurjKernel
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

end PrimeLimitSurjKernel



namespace PrimeLimitSurjKernel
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

end PrimeLimitSurjKernel



namespace PrimeLimitSurjKernel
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

end PrimeLimitSurjKernel



namespace PrimeLimitSurjKernel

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

end PrimeLimitSurjKernel



namespace PrimeLimitSurjKernel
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

end PrimeLimitSurjKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace PrimeLimitSurjKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``PrimeLimitSurjKernel.Term.var
  | "z" => some ``PrimeLimitSurjKernel.Term.zero
  | "s" => some ``PrimeLimitSurjKernel.Term.succ
  | "+" => some ``PrimeLimitSurjKernel.Term.add
  | "*" => some ``PrimeLimitSurjKernel.Term.mul
  | "bot" => some ``PrimeLimitSurjKernel.Form.bot
  | "=" => some ``PrimeLimitSurjKernel.Form.eq
  | "in" => some ``PrimeLimitSurjKernel.Form.mem
  | "imp" => some ``PrimeLimitSurjKernel.Form.imp
  | "all" => some ``PrimeLimitSurjKernel.Form.allN
  | "allS" => some ``PrimeLimitSurjKernel.Form.allS
  | "refl" => some ``PrimeLimitSurjKernel.Law.refl
  | "inj" => some ``PrimeLimitSurjKernel.Law.injective
  | "nz" => some ``PrimeLimitSurjKernel.Law.nonzero
  | "add0" => some ``PrimeLimitSurjKernel.Law.addZero
  | "addS" => some ``PrimeLimitSurjKernel.Law.addSucc
  | "mul0" => some ``PrimeLimitSurjKernel.Law.mulZero
  | "mulS" => some ``PrimeLimitSurjKernel.Law.mulSucc
  | "?" => some ``PrimeLimitSurjKernel.Proof.hole
  | "hyp" => some ``PrimeLimitSurjKernel.Proof.hyp
  | "law" => some ``PrimeLimitSurjKernel.Proof.law
  | "intro" => some ``PrimeLimitSurjKernel.Proof.intro
  | "mp" => some ``PrimeLimitSurjKernel.Proof.app
  | "dne" => some ``PrimeLimitSurjKernel.Proof.dne
  | "gen" => some ``PrimeLimitSurjKernel.Proof.genN
  | "genS" => some ``PrimeLimitSurjKernel.Proof.genS
  | "spec" => some ``PrimeLimitSurjKernel.Proof.specN
  | "specS" => some ``PrimeLimitSurjKernel.Proof.specS
  | "subst" => some ``PrimeLimitSurjKernel.Proof.subst
  | "ind" => some ``PrimeLimitSurjKernel.Proof.ind
  | "comp" => some ``PrimeLimitSurjKernel.Proof.comp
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

end PrimeLimitSurjKernel.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace PrimeLimitSurjKernel.ReplayBlock
set_option genInjectivity false
set_option backward.match.sparseCases false

structure State where
  ctx : List Form
  cert : Proof

structure Block where
  rest : State
  passed : Bool

def start (d : Proof) : State := ⟨[],d⟩
def done (m : Theory) (p : Form) (s : State) : Bool := check m s.ctx p s.cert
def allowed (m : Theory) (p : Form) : Bool := p.scoped 0 0 && m.permits p

def take (m : Theory) (s : State) : Nat → Block
  | 0 => ⟨s,true⟩
  | k+1 => match s.cert with
    | .app q (.intro body) arg =>
      let next := take m ⟨q :: s.ctx,body⟩ k
      ⟨next.rest, m.permits q && check m s.ctx q arg && next.passed⟩
    | _ => ⟨s,true⟩

private theorem both {a b : Bool} (h : a) (g : b) : (a && b) = true :=
  h.symm ▸ g.symm ▸ (show (true && true) = true from rfl)

private theorem parts {a b : Bool} (e : (a && b) = true) : a ∧ b := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | contradiction

/-- Exact for every theory, context, proof, target and block length. -/
theorem exactness (m : Theory) (p : Form) (s : State) (k : Nat) :
    done m p s ↔ (take m s k).passed ∧ done m p (take m s k).rest := by
  induction k generalizing s with
  | zero => exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
  | succ k ih =>
    obtain ⟨Γ,d⟩ := s
    cases d <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
    case app q f arg =>
      cases f <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
      case intro body =>
        let next : State := ⟨q :: Γ,body⟩
        constructor
        · intro h
          have h₁ := parts (parts h).1
          have h₂ := (ih next).mp (parts h₁.2).2
          exact ⟨both (both h₁.1 (parts h).2) h₂.1,h₂.2⟩
        · intro h
          have hs := parts h.1
          obtain ⟨permitted,argOk⟩ := parts hs.1
          have bodyOk := (ih next).mpr ⟨hs.2,h.2⟩
          exact both (both permitted (both permitted bodyOk)) argOk

theorem link (m : Theory) (p : Form) (s : State) (k : Nat)
    (h : (take m s k).passed) (tail : done m p (take m s k).rest) : done m p s :=
  (exactness m p s k).mpr ⟨h,tail⟩

theorem finish (m : Theory) (p : Form) (d : Proof)
    (goal : allowed m p) (last : done m p (start d)) : accept m p d :=
  both goal last

end PrimeLimitSurjKernel.ReplayBlock


namespace PrimeLimitSurjReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : PrimeLimitSurjKernel.Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
s 12
+ 22 2
= 23 0
imp 24 8
all 25
imp 26 8
s 4
+ 28 2
v n3
* 22 30
s 31
= 29 32
imp 33 8
all 34
imp 35 8
v n4
* 2 32
+ 38 4
= 37 39
imp 40 8
all 41
imp 42 8
imp 43 8
imp 36 44
imp 45 8
s 1
+ 47 2
= 48 12
imp 49 8
all 50
imp 51 8
* 4 2
= 53 30
imp 54 8
all 55
imp 56 8
= 2 1
imp 58 8
= 2 12
imp 59 60
imp 57 61
all 62
imp 63 8
imp 52 64
imp 65 8
s 28
+ 67 2
s 22
* 69 30
s 70
= 68 71
imp 72 8
all 73
imp 74 8
* 2 71
+ 76 28
= 37 77
imp 78 8
all 79
imp 80 8
imp 81 8
imp 75 82
imp 83 8
imp 66 84
imp 66 8
= 29 71
imp 87 8
all 88
imp 89 8
+ 76 4
= 37 91
imp 92 8
all 93
imp 94 8
imp 95 8
imp 90 96
imp 97 8
imp 86 98
imp 99 8
imp 85 100
imp 101 8
imp 46 102
imp 27 103
all 104
all 105
imp 21 8
imp 106 107
imp 108 8
imp 109 8
imp 21 110
imp 111 8
imp 112 8
all 113
imp 114 8
imp 115 8
all 116
imp 117 8
= 23 1
imp 119 8
all 120
imp 121 8
imp 122 103
all 123
all 124
* 47 4
s 126
= 3 127
imp 128 8
all 129
imp 130 8
* 2 127
+ 132 0
= 12 133
imp 134 8
all 135
imp 136 8
imp 137 8
imp 131 138
imp 139 8
imp 140 8
imp 125 141
imp 142 8
imp 143 8
imp 21 144
imp 145 8
imp 146 8
all 147
imp 148 8
imp 149 8
all 150
imp 151 8
v n7
= 23 153
imp 154 8
all 155
imp 156 8
imp 157 103
all 158
all 159
s 37
+ 161 2
v n5
s 163
* 164 4
s 165
= 162 166
imp 167 8
all 168
imp 169 8
* 2 166
+ 171 37
= 12 172
imp 173 8
all 174
imp 175 8
imp 176 8
imp 170 177
imp 178 8
imp 179 8
imp 160 180
imp 181 8
imp 182 8
imp 21 183
imp 184 8
imp 185 8
all 186
imp 187 8
imp 188 8
all 189
imp 190 8
= 48 6
imp 192 8
all 193
imp 194 8
+ 13 1
= 12 196
imp 197 8
all 198
imp 199 8
imp 200 8
imp 195 201
imp 202 8
* 22 4
s 204
+ 205 2
= 206 71
imp 207 8
all 208
imp 209 8
+ 76 204
= 37 211
imp 212 8
all 213
imp 214 8
imp 215 8
imp 210 216
imp 217 8
imp 46 218
imp 157 219
all 220
all 221
s 30
+ 223 2
= 224 166
imp 225 8
all 226
imp 227 8
+ 171 30
= 12 229
imp 230 8
all 231
imp 232 8
imp 233 8
imp 228 234
imp 235 8
imp 236 8
imp 222 237
imp 238 8
imp 239 8
imp 203 240
imp 241 8
imp 242 8
all 243
imp 244 8
imp 245 8
all 246
imp 247 8
s 47
+ 12 249
= 29 250
imp 251 8
all 252
imp 253 8
= 23 163
imp 255 8
all 256
imp 257 8
imp 258 103
all 259
all 260
s 164
+ 262 2
* 223 4
s 264
= 263 265
imp 266 8
all 267
imp 268 8
* 2 265
+ 270 164
= 12 271
imp 272 8
all 273
imp 274 8
imp 275 8
imp 269 276
imp 277 8
imp 278 8
imp 261 279
imp 280 8
imp 281 8
imp 21 282
imp 283 8
imp 284 8
all 285
imp 286 8
imp 287 8
all 288
imp 289 8
imp 290 8
imp 254 291
imp 292 8
imp 293 8
all 294
imp 295 8
imp 248 296
imp 191 297
all 298
all 299
all 300
imp 301 8
imp 152 302
imp 303 8
imp 304 8
imp 118 305
imp 306 8"
noncomputable def certificate : PrimeLimitSurjKernel.Proof :=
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
+ 51 1
* 51 5
s 232
= 231 233
imp 234 89
all 235
imp 236 89
* 1 233
+ 238 0
= 17 239
imp 240 89
all 241
imp 242 89
imp 243 89
imp 237 244
imp 245 89
= 184 0
imp 247 89
all 248
imp 249 89
* 183 127
s 251
= 7 252
imp 253 89
all 254
imp 255 89
* 1 252
+ 257 5
= 142 258
imp 259 89
all 260
imp 261 89
imp 262 89
imp 256 263
imp 264 89
s 51
+ 266 1
= 267 17
imp 268 89
all 269
imp 270 89
= 59 127
imp 272 89
all 273
imp 274 89
= 1 51
imp 276 89
= 1 17
imp 277 278
imp 275 279
all 280
imp 281 89
imp 271 282
imp 283 89
s 6
+ 285 1
s 183
* 287 127
s 288
= 286 289
imp 290 89
all 291
imp 292 89
* 1 289
+ 294 6
= 142 295
imp 296 89
all 297
imp 298 89
imp 299 89
imp 293 300
imp 301 89
imp 284 302
imp 284 89
= 7 289
imp 305 89
all 306
imp 307 89
+ 294 5
= 142 309
imp 310 89
all 311
imp 312 89
imp 313 89
imp 308 314
imp 315 89
imp 304 316
imp 317 89
imp 303 318
imp 319 89
imp 265 320
imp 250 321
all 322
all 323
imp 246 89
imp 324 325
imp 326 89
imp 327 89
imp 246 328
imp 329 89
imp 330 89
all 331
imp 332 89
imp 333 89
all 334
imp 335 89
= 231 6
imp 337 89
all 338
imp 339 89
all 340
= 231 17
imp 342 89
all 343
imp 344 89
= 231 5
imp 346 89
all 347
imp 348 89
= 231 69
imp 350 89
all 351
imp 352 89
imp 349 353
imp 345 354
all 355
all 356
* 127 1
= 358 17
imp 359 89
all 360
imp 361 89
= 358 69
imp 363 89
all 364
imp 365 89
imp 362 366
all 367
all 368
all 369
imp 188 123
all 371
all 372
= 25 69
imp 374 89
all 375
imp 376 89
imp 349 377
all 378
all 379
= 8 127
imp 381 89
all 382
imp 383 89
= 59 17
imp 385 89
all 386
imp 387 89
imp 384 388
imp 349 389
all 390
imp 136 89
imp 391 392
imp 393 89
imp 394 89
imp 349 395
imp 396 89
imp 397 89
all 398
imp 399 89
all 400
all 401
s 127
= 7 403
imp 404 89
all 405
imp 406 89
* 403 1
+ 408 5
= 409 17
imp 410 89
all 411
imp 412 89
imp 413 89
imp 407 414
imp 415 89
imp 416 89
all 417
imp 418 89
all 419
all 420
* 252 1
+ 422 5
= 423 142
imp 424 89
all 425
imp 426 89
imp 427 89
imp 256 428
imp 429 89
imp 430 265
all 431
all 432
all 433
all 434
imp 265 89
all 436
imp 437 89
all 438
all 439
all 440
imp 349 212
all 442
* 5 5
* 5 444
s 445
= 58 446
imp 447 89
all 448
imp 449 89
imp 349 450
all 451
* 127 17
* 453 59
* 163 70
= 454 455
all 456
all 457
all 458
all 459
= 231 142
imp 461 89
all 462
imp 463 89
= 8 142
imp 465 89
all 466
imp 467 89
v n5
= 59 469
imp 470 89
all 471
imp 472 89
imp 468 473
imp 349 474
all 475
= 25 127
imp 477 89
all 478
imp 479 89
= 7 17
imp 481 89
all 482
imp 483 89
* 183 469
s 485
* 486 5
* 403 469
s 488
* 489 1
s 490
= 487 491
imp 492 89
all 493
imp 494 89
imp 495 89
all 496
imp 497 89
imp 484 498
imp 480 499
imp 476 500
imp 464 501
all 502
all 503
all 504
all 505
s 70
* 5 507
+ 508 1
* 17 509
s 510
s 69
* 512 507
= 511 513
all 514
all 515
all 516
imp 219 275
imp 349 518
all 519
= 7 127
imp 521 89
all 522
imp 523 89
* 6 142
s 525
* 526 1
* 403 142
s 528
* 529 17
s 530
= 527 531
imp 532 89
all 533
imp 534 89
imp 524 535
all 536
imp 537 89
all 538
imp 539 89
imp 520 540
imp 345 541
all 542
all 543
s 408
+ 453 5
* 545 546
+ 17 547
* 1 546
+ 549 17
* 550 403
+ 551 5
= 548 552
all 553
all 554
all 555
all 556
= 184 529
imp 558 89
all 559
imp 560 89
* 1 529
+ 562 17
= 469 563
imp 564 89
all 565
imp 566 89
imp 567 89
imp 561 568
imp 569 89
* 529 1
= 571 5
imp 572 89
all 573
imp 574 89
+ 469 5
= 576 563
imp 577 89
all 578
imp 579 89
imp 580 89
imp 561 581
imp 582 89
imp 575 583
imp 570 584
all 585
all 586
all 587
all 588
all 589
= 231 127
imp 591 89
all 592
imp 593 89
= 59 142
imp 595 89
all 596
imp 597 89
imp 384 598
imp 349 599
all 600
= 5 563
imp 602 89
all 603
imp 604 89
imp 605 89
imp 561 606
imp 607 89
= 184 469
imp 609 89
all 610
imp 611 89
v n6
* 183 613
s 614
= 7 615
imp 616 89
all 617
imp 618 89
v n7
* 1 615
+ 621 5
= 620 622
imp 623 89
all 624
imp 625 89
imp 626 89
imp 619 627
imp 628 89
= 127 622
imp 630 89
all 631
imp 632 89
imp 633 89
imp 619 634
imp 635 89
imp 629 636
imp 612 637
all 638
all 639
imp 640 89
imp 608 641
imp 642 89
imp 643 89
all 644
imp 645 89
imp 384 646
imp 601 647
imp 594 648
all 649
all 650
all 651
all 652
imp 265 468
all 654
all 655
all 656
all 657
imp 215 484
all 659
all 660
s 142
+ 662 1
s 469
= 663 664
imp 665 89
all 666
imp 667 89
* 662 5
+ 669 127
= 670 469
* 662 1
+ 672 17
= 673 469
imp 674 219
imp 671 675
imp 668 676
all 677
all 678
all 679
all 680
all 681
all 682
= 184 403
imp 684 89
all 685
imp 686 89
+ 408 17
= 688 142
imp 689 89
all 690
imp 691 89
imp 692 89
imp 687 693
imp 694 89
= 409 142
imp 696 89
all 697
imp 698 89
imp 699 89
imp 407 700
imp 701 89
imp 702 119
imp 695 703
all 704
all 705
all 706
all 707
imp 265 430
all 709
all 710
all 711
all 712
= 7 529
imp 714 89
all 715
imp 716 89
+ 562 5
= 469 718
imp 719 89
all 720
imp 721 89
imp 722 89
imp 717 723
imp 724 89
imp 725 119
imp 570 726
all 727
all 728
all 729
all 730
all 731
= 143 5
imp 733 89
all 734
imp 735 89
* 183 142
s 737
= 7 738
imp 739 89
all 740
imp 741 89
* 1 738
+ 743 5
= 127 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 742 749
imp 750 89
imp 629 751
imp 612 752
all 753
all 754
imp 755 89
all 756
imp 757 89
imp 736 758
imp 391 759
imp 349 760
all 761
all 762
all 763
all 764
+ 403 1
s 669
= 766 767
imp 768 89
all 769
imp 770 89
* 1 767
+ 772 127
= 17 773
imp 774 89
all 775
imp 776 89
imp 777 89
imp 771 778
imp 779 89
= 184 613
imp 781 89
all 782
imp 783 89
* 183 620
s 785
= 7 786
imp 787 89
all 788
imp 789 89
v n8
* 1 786
+ 792 5
= 791 793
imp 794 89
all 795
imp 796 89
imp 797 89
imp 790 798
imp 799 89
imp 800 265
imp 784 801
all 802
all 803
imp 804 89
imp 780 805
imp 806 89
imp 807 89
all 808
imp 809 89
imp 810 89
all 811
imp 812 89
all 813
all 814
all 815
all 816
* 183 791
s 818
= 7 819
imp 820 89
all 821
imp 822 89
v n9
* 1 819
+ 825 5
= 824 826
imp 827 89
all 828
imp 829 89
imp 830 89
imp 823 831
imp 832 89
imp 833 629
imp 612 834
all 835
all 836
= 184 127
imp 838 89
all 839
imp 840 89
= 469 744
imp 842 89
all 843
imp 844 89
imp 845 89
imp 742 846
imp 847 89
imp 848 629
imp 841 849
imp 837 850
all 851
all 852
all 853
all 854
all 855
all 856
all 857
imp 784 321
all 859
all 860
imp 780 89
imp 861 862
imp 863 89
imp 864 89
imp 246 865
imp 866 89
imp 867 89
all 868
imp 869 89
imp 870 89
all 871
imp 872 89
s 613
= 184 874
imp 875 89
all 876
imp 877 89
imp 878 321
all 879
all 880
s 662
* 882 5
s 883
= 766 884
imp 885 89
all 886
imp 887 89
* 1 884
+ 889 127
= 17 890
imp 891 89
all 892
imp 893 89
imp 894 89
imp 888 895
imp 896 89
imp 897 89
imp 881 898
imp 899 89
imp 900 89
imp 246 901
imp 902 89
imp 903 89
all 904
imp 905 89
imp 906 89
all 907
imp 908 89
imp 304 909
imp 873 910
all 911
all 912
= 267 5
imp 914 89
all 915
imp 916 89
= 1 5
imp 277 918
imp 388 919
all 920
imp 921 89
imp 917 922
imp 923 89
imp 924 89
imp 918 89
imp 926 89
imp 277 927
imp 928 89
imp 929 89
imp 388 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 925 935
imp 917 936
all 937
= 48 5
imp 939 89
all 940
imp 941 89
imp 942 206
all 943
= 70 5
imp 945 89
all 946
imp 947 89
= 5 0
imp 949 89
imp 207 950
imp 948 951
all 952
all 953
imp 207 123
imp 948 955
all 956
all 957
imp 484 89
imp 917 959
imp 960 89
imp 961 89
imp 388 962
imp 963 89
imp 964 89
all 965
imp 966 89
imp 925 967
imp 917 968
all 969
= 358 5
imp 971 89
all 972
imp 973 89
imp 948 974
imp 362 975
all 976
all 977
all 978
* 0 0
+ 980 1
= 981 0
imp 982 89
all 983
imp 984 89
* 51 51
= 231 986
imp 987 89
all 988
imp 989 89
imp 990 89
imp 985 991
imp 992 89
imp 201 89
imp 994 219
all 995
all 996
s 444
+ 998 1
* 6 6
= 999 1000
imp 1001 89
all 1002
imp 1003 89
all 1004
+ 444 1
= 1006 444
imp 1007 89
all 1008
imp 1009 89
imp 1004 89
imp 1010 1011
imp 1012 89
all 1013
= 1006 17
imp 1015 89
all 1016
imp 1017 89
= 184 1000
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
imp 1018 1023
imp 1024 89
= 1006 403
imp 1026 89
all 1027
imp 1028 89
s 403
+ 1030 1
= 1031 1000
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
imp 1029 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
imp 1025 1041
all 1042
all 1043
imp 1025 89
all 1045
imp 1046 89
all 1047
= 5 51
imp 1049 89
imp 202 925
imp 1050 1051
imp 948 1052
all 1053
all 1054
imp 201 925
imp 271 1056
imp 948 1057
all 1058
all 1059
= 663 127
imp 1061 89
all 1062
imp 1063 89
s 161
+ 1065 1
= 1066 163
imp 1067 89
all 1068
imp 1069 89
imp 123 1070
imp 345 1071
imp 1064 1072
all 1073
all 1074
all 1075
all 1076
= 7 444
imp 1078 89
all 1079
imp 1080 89
imp 917 1081
all 1082
imp 1025 484
imp 271 1084
all 1085
all 1086
all 1084
imp 917 1088
all 1089
* 17 17
+ 1091 1
= 1092 127
imp 1093 89
all 1094
imp 1095 89
= 1006 127
imp 1097 89
all 1098
imp 1099 89
= 766 1000
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
imp 1100 1105
imp 1106 89
imp 1107 123
imp 1096 1108
all 1109
all 1110
all 1111
all 1108
imp 388 89
imp 1113 1114
imp 917 1115
all 1116
imp 1117 89
imp 917 1118
imp 1119 89
imp 924 1120
imp 1120 924
imp 1122 89
imp 1121 1123
imp 1124 89
all 1125
imp 275 89
imp 219 1127
imp 917 1128
all 1129
imp 1130 284
imp 1022 1131
imp 271 1132
all 1133
all 1134
= 267 266
imp 1136 89
all 1137
imp 1138 89
= 59 266
imp 1140 89
all 1141
imp 1142 89
= 1 266
imp 277 1144
imp 1143 1145
all 1146
imp 1147 89
imp 1139 1148
imp 1149 89
imp 924 1114
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
imp 277 1155
all 1156
= 267 233
imp 1158 89
all 1159
imp 1160 89
+ 238 51
= 17 1162
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
imp 1161 1167
imp 1168 89
* 183 5
s 1170
+ 1171 1
= 1172 289
imp 1173 89
all 1174
imp 1175 89
+ 294 1170
= 142 1177
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
imp 1176 1182
imp 1183 89
imp 265 1184
imp 250 1185
all 1186
all 1187
= 766 233
imp 1189 89
all 1190
imp 1191 89
+ 238 127
= 17 1193
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
imp 1192 1198
imp 1199 89
imp 1200 89
imp 1188 1201
imp 1202 89
imp 1203 89
imp 1169 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 1212 276
all 1213
imp 878 1185
all 1215
all 1216
imp 1217 898
imp 1218 89
imp 1219 89
imp 1169 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
= 184 620
imp 1229 89
all 1230
imp 1231 89
imp 1232 1185
all 1233
all 1234
* 664 5
s 1236
= 766 1237
imp 1238 89
all 1239
imp 1240 89
* 1 1237
+ 1242 127
= 17 1243
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
imp 1241 1248
imp 1249 89
imp 1250 89
imp 1235 1251
imp 1252 89
imp 1253 89
imp 1169 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
* 183 1
= 5 1263
imp 1264 89
imp 1262 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1228 1270
all 1271
all 1272
imp 784 1185
all 1274
all 1275
imp 1276 862
imp 1277 89
imp 1278 89
imp 1169 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
imp 1287 349
all 1288
all 1289
imp 388 119
imp 948 1291
all 1292
all 1293
= 59 51
imp 1295 89
all 1296
imp 1297 89
imp 1298 276
all 1299
imp 1298 89
imp 924 1301
all 1302
= 8 0
imp 1304 89
all 1305
imp 1306 89
imp 1307 206
all 1308
= 358 18
imp 1310 89
all 1311
imp 1312 89
imp 1313 974
imp 362 1314
all 1315
all 1316
all 1317
imp 1169 89
imp 1188 1319
imp 1320 89
imp 1321 89
imp 1169 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
* 662 127
s 1331
+ 1332 1
= 1333 884
imp 1334 89
all 1335
imp 1336 89
+ 889 1331
= 17 1338
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
imp 1337 1343
imp 1344 89
imp 1345 89
imp 1217 1346
imp 1347 89
imp 1348 89
imp 1169 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1287 1357
all 1358
all 1359
imp 1287 89
all 1361
imp 1362 89
all 1363
imp 1287 948
imp 345 1365
all 1366
all 1367
imp 119 948
all 1369
all 1370
= 663 1237
imp 1372 89
all 1373
imp 1374 89
+ 1242 142
= 17 1376
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
imp 1375 1381
imp 1382 89
imp 1383 89
imp 1235 1384
imp 1385 89
imp 1386 89
imp 1169 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1262 119
imp 1395 1396
all 1397
all 1398
all 1399
+ 791 613
= 184 1401
imp 1402 89
all 1403
imp 1404 89
imp 1405 1185
all 1406
all 1407
+ 613 142
s 1409
* 1410 5
s 1411
= 766 1412
imp 1413 89
all 1414
imp 1415 89
* 1 1412
+ 1417 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1416 1423
imp 1424 89
imp 1425 89
imp 1408 1426
imp 1427 89
imp 1428 89
imp 1169 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1437 974
all 1438
all 1439
imp 1287 1440
all 1441
all 1442
= 184 791
imp 1444 89
all 1445
imp 1446 89
imp 1447 1185
all 1448
all 1449
* 874 5
s 1451
= 663 1452
imp 1453 89
all 1454
imp 1455 89
* 1 1452
+ 1457 142
= 17 1458
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
imp 1456 1463
imp 1464 89
imp 1465 89
imp 1450 1466
imp 1467 89
imp 1468 89
imp 1169 1469
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
imp 1262 948
imp 1477 1478
all 1479
all 1480
imp 123 1481
all 1482
all 1483
imp 1287 974
all 1485
imp 123 1486
imp 345 1487
all 1488
all 1489
+ 17 51
= 8 1491
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
imp 924 1496
imp 1497 89
imp 1498 89
imp 136 1499
imp 1500 89
imp 1501 89
all 1502
imp 1503 89
imp 1287 1504
all 1505
all 1506
= 1031 884
imp 1508 89
all 1509
imp 1510 89
+ 889 403
= 17 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
imp 1511 1517
imp 1518 89
imp 1519 89
imp 881 1520
imp 1521 89
imp 1522 89
imp 246 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 284 1531
imp 873 1532
all 1533
all 1534
imp 873 89
all 1536
imp 1537 89
all 1538
imp 324 1201
imp 1540 89
imp 1541 89
imp 246 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 1550 206
all 1551
imp 1232 321
all 1553
all 1554
imp 1555 1251
imp 1556 89
imp 1557 89
imp 246 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
= 267 127
imp 1567 89
all 1568
imp 1569 89
= 1 127
imp 277 1571
imp 598 1572
all 1573
imp 1574 89
imp 1570 1575
imp 1576 89
imp 1577 209
imp 1577 89
imp 1579 119
imp 1580 89
imp 1578 1581
imp 1582 89
imp 1583 89
imp 1566 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 909 1589
all 1590
all 1591
imp 1555 1384
imp 1593 89
imp 1594 89
imp 246 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1566 119
imp 1603 1604
all 1605
all 1606
all 1607
s 620
= 184 1609
imp 1610 89
all 1611
imp 1612 89
imp 1613 321
all 1614
all 1615
s 664
* 1617 5
s 1618
= 766 1619
imp 1620 89
all 1621
imp 1622 89
* 1 1619
+ 1624 127
= 17 1625
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
imp 1623 1630
imp 1631 89
imp 1632 89
imp 1616 1633
imp 1634 89
imp 1635 89
imp 246 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
= 1 6
imp 1577 1645
imp 1579 918
imp 1647 89
imp 1646 1648
imp 1649 89
imp 1644 1650
imp 1603 1651
all 1652
all 1653
all 1654
imp 612 321
all 1656
all 1657
* 403 5
s 1659
= 663 1660
imp 1661 89
all 1662
imp 1663 89
* 1 1660
+ 1665 142
= 17 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1664 1671
imp 1672 89
imp 1673 89
imp 1658 1674
imp 1675 89
imp 1676 89
imp 246 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
imp 468 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
imp 219 1691
imp 1603 1692
all 1693
all 1694
all 1695
imp 1644 123
imp 1603 1697
all 1698
all 1699
all 1700
imp 1447 321
all 1702
all 1703
imp 1704 1466
imp 1705 89
imp 1706 89
imp 246 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
+ 791 620
= 184 1716
imp 1717 89
all 1718
imp 1719 89
imp 1720 321
all 1721
all 1722
+ 613 469
s 1724
* 1725 5
s 1726
= 766 1727
imp 1728 89
all 1729
imp 1730 89
* 1 1727
+ 1732 127
= 17 1733
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
imp 1731 1738
imp 1739 89
imp 1740 89
imp 1723 1741
imp 1742 89
imp 1743 89
imp 246 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1752 123
imp 1715 1753
all 1754
all 1755
all 1756
all 1757
imp 1566 123
imp 1715 1759
all 1760
all 1761
imp 123 1762
all 1763
all 1764
s 266
+ 17 1766
= 7 1767
imp 1768 89
all 1769
imp 1770 89
+ 1617 1
= 1772 1660
imp 1773 89
all 1774
imp 1775 89
+ 1665 664
= 17 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
imp 1776 1782
imp 1783 89
imp 1784 89
imp 1658 1785
imp 1786 89
imp 1787 89
imp 246 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
imp 1771 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 1262 1802
imp 1603 1803
all 1804
all 1805
all 1806
= 184 51
imp 1808 89
all 1809
imp 1810 89
imp 1811 321
all 1812
all 1813
* 266 5
s 1815
= 231 1816
imp 1817 89
all 1818
imp 1819 89
* 1 1816
+ 1821 0
= 17 1822
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
imp 1820 1827
imp 1828 89
imp 1829 89
imp 1814 1830
imp 1831 89
imp 1832 89
imp 246 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1807 89
imp 1841 1842
imp 1843 89
hyp
mp 336 1845 1845
= 267 0
imp 1847 89
all 1848
imp 1849 89
imp 277 206
imp 102 1851
all 1852
imp 1853 89
imp 1850 1854
imp 1855 89
imp 1856 89
= 766 1816
imp 1858 89
all 1859
imp 1860 89
+ 1821 127
= 17 1862
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
imp 1861 1867
imp 1868 89
imp 1869 89
imp 1814 1870
imp 1871 89
imp 1872 89
imp 246 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
imp 1857 1881
imp 1550 1882
spec 912 0 1845
spec 1883 0 1884
mp 336 1885 1845
= 267 51
imp 1887 89
all 1888
imp 1889 89
spec 196 51 1845
= 2 51
imp 1892 89
all 1893
imp 1894 89
imp 112 917
imp 1850 1896
imp 123 917
imp 271 1898
all 1899
spec 140 266 1845
spec 1900 0 1901
spec 1897 51 1902
mp 1850 1845 1845
intro 1904
intro 1905
mp 1855 1845 1906
intro 1907
dne 1908
mp 1850 1903 1909
spec 112 51 1845
mp 1895 1910 1911
mp 1890 1891 1912
intro 1913
mp 1857 1886 1914
mp 1841 1845 1915
mp 1807 1916 1845
intro 1917
mp 1844 1846 1918
intro 1919
intro 1920
imp 736 1499
imp 1922 89
imp 1923 89
all 1924
= 766 1452
imp 1926 89
all 1927
imp 1928 89
+ 1457 127
= 17 1930
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
imp 1929 1935
imp 1936 89
imp 1937 89
imp 1450 1938
imp 1939 89
imp 1940 89
imp 1169 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
+ 469 1
= 1950 5
imp 1951 89
all 1952
imp 1953 89
imp 1954 1499
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1949 1959
spec 1506 17 1845
spec 1960 1 1961
mp 1262 1962 1845
+ 127 1766
= 7 1964
imp 1965 89
all 1966
imp 1967 89
s 874
+ 1969 1
= 1970 1660
imp 1971 89
all 1972
imp 1973 89
+ 1665 874
= 17 1975
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
imp 1974 1980
imp 1981 89
imp 1982 89
imp 1658 1983
imp 1984 89
imp 1985 89
imp 246 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
imp 1968 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
spec 1538 1 1845
+ 142 1766
= 7 2002
imp 2003 89
all 2004
imp 2005 89
s 1609
+ 2007 1
= 2008 1660
imp 2009 89
all 2010
imp 2011 89
+ 1665 1609
= 17 2013
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
imp 2012 2018
imp 2019 89
imp 2020 89
imp 1658 2021
imp 2022 89
imp 2023 89
imp 246 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
imp 2006 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
= 8 403
imp 2039 89
all 2040
imp 2041 89
imp 2042 2033
imp 2043 89
imp 2044 89
all 2045
= 663 6
imp 2047 89
all 2048
imp 2049 89
+ 882 1
= 2051 1619
imp 2052 89
all 2053
imp 2054 89
+ 1624 662
= 17 2056
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
imp 2055 2061
imp 2062 89
imp 2063 89
imp 1616 2064
imp 2065 89
imp 2066 89
imp 246 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
= 8 183
imp 2076 89
all 2077
imp 2078 89
= 8 662
imp 2080 89
all 2081
imp 2082 89
imp 2083 1686
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 2079 2088
imp 2075 2089
s 791
= 184 2091
imp 2092 89
all 2093
imp 2094 89
imp 2095 321
all 2096
all 2097
* 1969 5
s 2099
= 663 2100
imp 2101 89
all 2102
imp 2103 89
* 1 2100
+ 2105 142
= 17 2106
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
imp 2104 2111
imp 2112 89
imp 2113 89
imp 2098 2114
imp 2115 89
imp 2116 89
imp 246 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
= 8 664
imp 2126 89
all 2127
imp 2128 89
imp 2129 1686
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 219 2134
imp 2125 2135
all 2136
spec 1695 6 1845
spec 2137 208 2138
spec 2090 403 2139
= 1031 1619
imp 2141 89
all 2142
imp 2143 89
+ 1624 403
= 17 2145
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 2144 2150
imp 2151 89
imp 2152 89
imp 1616 2153
imp 2154 89
imp 2155 89
imp 246 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 1577 2164
imp 1566 2165
spec 1534 5 1845
spec 2166 1 2167
mp 873 2168 1845
mp 284 2169 1845
mp 1531 2140 2170
+ 664 1
= 2172 6
imp 2173 89
all 2174
imp 2175 89
imp 1954 2176
spec 190 127 1845
spec 2177 1 2178
= 184 824
imp 2180 89
all 2181
imp 2182 89
imp 2183 321
all 2184
all 2185
+ 874 1
* 1609 5
s 2188
= 2187 2189
imp 2190 89
all 2191
imp 2192 89
* 1 2189
+ 2194 613
= 17 2195
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
imp 2193 2200
imp 2201 89
imp 2202 89
imp 2186 2203
imp 2204 89
imp 2205 89
imp 246 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
v n10
= 184 2215
imp 2216 89
all 2217
imp 2218 89
imp 2219 321
all 2220
all 2221
+ 1609 1
* 2091 5
s 2224
= 2223 2225
imp 2226 89
all 2227
imp 2228 89
* 1 2225
+ 2230 620
= 17 2231
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
imp 2229 2236
imp 2237 89
imp 2238 89
imp 2222 2239
imp 2240 89
imp 2241 89
imp 246 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 1566 1954
imp 2250 2251
v n11
= 184 2253
imp 2254 89
all 2255
imp 2256 89
imp 2257 321
all 2258
all 2259
s 824
* 2261 5
s 2262
= 663 2263
imp 2264 89
all 2265
imp 2266 89
* 1 2263
+ 2268 142
= 17 2269
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
imp 2267 2274
imp 2275 89
imp 2276 89
imp 2260 2277
imp 2278 89
imp 2279 89
imp 246 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 1704 1938
imp 2289 89
imp 2290 89
imp 246 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2299 123
imp 2288 2300
all 2301
= 1950 17
imp 2303 89
all 2304
imp 2305 89
+ 613 1
= 2307 5
imp 2308 89
all 2309
imp 2310 89
v n12
= 184 2312
imp 2313 89
all 2314
imp 2315 89
imp 2316 321
all 2317
all 2318
s 2215
* 2320 5
s 2321
= 663 2322
imp 2323 89
all 2324
imp 2325 89
* 1 2322
+ 2327 142
= 17 2328
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
imp 2326 2333
imp 2334 89
imp 2335 89
imp 2319 2336
imp 2337 89
imp 2338 89
imp 246 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2347 1759
all 2348
all 2349
imp 2311 2350
spec 1764 142 1845
spec 2351 5 2352
mp 2306 2353 1845
spec 2302 127 2354
spec 2252 1 2355
mp 2214 2356 1845
mp 873 2357 1845
mp 736 2179 2358
mp 2050 2171 2359
+ 469 1766
= 7 2361
imp 2362 89
all 2363
imp 2364 89
s 2091
+ 2366 1
= 2367 1660
imp 2368 89
all 2369
imp 2370 89
+ 1665 2091
= 17 2372
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
imp 2371 2377
imp 2378 89
imp 2379 89
imp 1658 2380
imp 2381 89
imp 2382 89
imp 246 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
imp 2365 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
spec 2395 1 1845
+ 127 266
s 2399
+ 142 266
s 2401
= 2402 1
+ 51 127
+ 51 2404
+ 51 2405
= 1 2002
= 2002 1
+ 51 51
+ 51 2409
+ 127 2410
+ 142 2410
= 2412 1
+ 127 2409
+ 51 2414
+ 142 2409
+ 51 2416
= 2417 231
= 2416 1
+ 127 51
+ 51 2420
+ 142 51
+ 51 2422
= 2423 231
+ 1 142
= 143 2425
spec 15 127 1845
spec 2426 51 2427
refl 2421
law 2429
subst 2424 2420 2404 2428 2430
+ 142 231
+ 51 143
= 2432 2433
+ 469 8
+ 5 1950
= 2435 2436
all 2437
spec 34 127 1845
spec 2438 51 2439
spec 2434 51 2440
subst 2419 2421 2405 2431 2441
refl 2415
law 2443
subst 2418 2414 2405 2442 2444
spec 2434 2409 2440
subst 2413 2415 2406 2445 2446
= 2002 143
= 1766 1
+ 2409 51
+ 2409 1
+ 51 231
= 2451 2452
+ 51 5
+ 2454 1
+ 51 8
= 2455 2456
all 2457
spec 23 51 1845
spec 2458 51 2459
spec 2453 51 2460
s 2409
= 1 2450
= 2450 1
+ 2409 0
s 2465
= 2466 208
add0 2409
law 2468
refl 2466
law 2470
subst 2467 2465 2409 2469 2471
addS 2409 0
law 2473
subst 2464 2466 2462 2472 2474
refl 2450
law 2476
subst 2463 2450 2462 2475 2477
= 1766 208
= 1 2409
= 2409 1
+ 51 0
s 2482
= 2483 208
add0 51
law 2485
refl 2483
law 2487
subst 2484 2482 51 2486 2488
addS 51 0
law 2490
subst 2481 2483 266 2489 2491
refl 2409
law 2493
subst 2480 2409 266 2492 2494
refl 1766
law 2496
subst 2479 266 2409 2495 2497
subst 2449 2462 2450 2478 2498
subst 2449 2450 2410 2461 2499
refl 1964
law 2501
subst 2448 1766 2410 2500 2502
subst 2408 2411 2406 2447 2503
subst 2407 1964 2406 2504 2502
+ 2405 51
+ 51 142
+ 51 2507
+ 2508 51
= 2509 1
+ 2404 51
+ 51 2511
+ 2507 51
+ 51 2513
= 2514 231
= 2513 1
+ 2507 1
= 2517 2433
spec 2458 127 2459
spec 2518 51 2519
subst 2516 2421 2405 2431 2520
refl 2512
law 2522
subst 2515 2511 2405 2521 2523
+ 2508 1
+ 51 2517
= 2525 2526
spec 2458 2404 2459
spec 2527 51 2528
subst 2510 2512 2406 2524 2529
s 2405
= 1 2509
+ 2405 0
s 2533
+ 2508 0
s 2535
= 2536 208
add0 2405
law 2538
refl 2534
law 2540
subst 2537 2533 2405 2539 2541
addS 2405 0
law 2543
subst 2510 2534 2531 2542 2544
refl 2506
law 2546
subst 2532 2506 2531 2545 2547
= 2402 208
= 2401 1
= 2401 143
refl 2399
law 2552
subst 2551 266 2409 2495 2553
subst 2550 2414 2405 2442 2554
refl 2400
law 2556
subst 2549 2399 2405 2555 2557
subst 2403 2531 2506 2548 2558
subst 2403 2506 2406 2530 2559
subst 2403 2406 1964 2505 2560
+ 2402 1
= 2562 2402
imp 2563 89
all 2564
imp 2565 89
= 7 2402
imp 2567 89
all 2568
imp 2569 89
+ 469 266
s 2571
= 184 2572
imp 2573 89
all 2574
imp 2575 89
+ 2572 1
= 2577 5
imp 2578 89
all 2579
imp 2580 89
imp 2581 201
imp 2576 2582
= 766 17
imp 2584 89
all 2585
imp 2586 89
= 766 5
imp 2588 89
all 2589
imp 2590 89
imp 123 2591
imp 2587 2592
all 2593
spec 140 208 1845
spec 2594 2400 2595
spec 2583 2400 2596
= 8 2401
imp 2598 89
all 2599
imp 2600 89
spec 190 1 1845
spec 189 2399 2602
= 766 2401
imp 2604 89
all 2605
imp 2606 89
= 25 662
imp 2608 89
all 2609
imp 2610 89
= 663 5
imp 2612 89
all 2613
imp 2614 89
imp 2615 123
imp 2611 2616
spec 140 1 1845
spec 139 183 2618
spec 2617 2399 2619
mp 2042 2620 1845
s 2420
s 2422
= 2623 1
= 1 2401
subst 2625 2399 2405 2555 2553
s 2404
= 1 2513
+ 2404 0
s 2629
+ 2507 0
s 2631
= 2632 208
add0 2404
law 2634
refl 2630
law 2636
subst 2633 2629 2404 2635 2637
addS 2404 0
law 2639
subst 2516 2630 2627 2638 2640
refl 2511
law 2642
subst 2628 2511 2627 2641 2643
= 2623 208
refl 2622
law 2646
subst 2645 2420 2404 2428 2647
subst 2624 2627 2511 2644 2648
subst 2624 2511 2405 2521 2649
subst 2624 2405 2399 2626 2650
= 128 2422
imp 2652 89
all 2653
imp 2654 89
imp 736 2050
spec 190 17 1845
spec 2656 2420 2657
mp 2655 2658 1845
subst 2615 2622 2399 2651 2659
mp 2607 2621 2660
mp 2601 2603 2661
mp 2570 2597 2662
spec 107 2400 1845
mp 2566 2663 2664
subst 201 2400 1964 2561 2665
mp 2006 1845 2666
mp 2032 2667 1845
intro 2668
mp 2035 2398 2669
intro 2670
intro 2671
mp 2032 1845 1845
intro 2673
intro 2674
mp 2043 1845 2675
intro 2676
dne 2677
mp 2032 2672 2678
intro 2679
mp 2042 1845 1845
intro 2681
intro 2682
mp 2043 1845 2683
intro 2684
dne 2685
mp 2042 2680 2686
intro 2687
mp 2044 2688 1845
mp 2397 1845 2689
intro 2690
gen 2691
mp 2046 2360 2692
intro 2693
dne 2694
mp 2038 1845 2695
intro 2696
gen 2697
mp 1537 2001 2698
intro 2699
dne 2700
intro 2701
mp 1495 1845 1845
intro 2703
intro 2704
mp 1497 1845 2705
intro 2706
dne 2707
mp 1495 2702 2708
intro 2709
mp 924 1845 1845
intro 2711
intro 2712
mp 1497 1845 2713
intro 2714
dne 2715
mp 924 2710 2716
intro 2717
mp 1498 1845 1845
intro 2719
intro 2720
mp 1922 1845 2721
intro 2722
dne 2723
mp 1498 2718 2724
intro 2725
mp 736 1845 1845
intro 2727
intro 2728
mp 1922 1845 2729
intro 2730
dne 2731
mp 736 2726 2732
intro 2733
mp 1923 2734 1845
mp 2000 1845 2735
intro 2736
gen 2737
mp 1925 1963 2738
intro 2739
dne 2740
intro 2741
intro 2742
gen 2743
gen 2744
gen 2745
mp 1807 1921 2746
intro 2747
+ 824 469
= 184 2749
imp 2750 89
all 2751
imp 2752 89
imp 2753 321
all 2754
all 2755
+ 620 127
s 2757
* 2758 5
s 2759
= 663 2760
imp 2761 89
all 2762
imp 2763 89
* 1 2760
+ 2765 142
= 17 2766
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
imp 2764 2771
imp 2772 89
imp 2773 89
imp 2756 2774
imp 2775 89
imp 2776 89
imp 246 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
= 2172 2189
imp 2786 89
all 2787
imp 2788 89
+ 2194 469
= 17 2790
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
imp 2789 2795
imp 2796 89
imp 2797 89
imp 2186 2798
imp 2799 89
imp 2800 89
imp 246 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
= 2187 2225
imp 2810 89
all 2811
imp 2812 89
+ 2230 613
= 17 2814
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
imp 2813 2819
imp 2820 89
imp 2821 89
imp 2222 2822
imp 2823 89
imp 2824 89
imp 246 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
+ 2215 613
= 184 2834
imp 2835 89
all 2836
imp 2837 89
imp 2838 321
all 2839
all 2840
+ 791 142
s 2842
* 2843 5
s 2844
= 766 2845
imp 2846 89
all 2847
imp 2848 89
* 1 2845
+ 2850 127
= 17 2851
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 2849 2856
imp 2857 89
imp 2858 89
imp 2841 2859
imp 2860 89
imp 2861 89
imp 246 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2870 736
imp 2833 2871
+ 2253 620
= 184 2873
imp 2874 89
all 2875
imp 2876 89
imp 2877 321
all 2878
all 2879
s 2749
* 2881 5
s 2882
= 766 2883
imp 2884 89
all 2885
imp 2886 89
* 1 2883
+ 2888 127
= 17 2889
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
imp 2887 2894
imp 2895 89
imp 2896 89
imp 2880 2897
imp 2898 89
imp 2899 89
imp 246 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 2908 123
imp 2288 2909
all 2910
+ 2312 620
= 184 2912
imp 2913 89
all 2914
imp 2915 89
imp 2916 321
all 2917
all 2918
+ 2215 469
s 2920
* 2921 5
s 2922
= 766 2923
imp 2924 89
all 2925
imp 2926 89
* 1 2923
+ 2928 127
= 17 2929
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
imp 2927 2934
imp 2935 89
imp 2936 89
imp 2919 2937
imp 2938 89
imp 2939 89
imp 246 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 123
imp 2347 2949
all 2950
all 2951
spec 1757 142 1845
spec 2952 1 2953
spec 2911 17 2954
spec 2872 5 2955
mp 2809 2956 1845
= 2172 1660
imp 2958 89
all 2959
imp 2960 89
+ 1665 469
= 17 2962
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
imp 2961 2967
imp 2968 89
imp 2969 89
imp 1658 2970
imp 2971 89
imp 2972 89
imp 246 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
= 1 576
refl 143
law 2983
subst 2982 143 127 1845 2984
subst 2981 127 143 2985 1845
mp 2785 2957 2986
mp 132 1845 2987
intro 2988
gen 2989
mp 146 1845 2990
intro 2991
dne 2992
intro 2993
intro 2994
gen 2995
gen 2996
intro 2997
gen 2998
gen 2999
mp 1765 2748 3000
intro 3001
+ 791 1609
= 184 3003
imp 3004 89
all 3005
imp 3006 89
imp 3007 321
all 3008
all 3009
+ 613 664
s 3011
* 3012 5
s 3013
= 766 3014
imp 3015 89
all 3016
imp 3017 89
* 1 3014
+ 3019 127
= 17 3020
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
imp 3018 3025
imp 3026 89
imp 3027 89
imp 3010 3028
imp 3029 89
imp 3030 89
imp 246 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 123
imp 1715 3040
all 3041
all 3042
imp 1756 3043
all 3044
+ 620 0
= 184 3046
imp 3047 89
all 3048
imp 3049 89
imp 3050 321
all 3051
all 3052
+ 469 0
s 3054
* 3055 5
s 3056
= 766 3057
imp 3058 89
all 3059
imp 3060 89
* 1 3057
+ 3062 127
= 17 3063
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
imp 3061 3068
imp 3069 89
imp 3070 89
imp 3053 3071
imp 3072 89
imp 3073 89
imp 246 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 123
imp 1603 3083
all 3084
all 3085
ind 1756
= 17 1
imp 3088 136
spec 125 5 1845
spec 3089 1 3090
= 2172 1452
imp 3092 89
all 3093
imp 3094 89
+ 1457 469
= 17 3096
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
imp 3095 3101
imp 3102 89
imp 3103 89
imp 1704 3104
imp 3105 89
imp 3106 89
imp 246 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 2299 3088
imp 3115 3116
= 663 2189
imp 3118 89
all 3119
imp 3120 89
+ 2194 142
= 17 3122
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
imp 3121 3127
imp 3128 89
imp 3129 89
imp 2186 3130
imp 3131 89
imp 3132 89
imp 246 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
= 766 2189
imp 3142 89
all 3143
imp 3144 89
+ 2194 127
= 17 3146
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
imp 3145 3151
imp 3152 89
imp 3153 89
imp 2186 3154
imp 3155 89
imp 3156 89
imp 246 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3165 119
imp 3141 3166
all 3167
spec 1607 17 1845
spec 3168 5 3169
spec 3117 1 3170
mp 1603 3171 1845
+ 17 0
add0 17
law 3174
subst 1685 3173 17 3175 1845
mp 1566 3172 3176
mp 119 3091 3177
intro 3178
intro 3179
gen 3180
gen 3181
mp 3086 3087 3182
+ 824 791
= 184 3184
imp 3185 89
all 3186
imp 3187 89
imp 3188 321
all 3189
all 3190
+ 620 613
s 3192
* 3193 5
s 3194
= 766 3195
imp 3196 89
all 3197
imp 3198 89
* 1 3195
+ 3200 127
= 17 3201
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
imp 3199 3206
imp 3207 89
imp 3208 89
imp 3191 3209
imp 3210 89
imp 3211 89
imp 246 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
all 3221
+ 127 17
spec 1538 3223 1845
= 143 17
imp 3225 89
all 3226
imp 3227 89
imp 123 736
imp 3228 3229
imp 123 1954
imp 2306 3231
all 3232
spec 140 17 1845
spec 3233 1 3234
spec 3230 5 3235
+ 2215 824
= 184 3237
imp 3238 89
all 3239
imp 3240 89
imp 3241 321
all 3242
all 3243
s 1716
* 3245 5
s 3246
= 766 3247
imp 3248 89
all 3249
imp 3250 89
* 1 3247
+ 3252 127
= 17 3253
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
imp 3251 3258
imp 3259 89
imp 3260 89
imp 3244 3261
imp 3262 89
imp 3263 89
imp 246 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3272 736
imp 2833 3273
+ 2253 2215
= 184 3275
imp 3276 89
all 3277
imp 3278 89
imp 3279 321
all 3280
all 3281
s 3184
* 3283 5
s 3284
= 766 3285
imp 3286 89
all 3287
imp 3288 89
* 1 3285
+ 3290 127
= 17 3291
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
imp 3289 3296
imp 3297 89
imp 3298 89
imp 3282 3299
imp 3300 89
imp 3301 89
imp 246 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 123
imp 2288 3311
all 3312
spec 3313 17 1845
spec 3274 1 3314
mp 2809 3315 1845
mp 3220 3316 1845
mp 136 3236 3317
= 184 3283
imp 3319 89
all 3320
imp 3321 89
imp 3322 321
all 3323
all 3324
s 3193
* 3326 5
s 3327
= 663 3328
imp 3329 89
all 3330
imp 3331 89
* 1 3328
+ 3333 142
= 17 3334
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
imp 3332 3339
imp 3340 89
imp 3341 89
imp 3325 3342
imp 3343 89
imp 3344 89
imp 246 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
= 663 3247
imp 3354 89
all 3355
imp 3356 89
+ 3252 142
= 17 3358
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
imp 3357 3363
imp 3364 89
imp 3365 89
imp 3244 3366
imp 3367 89
imp 3368 89
imp 246 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
s 3237
= 184 3378
imp 3379 89
all 3380
imp 3381 89
imp 3382 321
all 3383
all 3384
s 3245
* 3386 5
s 3387
= 766 3388
imp 3389 89
all 3390
imp 3391 89
* 1 3388
+ 3393 127
= 17 3394
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
imp 3392 3399
imp 3400 89
imp 3401 89
imp 3385 3402
imp 3403 89
imp 3404 89
imp 246 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 3413 123
imp 3377 3414
= 663 3285
imp 3416 89
all 3417
imp 3418 89
+ 3290 142
= 17 3420
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
imp 3419 3425
imp 3426 89
imp 3427 89
imp 3282 3428
imp 3429 89
imp 3430 89
imp 246 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
s 3275
= 184 3440
imp 3441 89
all 3442
imp 3443 89
imp 3444 321
all 3445
all 3446
s 3283
* 3448 5
s 3449
= 766 3450
imp 3451 89
all 3452
imp 3453 89
* 1 3450
+ 3455 127
= 17 3456
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
imp 3454 3461
imp 3462 89
imp 3463 89
imp 3447 3464
imp 3465 89
imp 3466 89
imp 246 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 123
imp 3439 3476
all 3477
+ 142 127
spec 1700 3479 1845
spec 3478 1 3480
spec 3415 5 3481
mp 3220 3482 1845
+ 142 403
s 3479
+ 469 662
= 3486 1
+ 127 142
+ 51 3488
+ 469 142
s 3490
= 1 3491
= 3491 1
+ 3488 51
+ 142 469
+ 3495 51
= 3496 1
+ 127 2507
spec 2434 142 2440
+ 127 2422
+ 469 51
+ 142 3501
= 3502 143
+ 1 469
= 1950 3504
spec 15 142 1845
spec 3505 51 3506
refl 3500
law 3508
subst 3503 2422 2507 3507 3509
+ 3495 1
+ 142 1950
= 3511 3512
+ 576 1
= 3514 2435
all 3515
spec 23 127 1845
spec 3516 142 3517
spec 3513 51 3518
subst 3497 3500 3498 3510 3519
subst 3497 3498 3489 3499 3520
s 3488
= 1 3496
+ 3488 0
s 3524
+ 3495 0
s 3526
= 3527 208
add0 3488
law 3529
refl 3525
law 3531
subst 3528 3524 3488 3530 3532
addS 3488 0
law 3534
subst 3497 3525 3522 3533 3535
refl 3494
law 3537
subst 3523 3494 3522 3536 3538
= 3491 208
spec 3505 127 3506
refl 3485
law 3542
subst 3540 3479 3488 3541 3543
subst 3493 3522 3494 3539 3544
subst 3493 3494 3489 3521 3545
subst 3492 3485 3489 3546 3543
+ 142 2404
+ 469 2507
= 3549 1
+ 51 3479
+ 51 3490
= 3552 231
refl 3551
law 3554
subst 3553 3479 3488 3541 3555
+ 469 231
+ 51 1950
= 3557 3558
+ 613 8
+ 5 2307
= 3560 3561
all 3562
spec 34 142 1845
spec 3563 51 3564
spec 3559 127 3565
subst 3550 3551 3489 3556 3566
= 3486 1950
= 662 1
= 1 2422
= 2422 1
+ 127 0
s 3572
+ 142 0
s 3574
= 3575 208
add0 127
law 3577
refl 3573
law 3579
subst 3576 3572 127 3578 3580
addS 127 0
law 3582
subst 3571 3573 403 3581 3583
refl 2420
law 3585
subst 3570 2420 403 3584 3586
subst 3569 2420 2404 2428 3587
refl 3484
law 3589
subst 3568 403 2404 3588 3590
subst 3487 3548 3489 3567 3591
subst 3487 3489 3485 3547 3592
subst 2981 3484 3485 3593 1845
mp 3353 3483 3594
mp 219 3318 3595
mp 132 1845 3596
intro 3597
gen 3598
mp 3222 3224 3599
intro 3600
dne 3601
intro 3602
intro 3603
gen 3604
gen 3605
intro 3606
gen 3607
mp 3045 3183 3608
gen 3609
mp 1758 3002 3610
intro 3611
= 766 2100
imp 3613 89
all 3614
imp 3615 89
+ 2105 127
= 17 3617
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
imp 3616 3622
imp 3623 89
imp 3624 89
imp 2098 3625
imp 3626 89
imp 3627 89
imp 246 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
= 267 142
imp 3637 89
all 3638
imp 3639 89
= 1 142
imp 277 3641
imp 473 3642
all 3643
imp 3644 89
imp 3640 3645
imp 3646 89
= 1 183
imp 3647 3648
imp 3647 89
imp 3650 278
imp 3651 89
imp 3649 3652
imp 3653 89
imp 3636 3654
imp 3115 3655
= 184 2261
imp 3657 89
all 3658
imp 3659 89
imp 3660 321
all 3661
all 3662
* 2007 5
s 3664
= 766 3665
imp 3666 89
all 3667
imp 3668 89
* 1 3665
+ 3670 127
= 17 3671
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
imp 3669 3676
imp 3677 89
imp 3678 89
imp 3663 3679
imp 3680 89
imp 3681 89
imp 246 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
= 267 469
imp 3691 89
all 3692
imp 3693 89
= 59 613
imp 3695 89
all 3696
imp 3697 89
= 1 469
imp 277 3699
imp 3698 3700
all 3701
imp 3702 89
imp 3694 3703
imp 3704 89
imp 3705 1645
imp 3705 89
imp 3707 918
imp 3708 89
imp 3706 3709
imp 3710 89
imp 3690 3711
imp 3141 3712
all 3713
spec 1654 17 1845
spec 3714 5 3715
spec 3656 1 3716
mp 1603 3717 1845
mp 1644 3718 1845
mp 1647 1845 1845
intro 3720
intro 3721
mp 1649 3719 3722
intro 3723
dne 3724
mp 1579 3725 1845
refl 1
law 3727
subst 918 1 5 3726 3728
mp 119 3091 3729
mp 123 1845 3730
intro 3731
= 25 183
imp 3733 89
all 3734
imp 3735 89
= 128 403
imp 3737 89
all 3738
imp 3739 89
imp 2591 136
imp 3740 3741
all 3230
spec 140 5 1845
spec 3743 6 3744
spec 3742 1 3745
spec 117 5 1845
mp 3736 3746 3747
= 6 1
= 183 1
imp 3750 2591
spec 125 6 1845
spec 3751 1 3752
mp 1646 1845 1845
intro 3754
intro 3755
mp 1649 3719 3756
intro 3757
dne 3758
mp 1577 3759 1845
subst 918 1 6 3760 3728
mp 3749 3753 3761
mp 201 3748 3762
mp 123 1845 3763
intro 3764
mp 1579 3732 3765
intro 3766
dne 3767
intro 3768
intro 3769
gen 3770
gen 3771
gen 3772
mp 1701 3612 3773
intro 3774
= 663 1619
imp 3776 89
all 3777
imp 3778 89
+ 1624 142
= 17 3780
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
imp 3779 3785
imp 3786 89
imp 3787 89
imp 1616 3788
imp 3789 89
imp 3790 89
imp 246 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 219 2088
imp 3799 3800
all 3801
all 3802
imp 1695 3803
all 3804
= 663 233
imp 3806 89
all 3807
imp 3808 89
+ 238 142
= 17 3810
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
imp 3809 3815
imp 3816 89
imp 3817 89
imp 324 3818
imp 3819 89
imp 3820 89
imp 246 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 1307 1686
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 219 3834
imp 3829 3835
all 3836
all 3837
ind 1695
= 2 0
imp 3840 89
all 3841
imp 3842 89
imp 1550 89
imp 3843 3844
imp 3845 89
spec 3832 0 1845
spec 107 0 1845
mp 3843 1845 3848
spec 229 1 1845
spec 228 0 3850
spec 1551 5 1845
mp 3829 3852 1845
subst 123 5 0 3853 1845
mp 1307 3851 3854
spec 112 1 1845
mp 112 3855 3856
subst 918 1 0 3857 3728
subst 1550 0 1 3858 1845
mp 1550 3849 3859
intro 3860
mp 3846 3847 3861
intro 3862
intro 3863
intro 3864
gen 3865
gen 3866
mp 3838 3839 3867
imp 2299 89
all 3869
spec 1538 17 1845
imp 2981 89
imp 2129 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
= 17 208
imp 3647 3878
imp 3650 3088
imp 3880 89
imp 3879 3881
= 2172 2100
imp 3883 89
all 3884
imp 3885 89
+ 2105 469
= 17 3887
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
imp 3886 3892
imp 3893 89
imp 3894 89
imp 2098 3895
imp 3896 89
imp 3897 89
imp 246 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
= 663 2225
imp 3907 89
all 3908
imp 3909 89
+ 2230 142
= 17 3911
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
imp 3910 3916
imp 3917 89
imp 3918 89
imp 2222 3919
imp 3920 89
imp 3921 89
imp 246 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
= 184 2320
imp 3931 89
all 3932
imp 3933 89
imp 3934 321
all 3935
all 3936
* 2366 5
s 3938
= 766 3939
imp 3940 89
all 3941
imp 3942 89
* 1 3939
+ 3944 127
= 17 3945
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
imp 3943 3950
imp 3951 89
imp 3952 89
imp 3937 3953
imp 3954 89
imp 3955 89
imp 246 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
= 267 613
imp 3965 89
all 3966
imp 3967 89
= 59 620
imp 3969 89
all 3970
imp 3971 89
= 1 613
imp 277 3973
imp 3972 3974
all 3975
imp 3976 89
imp 3968 3977
imp 3978 89
imp 3979 1645
imp 3979 89
imp 3981 918
imp 3982 89
imp 3980 3983
imp 3984 89
imp 3964 3985
imp 3930 3986
all 3987
spec 1654 127 1845
spec 3988 1 3989
spec 3713 17 3990
mp 2299 3991 1845
mp 3906 3992 1845
mp 3880 1845 1845
intro 3994
intro 3995
mp 3882 3993 3996
intro 3997
dne 3998
mp 3650 3999 1845
subst 136 17 1 4000 1845
mp 123 1845 4001
intro 4002
dne 4003
mp 3877 1845 4004
intro 4005
= 663 662
imp 4007 89
all 4008
imp 4009 89
imp 2125 89
imp 4010 4011
imp 4012 89
spec 3875 403 1845
spec 107 403 1845
mp 4010 1845 4015
= 127 1
= 25 6
imp 4018 89
all 4019
imp 4020 89
imp 384 3088
imp 136 4022
spec 229 5 1845
spec 4023 208 4024
mp 3879 1845 1845
intro 4026
intro 4027
mp 3882 3993 4028
intro 4029
dne 4030
mp 3647 4031 1845
subst 136 17 208 4032 1845
mp 4021 4025 4033
imp 392 524
spec 660 5 1845
spec 4035 1 4036
mp 215 4037 1845
mp 484 4034 4038
refl 5
law 4040
subst 278 5 208 4039 4041
subst 4017 208 5 4042 4032
subst 3690 17 5 4043 1845
mp 2125 4016 4044
intro 4045
mp 4013 4014 4046
intro 4047
mp 3877 1845 4048
intro 4049
mp 3650 4006 4050
intro 4051
dne 4052
mp 3877 1845 4053
intro 4054
= 8 469
imp 4056 89
all 4057
imp 4058 89
imp 4059 3872
imp 4060 89
imp 4061 89
all 4062
= 8 613
imp 4064 89
all 4065
imp 4066 89
imp 4067 1686
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 219 4072
imp 3141 4073
= 8 620
imp 4075 89
all 4076
imp 4077 89
imp 4078 1686
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 219 4083
imp 3930 4084
all 4085
spec 4086 1 1845
spec 4074 5 4087
mp 2299 4088 1845
mp 123 4089 1845
= 8 874
imp 4091 89
all 4092
imp 4093 89
= 2187 1660
imp 4095 89
all 4096
imp 4097 89
+ 1665 613
= 17 4099
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
imp 4098 4104
imp 4105 89
imp 4106 89
imp 1658 4107
imp 4108 89
imp 4109 89
imp 246 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
imp 4094 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
spec 4122 1 1845
= 1950 664
imp 4126 89
all 4127
imp 4128 89
= 25 613
imp 4130 89
all 4131
imp 4132 89
imp 2311 123
imp 4133 4134
spec 139 142 2618
spec 4135 662 4136
mp 4059 4137 1845
spec 117 142 1845
mp 4129 4138 4139
mp 2129 1845 4140
mp 2981 4141 1845
intro 4142
mp 3874 4125 4143
intro 4144
intro 4145
mp 2981 1845 1845
intro 4147
intro 4148
mp 4060 1845 4149
intro 4150
dne 4151
mp 2981 4146 4152
intro 4153
mp 4059 1845 1845
intro 4155
intro 4156
mp 4060 1845 4157
intro 4158
dne 4159
mp 4059 4154 4160
intro 4161
mp 4061 4162 1845
mp 4124 1845 4163
intro 4164
gen 4165
mp 4063 4090 4166
intro 4167
dne 4168
mp 3877 1845 4169
intro 4170
mp 215 4055 4171
intro 4172
dne 4173
mp 3877 1845 4174
intro 4175
gen 4176
mp 3870 3871 4177
intro 4178
dne 4179
intro 4180
intro 4181
gen 4182
gen 4183
intro 4184
gen 4185
mp 3805 3868 4186
mp 1696 3775 4187
intro 4188
imp 3636 119
imp 2125 4190
= 663 3665
imp 4192 89
all 4193
imp 4194 89
+ 3670 142
= 17 4196
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
imp 4195 4201
imp 4202 89
imp 4203 89
imp 3663 4204
imp 4205 89
imp 4206 89
imp 246 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 3690 119
imp 4215 4216
all 4217
spec 1607 183 1845
spec 4218 1 4219
spec 4191 6 4220
mp 1644 4221 1845
= 1031 2100
imp 4223 89
all 4224
imp 4225 89
+ 2105 403
= 17 4227
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
imp 4226 4232
imp 4233 89
imp 4234 89
imp 2098 4235
imp 4236 89
imp 4237 89
imp 246 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 3647 4246
imp 2299 4247
spec 1534 17 1845
spec 4248 5 4249
mp 1603 4250 1845
mp 1577 4251 1845
mp 2075 4222 4252
intro 4253
mp 1646 1845 4254
spec 4191 5 4220
mp 1644 4256 1845
imp 3650 3636
imp 2299 4258
spec 912 17 1845
spec 4259 5 4260
mp 1603 4261 1845
mp 1579 4262 1845
mp 3799 4257 4263
intro 4264
mp 1647 4255 4265
intro 4266
intro 4267
intro 4268
gen 4269
gen 4270
gen 4271
mp 1655 4189 4272
intro 4273
imp 1644 119
imp 3799 4275
all 4276
all 4277
imp 1607 4278
all 4279
imp 1550 119
imp 3829 4281
all 4282
all 4283
ind 1607
spec 1551 1 1845
mp 1550 4286 1845
subst 918 1 0 4287 3728
subst 3088 0 1 4288 3853
intro 4289
intro 4290
gen 4291
gen 4292
mp 4284 4285 4293
imp 3882 89
imp 4295 89
imp 2299 4296
imp 4297 89
imp 4298 89
all 4299
imp 3705 209
imp 3707 119
imp 4302 89
imp 4301 4303
imp 4304 89
imp 4305 89
imp 3165 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 3636 4311
spec 1591 17 1845
spec 4312 5 4313
mp 3799 4314 1845
imp 3705 3878
imp 3707 3088
imp 4317 89
imp 4316 4318
imp 4319 89
imp 4320 89
imp 3165 4321
imp 4322 89
imp 4323 89
all 4324
= 766 2225
imp 4326 89
all 4327
imp 4328 89
+ 2230 127
= 17 4330
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
imp 4329 4335
imp 4336 89
imp 4337 89
imp 2222 4338
imp 4339 89
imp 4340 89
imp 246 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
imp 3979 209
imp 3981 119
imp 4351 89
imp 4350 4352
imp 4353 89
imp 4354 89
imp 4349 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
imp 3690 4360
spec 1591 127 1845
spec 4361 5 4362
mp 2125 4363 1845
= 127 17
= 142 1
mp 4317 1845 1845
intro 4367
intro 4368
mp 4319 1845 4369
intro 4370
dne 4371
mp 3707 4372 1845
refl 17
law 4374
subst 1571 17 1 4373 4375
= 2172 2225
imp 4377 89
all 4378
imp 4379 89
+ 2230 469
= 17 4381
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
imp 4380 4386
imp 4387 89
imp 4388 89
imp 2222 4389
imp 4390 89
imp 4391 89
imp 246 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 4349 3088
imp 4400 4401
= 766 2263
imp 4403 89
all 4404
imp 4405 89
+ 2268 127
= 17 4407
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
imp 4406 4412
imp 4413 89
imp 4414 89
imp 2260 4415
imp 4416 89
imp 4417 89
imp 246 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
imp 4426 119
imp 2288 4427
all 4428
spec 4429 5 1845
spec 4402 1 4430
mp 3141 4431 1845
mp 3165 4432 1845
subst 3088 1 17 4376 4433
= 127 6
imp 3705 4435
= 127 5
imp 3707 4437
imp 4438 89
imp 4436 4439
mp 4438 1845 1845
intro 4441
intro 4442
mp 4440 1845 4443
intro 4444
dne 4445
mp 3707 4446 1845
subst 4366 5 17 4434 4447
mp 4365 1845 4448
intro 4449
mp 4316 1845 1845
intro 4451
intro 4452
mp 4319 1845 4453
intro 4454
dne 4455
mp 3705 4456 1845
subst 1571 17 208 4457 4375
= 183 208
refl 6
law 4460
subst 4459 5 1 4433 4461
subst 3750 208 17 4458 4462
mp 4436 1845 1845
intro 4464
intro 4465
mp 4440 1845 4466
intro 4467
dne 4468
mp 3705 4469 1845
subst 4366 6 17 4463 4470
mp 4365 1845 4471
intro 4472
mp 3707 4450 4473
intro 4474
dne 4475
intro 4476
mp 4320 1845 1845
intro 4478
intro 4479
mp 4322 1845 4480
intro 4481
dne 4482
mp 4320 4477 4483
intro 4484
mp 3165 1845 1845
intro 4486
intro 4487
mp 4322 1845 4488
intro 4489
dne 4490
mp 3165 4485 4491
intro 4492
mp 4323 4493 1845
mp 4365 1845 4494
intro 4495
gen 4496
mp 4325 4364 4497
intro 4498
dne 4499
intro 4500
mp 4295 1845 1845
intro 4502
intro 4503
mp 4297 1845 4504
intro 4505
dne 4506
mp 4295 4501 4507
intro 4508
mp 2299 1845 1845
intro 4510
intro 4511
mp 4297 1845 4512
intro 4513
dne 4514
mp 2299 4509 4515
intro 4516
mp 4298 4517 1845
mp 37 1845 4518
intro 4519
gen 4520
mp 4300 4315 4521
intro 4522
dne 4523
intro 4524
intro 4525
gen 4526
gen 4527
intro 4528
gen 4529
mp 4280 4294 4530
mp 1608 4274 4531
intro 4532
imp 4300 89
= 127 208
imp 3705 4535
imp 3707 4017
imp 4537 89
imp 4536 4538
imp 4539 89
imp 4540 89
imp 3165 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
* 664 17
s 4547
= 7 4548
imp 4549 89
all 4550
imp 4551 89
* 1 4548
+ 4553 5
= 127 4554
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
imp 4552 4559
imp 4560 89
imp 4561 89
all 4562
= 469 258
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
imp 256 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
all 4573
spec 440 5 1845
spec 4574 1 4575
spec 438 127 4576
= 142 208
imp 3979 4578
imp 3981 4366
imp 4580 89
imp 4579 4581
imp 4582 89
imp 4583 89
imp 4349 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
spec 4587 1 1845
= 142 239
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
imp 237 4595
imp 4596 89
= 613 258
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
imp 256 4602
imp 4603 89
= 613 295
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
imp 293 4609
imp 4610 89
imp 284 4611
= 613 309
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
imp 308 4617
imp 4618 89
imp 304 4619
imp 4620 89
imp 4612 4621
imp 4622 89
imp 4604 4623
imp 1447 4624
all 4625
all 4626
= 184 1452
imp 4628 89
all 4629
imp 4630 89
+ 1457 17
= 142 4632
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
imp 4631 4637
imp 4638 89
imp 4639 89
imp 4627 4640
imp 4641 89
imp 4642 89
imp 4597 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
spec 3163 17 1845
* 51 17
s 4650
= 231 4651
imp 4652 89
all 4653
imp 4654 89
* 1 4651
+ 4656 0
= 127 4657
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
imp 4655 4662
imp 4663 89
* 287 142
s 4665
= 286 4666
imp 4667 89
all 4668
imp 4669 89
* 1 4666
+ 4671 6
= 469 4672
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
imp 4670 4677
imp 4678 89
imp 284 4679
= 7 4666
imp 4681 89
all 4682
imp 4683 89
+ 4671 5
= 469 4685
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
imp 4684 4690
imp 4691 89
imp 304 4692
imp 4693 89
imp 4680 4694
imp 4695 89
imp 848 4696
imp 1232 4697
all 4698
all 4699
imp 4700 4562
imp 4701 89
imp 4702 89
imp 4664 4703
imp 4704 89
spec 4646 5 1845
mp 4664 1845 1845
= 766 2091
imp 4708 89
all 4709
imp 4710 89
= 7 489
imp 4712 89
all 4713
imp 4714 89
* 1 489
+ 4716 5
= 613 4717
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
imp 4715 4722
imp 4723 89
* 1030 469
s 4725
= 286 4726
imp 4727 89
all 4728
imp 4729 89
* 1 4726
+ 4731 6
= 613 4732
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 4730 4737
imp 4738 89
imp 1577 4739
= 7 4726
imp 4741 89
all 4742
imp 4743 89
+ 4731 5
= 613 4745
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
imp 4744 4750
imp 4751 89
imp 1579 4752
imp 4753 89
imp 4740 4754
imp 4755 89
imp 4724 4756
imp 4711 4757
* 287 613
s 4759
= 286 4760
imp 4761 89
all 4762
imp 4763 89
* 1 4760
+ 4765 6
= 620 4766
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
imp 4764 4771
imp 4772 89
imp 284 4773
= 7 4760
imp 4775 89
all 4776
imp 4777 89
+ 4765 5
= 620 4779
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
imp 4778 4784
imp 4785 89
imp 304 4786
imp 4787 89
imp 4774 4788
imp 4789 89
imp 629 4790
imp 3660 4791
all 4792
spec 4793 5 1845
spec 4758 1 4794
+ 620 1
= 4796 1609
imp 4797 89
all 4798
imp 4799 89
= 766 791
imp 4801 89
all 4802
imp 4803 89
+ 791 1
= 4805 5
imp 4806 89
all 4807
imp 4808 89
imp 4809 2591
imp 4804 4810
= 663 17
imp 4812 89
all 4813
imp 4814 89
imp 123 2615
imp 4815 4816
all 4817
spec 140 6 1845
spec 4818 613 4819
spec 4811 874 4820
mp 1232 4821 1845
spec 117 613 1845
mp 4800 4822 4823
mp 1613 4795 4824
mp 848 4825 1845
intro 4826
intro 4827
gen 4828
gen 4829
mp 4700 1845 4830
mp 4561 4831 1845
intro 4832
mp 4702 4707 4833
intro 4834
mp 4705 4706 4835
intro 4836
mp 4648 4649 4837
intro 4838
mp 3165 1845 4839
* 1617 17
s 4841
= 286 4842
imp 4843 89
all 4844
imp 4845 89
* 1 4842
+ 4847 6
= 127 4848
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
imp 4846 4853
imp 4854 89
= 663 4842
imp 4856 89
all 4857
imp 4858 89
+ 4847 142
= 127 4860
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 4859 4865
imp 4866 89
* 1969 127
s 4868
= 2172 4869
imp 4870 89
all 4871
imp 4872 89
* 1 4869
+ 4874 469
= 142 4875
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
imp 4873 4880
imp 4881 89
= 7 4869
imp 4883 89
all 4884
imp 4885 89
+ 4874 5
= 142 4887
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
imp 4886 4892
imp 4893 89
imp 4894 4366
imp 4882 4895
* 2007 142
s 4897
= 184 4898
imp 4899 89
all 4900
imp 4901 89
* 1 4898
+ 4903 17
= 469 4904
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
imp 4902 4909
imp 4910 89
= 7 4898
imp 4912 89
all 4913
imp 4914 89
+ 4903 5
= 469 4916
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
imp 4915 4921
imp 4922 89
imp 4923 119
imp 4911 4924
all 4925
= 184 489
imp 4927 89
all 4928
imp 4929 89
+ 4716 17
= 613 4931
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
imp 4930 4936
imp 4937 89
imp 4724 119
imp 4938 4939
all 4940
all 4941
= 620 563
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
imp 561 4947
imp 4948 89
= 620 718
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
imp 717 4954
imp 4955 89
imp 4956 119
imp 4949 4957
all 4958
all 4959
all 4960
spec 731 17 1845
spec 4961 5 4962
spec 4942 662 4963
spec 4926 127 4964
spec 4896 208 4965
mp 4867 4966 1845
imp 3705 4855
= 7 4842
imp 4969 89
all 4970
imp 4971 89
+ 4847 5
= 127 4973
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
imp 4972 4978
imp 4979 89
imp 3707 4980
imp 4981 89
imp 4968 4982
= 2172 664
imp 4984 89
all 4985
imp 4986 89
= 2187 874
imp 4988 89
all 4989
imp 4990 89
* 874 127
s 4992
= 7 4993
imp 4994 89
all 4995
imp 4996 89
* 1 4993
+ 4998 5
= 142 4999
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
imp 4997 5004
imp 5005 89
= 286 4869
imp 5007 89
all 5008
imp 5009 89
+ 4874 6
= 142 5011
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
imp 5010 5016
imp 5017 89
imp 3979 5018
imp 3981 4894
imp 5020 89
imp 5019 5021
imp 5022 89
imp 5006 5023
imp 4991 5024
imp 1613 4697
all 5026
spec 5027 142 1845
spec 5025 1 5028
spec 107 662 1845
mp 4987 5029 5030
mp 4561 5031 1845
mp 4968 1845 1845
intro 5033
intro 5034
mp 4983 5032 5035
intro 5036
dne 5037
mp 3705 5038 1845
mp 4855 4967 5039
intro 5040
mp 4536 1845 5041
spec 4896 1 4965
mp 4867 5043 1845
mp 4981 1845 1845
intro 5045
intro 5046
mp 4983 5032 5047
intro 5048
dne 5049
mp 3707 5050 1845
mp 4980 5044 5051
intro 5052
mp 4537 5042 5053
intro 5054
mp 4540 4840 5055
intro 5056
mp 4543 4590 5057
intro 5058
mp 4589 1845 5059
intro 5060
gen 5061
mp 4563 4577 5062
intro 5063
dne 5064
intro 5065
mp 897 1845 1845
intro 5067
intro 5068
mp 899 1845 5069
intro 5070
dne 5071
mp 897 5066 5072
intro 5073
mp 881 1845 1845
intro 5075
intro 5076
mp 899 1845 5077
intro 5078
dne 5079
mp 881 5074 5080
intro 5081
mp 900 1845 1845
intro 5083
intro 5084
mp 902 1845 5085
intro 5086
dne 5087
mp 900 5082 5088
intro 5089
mp 246 1845 1845
intro 5091
intro 5092
mp 902 1845 5093
intro 5094
dne 5095
mp 246 5090 5096
intro 5097
mp 903 5098 1845
mp 4546 1845 5099
intro 5100
gen 5101
mp 905 1845 5102
intro 5103
dne 5104
mp 4534 1845 5105
intro 5106
gen 5107
mp 908 1845 5108
intro 5109
dne 5110
intro 5111
gen 5112
gen 5113
mp 1592 4533 5114
intro 5115
= 17 0
= 663 4651
imp 5118 89
all 5119
imp 5120 89
+ 4656 142
= 127 5122
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
imp 5121 5127
imp 5128 89
= 7 4651
imp 5130 89
all 5131
imp 5132 89
+ 4656 5
= 127 5134
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 5133 5139
imp 5140 89
imp 5141 4017
imp 5129 5142
* 51 127
s 5144
= 184 5145
imp 5146 89
all 5147
imp 5148 89
* 1 5145
+ 5150 17
= 142 5151
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
imp 5149 5156
imp 5157 89
= 7 5145
imp 5159 89
all 5160
imp 5161 89
+ 5150 5
= 142 5163
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
imp 5162 5168
imp 5169 89
imp 5170 119
imp 5158 5171
all 5172
= 613 563
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
imp 561 5178
imp 5179 89
= 613 718
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
imp 717 5185
imp 5186 89
imp 5187 119
imp 5180 5188
all 5189
all 5190
all 5191
spec 731 5 1845
spec 5192 1 5193
spec 729 0 5194
spec 5173 17 5195
spec 5143 0 5196
mp 1200 5197 1845
mp 246 5198 1845
intro 5199
mp 1200 1845 1845
intro 5201
intro 5202
mp 1540 1845 5203
intro 5204
dne 5205
mp 1200 5200 5206
intro 5207
mp 324 1845 1845
intro 5209
intro 5210
mp 1540 1845 5211
intro 5212
dne 5213
mp 324 5208 5214
intro 5215
mp 1541 1845 1845
intro 5217
intro 5218
mp 1543 1845 5219
intro 5220
dne 5221
mp 1541 5216 5222
intro 5223
mp 1543 1845 5093
intro 5225
dne 5226
mp 246 5224 5227
intro 5228
mp 1544 5229 1845
mp 5117 1845 5230
intro 5231
gen 5232
mp 1546 1845 5233
intro 5234
dne 5235
mp 949 1845 5236
intro 5237
gen 5238
mp 1549 1845 5239
intro 5240
dne 5241
intro 5242
gen 5243
mp 1552 5116 5244
intro 5245
imp 909 89
all 5247
imp 5248 89
imp 1538 5249
all 5250
all 3844
imp 5252 89
ind 1538
spec 3844 0 1845
mp 336 5255 1845
intro 5256
mp 5253 5254 5257
imp 1644 89
all 5259
imp 5260 89
spec 5259 1 1845
imp 1579 1644
imp 1566 5263
spec 912 5 1845
spec 5264 1 5265
mp 873 5266 1845
mp 304 5267 1845
mp 909 5262 5268
intro 5269
mp 5261 1845 5270
intro 5271
spec 5259 208 1845
mp 1531 5273 2170
intro 5274
mp 5261 1845 5275
intro 5276
mp 304 5272 5277
intro 5278
dne 5279
mp 5261 1845 5280
intro 5281
gen 5282
mp 1537 1845 5283
intro 5284
dne 5285
intro 5286
gen 5287
mp 5251 5258 5288
mp 1539 5246 5289
intro 5290
= 1772 2100
imp 5292 89
all 5293
imp 5294 89
+ 2105 664
= 17 5296
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
imp 5295 5301
imp 5302 89
imp 5303 89
imp 2098 5304
imp 5305 89
imp 5306 89
imp 246 5307
imp 5308 89
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
= 7 486
imp 5316 89
all 5317
imp 5318 89
* 1 486
+ 5320 5
= 613 5321
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
imp 5319 5326
imp 5327 89
imp 5328 265
imp 2095 5329
all 5330
all 5331
imp 5332 89
imp 5303 5333
imp 5334 89
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
all 5339
imp 629 265
imp 3660 5341
all 5342
all 5343
imp 5344 89
imp 3678 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
= 824 793
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 790 5358
imp 5359 89
imp 5360 265
imp 784 5361
all 5362
all 5363
imp 5364 89
imp 780 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
all 5373
all 5374
spec 816 5 1845
spec 5375 1 5376
spec 814 403 5377
spec 5353 183 5378
= 1970 3665
imp 5380 89
all 5381
imp 5382 89
+ 3670 874
= 17 5384
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
imp 5383 5389
imp 5390 89
imp 5391 89
imp 3663 5392
imp 5393 89
imp 5394 89
imp 246 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
= 2008 3939
imp 5404 89
all 5405
imp 5406 89
+ 3944 1609
= 17 5408
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
imp 5407 5413
imp 5414 89
imp 5415 89
imp 3937 5416
imp 5417 89
imp 5418 89
imp 246 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 3979 5303
imp 3981 3894
imp 5429 89
imp 5428 5430
imp 5431 89
= 127 239
imp 5433 89
all 5434
imp 5435 89
imp 5436 89
imp 237 5437
imp 5438 89
= 469 295
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
imp 293 5444
imp 5445 89
imp 284 5446
= 469 309
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
imp 308 5452
imp 5453 89
imp 304 5454
imp 5455 89
imp 5447 5456
imp 5457 89
imp 4570 5458
imp 3660 5459
all 5460
all 5461
= 127 5384
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
imp 5383 5467
imp 5468 89
imp 5469 89
imp 5462 5470
imp 5471 89
imp 5472 89
imp 5439 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
spec 5425 5 1845
spec 5476 1 1845
= 231 5145
imp 5481 89
all 5482
imp 5483 89
+ 5150 0
= 142 5485
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
imp 5484 5490
imp 5491 89
= 231 874
imp 5493 89
all 5494
imp 5495 89
= 231 1609
imp 5497 89
all 5498
imp 5499 89
* 51 142
s 5501
= 7 5502
imp 5503 89
all 5504
imp 5505 89
* 1 5502
+ 5507 5
= 469 5508
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
imp 5506 5513
imp 5514 89
imp 5515 5141
imp 5500 5516
spec 5331 0 1845
spec 5517 0 5518
spec 340 469 1845
mp 5496 5519 5520
mp 5492 5521 1845
mp 246 1845 5522
= 5 620
imp 5524 89
* 287 469
s 5526
= 286 5527
imp 5528 89
all 5529
imp 5530 89
* 1 5527
+ 5532 6
= 613 5533
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
imp 5531 5538
imp 5539 89
+ 287 1
= 5541 2091
imp 5542 89
all 5543
imp 5544 89
= 1031 2261
imp 5546 89
all 5547
imp 5548 89
* 1030 613
s 5550
= 7 5551
imp 5552 89
all 5553
imp 5554 89
* 1 5551
+ 5556 5
= 620 5557
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
imp 5555 5562
imp 5563 89
* 1030 142
s 5565
= 7 5566
imp 5567 89
all 5568
imp 5569 89
* 1 5566
+ 5571 5
= 469 5572
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
imp 5570 5577
imp 5578 89
imp 5564 5579
imp 5549 5580
imp 800 5328
imp 3934 5582
all 5583
spec 5584 6 1845
spec 5581 208 5585
= 1031 6
imp 5587 89
all 5588
imp 5589 89
imp 2591 5590
spec 190 6 1845
spec 5591 620 5592
mp 1447 5593 1845
mp 5545 5586 5594
imp 284 5540
= 7 5527
imp 5597 89
all 5598
imp 5599 89
+ 5532 5
= 613 5601
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
imp 5600 5606
imp 5607 89
imp 304 5608
imp 5609 89
imp 5596 5610
= 766 824
imp 5612 89
all 5613
imp 5614 89
* 403 613
s 5616
= 7 5617
imp 5618 89
all 5619
imp 5620 89
* 1 5617
+ 5622 5
= 620 5623
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
imp 5621 5628
imp 5629 89
= 286 5551
imp 5631 89
all 5632
imp 5633 89
+ 5556 6
= 620 5635
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
imp 5634 5640
imp 5641 89
imp 1577 5642
imp 1579 5564
imp 5644 89
imp 5643 5645
imp 5646 89
imp 5630 5647
imp 5615 5648
* 287 620
s 5650
= 286 5651
imp 5652 89
all 5653
imp 5654 89
* 1 5651
+ 5656 6
= 791 5657
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
imp 5655 5662
imp 5663 89
imp 284 5664
= 7 5651
imp 5666 89
all 5667
imp 5668 89
+ 5656 5
= 791 5670
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
imp 5669 5675
imp 5676 89
imp 304 5677
imp 5678 89
imp 5665 5679
imp 5680 89
imp 800 5681
imp 2219 5682
all 5683
spec 5684 5 1845
spec 5649 1 5685
mp 1447 5686 1845
all 5584
s 2253
= 184 5689
imp 5690 89
all 5691
imp 5692 89
imp 5693 834
all 5694
all 5695
= 766 2261
imp 5697 89
all 5698
imp 5699 89
imp 725 5630
imp 5700 5701
imp 5696 5702
s 2312
= 184 5704
imp 5705 89
all 5706
imp 5707 89
* 183 824
s 5709
= 7 5710
imp 5711 89
all 5712
imp 5713 89
* 1 5710
+ 5715 5
= 2215 5716
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
imp 5714 5721
imp 5722 89
imp 5723 800
imp 5708 5724
all 5725
all 5726
imp 5328 800
imp 3934 5728
imp 5727 5729
all 5730
* 183 2215
s 5732
= 7 5733
imp 5734 89
all 5735
imp 5736 89
* 1 5733
+ 5738 5
= 2253 5739
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
imp 5737 5744
imp 5745 89
imp 5746 833
imp 612 5747
all 5748
all 5749
imp 629 833
imp 841 5751
imp 5750 5752
all 5753
all 5754
* 183 2253
s 5756
= 7 5757
imp 5758 89
all 5759
imp 5760 89
* 1 5757
+ 5762 5
= 2312 5763
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
imp 5761 5768
imp 5769 89
= 2215 622
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
imp 619 5775
imp 5776 89
imp 5770 5777
imp 612 5778
all 5779
all 5780
= 791 744
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
imp 742 5786
imp 5787 89
imp 5788 5723
imp 841 5789
imp 5781 5790
all 5791
all 5792
all 5793
* 183 2312
s 5795
= 7 5796
imp 5797 89
all 5798
imp 5799 89
v n13
* 1 5796
+ 5802 5
= 5801 5803
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
imp 5800 5808
imp 5809 89
imp 5810 629
imp 612 5811
all 5812
all 5813
imp 848 5746
imp 841 5815
imp 5814 5816
all 5817
all 5818
all 5819
all 5820
v n14
= 5822 826
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
imp 823 5827
imp 5828 89
imp 5829 629
imp 612 5830
all 5831
all 5832
= 2312 622
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
imp 619 5838
imp 5839 89
imp 848 5840
imp 841 5841
imp 5833 5842
all 5843
all 5844
all 5845
all 5846
all 5847
spec 857 469 1845
spec 5848 142 5849
spec 5821 127 5850
spec 5794 17 5851
spec 5755 1609 5852
spec 5731 5 5853
spec 5703 1 5854
mp 5688 5855 1845
mp 2095 5856 1845
mp 265 5857 1845
mp 5328 5687 5858
mp 5596 1845 1845
intro 5860
intro 5861
mp 5611 5859 5862
intro 5863
dne 5864
mp 284 5865 1845
mp 5540 5595 5866
intro 5867
mp 303 1845 5868
spec 5581 1 5585
mp 5545 5870 5594
mp 5609 1845 1845
intro 5872
intro 5873
mp 5611 5859 5874
intro 5875
dne 5876
mp 304 5877 1845
mp 5608 5871 5878
intro 5879
mp 317 5869 5880
intro 5881
intro 5882
= 25 791
imp 5884 89
all 5885
imp 5886 89
imp 3088 89
imp 5888 2591
imp 136 5889
spec 225 5 1845
spec 5890 620 5891
= 766 6
imp 5893 89
all 5894
imp 5895 89
imp 5896 136
spec 372 5 1845
spec 5897 620 5898
mp 2095 5899 1845
mp 5887 5892 5900
mp 5525 5901 1845
mp 1447 5883 5902
mp 320 1845 5903
intro 5904
* 285 142
s 5906
= 5541 5907
imp 5908 89
all 5909
imp 5910 89
* 1 5907
+ 5912 183
= 469 5913
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
imp 5911 5918
imp 5919 89
imp 924 5920
= 184 5907
imp 5922 89
all 5923
imp 5924 89
+ 5912 17
= 469 5926
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
imp 5925 5931
imp 5932 89
imp 925 5933
imp 5934 89
imp 5921 5935
imp 5936 89
subst 278 5 620 1845 4041
= 267 824
imp 5939 89
all 5940
imp 5941 89
= 59 2215
imp 5943 89
all 5944
imp 5945 89
= 1 824
imp 277 5947
imp 5946 5948
all 5949
imp 5950 89
imp 5942 5951
imp 5952 89
s 2261
* 5954 142
s 5955
= 286 5956
imp 5957 89
all 5958
imp 5959 89
* 1 5956
+ 5961 6
= 469 5962
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
imp 5960 5967
imp 5968 89
imp 5953 5969
imp 5953 89
= 7 5956
imp 5972 89
all 5973
imp 5974 89
+ 5961 5
= 469 5976
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
imp 5975 5981
imp 5982 89
imp 5971 5983
imp 5984 89
imp 5970 5985
imp 5986 89
* 2091 127
s 5988
= 7 5989
imp 5990 89
all 5991
imp 5992 89
* 1 5989
+ 5994 5
= 142 5995
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
imp 5993 6000
imp 6001 89
= 2223 5989
imp 6003 89
all 6004
imp 6005 89
+ 5994 620
= 142 6007
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
imp 6006 6012
imp 6013 89
+ 2091 1
* 2261 142
s 6016
= 6015 6017
imp 6018 89
all 6019
imp 6020 89
* 1 6017
+ 6022 791
= 469 6023
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
imp 6021 6028
imp 6029 89
= 7 6017
imp 6031 89
all 6032
imp 6033 89
+ 6022 5
= 469 6035
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
imp 6034 6040
imp 6041 89
= 620 1
imp 6042 6043
imp 6030 6044
* 2320 469
s 6046
= 184 6047
imp 6048 89
all 6049
imp 6050 89
* 1 6047
+ 6052 17
= 613 6053
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
imp 6051 6058
imp 6059 89
= 7 6047
imp 6061 89
all 6062
imp 6063 89
+ 6052 5
= 613 6065
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
imp 6064 6070
imp 6071 89
imp 6072 119
imp 6060 6073
all 6074
= 184 5617
imp 6076 89
all 6077
imp 6078 89
+ 5622 17
= 620 6080
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
imp 6079 6085
imp 6086 89
imp 5630 119
imp 6087 6088
all 6089
all 6090
= 791 563
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
imp 561 6096
imp 6097 89
= 791 718
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
imp 717 6103
imp 6104 89
imp 6105 119
imp 6098 6106
all 6107
all 6108
all 6109
spec 731 127 1845
spec 6110 17 6111
spec 6091 620 6112
spec 6075 613 6113
spec 6045 1 6114
* 2091 469
s 6116
= 2223 6117
imp 6118 89
all 6119
imp 6120 89
* 1 6117
+ 6122 620
= 613 6123
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
imp 6121 6128
imp 6129 89
= 6015 2091
imp 6131 89
all 6132
imp 6133 89
+ 2261 1
= 6135 2261
imp 6136 89
all 6137
imp 6138 89
* 2261 613
s 6140
= 7 6141
imp 6142 89
all 6143
imp 6144 89
* 1 6141
+ 6146 5
= 620 6147
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
imp 6145 6152
imp 6153 89
imp 6154 6042
imp 6139 6155
spec 5584 620 1845
spec 6156 613 6157
spec 107 1609 1845
mp 6134 6158 6159
mp 6130 6160 1845
mp 6014 6115 6161
= 184 526
imp 6163 89
all 6164
imp 6165 89
* 1 526
+ 6167 17
= 469 6168
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 6166 6173
imp 6174 89
subst 6175 5 620 1845 1845
mp 6002 6162 6176
subst 5987 613 1 6177 1845
subst 5937 620 5 5938 6178
mp 320 1845 6179
intro 6180
mp 5525 5905 6181
intro 6182
dne 6183
intro 6184
intro 6185
gen 6186
gen 6187
mp 2098 1845 6188
mp 5303 6189 1845
intro 6190
mp 5306 5523 6191
intro 6192
mp 5309 5480 6193
intro 6194
mp 5478 5479 6195
intro 6196
intro 6197
intro 1845
mp 5428 1845 6199
mp 3979 1845 1845
intro 6201
dne 6202
intro 6203
mp 5429 6200 6204
intro 6205
mp 5432 6198 6206
intro 6207
mp 5332 1845 1845
intro 6209
intro 6210
mp 5334 1845 6211
intro 6212
dne 6213
mp 5332 6208 6214
intro 6215
mp 5303 1845 1845
intro 6217
intro 6218
mp 5334 1845 6219
intro 6220
dne 6221
mp 5303 6216 6222
intro 6223
mp 5335 6224 1845
mp 5427 1845 6225
intro 6226
gen 6227
mp 5337 1845 6228
intro 6229
dne 6230
mp 5403 1845 6231
intro 6232
gen 6233
mp 5340 5379 6234
intro 6235
dne 6236
intro 6237
mp 780 1845 1845
intro 6239
intro 6240
mp 863 1845 6241
intro 6242
dne 6243
mp 780 6238 6244
intro 6245
mp 861 1845 1845
intro 6247
intro 6248
mp 863 1845 6249
intro 6250
dne 6251
mp 861 6246 6252
intro 6253
mp 864 1845 1845
intro 6255
intro 6256
mp 866 1845 6257
intro 6258
dne 6259
mp 864 6254 6260
intro 6261
mp 866 1845 5093
intro 6263
dne 6264
mp 246 6262 6265
intro 6266
mp 867 6267 1845
mp 5315 1845 6268
intro 6269
gen 6270
mp 869 1845 6271
intro 6272
dne 6273
mp 2075 1845 6274
intro 6275
gen 6276
mp 872 1845 6277
intro 6278
dne 6279
intro 6280
intro 6281
gen 6282
gen 6283
mp 1535 5291 6284
intro 6285
= 59 1491
imp 6287 89
all 6288
imp 6289 89
imp 6290 89
imp 924 6291
imp 6292 89
imp 6293 89
all 6294
+ 1 51
= 6296 51
imp 6297 89
spec 1156 6296 1845
= 0 1
imp 6300 89
imp 349 6301
spec 204 0 1845
spec 6302 1 6303
imp 1262 349
spec 1289 5 1845
spec 6305 1 6306
mp 1287 6307 1845
mp 349 6304 6308
subst 918 1 0 1845 3728
mp 6300 6309 6310
intro 6311
+ 0 51
= 6296 6313
= 8 2
imp 6315 949
spec 40 1 1845
spec 39 0 6317
spec 6316 51 6318
+ 5 51
= 6320 1
= 1 6313
spec 3 51 1845
refl 6313
law 6324
subst 6322 6313 51 6323 6325
subst 6321 51 6313 6326 1845
mp 6314 6319 6327
mp 206 6312 6328
intro 6329
mp 6298 6299 6330
= 8 2420
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
imp 924 6336
imp 6337 89
imp 6338 89
imp 736 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
spec 6342 1 1845
imp 384 89
spec 221 1 1845
spec 220 17 6347
spec 1302 1 1845
mp 924 6349 1845
= 70 127
imp 6351 89
all 6352
imp 6353 89
= 70 150
imp 6355 89
all 6356
imp 6357 89
imp 6358 948
imp 6354 6359
spec 1317 1 1845
spec 1316 5 6361
spec 6360 51 6362
imp 1949 948
spec 1489 1 1845
spec 1488 17 6365
= 231 266
imp 6367 89
all 6368
imp 6369 89
imp 917 349
imp 6370 6371
imp 123 349
imp 345 6373
all 6374
spec 140 51 1845
spec 6375 266 6376
spec 6372 1 6377
spec 117 51 1845
mp 6370 6378 6379
mp 917 1845 1845
intro 6381
intro 6382
mp 923 1845 6383
intro 6384
dne 6385
mp 917 6380 6386
mp 349 6366 6387
mp 384 6388 1845
spec 6364 5 6389
mp 1395 6390 1845
mp 388 6363 6391
mp 6290 6392 1845
mp 1298 6350 6393
intro 6394
mp 6346 6348 6395
mp 136 1845 6396
= 6320 0
imp 6398 89
spec 957 1 1845
spec 956 6320 6400
mp 6290 6401 1845
= 6 0
nz 5
law 6404
= 1 1491
= 25 42
spec 15 5 1845
spec 6407 51 6408
refl 6320
law 6410
subst 6406 6320 2454 6409 6411
= 1491 1
+ 5 0
s 6414
s 3173
= 6416 208
add0 5
law 6418
refl 6415
law 6420
subst 6417 6414 5 6419 6421
addS 5 0
law 6423
subst 6413 6415 6 6422 6424
subst 6406 6320 6 6425 6411
subst 3750 6320 2454 6409 6426
subst 3750 2454 6320 6412 6427
subst 3750 6320 0 1845 6428
mp 6403 6405 6429
intro 6430
mp 6399 6402 6431
mp 1495 2711 6432
intro 6433
mp 1498 6397 6434
intro 6435
mp 1501 6345 6436
intro 6437
intro 6438
mp 6290 1845 1845
intro 6440
intro 6441
mp 6292 1845 6442
intro 6443
dne 6444
mp 6290 6439 6445
intro 6446
mp 6292 1845 2713
intro 6448
dne 6449
mp 924 6447 6450
intro 6451
mp 6293 6452 1845
mp 6344 1845 6453
intro 6454
gen 6455
mp 6295 6331 6456
intro 6457
dne 6458
intro 6459
gen 6460
gen 6461
mp 1507 6286 6462
intro 6463
imp 1949 89
all 6465
spec 1363 17 1845
* 142 1
= 6468 17
imp 6469 89
all 6470
imp 6471 89
= 6468 5
imp 6473 89
all 6474
imp 6475 89
* 469 1
= 6477 17
imp 6478 89
all 6479
imp 6480 89
= 6477 5
imp 6482 89
all 6483
imp 6484 89
imp 948 6485
imp 6481 6486
* 613 1
= 6488 17
imp 6489 89
all 6490
imp 6491 89
= 6488 5
imp 6493 89
all 6494
imp 6495 89
imp 948 6496
imp 6492 6497
all 6498
spec 978 127 1845
spec 6499 1 6500
spec 6487 5 6501
= 231 469
imp 6503 89
all 6504
imp 6505 89
imp 2183 1185
all 6507
all 6508
imp 6509 3154
imp 6510 89
imp 6511 89
imp 1169 6512
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
imp 6520 6485
imp 6506 6521
spec 1367 127 1845
spec 6522 1 6523
mp 464 6524 1845
mp 1949 6525 1845
mp 6476 6502 6526
imp 6509 3130
imp 6528 89
imp 6529 89
imp 1169 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
imp 6538 6364
imp 2219 1185
all 6540
all 6541
imp 6542 3919
imp 6543 89
imp 6544 89
imp 1169 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
imp 6520 948
imp 6553 6554
all 6555
imp 2257 1185
all 6557
all 6558
imp 6559 2277
imp 6560 89
imp 6561 89
imp 1169 6562
imp 6563 89
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
all 6568
imp 6569 89
imp 6570 1478
all 6571
all 6572
imp 1954 6573
spec 1483 127 1845
spec 6574 17 6575
mp 147 6576 1845
spec 6556 1 6577
spec 6539 5 6578
mp 1949 6579 1845
mp 1395 6580 1845
mp 388 6527 6581
mp 6472 1845 6582
intro 6583
gen 6584
mp 6466 6467 6585
intro 6586
dne 6587
intro 6588
gen 6589
intro 6590
intro 6591
gen 6592
gen 6593
mp 1490 6464 6594
intro 6595
imp 2753 1185
all 6597
all 6598
imp 6599 2774
imp 6600 89
imp 6601 89
imp 1169 6602
imp 6603 89
imp 6604 89
all 6605
imp 6606 89
imp 6607 89
all 6608
imp 6609 89
imp 2838 1185
all 6611
all 6612
imp 6613 2859
imp 6614 89
imp 6615 89
imp 1169 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 6624 6476
+ 2253 613
= 184 6626
imp 6627 89
all 6628
imp 6629 89
imp 6630 1185
all 6631
all 6632
+ 824 142
s 6634
* 6635 5
s 6636
= 766 6637
imp 6638 89
all 6639
imp 6640 89
* 1 6637
+ 6642 127
= 17 6643
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
imp 6641 6648
imp 6649 89
imp 6650 89
imp 6633 6651
imp 6652 89
imp 6653 89
imp 1169 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
all 6660
imp 6661 89
imp 6662 6485
all 6663
imp 6509 2798
imp 6665 89
imp 6666 89
imp 1169 6667
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
imp 6542 4338
imp 6676 89
imp 6677 89
imp 1169 6678
imp 6679 89
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
+ 2312 613
= 184 6687
imp 6688 89
all 6689
imp 6690 89
imp 6691 1185
all 6692
all 6693
+ 2215 142
s 6695
* 6696 5
s 6697
= 766 6698
imp 6699 89
all 6700
imp 6701 89
* 1 6698
+ 6703 127
= 17 6704
imp 6705 89
all 6706
imp 6707 89
imp 6708 89
imp 6702 6709
imp 6710 89
imp 6711 89
imp 6694 6712
imp 6713 89
imp 6714 89
imp 1169 6715
imp 6716 89
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 6723 974
all 6724
all 6725
imp 6686 6726
spec 1442 142 1845
spec 6727 17 6728
mp 6675 6729 1845
spec 6664 1 6730
spec 6625 5 6731
imp 612 1185
all 6733
all 6734
imp 6735 2970
imp 6736 89
imp 6737 89
imp 1169 6738
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
subst 6746 127 143 2985 1845
mp 6610 6732 6747
mp 362 1845 6748
intro 6749
gen 6750
mp 146 1845 6751
intro 6752
dne 6753
intro 6754
intro 6755
gen 6756
gen 6757
intro 6758
gen 6759
gen 6760
mp 1484 6596 6761
intro 6762
+ 791 874
= 184 6764
imp 6765 89
all 6766
imp 6767 89
imp 6768 1185
all 6769
all 6770
+ 613 662
s 6772
* 6773 5
s 6774
= 766 6775
imp 6776 89
all 6777
imp 6778 89
* 1 6775
+ 6780 127
= 17 6781
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
imp 6779 6786
imp 6787 89
imp 6788 89
imp 6771 6789
imp 6790 89
imp 6791 89
imp 1169 6792
imp 6793 89
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
imp 6800 974
all 6801
imp 1439 6802
all 6803
imp 3050 1185
all 6805
all 6806
imp 6807 3071
imp 6808 89
imp 6809 89
imp 1169 6810
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 6818 948
all 6819
ind 1439
imp 3088 974
spec 1370 5 1845
spec 6822 1 6823
imp 1450 3104
imp 6825 89
imp 6826 89
imp 1169 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 1949 3088
imp 6835 6836
imp 6520 119
imp 6538 6838
all 6839
spec 1399 17 1845
spec 6840 5 6841
spec 6837 1 6842
mp 1395 6843 1845
imp 6735 1674
imp 6845 89
imp 6846 89
imp 1169 6847
imp 6848 89
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
subst 6855 3173 17 3175 1845
mp 1262 6844 6856
mp 119 6824 6857
intro 6858
gen 6859
mp 6820 6821 6860
+ 824 620
= 184 6862
imp 6863 89
all 6864
imp 6865 89
imp 6866 1185
all 6867
all 6868
+ 620 469
s 6870
* 6871 5
s 6872
= 766 6873
imp 6874 89
all 6875
imp 6876 89
* 1 6873
+ 6878 127
= 17 6879
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
imp 6877 6884
imp 6885 89
imp 6886 89
imp 6869 6887
imp 6888 89
imp 6889 89
imp 1169 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
all 6896
imp 6897 89
s 148
* 6899 1
= 5 6900
imp 6901 89
imp 6898 6902
imp 6903 89
imp 6904 89
all 6905
s 1401
= 184 6907
imp 6908 89
all 6909
imp 6910 89
imp 6911 1185
all 6912
all 6913
s 1410
* 6915 5
s 6916
= 766 6917
imp 6918 89
all 6919
imp 6920 89
* 1 6917
+ 6922 127
= 17 6923
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
imp 6921 6928
imp 6929 89
imp 6930 89
imp 6914 6931
imp 6932 89
imp 6933 89
imp 1169 6934
imp 6935 89
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
s 6862
= 184 6943
imp 6944 89
all 6945
imp 6946 89
imp 6947 1185
all 6948
all 6949
s 6871
* 6951 5
s 6952
= 766 6953
imp 6954 89
all 6955
imp 6956 89
* 1 6953
+ 6958 127
= 17 6959
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
imp 6957 6964
imp 6965 89
imp 6966 89
imp 6950 6967
imp 6968 89
imp 6969 89
imp 1169 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
+ 2215 791
= 184 6979
imp 6980 89
all 6981
imp 6982 89
imp 6983 1185
all 6984
all 6985
* 6907 5
s 6987
= 766 6988
imp 6989 89
all 6990
imp 6991 89
* 1 6988
+ 6993 127
= 17 6994
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
imp 6992 6999
imp 7000 89
imp 7001 89
imp 6986 7002
imp 7003 89
imp 7004 89
imp 1169 7005
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
+ 469 127
s 7014
* 7015 1
= 5 7016
imp 7017 89
imp 7013 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
imp 6978 7023
spec 1272 150 1845
spec 7024 1 7025
+ 127 6
s 150
+ 142 183
= 7029 1
+ 5 127
+ 51 7031
= 1 6899
= 6899 1
+ 7031 51
+ 17 142
+ 7036 51
= 7037 1
+ 5 2404
+ 17 231
+ 51 25
= 7040 7041
+ 127 8
+ 5 128
= 7043 7044
all 7045
spec 34 5 1845
spec 7046 51 7047
spec 7042 127 7048
+ 5 2420
+ 17 2422
= 7051 25
refl 7050
law 7053
subst 7052 2420 2404 2428 7054
+ 7036 1
+ 17 143
= 7056 7057
= 174 7043
all 7059
spec 23 5 1845
spec 7060 127 7061
spec 7058 51 7062
subst 7038 7050 7039 7055 7063
subst 7038 7039 7032 7049 7064
s 7031
= 1 7037
+ 7031 0
s 7068
+ 7036 0
s 7070
= 7071 208
add0 7031
law 7073
refl 7069
law 7075
subst 7072 7068 7031 7074 7076
addS 7031 0
law 7078
subst 7038 7069 7066 7077 7079
refl 7035
law 7081
subst 7067 7035 7066 7080 7082
= 6899 208
spec 2426 5 2427
refl 7028
law 7086
subst 7084 150 7031 7085 7087
subst 7034 7066 7035 7083 7088
subst 7034 7035 7032 7065 7089
subst 7033 7028 7032 7090 7087
+ 127 2454
+ 51 17
+ 142 7093
= 7094 1
+ 51 150
+ 51 148
= 7097 231
refl 7096
law 7099
subst 7098 150 7031 7085 7100
spec 2434 5 2440
subst 7095 7096 7032 7101 7102
= 7029 143
refl 7027
law 7105
subst 7104 6 2454 6427 7106
subst 7030 7092 7032 7103 7107
subst 7030 7032 7028 7091 7108
subst 6855 7027 7028 7109 1845
mp 6942 7026 7110
subst 278 5 6900 1845 4041
* 1 6899
* 5 7015
= 7114 1
* 1 17
* 1 142
+ 7116 7117
+ 1 7118
* 7015 5
= 1 7120
= 7120 1
+ 51 7036
* 7123 1
+ 127 469
+ 51 7125
* 7126 5
= 7127 1
* 7036 1
+ 55 7129
* 7125 5
+ 232 7131
= 7132 1
+ 1 7129
+ 5 7131
= 7135 8
= 7131 1
+ 70 6468
* 469 5
+ 163 7139
= 7140 1
+ 7116 6468
* 5 127
+ 7143 7139
+ 7143 1
= 7144 7145
* 1 469
= 6477 7147
spec 66 142 1845
spec 7148 1 7149
refl 7142
law 7151
subst 7146 6468 7117 7150 7152
+ 1 7139
= 7140 7154
* 1 127
= 358 7156
spec 66 17 1845
spec 7157 1 7158
refl 7138
law 7160
subst 7155 70 7116 7159 7161
subst 7141 7142 7118 7153 7162
* 7125 1
+ 358 6477
= 7164 7165
+ 142 5
* 7167 1
+ 6468 59
= 7168 7169
all 7170
spec 80 17 1845
spec 7171 142 7172
spec 7166 1 7173
subst 7137 7138 7118 7163 7174
refl 7134
law 7176
subst 7136 7129 7118 7175 7177
+ 1 7131
= 7132 7179
spec 56 1 1845
refl 7130
law 7182
subst 7180 55 1 7181 7183
subst 7133 7134 7119 7178 7184
* 7126 1
+ 55 7164
= 7186 7187
* 2454 1
+ 55 59
= 7189 7190
all 7191
spec 80 51 1845
spec 7192 7036 7193
spec 7188 1 7194
subst 7128 7130 7119 7185 7195
= 7120 64
= 7015 1
+ 7125 51
= 7199 1
+ 17 2507
+ 127 231
+ 51 128
= 7202 7203
+ 142 8
+ 5 143
= 7205 7206
all 7207
spec 34 17 1845
spec 7208 51 7209
spec 7204 142 7210
+ 127 3501
= 7212 128
refl 7051
law 7214
subst 7213 2422 2507 3507 7215
+ 7125 1
+ 127 1950
= 7217 7218
+ 7167 1
= 7220 7205
all 7221
spec 23 17 1845
spec 7222 142 7223
spec 7219 51 7224
subst 7200 7051 7201 7216 7225
subst 7200 7201 7123 7211 7226
s 7036
= 1 7199
+ 7125 0
s 7230
= 7231 208
add0 7036
law 7233
refl 7071
law 7235
subst 7232 7070 7036 7234 7236
addS 7036 0
law 7238
subst 7200 7071 7228 7237 7239
refl 7037
law 7241
subst 7229 7037 7228 7240 7242
= 7015 208
spec 3505 17 3506
refl 6899
law 7246
subst 7244 148 7036 7245 7247
subst 7198 7228 7037 7243 7248
subst 7198 7037 7123 7227 7249
refl 6900
law 7251
subst 7197 6899 7123 7250 7252
subst 7122 7124 7119 7196 7253
subst 7121 6900 7119 7254 7252
* 1 7123
* 5 7126
= 7257 1
* 1 7036
+ 52 7259
* 5 51
* 5 7125
+ 7261 7262
= 7263 1
+ 1 7259
+ 5 7262
= 7266 8
* 5 128
+ 7143 59
= 7268 7269
spec 74 1 1845
spec 73 17 7271
spec 7270 142 7272
refl 7265
law 7274
subst 7267 7259 7118 7273 7275
+ 1 7262
= 7263 7277
spec 53 1 1845
refl 7260
law 7280
subst 7278 52 1 7279 7281
subst 7264 7265 7119 7276 7282
* 5 231
+ 7261 59
= 7284 7285
spec 73 51 7271
spec 7286 7036 7287
subst 7258 7260 7119 7283 7288
= 7114 59
refl 7113
law 7291
subst 7290 6899 7123 7250 7292
subst 7115 7256 7119 7289 7293
subst 7115 7119 6900 7255 7294
= 6477 69
imp 7296 89
all 7297
imp 7298 89
imp 6481 7299
= 6488 69
imp 7301 89
all 7302
imp 7303 89
imp 6492 7304
all 7305
spec 369 127 1845
spec 7306 1 7307
spec 7300 6899 7308
imp 7013 6485
spec 7310 1 1845
mp 6898 7311 1845
mp 6476 7309 7312
subst 6485 7113 6900 7295 7313
subst 6485 6900 5 7112 7314
intro 7315
mp 6901 1845 1845
intro 7317
intro 7318
mp 6903 1845 7319
intro 7320
dne 7321
mp 6901 7316 7322
intro 7323
mp 6898 1845 1845
intro 7325
intro 7326
mp 6903 1845 7327
intro 7328
dne 7329
mp 6898 7324 7330
intro 7331
mp 6904 7332 1845
mp 6472 1845 7333
intro 7334
gen 7335
mp 6906 7111 7336
intro 7337
dne 7338
intro 7339
gen 7340
intro 7341
gen 7342
mp 6804 6861 7343
intro 7344
gen 7345
gen 7346
mp 1443 6763 7347
intro 7348
imp 1613 1185
all 7350
all 7351
imp 7352 3788
imp 7353 89
imp 7354 89
imp 1169 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
imp 7352 1633
imp 7364 89
imp 7365 89
imp 1169 7366
imp 7367 89
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
all 7372
imp 7373 89
imp 7374 119
imp 7363 7375
all 7376
all 7377
imp 1399 7378
all 7379
imp 1188 3818
imp 7381 89
imp 7382 89
imp 1169 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
imp 1212 119
imp 7391 7392
all 7393
all 7394
ind 1399
spec 1213 1 1845
mp 1212 7397 1845
subst 918 1 51 7398 3728
spec 1213 5 1845
mp 7391 7400 1845
subst 3088 51 1 7399 7401
intro 7402
intro 7403
gen 7404
gen 7405
mp 7395 7396 7406
= 17 408
imp 7408 89
imp 1949 7409
imp 7410 89
imp 7411 89
all 7412
imp 2095 1185
all 7414
all 7415
imp 7416 3625
imp 7417 89
imp 7418 89
imp 1169 7419
imp 7420 89
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
= 5 672
imp 7428 89
imp 6520 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
imp 7427 7434
spec 1272 17 1845
spec 7435 5 7436
mp 7363 7437 1845
= 17 672
imp 7439 89
imp 6520 7440
imp 7441 89
imp 7442 89
all 7443
imp 7416 2114
imp 7445 89
imp 7446 89
imp 1169 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
all 7453
imp 7454 89
imp 3660 1185
all 7456
all 7457
imp 7458 3679
imp 7459 89
imp 7460 89
imp 1169 7461
imp 7462 89
imp 7463 89
all 7464
imp 7465 89
imp 7466 89
all 7467
imp 7468 89
* 664 1
= 5 7470
imp 7471 89
imp 6686 7472
imp 7473 89
imp 7474 89
all 7475
imp 7476 89
imp 7469 7477
spec 1272 127 1845
spec 7478 5 7479
mp 7455 7480 1845
= 4547 1
mp 7439 1845 1845
intro 7483
intro 7484
mp 7441 1845 7485
intro 7486
dne 7487
subst 1571 17 672 7488 4375
= 4547 7470
imp 6542 4389
imp 7491 89
imp 7492 89
imp 1169 7493
imp 7494 89
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
all 7499
imp 7500 89
imp 6686 3088
imp 7501 7502
imp 6559 4415
imp 7504 89
imp 7505 89
imp 1169 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
all 7512
imp 7513 89
imp 7514 119
imp 6570 7515
all 7516
spec 7517 5 1845
spec 7503 1 7518
= 127 669
imp 7520 89
imp 6538 7521
mp 6538 1845 1845
intro 7523
intro 7524
mp 7522 1845 7525
intro 7526
dne 7527
mp 6538 7519 7528
mp 6520 1845 1845
intro 7530
intro 7531
mp 7441 1845 7532
intro 7533
dne 7534
mp 6520 7529 7535
refl 669
law 7537
subst 7490 5 1 7536 7538
subst 7482 672 17 7489 7539
mp 7520 1845 1845
intro 7541
intro 7542
mp 7522 1845 7543
intro 7544
dne 7545
subst 4366 669 17 7540 7546
mp 4365 1845 7547
intro 7548
gen 7549
mp 7444 7481 7550
intro 7551
dne 7552
mp 37 1845 7553
intro 7554
gen 7555
mp 7413 7438 7556
intro 7557
dne 7558
intro 7559
intro 7560
gen 7561
gen 7562
intro 7563
gen 7564
mp 7380 7407 7565
mp 1400 7349 7566
intro 7567
spec 92 5 1845
subst 974 5 1 1845 7569
intro 7570
gen 7571
gen 7572
mp 1371 7568 7573
intro 7574
imp 3878 89
all 7576
spec 442 5 1845
mp 345 7578 1845
= 17 58
imp 7580 89
imp 1287 7581
imp 7582 89
imp 7583 89
all 7584
= 184 664
imp 7586 89
all 7587
imp 7588 89
imp 7589 1185
all 7590
all 7591
* 1030 5
s 7593
= 663 7594
imp 7595 89
all 7596
imp 7597 89
* 1 7594
+ 7599 142
= 17 7600
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
imp 7598 7605
imp 7606 89
imp 7607 89
imp 7592 7608
imp 7609 89
imp 7610 89
imp 1169 7611
imp 7612 89
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
spec 1272 1 1845
spec 1271 5 7620
subst 6746 17 208 1845 1845
mp 7619 7621 7622
= 6468 127
imp 7624 89
all 7625
imp 7626 89
spec 7625 1 1845
* 142 5
= 7629 1
subst 1571 17 58 1845 4375
= 7629 64
refl 358
law 7633
subst 7632 127 6 1845 7634
subst 7630 58 17 7631 7635
mp 359 7628 7636
intro 7637
intro 7638
mp 7580 1845 1845
intro 7640
intro 7641
mp 7582 1845 7642
intro 7643
dne 7644
mp 7580 7639 7645
intro 7646
mp 1287 1845 1845
intro 7648
intro 7649
mp 7582 1845 7650
intro 7651
dne 7652
mp 1287 7647 7653
intro 7654
mp 7583 7655 1845
mp 7627 1845 7656
intro 7657
gen 7658
mp 7585 7623 7659
intro 7660
dne 7661
mp 362 1845 7662
intro 7663
gen 7664
mp 7577 7579 7665
intro 7666
dne 7667
intro 7668
intro 7669
gen 7670
gen 7671
mp 1368 7575 7672
intro 7673
imp 1228 89
all 7675
imp 7676 89
imp 1363 7677
all 7678
imp 1212 89
all 7680
imp 7681 89
ind 1363
spec 7680 51 1845
mp 1330 7684 1845
intro 7685
mp 7682 7683 7686
imp 7374 89
all 7688
imp 7689 89
spec 7688 58 1845
* 664 127
s 7692
+ 7693 1
= 7694 1619
imp 7695 89
all 7696
imp 7697 89
+ 1624 7692
= 17 7699
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
imp 7698 7704
imp 7705 89
imp 7706 89
imp 7352 7707
imp 7708 89
imp 7709 89
imp 1169 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
imp 1262 7718
spec 1359 5 1845
spec 7719 1 7720
mp 1287 7721 1845
mp 1357 7691 7722
intro 7723
mp 7690 1845 7724
intro 7725
gen 7726
mp 1362 1845 7727
intro 7728
dne 7729
intro 7730
gen 7731
mp 7679 7687 7732
mp 1364 7674 7733
intro 7734
* 664 142
s 7736
+ 7737 1
= 7738 1619
imp 7739 89
all 7740
imp 7741 89
+ 1624 7736
= 17 7743
imp 7744 89
all 7745
imp 7746 89
imp 7747 89
imp 7742 7748
imp 7749 89
imp 7750 89
imp 7352 7751
imp 7752 89
imp 7753 89
imp 1169 7754
imp 7755 89
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
all 7760
imp 7761 89
* 874 469
s 7763
+ 7764 1
= 7765 2100
imp 7766 89
all 7767
imp 7768 89
+ 2105 7763
= 17 7770
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
imp 7769 7775
imp 7776 89
imp 7777 89
imp 7416 7778
imp 7779 89
imp 7780 89
imp 1169 7781
imp 7782 89
imp 7783 89
all 7784
imp 7785 89
imp 7786 89
all 7787
imp 7788 89
imp 7777 5333
imp 7790 89
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
all 7795
* 403 17
spec 5353 7797 5378
* 1609 613
s 7799
+ 7800 1
= 7801 3665
imp 7802 89
all 7803
imp 7804 89
+ 3670 7799
= 17 7806
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
imp 7805 7811
imp 7812 89
imp 7813 89
imp 7458 7814
imp 7815 89
imp 7816 89
imp 1169 7817
imp 7818 89
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
imp 3934 1185
all 7826
all 7827
* 2091 620
s 7829
+ 7830 1
= 7831 3939
imp 7832 89
all 7833
imp 7834 89
+ 3944 7829
= 17 7836
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
imp 7835 7841
imp 7842 89
imp 7843 89
imp 7828 7844
imp 7845 89
imp 7846 89
imp 1169 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
= 127 1162
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
imp 1161 7860
imp 7861 89
= 469 1177
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
imp 1176 7867
imp 7868 89
imp 4570 7869
imp 3660 7870
all 7871
all 7872
= 127 7806
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
imp 7805 7878
imp 7879 89
imp 7880 89
imp 7873 7881
imp 7882 89
imp 7883 89
imp 7862 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
spec 7853 5 1845
spec 7887 1 1845
= 267 5145
imp 7892 89
all 7893
imp 7894 89
+ 5150 51
= 142 7896
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
imp 7895 7901
imp 7902 89
spec 5517 51 5518
mp 5496 7904 5520
mp 7903 7905 1845
mp 1169 1845 7906
= 1172 5527
imp 7908 89
all 7909
imp 7910 89
+ 5532 1170
= 613 7912
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
imp 7911 7917
imp 7918 89
spec 5581 58 5585
mp 5545 7920 5594
+ 1660 1
= 7922 5551
imp 7923 89
all 7924
imp 7925 89
+ 5556 1659
= 620 7927
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
imp 7926 7932
imp 7933 89
imp 5630 7934
imp 5615 7935
= 1172 5651
imp 7937 89
all 7938
imp 7939 89
+ 5656 1170
= 791 7941
imp 7942 89
all 7943
imp 7944 89
imp 7945 89
imp 7940 7946
imp 7947 89
imp 800 7948
imp 2219 7949
all 7950
spec 7951 5 1845
spec 7936 1 7952
mp 1447 7953 1845
mp 5328 7954 5858
mp 7919 7921 7955
intro 7956
mp 1447 7957 5902
mp 1184 1845 7958
intro 7959
* 6 17
s 7961
+ 7962 1
= 7963 5907
imp 7964 89
all 7965
imp 7966 89
+ 5912 7961
= 469 7968
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
imp 7967 7973
imp 7974 89
+ 2263 1
= 7976 5956
imp 7977 89
all 7978
imp 7979 89
+ 5961 2262
= 469 7981
imp 7982 89
all 7983
imp 7984 89
imp 7985 89
imp 7980 7986
imp 7987 89
subst 7988 613 1 6177 1845
subst 7975 620 5 5938 7989
mp 1184 1845 7990
intro 7991
mp 5525 7960 7992
intro 7993
dne 7994
intro 7995
intro 7996
gen 7997
gen 7998
mp 7416 1845 7999
mp 7777 8000 1845
intro 8001
mp 7780 7907 8002
intro 8003
mp 7783 7891 8004
intro 8005
mp 7889 7890 8006
intro 8007
intro 8008
mp 7790 1845 6211
intro 8010
dne 8011
mp 5332 8009 8012
intro 8013
mp 7777 1845 1845
intro 8015
intro 8016
mp 7790 1845 8017
intro 8018
dne 8019
mp 7777 8014 8020
intro 8021
mp 7791 8022 1845
mp 7855 1845 8023
intro 8024
gen 8025
mp 7793 1845 8026
intro 8027
dne 8028
mp 7825 1845 8029
intro 8030
gen 8031
mp 7796 7798 8032
intro 8033
dne 8034
intro 8035
mp 1277 1845 6241
intro 8037
dne 8038
mp 780 8036 8039
intro 8040
mp 1276 1845 1845
intro 8042
intro 8043
mp 1277 1845 8044
intro 8045
dne 8046
mp 1276 8041 8047
intro 8048
mp 1278 1845 1845
intro 8050
intro 8051
mp 1280 1845 8052
intro 8053
dne 8054
mp 1278 8049 8055
intro 8056
mp 1169 1845 1845
intro 8058
intro 8059
mp 1280 1845 8060
intro 8061
dne 8062
mp 1169 8057 8063
intro 8064
mp 1281 8065 1845
mp 7789 1845 8066
intro 8067
gen 8068
mp 1283 1845 8069
intro 8070
dne 8071
mp 7762 1845 8072
intro 8073
gen 8074
mp 1286 1845 8075
intro 8076
dne 8077
intro 8078
gen 8079
gen 8080
mp 1360 7735 8081
intro 8082
= 51 1162
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
imp 1161 8088
imp 8089 89
= 51 258
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
imp 256 8095
imp 8096 89
= 51 1177
imp 8098 89
all 8099
imp 8100 89
imp 8101 89
imp 1176 8102
imp 8103 89
imp 8097 8104
imp 250 8105
all 8106
all 8107
imp 8090 89
imp 8108 8109
imp 8110 89
imp 8111 89
imp 8090 8112
imp 8113 89
imp 8114 89
all 8115
imp 8116 89
spec 1328 51 1845
s 986
= 267 8119
imp 8120 89
all 8121
imp 8122 89
* 1 8119
+ 8124 51
= 51 8125
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
imp 8123 8130
imp 8131 89
* 183 51
s 8133
= 7 8134
imp 8135 89
all 8136
imp 8137 89
* 1 8134
+ 8139 5
= 51 8140
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
imp 8138 8145
imp 8146 89
* 287 51
s 8148
= 1172 8149
imp 8150 89
all 8151
imp 8152 89
* 1 8149
+ 8154 1170
= 51 8155
imp 8156 89
all 8157
imp 8158 89
imp 8159 89
imp 8153 8160
imp 8161 89
imp 8147 8162
imp 250 8163
all 8164
all 8165
imp 8132 89
imp 8166 8167
imp 8168 89
imp 8169 89
imp 8132 8170
imp 8171 89
spec 8115 51 1845
+ 266 0
= 8174 8119
spec 8121 0 1845
= 8174 1
= 1 8119
= 8119 1
= 8119 208
spec 56 51 1845
refl 8119
law 8182
subst 8180 986 51 8181 8183
subst 8179 266 2409 2495 8184
subst 8178 8119 2409 8185 8183
+ 1 0
= 8174 8187
refl 8174
law 8189
subst 8188 266 2409 2495 8190
subst 8177 2465 2409 2469 8191
subst 8177 2409 8119 8186 8192
mp 8175 8176 8193
intro 8194
mp 8123 1845 8195
* 0 8119
+ 8197 51
= 51 8198
spec 8127 0 1845
= 1 8198
= 8198 1
= 8198 6296
= 8197 1
* 0 2409
spec 49 2409 1845
= 8197 48
refl 8197
law 8208
subst 8207 8119 2409 8185 8209
subst 8204 8205 0 8206 8210
refl 8198
law 8212
subst 8203 8197 0 8211 8213
subst 8202 6313 51 6323 8214
subst 8201 8198 51 8215 8213
mp 8199 8200 8216
intro 8217
mp 8129 8196 8218
intro 8219
mp 8132 1845 8220
= 184 17
imp 8222 89
all 8223
imp 8224 89
spec 196 5 1845
= 2 17
imp 8227 89
all 8228
imp 8229 89
= 766 0
imp 8231 89
all 8232
imp 8233 89
imp 112 2591
imp 8234 8235
spec 4818 0 4819
spec 8236 5 8237
mp 250 8238 1845
spec 112 5 1845
mp 8230 8239 8240
mp 8225 8226 8241
intro 8242
dne 8243
intro 8244
intro 8245
gen 8246
gen 8247
mp 8166 1845 8248
mp 8132 8249 8220
intro 8250
mp 8169 8221 8251
intro 8252
mp 8172 8173 8253
intro 8254
mp 8117 8118 8255
intro 8256
mp 1330 8083 8257
intro 8258
= 6468 3223
imp 8260 89
all 8261
= 6477 127
imp 8263 89
all 8264
imp 8265 89
+ 3479 1
= 8267 142
imp 8268 89
all 8269
imp 8270 89
subst 1571 17 0 1845 4375
spec 102 142 1845
subst 6496 0 17 8272 8273
intro 8274
= 128 0
imp 8276 89
all 8277
imp 8278 89
spec 1308 17 1845
+ 3488 1
+ 0 142
= 8281 8282
imp 8283 89
all 8284
imp 8285 89
+ 0 5
= 7220 8287
imp 8288 89
all 8289
imp 8290 89
= 143 0
imp 8292 89
all 8293
imp 8294 89
imp 8291 8295
= 3514 18
imp 8297 89
all 8298
imp 8299 89
imp 8300 2306
all 8301
spec 181 17 1845
spec 8302 0 8303
spec 8296 127 8304
= 8267 8282
imp 8306 89
all 8307
imp 8308 89
= 8281 3479
imp 8310 89
all 8311
imp 8312 89
= 3511 3490
imp 8314 89
all 8315
imp 8316 89
+ 3490 1
= 8318 5
imp 8319 89
all 8320
imp 8321 89
= 3511 5
imp 8323 89
all 8324
imp 8325 89
imp 8322 8326
imp 8317 8327
+ 0 127
+ 469 613
+ 8330 1
= 8331 17
imp 8332 89
all 8333
imp 8334 89
= 8331 5
imp 8336 89
all 8337
imp 8338 89
imp 123 8339
imp 8335 8340
all 8341
+ 17 127
spec 140 8343 1845
spec 8342 3223 8344
spec 8328 8329 8345
= 8343 3223
= 3488 1
imp 8348 8326
spec 125 8343 1845
spec 8349 3223 8350
= 1 3479
spec 2426 17 2427
refl 3223
law 8354
subst 8352 3223 8343 8353 8355
mp 8347 8351 8356
mp 8313 8346 8357
= 143 8282
imp 8359 89
all 8360
imp 8361 89
= 8318 469
imp 8363 89
all 8364
imp 8365 89
imp 1954 8322
imp 8366 8367
+ 1724 1
= 8369 17
imp 8370 89
all 8371
imp 8372 89
= 8369 5
imp 8374 89
all 8375
imp 8376 89
imp 123 8377
imp 8373 8378
all 8379
spec 140 3223 1845
spec 8380 127 8381
spec 8368 8329 8382
mp 8271 8383 1845
= 127 8329
imp 4366 1954
spec 125 127 1845
spec 8386 8329 8387
= 1 8282
spec 3 127 1845
refl 8329
law 8391
subst 8389 8329 127 8390 8392
mp 8385 8388 8393
mp 8362 8384 8394
mp 8309 8358 8395
mp 8286 8305 8396
mp 8279 8280 8397
mp 5117 8275 8398
intro 8399
+ 7139 1
= 8401 142
imp 8402 89
all 8403
imp 8404 89
= 8267 7139
imp 8406 89
all 8407
imp 8408 89
* 613 17
= 8318 8410
imp 8411 89
all 8412
imp 8413 89
+ 8410 1
= 8415 5
imp 8416 89
all 8417
imp 8418 89
imp 8419 8322
imp 8414 8420
spec 8380 6468 8381
spec 8421 127 8422
= 3223 6468
= 3479 1
imp 8425 8322
spec 125 3223 1845
spec 8426 6468 8427
= 1 7139
refl 6468
law 8430
subst 8429 6468 3223 1845 8431
mp 8424 8428 8432
mp 8409 8423 8433
* 469 17
+ 8435 1
= 8436 142
imp 8437 89
all 8438
imp 8439 89
= 8401 8435
imp 8441 89
all 8442
imp 8443 89
* 613 127
= 8415 8445
imp 8446 89
all 8447
imp 8448 89
+ 8445 1
= 8450 5
imp 8451 89
all 8452
imp 8453 89
imp 8454 8419
imp 8449 8455
* 620 127
+ 8457 1
= 8458 17
imp 8459 89
all 8460
imp 8461 89
= 8458 5
imp 8463 89
all 8464
imp 8465 89
imp 123 8466
imp 8462 8467
all 8468
spec 140 6468 1845
spec 8469 7629 8470
spec 8456 127 8471
= 1950 469
imp 8473 89
all 8474
imp 8475 89
= 2307 613
imp 8477 89
all 8478
imp 8479 89
* 613 5
= 8415 8481
imp 8482 89
all 8483
imp 8484 89
imp 123 8485
imp 8480 8486
= 4796 620
imp 8488 89
all 8489
imp 8490 89
* 620 17
+ 8492 1
* 620 5
= 8493 8494
imp 8495 89
all 8496
imp 8497 89
imp 123 8498
imp 8491 8499
all 8500
= 4805 127
imp 8502 89
all 8503
imp 8504 89
* 791 17
+ 8506 1
= 8507 163
imp 8508 89
all 8509
imp 8510 89
imp 123 8511
imp 8505 8512
all 8513
all 8514
spec 172 142 1845
spec 8515 142 8516
spec 8501 1 8517
spec 8487 5 8518
spec 107 142 1845
mp 8476 8519 8520
imp 392 384
spec 221 5 1845
spec 8522 1 8523
mp 215 8524 1845
mp 219 8521 8525
mp 8444 8472 8526
= 7629 127
= 8435 1
imp 8529 8454
spec 125 7629 1845
spec 8530 127 8531
mp 8528 8532 1845
mp 8440 8527 8533
mp 8405 8434 8534
mp 8271 8400 8535
mp 8266 1845 8536
intro 8537
= 6488 142
imp 8539 89
all 8540
imp 8541 89
spec 8540 1 1845
+ 142 6477
= 8544 3479
+ 1 8481
= 8546 2425
= 8481 142
imp 8547 8548
+ 1 8492
= 8550 13
= 8492 5
imp 8551 8552
all 8553
spec 46 6477 1845
spec 8554 127 8555
spec 8549 142 8556
+ 469 8481
= 8558 1
+ 8435 6477
+ 8445 8481
= 8561 1
* 469 25
* 613 150
= 8564 1
= 8564 6488
refl 8563
law 8567
subst 8566 25 5 1845 8568
subst 8565 7139 3479 1845 8569
= 1 8564
* 613 128
+ 8445 6488
= 8572 8573
* 620 8
* 620 1
+ 8494 8576
= 8575 8577
all 8578
spec 74 469 1845
spec 8579 17 8580
spec 8574 1 8581
subst 8571 8563 8560 8582 8568
subst 8562 8563 3479 8570 8583
= 8558 8546
= 1 8445
refl 8435
law 8587
subst 8586 8435 142 1845 8588
refl 8544
law 8590
subst 8585 142 8435 8589 8591
subst 8559 8560 3479 8584 8592
mp 8545 8557 8593
mp 8263 8543 8594
intro 8595
mp 8542 1845 8596
intro 8597
gen 8598
mp 122 1845 8599
intro 8600
dne 8601
mp 8266 1845 8602
intro 8603
mp 215 8538 8604
intro 8605
dne 8606
mp 8266 1845 8607
intro 8608
gen 8609
mp 8262 1845 8610
intro 8611
dne 8612
mp 6472 1845 8613
intro 8614
gen 8615
mp 361 1845 8616
intro 8617
dne 8618
intro 8619
intro 8620
gen 8621
gen 8622
gen 8623
mp 1318 8259 8624
intro 8625
mp 1307 3851 1845
mp 112 8627 3856
intro 8628
gen 8629
mp 1309 8626 8630
intro 8631
= 51 1
imp 8633 89
imp 917 8634
spec 204 51 1845
spec 8635 1 8636
mp 917 8637 6386
subst 918 1 51 1845 3728
mp 8633 8638 8639
intro 8640
spec 1299 1 1845
mp 1298 8642 1845
mp 276 8641 8643
intro 8644
intro 8645
gen 8646
mp 1303 8632 8647
intro 8648
spec 1293 1 1845
spec 1292 51 8650
mp 1298 8651 1845
spec 97 1 1845
mp 97 8652 8653
intro 8654
gen 8655
mp 1300 8649 8656
intro 8657
spec 4023 1 4024
imp 207 136
imp 974 8660
spec 957 5 1845
spec 8661 1 8662
mp 948 8663 1845
mp 207 8664 1845
mp 123 8659 8665
spec 956 5 6400
mp 388 8667 1845
mp 950 8668 1845
mp 219 8666 8669
mp 119 1845 8670
intro 8671
subst 278 5 0 1845 4041
subst 119 0 5 8673 1845
intro 8674
= 48 17
imp 8676 89
all 8677
imp 8678 89
spec 943 5 1845
subst 275 1 0 1845 1845
mp 8679 8680 8681
mp 949 8675 8682
subst 918 1 5 8683 3728
mp 119 1845 8684
intro 8685
mp 207 8672 8686
intro 8687
dne 8688
mp 119 1845 8689
intro 8690
subst 3088 0 1 6310 1845
intro 8692
spec 943 1 1845
subst 388 5 0 1845 1845
mp 942 8694 8695
mp 206 8693 8696
mp 119 1845 8697
intro 8698
mp 950 8691 8699
intro 8700
dne 8701
intro 8702
intro 8703
gen 8704
gen 8705
mp 1294 8658 8706
intro 8707
imp 1228 349
all 8709
imp 1289 8710
all 8711
imp 1212 349
all 8713
ind 1289
spec 340 0 1845
subst 349 51 1 7399 8716
intro 8717
gen 8718
mp 8714 8715 8719
= 5 408
imp 8721 89
imp 1949 8722
imp 8723 89
imp 8724 89
all 8725
imp 8726 89
imp 7374 8727
spec 1272 5 1845
spec 8728 1 8729
mp 1228 8730 1845
subst 278 5 1263 1845 4041
= 231 403
imp 8733 89
all 8734
imp 8735 89
= 231 662
imp 8737 89
all 8738
imp 8739 89
= 231 669
imp 8741 89
all 8742
imp 8743 89
imp 349 8744
imp 8740 8745
spec 356 183 1845
spec 8746 1 8747
spec 340 17 1845
mp 8736 8748 8749
imp 1949 349
spec 8751 1 1845
mp 1262 8752 1845
mp 349 8750 8753
subst 349 1263 5 8732 8754
intro 8755
mp 1264 1845 1845
intro 8757
intro 8758
mp 1266 1845 8759
intro 8760
dne 8761
mp 1264 8756 8762
intro 8763
mp 1262 1845 1845
intro 8765
intro 8766
mp 1266 1845 8767
intro 8768
dne 8769
mp 1262 8764 8770
intro 8771
mp 1267 8772 1845
mp 345 1845 8773
intro 8774
gen 8775
mp 1269 8731 8776
intro 8777
dne 8778
intro 8779
gen 8780
intro 8781
gen 8782
mp 8712 8720 8783
mp 1290 8708 8784
intro 8785
imp 7413 89
= 127 672
imp 8788 89
imp 6520 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
= 142 7470
imp 8795 89
imp 6686 8796
imp 8797 89
imp 8798 89
all 8799
imp 8800 89
spec 8799 1 1845
= 142 1162
imp 8803 89
all 8804
imp 8805 89
imp 8806 89
imp 1161 8807
imp 8808 89
= 613 1177
imp 8810 89
all 8811
imp 8812 89
imp 8813 89
imp 1176 8814
imp 8815 89
imp 4604 8816
imp 1447 8817
all 8818
all 8819
imp 8820 4640
imp 8821 89
imp 8822 89
imp 8809 8823
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
spec 6518 17 1845
= 267 4651
imp 8830 89
all 8831
imp 8832 89
+ 4656 51
= 127 8834
imp 8835 89
all 8836
imp 8837 89
imp 8838 89
imp 8833 8839
imp 8840 89
= 1172 4666
imp 8842 89
all 8843
imp 8844 89
+ 4671 1170
= 469 8846
imp 8847 89
all 8848
imp 8849 89
imp 8850 89
imp 8845 8851
imp 8852 89
imp 848 8853
imp 1232 8854
all 8855
all 8856
imp 8857 4562
imp 8858 89
imp 8859 89
imp 8841 8860
imp 8861 89
spec 8826 5 1845
mp 8841 1845 1845
= 7922 4726
imp 8865 89
all 8866
imp 8867 89
+ 4731 1659
= 613 8869
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
imp 8868 8874
imp 8875 89
imp 4724 8876
imp 4711 8877
= 1172 4760
imp 8879 89
all 8880
imp 8881 89
+ 4765 1170
= 620 8883
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
imp 8882 8888
imp 8889 89
imp 629 8890
imp 3660 8891
all 8892
spec 8893 5 1845
spec 8878 1 8894
mp 1613 8895 4824
mp 848 8896 1845
intro 8897
intro 8898
gen 8899
gen 8900
mp 8857 1845 8901
mp 4561 8902 1845
intro 8903
mp 8859 8864 8904
intro 8905
mp 8862 8863 8906
intro 8907
mp 8828 8829 8908
intro 8909
mp 6520 1845 8910
+ 1237 1
= 8912 4842
imp 8913 89
all 8914
imp 8915 89
+ 4847 1236
= 127 8917
imp 8918 89
all 8919
imp 8920 89
imp 8921 89
imp 8916 8922
imp 8923 89
spec 4896 672 4965
mp 4867 8925 1845
+ 1452 1
= 8927 4869
imp 8928 89
all 8929
imp 8930 89
+ 4874 1451
= 142 8932
imp 8933 89
all 8934
imp 8935 89
imp 8936 89
imp 8931 8937
imp 8938 89
imp 5006 8939
imp 4991 8940
imp 1613 8854
all 8942
spec 8943 142 1845
spec 8941 1 8944
mp 4987 8945 5030
mp 4561 8946 1845
mp 8924 8926 8947
mp 8788 8911 8948
intro 8949
mp 8791 8802 8950
intro 8951
mp 8801 1845 8952
intro 8953
gen 8954
mp 4563 4577 8955
intro 8956
dne 8957
intro 8958
mp 1218 1845 5069
intro 8960
dne 8961
mp 897 8959 8962
intro 8963
mp 1217 1845 1845
intro 8965
intro 8966
mp 1218 1845 8967
intro 8968
dne 8969
mp 1217 8964 8970
intro 8971
mp 1219 1845 1845
intro 8973
intro 8974
mp 1221 1845 8975
intro 8976
dne 8977
mp 1219 8972 8978
intro 8979
mp 1221 1845 8060
intro 8981
dne 8982
mp 1169 8980 8983
intro 8984
mp 1222 8985 1845
mp 8794 1845 8986
intro 8987
gen 8988
mp 1224 1845 8989
intro 8990
dne 8991
mp 8787 1845 8992
intro 8993
gen 8994
mp 1227 1845 8995
intro 8996
dne 8997
intro 8998
gen 8999
gen 9000
mp 1273 8786 9001
intro 9002
= 17 51
spec 5143 51 5196
mp 1200 9005 1845
mp 1169 9006 1845
intro 9007
mp 1202 1845 5203
intro 9009
dne 9010
mp 1200 9008 9011
intro 9012
mp 1188 1845 1845
intro 9014
intro 9015
mp 1202 1845 9016
intro 9017
dne 9018
mp 1188 9013 9019
intro 9020
mp 1203 1845 1845
intro 9022
intro 9023
mp 1205 1845 9024
intro 9025
dne 9026
mp 1203 9021 9027
intro 9028
mp 1205 1845 8060
intro 9030
dne 9031
mp 1169 9029 9032
intro 9033
mp 1206 9034 1845
mp 9004 1845 9035
intro 9036
gen 9037
mp 1208 1845 9038
intro 9039
dne 9040
mp 1049 1845 9041
intro 9042
gen 9043
mp 1211 1845 9044
intro 9045
dne 9046
intro 9047
gen 9048
mp 1214 9003 9049
intro 9050
imp 484 1156
all 9052
all 9053
= 7 6
imp 9055 89
all 9056
imp 9057 89
= 7 183
imp 9059 89
all 9060
imp 9061 89
imp 9062 1156
spec 9053 208 1845
spec 9063 1 9064
spec 107 208 1845
mp 9058 9065 9066
gen 9067
intro 9068
all 9063
imp 9053 9070
all 9071
= 7 0
imp 9073 89
all 9074
imp 9075 89
imp 9076 1156
all 9077
ind 9053
spec 196 1 1845
imp 112 201
imp 250 9081
spec 2594 0 2595
spec 9082 1 9083
mp 9076 9084 1845
mp 112 9085 3856
mp 195 9080 9086
intro 9087
dne 9088
intro 9089
gen 9090
mp 9078 9079 9091
spec 969 1 1845
imp 8634 917
imp 349 9094
spec 225 51 1845
spec 9095 1 9096
imp 6301 349
imp 112 9098
spec 225 0 1845
spec 9099 1 9100
mp 112 9101 3856
refl 0
law 9103
subst 206 0 1 1845 9104
mp 206 1845 9105
intro 9106
mp 6301 9102 9107
mp 349 9097 9108
refl 51
law 9110
subst 276 51 1 1845 9111
mp 276 1845 9112
intro 9113
mp 8634 9109 9114
mp 917 9093 9115
mp 925 9116 1845
imp 924 1127
imp 9118 89
imp 9119 89
all 9120
imp 9121 89
imp 524 1156
spec 9123 1 1845
mp 484 9124 1845
mp 917 8637 1845
mp 8633 9126 8639
intro 9127
mp 277 9125 9128
imp 598 89
imp 924 9130
imp 9131 89
imp 9132 89
all 9133
imp 9134 89
spec 9133 1 1845
imp 974 948
imp 6354 9137
spec 978 1 1845
spec 977 5 9139
spec 9138 17 9140
mp 388 9141 1845
mp 6354 9142 1845
mp 275 2711 9143
intro 9144
mp 9119 9136 9145
intro 9146
intro 9147
mp 388 1845 1845
intro 9149
intro 9150
mp 1151 1845 9151
intro 9152
dne 9153
mp 388 9148 9154
intro 9155
mp 1151 1845 2713
intro 9157
dne 9158
mp 924 9156 9159
intro 9160
mp 1152 9161 1845
mp 9135 1845 9162
intro 9163
gen 9164
mp 1154 9129 9165
intro 9166
dne 9167
intro 9168
mp 484 1845 1845
intro 9170
intro 9171
mp 960 1845 9172
intro 9173
dne 9174
mp 484 9169 9175
intro 9176
mp 960 1845 6383
intro 9178
dne 9179
mp 917 9177 9180
intro 9181
mp 961 1845 1845
intro 9183
intro 9184
mp 963 1845 9185
intro 9186
dne 9187
mp 961 9182 9188
intro 9189
mp 963 1845 9151
intro 9191
dne 9192
mp 388 9190 9193
intro 9194
mp 964 9195 1845
mp 9122 1845 9196
intro 9197
gen 9198
mp 966 9117 9199
intro 9200
dne 9201
mp 1155 1845 9202
intro 9203
imp 92 89
imp 924 9205
imp 9206 89
spec 1153 1 1845
spec 92 1 1845
mp 92 2711 9209
intro 9210
mp 9207 9208 9211
intro 9212
mp 1155 1845 9213
intro 9214
mp 925 9204 9215
intro 9216
dne 9217
mp 1155 1845 9218
intro 9219
* 266 1
= 9221 5
imp 9222 89
all 9223
imp 9224 89
imp 9225 89
imp 1150 9226
imp 9227 89
spec 1153 266 1845
mp 1150 1845 1845
spec 102 266 1845
subst 9225 0 1 6310 9231
mp 9225 9230 9232
intro 9233
mp 9228 9229 9234
intro 9235
mp 1155 1845 9236
intro 9237
mp 207 9220 9238
intro 9239
dne 9240
intro 9241
intro 9242
= 7 142
imp 9244 89
all 9245
imp 9246 89
imp 9247 1156
spec 9248 1 1845
imp 136 201
imp 841 9250
spec 2594 5 2595
spec 9251 17 9252
mp 484 9253 1845
spec 5897 17 5898
mp 687 9255 1845
mp 480 9254 9256
mp 524 9249 9257
intro 9258
gen 9259
mp 9053 9243 9260
intro 9261
gen 9262
intro 9263
gen 9264
mp 9072 9092 9265
mp 9054 9069 9266
mp 1157 9051 9267
intro 9268
= 8 51
imp 9270 89
all 9271
imp 9272 89
imp 1143 89
imp 9273 9274
imp 917 9275
all 9276
+ 1766 1
* 266 266
= 9278 9279
imp 9280 89
all 9281
imp 9282 89
= 9278 1000
imp 9284 89
all 9285
imp 9286 89
imp 219 9274
imp 917 9288
all 9289
imp 9290 1150
imp 9287 9291
imp 1139 9292
spec 1134 266 1845
spec 9293 51 9294
= 8174 266
spec 1137 0 1845
refl 266
law 9298
subst 1144 266 2409 2495 9299
subst 8177 2409 266 9300 8192
mp 9296 9297 9301
intro 9302
mp 1139 9295 9303
+ 1766 51
= 9305 9279
spec 9281 51 1845
= 9305 1
+ 51 2410
= 1 9279
= 9279 1
* 2409 2409
= 9312 1
+ 2409 2409
spec 2453 2409 2460
* 51 2409
+ 9316 9316
= 9317 1
+ 2409 9316
= 9319 2451
= 9316 1
+ 986 986
= 9322 1
+ 51 986
= 9324 231
refl 9324
law 9326
subst 9325 986 51 8181 9327
+ 1 986
= 9322 9329
refl 9322
law 9331
subst 9330 986 51 8181 9332
subst 9323 9324 2409 9328 9333
* 51 231
+ 986 55
= 9335 9336
* 51 8
+ 232 55
= 9338 9339
all 9340
spec 74 51 1845
spec 9341 51 9342
spec 9337 51 9343
subst 9321 9322 2409 9334 9344
refl 9319
law 9346
subst 9320 9316 2409 9345 9347
+ 1 9316
= 9317 9349
refl 9317
law 9351
subst 9350 9316 2409 9345 9352
subst 9318 9319 9314 9348 9353
* 2409 1
+ 55 55
= 9355 9356
spec 7192 51 7193
spec 9357 2409 9358
subst 9313 9317 9314 9354 9359
subst 9313 9314 9309 9315 9360
* 2409 266
= 9362 9355
refl 9362
law 9364
subst 9363 266 2409 2495 9365
* 1 266
= 9279 9367
refl 9279
law 9369
subst 9368 266 2409 2495 9370
subst 9311 9362 9312 9366 9371
subst 9311 9312 9309 9361 9372
subst 9310 9279 9309 9373 9370
+ 2410 51
= 9375 1
+ 51 2450
= 9377 231
refl 9377
law 9379
subst 9378 2450 2410 2461 9380
+ 2410 1
+ 51 2451
= 9382 9383
spec 2458 2409 2459
spec 9384 51 9385
subst 9376 9377 9309 9381 9386
= 9305 6296
refl 9305
law 9389
subst 9388 1766 2410 2500 9390
subst 9308 9375 9309 9387 9391
subst 9308 9309 9279 9374 9392
mp 9306 9307 9393
intro 9394
mp 9283 9304 9395
spec 1900 1 1901
spec 1899 51 9397
mp 917 9398 1845
mp 9273 9399 1845
mp 1890 1891 9400
intro 9401
intro 9402
intro 9403
gen 9404
mp 9277 9396 9405
mp 1150 9269 9406
intro 9407
= 1006 142
imp 9409 89
all 9410
imp 9411 89
= 663 1000
imp 9413 89
all 9414
imp 9415 89
imp 9416 89
imp 9412 9417
imp 9418 89
imp 9419 123
all 9420
imp 9421 1127
imp 917 9422
all 9423
imp 9424 89
imp 271 9425
imp 9426 89
imp 284 9427
imp 9427 284
imp 9429 89
imp 9428 9430
spec 1125 5 1845
mp 9429 1845 1845
intro 9433
intro 9434
mp 9431 9432 9435
intro 9436
dne 9437
mp 271 1845 1845
imp 384 9130
imp 917 9440
spec 9441 1 1845
mp 917 9442 1845
imp 2591 89
imp 9444 384
spec 996 5 1845
spec 9445 1 9446
imp 9419 89
all 9448
spec 1047 17 1845
= 663 142
imp 9451 89
all 9452
imp 9453 89
spec 196 127 1845
* 403 403
+ 9456 1
= 9457 142
imp 9458 89
all 9459
imp 9460 89
= 663 9456
imp 9462 89
all 9463
imp 9464 89
* 662 662
= 2172 9466
imp 9467 89
all 9468
imp 9469 89
+ 9466 1
= 9471 5
imp 9472 89
all 9473
imp 9474 89
= 2172 5
imp 9476 89
all 9477
imp 9478 89
imp 9475 9479
imp 9470 9480
= 2187 17
imp 9482 89
all 9483
imp 9484 89
= 2187 5
imp 9486 89
all 9487
imp 9488 89
imp 123 9489
imp 9485 9490
all 9491
* 183 183
spec 140 403 1845
spec 9492 9493 9494
spec 9481 127 9495
mp 9465 9496 1845
= 9457 444
imp 9498 89
all 9499
imp 9500 89
= 9471 1091
imp 9502 89
all 9503
imp 9504 89
= 1092 5
imp 9506 89
all 9507
imp 9508 89
imp 9509 9475
imp 9505 9510
* 664 664
+ 9512 1
= 9513 17
imp 9514 89
all 9515
imp 9516 89
= 9513 5
imp 9518 89
all 9519
imp 9520 89
imp 123 9521
imp 9517 9522
all 9523
* 1 1
spec 140 9493 1845
spec 9524 9525 9526
spec 9511 127 9527
= 9471 69
imp 9529 89
all 9530
imp 9531 89
imp 2615 9532
imp 4815 9533
= 2172 127
imp 9535 89
all 9536
imp 9537 89
+ 4547 1
= 9539 163
imp 9540 89
all 9541
imp 9542 89
imp 123 9543
imp 9538 9544
all 9545
= 2187 127
imp 9547 89
all 9548
imp 9549 89
* 874 17
+ 9551 1
= 9552 163
imp 9553 89
all 9554
imp 9555 89
imp 123 9556
imp 9550 9557
all 9558
all 9559
spec 172 183 1845
spec 9560 1 9561
spec 9546 183 9562
spec 9534 1 9563
imp 136 2615
imp 1064 9565
= 2172 17
imp 9567 89
all 9568
imp 9569 89
imp 123 9479
imp 9570 9571
all 9572
spec 140 183 1845
spec 9573 5 9574
spec 9566 1 9575
mp 2587 9576 1845
= 1006 469
imp 9578 89
all 9579
imp 9580 89
= 2172 1000
imp 9582 89
all 9583
imp 9584 89
imp 9585 89
imp 9581 9586
imp 9587 89
imp 9588 136
spec 9589 1 1845
mp 9419 9590 1845
mp 123 9577 9591
mp 2591 9564 9592
mp 2591 9593 9592
mp 9501 9528 9594
mp 9412 1845 1845
intro 9596
intro 9597
mp 9418 1845 9598
intro 9599
dne 9600
mp 9412 9595 9601
mp 9461 9497 9602
mp 9454 9455 9603
mp 89 1845 9604
intro 9605
gen 9606
mp 9449 9450 9607
intro 9608
dne 9609
intro 9610
mp 994 9447 9611
mp 219 9443 9612
mp 275 9613 1845
intro 9614
intro 9615
intro 9616
gen 9617
mp 9424 9439 9618
intro 9619
mp 9427 9438 9620
intro 9621
intro 9622
intro 9623
gen 9624
gen 9625
mp 1135 9408 9626
intro 9627
mp 917 1845 6386
imp 1107 89
all 9630
spec 1047 5 1845
imp 2591 925
imp 1570 9633
imp 974 9634
spec 1059 5 1845
spec 9635 17 9636
mp 6354 9637 1845
mp 271 9638 1845
= 766 183
imp 9640 89
all 9641
imp 9642 89
imp 201 2591
imp 9643 9644
spec 4818 208 4819
spec 9645 17 9646
imp 136 5896
spec 190 5 1845
spec 9648 1 9649
imp 9419 136
spec 9651 1 1845
mp 1107 9652 1845
mp 123 9650 9653
mp 188 9647 9654
imp 9419 9247
spec 1089 17 1845
mp 1570 1845 1845
intro 9658
intro 9659
mp 1576 1845 9660
intro 9661
dne 9662
mp 1570 9657 9663
spec 9656 1 9664
mp 1107 9665 1845
mp 524 9655 9666
mp 841 9639 9667
mp 1577 9668 1845
mp 89 1845 9669
intro 9670
gen 9671
mp 9631 9632 9672
intro 9673
dne 9674
intro 9675
intro 9676
intro 9677
gen 9678
mp 1117 9629 9679
intro 9680
intro 9681
mp 1121 1845 9682
mp 917 9093 1845
mp 925 9684 1845
imp 9588 123
all 9686
imp 9687 9130
imp 917 9688
spec 9689 1 1845
imp 5117 89
spec 953 1 1845
spec 952 17 9692
= 64 17
spec 273 5 1845
* 5 17
= 9696 1
= 1 69
= 70 7116
spec 66 5 1845
spec 9699 1 9700
refl 59
law 9702
subst 9698 59 64 9701 9703
subst 9697 59 17 1845 9704
mp 9694 9695 9705
intro 9706
mp 275 9693 9707
= 0 17
spec 6302 17 6303
spec 6372 17 6377
mp 6370 9711 6379
mp 1570 9712 1845
mp 594 9710 9713
mp 9709 9714 8272
intro 9715
mp 9691 9708 9716
mp 206 9717 9105
intro 9718
mp 6301 9102 9719
mp 349 9097 9720
= 5 17
imp 2591 5888
spec 204 5 1845
spec 9723 17 9724
mp 841 9725 1845
= 70 17
spec 53 5 1845
subst 9727 51 1 8639 9728
subst 9698 59 5 9729 9703
subst 3088 59 17 1845 9730
mp 9722 9726 9731
intro 9732
mp 276 9733 9112
intro 9734
mp 8634 9721 9735
mp 917 9690 9736
= 1092 142
imp 9738 89
all 9739
imp 9740 89
* 127 127
+ 9742 1
= 9743 469
imp 9744 89
all 9745
imp 9746 89
imp 9747 9589
= 1092 613
imp 9749 89
all 9750
imp 9751 89
= 1006 613
imp 9753 89
all 9754
imp 9755 89
= 2187 1000
imp 9757 89
all 9758
imp 9759 89
imp 9760 89
imp 9756 9761
imp 9762 89
imp 9763 123
imp 9752 9764
all 9765
spec 1111 127 1845
spec 9766 5 9767
spec 9748 1 9768
+ 453 1
= 9770 142
imp 9771 89
all 9772
imp 9773 89
= 1092 453
imp 9775 89
all 9776
imp 9777 89
* 142 127
= 9743 9779
imp 9780 89
all 9781
imp 9782 89
+ 9779 1
= 9784 5
imp 9785 89
all 9786
imp 9787 89
= 9743 5
imp 9789 89
all 9790
imp 9791 89
imp 9788 9792
imp 9783 9793
* 142 142
+ 9795 1
= 9796 17
imp 9797 89
all 9798
imp 9799 89
= 9796 5
imp 9801 89
all 9802
imp 9803 89
imp 123 9804
imp 9800 9805
all 9806
spec 140 444 1845
spec 9807 69 9808
spec 9794 127 9809
= 25 17
imp 9811 89
all 9812
imp 9813 89
= 128 142
imp 9815 89
all 9816
imp 9817 89
= 9743 7629
imp 9819 89
all 9820
imp 9821 89
imp 136 9822
imp 9818 9823
= 143 469
imp 9825 89
all 9826
imp 9827 89
= 162 7139
imp 9829 89
all 9830
imp 9831 89
imp 123 9832
imp 9828 9833
all 9834
= 1950 127
imp 9836 89
all 9837
imp 9838 89
= 8436 163
imp 9840 89
all 9841
imp 9842 89
imp 123 9843
imp 9839 9844
all 9845
all 9846
spec 172 5 1845
spec 9847 17 9848
spec 9835 5 9849
spec 9824 5 9850
imp 132 89
imp 736 89
imp 9853 468
spec 221 17 1845
spec 9854 5 9855
mp 9852 9856 1845
mp 480 9851 9857
spec 107 5 1845
mp 9814 9858 9859
mp 9778 9810 9860
= 69 127
= 453 1
imp 9863 9788
spec 125 69 1845
spec 9864 127 9865
mp 9862 9866 1845
mp 9774 9861 9867
mp 9741 9769 9868
mp 9419 9869 1845
intro 9870
gen 9871
mp 9421 9737 9872
mp 275 9873 9707
mp 89 1845 9874
intro 9875
all 9651
spec 9689 5 1845
mp 271 9878 1845
= 9743 142
imp 9880 89
all 9881
imp 9882 89
= 9796 469
imp 9884 89
all 9885
imp 9886 89
imp 9588 736
imp 9887 9888
spec 9766 17 9767
spec 9889 1 9890
= 9743 453
imp 9892 89
all 9893
imp 9894 89
= 9796 9779
imp 9896 89
all 9897
imp 9898 89
imp 9788 9804
imp 9899 9900
* 469 469
+ 9902 1
= 9903 17
imp 9904 89
all 9905
imp 9906 89
= 9903 5
imp 9908 89
all 9909
imp 9910 89
imp 123 9911
imp 9907 9912
all 9913
spec 140 1091 1845
spec 9914 69 9915
spec 9901 127 9916
= 128 127
imp 9918 89
all 9919
imp 9920 89
= 143 142
imp 9922 89
all 9923
imp 9924 89
= 9796 7629
imp 9926 89
all 9927
imp 9928 89
imp 736 9929
imp 9925 9930
= 8436 7139
imp 9932 89
all 9933
imp 9934 89
imp 123 9935
imp 8476 9936
all 9937
= 2307 127
imp 9939 89
all 9940
imp 9941 89
= 8415 163
imp 9943 89
all 9944
imp 9945 89
imp 123 9946
imp 9942 9947
all 9948
all 9949
spec 172 17 1845
spec 9950 17 9951
spec 9938 17 9952
spec 9931 5 9953
spec 107 17 1845
mp 9921 9954 9955
mp 132 9956 1845
mp 9895 9917 9957
mp 9774 9958 9867
mp 9883 9891 9959
mp 9419 9960 1845
intro 9961
gen 9962
mp 9877 9879 9963
mp 6354 9964 1845
mp 89 1845 9965
intro 9966
mp 215 9876 9967
intro 9968
dne 9969
mp 89 1845 9970
intro 9971
gen 9972
mp 387 1845 9973
intro 9974
dne 9975
intro 9976
mp 484 9977 9175
intro 9978
mp 917 9979 9180
intro 9980
mp 961 9981 9188
intro 9982
mp 388 9983 9193
intro 9984
mp 964 9985 1845
mp 89 1845 9986
intro 9987
gen 9988
mp 966 9685 9989
intro 9990
dne 9991
intro 9992
dne 9993
intro 9994
mp 1117 1845 1845
intro 9996
intro 9997
mp 1119 1845 9998
intro 9999
dne 10000
mp 1117 9995 10001
intro 10002
mp 1119 1845 6383
intro 10004
dne 10005
mp 917 10003 10006
intro 10007
mp 1120 10008 1845
intro 10009
mp 1122 9683 10010
intro 10011
gen 10012
mp 1126 9628 10013
intro 10014
spec 996 1 1845
spec 995 5 10016
= 766 127
imp 10018 89
all 10019
imp 10020 89
spec 196 17 1845
+ 1000 1
= 10023 127
imp 10024 89
all 10025
imp 10026 89
= 663 9493
imp 10028 89
all 10029
imp 10030 89
+ 9493 1
= 10032 5
imp 10033 89
all 10034
imp 10035 89
imp 10036 2615
imp 10031 10037
* 208 208
spec 9573 10039 9574
spec 10038 17 10040
mp 1104 1845 1845
intro 10042
intro 10043
mp 1106 1845 10044
intro 10045
dne 10046
mp 1104 10041 10047
= 10023 1091
imp 10049 89
all 10050
imp 10051 89
= 10032 9742
imp 10053 89
all 10054
imp 10055 89
imp 9792 10036
imp 10056 10057
= 9457 17
imp 10059 89
all 10060
imp 10061 89
= 9457 5
imp 10063 89
all 10064
imp 10065 89
imp 123 10066
imp 10062 10067
all 10068
spec 140 10039 1845
spec 10069 444 10070
spec 10058 17 10071
= 10032 163
imp 10073 89
all 10074
imp 10075 89
imp 201 10076
imp 841 10077
= 766 142
imp 10079 89
all 10080
imp 10081 89
+ 7797 1
= 10083 7629
imp 10084 89
all 10085
imp 10086 89
imp 123 10087
imp 10082 10088
all 10089
* 662 17
+ 10091 1
= 10092 163
imp 10093 89
all 10094
imp 10095 89
imp 123 10096
imp 1064 10097
all 10098
all 10099
spec 172 208 1845
spec 10100 5 10101
spec 10090 208 10102
spec 10078 5 10103
mp 484 10104 1845
mp 484 10105 1845
mp 10052 10072 10106
mp 1096 10107 1845
mp 10027 10048 10108
mp 10021 10022 10109
intro 10110
mp 959 10017 10111
intro 10112
intro 10113
gen 10114
gen 10115
gen 10116
mp 1112 10015 10117
intro 10118
imp 1107 524
imp 1570 10120
spec 1086 5 1845
spec 10121 1 10122
mp 271 10123 1845
mp 1025 10124 1845
intro 10125
gen 10126
intro 10127
gen 10128
mp 1090 10119 10129
intro 10130
= 1092 17
imp 10132 89
all 10133
imp 10134 89
= 184 1091
imp 10136 89
all 10137
imp 10138 89
= 766 9742
imp 10140 89
all 10141
imp 10142 89
imp 9792 2591
imp 10143 10144
spec 4818 444 4819
spec 10145 5 10146
spec 1082 5 1845
mp 271 10148 1845
mp 10139 10147 10149
= 1092 444
imp 10151 89
all 10152
imp 10153 89
= 9743 1091
imp 10155 89
all 10156
imp 10157 89
imp 9509 9792
imp 10158 10159
spec 9807 9525 9808
spec 10160 5 10161
= 9743 69
imp 10163 89
all 10164
imp 10165 89
imp 136 10166
imp 132 10167
spec 9847 1 9848
spec 170 5 10169
spec 10168 1 10170
mp 123 10171 1845
mp 123 10172 1845
mp 10154 10162 10173
mp 1018 1845 1845
intro 10175
intro 10176
mp 1024 1845 10177
intro 10178
dne 10179
mp 1018 10174 10180
mp 10135 10150 10181
mp 8225 8226 10182
intro 10183
mp 215 4037 10184
intro 10185
intro 10186
gen 10187
gen 10188
mp 1087 10131 10189
intro 10190
+ 233 1
= 10192 444
imp 10193 89
all 10194
imp 10195 89
= 7 233
imp 10197 89
all 10198
imp 10199 89
= 184 4651
imp 10201 89
all 10202
imp 10203 89
+ 4651 1
= 10205 5
imp 10206 89
all 10207
imp 10208 89
imp 10209 201
imp 10204 10210
s 55
spec 2594 10212 2595
spec 10211 9525 10213
= 208 10212
imp 3749 201
spec 125 208 1845
spec 10216 10212 10217
= 1 233
= 233 1
spec 15 1 1845
spec 14 51 10221
= 1 6320
s 8187
= 6415 208
add0 1
law 10226
refl 10224
law 10228
subst 10225 8187 1 10227 10229
addS 1 0
law 10231
subst 6321 10224 208 10230 10232
refl 6296
law 10234
subst 10223 6296 208 10233 10235
= 233 208
refl 10212
law 10238
subst 10237 55 1 7181 10239
subst 10220 208 6296 10236 10240
subst 10220 6296 231 10222 10241
subst 10219 10212 231 10242 10239
subst 3749 6296 231 10222 10236
subst 3749 231 10212 10243 10244
mp 10215 10218 10245
mp 10200 10214 10246
= 10205 1091
imp 10248 89
all 10249
imp 10250 89
imp 9509 10209
imp 10251 10252
+ 5145 1
= 10254 17
imp 10255 89
all 10256
imp 10257 89
= 10254 5
imp 10259 89
all 10260
imp 10261 89
imp 123 10262
imp 10258 10263
all 10264
spec 140 10212 1845
spec 10265 9525 10266
spec 10253 9525 10267
= 10205 69
imp 10269 89
all 10270
imp 10271 89
imp 123 10272
imp 345 10273
imp 271 10274
= 10205 163
imp 10276 89
all 10277
imp 10278 89
imp 123 10279
imp 345 10280
imp 1570 10281
all 10282
all 10283
spec 1076 51 1845
spec 10284 1 10285
spec 10283 1 10286
spec 10275 1 10287
mp 917 10288 1845
mp 917 6380 1845
mp 349 10289 10290
spec 107 1 1845
mp 107 10291 10292
mp 10196 10268 10293
= 9525 9525
= 444 1
imp 10296 9509
spec 125 9525 1845
spec 10297 9525 10298
refl 9525
law 10300
mp 10295 10299 10301
mp 1010 10294 10302
mp 10196 10247 10303
intro 10304
gen 10305
mp 1083 10191 10306
intro 10307
= 1066 10091
imp 10309 89
all 10310
imp 10311 89
* 469 127
s 10313
+ 10314 1
= 10315 7692
imp 10316 89
all 10317
imp 10318 89
+ 7692 1
= 10320 5
imp 10321 89
all 10322
imp 10323 89
= 10315 5
imp 10325 89
all 10326
imp 10327 89
imp 10324 10328
imp 10319 10329
* 613 142
s 10331
+ 10332 1
= 10333 17
imp 10334 89
all 10335
imp 10336 89
= 10333 5
imp 10338 89
all 10339
imp 10340 89
imp 123 10341
imp 10337 10342
all 10343
s 163
spec 140 10345 1845
spec 10344 1659 10346
spec 10330 70 10347
+ 161 51
+ 10349 1
= 10350 10091
imp 10351 89
all 10352
imp 10353 89
= 1066 10349
imp 10355 89
all 10356
imp 10357 89
+ 10313 51
= 10315 10359
imp 10360 89
all 10361
imp 10362 89
+ 10359 1
= 10364 5
imp 10365 89
all 10366
imp 10367 89
imp 10368 10328
imp 10363 10369
+ 163 51
spec 10344 10371 10346
spec 10370 1659 10372
= 10345 10371
= 1065 1
imp 10375 10328
spec 125 10345 1845
spec 10376 10371 10377
+ 51 7143
= 1 10349
= 10349 1
+ 7143 51
* 17 142
+ 10383 1
+ 1 10383
= 10384 10385
spec 15 7143 1845
spec 10386 51 10387
= 10349 6296
= 6468 7117
spec 66 127 1845
spec 10390 5 10391
refl 10371
law 10393
subst 10389 163 7143 10392 10394
subst 10381 10382 10379 10388 10395
subst 10380 10371 10379 10396 10394
s 7143
+ 10383 51
= 1 10399
= 10399 1
+ 7143 0
s 10402
+ 10383 0
s 10404
= 10405 208
add0 7143
law 10407
refl 10403
law 10409
subst 10406 10402 7143 10408 10410
addS 7143 0
law 10412
subst 10401 10403 10398 10411 10413
refl 10382
law 10415
subst 10400 10382 10398 10414 10416
= 1065 208
refl 10345
law 10419
subst 10418 163 7143 10392 10420
subst 10375 10398 10382 10417 10421
subst 10375 10382 10379 10388 10422
subst 10375 10379 10371 10397 10423
mp 10374 10378 10424
mp 10358 10373 10425
+ 161 17
+ 10427 1
= 10428 10091
imp 10429 89
all 10430
imp 10431 89
= 10350 10427
imp 10433 89
all 10434
imp 10435 89
+ 10313 127
= 10364 10437
imp 10438 89
all 10439
imp 10440 89
+ 10437 1
= 10442 5
imp 10443 89
all 10444
imp 10445 89
imp 10446 10368
imp 10441 10447
+ 10331 51
+ 10449 1
= 10450 17
imp 10451 89
all 10452
imp 10453 89
= 10450 5
imp 10455 89
all 10456
imp 10457 89
imp 123 10458
imp 10454 10459
all 10460
+ 163 5
spec 140 10371 1845
spec 10461 10462 10463
spec 10448 1659 10464
= 162 161
imp 10466 89
all 10467
imp 10468 89
+ 10313 1
= 10470 10313
imp 10471 89
all 10472
imp 10473 89
+ 10313 5
= 10364 10475
imp 10476 89
all 10477
imp 10478 89
imp 349 10479
imp 10474 10480
+ 10331 1
= 10482 10331
imp 10483 89
all 10484
imp 10485 89
+ 10331 17
+ 10487 1
+ 10331 5
= 10488 10489
imp 10490 89
all 10491
imp 10492 89
imp 123 10493
imp 10486 10494
all 10495
* 620 469
+ 10497 1
= 10498 127
imp 10499 89
all 10500
imp 10501 89
+ 10497 17
+ 10503 1
= 10504 150
imp 10505 89
all 10506
imp 10507 89
imp 123 10508
imp 10502 10509
all 10510
all 10511
spec 159 163 1845
spec 10512 163 10513
spec 10496 51 10514
spec 10481 5 10515
spec 107 163 1845
mp 10469 10516 10517
mp 345 10518 1845
mp 10436 10465 10519
= 10462 1659
= 10427 1
imp 10522 10446
spec 125 10462 1845
spec 10523 1659 10524
+ 5 7143
= 1 10091
= 10091 1
* 2404 5
* 2507 17
= 10530 1
+ 232 163
+ 4650 161
= 10533 1
+ 5 163
+ 17 161
= 10536 25
refl 10535
law 10538
subst 10537 163 7143 10392 10539
+ 1 161
= 10533 10541
spec 56 5 1845
refl 10532
law 10544
subst 10542 232 5 10543 10545
subst 10534 10535 10526 10540 10546
* 2507 1
+ 55 6468
= 10548 10549
spec 7192 127 7193
spec 10550 5 10551
subst 10531 10532 10526 10547 10552
= 10091 7116
refl 1659
law 10555
subst 10554 403 2404 3588 10556
subst 10528 10529 10526 10553 10557
subst 10527 1659 10526 10558 10556
+ 7143 5
spec 10386 5 10387
= 10427 42
refl 10462
law 10563
subst 10562 163 7143 10392 10564
subst 10522 10560 10526 10561 10565
subst 10522 10526 1659 10559 10566
mp 10521 10525 10567
mp 10432 10520 10568
mp 10354 10426 10569
mp 10312 10348 10570
= 2172 142
imp 10572 89
all 10573
imp 10574 89
= 10320 7629
imp 10576 89
all 10577
imp 10578 89
imp 136 10579
imp 10575 10580
= 2187 469
imp 10582 89
all 10583
imp 10584 89
= 9552 7139
imp 10586 89
all 10587
imp 10588 89
imp 123 10589
imp 10585 10590
all 10591
= 2223 127
imp 10593 89
all 10594
imp 10595 89
* 1609 17
+ 10597 1
= 10598 163
imp 10599 89
all 10600
imp 10601 89
imp 123 10602
imp 10596 10603
all 10604
all 10605
spec 172 403 1845
spec 10606 17 10607
spec 10592 5 10608
spec 10581 1 10609
mp 1064 10610 1845
mp 123 10611 1845
mp 10096 10571 10612
intro 10613
intro 10614
intro 10615
gen 10616
gen 10617
gen 10618
gen 10619
mp 1077 10308 10620
intro 10621
imp 9004 89
imp 5888 925
imp 10623 10624
imp 974 10625
spec 1054 5 1845
spec 10626 1 10627
mp 948 10628 1845
= 51 5
spec 8635 5 8636
mp 271 10631 1845
subst 278 5 51 1845 4041
mp 10630 10632 10633
intro 10634
mp 1050 10629 10635
spec 9723 1 9724
mp 201 10637 1845
mp 202 10636 10638
intro 10639
intro 10640
intro 10641
gen 10642
gen 10643
mp 1060 10622 10644
intro 10645
mp 921 1845 1845
intro 10647
intro 10648
mp 923 1845 10649
intro 10650
dne 10651
spec 920 5 10652
mp 948 10653 1845
mp 1050 10654 1845
mp 119 1845 10655
intro 10656
intro 10657
intro 10658
intro 10659
gen 10660
gen 10661
mp 1055 10646 10662
intro 10663
= 1006 183
imp 10665 89
all 10666
imp 10667 89
= 5541 1000
imp 10669 89
all 10670
imp 10671 89
imp 10672 89
imp 10668 10673
imp 10674 89
imp 10675 89
all 10676
imp 10677 89
imp 1047 10678
all 10679
= 1006 0
imp 10681 89
all 10682
imp 10683 89
= 231 1000
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
imp 10684 10689
imp 10690 89
imp 10691 89
all 10692
imp 10693 89
ind 1047
spec 10692 0 1845
mp 993 10696 1845
intro 10697
mp 10694 10695 10698
= 1006 662
imp 10700 89
all 10701
imp 10702 89
= 2051 1000
imp 10704 89
all 10705
imp 10706 89
imp 10707 89
imp 10703 10708
imp 10709 89
imp 10710 89
all 10711
imp 10712 89
imp 1107 10713
spec 1043 5 1845
spec 10714 1 10715
mp 1025 10716 1845
mp 1041 1845 10717
intro 10718
gen 10719
mp 1046 1845 10720
intro 10721
dne 10722
intro 10723
gen 10724
mp 10680 10699 10725
mp 1048 10664 10726
intro 10727
= 10023 183
imp 10729 89
all 10730
imp 10731 89
* 285 285
= 5541 10733
imp 10734 89
all 10735
imp 10736 89
imp 10737 89
imp 10732 10738
imp 10739 89
spec 1039 208 1845
* 287 287
= 7 10742
imp 10743 89
all 10744
imp 10745 89
imp 10746 89
imp 10036 10747
imp 10748 89
= 8 9493
imp 10750 89
all 10751
imp 10752 89
= 1000 1
imp 10753 10754
imp 10036 10755
spec 229 10039 1845
spec 10756 6 10757
= 1031 5
imp 10759 89
all 10760
imp 10761 89
imp 10762 89
imp 10763 2042
spec 996 6 1845
spec 10764 10039 10765
mp 10673 10766 1845
mp 10732 10758 10767
mp 1022 1845 1845
intro 10769
intro 10770
mp 1024 1845 10771
intro 10772
dne 10773
mp 1022 10768 10774
spec 1013 208 1845
subst 10749 10039 6 10775 10776
mp 10740 10741 10777
intro 10778
mp 1041 1845 10779
intro 10780
spec 1039 1 1845
imp 136 9509
imp 1096 10783
= 9743 17
imp 10785 89
all 10786
imp 10787 89
imp 123 9792
imp 10788 10789
all 10790
spec 140 9525 1845
spec 10791 5 10792
spec 10784 6 10793
mp 1018 10794 10180
mp 3736 10795 3747
mp 10668 1845 10796
mp 10672 10797 1845
intro 10798
mp 10675 10782 10799
intro 10800
mp 1041 1845 10801
intro 10802
mp 10673 10781 10803
intro 10804
dne 10805
intro 10806
gen 10807
gen 10808
mp 1044 10728 10809
intro 10810
spec 107 9525 1845
mp 1010 1845 10812
spec 1004 1 1845
mp 1004 10813 10814
intro 10815
gen 10816
mp 1014 10811 10817
intro 10818
s 9525
+ 1 1
+ 10820 10821
= 10822 10039
spec 1002 10821 1845
+ 5 5
+ 998 10825
= 10826 1
+ 1 9525
+ 1 10828
+ 51 10829
= 1 1000
* 231 231
* 2454 2454
= 10833 1
+ 231 10828
spec 2458 1 2459
spec 2457 10828 10836
* 1 231
+ 9335 10838
* 51 2454
* 5 2454
+ 10840 10841
= 10842 1
+ 231 10838
+ 2454 10841
= 10845 2455
= 10841 1
+ 52 9525
+ 7261 444
+ 1 444
= 10849 10850
refl 10848
law 10852
subst 10851 52 1 7279 10853
spec 7286 1 7287
subst 10847 10848 10828 10854 10855
refl 10844
law 10857
subst 10846 10838 10828 10856 10858
+ 1 10841
= 10842 10860
= 10840 1
+ 986 232
= 10863 1
+ 51 55
+ 51 232
= 10866 231
refl 10865
law 10868
subst 10867 55 1 7181 10869
+ 1 232
= 10863 10871
refl 9336
law 10873
subst 10872 986 51 8181 10874
subst 10864 10865 231 10870 10875
spec 9337 1 9343
subst 10862 9336 231 10876 10877
refl 10839
law 10879
subst 10861 9335 231 10878 10880
subst 10843 10844 10835 10859 10881
spec 7192 1 7193
spec 7191 231 10883
subst 10834 10839 10835 10882 10884
subst 10834 10835 10830 10837 10885
* 231 208
* 2454 6
= 10888 7189
refl 10887
law 10890
subst 10889 208 231 10244 10891
* 1 6
= 1000 10893
refl 10039
law 10895
subst 10894 208 231 10244 10896
subst 10754 10887 10832 10892 10897
subst 10754 10832 10830 10886 10898
subst 10831 10039 10830 10899 10896
+ 51 9525
+ 10901 10821
+ 51 444
+ 10903 10825
= 10904 1
+ 9525 10821
+ 51 10906
+ 444 10825
+ 51 10908
= 10909 231
= 10908 1
+ 9525 1
+ 1 10912
+ 444 5
+ 5 10914
= 10915 8
= 1006 10850
spec 15 9525 1845
spec 10917 1 10918
refl 10913
law 10920
subst 10916 10912 10828 10919 10921
+ 444 8
+ 5 1006
= 10923 10924
+ 1091 8
+ 5 1092
= 10926 10927
all 10928
spec 34 9525 1845
spec 10929 1 10930
spec 10925 1 10931
subst 10911 10913 10829 10922 10932
refl 10907
law 10934
subst 10910 10906 10829 10933 10935
+ 10903 1
+ 51 1006
= 10937 10938
spec 2458 9525 2459
spec 10939 10821 10940
subst 10905 10907 10830 10936 10941
+ 1 10825
= 10826 10943
= 998 1
+ 9525 51
spec 10917 51 10918
+ 444 51
= 1 10948
= 10948 1
+ 9525 0
s 10951
+ 444 0
s 10953
= 10954 208
add0 9525
law 10956
refl 10952
law 10958
subst 10955 10951 9525 10957 10959
addS 9525 0
law 10961
subst 10950 10952 10820 10960 10962
refl 10946
law 10964
subst 10949 10946 10820 10963 10965
subst 10945 10946 10901 10947 10966
refl 10822
law 10968
subst 10944 10820 10901 10967 10969
subst 10827 10902 10830 10942 10970
subst 10827 10830 10039 10900 10971
mp 10823 10824 10972
intro 10973
gen 10974
mp 1005 10819 10975
intro 10976
imp 219 89
spec 660 1 1845
spec 659 5 10979
mp 10978 10980 1845
mp 201 1845 10981
intro 10982
dne 10983
intro 10984
gen 10985
gen 10986
mp 997 10977 10987
intro 10988
+ 980 0
= 10990 0
spec 983 0 1845
= 10990 1
+ 0 0
add0 0
law 10995
= 10990 8187
mul0 0
law 10998
refl 10990
law 11000
subst 10997 980 0 10999 11001
subst 10993 10994 0 10996 11002
mp 10991 10992 11003
intro 11004
mp 985 1845 11005
= 2482 986
spec 988 0 1845
= 2482 1
= 1 986
refl 986
law 11011
subst 11010 986 51 8181 11012
subst 11009 51 986 11013 2486
mp 11007 11008 11014
intro 11015
mp 990 11006 11016
intro 11017
mp 993 10989 11018
intro 11019
* 142 59
= 11021 17
spec 8264 59 1845
* 469 69
= 11024 1
* 7629 1
* 8435 5
= 11027 1
= 11027 64
refl 11026
law 11030
subst 11029 7629 127 1845 11031
subst 11028 358 17 1845 11032
= 1 11027
* 8435 1
* 469 70
= 11035 11036
* 8481 1
* 613 59
= 11038 11039
all 11040
spec 86 142 1845
spec 11041 5 11042
spec 11037 1 11043
subst 11034 11026 11021 11044 11031
subst 11025 11026 17 11033 11045
mp 11022 11023 11046
intro 11047
mp 8266 1845 11048
intro 11049
gen 11050
mp 361 1845 11051
intro 11052
dne 11053
mp 6472 1845 11054
intro 11055
gen 11056
mp 361 1845 11057
intro 11058
dne 11059
intro 11060
intro 11061
gen 11062
gen 11063
gen 11064
mp 979 11020 11065
intro 11066
spec 937 1 1845
mp 917 11068 1845
mp 925 11069 1845
imp 524 89
imp 917 11071
imp 11072 89
imp 11073 89
imp 275 11074
imp 11075 89
imp 11076 89
all 11077
imp 11078 89
spec 11077 1 1845
spec 952 5 9692
mp 388 11081 1845
= 0 5
spec 6302 5 6303
spec 6372 5 6377
mp 6370 11085 6379
mp 271 11086 1845
mp 345 11084 11087
mp 11083 11088 8673
intro 11089
mp 950 11082 11090
mp 206 11091 9105
intro 11092
mp 6301 9102 11093
mp 349 9097 11094
mp 8634 11095 9114
mp 917 1845 11096
spec 225 1 1845
spec 224 5 11098
mp 950 8668 11090
mp 219 11099 11100
mp 926 11101 1845
mp 484 11097 11102
intro 11103
mp 961 9149 11104
intro 11105
mp 964 11080 11106
intro 11107
intro 11108
mp 926 1845 1845
intro 11110
intro 11111
mp 928 1845 11112
intro 11113
dne 11114
mp 926 11109 11115
intro 11116
mp 277 1845 1845
intro 11118
intro 11119
mp 928 1845 11120
intro 11121
dne 11122
mp 277 11117 11123
intro 11124
mp 929 1845 1845
intro 11126
intro 11127
mp 931 1845 11128
intro 11129
dne 11130
mp 929 11125 11131
intro 11132
mp 931 1845 9151
intro 11134
dne 11135
mp 388 11133 11136
intro 11137
mp 932 11138 1845
mp 11079 1845 11139
intro 11140
gen 11141
mp 934 11070 11142
intro 11143
dne 11144
intro 11145
intro 11146
gen 11147
mp 970 11067 11148
intro 11149
+ 163 1
= 11151 17
imp 11152 89
all 11153
imp 11154 89
= 128 163
imp 11156 89
all 11157
imp 11158 89
= 143 161
imp 11160 89
all 11161
imp 11162 89
= 162 5
imp 11164 89
all 11165
imp 11166 89
imp 11167 736
imp 11163 11168
spec 3233 70 3234
spec 11169 5 11170
= 143 7629
imp 11172 89
all 11173
imp 11174 89
imp 349 11175
spec 379 17 1845
spec 11176 1 11177
mp 349 11178 9108
mp 11159 11171 11179
= 163 1
imp 11181 11167
spec 125 70 1845
spec 11182 5 11183
mp 945 11184 1845
mp 11155 11180 11185
intro 11186
* 17 0
mul0 17
law 11189
= 163 358
refl 70
law 11192
subst 11191 1 0 1845 11193
subst 11181 11188 0 11190 11194
= 1 163
subst 11196 70 5 1845 11193
subst 3088 70 0 11195 11197
mp 949 1845 11198
intro 11199
mp 207 11187 11200
mp 132 1845 11201
intro 11202
gen 11203
mp 947 1845 11204
intro 11205
dne 11206
intro 11207
intro 11208
gen 11209
gen 11210
mp 958 11150 11211
intro 11212
mp 206 1845 8696
intro 11214
intro 11215
intro 11216
gen 11217
gen 11218
mp 954 11213 11219
intro 11220
spec 49 1 1845
* 0 5
= 1 11223
refl 48
law 11225
subst 11224 48 5 1845 11226
subst 3088 48 0 11222 11227
mp 949 1845 11228
intro 11229
gen 11230
mp 941 1845 11231
intro 11232
dne 11233
intro 11234
gen 11235
mp 944 11221 11236
intro 11237
imp 278 89
imp 11239 89
imp 277 11240
imp 11241 89
imp 11242 89
imp 275 11243
imp 11244 89
imp 11245 89
all 11246
imp 11247 89
spec 11246 1 1845
mp 926 11118 1845
intro 11250
mp 929 9149 11251
intro 11252
mp 932 11249 11253
intro 11254
mp 11248 1845 11255
intro 11256
dne 11257
intro 11258
intro 11259
gen 11260
mp 921 6381 11261
intro 11262
mp 924 1845 11263
intro 11264
dne 11265
intro 11266
intro 11267
gen 11268
mp 938 11238 11269
intro 11270
imp 3894 5333
imp 11272 89
imp 11273 89
all 11274
imp 11275 89
imp 11276 89
all 11277
spec 5353 17 5378
= 2187 3665
imp 11280 89
all 11281
imp 11282 89
+ 3670 613
= 17 11284
imp 11285 89
all 11286
imp 11287 89
imp 11288 89
imp 11283 11289
imp 11290 89
imp 11291 89
imp 3663 11292
imp 11293 89
imp 11294 89
imp 246 11295
imp 11296 89
imp 11297 89
all 11298
imp 11299 89
imp 11300 89
all 11301
imp 11302 89
= 2223 3939
imp 11304 89
all 11305
imp 11306 89
+ 3944 620
= 17 11308
imp 11309 89
all 11310
imp 11311 89
imp 11312 89
imp 11307 11313
imp 11314 89
imp 11315 89
imp 3937 11316
imp 11317 89
imp 11318 89
imp 246 11319
imp 11320 89
imp 11321 89
all 11322
imp 11323 89
imp 11324 89
all 11325
imp 11326 89
= 127 11284
imp 11328 89
all 11329
imp 11330 89
imp 11331 89
imp 11283 11332
imp 11333 89
imp 11334 89
imp 5462 11335
imp 11336 89
imp 11337 89
imp 5439 11338
imp 11339 89
imp 11340 89
all 11341
imp 11342 89
spec 11325 5 1845
spec 11341 1 1845
mp 3894 6189 1845
intro 11346
mp 3897 5523 11347
intro 11348
mp 3900 11345 11349
intro 11350
mp 11343 11344 11351
intro 11352
intro 11353
mp 5428 1845 6204
mp 5429 11355 6199
intro 11356
mp 5432 11354 11357
intro 11358
mp 11272 1845 6211
intro 11360
dne 11361
mp 5332 11359 11362
intro 11363
mp 3894 1845 1845
intro 11365
intro 11366
mp 11272 1845 11367
intro 11368
dne 11369
mp 3894 11364 11370
intro 11371
mp 11273 11372 1845
mp 11327 1845 11373
intro 11374
gen 11375
mp 11275 1845 11376
intro 11377
dne 11378
mp 11303 1845 11379
intro 11380
gen 11381
mp 11278 11279 11382
intro 11383
dne 11384
intro 11385
mp 780 11386 6244
intro 11387
mp 861 11388 6252
intro 11389
mp 864 11390 6260
intro 11391
mp 246 11392 6265
intro 11393
mp 867 11394 1845
mp 3906 1845 11395
intro 11396
gen 11397
mp 869 1845 11398
intro 11399
dne 11400
mp 3799 1845 11401
intro 11402
gen 11403
mp 872 1845 11404
intro 11405
dne 11406
intro 11407
intro 11408
gen 11409
gen 11410
mp 913 11271 11411
intro 11412
* 403 620
s 11414
= 7 11415
imp 11416 89
all 11417
imp 11418 89
* 1 11415
+ 11420 5
= 791 11421
imp 11422 89
all 11423
imp 11424 89
imp 11425 89
imp 11419 11426
imp 11427 89
imp 11428 89
all 11429
imp 833 89
all 11431
imp 11432 89
= 2215 258
imp 11434 89
all 11435
imp 11436 89
imp 11437 89
imp 256 11438
imp 11439 89
imp 11440 89
all 11441
imp 11442 89
all 11443
spec 440 613 1845
spec 11444 469 11445
spec 11433 5 11446
= 184 11415
imp 11448 89
all 11449
imp 11450 89
+ 11420 17
= 791 11452
imp 11453 89
all 11454
imp 11455 89
imp 11456 89
imp 11451 11457
imp 11458 89
* 662 791
s 11460
= 7 11461
imp 11462 89
all 11463
imp 11464 89
* 1 11461
+ 11466 5
= 824 11467
imp 11468 89
all 11469
imp 11470 89
imp 11471 89
imp 11465 11472
imp 11473 89
* 662 613
s 11475
= 184 11476
imp 11477 89
all 11478
imp 11479 89
* 1 11476
+ 11481 17
= 620 11482
imp 11483 89
all 11484
imp 11485 89
imp 11486 89
imp 11480 11487
imp 11488 89
= 7 11476
imp 11490 89
all 11491
imp 11492 89
+ 11481 5
= 620 11494
imp 11495 89
all 11496
imp 11497 89
imp 11498 89
imp 11493 11499
imp 11500 89
imp 11501 119
imp 11489 11502
* 664 620
s 11504
= 184 11505
imp 11506 89
all 11507
imp 11508 89
* 1 11505
+ 11510 17
= 791 11511
imp 11512 89
all 11513
imp 11514 89
imp 11515 89
imp 11509 11516
imp 11517 89
= 7 11505
imp 11519 89
all 11520
imp 11521 89
+ 11510 5
= 791 11523
imp 11524 89
all 11525
imp 11526 89
imp 11527 89
imp 11522 11528
imp 11529 89
imp 11530 119
imp 11518 11531
all 11532
* 403 791
s 11534
= 184 11535
imp 11536 89
all 11537
imp 11538 89
* 1 11535
+ 11540 17
= 824 11541
imp 11542 89
all 11543
imp 11544 89
imp 11545 89
imp 11539 11546
imp 11547 89
= 7 11535
imp 11549 89
all 11550
imp 11551 89
+ 11540 5
= 824 11553
imp 11554 89
all 11555
imp 11556 89
imp 11557 89
imp 11552 11558
imp 11559 89
imp 11560 119
imp 11548 11561
all 11562
all 11563
= 2215 563
imp 11565 89
all 11566
imp 11567 89
imp 11568 89
imp 561 11569
imp 11570 89
= 2215 718
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
imp 717 11576
imp 11577 89
imp 11578 119
imp 11571 11579
all 11580
all 11581
all 11582
spec 731 469 1845
spec 11583 142 11584
spec 11564 17 11585
spec 11533 1 11586
spec 11503 5 11587
= 663 469
imp 11589 89
all 11590
imp 11591 89
imp 11474 11501
imp 11592 11593
imp 784 5724
all 11595
spec 11596 17 1845
spec 11594 1 11597
mp 10082 11598 1845
mp 11428 11599 1845
mp 4724 11588 11600
mp 4938 11601 1845
subst 11474 1 5 11602 1845
mp 11459 1845 11603
intro 11604
gen 11605
mp 11430 11447 11606
intro 11607
dne 11608
intro 11609
intro 11610
intro 11611
gen 11612
gen 11613
gen 11614
gen 11615
gen 11616
gen 11617
gen 11618
mp 858 11413 11619
intro 11620
imp 468 388
imp 349 11622
all 11623
+ 469 17
+ 11625 1
= 11626 5
imp 11627 89
all 11628
imp 11629 89
imp 11630 89
imp 11624 11631
imp 11632 89
imp 11633 89
imp 349 11634
imp 11635 89
imp 11636 89
all 11637
+ 613 127
+ 11639 1
= 11640 5
imp 11641 89
all 11642
imp 11643 89
imp 11644 89
imp 391 11645
imp 11646 89
imp 11647 89
imp 349 11648
imp 11649 89
imp 11650 89
all 11651
imp 11652 89
spec 401 128 1845
spec 11653 5 11654
imp 833 265
imp 1232 11656
all 11657
all 11658
imp 11659 89
imp 1383 11660
imp 11661 89
imp 11662 89
all 11663
imp 11664 89
imp 11665 89
all 11666
imp 11667 89
imp 800 751
imp 784 11669
all 11670
all 11671
imp 11672 89
all 11673
imp 4059 388
imp 349 11675
all 11676
imp 833 751
imp 1232 11678
all 11679
all 11680
imp 11681 89
all 11682
imp 11683 89
imp 2311 11684
imp 11677 11685
imp 349 11686
= 4796 5
imp 11688 89
all 11689
imp 11690 89
imp 5723 751
imp 612 11692
all 11693
all 11694
imp 11695 89
all 11696
imp 11697 89
imp 11691 11698
imp 391 11699
imp 349 11700
all 11701
= 2253 622
imp 11703 89
all 11704
imp 11705 89
imp 11706 89
imp 619 11707
imp 11708 89
imp 11709 751
imp 612 11710
all 11711
all 11712
imp 11713 89
all 11714
imp 11715 89
imp 4809 11716
imp 391 11717
imp 349 11718
all 11719
all 11720
spec 764 142 1845
spec 11721 127 11722
spec 11702 17 11723
spec 11687 1 11724
mp 349 11725 1845
mp 11624 11726 1845
= 1950 11625
imp 11728 89
all 11729
imp 11730 89
= 2307 11639
imp 11732 89
all 11733
imp 11734 89
imp 11644 2311
imp 11735 11736
= 4796 17
imp 11738 89
all 11739
imp 11740 89
imp 123 11691
imp 11741 11742
all 11743
spec 140 142 1845
spec 11744 7167 11745
spec 11737 1 11746
= 7167 7167
spec 11729 5 1845
refl 7167
law 11750
mp 11748 11749 11751
intro 11752
mp 11731 11747 11753
mp 11630 11754 1845
mp 1954 11727 11755
imp 5723 265
imp 1447 11757
all 11758
all 11759
imp 11760 89
imp 3103 11761
imp 11762 89
imp 11763 89
all 11764
imp 11765 89
imp 11766 89
all 11767
imp 11768 89
= 663 7693
imp 11770 89
all 11771
imp 11772 89
* 1 7693
+ 11774 142
= 5 11775
imp 11776 89
all 11777
imp 11778 89
imp 11779 89
imp 11773 11780
imp 11781 89
= 142 5321
imp 11783 89
all 11784
imp 11785 89
imp 11786 89
imp 5319 11787
imp 11788 89
= 127 5321
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
imp 5319 11794
imp 11795 89
imp 11789 11796
imp 1232 11797
all 11798
all 11799
imp 11800 89
imp 11782 11801
imp 11802 89
imp 11803 89
all 11804
imp 4059 275
imp 349 11806
all 11807
imp 4067 598
imp 349 11809
all 11810
* 874 142
s 11812
= 184 11813
imp 11814 89
all 11815
imp 11816 89
* 1 11813
+ 11818 17
= 5 11819
imp 11820 89
all 11821
imp 11822 89
imp 11823 89
imp 11817 11824
imp 11825 89
= 469 622
imp 11827 89
all 11828
imp 11829 89
imp 11830 89
imp 619 11831
imp 11832 89
imp 11833 636
imp 1447 11834
all 11835
all 11836
imp 11837 89
imp 11826 11838
imp 11839 89
imp 11840 89
all 11841
imp 11842 89
imp 384 11843
imp 11811 11844
imp 594 11845
imp 384 473
imp 349 11847
all 11848
= 5 4931
imp 11850 89
all 11851
imp 11852 89
imp 11853 89
imp 4930 11854
imp 11855 89
= 613 793
imp 11857 89
all 11858
imp 11859 89
imp 11860 89
imp 790 11861
imp 11862 89
= 127 793
imp 11864 89
all 11865
imp 11866 89
imp 11867 89
imp 790 11868
imp 11869 89
imp 11863 11870
imp 612 11871
all 11872
all 11873
imp 11874 89
imp 11856 11875
imp 11876 89
imp 11877 89
all 11878
imp 11879 89
imp 468 11880
imp 11849 11881
imp 464 11882
all 11883
spec 652 1 1845
spec 651 5 11885
spec 11884 127 11886
spec 11846 17 11887
mp 345 11888 1845
mp 11808 11889 1845
= 11640 17
imp 11891 89
all 11892
imp 11893 89
= 128 11639
imp 11895 89
all 11896
imp 11897 89
+ 620 142
= 143 11899
imp 11900 89
all 11901
imp 11902 89
+ 11899 1
= 11904 5
imp 11905 89
all 11906
imp 11907 89
imp 11908 736
imp 11903 11909
spec 3233 11625 3234
spec 11910 5 11911
+ 17 469
= 11913 11625
spec 11896 469 1845
+ 1 127
= 128 11916
spec 15 17 1845
spec 11917 469 11918
mp 11914 11915 11919
intro 11920
mp 11898 11912 11921
mp 11894 11922 1845
mp 132 11890 11923
imp 5746 265
imp 2183 11925
all 11926
all 11927
imp 11928 89
imp 2202 11929
imp 11930 89
imp 11931 89
all 11932
imp 11933 89
imp 11934 89
all 11935
imp 11936 89
spec 11935 1 1845
imp 833 11796
imp 1232 11939
all 11940
all 11941
imp 11942 89
imp 11782 11943
imp 11944 89
spec 11764 17 1845
mp 11782 1845 1845
= 469 5623
imp 11948 89
all 11949
imp 11950 89
imp 11951 89
imp 5621 11952
imp 11953 89
= 142 5623
imp 11955 89
all 11956
imp 11957 89
imp 11958 89
imp 5621 11959
imp 11960 89
imp 11954 11961
imp 4804 11962
= 469 793
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
imp 790 11968
imp 11969 89
imp 11863 11970
imp 2183 11971
all 11972
spec 11973 5 1845
spec 11963 1 11974
mp 1232 11975 1845
* 403 824
s 11977
= 7 11978
imp 11979 89
all 11980
imp 11981 89
* 1 11978
+ 11983 5
= 2215 11984
imp 11985 89
all 11986
imp 11987 89
imp 11988 89
imp 11982 11989
imp 11990 89
imp 11991 11954
imp 4804 11992
imp 5746 11863
imp 2183 11994
all 11995
spec 11996 5 1845
spec 11993 1 11997
mp 1232 11998 1845
mp 833 11999 1845
mp 11789 11976 12000
intro 12001
intro 12002
gen 12003
gen 12004
mp 11942 11947 12005
intro 12006
mp 11945 11946 12007
intro 12008
mp 11766 11938 12009
intro 12010
intro 12011
mp 11800 1845 1845
intro 12013
intro 12014
mp 11802 1845 12015
intro 12016
dne 12017
mp 11800 12012 12018
intro 12019
intro 11947
intro 12021
mp 11802 1845 12022
intro 12023
dne 12024
mp 11782 12020 12025
intro 12026
mp 11803 12027 1845
mp 11937 1845 12028
intro 12029
gen 12030
mp 11805 11924 12031
intro 12032
dne 12033
mp 11769 1845 12034
intro 12035
gen 12036
mp 11674 11756 12037
intro 12038
dne 12039
intro 12040
mp 11630 1845 1845
intro 12042
intro 12043
mp 11632 1845 12044
intro 12045
dne 12046
mp 11630 12041 12047
intro 12048
mp 11624 1845 1845
intro 12050
intro 12051
mp 11632 1845 12052
intro 12053
dne 12054
mp 11624 12049 12055
intro 12056
mp 11633 1845 1845
intro 12058
intro 12059
mp 11635 1845 12060
intro 12061
dne 12062
mp 11633 12057 12063
intro 12064
mp 349 1845 1845
intro 12066
intro 12067
mp 11635 1845 12068
intro 12069
dne 12070
mp 349 12065 12071
intro 12072
mp 11636 12073 1845
mp 11668 1845 12074
intro 12075
gen 12076
mp 11638 11655 12077
intro 12078
dne 12079
gen 12080
gen 12081
gen 12082
gen 12083
mp 817 11621 12084
intro 12085
= 184 142
imp 12087 89
all 12088
imp 12089 89
imp 800 11796
imp 12090 12091
all 12092
all 12093
imp 12094 89
all 12095
imp 12096 89
imp 384 12097
all 12098
spec 12098 5 1845
mp 9814 12100 9859
intro 12101
= 184 662
imp 12103 89
all 12104
imp 12105 89
imp 12106 12091
all 12107
all 12108
imp 12109 89
all 12110
imp 12111 89
imp 524 12112
imp 12098 12113
all 12114
imp 250 752
all 12116
all 12117
imp 12118 89
all 12119
imp 12120 89
imp 8230 12121
ind 12098
= 0 258
imp 12124 89
all 12125
imp 12126 89
imp 12127 89
imp 256 12128
imp 12129 89
imp 5328 12130
imp 250 12131
all 12132
all 12133
spec 12119 0 1845
mp 12134 12135 8248
intro 12136
intro 12137
mp 12122 12123 12138
mp 384 1845 1845
imp 833 636
imp 7589 12141
all 12142
all 12143
imp 12144 89
all 12145
imp 12146 89
imp 5630 89
all 12148
imp 800 89
all 12150
imp 12151 89
= 824 258
imp 12153 89
all 12154
imp 12155 89
imp 12156 89
imp 256 12157
imp 12158 89
imp 12159 89
all 12160
imp 12161 89
all 12162
spec 440 469 1845
spec 12163 142 12164
spec 12152 5 12165
imp 5723 11870
imp 878 12167
all 12168
all 12169
imp 12170 89
all 12171
imp 12172 89
* 662 469
s 12174
= 184 12175
imp 12176 89
all 12177
imp 12178 89
* 1 12175
+ 12180 17
= 5 12181
imp 12182 89
all 12183
imp 12184 89
imp 12185 89
imp 12179 12186
imp 12187 89
imp 11970 11870
imp 784 12189
all 12190
all 12191
imp 12192 89
imp 12188 12193
imp 12194 89
imp 12195 89
all 12196
imp 4059 3698
imp 349 12198
all 12199
* 664 613
s 12201
= 184 12202
imp 12203 89
all 12204
imp 12205 89
* 1 12202
+ 12207 17
= 5 12208
imp 12209 89
all 12210
imp 12211 89
imp 12212 89
imp 12206 12213
imp 12214 89
= 613 826
imp 12216 89
all 12217
imp 12218 89
imp 12219 89
imp 823 12220
imp 12221 89
= 127 826
imp 12223 89
all 12224
imp 12225 89
imp 12226 89
imp 823 12227
imp 12228 89
imp 12222 12229
imp 1232 12230
all 12231
all 12232
imp 12233 89
imp 12215 12234
imp 12235 89
imp 12236 89
all 12237
imp 12238 89
imp 4059 12239
imp 12200 12240
imp 6506 12241
= 231 613
imp 12243 89
all 12244
imp 12245 89
imp 384 3972
imp 349 12247
all 12248
= 5 11452
imp 12250 89
all 12251
imp 12252 89
imp 12253 89
imp 11451 12254
imp 12255 89
= 620 5716
imp 12257 89
all 12258
imp 12259 89
imp 12260 89
imp 5714 12261
imp 12262 89
= 127 5716
imp 12264 89
all 12265
imp 12266 89
imp 12267 89
imp 5714 12268
imp 12269 89
imp 12263 12270
imp 612 12271
all 12272
all 12273
imp 12274 89
imp 12256 12275
imp 12276 89
imp 12277 89
all 12278
imp 12279 89
imp 4067 12280
imp 12249 12281
imp 12246 12282
all 12283
= 791 622
imp 12285 89
all 12286
imp 12287 89
imp 12288 89
imp 619 12289
imp 12290 89
imp 12291 636
imp 612 12292
all 12293
all 12294
imp 12295 89
imp 608 12296
imp 12297 89
imp 12298 89
all 12299
imp 12300 89
imp 384 12301
imp 601 12302
imp 594 12303
all 12304
all 12305
spec 652 5 1845
spec 12306 127 12307
spec 12284 17 12308
spec 12242 1 12309
mp 464 12310 1845
imp 4078 3698
imp 349 12312
spec 12313 1 1845
mp 349 12314 1845
= 143 613
imp 12316 89
all 12317
imp 12318 89
= 25 469
imp 12320 89
all 12321
imp 12322 89
imp 1954 123
imp 12323 12324
spec 139 127 2618
spec 12325 469 12326
mp 468 12327 1845
mp 12319 12328 1845
mp 4067 12315 12329
intro 12330
intro 12331
gen 12332
mp 476 12311 12333
= 4796 142
imp 12335 89
all 12336
imp 12337 89
imp 4809 123
imp 5887 12339
spec 139 613 2618
spec 12340 127 12341
* 662 620
s 12343
= 7 12344
imp 12345 89
all 12346
imp 12347 89
* 1 12344
+ 12349 5
= 791 12350
imp 12351 89
all 12352
imp 12353 89
imp 12354 89
imp 12348 12355
imp 12356 89
= 8 791
imp 12358 89
all 12359
imp 12360 89
imp 12357 12361
= 8 824
imp 12363 89
all 12364
imp 12365 89
imp 833 12366
all 12367
= 8 2215
imp 12369 89
all 12370
imp 12371 89
imp 11440 12372
all 12373
all 12374
spec 657 613 1845
spec 12375 469 12376
spec 12368 17 12377
spec 12362 1 12378
mp 5630 12379 1845
mp 4078 12342 12380
mp 12338 12381 1845
mp 468 12334 12382
imp 5746 12229
imp 1613 12384
all 12385
all 12386
imp 12387 89
all 12388
imp 12389 89
spec 12388 1 1845
= 5 469
imp 12392 89
= 766 620
imp 12394 89
all 12395
imp 12396 89
= 613 11553
imp 12398 89
all 12399
imp 12400 89
imp 12401 89
imp 11552 12402
imp 12403 89
= 142 11553
imp 12405 89
all 12406
imp 12407 89
imp 12408 89
imp 11552 12409
imp 12410 89
imp 12404 12411
imp 12397 12412
= 469 5716
imp 12414 89
all 12415
imp 12416 89
imp 12417 89
imp 5714 12418
imp 12419 89
imp 12263 12420
imp 1447 12421
all 12422
spec 12423 5 1845
spec 12413 1 12424
mp 784 12425 1845
* 403 2215
s 12427
= 7 12428
imp 12429 89
all 12430
imp 12431 89
* 1 12428
+ 12433 5
= 2253 12434
imp 12435 89
all 12436
imp 12437 89
imp 12438 89
imp 12432 12439
imp 12440 89
imp 12441 12404
imp 12397 12442
imp 5770 12263
imp 1447 12444
all 12445
spec 12446 5 1845
spec 12443 1 12447
mp 784 12448 1845
mp 5723 12449 1845
mp 11970 12426 12450
intro 12451
spec 5890 469 5891
spec 5897 469 5898
mp 878 12454 1845
mp 4133 12453 12455
mp 12393 12456 1845
mp 784 12452 12457
mp 11870 1845 12458
intro 12459
* 6 791
s 12461
= 184 12462
imp 12463 89
all 12464
imp 12465 89
* 1 12462
+ 12467 17
= 142 12468
imp 12469 89
all 12470
imp 12471 89
imp 12472 89
imp 12466 12473
imp 12474 89
subst 278 5 469 1845 4041
* 874 824
s 12477
= 7 12478
imp 12479 89
all 12480
imp 12481 89
* 1 12478
+ 12483 5
= 2215 12484
imp 12485 89
all 12486
imp 12487 89
imp 12488 89
imp 12482 12489
imp 12490 89
* 1609 791
s 12492
= 7 12493
imp 12494 89
all 12495
imp 12496 89
* 1 12493
+ 12498 5
= 142 12499
imp 12500 89
all 12501
imp 12502 89
imp 12503 89
imp 12497 12504
imp 12505 89
= 663 12478
imp 12507 89
all 12508
imp 12509 89
+ 12483 142
= 2215 12511
imp 12512 89
all 12513
imp 12514 89
imp 12515 89
imp 12510 12516
imp 12517 89
* 1609 2215
s 12519
= 2172 12520
imp 12521 89
all 12522
imp 12523 89
* 1 12520
+ 12525 469
= 2253 12526
imp 12527 89
all 12528
imp 12529 89
imp 12530 89
imp 12524 12531
imp 12532 89
= 7 12520
imp 12534 89
all 12535
imp 12536 89
+ 12525 5
= 2253 12538
imp 12539 89
all 12540
imp 12541 89
imp 12542 89
imp 12537 12543
imp 12544 89
imp 12545 4366
imp 12533 12546
* 2091 2253
s 12548
= 184 12549
imp 12550 89
all 12551
imp 12552 89
* 1 12549
+ 12554 17
= 2312 12555
imp 12556 89
all 12557
imp 12558 89
imp 12559 89
imp 12553 12560
imp 12561 89
= 7 12549
imp 12563 89
all 12564
imp 12565 89
+ 12554 5
= 2312 12567
imp 12568 89
all 12569
imp 12570 89
imp 12571 89
imp 12566 12572
imp 12573 89
imp 12574 119
imp 12562 12575
all 12576
* 403 2312
s 12578
= 184 12579
imp 12580 89
all 12581
imp 12582 89
* 1 12579
+ 12584 17
= 5801 12585
imp 12586 89
all 12587
imp 12588 89
imp 12589 89
imp 12583 12590
imp 12591 89
= 7 12579
imp 12593 89
all 12594
imp 12595 89
+ 12584 5
= 5801 12597
imp 12598 89
all 12599
imp 12600 89
imp 12601 89
imp 12596 12602
imp 12603 89
imp 12604 119
imp 12592 12605
all 12606
all 12607
= 5822 563
imp 12609 89
all 12610
imp 12611 89
imp 12612 89
imp 561 12613
imp 12614 89
= 5822 718
imp 12616 89
all 12617
imp 12618 89
imp 12619 89
imp 717 12620
imp 12621 89
imp 12622 119
imp 12615 12623
all 12624
all 12625
all 12626
spec 731 824 1845
spec 12627 791 12628
spec 12608 469 12629
spec 12577 127 12630
spec 12547 1 12631
mp 12518 12632 1845
mp 12491 12633 1845
subst 12506 127 1 12634 1845
intro 12635
* 6 2215
s 12637
= 184 12638
imp 12639 89
all 12640
imp 12641 89
* 1 12638
+ 12643 17
= 2253 12644
imp 12645 89
all 12646
imp 12647 89
imp 12648 89
imp 12642 12649
imp 12650 89
refl 469
law 12652
subst 3973 469 5 12476 12653
subst 12651 5 469 12654 1845
mp 12491 12636 12655
subst 12475 469 5 12476 12656
mp 11870 1845 12657
intro 12658
mp 12393 12460 12659
intro 12660
dne 12661
intro 12662
intro 12663
gen 12664
gen 12665
mp 12170 12391 12666
intro 12667
intro 12668
mp 12192 1845 1845
intro 12670
intro 12671
mp 12194 1845 12672
intro 12673
dne 12674
mp 12192 12669 12675
intro 12676
mp 12188 1845 1845
intro 12678
intro 12679
mp 12194 1845 12680
intro 12681
dne 12682
mp 12188 12677 12683
intro 12684
mp 12195 12685 1845
mp 12390 1845 12686
intro 12687
gen 12688
mp 12197 12383 12689
intro 12690
dne 12691
mp 12173 1845 12692
intro 12693
gen 12694
mp 12149 12166 12695
intro 12696
dne 12697
mp 12147 1845 12698
intro 12699
gen 12700
mp 12096 12140 12701
intro 12702
dne 12703
intro 12704
imp 201 123
imp 3736 12706
spec 139 208 2618
spec 12707 17 12708
spec 117 1 1845
mp 117 12709 12710
mp 524 12711 1845
mp 384 12705 12712
intro 12713
intro 12714
gen 12715
mp 12115 12139 12716
mp 12099 12102 12717
intro 12718
intro 12719
intro 12720
gen 12721
gen 12722
gen 12723
gen 12724
mp 765 12086 12725
intro 12726
+ 571 5
= 12728 469
imp 12729 89
all 12730
imp 12731 89
imp 12732 89
imp 717 12733
imp 12734 89
+ 571 17
= 12736 469
imp 12737 89
all 12738
imp 12739 89
imp 12740 89
imp 561 12741
imp 12742 89
= 766 12175
imp 12744 89
all 12745
imp 12746 89
* 12175 1
+ 12748 127
= 12749 613
imp 12750 89
all 12751
imp 12752 89
imp 12753 89
imp 12747 12754
imp 12755 89
= 7 12175
imp 12757 89
all 12758
imp 12759 89
+ 12748 5
= 12761 613
imp 12762 89
all 12763
imp 12764 89
imp 12765 89
imp 12760 12766
imp 12767 89
imp 12768 3088
imp 12756 12769
* 12202 1
+ 12771 17
= 12772 620
imp 12773 89
all 12774
imp 12775 89
imp 12776 89
imp 12206 12777
imp 12778 89
= 7 12202
imp 12780 89
all 12781
imp 12782 89
+ 12771 5
= 12784 620
imp 12785 89
all 12786
imp 12787 89
imp 12788 89
imp 12783 12789
imp 12790 89
imp 12791 119
imp 12779 12792
all 12793
= 688 791
imp 12795 89
all 12796
imp 12797 89
imp 12798 89
imp 687 12799
imp 12800 89
= 409 791
imp 12802 89
all 12803
imp 12804 89
imp 12805 89
imp 407 12806
imp 12807 89
imp 12808 119
imp 12801 12809
all 12810
all 12811
spec 707 142 1845
spec 12812 251 12813
spec 12794 5 12814
spec 12770 1 12815
+ 12180 5
= 613 12817
imp 12818 89
all 12819
imp 12820 89
imp 12821 89
imp 12760 12822
imp 12823 89
imp 12824 12768
* 615 1
+ 12826 5
= 12827 620
imp 12828 89
all 12829
imp 12830 89
imp 12831 89
imp 619 12832
imp 12833 89
imp 629 12834
all 12835
= 791 258
imp 12837 89
all 12838
imp 12839 89
imp 12840 89
imp 256 12841
imp 12842 89
= 423 791
imp 12844 89
all 12845
imp 12846 89
imp 12847 89
imp 256 12848
imp 12849 89
imp 12843 12850
all 12851
all 12852
spec 712 142 1845
spec 12853 127 12854
spec 12836 17 12855
spec 12825 5 12856
mp 570 12857 1845
mp 12743 12816 12858
spec 12825 1 12856
mp 725 12860 1845
mp 12735 12859 12861
intro 12862
intro 12863
gen 12864
gen 12865
gen 12866
gen 12867
gen 12868
mp 732 12727 12869
intro 12870
mp 256 1845 1845
intro 12872
intro 12873
mp 264 1845 12874
intro 12875
dne 12876
mp 256 1845 12877
mp 262 1845 1845
intro 12879
intro 12880
mp 264 1845 12881
intro 12882
dne 12883
spec 12738 1 1845
* 529 5
+ 12886 17
= 12887 1
refl 142
law 12889
subst 3699 142 258 1845 12890
= 12887 42
= 571 562
spec 66 252 1845
spec 12893 1 12894
refl 423
law 12896
subst 12892 422 257 12895 12897
subst 12888 258 142 12891 12898
mp 424 12885 12899
intro 12900
mp 12740 1845 12901
intro 12902
gen 12903
mp 261 12884 12904
intro 12905
dne 12906
mp 427 12878 12907
intro 12908
intro 12909
gen 12910
gen 12911
gen 12912
gen 12913
mp 713 12871 12914
intro 12915
imp 674 89
all 12917
+ 669 17
= 670 12919
= 2425 11916
= 142 127
imp 12921 12922
= 3504 13
= 469 5
imp 12924 12925
all 12926
spec 46 127 1845
spec 12927 17 12928
spec 12923 669 12929
+ 4547 142
= 12931 1
= 613 1
+ 7470 127
+ 4547 127
= 12934 12935
= 766 664
imp 12937 89
all 12938
imp 12939 89
= 663 874
imp 12941 89
all 12942
imp 12943 89
+ 1236 127
= 12945 613
+ 7470 142
= 12947 613
imp 12948 219
imp 12946 12949
imp 12944 12950
= 2172 1609
imp 12952 89
all 12953
imp 12954 89
+ 1451 142
= 12956 620
* 874 1
+ 12958 469
= 12959 620
imp 12960 219
imp 12957 12961
imp 12955 12962
all 12963
= 2187 2091
imp 12965 89
all 12966
imp 12967 89
+ 2188 469
= 12969 791
* 1609 1
+ 12971 17
= 12972 791
imp 12973 219
imp 12970 12974
imp 12968 12975
all 12976
all 12977
= 663 2261
imp 12979 89
all 12980
imp 12981 89
+ 2224 127
= 12983 824
* 2091 1
+ 12985 17
= 12986 824
imp 12987 219
imp 12984 12988
imp 12982 12989
all 12990
all 12991
all 12992
= 670 2215
= 673 2215
imp 12995 219
imp 12994 12996
imp 668 12997
all 12998
all 12999
all 13000
all 13001
spec 682 469 1845
spec 13002 142 13003
spec 12993 17 13004
spec 12978 127 13005
spec 12964 1 13006
spec 12951 5 13007
mp 12940 13008 1845
mp 674 13009 1845
mp 671 13010 1845
mp 123 8659 13011
= 2172 874
imp 13013 89
all 13014
imp 13015 89
= 12931 613
= 12934 613
imp 13018 384
imp 13017 13019
imp 13016 13020
= 2187 1609
imp 13022 89
all 13023
imp 13024 89
+ 1451 469
= 13026 620
+ 12958 142
= 13028 620
imp 13029 219
imp 13027 13030
imp 13025 13031
all 13032
= 2223 2091
imp 13034 89
all 13035
imp 13036 89
+ 2188 613
= 13038 791
imp 13039 12974
imp 13037 13040
all 13041
all 13042
spec 12993 127 13004
spec 13043 17 13044
spec 13033 5 13045
spec 13021 1 13046
mp 668 13047 1845
mp 671 13048 1845
mp 674 13049 1845
mp 219 13012 13050
subst 278 5 1 13051 4041
subst 918 1 5 13052 3728
refl 12919
law 13054
subst 12936 5 1 13053 13055
= 1 12945
refl 673
law 13058
subst 13057 673 469 1845 13059
subst 12933 673 12919 13056 13060
subst 12932 469 12919 13061 1845
mp 12920 12930 13062
mp 4365 1845 13063
intro 13064
gen 13065
mp 12918 1845 13066
intro 13067
dne 13068
mp 37 1845 13069
intro 13070
gen 13071
mp 691 1845 13072
intro 13073
dne 13074
intro 13075
mp 699 1845 1845
intro 13077
intro 13078
mp 701 1845 13079
intro 13080
dne 13081
mp 699 13076 13082
intro 13083
mp 407 1845 1845
intro 13085
intro 13086
mp 701 1845 13087
intro 13088
dne 13089
mp 407 13084 13090
intro 13091
mp 702 13092 1845
intro 13093
mp 692 1845 1845
intro 13095
intro 13096
mp 694 1845 13097
intro 13098
dne 13099
mp 692 13094 13100
intro 13101
mp 687 1845 1845
intro 13103
intro 13104
mp 694 1845 13105
intro 13106
dne 13107
mp 687 13102 13108
intro 13109
mp 695 13110 1845
intro 13111
intro 13112
gen 13113
gen 13114
gen 13115
gen 13116
mp 708 12916 13117
intro 13118
s 12931
+ 13120 1
= 13121 12931
imp 13122 89
all 13123
imp 13124 89
spec 196 670 1845
+ 12945 1
= 13127 12931
imp 13128 89
all 13129
imp 13130 89
= 13121 12945
imp 13132 89
all 13133
imp 13134 89
+ 4992 469
s 13136
+ 13137 1
+ 9551 142
= 13138 13139
imp 13140 89
all 13141
imp 13142 89
+ 13139 1
= 13144 5
imp 13145 89
all 13146
imp 13147 89
= 13138 5
imp 13149 89
all 13150
imp 13151 89
imp 13148 13152
imp 13143 13153
* 1609 142
+ 13155 613
s 13156
+ 13157 1
= 13158 17
imp 13159 89
all 13160
imp 13161 89
= 13158 5
imp 13163 89
all 13164
imp 13165 89
imp 123 13166
imp 13162 13167
all 13168
s 670
spec 140 13170 1845
spec 13169 673 13171
spec 13154 670 13172
+ 4547 664
+ 13174 1
= 13175 12945
imp 13176 89
all 13177
imp 13178 89
= 13121 13174
imp 13180 89
all 13181
imp 13182 89
+ 4992 874
= 13138 13184
imp 13185 89
all 13186
imp 13187 89
+ 13184 1
= 13189 5
imp 13190 89
all 13191
imp 13192 89
imp 13193 13152
imp 13188 13194
+ 669 662
spec 13169 13196 13171
spec 13195 673 13197
+ 4547 662
+ 13199 1
= 13200 13174
imp 13201 89
all 13202
imp 13203 89
= 13121 13199
imp 13205 89
all 13206
imp 13207 89
+ 4992 664
= 13138 13209
imp 13210 89
all 13211
imp 13212 89
+ 13209 1
= 13214 5
imp 13215 89
all 13216
imp 13217 89
imp 13218 13152
imp 13213 13219
+ 669 403
spec 13169 13221 13171
spec 13220 13196 13222
= 13170 13221
= 13120 1
imp 13225 13152
spec 125 13170 1845
spec 13226 13221 13227
= 1 13199
addS 669 127
law 13230
refl 13221
law 13232
subst 13229 13221 13170 13231 13233
mp 13224 13228 13234
mp 13208 13223 13235
= 9539 4547
imp 13237 89
all 13238
imp 13239 89
+ 4992 1
= 13241 4992
imp 13242 89
all 13243
imp 13244 89
+ 4992 5
= 13214 13246
imp 13247 89
all 13248
imp 13249 89
imp 9479 13250
imp 13245 13251
+ 13155 1
= 13253 13155
imp 13254 89
all 13255
imp 13256 89
+ 13155 17
+ 13258 1
+ 13155 5
= 13259 13260
imp 13261 89
all 13262
imp 13263 89
imp 123 13264
imp 13257 13265
all 13266
+ 6116 1
= 13268 127
imp 13269 89
all 13270
imp 13271 89
+ 6116 17
+ 13273 1
= 13274 150
imp 13275 89
all 13276
imp 13277 89
imp 123 13278
imp 13272 13279
all 13280
all 13281
spec 159 669 1845
spec 13282 669 13283
spec 13267 403 13284
spec 13252 662 13285
spec 107 669 1845
mp 13240 13286 13287
mp 668 13288 1845
mp 13204 13236 13289
mp 13183 13198 13290
+ 1236 1
= 13292 12945
imp 13293 89
all 13294
imp 13295 89
= 13175 1236
imp 13297 89
all 13298
imp 13299 89
= 13189 9551
imp 13301 89
all 13302
imp 13303 89
= 9552 5
imp 13305 89
all 13306
imp 13307 89
imp 13308 13193
imp 13304 13309
+ 13155 1609
+ 13311 1
= 13312 17
imp 13313 89
all 13314
imp 13315 89
= 13312 5
imp 13317 89
all 13318
imp 13319 89
imp 123 13320
imp 13316 13321
all 13322
spec 140 13196 1845
spec 13323 672 13324
spec 13310 673 13325
* 664 183
+ 13327 1
= 13328 1236
imp 13329 89
all 13330
imp 13331 89
= 13175 13327
imp 13333 89
all 13334
imp 13335 89
* 874 403
= 13189 13337
imp 13338 89
all 13339
imp 13340 89
+ 13337 1
= 13342 5
imp 13343 89
all 13344
imp 13345 89
imp 13346 13193
imp 13341 13347
* 662 6
spec 13323 13349 13324
spec 13348 672 13350
= 13196 13349
= 13174 1
imp 13353 13193
spec 125 13196 1845
spec 13354 13349 13355
= 1 13327
mulS 662 5
law 13358
refl 13349
law 13360
subst 13357 13349 13196 13359 13361
mp 13352 13356 13362
mp 13336 13351 13363
= 13342 1451
imp 13365 89
all 13366
imp 13367 89
imp 2591 13368
imp 4991 13369
= 2223 1609
imp 13371 89
all 13372
imp 13373 89
= 10598 2188
imp 13375 89
all 13376
imp 13377 89
imp 123 13378
imp 13374 13379
all 13380
= 6015 127
imp 13382 89
all 13383
imp 13384 89
* 2091 17
+ 13386 1
= 13387 163
imp 13388 89
all 13389
imp 13390 89
imp 123 13391
imp 13385 13392
all 13393
all 13394
spec 172 662 1845
spec 13395 662 13396
spec 13381 6 13397
spec 13370 1 13398
mp 4987 13399 5030
mp 201 13400 1845
mp 13332 13364 13401
mp 13300 13326 13402
= 673 673
spec 13294 17 1845
mp 13404 13405 13059
intro 13406
mp 13296 13403 13407
mp 13179 13291 13408
mp 13135 13173 13409
= 673 670
= 12945 1
imp 13412 13148
spec 125 673 1845
spec 13413 670 13414
= 1 12931
refl 670
law 13417
subst 13416 670 469 1845 13418
subst 13412 469 670 13419 1845
mp 13411 13415 13420
mp 13131 13410 13421
mp 13125 13126 13422
intro 13423
mp 201 13424 10981
intro 13425
dne 13426
intro 13427
intro 13428
intro 13429
gen 13430
gen 13431
gen 13432
gen 13433
gen 13434
gen 13435
mp 683 13119 13436
intro 13437
mp 219 11099 8525
subst 918 1 5 1845 3728
mp 119 3091 13440
mp 123 1845 13441
intro 13442
mp 926 13439 13443
intro 13444
gen 13445
gen 13446
mp 661 13438 13447
intro 13448
+ 5 257
= 13450 142
spec 12321 257 1845
* 5 529
+ 17 13453
= 13454 1
spec 6407 257 6408
subst 13455 258 142 12891 13456
mp 13451 13452 13457
intro 13458
mp 12323 1845 13459
intro 13460
gen 13461
mp 261 12884 13462
intro 13463
dne 13464
intro 13465
gen 13466
gen 13467
gen 13468
gen 13469
mp 658 13449 13470
intro 13471
* 6 469
s 13473
* 13474 1
* 12175 17
s 13476
= 13475 13477
imp 13478 89
all 13479
imp 13480 89
imp 9247 13481
all 13482
imp 13483 89
all 13484
imp 219 473
imp 349 13486
all 13487
* 6 613
s 13489
* 13490 1
* 5617 17
s 13492
= 13491 13493
imp 13494 89
all 13495
imp 13496 89
imp 524 13497
all 13498
imp 13499 89
all 13500
imp 13501 89
imp 13488 13502
imp 464 13503
spec 543 17 1845
spec 13504 5 13505
mp 594 13506 1845
mp 601 13507 1845
+ 12180 127
= 5 13509
imp 13510 89
all 13511
imp 13512 89
imp 13513 89
imp 12747 13514
imp 13515 89
imp 800 11870
imp 784 13517
all 13518
all 13519
imp 13520 89
imp 13516 13521
imp 13522 89
imp 13523 89
all 13524
imp 13525 89
s 12886
* 528 469
+ 13528 17
* 13527 13529
+ 469 13530
= 13531 563
imp 13532 89
all 13533
imp 13534 89
imp 13535 89
imp 561 13536
imp 13537 89
* 12202 127
s 13539
* 12201 620
+ 13541 142
* 13540 13542
+ 620 13543
= 13544 622
imp 13545 89
all 13546
imp 13547 89
imp 13548 89
imp 619 13549
imp 13550 89
imp 629 13551
imp 612 13552
all 13553
all 13554
imp 13555 89
imp 13538 13556
imp 13557 89
s 422
* 251 142
+ 13560 5
* 13559 13561
+ 142 13562
spec 13524 13563 1845
= 25 528
imp 13565 89
all 13566
imp 13567 89
spec 9648 251 9649
= 143 528
imp 13570 89
all 13571
imp 13572 89
= 25 142
imp 13574 89
all 13575
imp 13576 89
= 128 469
imp 13578 89
all 13579
imp 13580 89
imp 1954 136
imp 13581 13582
spec 3743 127 3744
spec 13583 251 13584
mp 13577 13585 1845
+ 5501 1
= 13587 528
imp 13588 89
all 13589
imp 13590 89
= 143 5501
imp 13592 89
all 13593
imp 13594 89
* 51 469
= 1950 13596
imp 13597 89
all 13598
imp 13599 89
+ 13596 1
= 13601 5
imp 13602 89
all 13603
imp 13604 89
imp 13605 1954
imp 13600 13606
= 2307 17
imp 13608 89
all 13609
imp 13610 89
imp 123 2311
imp 13611 13612
all 13613
spec 140 127 1845
spec 13614 5144 13615
spec 13607 251 13616
= 127 5144
spec 8386 5144 8387
= 1 5501
spec 56 127 1845
refl 5144
law 13622
subst 13620 5144 127 13621 13623
mp 13618 13619 13624
mp 13595 13617 13625
= 13601 669
imp 13627 89
all 13628
imp 13629 89
imp 1954 13630
imp 8740 13631
= 231 664
imp 13633 89
all 13634
imp 13635 89
+ 4650 1
= 13637 1236
imp 13638 89
all 13639
imp 13640 89
imp 123 13641
imp 13636 13642
all 13643
= 13637 163
imp 13645 89
all 13646
imp 13647 89
imp 123 13648
imp 594 13649
all 13650
all 13651
spec 172 51 1845
spec 13652 183 13653
spec 13644 127 13654
spec 13632 127 13655
mp 8736 13656 8749
spec 107 127 1845
mp 9925 13657 13658
mp 13591 13626 13659
mp 13573 13586 13660
mp 13568 13569 13661
mp 561 1845 13662
* 1 13561
+ 13664 142
* 13665 252
+ 13666 5
= 13563 13667
spec 13533 13665 1845
s 571
* 13670 13529
+ 469 13671
* 1 13529
+ 13673 469
* 13674 529
+ 13675 17
= 13672 13676
s 12748
* 12174 613
+ 13679 5
* 13678 13680
+ 613 13681
* 1 13680
+ 13683 613
* 13684 12175
+ 13685 5
= 13682 13686
all 13687
s 12771
* 12201 17
+ 13690 5
* 13689 13691
+ 17 13692
* 1 13691
+ 13694 17
* 13695 12202
+ 13696 5
= 13693 13697
all 13698
all 13699
spec 556 251 1845
spec 13700 142 13701
spec 13688 5 13702
spec 13677 1 13703
mp 13668 13669 13704
intro 13705
mp 13535 13663 13706
intro 13707
mp 13538 1845 13708
= 12826 13543
imp 13710 89
all 13711
imp 13712 89
* 11415 1
= 13714 5
imp 13715 89
all 13716
imp 13717 89
+ 791 5
= 13719 11452
imp 13720 89
all 13721
imp 13722 89
imp 13723 89
imp 11451 13724
imp 13725 89
imp 13718 13726
imp 11459 13727
+ 13679 127
* 13477 13729
= 184 11461
imp 13731 89
all 13732
imp 13733 89
+ 11466 17
= 824 13735
imp 13736 89
all 13737
imp 13738 89
imp 13739 89
imp 13734 13740
imp 13741 89
* 11461 1
= 13743 5
imp 13744 89
all 13745
imp 13746 89
+ 824 5
= 13748 13735
imp 13749 89
all 13750
imp 13751 89
imp 13752 89
imp 13734 13753
imp 13754 89
imp 13747 13755
imp 13742 13756
all 13757
= 184 11978
imp 13759 89
all 13760
imp 13761 89
+ 11983 17
= 2215 13763
imp 13764 89
all 13765
imp 13766 89
imp 13767 89
imp 13762 13768
imp 13769 89
* 11978 1
= 13771 5
imp 13772 89
all 13773
imp 13774 89
+ 2215 5
= 13776 13763
imp 13777 89
all 13778
imp 13779 89
imp 13780 89
imp 13762 13781
imp 13782 89
imp 13775 13783
imp 13770 13784
all 13785
all 13786
= 2253 563
imp 13788 89
all 13789
imp 13790 89
imp 13791 89
imp 561 13792
imp 13793 89
+ 2253 5
= 13795 563
imp 13796 89
all 13797
imp 13798 89
imp 13799 89
imp 561 13800
imp 13801 89
imp 575 13802
imp 13794 13803
all 13804
all 13805
all 13806
spec 589 613 1845
spec 13807 469 13808
spec 13787 5 13809
spec 13758 1 13810
spec 13728 13730 13811
mp 629 13812 1845
= 12826 13540
imp 13814 89
all 13815
imp 13816 89
* 874 620
s 13818
* 13819 142
s 13820
= 13714 13821
imp 13822 89
all 13823
imp 13824 89
* 13821 5
= 13714 13826
imp 13827 89
all 13828
imp 13829 89
imp 13825 13830
= 13743 17
imp 13832 89
all 13833
imp 13834 89
= 13743 69
imp 13836 89
all 13837
imp 13838 89
imp 13835 13839
all 13840
spec 369 13474 1845
spec 13841 13477 13842
spec 13831 13729 13843
= 7 613
imp 13845 89
all 13846
imp 13847 89
* 6 620
s 13849
* 13850 1
= 13851 13821
imp 13852 89
all 13853
imp 13854 89
imp 13848 13855
spec 13856 5 1845
mp 612 13857 1845
mp 13817 13844 13858
mp 13713 13813 13859
intro 13860
intro 13861
gen 13862
gen 13863
mp 13555 13709 13864
intro 13865
mp 13558 13564 13866
intro 13867
mp 13526 1845 13868
intro 13869
gen 13870
mp 13485 13508 13871
intro 13872
dne 13873
intro 13874
intro 13875
intro 13876
gen 13877
gen 13878
gen 13879
gen 13880
mp 653 13472 13881
intro 13882
mp 561 1845 1845
intro 13884
intro 13885
mp 569 1845 13886
intro 13887
dne 13888
mp 561 1845 13889
mp 567 1845 1845
intro 13891
intro 13892
mp 569 1845 13893
intro 13894
dne 13895
+ 613 17
= 13897 13509
imp 13898 89
all 13899
imp 13900 89
= 12748 17
imp 13902 89
all 13903
+ 12207 142
= 2757 13905
imp 13906 89
all 13907
imp 13908 89
* 8 12175
+ 13910 127
= 13897 13911
spec 13907 8 1845
* 18 12202
+ 13914 142
= 11916 13915
* 5 12175
+ 13917 127
= 1 620
refl 613
law 13920
subst 13919 613 13918 1845 13921
* 17 12202
+ 13923 142
+ 13924 1
= 13925 13915
* 12202 5
= 1 13927
refl 12748
law 13929
subst 13928 12748 17 1845 13930
subst 1571 17 12748 13931 4375
+ 13924 13927
= 13933 1
* 142 469
* 1 13935
* 5 13935
* 5 469
+ 13938 127
+ 13937 13939
+ 5 13940
+ 7147 13941
+ 13936 13942
+ 1 13943
= 1 13915
= 13915 1
+ 13937 13938
+ 5 13947
+ 7147 13948
+ 13936 13949
+ 1 13950
+ 13951 127
* 469 613
* 5 13953
* 5 613
* 17 13953
* 17 613
+ 13956 13957
+ 17 13958
+ 13955 13959
+ 13954 13960
+ 5 13961
+ 13962 142
= 13963 1
+ 13950 127
+ 1 13965
+ 13961 142
+ 5 13967
= 13968 8
= 13967 1
+ 13949 127
+ 13936 13971
+ 13960 142
+ 13954 13973
+ 13954 1
= 13974 13975
= 13973 1
+ 13948 127
+ 7147 13978
+ 13959 142
+ 13955 13980
+ 13955 1
= 13981 13982
= 13980 1
+ 13947 127
+ 5 13985
+ 13958 142
+ 17 13987
= 13988 25
+ 13958 1
+ 13957 1
+ 13956 13991
= 13990 13992
* 613 620
* 127 13994
+ 13995 5
+ 13996 1
+ 13995 8
= 13997 13998
all 13999
spec 23 13937 1845
spec 14000 13938 14001
spec 13993 127 14002
refl 13986
law 14004
subst 13989 13985 13940 14003 14005
+ 13959 1
+ 17 13990
= 14007 14008
spec 7060 13947 7061
spec 14009 127 14010
subst 13984 13986 13941 14006 14011
refl 13979
law 14013
subst 13983 13978 13941 14012 14014
+ 13960 1
+ 13955 14007
= 14016 14017
* 17 620
+ 14019 5
+ 14020 1
+ 14019 8
= 14021 14022
all 14023
spec 23 7147 1845
spec 14024 13948 14025
spec 14018 127 14026
subst 13977 13979 13942 14015 14027
refl 13972
law 14029
subst 13976 13971 13942 14028 14030
+ 13961 1
+ 13954 14016
= 14032 14033
* 17 13994
+ 14035 5
+ 14036 1
+ 14035 8
= 14037 14038
all 14039
spec 23 13936 1845
spec 14040 13949 14041
spec 14034 127 14042
subst 13970 13972 13943 14031 14043
refl 13966
law 14045
subst 13969 13965 13943 14044 14046
+ 13962 1
+ 5 14032
= 14048 14049
spec 23 1 1845
spec 22 13950 14051
spec 14050 127 14052
subst 13964 13966 13944 14047 14053
= 13915 2425
= 13914 1
+ 13935 469
+ 51 14057
* 13 14058
+ 5 17
+ 13953 613
+ 51 14061
* 14060 14062
= 14063 1
+ 13936 7147
+ 1 14065
+ 14066 13948
+ 13954 13955
+ 5 14068
+ 14069 13959
= 14070 1
+ 14065 13948
+ 1 14072
+ 14068 13959
+ 5 14074
= 14075 8
+ 14068 1
+ 13954 13982
= 14077 14078
spec 14040 7147 14041
spec 14079 13948 14080
refl 14073
law 14082
subst 14076 14072 13950 14081 14083
+ 14069 1
+ 5 14077
= 14085 14086
spec 22 14065 14051
spec 14087 13948 14088
subst 14071 14073 13951 14084 14089
* 1 14058
* 5 14058
+ 14091 14092
* 5 14062
* 17 14062
+ 14094 14095
= 14096 1
+ 14066 14092
+ 14069 14095
= 14099 14085
= 14095 1
* 5 14057
+ 7261 14102
* 17 51
* 17 14061
+ 14104 14105
= 14106 1
+ 5 14102
+ 17 14105
= 14109 25
+ 13953 1
* 17 14111
+ 13956 70
= 14112 14113
* 127 8
+ 163 358
= 14115 14116
all 14117
spec 74 5 1845
spec 14118 13935 14119
spec 14114 469 14120
refl 14108
law 14122
subst 14110 14102 13947 14121 14123
+ 1 14105
= 14106 14125
refl 14103
law 14127
subst 14126 7261 5 9728 14128
subst 14107 14108 13948 14124 14129
* 17 231
+ 14104 70
= 14131 14132
spec 14118 51 14119
spec 14133 14057 14134
subst 14101 14103 13948 14130 14135
refl 14098
law 14137
subst 14100 14092 13948 14136 14138
+ 1 14095
= 14096 14140
= 14094 1
* 1 14057
+ 52 14143
* 5 14061
+ 7261 14145
= 14146 1
+ 1 14143
+ 5 14145
= 14149 8
* 5 14111
+ 13954 59
= 14151 14152
spec 73 13935 7271
spec 14153 469 14154
refl 14148
law 14156
subst 14150 14143 14065 14155 14157
+ 1 14145
= 14146 14159
refl 14144
law 14161
subst 14160 52 1 7279 14162
subst 14147 14148 14066 14158 14163
spec 7286 14057 7287
subst 14142 14144 14066 14164 14165
refl 14093
law 14167
subst 14141 14091 14066 14166 14168
subst 14097 14098 14067 14139 14169
* 14060 1
+ 59 70
= 14171 14172
spec 80 1 1845
spec 79 5 14174
spec 14173 14058 14175
subst 14064 14093 14067 14170 14176
subst 14064 14067 13951 14090 14177
* 13 12175
* 14060 12202
= 14180 14171
= 12202 1
+ 14057 51
+ 14061 51
= 14184 1
+ 51 469
+ 13935 14186
+ 13953 231
+ 51 14111
= 14188 14189
+ 13994 8
+ 13994 1
+ 5 14192
= 14191 14193
all 14194
spec 34 13935 1845
spec 14195 51 14196
spec 14190 469 14197
+ 13935 3501
+ 613 51
+ 13953 14200
= 14201 14111
+ 1 613
= 2307 14203
spec 15 469 1845
spec 14204 51 14205
refl 14199
law 14207
subst 14202 3501 14186 14206 14208
+ 14061 1
+ 13953 2307
= 14210 14211
+ 13994 5
+ 14213 1
= 14214 14191
all 14215
spec 23 13935 1845
spec 14216 469 14217
spec 14212 51 14218
subst 14185 14199 14187 14209 14219
subst 14185 14187 14058 14198 14220
s 14057
= 1 14184
+ 14057 0
s 14224
+ 14061 0
s 14226
= 14227 208
add0 14057
law 14229
refl 14225
law 14231
subst 14228 14224 14057 14230 14232
addS 14057 0
law 14234
subst 14185 14225 14222 14233 14235
refl 14183
law 14237
subst 14223 14183 14222 14236 14238
= 12202 208
= 12201 1
* 2507 469
* 14186 613
= 14243 1
+ 469 13935
spec 14204 13935 14205
+ 13596 13935
* 51 613
+ 14248 13953
+ 1 13953
= 14249 14250
spec 56 469 1845
refl 14247
law 14253
subst 14251 13596 469 14252 14254
* 14186 1
+ 55 6477
= 14256 14257
spec 7192 142 7193
spec 14258 469 14259
subst 14244 14247 14245 14255 14260
subst 14244 14245 14057 14246 14261
* 1 613
= 12201 14263
= 664 1
= 1 3501
= 3501 1
= 3055 208
add0 142
law 14269
refl 3575
law 14271
subst 14268 3574 142 14270 14272
addS 142 0
law 14274
subst 14267 3575 662 14273 14275
refl 2422
law 14277
subst 14266 2422 662 14276 14278
subst 14265 2422 2507 3507 14279
refl 12174
law 14281
subst 14264 662 2507 14280 14282
subst 14241 14242 14057 14262 14283
refl 12175
law 14285
subst 14240 12174 14057 14284 14286
subst 14182 14222 14183 14239 14287
subst 14182 14183 14058 14221 14288
refl 14179
law 14290
subst 14181 12175 14058 14289 14291
= 13914 12207
spec 6407 1 6408
refl 13910
law 14295
subst 14293 8 13 14294 14296
subst 14056 14179 14059 14292 14297
subst 14056 14059 13951 14178 14298
refl 13911
law 14300
subst 14055 13910 13951 14299 14301
subst 13946 13952 13944 14054 14302
subst 13945 13911 13944 14303 14301
+ 13941 14066
+ 13957 142
+ 13956 14306
+ 17 14307
+ 14308 14069
= 14309 1
+ 7147 13940
+ 13936 14311
+ 1 14312
+ 5 14313
+ 13955 14307
+ 13954 14315
+ 5 14316
+ 17 14317
= 14318 1
+ 5 14312
+ 1 14320
+ 17 14316
+ 5 14322
= 14323 8
= 14322 1
+ 5 14311
+ 13936 14326
+ 17 14315
+ 13954 14328
= 14329 13975
+ 17 13982
+ 13955 25
= 14331 14332
spec 7046 7147 7047
spec 14333 13940 14334
refl 14327
law 14336
subst 14330 14326 13942 14335 14337
+ 17 13975
+ 13954 25
= 14339 14340
spec 7046 13936 7047
spec 14341 14311 14342
subst 14325 14327 13943 14338 14343
refl 14321
law 14345
subst 14324 14320 13943 14344 14346
spec 7046 1 7047
spec 32 14312 14348
subst 14319 14321 13944 14347 14349
+ 13940 14066
+ 5 14351
+ 14307 14069
+ 17 14353
= 14354 25
= 14353 1
+ 7147 13939
+ 13936 14357
+ 1 14358
+ 13937 14359
+ 13955 14306
+ 13954 14361
+ 5 14362
+ 13956 14363
= 14364 1
+ 13937 14358
+ 1 14366
+ 13956 14362
+ 5 14368
= 14369 8
= 14368 1
+ 13937 14357
+ 13936 14372
+ 13956 14361
+ 13954 14374
= 14375 13975
+ 13956 13982
+ 13956 1
+ 13955 14378
= 14377 14379
+ 13995 1
+ 5 14381
= 13998 14382
all 14383
spec 34 13937 1845
spec 14384 7147 14385
spec 14380 13939 14386
refl 14373
law 14388
subst 14376 14372 14311 14387 14389
+ 13956 13975
+ 13954 14378
= 14391 14392
spec 14384 13936 14385
spec 14393 14357 14394
subst 14371 14373 14312 14390 14395
refl 14367
law 14397
subst 14370 14366 14312 14396 14398
+ 13956 8
+ 5 14378
= 14400 14401
spec 14384 1 14385
spec 14402 14358 14403
subst 14365 14367 14313 14399 14404
+ 13939 14066
+ 13937 14406
+ 14306 14069
+ 13956 14408
= 14409 14378
= 14408 1
+ 7147 127
+ 13936 14412
+ 1 14413
+ 13938 14414
+ 13955 142
+ 13954 14416
+ 5 14417
+ 13957 14418
= 14419 1
+ 13938 14413
+ 1 14421
+ 13957 14417
+ 5 14423
= 14424 8
= 14423 1
+ 13938 14412
+ 13936 14427
+ 13957 14416
+ 13954 14429
= 14430 13975
+ 13957 13982
+ 13955 13991
= 14432 14433
* 127 620
+ 14435 8
+ 14435 1
+ 5 14437
= 14436 14438
all 14439
spec 34 13938 1845
spec 14440 7147 14441
spec 14434 127 14442
refl 14428
law 14444
subst 14431 14427 14357 14443 14445
+ 13957 13975
+ 13954 13991
= 14447 14448
spec 14440 13936 14441
spec 14449 14412 14450
subst 14426 14428 14358 14446 14451
refl 14422
law 14453
subst 14425 14421 14358 14452 14454
+ 13957 8
+ 5 13991
= 14456 14457
spec 14440 1 14441
spec 14458 14413 14459
subst 14420 14422 14359 14455 14460
+ 127 14066
+ 13938 14462
+ 142 14069
+ 13957 14464
= 14465 13991
= 14464 1
+ 127 14065
+ 1 14468
+ 142 14068
+ 5 14470
= 14471 8
= 14470 1
+ 127 7147
+ 13936 14474
+ 142 13955
+ 13954 14476
= 14477 13975
spec 2426 7147 2427
refl 14475
law 14480
subst 14478 14474 14412 14479 14481
+ 142 13975
+ 13954 143
= 14483 14484
spec 2438 13936 2439
spec 14485 7147 14486
subst 14473 14475 14413 14482 14487
refl 14469
law 14489
subst 14472 14468 14413 14488 14490
spec 2438 1 2439
spec 7207 14065 14492
subst 14467 14469 14414 14491 14493
refl 14463
law 14495
subst 14466 14462 14414 14494 14496
+ 14306 1
+ 13957 143
= 14498 14499
+ 14435 5
+ 14501 1
= 14502 14436
all 14503
spec 23 13938 1845
spec 14504 127 14505
spec 14500 14066 14506
subst 14411 14463 14415 14497 14507
subst 14411 14415 14359 14461 14508
refl 14407
law 14510
subst 14410 14406 14359 14509 14511
+ 14307 1
+ 13956 14498
= 14513 14514
spec 14000 13939 14001
spec 14515 14066 14516
subst 14356 14407 14360 14512 14517
subst 14356 14360 14313 14405 14518
refl 14352
law 14520
subst 14355 14351 14313 14519 14521
+ 14308 1
+ 17 14513
= 14523 14524
spec 7060 13940 7061
spec 14525 14066 14526
subst 14310 14352 14314 14522 14527
subst 14310 14314 13944 14350 14528
+ 13941 12748
+ 14308 13927
= 14531 14523
= 13927 1
* 14058 1
* 14062 5
= 14535 1
* 14057 1
+ 55 14537
* 14061 5
+ 232 14539
= 14540 1
+ 1 14537
+ 5 14539
= 14543 8
= 14539 1
* 13935 1
+ 14546 6477
* 13953 5
+ 14548 8481
= 14549 1
+ 13936 6477
+ 13954 8481
= 14552 13975
= 6488 14263
spec 66 469 1845
spec 14554 1 14555
refl 14551
law 14557
subst 14553 6477 7147 14556 14558
= 14549 8546
= 14548 1
* 142 7147
* 469 13955
= 14563 1
* 7117 469
* 13938 1
* 5 6477
= 14566 14567
spec 86 1 1845
spec 85 142 14569
spec 14568 469 14570
* 6468 469
* 7139 613
= 14573 14263
refl 14572
law 14575
subst 14574 6468 7117 7150 14576
= 1 14573
* 7139 1
* 469 59
= 14579 14580
spec 11041 1 11042
spec 14581 469 14582
subst 14578 14572 14562 14583 14576
subst 14564 14572 14565 14577 14584
subst 14564 14565 13936 14571 14585
* 142 6477
* 469 8481
= 14588 6477
refl 14587
law 14590
subst 14589 6477 7147 14556 14591
* 13953 1
* 469 6488
= 14593 14594
spec 11041 469 11042
spec 14595 1 14596
subst 14561 14587 14562 14592 14597
subst 14561 14562 13936 14586 14598
refl 14547
law 14600
subst 14560 14546 13936 14599 14601
subst 14550 14551 14065 14559 14602
* 14061 1
+ 14593 6488
= 14604 14605
* 14213 1
* 13994 1
+ 14608 59
= 14607 14609
all 14610
spec 80 13935 1845
spec 14611 469 14612
spec 14606 1 14613
subst 14545 14547 14065 14603 14614
refl 14542
law 14616
subst 14544 14537 14065 14615 14617
+ 1 14539
= 14540 14619
refl 14538
law 14621
subst 14620 55 1 7181 14622
subst 14541 14542 14066 14618 14623
* 14062 1
+ 55 14604
= 14625 14626
spec 7192 14057 7193
spec 14627 1 14628
subst 14536 14538 14066 14624 14629
= 13927 64
subst 14631 12175 14058 14289 13930
subst 14533 14534 14066 14630 14632
refl 14530
law 14634
subst 14532 12748 14066 14633 14635
+ 1 13927
= 13933 14637
= 13924 1
= 13924 2425
= 13923 1
= 13923 70
refl 13917
law 14643
subst 14642 12175 14058 14289 14644
subst 14641 14092 13948 14136 14645
refl 13918
law 14647
subst 14640 13917 13948 14646 14648
subst 14639 13978 13941 14012 14649
+ 13918 12748
refl 14651
law 14652
subst 14638 13918 13941 14650 14653
subst 13934 14530 14305 14636 14654
subst 13934 14305 13944 14529 14655
subst 13934 13944 13911 14304 14656
subst 13926 12748 17 13932 14657
subst 13916 13918 613 13922 14658
mp 13912 13913 14659
intro 14660
mp 13909 1845 14661
intro 14662
gen 14663
mp 13904 1845 14664
intro 14665
dne 14666
mp 13901 1845 14667
intro 14668
gen 14669
mp 566 13896 14670
intro 14671
dne 14672
mp 580 13890 14673
intro 14674
intro 14675
intro 14676
gen 14677
gen 14678
gen 14679
gen 14680
gen 14681
mp 590 13883 14682
intro 14683
+ 9779 17
* 767 14685
+ 127 14686
= 14687 1
* 1 7143
* 17 127
* 1 14690
* 17 9742
* 1 14692
+ 17 14690
+ 5 14694
+ 14693 14695
+ 14691 14696
+ 14689 14697
+ 64 14698
* 5 14685
+ 14700 127
* 14701 662
+ 14702 17
= 1 14703
= 14703 1
+ 14693 14694
+ 14691 14706
+ 14689 14707
+ 64 14708
+ 14709 5
* 5 10383
* 127 142
* 5 14712
* 127 9795
* 5 14714
+ 127 14712
+ 14715 14716
+ 14713 14717
+ 14711 14718
+ 9696 14719
+ 14720 17
= 14721 1
+ 14708 5
+ 64 14723
+ 14719 17
+ 9696 14725
+ 9696 1
= 14726 14727
= 14725 1
+ 14707 5
+ 14689 14730
+ 14718 17
+ 14711 14732
+ 14711 1
= 14733 14734
= 14732 1
+ 14706 5
+ 14691 14737
+ 14717 17
+ 14713 14739
+ 14713 1
= 14740 14741
= 14739 1
+ 14694 5
+ 14693 14744
+ 14716 17
+ 14715 14746
+ 14715 1
= 14747 14748
= 14746 1
+ 5 14690
+ 17 14751
+ 127 25
+ 17 128
= 14753 14754
spec 7208 5 7209
spec 14755 14690 14756
+ 14690 5
+ 17 14758
+ 14712 17
+ 127 14760
= 14761 128
+ 14712 1
+ 1 14712
= 14763 14764
spec 15 14690 1845
spec 14765 5 14766
refl 14759
law 14768
subst 14762 14758 14751 14767 14769
+ 14716 1
+ 127 14763
= 14771 14772
spec 7222 14690 7223
spec 14773 5 14774
subst 14750 14759 14752 14770 14775
subst 14750 14752 14695 14757 14776
refl 14745
law 14778
subst 14749 14744 14695 14777 14779
+ 14717 1
+ 14715 14771
= 14781 14782
* 142 9902
* 17 14784
+ 14785 5
+ 14786 1
+ 14785 8
= 14787 14788
all 14789
spec 23 14693 1845
spec 14790 14694 14791
spec 14783 5 14792
subst 14743 14745 14696 14780 14793
refl 14738
law 14795
subst 14742 14737 14696 14794 14796
+ 14718 1
+ 14713 14781
= 14798 14799
* 17 13935
+ 14801 5
+ 14802 1
+ 14801 8
= 14803 14804
all 14805
spec 23 14691 1845
spec 14806 14706 14807
spec 14800 5 14808
subst 14736 14738 14697 14797 14809
refl 14731
law 14811
subst 14735 14730 14697 14810 14812
+ 14719 1
+ 14711 14798
= 14814 14815
* 127 469
* 17 14817
+ 14818 5
+ 14819 1
+ 14818 8
= 14820 14821
all 14822
spec 23 14689 1845
spec 14823 14707 14824
spec 14816 5 14825
subst 14729 14731 14698 14813 14826
refl 14724
law 14828
subst 14728 14723 14698 14827 14829
+ 14720 1
+ 9696 14814
= 14831 14832
+ 14758 1
+ 14690 8
= 14834 14835
all 14836
spec 23 64 1845
spec 14837 14708 14838
spec 14833 5 14839
subst 14722 14724 14699 14830 14840
= 14703 42
= 14702 1
+ 14691 17
+ 64 14844
* 14845 2404
+ 14713 127
+ 9696 14847
* 14848 2507
= 14849 1
+ 64 14689
+ 14851 14707
+ 9696 14711
+ 14853 1
+ 9696 14734
= 14854 14855
spec 14837 14689 14838
spec 14856 14707 14857
* 64 2404
* 14844 2404
+ 14859 14860
* 9696 2507
* 14847 2507
+ 14862 14863
= 14864 1
+ 14851 14860
+ 14853 14863
= 14867 14854
= 14863 1
+ 14691 14693
+ 14870 14694
+ 14713 14715
+ 14872 1
+ 14713 14748
= 14873 14874
spec 14806 14693 14807
spec 14875 14694 14876
* 14691 2404
* 17 2404
+ 14878 14879
* 14713 2507
* 127 2507
+ 14881 14882
= 14883 1
+ 14870 14879
+ 14872 14882
= 14886 14873
= 14882 1
+ 14104 14690
* 127 51
+ 14890 14712
= 14891 14764
spec 53 17 1845
refl 14889
law 14894
subst 14892 14104 17 14893 14895
* 127 231
+ 14890 358
= 14897 14898
* 142 8
+ 7629 6468
= 14900 14901
all 14902
spec 74 17 1845
spec 14903 51 14904
spec 14899 127 14905
subst 14888 14889 14694 14896 14906
refl 14885
law 14908
subst 14887 14879 14694 14907 14909
+ 1 14882
= 14883 14911
= 14881 1
* 14691 51
* 14691 127
+ 14914 14915
* 14713 51
* 14713 142
+ 14917 14918
= 14919 1
+ 14691 14915
+ 14713 14918
= 14922 14741
= 14918 1
* 14690 127
* 1 14925
* 14712 142
* 5 14927
= 14928 59
* 14712 1
* 127 6468
= 14930 14931
= 11026 11021
all 14933
spec 86 17 1845
spec 14934 127 14935
spec 14932 127 14936
refl 14926
law 14938
subst 14929 14925 14692 14937 14939
* 14713 1
* 5 14930
= 14941 14942
spec 85 14690 14569
spec 14943 127 14944
subst 14924 14926 14693 14940 14945
refl 14921
law 14947
subst 14923 14915 14693 14946 14948
+ 1 14918
= 14919 14950
spec 53 14691 1845
refl 14916
law 14953
subst 14951 14914 14691 14952 14954
subst 14920 14921 14870 14949 14955
* 14713 231
+ 14917 14941
= 14957 14958
* 14801 8
* 14801 5
* 14801 1
+ 14961 14962
= 14960 14963
all 14964
spec 74 14691 1845
spec 14965 51 14966
spec 14959 127 14967
subst 14913 14916 14870 14956 14968
refl 14880
law 14970
subst 14912 14878 14870 14969 14971
subst 14884 14885 14871 14910 14972
* 14847 1
+ 14941 358
= 14974 14975
* 14802 1
+ 14962 59
= 14977 14978
all 14979
spec 80 14691 1845
spec 14980 17 14981
spec 14976 2404 14982
subst 14869 14880 14871 14973 14983
subst 14869 14871 14707 14877 14984
refl 14866
law 14986
subst 14868 14860 14707 14985 14987
+ 1 14863
= 14864 14989
= 14862 1
* 64 51
* 64 127
+ 14992 14993
* 9696 51
* 9696 142
+ 14995 14996
= 14997 1
+ 64 14993
+ 9696 14996
= 15000 14727
* 9696 1
* 5 70
= 15002 15003
spec 85 5 14569
spec 15004 127 15005
refl 14999
law 15007
subst 15001 14993 14689 15006 15008
+ 1 14996
= 14997 15010
spec 53 64 1845
refl 14994
law 15013
subst 15011 14992 64 15012 15014
subst 14998 14999 14851 15009 15015
* 9696 231
+ 14995 15002
= 15017 15018
* 14690 8
* 14690 5
* 14690 1
+ 15021 15022
= 15020 15023
all 15024
spec 74 64 1845
spec 15025 51 15026
spec 15019 127 15027
subst 14991 14994 14851 15016 15028
refl 14861
law 15030
subst 14990 14859 14851 15029 15031
subst 14865 14866 14852 14988 15032
* 14848 1
+ 15002 14974
= 15034 15035
* 14758 1
+ 15022 59
= 15037 15038
all 15039
spec 80 64 1845
spec 15040 14844 15041
spec 15036 2404 15042
subst 14850 14861 14852 15033 15043
subst 14850 14852 14709 14858 15044
* 14845 403
* 14848 662
= 15047 15034
refl 15046
law 15049
subst 15048 403 2404 3588 15050
* 1 662
= 14702 15052
= 14701 1
+ 64 14691
+ 15055 17
+ 9696 14713
+ 15057 1
+ 9696 14741
= 15058 15059
spec 14837 14691 14838
spec 15060 17 15061
= 14701 11916
= 14700 1
* 1 14751
* 5 25
+ 9696 59
= 15066 15067
spec 73 5 7271
spec 15068 14690 15069
= 14700 59
= 14685 1
= 14685 42
spec 10390 17 10391
refl 546
law 15075
subst 15073 453 14690 15074 15076
subst 15072 14758 14751 14767 15077
refl 549
law 15079
subst 15071 546 14751 15078 15080
subst 15064 15065 15055 15070 15081
refl 550
law 15083
subst 15063 549 15055 15082 15084
subst 15054 15056 14845 15062 15085
refl 551
law 15087
subst 15053 550 14845 15086 15088
subst 14843 15046 14846 15051 15089
subst 14843 14846 14709 15045 15090
refl 552
law 15092
subst 14842 551 14709 15091 15093
subst 14705 14710 14699 14841 15094
subst 14704 552 14699 15095 15093
+ 14693 14751
+ 14691 15097
+ 14689 15098
+ 64 15099
+ 17 15100
+ 17 14712
+ 14715 15102
+ 14713 15103
+ 14711 15104
+ 9696 15105
+ 127 15106
= 15107 1
+ 17 15099
+ 64 15109
+ 127 15105
+ 9696 15111
= 15112 14727
= 15111 1
+ 17 15098
+ 14689 15115
+ 127 15104
+ 14711 15117
= 15118 14734
= 15117 1
+ 17 15097
+ 14691 15121
+ 127 15103
+ 14713 15123
= 15124 14741
= 15123 1
+ 14693 14752
+ 127 15102
+ 14715 15128
= 15129 14748
refl 15127
law 15131
subst 15130 14752 14695 14757 15132
+ 127 14748
+ 14715 128
= 15134 15135
spec 7208 14693 7209
spec 15136 14751 15137
subst 15126 15127 14696 15133 15138
refl 15122
law 15140
subst 15125 15121 14696 15139 15141
+ 127 14741
+ 14713 128
= 15143 15144
spec 7208 14691 7209
spec 15145 15097 15146
subst 15120 15122 14697 15142 15147
refl 15116
law 15149
subst 15119 15115 14697 15148 15150
+ 127 14734
+ 14711 128
= 15152 15153
spec 7208 14689 7209
spec 15154 15098 15155
subst 15114 15116 14698 15151 15156
refl 15110
law 15158
subst 15113 15109 14698 15157 15159
+ 127 14727
+ 9696 128
= 15161 15162
spec 7208 64 7209
spec 15163 15099 15164
subst 15108 15110 14699 15160 15165
= 14687 128
= 14686 1
+ 1 7156
+ 51 15169
* 15170 14751
* 5 142
+ 5 15172
+ 51 15173
* 15174 15102
= 15175 1
+ 14689 14870
+ 64 15177
+ 14751 15178
+ 14711 14872
+ 9696 15180
+ 15102 15181
= 15182 1
+ 14693 14690
+ 14691 15184
+ 14689 15185
+ 64 15186
+ 5 15187
+ 14715 14712
+ 14713 15189
+ 14711 15190
+ 9696 15191
+ 17 15192
= 15193 1
+ 5 15186
+ 64 15195
+ 17 15191
+ 9696 15197
= 15198 14727
= 15197 1
+ 5 15185
+ 14689 15201
+ 17 15190
+ 14711 15203
= 15204 14734
= 15203 1
+ 5 15184
+ 14691 15207
+ 17 15189
+ 14713 15209
= 15210 14741
+ 17 14748
+ 14715 25
= 15212 15213
spec 7046 14693 7047
spec 15214 14690 15215
refl 15208
law 15217
subst 15211 15207 15097 15216 15218
+ 17 14741
+ 14713 25
= 15220 15221
spec 7046 14691 7047
spec 15222 15184 15223
subst 15206 15208 15098 15219 15224
refl 15202
law 15226
subst 15205 15201 15098 15225 15227
+ 17 14734
+ 14711 25
= 15229 15230
spec 7046 14689 7047
spec 15231 15185 15232
subst 15200 15202 15099 15228 15233
refl 15196
law 15235
subst 15199 15195 15099 15234 15236
+ 17 14727
+ 9696 25
= 15238 15239
spec 7046 64 7047
spec 15240 15186 15241
subst 15194 15196 15100 15237 15242
+ 14690 15178
+ 5 15244
+ 14712 15181
+ 17 15246
= 15247 25
= 15246 1
+ 14690 15177
+ 64 15250
+ 14712 15180
+ 9696 15252
= 15253 14727
= 15252 1
+ 14690 14870
+ 14689 15256
+ 14712 14872
+ 14711 15258
= 15259 14734
= 15258 1
+ 14690 14693
+ 14691 15262
+ 14712 14715
+ 14713 15264
= 15265 14741
spec 14765 14693 14766
refl 15263
law 15268
subst 15266 15262 15184 15267 15269
+ 14712 14741
+ 14713 14763
= 15271 15272
+ 13935 8
+ 13935 1
+ 5 15275
= 15274 15276
all 15277
spec 34 14690 1845
spec 15278 14691 15279
spec 15273 14693 15280
subst 15261 15263 15185 15270 15281
refl 15257
law 15283
subst 15260 15256 15185 15282 15284
+ 14712 14734
+ 14711 14763
= 15286 15287
spec 15278 14689 15279
spec 15288 14870 15289
subst 15255 15257 15186 15285 15290
refl 15251
law 15292
subst 15254 15250 15186 15291 15293
+ 14712 14727
+ 9696 14763
= 15295 15296
spec 15278 64 15279
spec 15297 15177 15298
subst 15249 15251 15187 15294 15299
refl 15245
law 15301
subst 15248 15244 15187 15300 15302
+ 15102 1
+ 17 14763
= 15304 15305
spec 7060 14690 7061
spec 15306 15178 15307
subst 15183 15245 15188 15303 15308
subst 15183 15188 15100 15243 15309
* 51 14751
* 15169 14751
+ 15311 15312
* 51 15102
* 15173 15102
+ 15314 15315
= 15316 1
+ 14751 15312
+ 15102 15315
= 15319 15304
= 15315 1
+ 14689 14693
+ 15055 15322
+ 14711 14715
+ 15057 15324
= 15325 1
+ 14691 15322
+ 64 15327
+ 14713 15324
+ 9696 15329
= 15330 14727
+ 14713 14734
+ 14711 14741
= 15332 15333
+ 14801 1
+ 5 15335
= 14804 15336
all 15337
spec 34 14691 1845
spec 15338 14689 15339
spec 15334 14693 15340
refl 15328
law 15342
subst 15331 15327 15177 15341 15343
spec 15060 15322 15061
subst 15326 15328 15178 15344 15345
* 7156 14751
+ 15065 15347
* 5 15102
* 15172 15102
+ 15349 15350
= 15351 1
+ 15055 15347
+ 15057 15350
= 15354 15058
= 15350 1
* 7156 5
* 7156 14690
+ 15357 15358
* 15172 17
* 15172 14712
+ 15360 15361
= 15362 1
+ 14689 15358
+ 14711 15361
= 15365 14734
= 15361 1
* 127 14690
* 1 15368
* 142 14712
* 5 15370
= 15371 59
= 15370 1
* 453 127
* 9779 142
= 15375 7117
refl 15374
law 15377
subst 15376 453 14690 15074 15378
= 1 15375
* 9779 1
* 142 358
= 15381 15382
all 14581
spec 86 127 1845
spec 15384 17 15385
spec 15383 127 15386
subst 15380 15374 15368 15387 15378
subst 15373 15374 14925 15379 15388
subst 15373 14925 14692 14937 15389
refl 15369
law 15391
subst 15372 15368 14692 15390 15392
* 15172 1
* 5 6468
= 15394 15395
spec 85 127 14569
spec 15396 14690 15397
subst 15367 15369 14693 15393 15398
refl 15364
law 15400
subst 15366 15358 14693 15399 15401
+ 1 15361
= 15362 15403
= 15360 1
* 1 163
* 5 161
= 15407 59
refl 15406
law 15409
subst 15408 163 7143 10392 15410
spec 15396 5 15397
subst 15405 15406 14689 15411 15412
refl 15359
law 15414
subst 15404 15357 14689 15413 15415
subst 15363 15364 15322 15402 15416
* 15172 25
+ 15360 15394
= 15418 15419
* 17 469
* 15421 8
* 15421 5
* 15421 1
+ 15423 15424
= 15422 15425
all 15426
spec 74 7156 1845
spec 15427 5 15428
spec 15420 14690 15429
subst 15356 15359 15322 15417 15430
refl 15353
law 15432
subst 15355 15347 15322 15431 15433
+ 1 15350
= 15351 15435
refl 15348
law 15437
subst 15436 15065 15055 15070 15438
subst 15352 15353 15323 15434 15439
* 15173 1
+ 59 15394
= 15441 15442
spec 79 7156 14174
spec 15443 14751 15444
subst 15321 15348 15323 15440 15445
subst 15321 15323 15178 15346 15446
refl 15318
law 15448
subst 15320 15312 15178 15447 15449
+ 1 15315
= 15316 15451
= 15314 1
* 51 14690
+ 232 15454
* 51 14712
+ 4650 15456
= 15457 1
+ 5 15454
+ 17 15456
= 15460 25
spec 56 14690 1845
refl 15459
law 15463
subst 15461 15454 14690 15462 15464
+ 1 15456
= 15457 15466
refl 15455
law 15468
subst 15467 232 5 10543 15469
subst 15458 15459 14751 15465 15470
* 51 25
+ 4650 55
= 15472 15473
spec 9341 5 9342
spec 15474 14690 15475
subst 15453 15455 14751 15471 15476
refl 15313
law 15478
subst 15452 15311 14751 15477 15479
subst 15317 15318 15179 15450 15480
* 15174 1
+ 55 15441
= 15482 15483
spec 7192 15169 7193
spec 15484 14751 15485
subst 15176 15313 15179 15481 15486
subst 15176 15179 15100 15310 15487
* 15170 546
* 15174 14685
= 15490 15482
refl 15489
law 15492
subst 15491 546 14751 15078 15493
* 1 14685
= 14686 15495
= 767 1
+ 15169 51
+ 15173 51
= 15499 1
+ 51 7156
+ 1 15501
+ 5 231
= 15503 2456
spec 34 1 1845
spec 33 51 15505
spec 15504 7156 15506
+ 7156 51
+ 1 15508
+ 15172 51
+ 5 15510
= 15511 8
+ 15172 1
+ 1 15172
= 15513 15514
spec 15 7156 1845
spec 15515 51 15516
refl 15509
law 15518
subst 15512 15508 15501 15517 15519
+ 15173 1
+ 5 15513
= 15521 15522
spec 22 7156 14051
spec 15523 51 15524
subst 15500 15509 15502 15520 15525
subst 15500 15502 15170 15507 15526
s 15169
= 1 15499
+ 15169 0
s 15530
+ 15173 0
s 15532
= 15533 208
add0 15169
law 15535
refl 15531
law 15537
subst 15534 15530 15169 15536 15538
addS 15169 0
law 15540
subst 15500 15531 15528 15539 15541
refl 15498
law 15543
subst 15529 15498 15528 15542 15544
= 767 208
= 669 1
* 2404 1
* 2507 5
= 15549 1
+ 55 358
+ 232 7629
= 15552 1
+ 1 358
+ 5 7629
= 15555 8
spec 10390 1 10391
refl 15554
law 15558
subst 15556 358 7156 15557 15559
+ 1 7629
= 15552 15561
refl 15551
law 15563
subst 15562 55 1 7181 15564
subst 15553 15554 15169 15560 15565
spec 10550 1 10551
subst 15550 15551 15169 15566 15567
= 669 64
refl 408
law 15570
subst 15569 403 2404 3588 15571
subst 15547 15548 15169 15568 15572
refl 545
law 15574
subst 15546 408 15169 15573 15575
subst 15497 15528 15498 15545 15576
subst 15497 15498 15170 15527 15577
refl 547
law 15579
subst 15496 545 15170 15578 15580
subst 15168 15489 15171 15494 15581
subst 15168 15171 15100 15488 15582
refl 548
law 15584
subst 15167 547 15100 15583 15585
subst 14688 15101 14699 15166 15586
subst 14688 14699 552 15096 15587
gen 15588
gen 15589
gen 15590
gen 15591
mp 557 14684 15592
intro 15593
imp 524 13481
all 15595
imp 15596 89
all 15597
imp 15598 89
imp 219 15599
all 15600
spec 15600 1 1845
mp 107 15602 10292
intro 15603
imp 407 13481
all 15605
imp 15606 89
all 15607
imp 15608 89
imp 484 15609
imp 15600 15610
all 15611
imp 9076 535
all 15613
imp 15614 89
all 15615
imp 15616 89
imp 112 15617
ind 15600
* 6 127
s 15620
* 15621 1
* 252 0
s 15623
= 15622 15624
imp 15625 89
all 15626
imp 15627 89
imp 9076 15628
all 15629
spec 15615 0 1845
mp 15630 15631 9091
intro 15632
intro 15633
mp 15618 15619 15634
spec 12707 5 12708
mp 117 15636 12710
mp 484 15637 1845
mp 219 1845 15638
= 7 662
imp 15640 89
all 15641
imp 15642 89
* 12202 17
s 15644
= 13491 15645
imp 15646 89
all 15647
imp 15648 89
imp 15643 15649
all 15650
imp 15651 89
all 15652
imp 15653 89
* 489 5
= 15655 13678
imp 15656 89
all 15657
imp 15658 89
imp 15659 89
all 15660
* 615 5
= 15662 13689
imp 15663 89
all 15664
imp 15665 89
imp 15666 89
all 15667
imp 15668 89
imp 9247 15669
imp 9925 15670
imp 12200 15671
imp 6506 15672
imp 4067 3972
imp 349 15674
all 15675
* 786 5
s 13714
= 15677 15678
imp 15679 89
all 15680
imp 15681 89
imp 15682 89
all 15683
imp 15684 89
imp 484 15685
imp 12323 15686
imp 15676 15687
imp 12246 15688
all 15689
= 231 620
imp 15691 89
all 15692
imp 15693 89
= 59 791
imp 15695 89
all 15696
imp 15697 89
imp 468 15698
imp 349 15699
all 15700
* 819 5
* 11535 1
s 15703
= 15702 15704
imp 15705 89
all 15706
imp 15707 89
imp 15708 89
all 15709
imp 15710 89
imp 484 15711
imp 480 15712
imp 15701 15713
imp 15694 15714
all 15715
all 15716
spec 505 127 1845
spec 15717 17 15718
spec 15690 17 15719
spec 15673 5 15720
mp 464 15721 1845
mp 476 15722 1845
mp 9921 15723 9955
mp 841 15724 1845
= 7 664
imp 15726 89
all 15727
imp 15728 89
* 13819 17
s 15730
= 13851 15731
imp 15732 89
all 15733
imp 15734 89
imp 15729 15735
all 15736
imp 15737 89
all 15738
imp 15739 89
= 7 874
imp 15741 89
all 15742
imp 15743 89
* 12462 1
* 12493 17
s 15746
= 15745 15747
imp 15748 89
all 15749
imp 15750 89
imp 15744 15751
all 15752
imp 15753 89
all 15754
imp 15755 89
* 142 15731
+ 15757 17
* 13819 15758
s 15759
= 13851 15760
imp 15761 89
all 15762
imp 15763 89
imp 15729 15764
all 15765
* 17 13678
+ 15767 1
spec 15754 15768 1845
* 819 1
= 15770 5
imp 15771 89
all 15772
imp 15773 89
s 13927
* 13540 15775
* 127 15775
+ 15777 5
* 12202 15778
s 15779
= 1 15760
* 13819 1
s 15782
* 142 15783
+ 15784 1
* 13819 15785
s 15786
* 13821 15783
= 15787 15788
* 12493 1
s 15790
* 5 15791
+ 15792 1
* 12493 15793
s 15794
* 12493 5
s 15796
* 15797 15791
= 15795 15798
all 15799
spec 516 12202 1845
spec 15800 127 15801
spec 15789 5 15802
refl 15780
law 15804
subst 15781 15780 15776 15803 15805
imp 3641 89
* 13821 15731
= 13851 15808
imp 15809 89
all 15810
imp 15811 89
* 12493 469
s 15813
= 15770 15814
imp 15815 89
all 15816
imp 15817 89
* 15814 5
= 15770 15819
imp 15820 89
all 15821
imp 15822 89
imp 15818 15823
= 13771 17
imp 15825 89
all 15826
imp 15827 89
= 13771 69
imp 15829 89
all 15830
imp 15831 89
imp 15828 15832
all 15833
* 208 613
s 15835
spec 369 15836 1845
spec 15834 13540 15837
spec 15824 15775 15838
= 7 469
imp 15840 89
all 15841
imp 15842 89
= 15745 15814
imp 15844 89
all 15845
imp 15846 89
imp 13848 15847
spec 15848 1 1845
spec 224 142 11098
spec 372 1 1845
spec 371 142 15851
mp 15729 15852 1845
mp 4059 15850 15853
mp 15807 15854 1845
mp 15843 15849 15855
mp 13855 15839 15856
mp 15812 1845 15857
intro 15858
* 12493 127
s 15860
* 15814 15861
= 15745 15862
imp 15863 89
all 15864
imp 15865 89
subst 918 1 142 1845 3728
* 874 791
s 15868
* 15869 1
= 15870 5
imp 15871 89
all 15872
imp 15873 89
* 15775 13540
= 1 15808
* 13821 1
* 1 13821
= 15877 15878
spec 66 13540 1845
spec 15879 15775 15880
refl 15776
law 15882
subst 15876 15776 15875 15881 15883
* 11505 1
= 15885 15731
imp 15886 89
all 15887
imp 15888 89
= 15870 15861
imp 15890 89
all 15891
imp 15892 89
* 15861 5
= 15870 15894
imp 15895 89
all 15896
imp 15897 89
imp 15893 15898
* 1609 824
s 15900
* 15901 1
= 15902 17
imp 15903 89
all 15904
imp 15905 89
= 15902 69
imp 15907 89
all 15908
imp 15909 89
imp 15906 15910
all 15911
spec 369 11476 1845
spec 15912 15775 15913
spec 15899 13540 15914
* 11476 17
= 15916 15775
spec 15887 17 1845
mp 15917 15918 1845
intro 15919
mp 15889 15915 15920
subst 15874 15875 15776 15884 15921
subst 15866 142 1 15867 15922
mp 15812 1845 15923
intro 15924
mp 15807 15859 15925
intro 15926
dne 15927
subst 15774 15776 15780 15806 15928
intro 15929
gen 15930
mp 15766 15769 15931
intro 15932
mp 15756 1845 15933
intro 15934
gen 15935
mp 15658 1845 15936
intro 15937
dne 15938
mp 15740 1845 15939
intro 15940
gen 15941
mp 15661 15725 15942
intro 15943
dne 15944
mp 15654 1845 15945
intro 15946
gen 15947
mp 15598 15639 15948
intro 15949
dne 15950
intro 15951
intro 15952
gen 15953
mp 15612 15635 15954
mp 15601 15604 15955
intro 15956
intro 15957
gen 15958
gen 15959
mp 544 15594 15960
intro 15961
* 17 10345
+ 15963 5
* 127 15964
s 15965
= 15966 1
* 5 1091
* 1 15968
+ 7116 9696
+ 15969 15970
+ 51 15971
s 453
* 15973 10345
= 1 15974
= 15974 1
+ 51 9696
+ 51 7116
* 15977 15978
+ 51 14690
* 15980 10379
= 15981 1
+ 15969 9696
+ 15978 15983
* 5 14692
+ 15985 14690
+ 10379 15986
= 15987 1
+ 7116 15983
+ 51 15989
+ 7143 15986
+ 51 15991
= 15992 231
+ 15985 1
+ 7143 15994
+ 15985 7145
= 15995 15996
+ 10383 8
+ 5 10384
= 15998 15999
all 16000
spec 34 7116 1845
spec 16001 15969 16002
spec 15997 9696 16003
refl 15990
law 16005
subst 15993 15989 15971 16004 16006
+ 10379 1
+ 51 7145
= 16008 16009
spec 2458 7116 2459
spec 16010 15983 16011
subst 15988 15990 15972 16007 16012
* 51 15978
* 9696 15978
+ 16014 16015
* 51 10379
* 14690 10379
+ 16017 16018
= 16019 1
+ 15978 16015
+ 10379 16018
= 16022 16008
= 16018 1
+ 9696 15969
+ 14690 1
+ 1 14690
= 16026 16027
spec 15 9696 1845
spec 16028 15969 16029
* 9696 7116
+ 14995 16031
* 14690 51
* 14690 7143
+ 16033 16034
= 16035 1
+ 9696 16031
+ 14690 16034
= 16038 16026
= 16034 1
* 1 1091
* 5 16041
* 5 9742
* 17 16043
= 16044 1
* 64 1091
spec 15004 1091 15005
* 59 1091
* 69 9742
* 1 9742
= 16049 16050
refl 16048
law 16052
subst 16051 59 64 9701 16053
= 1 16049
* 163 1
* 127 59
= 16056 16057
all 16058
spec 86 5 1845
spec 16059 1 16060
spec 84 1091 16061
subst 16055 16048 16042 16062 16053
subst 16045 16048 16046 16054 16063
subst 16045 16046 15969 16047 16064
* 17 7116
* 5 16066
* 127 7143
* 17 16068
= 16069 70
= 16068 1
* 7116 17
* 7143 1
* 5 358
= 16073 16074
spec 85 17 14569
spec 16075 17 16076
* 70 17
* 163 127
= 16079 7156
refl 16078
law 16081
subst 16080 70 7116 7159 16082
= 1 16079
spec 14934 1 14935
spec 16058 17 16085
subst 16084 16078 16066 16086 16082
subst 16071 16078 16072 16083 16087
subst 16071 16072 16041 16077 16088
refl 16067
law 16090
subst 16070 16066 16041 16089 16091
* 17 358
= 15022 16093
spec 16059 17 16060
spec 16094 7116 16095
subst 16040 16067 16042 16092 16096
subst 16040 16042 15969 16065 16097
refl 16037
law 16099
subst 16039 16031 15969 16098 16100
+ 1 16034
= 16035 16102
spec 53 9696 1845
refl 16032
law 16105
subst 16103 14995 9696 16104 16106
subst 16036 16037 16025 16101 16107
* 14690 231
+ 16033 15022
= 16109 16110
* 14712 8
* 14712 5
+ 16113 14930
= 16112 16114
all 16115
spec 74 9696 1845
spec 16116 51 16117
spec 16111 7116 16118
subst 16024 16032 16025 16108 16119
subst 16024 16025 15983 16030 16120
refl 16021
law 16122
subst 16023 16015 15983 16121 16123
+ 1 16018
= 16019 16125
= 16017 1
* 51 7116
+ 986 16128
* 51 7143
+ 986 16130
= 16131 1
+ 51 16128
+ 51 16130
= 16134 231
spec 56 7116 1845
refl 16133
law 16137
subst 16135 16128 7116 16136 16138
+ 1 16130
= 16131 16140
refl 16129
law 16142
subst 16141 986 51 8181 16143
subst 16132 16133 15978 16139 16144
spec 9337 7116 9343
subst 16127 16129 15978 16145 16146
refl 16016
law 16148
subst 16126 16014 15978 16147 16149
subst 16020 16021 15984 16124 16150
* 15980 1
+ 55 15022
= 16152 16153
spec 7192 9696 7193
spec 16154 15978 16155
subst 15982 16016 15984 16151 16156
subst 15982 15984 15972 16013 16157
* 15977 507
* 15980 10345
= 16160 16152
= 10345 1
+ 7116 51
+ 1 7143
= 7145 16164
spec 15 7116 1845
spec 16165 51 16166
s 7116
= 1 10382
= 10382 1
+ 7116 0
s 16171
= 10403 208
add0 7116
law 16174
refl 16172
law 16176
subst 16173 16171 7116 16175 16177
addS 7116 0
law 16179
subst 16170 16172 16168 16178 16180
refl 16163
law 16182
subst 16169 16163 16168 16181 16183
= 10345 208
refl 507
law 16186
subst 16185 70 7116 7159 16187
subst 16162 16168 16163 16184 16188
subst 16162 16163 15978 16167 16189
refl 16159
law 16191
subst 16161 507 15978 16190 16192
* 1 10345
= 15974 16194
= 15973 1
+ 9696 51
spec 16028 51 16029
s 9696
+ 14690 51
= 1 16200
= 16200 1
+ 9696 0
s 16203
+ 14690 0
s 16205
= 16206 208
add0 9696
law 16208
refl 16204
law 16210
subst 16207 16203 9696 16209 16211
addS 9696 0
law 16213
subst 16202 16204 16199 16212 16214
refl 16197
law 16216
subst 16201 16197 16199 16215 16217
= 15973 208
spec 7157 5 7158
refl 512
law 16221
subst 16219 69 9696 16220 16222
subst 16196 16199 16197 16218 16223
subst 16196 16197 15977 16198 16224
refl 513
law 16226
subst 16195 512 15977 16225 16227
subst 15976 16159 15979 16193 16228
subst 15976 15979 15972 16158 16229
subst 15975 513 15972 16230 16227
+ 15971 51
+ 7143 14690
+ 15985 16233
+ 16234 51
= 16235 1
+ 51 15970
+ 15969 16237
+ 15985 231
+ 51 15994
= 16239 16240
* 17 14714
+ 16242 8
+ 16242 1
+ 5 16244
= 16243 16245
all 16246
spec 34 15969 1845
spec 16247 51 16248
spec 16241 15970 16249
+ 15970 51
+ 15969 16251
+ 16233 51
+ 15985 16253
= 16254 15994
= 16253 1
+ 7116 15977
+ 7143 231
= 16258 16009
spec 16001 51 16002
spec 16259 9696 16260
+ 7116 16197
+ 7143 16200
= 16263 7145
refl 16262
law 16265
subst 16264 16197 15977 16198 16266
+ 16233 1
+ 7143 16026
= 16268 16269
+ 10383 5
+ 16271 1
= 16272 15998
all 16273
spec 23 7116 1845
spec 16274 9696 16275
spec 16270 51 16276
subst 16256 16262 16257 16267 16277
subst 16256 16257 16237 16261 16278
refl 16252
law 16280
subst 16255 16251 16237 16279 16281
+ 16234 1
+ 15985 16268
= 16283 16284
+ 16242 5
+ 16286 1
= 16287 16243
all 16288
spec 23 15969 1845
spec 16289 15970 16290
spec 16285 51 16291
subst 16236 16252 16238 16282 16292
subst 16236 16238 15972 16250 16293
s 15971
= 1 16235
+ 15971 0
s 16297
+ 16234 0
s 16299
= 16300 208
add0 15971
law 16302
refl 16298
law 16304
subst 16301 16297 15971 16303 16305
addS 15971 0
law 16307
subst 16236 16298 16295 16306 16308
refl 16232
law 16310
subst 16296 16232 16295 16309 16311
= 15966 208
= 15965 1
* 1 9696
+ 16315 5
+ 1 16316
* 17 16317
* 5 14690
+ 16319 17
+ 5 16320
* 127 16321
= 16322 1
* 17 16316
+ 70 16324
* 127 16320
+ 163 16326
= 16327 1
+ 7116 16324
+ 7143 16326
= 16330 7145
= 16326 1
* 17 16315
+ 16333 69
* 127 16319
+ 16335 453
= 16336 1
+ 15969 69
+ 15985 453
= 16339 15994
refl 16338
law 16341
subst 16340 69 9696 16220 16342
+ 1 453
= 16336 16344
= 16335 1
* 17 9696
* 1 16347
* 5 15368
= 16349 59
= 15368 1
* 9696 17
spec 16094 17 16095
* 69 17
= 15374 7156
refl 16354
law 16356
subst 16355 69 9696 16220 16357
= 1 15374
* 453 1
* 127 70
= 16360 16361
spec 14934 5 14935
spec 16362 17 16363
subst 16359 16354 16347 16364 16357
subst 16351 16354 16352 16358 16365
subst 16351 16352 15968 16353 16366
refl 16348
law 16368
subst 16350 16347 15968 16367 16369
* 7116 9696
spec 16075 9696 16076
* 70 9696
* 163 14690
= 16374 14691
refl 16373
law 16376
subst 16375 70 7116 7159 16377
= 1 16374
spec 16058 9696 16085
subst 16379 16373 16333 16380 16377
subst 16346 16373 16371 16378 16381
subst 16346 16371 16348 16372 16382
subst 16346 16348 15969 16370 16383
refl 16334
law 16385
subst 16345 16333 15969 16384 16386
subst 16337 16338 15983 16343 16387
+ 16319 1
* 127 16389
+ 16335 358
= 16390 16391
spec 14903 16315 14904
spec 16392 5 16393
subst 16332 16334 15983 16388 16394
refl 16329
law 16396
subst 16331 16324 15983 16395 16397
+ 1 16326
= 16327 16399
refl 16325
law 16401
subst 16400 70 7116 7159 16402
subst 16328 16329 15989 16398 16403
spec 14903 1 14904
spec 14117 16316 16405
subst 16323 16325 15989 16404 16406
subst 16323 15989 15971 16004 16407
= 15965 358
= 15964 1
+ 16316 1
+ 16320 5
= 16412 1
+ 16315 13
+ 16319 8
+ 5 16389
= 16415 16416
* 17 14712
+ 16418 8
+ 16418 1
+ 5 16420
= 16419 16421
all 16422
spec 34 16315 1845
spec 16423 1 16424
spec 16417 5 16425
+ 16315 8
+ 16319 18
= 16428 16389
refl 16427
law 16430
subst 16429 8 13 14294 16431
+ 16320 1
+ 16319 25
= 16433 16434
+ 16418 5
+ 16436 1
= 16437 16419
all 16438
spec 23 16315 1845
spec 16439 5 16440
spec 16435 1 16441
subst 16413 16427 16414 16432 16442
subst 16413 16414 16317 16426 16443
= 15964 13
= 15963 1
* 5 15978
* 17 10379
= 16448 1
+ 5 16315
spec 6407 16315 6408
* 5 7116
+ 7261 16452
* 17 7143
+ 14104 16454
= 16455 1
+ 5 16452
+ 17 16454
= 16458 25
= 16454 1
* 64 17
spec 15004 17 15005
* 59 17
* 69 127
= 16464 7156
refl 16463
law 16466
subst 16465 59 64 9701 16467
= 1 16464
spec 84 17 16061
subst 16469 16463 16452 16470 16467
subst 16460 16463 16461 16468 16471
subst 16460 16461 16315 16462 16472
refl 16457
law 16474
subst 16459 16452 16315 16473 16475
+ 1 16454
= 16455 16477
refl 16453
law 16479
subst 16478 7261 5 9728 16480
subst 16456 16457 16450 16476 16481
spec 14133 7116 14134
subst 16449 16453 16450 16482 16483
subst 16449 16450 16316 16451 16484
= 15963 70
refl 508
law 16487
subst 16486 507 15978 16190 16488
subst 16446 16447 16316 16485 16489
refl 509
law 16491
subst 16445 508 16316 16490 16492
subst 16410 16411 16317 16444 16493
refl 510
law 16495
subst 16409 509 16317 16494 16496
subst 16314 16318 15971 16408 16497
refl 511
law 16499
subst 16313 510 15971 16498 16500
subst 15967 16295 16232 16312 16501
subst 15967 16232 15972 16294 16502
subst 15967 15972 513 16231 16503
gen 16504
gen 16505
gen 16506
mp 517 15962 16507
intro 16508
* 5617 5
* 11476 1
s 16511
= 16510 16512
imp 16513 89
all 16514
imp 16515 89
imp 16516 89
all 16517
imp 16518 89
= 58 469
imp 16520 89
all 16521
spec 12199 208 1845
spec 340 1 1845
mp 340 16523 16524
imp 736 201
imp 12090 16526
spec 2594 17 2595
spec 16527 127 16528
+ 208 5
= 16530 17
spec 522 5 1845
+ 6 17
= 16533 1
+ 51 13
+ 183 5
= 1 16536
= 16536 1
+ 7093 5
= 16539 1
+ 51 18
= 16541 231
refl 2456
law 16543
subst 16542 8 13 14294 16544
+ 7093 1
= 16546 7041
spec 2458 5 2459
spec 16547 1 16548
subst 16540 2456 16535 16545 16549
= 16536 13
refl 7
law 16552
subst 16551 6 2454 6427 16553
subst 16538 2455 16535 16550 16554
subst 16537 7 16535 16555 16553
+ 231 5
spec 2457 5 10836
= 16533 42
refl 16530
law 16560
subst 16559 208 231 10244 16561
subst 16534 16557 16535 16558 16562
subst 16534 16535 7 16556 16563
subst 16534 7 17 1845 16564
mp 16531 16532 16565
intro 16566
mp 524 16529 16567
mp 9818 16568 1845
mp 9247 16525 16569
* 12344 5
s 15885
= 16571 16572
imp 16573 89
all 16574
imp 16575 89
imp 16576 89
all 16577
imp 16578 89
* 5617 1
* 5616 5616
* 5616 16581
s 16582
= 16580 16583
imp 16584 89
all 16585
= 231 5616
imp 16587 89
all 16588
imp 16589 89
spec 451 485 1845
spec 8746 469 8747
mp 8736 16592 8749
mp 12246 16593 1845
mp 16590 16591 16594
* 664 791
s 16596
* 16597 5
s 15870
= 16598 16599
imp 16600 89
all 16601
imp 16602 89
imp 16603 89
all 16604
imp 16605 89
* 662 12343
* 10091 16607
+ 16608 5
* 12344 16609
= 16610 16572
imp 16611 89
all 16612
imp 16613 89
* 403 5616
* 1659 16615
+ 16616 1
spec 16604 16617 1845
* 5617 16617
* 11476 16616
s 16620
= 16619 16621
spec 16612 16616 1845
= 16610 1
* 5617 16616
+ 16625 16580
* 12344 16608
+ 16627 16571
= 16628 1
+ 16625 16583
* 12343 12343
* 12343 16631
s 16632
+ 16627 16633
= 16634 1
* 614 16616
s 16636
+ 16625 16637
* 11414 16608
s 16639
+ 16627 16640
= 16641 1
+ 5617 614
* 16643 16616
s 16644
+ 12344 11414
* 16646 16608
s 16647
* 1 16608
s 16649
= 16648 16650
= 1 11505
= 11505 1
+ 403 183
* 16654 613
s 16655
+ 662 403
* 16657 620
s 16658
= 16659 1
+ 5616 614
s 16661
= 1 16646
+ 12344 1
+ 12343 1
s 16665
= 16664 16666
spec 11 5616 1845
spec 16667 614 16668
refl 16643
law 16670
subst 16663 16643 16662 16669 16671
= 16659 208
* 16657 1
+ 672 408
= 16674 16675
+ 664 5
* 16677 1
+ 7470 59
= 16678 16679
all 16680
spec 80 403 1845
spec 16681 183 16682
spec 16676 613 16683
refl 16656
law 16685
subst 16673 16655 16661 16684 16686
subst 16660 16662 16643 16672 16687
* 1 620
s 16689
= 11505 16690
+ 403 17
s 16692
= 1 16657
addS 403 17
law 16695
refl 16654
law 16697
subst 16694 16654 16693 16696 16698
= 664 208
+ 662 127
= 1 16701
refl 16692
law 16703
subst 16702 16692 142 1845 16704
refl 662
law 16706
subst 16700 142 16692 16705 16707
subst 14265 16693 16654 16699 16708
refl 11476
law 16710
subst 16691 662 16654 16709 16711
subst 16653 16656 16643 16688 16712
subst 16652 11476 16643 16713 16711
refl 16645
law 16715
subst 16651 16643 11476 16714 16716
+ 16625 16636
s 16718
+ 16627 16639
s 16720
= 16721 208
= 1 16647
* 16646 1
* 12344 1
* 11414 1
+ 16725 16726
= 16724 16727
+ 16597 5
* 16729 1
* 16597 1
+ 16731 59
= 16730 16732
all 16733
spec 80 5617 1845
spec 16734 614 16735
spec 16728 16616 16736
refl 16644
law 16738
subst 16723 16644 16718 16737 16739
refl 16719
law 16741
subst 16722 16718 16644 16740 16742
addS 16625 16636
law 16744
subst 16642 16719 16645 16743 16745
subst 16642 16645 16621 16717 16746
+ 16627 208
= 16634 16748
= 1 16639
= 16639 1
* 183 1659
* 613 16615
* 16752 16753
* 620 16607
* 1 16755
= 16756 16632
* 403 10091
= 1 16758
= 16758 1
* 403 1170
* 662 7797
= 16762 672
refl 16761
law 16764
subst 16763 1170 613 1845 16765
+ 16319 7143
+ 9696 16767
+ 5 16768
= 1 16762
= 16762 1
+ 5 9696
* 2404 16772
* 2507 14694
= 16774 1
+ 16772 16767
+ 14694 1
+ 17 16026
= 16777 16778
spec 7060 9696 7061
spec 16779 16767 16780
* 51 16772
* 127 16772
+ 16782 16783
* 51 14694
* 142 14694
+ 16785 16786
= 16787 1
+ 16772 16783
+ 14694 16786
= 16790 16777
= 16786 1
+ 7143 16319
spec 10386 16319 10387
* 127 9696
+ 163 16795
* 142 14690
+ 161 16797
= 16798 1
+ 7143 16795
+ 10383 16797
= 16801 10384
= 16797 1
* 5 453
* 17 9779
= 16805 70
refl 16804
law 16807
subst 16806 453 14690 15074 16808
* 7143 17
* 10383 1
* 17 6468
= 16811 16812
spec 16059 127 16060
spec 16813 17 16814
* 163 17
* 161 127
= 16817 7156
refl 16816
law 16819
subst 16818 163 7143 10392 16820
= 1 16817
* 161 1
* 142 70
= 16823 16824
spec 15384 5 15385
spec 16825 17 16826
subst 16822 16816 16795 16827 16820
subst 16803 16816 16810 16821 16828
subst 16803 16810 16804 16815 16829
subst 16803 16804 16319 16809 16830
refl 16800
law 16832
subst 16802 16795 16319 16831 16833
+ 1 16797
= 16798 16835
refl 16796
law 16837
subst 16836 163 7143 10392 16838
subst 16799 16800 16793 16834 16839
* 142 25
+ 161 6468
= 16841 16842
* 469 8
+ 7139 6477
= 16844 16845
all 16846
spec 74 127 1845
spec 16847 5 16848
spec 16843 9696 16849
subst 16792 16796 16793 16840 16850
subst 16792 16793 16767 16794 16851
refl 16789
law 16853
subst 16791 16783 16767 16852 16854
+ 1 16786
= 16787 16856
= 16785 1
* 51 9696
+ 232 16859
+ 4650 15454
= 16861 1
+ 5 16859
+ 17 15454
= 16864 25
spec 56 9696 1845
refl 16863
law 16867
subst 16865 16859 9696 16866 16868
+ 1 15454
= 16861 16870
refl 16860
law 16872
subst 16871 232 5 10543 16873
subst 16862 16863 16772 16869 16874
spec 15474 9696 15475
subst 16858 16860 16772 16875 16876
refl 16784
law 16878
subst 16857 16782 16772 16877 16879
subst 16788 16789 16776 16855 16880
spec 10550 16772 10551
subst 16775 16784 16776 16881 16882
subst 16775 16776 16769 16781 16883
* 2404 1170
* 2507 7797
= 16886 10548
= 7797 1
* 7093 5
* 2404 17
= 16890 1
+ 232 69
+ 4650 453
= 16893 1
+ 5 69
+ 17 453
= 16896 25
refl 16895
law 16898
subst 16897 69 9696 16220 16899
= 16893 16344
refl 16892
law 16902
subst 16901 232 5 10543 16903
subst 16894 16895 16772 16900 16904
= 15548 15551
spec 7192 17 7193
spec 16906 5 16907
subst 16891 16892 16772 16905 16908
= 7797 7116
= 403 1
spec 11917 51 11918
= 1 2420
= 2420 1
= 3573 208
refl 6416
law 16916
subst 16915 3173 17 3175 16917
addS 17 0
law 16919
subst 16914 6416 183 16918 16920
refl 1491
law 16922
subst 16913 1491 183 16921 16923
subst 16911 1491 7093 16912 16924
refl 1170
law 16926
subst 16910 183 7093 16925 16927
subst 16888 16889 16772 16909 16928
refl 16885
law 16930
subst 16887 1170 16772 16929 16931
* 1 7797
= 16762 16933
subst 16934 403 2404 3588 16765
subst 16771 16885 16773 16932 16935
subst 16771 16773 16769 16884 16936
subst 16770 16761 16769 16937 16765
* 7093 10526
+ 17 10383
* 2404 16940
= 16941 1
+ 9696 16319
+ 10526 16943
+ 14690 16418
+ 16940 16945
= 16946 1
+ 7143 16943
+ 5 16948
+ 10383 16945
+ 17 16950
= 16951 25
= 16950 1
+ 9696 16793
+ 10383 16418
+ 14690 16955
= 16956 16026
refl 16954
law 16958
subst 16957 16793 16767 16794 16959
+ 10383 16026
+ 14690 10384
= 16961 16962
+ 14817 8
+ 14817 1
+ 5 16965
= 16964 16966
all 16967
spec 34 7143 1845
spec 16968 9696 16969
spec 16963 16319 16970
subst 16953 16954 16768 16960 16971
refl 16949
law 16973
subst 16952 16948 16768 16972 16974
+ 16940 1
+ 17 10384
= 16976 16977
spec 7060 7143 7061
spec 16978 16943 16979
subst 16947 16949 16769 16975 16980
* 51 10526
* 17 10526
+ 16982 16983
* 51 16940
* 127 16940
+ 16985 16986
= 16987 1
+ 10526 16983
+ 16940 16986
= 16990 16976
= 16986 1
+ 69 16454
* 127 10383
+ 453 16994
= 16995 1
+ 9696 16454
+ 14690 16994
= 16998 16026
= 16994 1
* 9696 127
spec 16094 127 16095
* 453 142
= 17003 7117
refl 16464
law 17005
subst 17004 69 9696 16220 17006
= 1 17003
spec 16362 127 16363
subst 17008 16464 16454 17009 17006
subst 17000 16464 17001 17007 17010
subst 17000 17001 16319 17002 17011
refl 16997
law 17013
subst 16999 16454 16319 17012 17014
+ 1 16994
= 16995 17016
refl 16993
law 17018
subst 17017 69 9696 16220 17019
subst 16996 16997 16943 17015 17020
* 127 25
+ 453 358
= 17022 17023
spec 14903 5 14904
spec 17024 7143 17025
subst 16992 16993 16943 17021 17026
refl 16989
law 17028
subst 16991 16983 16943 17027 17029
+ 1 16986
= 16987 17031
= 16985 1
+ 232 16130
* 51 10383
+ 4650 17035
= 17036 1
+ 5 16130
+ 17 17035
= 17039 25
spec 56 7143 1845
refl 17038
law 17042
subst 17040 16130 7143 17041 17043
+ 1 17035
= 17036 17045
refl 17034
law 17047
subst 17046 232 5 10543 17048
subst 17037 17038 10526 17044 17049
spec 15474 7143 15475
subst 17033 17034 10526 17050 17051
refl 16984
law 17053
subst 17032 16982 10526 17052 17054
subst 16988 16989 16944 17030 17055
spec 16906 10526 16907
subst 16942 16984 16944 17056 17057
subst 16942 16944 16769 16981 17058
* 7093 1659
* 2404 10091
= 17061 15548
refl 17060
law 17063
subst 17062 1659 10526 10558 17064
* 1 10091
= 16758 17066
refl 16752
law 17068
subst 17067 183 7093 16925 17069
subst 16760 17060 16939 17065 17070
subst 16760 16939 16769 17059 17071
subst 16760 16769 16761 16938 17072
subst 16760 16761 5616 16766 17073
subst 16759 16752 5616 17074 17069
* 12343 1
= 17076 16632
= 1 16755
= 16755 1
* 613 403
* 17080 5616
* 620 662
* 17082 12343
* 1 12343
= 17083 17084
= 8576 16689
spec 66 613 1845
spec 17086 403 17087
refl 17081
law 17089
subst 17085 17080 5616 17088 17090
= 1 17083
* 17082 1
* 620 672
= 17093 17094
* 791 5
* 17096 1
* 791 59
= 17097 17098
all 17099
spec 86 613 1845
spec 17100 403 17101
spec 17095 5616 17102
subst 17092 17081 16753 17103 17090
subst 17079 17081 16581 17091 17104
refl 16753
law 17106
subst 17078 16753 16581 17105 17107
refl 16582
law 17109
subst 17077 16581 16753 17108 17110
subst 16757 5616 16752 17075 17111
* 10091 1
* 11414 17113
* 16758 8576
= 17114 17115
* 11460 59
* 791 1
* 669 17118
= 17117 17119
all 17120
* 4547 59
* 1236 70
= 17122 17123
all 17124
all 17125
spec 459 183 1845
spec 17126 613 17127
spec 17121 1659 17128
spec 17116 16615 17129
subst 16751 16754 16582 17112 17130
refl 16636
law 17132
subst 16750 16636 16582 17131 17133
refl 16630
law 17135
subst 16749 16582 16636 17134 17136
subst 16635 16638 16621 16747 17137
+ 16627 1
= 16628 17139
refl 16626
law 17141
subst 17140 16580 16583 1845 17142
subst 16629 16630 16621 17138 17143
+ 16608 1
* 12344 17145
+ 16627 16725
= 17146 17147
* 16597 8
+ 16598 16731
= 17149 17150
all 17151
spec 74 5617 1845
spec 17152 16616 17153
spec 17148 1 17154
subst 16624 16626 16621 17144 17155
mp 16622 16623 17156
intro 17157
mp 16614 16618 17158
intro 17159
mp 16606 1845 17160
intro 17161
gen 17162
mp 16586 16595 17163
intro 17164
dne 17165
mp 16579 1845 17166
intro 17167
gen 17168
mp 16522 16570 17169
intro 17170
dne 17171
mp 16519 1845 17172
intro 17173
gen 17174
mp 483 1845 17175
intro 17176
dne 17177
intro 17178
intro 17179
intro 17180
intro 17181
gen 17182
gen 17183
gen 17184
gen 17185
mp 506 16509 17186
intro 17187
* 9779 69
= 17189 1
* 127 83
* 127 69
* 142 17192
= 17193 1
* 127 15003
* 161 163
= 1 17196
spec 16825 70 16826
refl 455
law 17199
subst 17197 455 17195 17198 17200
= 17193 6468
= 17192 1
* 17 163
= 1 17204
= 17204 1
= 17204 70
refl 15003
law 17208
subst 17207 70 7116 7159 17209
subst 17206 16452 16315 16473 17210
subst 17205 15003 16315 17211 17209
* 17 64
= 16795 1
* 1 69
= 16804 59
refl 17215
law 17217
subst 17216 69 9696 16220 17218
* 7116 5
spec 16075 5 16076
* 70 5
= 16816 7116
refl 17222
law 17224
subst 17223 70 7116 7159 17225
= 1 16816
spec 16058 5 16085
subst 17227 17222 17213 17228 17225
subst 17214 17222 17220 17226 17229
subst 17214 17220 17215 17221 17230
subst 17214 17215 16315 17219 17231
= 17192 358
refl 83
law 17234
subst 17233 59 64 9701 17235
subst 17203 17213 16315 17232 17236
subst 17203 16315 15003 17212 17237
refl 17191
law 17239
subst 17202 83 15003 17238 17240
subst 17194 17195 455 17201 17241
spec 15383 59 15386
subst 17190 17191 455 17242 17243
gen 17244
gen 17245
gen 17246
gen 17247
mp 460 17188 17248
intro 17249
spec 442 1 1845
mp 349 17251 1845
* 17 1091
s 17253
= 1263 17254
imp 17255 89
all 17256
imp 17257 89
s 59
* 6 17259
= 17260 446
spec 17256 17259 1845
s 64
* 208 17263
* 1 9525
s 17265
= 17264 17266
subst 278 5 208 1845 4041
* 6 5
s 17269
* 285 17270
= 17271 1
+ 9525 17265
+ 9525 17273
+ 9525 17274
+ 1 17275
+ 1 17276
+ 1 17277
+ 51 17278
+ 51 17279
* 208 10039
s 17281
* 6 1000
s 17283
= 1 17284
= 17284 1
+ 17279 51
+ 444 445
+ 444 17288
+ 444 17289
+ 5 17290
+ 5 17291
+ 5 17292
+ 51 17293
+ 17294 51
= 17295 1
+ 17278 51
+ 51 17297
+ 17293 51
+ 51 17299
= 17300 231
= 17299 1
+ 51 17277
+ 1 17303
spec 15504 17277 15506
+ 17277 51
+ 1 17306
+ 17292 51
+ 5 17308
= 17309 8
= 17308 1
+ 51 17276
+ 1 17312
spec 15504 17276 15506
+ 17276 51
+ 1 17315
+ 17291 51
+ 5 17317
= 17318 8
= 17317 1
+ 51 17275
+ 1 17321
spec 15504 17275 15506
+ 17275 51
+ 1 17324
+ 17290 51
+ 5 17326
= 17327 8
= 17326 1
+ 51 17274
+ 9525 17330
+ 444 231
= 17332 10938
spec 10929 51 10930
spec 17333 17274 17334
+ 17274 51
+ 9525 17336
+ 17289 51
+ 444 17338
= 17339 1006
= 17338 1
+ 51 17273
+ 9525 17342
spec 17333 17273 17334
+ 17273 51
+ 9525 17345
+ 17288 51
+ 444 17347
= 17348 1006
= 17347 1
+ 51 17265
+ 9525 17351
spec 17333 17265 17334
+ 17265 51
+ 9525 17354
+ 445 51
+ 444 17356
= 17357 1006
+ 445 1
+ 1 445
= 17359 17360
spec 15 17265 1845
spec 17361 51 17362
refl 17355
law 17364
subst 17358 17354 17351 17363 17365
+ 17288 1
+ 444 17359
= 17367 17368
+ 1091 5
+ 17370 1
= 17371 10926
all 17372
spec 23 9525 1845
spec 17373 17265 17374
spec 17369 51 17375
subst 17350 17355 17352 17366 17376
subst 17350 17352 17342 17353 17377
refl 17346
law 17379
subst 17349 17345 17342 17378 17380
+ 17289 1
+ 444 17367
= 17382 17383
spec 17373 17273 17374
spec 17384 51 17385
subst 17341 17346 17343 17381 17386
subst 17341 17343 17330 17344 17387
refl 17337
law 17389
subst 17340 17336 17330 17388 17390
+ 17290 1
+ 444 17382
= 17392 17393
spec 17373 17274 17374
spec 17394 51 17395
subst 17329 17337 17331 17391 17396
subst 17329 17331 17321 17335 17397
refl 17325
law 17399
subst 17328 17324 17321 17398 17400
+ 17291 1
+ 5 17392
= 17402 17403
spec 22 17275 14051
spec 17404 51 17405
subst 17320 17325 17322 17401 17406
subst 17320 17322 17312 17323 17407
refl 17316
law 17409
subst 17319 17315 17312 17408 17410
+ 17292 1
+ 5 17402
= 17412 17413
spec 22 17276 14051
spec 17414 51 17415
subst 17311 17316 17313 17411 17416
subst 17311 17313 17303 17314 17417
refl 17307
law 17419
subst 17310 17306 17303 17418 17420
+ 17293 1
+ 5 17412
= 17422 17423
spec 22 17277 14051
spec 17424 51 17425
subst 17302 17307 17304 17421 17426
subst 17302 17304 17279 17305 17427
refl 17298
law 17429
subst 17301 17297 17279 17428 17430
+ 17294 1
+ 51 17422
= 17432 17433
spec 2458 17278 2459
spec 17434 51 17435
subst 17296 17298 17280 17431 17436
s 17279
= 1 17295
+ 17279 0
s 17440
+ 17294 0
s 17442
= 17443 208
add0 17279
law 17445
refl 17441
law 17447
subst 17444 17440 17279 17446 17448
addS 17279 0
law 17450
subst 17296 17441 17438 17449 17451
refl 17287
law 17453
subst 17439 17287 17438 17452 17454
= 17284 208
= 17283 1
* 231 10830
+ 5 444
+ 5 17459
+ 51 17460
* 2454 17461
= 17462 1
+ 1 17274
+ 10830 17464
+ 5 17289
+ 17461 17466
= 17467 1
+ 10829 17464
+ 51 17469
+ 17460 17466
+ 51 17471
= 17472 231
= 17471 1
+ 10828 17464
+ 1 17475
+ 17459 17466
+ 5 17477
= 17478 8
= 17477 1
+ 9525 17464
+ 1 17481
+ 444 17466
+ 5 17483
= 17484 8
spec 10925 17274 10931
refl 17482
law 17487
subst 17485 17481 17276 17486 17488
+ 17459 1
= 17490 10924
spec 22 9525 14051
spec 17491 17464 17492
subst 17480 17482 17277 17489 17493
refl 17476
law 17495
subst 17479 17475 17277 17494 17496
+ 17460 1
+ 5 17490
= 17498 17499
spec 22 10828 14051
spec 17500 17464 17501
subst 17474 17476 17278 17497 17502
refl 17470
law 17504
subst 17473 17469 17278 17503 17505
+ 17461 1
+ 51 17498
= 17507 17508
spec 2458 10829 2459
spec 17509 17464 17510
subst 17468 17470 17279 17506 17511
* 51 10830
* 1 10830
+ 17513 17514
* 51 17461
* 5 17461
+ 17516 17517
= 17518 1
+ 10830 17514
+ 17461 17517
= 17521 17507
= 17517 1
* 1 10829
+ 52 17524
* 5 17460
+ 7261 17526
= 17527 1
+ 1 17524
+ 5 17526
= 17530 8
= 17526 1
* 1 10828
+ 9525 17533
* 5 17459
+ 444 17535
= 17536 1006
* 5 8
+ 444 59
= 17538 17539
spec 73 1 7271
spec 17540 9525 17541
refl 17534
law 17543
subst 17537 17533 17273 17542 17544
spec 17540 10828 17541
subst 17532 17534 17274 17545 17546
refl 17529
law 17548
subst 17531 17524 17274 17547 17549
+ 1 17526
= 17527 17551
refl 17525
law 17553
subst 17552 52 1 7279 17554
subst 17528 17529 17464 17550 17555
spec 7286 10829 7287
subst 17523 17525 17464 17556 17557
refl 17520
law 17559
subst 17522 17514 17464 17558 17560
+ 1 17517
= 17518 17562
= 17516 1
* 51 10829
+ 986 17565
* 51 17460
+ 986 17567
= 17568 1
+ 51 17565
+ 51 17567
= 17571 231
= 17567 1
* 51 10828
+ 55 17574
* 51 17459
+ 232 17576
= 17577 1
+ 1 17574
+ 5 17576
= 17580 8
= 17576 1
* 51 9525
+ 55 17583
* 51 444
+ 232 17585
= 17586 1
+ 1 17583
+ 5 17585
= 17589 8
spec 56 9525 1845
refl 17588
law 17592
subst 17590 17583 9525 17591 17593
+ 1 17585
= 17586 17595
refl 17584
law 17597
subst 17596 55 1 7181 17598
subst 17587 17588 10828 17594 17599
spec 9341 1 9342
spec 9340 9525 17601
subst 17582 17584 10828 17600 17602
refl 17579
law 17604
subst 17581 17574 10828 17603 17605
+ 1 17576
= 17577 17607
refl 17575
law 17609
subst 17608 55 1 7181 17610
subst 17578 17579 10829 17606 17611
spec 9340 10828 17601
subst 17573 17575 10829 17612 17613
refl 17570
law 17615
subst 17572 17565 10829 17614 17616
+ 1 17567
= 17568 17618
refl 17566
law 17620
subst 17619 986 51 8181 17621
subst 17569 17570 10830 17617 17622
spec 9337 10829 9343
subst 17564 17566 10830 17623 17624
refl 17515
law 17626
subst 17563 17513 10830 17625 17627
subst 17519 17520 17465 17561 17628
spec 7191 10830 10883
subst 17463 17515 17465 17629 17630
subst 17463 17465 17279 17512 17631
* 231 10039
* 2454 1000
= 17634 7189
refl 17633
law 17636
subst 17635 10039 10830 10899 17637
* 1 1000
= 17283 17639
refl 17281
law 17641
subst 17640 208 231 10244 17642
subst 17457 17633 17458 17638 17643
subst 17457 17458 17279 17632 17644
refl 17282
law 17646
subst 17456 17281 17279 17645 17647
subst 17286 17438 17287 17455 17648
subst 17286 17287 17280 17437 17649
subst 17285 17282 17280 17650 17647
+ 51 10828
* 2452 17652
+ 51 2454
+ 51 17459
* 17654 17655
= 17656 1
+ 1 17464
+ 51 17658
+ 17652 17659
+ 5 17466
+ 51 17661
+ 17655 17662
= 17663 1
+ 10828 17659
+ 51 17665
+ 17459 17662
+ 51 17667
= 17668 231
= 17667 1
+ 9525 17659
+ 1 17671
+ 444 17662
+ 5 17673
= 17674 8
= 17673 1
+ 9525 17658
+ 51 17677
+ 444 17661
+ 51 17679
= 17680 231
= 17679 1
spec 10925 17464 10931
subst 17682 17482 17277 17489 17683
refl 17678
law 17685
subst 17681 17677 17277 17684 17686
spec 17333 17658 17334
subst 17676 17678 17303 17687 17688
refl 17672
law 17690
subst 17675 17671 17303 17689 17691
spec 17491 17659 17492
subst 17670 17672 17304 17692 17693
subst 17670 17304 17279 17305 17694
refl 17666
law 17696
subst 17669 17665 17279 17695 17697
+ 17655 1
+ 51 17490
= 17699 17700
spec 2458 10828 2459
spec 17701 17659 17702
subst 17664 17666 17280 17698 17703
* 51 17652
* 231 17652
+ 17705 17706
* 51 17655
* 2454 17655
+ 17708 17709
= 17710 1
+ 17652 17706
+ 17655 17709
= 17713 17699
= 17709 1
+ 1 17273
+ 17652 17716
+ 5 17288
+ 17655 17718
= 17719 1
+ 10828 17716
+ 51 17721
+ 17459 17718
+ 51 17723
= 17724 231
= 17723 1
+ 9525 17716
+ 1 17727
+ 444 17718
+ 5 17729
= 17730 8
spec 10925 17273 10931
refl 17728
law 17733
subst 17731 17727 17464 17732 17734
spec 17491 17716 17492
subst 17726 17728 17658 17735 17736
refl 17722
law 17738
subst 17725 17721 17658 17737 17739
spec 17701 17716 17702
subst 17720 17722 17659 17740 17741
* 1 17652
+ 17705 17743
* 5 17655
+ 17708 17745
= 17746 1
+ 17652 17743
+ 17655 17745
= 17749 17699
= 17745 1
+ 52 17533
+ 7261 17535
= 17753 1
+ 1 17533
+ 5 17535
= 17756 8
refl 17755
law 17758
subst 17757 17533 17273 17542 17759
+ 1 17535
= 17753 17761
refl 17752
law 17763
subst 17762 52 1 7279 17764
subst 17754 17755 17716 17760 17765
spec 7286 10828 7287
subst 17751 17752 17716 17766 17767
refl 17748
law 17769
subst 17750 17743 17716 17768 17770
+ 1 17745
= 17746 17772
= 17708 1
+ 986 17574
+ 986 17576
= 17776 1
+ 51 17574
+ 51 17576
= 17779 231
refl 17778
law 17781
subst 17780 17574 10828 17603 17782
= 17776 17607
refl 17775
law 17785
subst 17784 986 51 8181 17786
subst 17777 17778 17652 17783 17787
spec 9337 10828 9343
subst 17774 17775 17652 17788 17789
refl 17744
law 17791
subst 17773 17705 17652 17790 17792
subst 17747 17748 17717 17771 17793
spec 7191 17652 10883
subst 17715 17744 17717 17794 17795
subst 17715 17717 17659 17742 17796
refl 17712
law 17798
subst 17714 17706 17659 17797 17799
+ 1 17709
= 17710 17801
refl 17707
law 17803
subst 17802 17705 17652 17790 17804
subst 17711 17712 17660 17800 17805
* 17654 1
+ 55 7189
= 17807 17808
spec 7192 231 7193
spec 17809 17652 17810
subst 17657 17707 17660 17806 17811
subst 17657 17660 17280 17704 17812
* 208 1
s 17814
* 2452 17815
* 17654 17270
= 17817 17807
= 17270 1
+ 10828 51
+ 17459 51
= 17821 1
+ 1 10901
spec 15504 9525 15506
+ 1 10946
+ 5 10948
= 17826 8
refl 17825
law 17828
subst 17827 10946 10901 10947 17829
spec 17491 51 17492
subst 17822 17825 17823 17830 17831
subst 17822 17823 17652 17824 17832
s 10828
= 1 17821
+ 10828 0
s 17836
+ 17459 0
s 17838
= 17839 208
add0 10828
law 17841
refl 17837
law 17843
subst 17840 17836 10828 17842 17844
addS 10828 0
law 17846
subst 17822 17837 17834 17845 17847
refl 17820
law 17849
subst 17835 17820 17834 17848 17850
= 17270 208
= 17269 1
* 231 1
* 2454 5
= 17855 1
+ 55 9525
+ 232 444
= 17858 10850
refl 17857
law 17860
subst 17859 55 1 7181 17861
spec 7191 1 10883
subst 17856 17857 10828 17862 17863
= 17269 64
refl 17814
law 17866
subst 17865 208 231 10244 17867
subst 17853 17854 10828 17864 17868
refl 17815
law 17870
subst 17852 17814 10828 17869 17871
subst 17819 17834 17820 17851 17872
subst 17819 17820 17652 17833 17873
refl 17816
law 17875
subst 17818 17815 17652 17874 17876
* 1 17270
= 17271 17878
s 208
= 285 1
+ 231 51
+ 2454 51
= 17883 1
+ 51 6296
+ 51 6320
= 17886 231
refl 17885
law 17888
subst 17887 6296 231 10222 17889
spec 2457 51 10836
subst 17884 17885 2452 17890 17891
s 231
= 1 17883
+ 231 0
s 17895
+ 2454 0
s 17897
= 17898 208
add0 231
law 17900
refl 17896
law 17902
subst 17899 17895 231 17901 17903
addS 231 0
law 17905
subst 17884 17896 17893 17904 17906
refl 17882
law 17908
subst 17894 17882 17893 17907 17909
= 285 208
refl 17880
law 17912
subst 17911 208 231 10244 17913
subst 17881 17893 17882 17910 17914
subst 17881 17882 2452 17892 17915
* 17880 17815
refl 17917
law 17918
subst 17879 17880 2452 17916 17919
subst 17272 17816 17653 17877 17920
subst 17272 17653 17280 17813 17921
subst 17272 17280 17282 17651 17922
subst 17267 208 5 17268 17923
mp 17261 17262 17924
intro 17925
mp 17258 1845 17926
intro 17927
gen 17928
mp 211 17252 17929
intro 17930
dne 17931
intro 17932
gen 17933
mp 452 17250 17934
intro 17935
spec 213 1 1845
mp 349 6304 1845
mp 6300 17938 6310
intro 17939
mp 207 17937 17940
intro 17941
gen 17942
mp 443 17936 17943
intro 17944
imp 430 89
all 17946
= 12728 17
imp 17948 89
all 17949
imp 17950 89
imp 17951 89
imp 717 17952
imp 17953 89
imp 17954 89
all 17955
imp 17956 89
* 208 5
spec 420 17958 1845
spec 17957 17 17959
imp 725 89
all 17961
imp 17962 89
spec 17961 1 1845
imp 12735 725
* 486 1
+ 17966 5
= 17967 613
imp 17968 89
all 17969
imp 17970 89
imp 17971 89
imp 5319 17972
imp 17973 89
imp 17974 5328
all 17975
= 423 620
imp 17977 89
all 17978
imp 17979 89
imp 17980 89
imp 256 17981
imp 17982 89
= 620 258
imp 17984 89
all 17985
imp 17986 89
imp 17987 89
imp 256 17988
imp 17989 89
imp 17983 17990
all 17991
all 17992
spec 434 127 1845
spec 17993 17 17994
spec 17976 5 17995
spec 17965 1 17996
mp 430 17997 1845
mp 265 17964 17998
intro 17999
mp 17963 1845 18000
intro 18001
gen 18002
mp 17947 17960 18003
intro 18004
dne 18005
gen 18006
gen 18007
gen 18008
mp 441 17945 18009
intro 18010
mp 429 1845 12874
intro 18012
dne 18013
mp 256 1845 18014
mp 427 1845 1845
intro 18016
intro 18017
mp 429 1845 18018
intro 18019
dne 18020
spec 565 1 1845
= 469 1
= 1 12887
subst 18024 423 142 1845 12897
subst 18023 423 258 12898 18025
mp 259 18022 18026
intro 18027
mp 567 1845 18028
intro 18029
gen 18030
mp 426 18021 18031
intro 18032
dne 18033
mp 262 18015 18034
intro 18035
intro 18036
gen 18037
gen 18038
gen 18039
gen 18040
mp 435 18011 18041
intro 18042
= 409 183
imp 18044 89
all 18045
imp 18046 89
imp 18047 89
imp 407 18048
imp 18049 89
imp 18050 89
all 18051
imp 18052 89
imp 419 18053
all 18054
+ 1263 5
= 18056 0
imp 18057 89
all 18058
imp 18059 89
imp 18060 89
imp 9062 18061
imp 18062 89
imp 18063 89
all 18064
imp 18065 89
ind 419
+ 58 0
= 18068 0
imp 18069 89
all 18070
imp 18071 89
imp 18072 89
imp 340 18073
imp 18074 89
spec 18064 0 1845
mp 340 1845 16524
* 208 0
+ 18078 0
= 18079 0
spec 18070 0 1845
* 6 0
+ 18082 0
= 18083 1
mul0 208
law 18085
add0 18078
law 18087
subst 18084 18078 0 18086 18088
mp 18080 18081 18089
intro 18090
mp 18072 18077 18091
intro 18092
mp 18075 18076 18093
intro 18094
mp 18066 18067 18095
+ 672 5
= 18097 403
imp 18098 89
all 18099
imp 18100 89
imp 18101 89
imp 15643 18102
imp 18103 89
imp 18104 89
all 18105
imp 18106 89
mp 413 1845 1845
intro 18108
intro 18109
mp 415 1845 18110
intro 18111
dne 18112
+ 7470 5
= 18114 662
imp 18115 89
all 18116
imp 18117 89
imp 18118 89
imp 15729 18119
imp 18120 89
imp 18121 89
all 18122
imp 18123 89
= 6 403
imp 18125 89
= 5541 662
imp 18127 89
all 18128
imp 18129 89
+ 672 183
= 18131 403
imp 18132 89
all 18133
imp 18134 89
imp 18135 89
imp 18130 18136
imp 18137 89
spec 18122 6 1845
imp 3750 89
imp 18140 10762
imp 2591 18141
spec 225 6 1845
spec 18142 403 18143
mp 12106 18144 1845
mp 18126 18145 1845
mp 18130 1845 18146
+ 408 6
= 18148 183
spec 18133 1 1845
+ 669 183
= 18151 1
s 409
s 12919
= 18154 208
refl 18153
law 18156
subst 18155 409 17 1845 18157
addS 408 5
law 18159
subst 18152 18153 183 18158 18160
mp 18149 18150 18161
intro 18162
mp 18135 18147 18163
intro 18164
mp 18138 18139 18165
intro 18166
mp 18124 1845 18167
intro 18168
+ 672 0
= 18170 403
imp 18171 89
all 18172
imp 18173 89
imp 18174 89
imp 8740 18175
imp 18176 89
spec 18122 0 1845
spec 340 127 1845
mp 8740 1845 18179
* 403 208
+ 18181 0
= 18182 183
spec 18172 208 1845
+ 13349 0
= 18185 1
+ 408 403
= 13196 1
+ 64 1
+ 64 183
= 18189 18190
= 1 662
subst 3648 6 403 1845 4461
refl 403
law 18194
subst 18192 403 6 18193 18195
+ 58 6
refl 18197
law 18198
subst 18191 6 403 18196 18199
subst 18188 18148 183 18161 18200
mulS 403 1
law 18202
add0 18181
law 18204
subst 18186 18181 18187 18203 18205
subst 18186 18187 183 18201 18206
mp 18183 18184 18207
intro 18208
mp 18174 18180 18209
intro 18210
mp 18177 18178 18211
intro 18212
mp 18124 1845 18213
intro 18214
mp 18126 18169 18215
intro 18216
dne 18217
mp 18124 1845 18218
intro 18219
gen 18220
mp 412 18113 18221
intro 18222
dne 18223
intro 18224
mp 415 1845 13087
intro 18226
dne 18227
mp 407 18225 18228
mp 18107 1845 18229
intro 18230
gen 18231
mp 418 1845 18232
intro 18233
dne 18234
intro 18235
gen 18236
mp 18055 18096 18237
gen 18238
mp 421 18043 18239
intro 18240
imp 2042 388
imp 349 18242
all 18243
imp 18244 392
imp 18245 89
imp 18246 89
imp 349 18247
imp 18248 89
imp 18249 89
all 18250
imp 18251 89
imp 400 18252
all 18253
imp 1307 388
imp 349 18255
all 18256
imp 18257 215
imp 18258 89
imp 18259 89
imp 349 18260
imp 18261 89
imp 18262 89
all 18263
imp 18264 89
ind 400
= 59 183
imp 18267 89
all 18268
imp 18269 89
imp 1307 18270
imp 349 18271
all 18272
imp 117 89
imp 18273 18274
imp 18275 89
imp 18276 89
imp 340 18277
imp 18278 89
spec 18263 208 1845
= 231 0
imp 18281 89
all 18282
imp 18283 89
spec 196 0 1845
spec 6375 1 6376
spec 6374 0 18286
mp 349 18287 1845
mp 1307 18288 1845
mp 18284 18285 18289
intro 18290
dne 18291
intro 18292
intro 18293
gen 18294
mp 18273 1845 18295
mp 117 18296 12710
intro 18297
mp 18276 18077 18298
intro 18299
mp 18279 18280 18300
intro 18301
mp 18265 18266 18302
imp 2083 388
imp 349 18304
all 18305
imp 18306 9853
imp 18307 89
imp 18308 89
imp 349 18309
imp 18310 89
imp 18311 89
all 18312
imp 18313 89
* 5 183
= 231 18315
imp 18316 89
all 18317
imp 18318 89
* 17 403
= 59 18320
imp 18321 89
all 18322
imp 18323 89
imp 2042 18324
imp 349 18325
all 18326
= 128 18315
imp 18328 89
all 18329
imp 18330 89
imp 18331 89
imp 18327 18332
imp 18333 89
imp 18334 89
imp 18319 18335
imp 18336 89
spec 18312 10893 1845
= 231 183
imp 18339 89
all 18340
imp 18341 89
spec 356 1 1845
spec 355 6 18343
mp 349 18344 1845
spec 340 5 1845
mp 18342 18345 18346
mp 18319 1845 18347
imp 3648 89
= 70 163
imp 18350 89
all 18351
imp 18352 89
imp 6354 18353
spec 369 1 1845
spec 368 5 18355
spec 18354 183 18356
imp 468 275
imp 349 18358
spec 18359 1 1845
mp 349 18360 1845
spec 371 17 15851
spec 224 183 11098
mp 2042 18363 1845
mp 18349 18364 1845
mp 407 18362 18365
mp 384 18361 18366
mp 388 18357 18367
mp 18324 1845 18368
intro 18369
= 64 18315
spec 18322 5 1845
= 7116 18320
subst 918 1 183 1845 3728
* 1 403
= 408 18375
spec 66 183 1845
spec 18376 5 18377
subst 18373 183 1 18374 18378
mp 18371 18372 18379
intro 18380
mp 18324 1845 18381
intro 18382
mp 18349 18370 18383
intro 18384
dne 18385
intro 18386
intro 18387
gen 18388
mp 18327 1845 18389
= 8 18315
imp 18391 89
all 18392
imp 18393 89
spec 3230 10893 3235
mp 136 18395 1845
spec 379 1 1845
spec 378 6 18397
mp 18342 18398 18346
mp 18394 18396 18399
mp 18331 18390 18400
intro 18401
mp 18334 18348 18402
intro 18403
mp 18337 18338 18404
intro 18405
intro 18406
mp 136 1845 1845
intro 18408
intro 18409
mp 393 1845 18410
intro 18411
dne 18412
mp 136 18407 18413
intro 18414
mp 391 1845 1845
intro 18416
intro 18417
mp 393 1845 18418
intro 18419
dne 18420
mp 391 18415 18421
intro 18422
mp 394 1845 1845
intro 18424
intro 18425
mp 396 1845 18426
intro 18427
dne 18428
mp 394 18423 18429
intro 18430
mp 396 1845 12068
intro 18432
dne 18433
mp 349 18431 18434
intro 18435
mp 397 18436 1845
mp 18314 1845 18437
intro 18438
gen 18439
mp 399 1845 18440
intro 18441
dne 18442
intro 18443
gen 18444
mp 18254 18303 18445
gen 18446
mp 402 18241 18447
intro 18448
+ 14104 1
= 18450 69
imp 18451 89
all 18452
imp 18453 89
= 25 14104
imp 18455 89
all 18456
imp 18457 89
= 128 14890
imp 18459 89
all 18460
imp 18461 89
+ 14890 1
= 18463 5
imp 18464 89
all 18465
imp 18466 89
imp 18467 136
imp 18462 18468
spec 3743 7261 3744
spec 18469 59 18470
= 5 7261
spec 3089 7261 3090
= 1 14104
refl 7261
law 18475
subst 18474 7261 5 9728 18476
mp 18472 18473 18477
mp 18458 18471 18478
= 18463 163
imp 18480 89
all 18481
imp 18482 89
imp 349 18483
imp 9921 18484
= 162 7629
imp 18486 89
all 18487
imp 18488 89
imp 123 18489
imp 9925 18490
all 18491
spec 9847 5 9848
spec 18492 51 18493
spec 18485 1 18494
mp 9814 18495 9859
mp 349 18496 1845
mp 18454 18479 18497
intro 18498
gen 18499
gen 18500
mp 380 18449 18501
intro 18502
+ 1491 1
= 18504 6320
imp 18505 89
all 18506
imp 18507 89
= 7220 18
imp 18509 89
all 18510
imp 18511 89
imp 18512 3228
all 18513
spec 181 5 1845
spec 18514 1 18515
spec 179 51 18516
= 184 6320
imp 18518 89
all 18519
imp 18520 89
= 18504 183
imp 18522 89
all 18523
imp 18524 89
+ 2420 1
= 18526 403
imp 18527 89
all 18528
imp 18529 89
= 18526 5
imp 18531 89
all 18532
imp 18533 89
imp 2591 18534
imp 18530 18535
+ 2422 1
= 18537 17
imp 18538 89
all 18539
imp 18540 89
= 18537 5
imp 18542 89
all 18543
imp 18544 89
imp 123 18545
imp 18541 18546
all 18547
spec 140 6320 1845
spec 18548 6 18549
spec 18536 6296 18550
= 6320 6
imp 6413 18534
spec 125 6320 1845
spec 18553 6 18554
subst 3648 6 2454 6427 4461
subst 6413 2454 6 18556 6409
mp 18552 18555 18557
mp 18525 18551 18558
= 7 6320
imp 18560 89
all 18561
imp 18562 89
spec 9645 6296 9646
mp 188 18564 1845
= 208 6296
spec 10216 6296 10217
subst 10223 6296 231 10222 10235
subst 3749 231 6296 18568 10244
mp 18566 18567 18569
mp 18563 18565 18570
mp 18521 18559 18571
mp 18508 18517 18572
intro 18573
gen 18574
gen 18575
mp 373 18503 18576
intro 18577
= 6468 453
imp 18579 89
all 18580
imp 18581 89
* 127 64
= 18583 69
spec 18580 64 1845
* 142 9696
= 18586 1
* 358 5
* 7629 17
= 18589 7116
refl 18588
law 18591
subst 18590 358 17 1845 18592
= 1 18589
spec 15384 1 15385
spec 14933 5 18595
subst 18594 18588 18583 18596 18592
subst 18587 18588 69 18593 18597
mp 18584 18585 18598
intro 18599
mp 18582 1845 18600
intro 18601
gen 18602
mp 361 1845 18603
intro 18604
dne 18605
intro 18606
gen 18607
gen 18608
gen 18609
mp 370 18578 18610
intro 18611
+ 986 1
= 18613 69
imp 18614 89
all 18615
imp 18616 89
= 18613 5
imp 18618 89
all 18619
imp 18620 89
imp 18621 349
imp 990 18622
spec 6375 986 6376
spec 18623 59 18624
= 51 986
imp 8633 349
spec 125 51 1845
spec 18627 986 18628
mp 18626 18629 11013
mp 990 18625 18630
= 18613 163
imp 18632 89
all 18633
imp 18634 89
imp 349 18635
imp 594 18636
= 13637 7629
imp 18638 89
all 18639
imp 18640 89
imp 123 18641
imp 464 18642
all 18643
spec 13652 5 13653
spec 18644 51 18645
spec 18637 1 18646
mp 345 18647 1845
mp 349 18648 1845
mp 18617 18631 18649
intro 18650
intro 18651
gen 18652
gen 18653
mp 357 18612 18654
intro 18655
imp 112 340
spec 190 0 1845
spec 18657 1 18658
mp 112 18659 3856
gen 18660
mp 341 18656 18661
intro 18662
= 0 239
imp 18664 89
all 18665
imp 18666 89
imp 18667 89
imp 237 18668
imp 18669 89
= 0 295
imp 18671 89
all 18672
imp 18673 89
imp 18674 89
imp 293 18675
imp 18676 89
imp 284 18677
= 0 309
imp 18679 89
all 18680
imp 18681 89
imp 18682 89
imp 308 18683
imp 18684 89
imp 304 18685
imp 18686 89
imp 18678 18687
imp 18688 89
imp 12130 18689
imp 250 18690
all 18691
all 18692
imp 18670 89
imp 18693 18694
imp 18695 89
imp 18696 89
imp 18670 18697
imp 18698 89
imp 18699 89
all 18700
imp 18701 89
spec 334 0 1845
* 51 0
s 18704
= 231 18705
imp 18706 89
all 18707
imp 18708 89
* 1 18705
+ 18710 0
= 0 18711
imp 18712 89
all 18713
imp 18714 89
imp 18715 89
imp 18709 18716
imp 18717 89
* 183 0
s 18719
= 7 18720
imp 18721 89
all 18722
imp 18723 89
* 1 18720
+ 18725 5
= 0 18726
imp 18727 89
all 18728
imp 18729 89
imp 18730 89
imp 18724 18731
imp 18732 89
* 287 0
s 18734
= 286 18735
imp 18736 89
all 18737
imp 18738 89
* 1 18735
+ 18740 6
= 0 18741
imp 18742 89
all 18743
imp 18744 89
imp 18745 89
imp 18739 18746
imp 18747 89
imp 284 18748
= 7 18735
imp 18750 89
all 18751
imp 18752 89
+ 18740 5
= 0 18754
imp 18755 89
all 18756
imp 18757 89
imp 18758 89
imp 18753 18759
imp 18760 89
imp 304 18761
imp 18762 89
imp 18749 18763
imp 18764 89
imp 18733 18765
imp 250 18766
all 18767
all 18768
imp 18718 89
imp 18769 18770
imp 18771 89
imp 18772 89
imp 18718 18773
imp 18774 89
spec 18700 0 1845
= 2482 18705
spec 18707 0 1845
= 1 18705
= 18705 208
mul0 51
law 18781
refl 18705
law 18783
subst 18780 18704 0 18782 18784
subst 18779 18705 51 18785 18784
subst 11009 51 18705 18786 2486
mp 18777 18778 18787
intro 18788
mp 18709 1845 18789
* 0 18705
+ 18791 0
= 0 18792
spec 18713 0 1845
= 1 18792
= 18792 1
= 18792 8187
= 18791 1
* 0 51
spec 49 51 1845
= 18791 48
refl 18791
law 18802
subst 18801 18705 51 18785 18803
subst 18798 18799 0 18800 18804
refl 18792
law 18806
subst 18797 18791 0 18805 18807
subst 18796 10994 0 10996 18808
subst 18795 18792 0 18809 18807
mp 18793 18794 18810
intro 18811
mp 18715 18790 18812
intro 18813
mp 18718 1845 18814
mp 18769 1845 8248
mp 18718 18816 18814
intro 18817
mp 18772 18815 18818
intro 18819
mp 18775 18776 18820
intro 18821
mp 18702 18703 18822
intro 18823
mp 336 18663 18824
intro 18825
spec 4818 1 4819
spec 2593 5 18827
spec 5890 1 5891
mp 123 18829 1845
mp 202 18830 1845
mp 201 18828 18831
mp 219 18832 1845
mp 8225 8226 18833
intro 18834
dne 18835
intro 18836
intro 18837
gen 18838
gen 18839
mp 230 18826 18840
intro 18841
mp 207 17937 1845
spec 1062 1 1845
+ 662 5
= 18845 1
= 1 148
refl 150
law 18848
subst 18847 150 17 1845 18849
subst 1571 17 150 18850 4375
= 18845 143
+ 51 11916
+ 127 208
+ 142 6
= 1 18855
= 18855 1
+ 142 2454
= 18858 1
+ 51 7167
= 18860 231
spec 2426 1 2427
refl 7203
law 18863
subst 18861 128 11916 18862 18864
spec 2434 1 2440
subst 18859 7203 18853 18865 18866
= 18855 143
refl 18854
law 18869
subst 18868 208 231 10244 18870
subst 18857 7202 18853 18867 18871
subst 18856 18854 18853 18872 18870
+ 2404 1
+ 2507 5
= 18875 1
spec 2518 1 2519
subst 18876 7203 18853 18865 18877
= 18845 13
refl 766
law 18880
subst 18879 403 2404 3588 18881
subst 18846 18874 18853 18878 18882
subst 18846 18853 18854 18873 18883
subst 18852 208 5 17268 18884
subst 18846 150 17 18851 18885
mp 2584 18844 18886
intro 18887
mp 1064 1845 18888
intro 18889
gen 18890
mp 211 18843 18891
intro 18892
dne 18893
mp 2587 1845 18894
intro 18895
= 127 128
= 1 3572
refl 3173
law 18899
subst 18898 3173 17 3175 18900
subst 18897 0 1 6310 18901
subst 4017 25 5 1845 18902
mp 37 1845 18903
intro 18904
dne 18905
mp 2587 1845 18906
intro 18907
mp 207 18896 18908
intro 18909
dne 18910
mp 2587 1845 18911
intro 18912
gen 18913
mp 122 1845 18914
intro 18915
dne 18916
intro 18917
intro 18918
gen 18919
gen 18920
mp 226 18842 18921
intro 18922
imp 994 2079
all 18924
imp 221 18925
all 18926
imp 112 89
imp 18928 1307
all 18929
ind 221
mp 112 1845 3856
intro 18932
dne 18933
intro 18934
gen 18935
mp 18930 18931 18936
= 25 403
imp 18938 89
all 18939
imp 18940 89
spec 189 17 2602
spec 9854 1 1845
spec 2656 1 2657
mp 136 18944 1845
subst 2615 208 5 17268 18945
mp 2587 1845 18946
intro 18947
mp 392 18943 18948
mp 384 18942 18949
subst 2083 208 5 17268 18950
mp 18941 1845 18951
intro 18952
gen 18953
mp 211 18843 18954
intro 18955
dne 18956
mp 2079 1845 18957
intro 18958
spec 112 6 1845
subst 2042 0 1 6310 18960
mp 2079 1845 18961
intro 18962
mp 207 18959 18963
intro 18964
dne 18965
intro 18966
gen 18967
intro 18968
gen 18969
mp 18927 18937 18970
mp 222 18923 18971
intro 18972
= 208 0
imp 18974 89
= 6 208
imp 18976 89
all 18977
imp 18978 89
imp 18975 18979
imp 213 18980
all 18981
= 0 0
imp 18983 89
= 0 208
imp 18985 89
all 18986
imp 18987 89
imp 18984 18988
ind 213
mp 18983 1845 9104
intro 18991
dne 18992
intro 18993
mp 18989 18990 18994
= 208 208
spec 18977 1 1845
refl 208
law 18998
mp 18996 18997 18999
intro 19000
intro 19001
intro 19002
gen 19003
mp 18982 18995 19004
mp 214 18973 19005
intro 19006
mp 201 18828 1845
spec 125 1 1845
spec 124 5 19009
subst 278 5 1 1845 4041
mp 918 19010 19011
mp 219 19008 19012
mp 8225 8226 19013
intro 19014
intro 19015
gen 19016
gen 19017
mp 205 19007 19018
intro 19019
nz 1
law 19021
+ 5 208
= 19023 6414
+ 1 6
= 19025 8187
imp 19026 6403
+ 1 183
= 19028 13
= 183 5
imp 19029 19030
all 19031
spec 46 208 1845
spec 19032 0 19033
spec 19027 5 19034
+ 17 6
= 19036 1
= 1 3173
refl 6414
law 19039
subst 19038 6414 5 6419 19040
subst 16538 5 6414 19041 1845
+ 17 2454
= 19043 1
spec 7042 1 7048
subst 19044 2456 16535 16545 19045
= 19036 25
refl 19023
law 19048
subst 19047 208 231 10244 19049
subst 19037 15503 16535 19046 19050
subst 19037 16535 7 16556 19051
subst 19037 7 6414 19042 19052
mp 19024 19035 19053
mp 18974 19022 19054
mp 89 1845 19055
intro 19056
gen 19057
mp 194 1845 19058
intro 19059
dne 19060
intro 19061
gen 19062
mp 197 19020 19063
intro 19064
spec 9641 1 1845
+ 403 5
= 19067 208
= 1 150
refl 25
law 19070
subst 19069 25 5 1845 19071
subst 278 5 25 19072 4041
= 19067 1
+ 51 42
s 25
= 1 7028
= 7028 1
+ 42 51
= 7035 1
+ 1 7093
spec 15504 17 15506
+ 1 1491
= 7050 8
refl 19083
law 19085
subst 19084 1491 7093 16912 19086
+ 7031 1
= 19088 7044
spec 22 17 14051
spec 19089 51 19090
subst 19080 19083 19081 19087 19091
subst 19080 19081 19075 19082 19092
s 42
= 1 7035
+ 42 0
s 19096
= 7069 208
add0 42
law 19099
refl 19097
law 19101
subst 19098 19096 42 19100 19102
addS 42 0
law 19104
subst 19080 19097 19094 19103 19105
refl 19079
law 19107
subst 19095 19079 19094 19106 19108
= 7028 208
spec 11917 1 11918
refl 19076
law 19112
subst 19110 25 42 19111 19113
subst 19078 19094 19079 19109 19114
subst 19078 19079 19075 19093 19115
subst 19077 19076 19075 19116 19113
+ 2404 5
= 19118 1
= 7096 231
refl 7041
law 19121
subst 19120 25 42 19111 19122
= 18874 7203
spec 2458 17 2459
spec 19124 1 19125
subst 19119 7041 19075 19123 19126
= 19067 13
refl 184
law 19129
subst 19128 183 7093 16925 19130
subst 19074 16546 19075 19127 19131
subst 19074 19075 19076 19117 19132
subst 19068 25 5 19073 19133
mp 185 19066 19134
intro 19135
mp 9643 1845 19136
intro 19137
gen 19138
mp 122 1845 19139
intro 19140
dne 19141
intro 19142
gen 19143
gen 19144
mp 191 19065 19145
intro 19146
spec 145 1 1845
+ 128 5
= 19149 18
= 7220 128
= 7167 127
imp 19151 19152
= 11626 8
= 11625 5
imp 19154 19155
all 19156
spec 40 128 1845
spec 19157 17 19158
spec 19153 5 19159
+ 7167 17
= 19161 1
+ 1 7031
+ 148 5
= 1 19164
= 19164 1
+ 7036 5
= 19167 1
+ 5 11916
spec 32 127 14348
+ 17 7167
= 19171 25
refl 7044
law 19173
subst 19172 128 11916 18862 19174
spec 7058 1 7062
subst 19168 7044 19169 19175 19176
subst 19168 19169 19163 19170 19177
= 19164 13
refl 174
law 19180
subst 19179 150 7031 7085 19181
subst 19166 19088 19163 19178 19182
subst 19165 174 19163 19183 19181
+ 11916 5
+ 5 142
+ 19186 17
= 19187 1
+ 1 150
+ 5 148
= 19190 8
refl 19189
law 19192
subst 19191 150 7031 7085 19193
+ 19186 1
= 19195 7206
spec 22 127 14051
spec 19196 5 19197
subst 19188 19189 19163 19194 19198
= 19161 42
refl 19149
law 19201
subst 19200 128 11916 18862 19202
subst 19162 19185 19163 19199 19203
subst 19162 19163 174 19184 19204
subst 19162 174 18 1845 19205
mp 19150 19160 19206
mp 129 19148 19207
intro 19208
mp 147 1845 19209
intro 19210
gen 19211
mp 177 1845 19212
intro 19213
dne 19214
intro 19215
gen 19216
gen 19217
gen 19218
mp 182 19147 19219
intro 19220
= 10470 161
imp 19222 89
all 19223
imp 19224 89
= 10482 10313
imp 19226 89
all 19227
imp 19228 89
+ 7143 6468
+ 10313 19230
= 19231 161
spec 19227 19230 1845
+ 10383 64
+ 10331 19234
= 19235 7156
= 1 13897
refl 576
law 19238
subst 19237 576 142 1845 19239
subst 3699 142 576 19240 12890
* 13897 5
+ 10383 19242
+ 10331 19243
* 13897 1
= 19244 19245
= 1 7167
refl 128
law 19248
subst 19247 128 17 1845 19249
subst 1571 17 128 19250 4375
= 19244 1
+ 7143 14817
+ 7147 19253
+ 64 19254
* 576 128
* 13897 7167
= 1 19257
= 19257 1
+ 5 469
* 19260 11916
+ 17 613
* 19262 19186
= 19263 1
+ 64 7143
+ 7147 14817
+ 19265 19266
+ 9696 10383
* 142 613
+ 13955 19269
+ 19268 19270
= 19271 1
+ 7143 19266
+ 64 19273
+ 10383 19270
+ 9696 19275
= 19276 14727
+ 10383 13982
+ 13955 10384
= 19278 19279
spec 16968 7147 16969
spec 19280 14817 19281
refl 19274
law 19283
subst 19277 19273 19254 19282 19284
+ 19268 1
+ 9696 10384
= 19286 19287
spec 14837 7143 14838
spec 19288 19266 19289
subst 19272 19274 19255 19285 19290
* 5 11916
* 469 11916
+ 19292 19293
* 17 19186
* 613 19186
+ 19295 19296
= 19297 1
+ 19265 19293
+ 19268 19296
= 19300 19286
= 19296 1
+ 6477 10313
+ 8481 10331
= 19304 1
+ 7147 10313
+ 13955 10331
= 19307 13982
spec 14554 127 14555
refl 19306
law 19310
subst 19308 10313 14817 19309 19311
+ 1 10331
= 19304 19313
refl 19303
law 19315
subst 19314 6477 7147 14556 19316
subst 19305 19306 19266 19312 19317
* 613 8
+ 8481 6488
= 19319 19320
spec 8579 1 8580
spec 19321 127 19322
subst 19302 19303 19266 19318 19323
refl 19299
law 19325
subst 19301 19293 19266 19324 19326
+ 1 19296
= 19297 19328
= 19295 1
+ 59 7143
+ 69 10383
= 19332 10385
refl 19331
law 19334
subst 19333 59 64 9701 19335
spec 14118 1 14119
spec 72 127 19337
subst 19330 19331 19265 19336 19338
refl 19294
law 19340
subst 19329 19292 19265 19339 19341
subst 19298 19299 19267 19327 19342
* 19262 1
+ 70 6488
= 19344 19345
* 150 1
+ 358 59
= 19347 19348
all 19349
spec 80 5 1845
spec 19350 469 19351
spec 19346 11916 19352
subst 19264 19294 19267 19343 19353
subst 19264 19267 19255 19291 19354
* 19260 128
* 19262 7167
= 19357 19344
refl 19356
law 19359
subst 19358 128 11916 18862 19360
* 1 7167
= 19257 19362
spec 14204 5 14205
refl 19256
law 19365
subst 19363 576 19260 19364 19366
subst 19259 19356 19261 19361 19367
subst 19259 19261 19255 19355 19368
subst 19258 19256 19255 19369 19366
+ 7147 7143
+ 64 19371
+ 14817 19372
+ 13955 10383
+ 9696 19374
+ 19269 19375
= 19376 1
+ 14817 19371
+ 64 19378
+ 19269 19374
+ 9696 19380
= 19381 14727
= 19380 1
+ 14817 7143
+ 7147 19384
+ 19269 10383
+ 13955 19386
= 19387 13982
+ 19269 1
+ 1 19269
= 19389 19390
spec 15 14817 1845
spec 19391 7143 19392
refl 19385
law 19394
subst 19388 19384 19253 19393 19395
+ 19269 13982
+ 13955 19389
= 19397 19398
* 469 620
+ 19400 8
+ 19400 1
+ 5 19402
= 19401 19403
all 19404
spec 34 14817 1845
spec 19405 7147 19406
spec 19399 7143 19407
subst 19383 19385 19254 19396 19408
refl 19379
law 19410
subst 19382 19378 19254 19409 19411
+ 19269 14727
+ 9696 19389
= 19413 19414
spec 19405 64 19406
spec 19415 19371 19416
subst 19377 19379 19255 19412 19417
* 576 1
+ 7143 19419
+ 14817 19420
+ 19269 19243
= 19422 19389
= 19243 1
+ 64 7147
+ 7143 19425
+ 9696 13955
+ 10383 19427
= 19428 1
+ 7143 7147
+ 64 19430
+ 10383 13955
+ 9696 19432
= 19433 14727
spec 10386 7147 10387
refl 19431
law 19436
subst 19434 19430 19371 19435 19437
+ 10383 14727
= 19439 19287
spec 16968 64 16969
spec 19440 7147 19441
subst 19429 19431 19372 19438 19442
= 19243 10384
= 19242 1
* 19260 1
* 19262 5
= 19447 1
+ 59 6477
+ 69 8481
= 19450 1
+ 64 6477
+ 9696 8481
= 19453 14727
refl 19452
law 19455
subst 19454 6477 7147 14556 19456
= 19450 8546
refl 19449
law 19459
subst 19458 59 64 9701 19460
subst 19451 19452 19425 19457 19461
spec 19346 1 19352
subst 19448 19449 19425 19462 19463
= 19242 64
refl 19419
law 19466
subst 19465 576 19260 19364 19467
subst 19445 19446 19425 19464 19468
refl 19420
law 19470
subst 19444 19419 19425 19469 19471
subst 19424 19426 19372 19443 19472
refl 19421
law 19474
subst 19423 19420 19372 19473 19475
+ 1 19243
= 19244 19477
+ 10313 19420
refl 19479
law 19480
subst 19478 10313 14817 19309 19481
subst 19252 19421 19373 19476 19482
subst 19252 19373 19255 19418 19483
subst 19252 19255 19256 19370 19484
subst 19246 128 17 19251 19485
subst 19236 576 142 19241 19486
mp 19232 19233 19487
intro 19488
mp 19229 1845 19489
intro 19490
gen 19491
mp 131 1845 19492
intro 19493
dne 19494
mp 19225 1845 19495
intro 19496
gen 19497
mp 146 1845 19498
intro 19499
dne 19500
intro 19501
intro 19502
gen 19503
gen 19504
gen 19505
gen 19506
mp 173 19221 19507
intro 19508
+ 7014 1
= 19510 148
imp 19511 89
all 19512
imp 19513 89
+ 1409 1
= 19515 7014
imp 19516 89
all 19517
imp 19518 89
+ 7014 8
= 19520 148
spec 19517 8 1845
+ 1409 18
= 19523 11916
+ 13897 1
= 19523 19525
= 19523 1
+ 5 7125
+ 1 19528
+ 576 128
+ 13897 7167
= 1 19531
= 19531 1
+ 19260 11916
+ 19262 19186
= 19535 1
+ 1 7125
+ 5 19537
spec 32 7125 14348
+ 469 11916
+ 5 19540
+ 613 19186
+ 17 19542
= 19543 25
= 19542 1
+ 1 7014
+ 5 1409
= 19547 8
spec 14204 127 14205
refl 19546
law 19550
subst 19548 7014 7125 19549 19551
+ 620 8
+ 5 4796
= 19553 19554
all 19555
spec 34 469 1845
spec 19556 1 19557
spec 3562 127 19558
subst 19545 19546 19537 19552 19559
refl 19541
law 19561
subst 19544 19540 19537 19560 19562
+ 19262 1
+ 17 2307
= 19564 19565
spec 7060 469 7061
spec 19566 11916 19567
subst 19536 19541 19538 19563 19568
subst 19536 19538 19529 19539 19569
+ 19260 128
+ 19262 7167
= 19572 19564
refl 19571
law 19574
subst 19573 128 11916 18862 19575
+ 1 7167
= 19531 19577
refl 19530
law 19579
subst 19578 576 19260 19364 19580
subst 19533 19571 19534 19576 19581
subst 19533 19534 19529 19570 19582
subst 19532 19530 19529 19583 19580
+ 7125 13
+ 142 613
+ 19586 14060
= 19587 1
+ 1 19260
+ 127 19589
+ 5 19262
+ 142 19591
= 19592 1
+ 127 19260
+ 1 19594
+ 142 19262
+ 5 19596
= 19597 8
+ 142 25
= 19599 7057
spec 2438 5 2439
spec 19600 469 19601
refl 19595
law 19603
subst 19598 19594 19528 19602 19604
spec 7207 19260 14492
subst 19593 19595 19529 19605 19606
+ 469 13
+ 127 19608
+ 613 14060
+ 142 19610
= 19611 143
= 19610 1
+ 1 576
+ 5 13897
= 19615 8
refl 19614
law 19617
subst 19616 576 19260 19364 19618
spec 3562 5 19558
subst 19613 19614 19589 19619 19620
refl 19609
law 19622
subst 19612 19608 19589 19621 19623
+ 19586 1
+ 142 2307
= 19625 19626
spec 3516 469 3517
spec 19627 13 19628
subst 19588 19609 19590 19624 19629
subst 19588 19590 19529 19607 19630
+ 7125 8
+ 19586 18
= 19633 19625
refl 19632
law 19635
subst 19634 8 13 14294 19636
+ 1 18
= 19523 19638
refl 19520
law 19640
subst 19639 7014 7125 19549 19641
subst 19527 19632 19585 19637 19642
subst 19527 19585 19529 19631 19643
subst 19527 19529 19530 19584 19644
subst 19526 128 17 19251 19645
subst 19524 576 142 19241 19646
mp 19521 19522 19647
intro 19648
mp 19519 1845 19649
intro 19650
gen 19651
mp 131 1845 19652
intro 19653
dne 19654
mp 19514 1845 19655
intro 19656
gen 19657
mp 146 1845 19658
intro 19659
dne 19660
intro 19661
intro 19662
gen 19663
gen 19664
gen 19665
gen 19666
mp 160 19509 19667
intro 19668
= 7205 17
spec 9837 8 1845
+ 469 18
= 19672 1
= 19672 13
= 1 11625
subst 19675 7167 127 1845 11751
refl 127
law 19677
subst 3641 127 7167 19676 19678
+ 1 19186
+ 11625 5
= 1 19681
= 19681 1
+ 11913 5
= 19684 1
+ 5 2425
spec 32 142 14348
+ 17 576
= 19688 25
spec 3505 1 3506
refl 7206
law 19691
subst 19689 143 2425 19690 19692
+ 11913 1
+ 17 1950
= 19694 19695
spec 7060 142 7061
spec 19696 1 19697
subst 19685 7206 19686 19693 19698
subst 19685 19686 19680 19687 19699
= 19681 13
spec 3505 5 3506
refl 7220
law 19703
subst 19701 7167 19186 19702 19704
subst 19683 19195 19680 19700 19705
subst 19682 7220 19680 19706 19704
+ 142 13
+ 469 14060
= 19709 1
+ 5 11625
= 19711 8
refl 19577
law 19713
subst 19712 7167 19186 19702 19714
spec 3563 1 3564
spec 2437 5 19716
subst 19710 19577 19680 19715 19717
= 19672 1950
refl 7205
law 19720
subst 19719 8 13 14294 19721
subst 19673 19708 19680 19718 19722
subst 19673 19680 7220 19707 19723
subst 19674 7167 127 19679 19724
subst 19673 128 17 19251 19725
mp 19670 19671 19726
intro 19727
mp 9839 1845 19728
intro 19729
gen 19730
mp 131 1845 19731
intro 19732
dne 19733
mp 3228 1845 19734
intro 19735
gen 19736
mp 131 1845 19737
intro 19738
dne 19739
intro 19740
intro 19741
gen 19742
gen 19743
gen 19744
mp 141 19669 19745
intro 19746
= 6414 1
spec 121 0 1845
= 3173 1
subst 19750 5 1 1845 6419
mp 19748 19749 19751
intro 19752
intro 19753
gen 19754
gen 19755
mp 126 19747 19756
intro 19757
= 6296 208
spec 115 51 1845
subst 1645 208 231 10244 18999
subst 6321 231 208 19761 10222
mp 19759 19760 19762
intro 19763
gen 19764
mp 118 19758 19765
intro 19766
spec 110 1 1845
spec 3 1 1845
mp 3 19768 19769
intro 19770
gen 19771
mp 113 19767 19772
intro 19773
= 8187 1
spec 105 0 1845
mp 19775 19776 10227
intro 19777
gen 19778
mp 108 19774 19779
intro 19780
* 1 0
= 19782 0
spec 100 0 1845
mul0 1
law 19785
mp 19783 19784 19786
intro 19787
gen 19788
mp 103 19781 19789
intro 19790
spec 95 1 1845
mp 56 19792 7181
intro 19793
gen 19794
mp 98 19791 19795
intro 19796
spec 90 51 1845
mp 53 19798 7279
intro 19799
gen 19800
mp 93 19797 19801
intro 19802
* 69 208
* 5 208
* 17 19805
= 19804 19806
imp 84 19807
all 19808
* 59 0
* 5 19782
= 19810 19811
ind 84
* 69 0
= 19814 1
* 5 0
= 11188 70
= 1 19816
refl 19782
law 19819
subst 19818 19782 0 19786 19820
refl 19816
law 19822
subst 19817 0 19782 19821 19823
= 1 11188
mul0 5
law 19826
subst 19825 19816 0 19827 19823
subst 6300 19816 19811 19824 19828
mul0 59
law 19830
subst 19815 0 19811 19829 19831
mp 19812 19813 19832
* 453 6
= 19834 1
+ 82 69
* 453 5
+ 19837 453
= 19838 1
+ 83 69
+ 17192 453
= 19841 1
+ 59 5
* 17 19843
+ 69 17
* 127 19845
= 19846 358
* 17 6
= 1 19848
mulS 5 1
law 19850
refl 19805
law 19852
subst 19849 19805 19843 19851 19853
refl 19844
law 19855
subst 19847 19843 19805 19854 19856
= 1 19846
+ 69 1
* 127 19859
+ 17192 358
= 19860 19861
spec 14903 59 14904
spec 19862 5 19863
subst 19858 19844 19840 19864 19856
subst 19842 19844 19806 19857 19865
= 19838 16344
refl 19836
law 19868
subst 19867 82 83 1845 19869
subst 19839 19840 19806 19866 19870
mulS 69 1
law 19872
subst 19835 19836 19806 19871 19873
intro 19874
gen 19875
mp 19809 19833 19876
gen 19877
gen 19878
mp 87 19803 19879
intro 19880
* 3223 5
= 19882 1
* 1 18
* 5 3223
= 19885 1
+ 7116 64
+ 7143 9696
= 19888 1
+ 70 64
+ 163 9696
= 19891 11151
spec 66 1 1845
spec 65 5 19893
refl 19890
law 19895
subst 19892 64 59 19894 19896
+ 1 9696
= 19888 19898
spec 65 17 19893
refl 19887
law 19901
subst 19899 7116 70 19900 19902
subst 19889 19890 77 19897 19903
spec 7270 5 7272
subst 19886 19887 77 19904 19905
* 3223 1
* 1 3223
= 19907 19908
spec 66 18 1845
spec 19909 1 19910
subst 19883 19884 77 19906 19911
gen 19912
gen 19913
gen 19914
mp 81 19881 19915
intro 19916
* 17 19023
* 17 208
+ 69 19919
= 19918 19920
imp 72 19921
all 19922
* 5 8187
+ 59 19816
= 19924 19925
ind 72
* 17 6414
= 19928 1
= 69 1
+ 59 0
+ 69 0
= 19932 19859
refl 19931
law 19934
subst 19933 0 19816 19828 19935
= 1 19932
add0 59
law 19938
subst 19937 19931 59 19939 19935
subst 19930 19931 19925 19936 19940
= 19928 70
refl 19924
law 19943
subst 19942 8187 1 10227 19944
subst 19929 59 19925 19941 19945
mp 19926 19927 19946
* 127 19036
= 19948 1
* 17 9
s 18
* 127 19951
= 19952 1
+ 68 17
* 127 18
+ 19955 127
= 19956 1
+ 71 17
+ 453 163
+ 19959 127
= 19960 1
+ 70 17
+ 69 19962
+ 163 127
+ 453 19964
= 19965 9770
* 127 6
= 1 19967
mulS 17 1
law 19969
refl 19919
law 19971
subst 19968 19919 19962 19970 19972
refl 19963
law 19974
subst 19966 19962 19919 19973 19975
+ 19959 1
+ 453 11151
= 19977 19978
+ 9779 5
+ 19980 1
+ 9779 8
= 19981 19982
all 19983
spec 23 69 1845
spec 19984 70 19985
spec 19979 17 19986
subst 19961 19963 19920 19976 19987
= 19956 11916
refl 19954
law 19990
subst 19989 68 71 1845 19991
subst 19957 19958 19920 19988 19992
mulS 17 8
law 19994
subst 19953 19954 19920 19993 19995
= 19948 358
addS 5 1
law 19998
refl 19918
law 20000
subst 19997 19023 9 19999 20001
subst 19949 19950 19920 19996 20002
intro 20003
gen 20004
mp 19923 19947 20005
gen 20006
gen 20007
mp 75 19917 20008
intro 20009
= 19805 17958
imp 65 20011
all 20012
= 19782 48
ind 65
= 19816 1
subst 11224 48 0 11222 11226
subst 20016 0 48 20017 19786
mp 20014 20015 20018
= 19848 1
= 19845 1
+ 64 5
= 1 7961
spec 62 1 1845
spec 61 5 20024
refl 17958
law 20026
subst 20023 17958 20022 20025 20027
= 19845 42
refl 19843
law 20030
subst 20029 59 64 1845 20031
subst 20021 20022 17958 20028 20032
subst 20020 19843 17958 20033 19851
intro 20034
gen 20035
mp 20013 20019 20036
gen 20037
mp 67 20010 20038
intro 20039
* 6 208
+ 19805 208
= 20041 20042
imp 61 20043
all 20044
+ 19782 0
= 18078 20046
ind 61
= 18082 1
+ 19816 0
= 1 20050
add0 19782
law 20052
refl 20046
law 20054
subst 20051 20046 19782 20053 20055
subst 6300 19782 20046 20056 19821
subst 20049 0 20046 20057 18086
mp 20047 20048 20058
* 183 6
= 20060 1
+ 1170 183
= 20062 1
+ 60 6
+ 69 5
+ 20065 183
= 20066 1
+ 60 5
s 20068
+ 20065 17
s 20070
= 20071 1
+ 19843 1
s 20073
+ 19845 5
s 20075
= 20076 1
+ 19843 208
+ 19845 6
= 20079 19025
refl 20078
law 20081
subst 20080 19843 19805 19854 20082
= 1 20079
addS 19843 1
law 20085
subst 20084 20078 20074 20086 20082
subst 20077 20078 20042 20083 20087
= 20071 208
+ 20065 1
+ 19859 5
= 20090 20091
+ 546 1
+ 9770 5
= 20093 20094
all 20095
spec 29 59 1845
spec 20096 1 20097
spec 20092 5 20098
refl 20069
law 20100
subst 20089 20068 20073 20099 20101
subst 20072 20074 20042 20088 20102
addS 60 5
law 20104
subst 20067 20069 20042 20103 20105
= 20062 19028
subst 20107 58 60 1845 18199
subst 20063 20064 20042 20106 20108
mulS 6 1
law 20110
subst 20061 18197 20042 20109 20111
intro 20112
gen 20113
mp 20045 20059 20114
gen 20115
mp 63 20040 20116
intro 20117
* 51 208
= 20119 208
imp 56 20120
all 20121
= 18704 0
ind 56
mp 20123 20124 18782
* 51 6
= 20126 1
+ 55 51
+ 232 51
= 20129 1
+ 55 0
s 20131
+ 232 0
s 20133
= 20134 1
subst 10237 55 1 1845 10239
= 20134 208
add0 55
law 20138
refl 20132
law 20140
subst 20137 20131 55 20139 20141
subst 20135 10212 208 20136 20142
addS 55 0
law 20144
subst 20130 20132 208 20143 20145
mulS 51 1
law 20147
subst 20127 20128 208 20146 20148
intro 20149
gen 20150
mp 20122 20125 20151
mp 57 20118 20152
intro 20153
= 7261 1
+ 19782 1
+ 19816 5
= 20157 1
= 20157 13
refl 20156
law 20160
subst 20159 19782 0 19786 20161
subst 20158 2 1 19769 20162
mulS 1 0
law 20164
subst 20155 20156 1 20163 20165
gen 20166
mp 54 20154 20167
intro 20168
* 0 208
= 20170 0
imp 49 20171
all 20172
= 980 0
ind 49
mp 20174 20175 10999
* 0 6
= 20177 1
+ 48 0
+ 11223 0
= 20180 1
add0 48
law 20182
subst 20181 48 0 1845 20183
mulS 0 1
law 20185
subst 20178 20179 0 20184 20186
intro 20187
gen 20188
mp 20173 20176 20189
mp 50 20169 20190
intro 20191
= 128 25
imp 20193 4365
= 143 8
= 142 5
imp 20195 20196
all 20197
spec 40 17 1845
spec 20198 5 20199
spec 20194 1 20200
= 150 1
= 7031 1
spec 14 5 10221
subst 20203 13 8 20204 1845
subst 20202 42 8 20205 19111
mp 36 20201 20206
intro 20207
gen 20208
gen 20209
gen 20210
mp 47 20192 20211
intro 20212
+ 17 208
= 20214 19023
imp 20215 37
imp 38 20216
all 20217
= 6414 8187
imp 20219 119
ind 38
subst 19750 8187 1 10227 1845
subst 3088 6414 1 20222 19041
intro 20223
mp 20220 20221 20224
= 19076 9
inj 25 8
law 20227
= 7027 1
subst 20229 19023 9 19999 1845
= 1 7027
addS 17 1
law 20232
refl 20214
law 20234
subst 20231 20214 19076 20233 20235
subst 19078 20214 9 20230 20236
mp 20226 20228 20237
mp 36 1845 20238
intro 20239
intro 20240
gen 20241
mp 20218 20225 20242
gen 20243
gen 20244
mp 41 20213 20245
intro 20246
+ 127 18
= 20248 1
+ 3223 5
= 20250 1
+ 14060 1
+ 8343 1
= 20253 14754
spec 7060 17 7061
spec 20254 1 20255
= 20250 13
spec 11917 5 11918
refl 19
law 20259
subst 20257 18 14060 20258 20260
subst 20251 20252 31 20256 20261
= 1 20250
+ 3223 1
= 20264 14753
spec 7222 5 7223
spec 20265 1 20266
subst 20263 19 20 20267 20260
subst 20249 19 31 20262 20268
gen 20269
gen 20270
gen 20271
mp 35 20247 20272
intro 20273
+ 17 13
+ 150 17
= 1 20276
spec 7222 1 7223
spec 7059 5 20278
refl 26
law 20280
subst 20277 26 20275 20279 20281
= 20248 128
refl 20
law 20284
subst 20283 8 13 14294 20285
subst 20249 20275 26 20282 20286
subst 20251 20 26 20287 20267
gen 20288
gen 20289
gen 20290
mp 30 20274 20291
intro 20292
+ 18 208
+ 17 19023
= 20294 20295
imp 21 20296
all 20297
+ 8 0
+ 5 8187
= 20299 20300
ind 21
+ 18 0
= 20303 1
= 18 25
= 1 6414
refl 8187
law 20307
subst 20306 8187 1 10227 20308
refl 8
law 20310
subst 20305 1 8187 20309 20311
add0 8
law 20313
subst 20304 8 20300 20312 20314
mp 20301 20302 20315
+ 3223 6
= 20317 1
s 19
s 20250
= 20320 1
s 20
s 20248
= 20323 1
+ 17 9
+ 127 19951
= 20326 128
= 1 19036
subst 20328 19023 9 19999 19049
refl 20325
law 20330
subst 20327 9 19023 20329 20331
= 1 20326
addS 17 8
law 20334
subst 20333 20325 20322 20335 20331
subst 20324 20325 20295 20332 20336
= 20320 208
refl 20319
law 20339
subst 20338 19 20 1845 20340
subst 20321 20322 20295 20337 20341
addS 18 1
law 20343
subst 20318 20319 20295 20342 20344
intro 20345
gen 20346
mp 20298 20316 20347
gen 20348
gen 20349
mp 24 20293 20350
intro 20351
= 19023 16530
imp 14 20353
all 20354
= 8187 2
ind 14
= 1 8287
refl 2
law 20359
subst 20358 2 1 19769 20360
subst 19748 1 2 20361 10227
mp 20356 20357 20362
= 19951 1
s 13
= 1 16533
spec 11 1 1845
spec 10 5 20367
subst 20366 16530 20365 20368 16561
= 19951 208
refl 9
law 20371
subst 20370 8 13 1845 20372
subst 20364 20365 16530 20369 20373
subst 19037 9 16530 20374 19999
intro 20375
gen 20376
mp 20355 20363 20377
gen 20378
mp 16 20352 20379
intro 20380
+ 6 208
s 19023
= 20382 20383
imp 10 20384
all 20385
+ 208 0
= 20387 10224
ind 10
+ 6 0
= 20390 1
subst 18976 1 8187 20309 18999
add0 208
law 20393
subst 20391 208 10224 20392 20394
mp 20388 20389 20395
+ 183 6
= 20397 1
s 7
s 16536
= 20400 1
s 9
s 19951
= 20403 208
refl 20402
law 20405
subst 20404 9 19023 20329 20406
= 20400 208
refl 20399
law 20409
subst 20408 7 9 1845 20410
subst 20401 20402 20383 20407 20411
addS 6 1
law 20413
subst 20398 20399 20383 20412 20414
intro 20415
gen 20416
mp 20386 20396 20417
gen 20418
mp 12 20381 20419
intro 20420
+ 0 208
= 20422 208
imp 3 20423
all 20424
= 10994 0
ind 3
mp 20426 20427 10996
+ 0 6
= 20429 1
s 2
s 8287
= 20432 208
refl 20431
law 20434
subst 20433 2 1 1845 20435
addS 0 1
law 20437
subst 20430 20431 208 20436 20438
intro 20439
gen 20440
mp 20425 20428 20441
mp 4 20421 20442"
open PrimeLimitSurjKernel.ReplayBlock
theorem goalOk : allowed PrimeLimitSurjKernel.Theory.pa target := by decide +kernel
noncomputable def part0 := take PrimeLimitSurjKernel.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take PrimeLimitSurjKernel.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take PrimeLimitSurjKernel.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take PrimeLimitSurjKernel.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take PrimeLimitSurjKernel.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take PrimeLimitSurjKernel.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take PrimeLimitSurjKernel.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take PrimeLimitSurjKernel.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take PrimeLimitSurjKernel.Theory.pa part7.rest 11
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take PrimeLimitSurjKernel.Theory.pa part8.rest 10
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take PrimeLimitSurjKernel.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take PrimeLimitSurjKernel.Theory.pa part10.rest 10
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take PrimeLimitSurjKernel.Theory.pa part11.rest 5
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take PrimeLimitSurjKernel.Theory.pa part12.rest 5
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take PrimeLimitSurjKernel.Theory.pa part13.rest 6
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done PrimeLimitSurjKernel.Theory.pa target part14.rest := by decide +kernel
theorem verified : PrimeLimitSurjKernel.accept PrimeLimitSurjKernel.Theory.pa target certificate := 
  finish PrimeLimitSurjKernel.Theory.pa target certificate goalOk
    (link PrimeLimitSurjKernel.Theory.pa target (start certificate) 24 result0
    (link PrimeLimitSurjKernel.Theory.pa target part0.rest 10 result1
    (link PrimeLimitSurjKernel.Theory.pa target part1.rest 11 result2
    (link PrimeLimitSurjKernel.Theory.pa target part2.rest 2 result3
    (link PrimeLimitSurjKernel.Theory.pa target part3.rest 2 result4
    (link PrimeLimitSurjKernel.Theory.pa target part4.rest 2 result5
    (link PrimeLimitSurjKernel.Theory.pa target part5.rest 5 result6
    (link PrimeLimitSurjKernel.Theory.pa target part6.rest 6 result7
    (link PrimeLimitSurjKernel.Theory.pa target part7.rest 11 result8
    (link PrimeLimitSurjKernel.Theory.pa target part8.rest 10 result9
    (link PrimeLimitSurjKernel.Theory.pa target part9.rest 6 result10
    (link PrimeLimitSurjKernel.Theory.pa target part10.rest 10 result11
    (link PrimeLimitSurjKernel.Theory.pa target part11.rest 5 result12
    (link PrimeLimitSurjKernel.Theory.pa target part12.rest 5 result13
    (link PrimeLimitSurjKernel.Theory.pa target part13.rest 6 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    ((((∀ n0 : Nat, (((∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = 0) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n2)))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ n3)) + n4) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + (Nat.succ n3))) → False)) → False) → False)) → False)) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n2)))) → False)) → False) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + n3)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n0 : Nat, (((∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ 0)) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n2)))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ n3)) + n4) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + (Nat.succ n3))) → False)) → False) → False)) → False)) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n2)))) → False)) → False) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + n3)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n2 : Nat, ((n0 = ((n2 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (n2 + (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n3) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6)))) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6)))) → False)) → False) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n1)) + n6) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + (Nat.succ n1))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) → False)) → False) → False)) → False) :=
  PrimeLimitSurjKernel.export_negative verified PrimeLimitSurjKernel.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∃ n0 : Nat, (∃ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) ∧ ((∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n2) + n4) = 0)) → (((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n2)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n2))))) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ n3)) + n4) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + (Nat.succ n3)))))) ∧ ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n2)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n2))))) → False) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + n3)))))))))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))))))) ∧ ((∃ n0 : Nat, (∃ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) ∧ ((∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ 0))) → (((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n2)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n2))))) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ n3)) + n4) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + (Nat.succ n3)))))) ∧ ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n2)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n2))))) → False) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n1))) + n3)))))))))) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n2 : Nat, (n0 = ((n2 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + 0)))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (n2 + (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n3)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n6)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n6)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n6)) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n6)) → (((n8 = (Nat.succ 0)) → False) → (n8 = n6))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ n1)) + n6) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + (Nat.succ n1)))))))))))))))))) :=
  PrimeLimitSurjKernel.export_correct verified PrimeLimitSurjKernel.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end PrimeLimitSurjReplay

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace PrimeLimitSurjReplay
open PrimeLimitSurjKernel

theorem paProof :
    target.scoped 0 0 ∧ target.firstOrder ∧ Derives .pa [] target :=
  (accept_iff (m := .pa) (p := target)).mp ⟨certificate, verified⟩

theorem paSound (ρ : Env) : Holds ρ target :=
  accept_sound verified ρ

theorem paConsistent : ¬ Derives .pa [] .bot :=
  consistent .pa

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent

open Lean in
run_cmd do
  for n in [``verified, ``paProof, ``paSound, ``paConsistent] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"

end PrimeLimitSurjReplay
