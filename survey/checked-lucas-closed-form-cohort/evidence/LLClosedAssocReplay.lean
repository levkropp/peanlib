-- Self-contained LLClosedAssocKernel certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace LLClosedAssocKernel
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

end LLClosedAssocKernel



namespace LLClosedAssocKernel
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

end LLClosedAssocKernel



namespace LLClosedAssocKernel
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

end LLClosedAssocKernel



namespace LLClosedAssocKernel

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

end LLClosedAssocKernel



namespace LLClosedAssocKernel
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

end LLClosedAssocKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace LLClosedAssocKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``LLClosedAssocKernel.Term.var
  | "z" => some ``LLClosedAssocKernel.Term.zero
  | "s" => some ``LLClosedAssocKernel.Term.succ
  | "+" => some ``LLClosedAssocKernel.Term.add
  | "*" => some ``LLClosedAssocKernel.Term.mul
  | "bot" => some ``LLClosedAssocKernel.Form.bot
  | "=" => some ``LLClosedAssocKernel.Form.eq
  | "in" => some ``LLClosedAssocKernel.Form.mem
  | "imp" => some ``LLClosedAssocKernel.Form.imp
  | "all" => some ``LLClosedAssocKernel.Form.allN
  | "allS" => some ``LLClosedAssocKernel.Form.allS
  | "refl" => some ``LLClosedAssocKernel.Law.refl
  | "inj" => some ``LLClosedAssocKernel.Law.injective
  | "nz" => some ``LLClosedAssocKernel.Law.nonzero
  | "add0" => some ``LLClosedAssocKernel.Law.addZero
  | "addS" => some ``LLClosedAssocKernel.Law.addSucc
  | "mul0" => some ``LLClosedAssocKernel.Law.mulZero
  | "mulS" => some ``LLClosedAssocKernel.Law.mulSucc
  | "?" => some ``LLClosedAssocKernel.Proof.hole
  | "hyp" => some ``LLClosedAssocKernel.Proof.hyp
  | "law" => some ``LLClosedAssocKernel.Proof.law
  | "intro" => some ``LLClosedAssocKernel.Proof.intro
  | "mp" => some ``LLClosedAssocKernel.Proof.app
  | "dne" => some ``LLClosedAssocKernel.Proof.dne
  | "gen" => some ``LLClosedAssocKernel.Proof.genN
  | "genS" => some ``LLClosedAssocKernel.Proof.genS
  | "spec" => some ``LLClosedAssocKernel.Proof.specN
  | "specS" => some ``LLClosedAssocKernel.Proof.specS
  | "subst" => some ``LLClosedAssocKernel.Proof.subst
  | "ind" => some ``LLClosedAssocKernel.Proof.ind
  | "comp" => some ``LLClosedAssocKernel.Proof.comp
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

end LLClosedAssocKernel.Export


namespace LLClosedAssocReplay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : LLClosedAssocKernel.Form :=
  peanis_table% "v n5
v n3
* 0 1
z
s 3
s 4
s 5
v n4
v n2
* 7 8
* 6 9
+ 2 10
v n1
* 11 12
* 0 8
* 7 1
+ 14 15
v n0
* 16 17
* 6 18
+ 13 19
* 1 12
* 8 17
* 6 22
+ 21 23
* 0 24
* 1 17
* 8 12
+ 26 27
* 7 28
* 6 29
+ 25 30
= 20 31
* 11 17
* 16 12
+ 33 34
* 0 28
* 7 24
+ 36 37
= 35 38
bot
imp 39 40
imp 32 41
imp 42 40
all 43
all 44
all 45
all 46
all 47
all 48"
noncomputable def certificate : LLClosedAssocKernel.Proof :=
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
* 39 1
= 40 1
all 41
* 6 1
* 5 1
+ 44 1
= 43 45
all 46
all 47
* 1 5
= 44 49
all 50
all 51
* 17 8
* 17 5
* 17 1
+ 54 55
= 53 56
all 57
all 58
all 59
* 18 1
+ 55 44
= 61 62
all 63
all 64
all 65
* 54 1
* 17 44
= 67 68
all 69
all 70
all 71
v n5
v n3
* 73 74
s 39
s 76
v n4
* 78 17
* 77 79
+ 75 80
* 81 1
* 73 17
* 78 74
+ 83 84
* 85 5
+ 82 86
* 74 1
+ 88 54
* 73 89
* 74 5
* 77 55
+ 91 92
* 78 93
+ 90 94
= 87 95
* 81 5
* 85 1
* 77 98
+ 97 99
* 73 93
* 78 89
* 77 102
+ 101 103
= 100 104
hyp
v n6
* 107 78
* 77 75
+ 108 109
* 110 17
* 107 74
* 73 78
+ 112 113
* 114 5
* 77 115
+ 111 116
= 117 1
* 17 73
* 1 119
* 74 78
* 1 121
* 17 78
* 5 123
* 74 73
* 5 125
+ 124 126
+ 124 127
+ 124 128
+ 122 129
+ 122 130
+ 122 131
+ 120 132
+ 120 133
+ 120 134
* 77 91
+ 79 136
* 107 137
* 78 5
* 74 17
+ 139 140
* 73 141
* 77 142
+ 138 143
= 1 144
= 144 1
+ 120 126
+ 120 147
+ 120 148
+ 124 124
+ 124 150
+ 122 151
+ 122 152
+ 122 153
+ 149 154
* 74 107
* 5 156
* 78 107
* 17 158
+ 157 159
+ 157 160
+ 157 161
* 78 73
* 5 163
* 17 125
+ 165 165
+ 165 166
+ 164 167
+ 164 168
+ 164 169
+ 162 170
= 171 1
+ 148 154
+ 120 173
+ 161 170
+ 157 175
+ 157 1
= 176 177
= 175 1
+ 147 154
+ 120 180
+ 160 170
+ 157 182
= 183 177
= 182 1
+ 126 154
+ 120 186
+ 159 170
+ 157 188
= 189 177
= 188 1
+ 126 153
+ 122 192
+ 159 169
+ 164 194
+ 164 1
= 195 196
= 194 1
+ 126 152
+ 122 199
+ 159 168
+ 164 201
= 202 196
= 201 1
+ 126 151
+ 122 205
+ 159 167
+ 164 207
= 208 196
= 207 1
+ 126 150
+ 124 211
+ 159 166
+ 165 213
+ 165 1
= 214 215
= 213 1
+ 126 124
+ 124 218
+ 159 165
+ 165 220
= 221 215
+ 159 1
+ 1 159
= 223 224
spec 15 126 106
spec 225 124 226
refl 219
law 228
subst 222 218 127 227 229
+ 159 215
+ 165 223
= 231 232
v n7
* 73 234
* 74 235
+ 236 8
+ 236 1
+ 5 238
= 237 239
all 240
spec 34 126 106
spec 241 124 242
spec 233 124 243
subst 217 219 128 230 244
refl 212
law 246
subst 216 211 128 245 247
spec 233 150 243
subst 210 212 129 248 249
refl 206
law 251
subst 209 205 129 250 252
+ 159 196
+ 164 223
= 254 255
spec 241 122 242
spec 256 151 257
subst 204 206 130 253 258
refl 200
law 260
subst 203 199 130 259 261
spec 256 152 257
subst 198 200 131 262 263
refl 193
law 265
subst 197 192 131 264 266
spec 256 153 257
subst 191 193 132 267 268
refl 187
law 270
subst 190 186 132 269 271
+ 160 1
+ 157 223
= 273 274
* 78 234
* 17 276
+ 277 5
+ 278 1
+ 277 8
= 279 280
all 281
spec 23 120 106
spec 282 126 283
spec 275 154 284
subst 185 187 133 272 285
refl 181
law 287
subst 184 180 133 286 288
+ 161 1
+ 157 273
= 290 291
spec 282 147 283
spec 292 154 293
subst 179 181 134 289 294
refl 174
law 296
subst 178 173 134 295 297
+ 162 1
+ 157 290
= 299 300
spec 282 148 283
spec 301 154 302
subst 172 174 135 298 303
+ 149 103
+ 162 143
= 306 299
= 143 1
+ 39 39
+ 39 309
+ 122 124
* 310 311
+ 164 165
* 310 313
= 314 1
+ 122 150
+ 122 316
+ 311 317
+ 164 166
+ 164 319
+ 313 320
= 321 1
+ 124 317
+ 122 323
+ 165 320
+ 164 325
= 326 196
= 325 1
+ 124 316
+ 122 329
+ 165 319
+ 164 331
= 332 196
+ 165 196
+ 164 215
= 334 335
* 74 158
+ 337 8
+ 337 1
+ 5 339
= 338 340
all 341
spec 34 124 106
spec 342 122 343
spec 336 150 344
refl 330
law 346
subst 333 329 152 345 347
spec 336 316 344
subst 328 330 153 348 349
refl 324
law 351
subst 327 323 153 350 352
+ 313 1
= 354 335
* 73 107
* 17 356
+ 357 5
+ 358 1
+ 357 8
= 359 360
all 361
spec 23 122 106
spec 362 124 363
spec 355 317 364
subst 322 324 154 353 365
* 39 311
* 309 311
+ 367 368
* 39 313
* 309 313
+ 370 371
= 372 1
+ 311 368
+ 313 371
= 375 354
= 371 1
+ 311 311
+ 313 313
= 379 1
+ 124 311
+ 122 381
+ 165 313
+ 164 383
= 384 196
spec 336 124 344
refl 382
law 387
subst 385 381 316 386 388
spec 355 311 364
subst 380 382 317 389 390
+ 367 367
+ 370 370
= 393 1
+ 311 367
+ 313 370
= 396 354
= 370 1
* 39 122
* 39 124
+ 399 400
* 39 164
* 39 165
+ 402 403
= 404 1
+ 122 400
+ 164 403
= 407 196
spec 41 124 106
refl 406
law 410
subst 408 400 124 409 411
+ 1 403
= 404 413
spec 41 122 106
refl 401
law 416
subst 414 399 122 415 417
subst 405 406 311 412 418
* 39 196
+ 402 40
= 420 421
* 39 8
* 39 5
+ 424 40
= 423 425
all 426
spec 59 39 106
spec 427 122 428
spec 422 124 429
subst 398 401 311 419 430
refl 395
law 432
subst 397 367 311 431 433
+ 1 370
= 393 435
refl 392
law 437
subst 436 367 311 431 438
subst 394 395 378 434 439
* 309 1
+ 40 40
= 441 442
+ 39 5
* 444 1
+ 40 44
= 445 446
all 447
spec 65 39 106
spec 448 39 449
spec 443 311 450
subst 377 392 378 440 451
subst 377 378 317 391 452
refl 374
law 454
subst 376 368 317 453 455
+ 1 371
= 372 457
refl 369
law 459
subst 458 367 311 431 460
subst 373 374 318 456 461
* 310 1
+ 40 441
= 463 464
spec 448 309 449
spec 465 311 466
subst 315 369 318 462 467
subst 315 318 154 366 468
* 310 102
* 310 142
= 471 463
= 142 1
* 1 74
* 5 17
+ 474 475
* 78 476
* 5 78
* 17 74
+ 478 479
* 73 480
= 481 1
* 78 474
* 78 475
+ 483 484
* 73 478
* 73 479
+ 486 487
= 488 1
+ 122 484
+ 164 487
= 491 196
= 487 1
* 5 79
* 17 75
= 495 55
* 73 1
* 1 73
= 497 498
spec 51 78 106
spec 499 17 500
refl 494
law 502
subst 496 79 123 501 503
* 478 17
* 119 1
* 17 497
= 506 507
* 91 1
* 74 44
= 509 510
all 511
spec 71 5 106
spec 512 78 513
spec 508 17 514
* 139 17
* 83 74
= 517 474
spec 499 5 500
refl 516
law 520
subst 518 139 478 519 521
= 1 517
* 83 1
* 73 55
= 524 525
* 107 5
* 527 1
* 107 44
= 528 529
all 530
spec 71 78 106
spec 531 5 532
spec 526 17 533
subst 523 516 484 534 521
subst 493 516 505 522 535
subst 493 505 494 515 536
subst 493 494 124 504 537
refl 490
law 539
subst 492 484 124 538 540
+ 1 487
= 488 542
= 486 1
* 1 84
* 5 113
= 546 44
spec 499 74 500
refl 545
law 549
subst 547 84 121 548 550
* 1 78
* 552 74
* 5 73
* 554 1
* 5 497
= 555 556
spec 71 1 106
spec 70 78 558
spec 557 74 559
* 78 1
* 561 74
* 73 5
* 563 78
= 564 552
spec 499 1 500
refl 562
law 567
subst 565 561 552 566 568
= 1 564
* 563 1
* 73 44
= 571 572
spec 531 1 532
spec 573 74 574
subst 570 562 483 575 568
subst 544 562 553 569 576
subst 544 553 545 560 577
subst 544 545 122 551 578
refl 485
law 580
subst 543 483 122 579 581
subst 489 490 311 541 582
+ 478 1
* 73 584
+ 486 497
= 585 586
* 107 8
* 107 1
+ 527 589
= 588 590
all 591
spec 59 78 106
spec 592 474 593
spec 587 475 594
subst 482 485 311 583 595
= 142 497
= 141 1
+ 474 54
+ 478 140
= 600 584
= 88 474
spec 51 17 106
spec 602 5 603
refl 599
law 605
subst 601 54 475 604 606
+ 1 140
= 141 608
= 561 552
spec 51 74 106
spec 610 1 611
refl 89
law 613
subst 609 88 474 612 614
subst 598 599 476 607 615
refl 102
law 617
subst 597 89 476 616 618
subst 473 477 311 596 619
refl 470
law 621
subst 472 102 311 620 622
* 1 142
= 143 624
= 77 1
+ 309 39
+ 309 1
+ 39 1
+ 39 629
= 628 630
+ 444 1
+ 39 8
= 632 633
all 634
spec 23 39 106
spec 635 39 636
spec 631 39 637
s 309
= 1 627
= 627 1
+ 309 0
s 642
s 1
= 643 644
add0 309
law 646
refl 643
law 648
subst 645 642 309 647 649
addS 309 0
law 651
subst 641 643 639 650 652
refl 627
law 654
subst 640 627 639 653 655
= 77 644
= 1 309
= 309 1
+ 39 0
s 660
= 661 644
add0 39
law 663
refl 661
law 665
subst 662 660 39 664 666
addS 39 0
law 668
subst 659 661 76 667 669
refl 309
law 671
subst 658 309 76 670 672
refl 77
law 674
subst 657 76 309 673 675
subst 626 639 627 656 676
subst 626 627 310 638 677
refl 103
law 679
subst 625 77 310 678 680
subst 308 470 312 623 681
subst 308 312 154 469 682
refl 305
law 684
subst 307 103 154 683 685
+ 1 143
= 144 687
= 138 1
* 1 17
* 5 74
+ 690 691
+ 690 692
+ 690 693
* 73 694
+ 691 123
+ 691 696
+ 691 697
* 107 698
= 699 1
* 73 690
* 73 693
+ 701 702
* 107 691
* 107 697
+ 704 705
= 706 1
+ 120 702
+ 157 705
= 709 177
= 705 1
* 73 692
+ 701 712
* 107 696
+ 704 714
= 715 1
+ 120 712
+ 157 714
= 718 177
= 714 1
* 73 691
+ 701 721
* 107 123
+ 704 723
= 724 1
+ 120 721
+ 157 723
= 727 177
= 723 1
* 5 75
* 17 108
= 731 55
* 1 107
= 589 733
spec 51 73 106
spec 734 74 735
refl 730
law 737
subst 732 75 125 736 738
* 554 74
* 17 107
* 741 1
* 17 589
= 742 743
spec 512 73 513
spec 744 74 745
* 563 74
* 107 17
* 748 78
= 749 552
spec 734 5 735
refl 747
law 752
subst 750 563 554 751 753
= 1 749
* 748 1
* 107 55
= 756 757
* 234 5
* 759 1
* 234 44
= 760 761
all 762
spec 71 73 106
spec 763 5 764
spec 758 74 765
subst 755 747 721 766 753
subst 729 747 740 754 767
subst 729 740 730 746 768
subst 729 730 126 739 769
refl 726
law 771
subst 728 721 126 770 772
+ 1 723
= 724 774
= 704 1
* 1 83
* 5 112
= 778 44
spec 734 17 735
refl 777
law 781
subst 779 83 119 780 782
* 498 17
* 5 107
* 785 1
* 5 589
= 786 787
spec 70 73 558
spec 788 17 789
* 497 17
* 527 74
= 792 474
spec 734 1 735
refl 791
law 795
subst 793 497 498 794 796
= 1 792
spec 763 1 764
spec 530 17 799
subst 798 791 701 800 796
subst 776 791 784 797 801
subst 776 784 777 790 802
subst 776 777 120 783 803
refl 722
law 805
subst 775 701 120 804 806
subst 725 726 147 773 807
+ 691 1
* 107 809
+ 704 589
= 810 811
* 234 8
* 234 1
+ 759 814
= 813 815
all 816
spec 59 73 106
spec 817 690 818
spec 812 691 819
subst 720 722 147 808 820
refl 717
law 822
subst 719 712 147 821 823
+ 1 714
= 715 825
refl 713
law 827
subst 826 701 120 804 828
subst 716 717 148 824 829
spec 812 692 819
subst 711 713 148 830 831
refl 708
law 833
subst 710 702 148 832 834
+ 1 705
= 706 836
refl 703
law 838
subst 837 701 120 804 839
subst 707 708 149 835 840
spec 812 693 819
subst 700 703 149 841 842
= 138 589
= 137 1
+ 690 690
+ 690 846
+ 691 847
+ 691 691
+ 691 849
+ 123 850
= 851 1
+ 691 846
+ 690 853
+ 123 849
+ 691 855
= 856 809
= 855 1
+ 691 690
+ 690 859
+ 123 691
+ 691 861
= 862 809
+ 123 1
+ 1 123
= 864 865
spec 15 691 106
spec 866 690 867
refl 860
law 869
subst 863 859 692 868 870
+ 123 809
+ 691 864
= 872 873
+ 125 8
+ 125 1
+ 5 876
= 875 877
all 878
spec 34 691 106
spec 879 690 880
spec 874 690 881
subst 858 860 693 871 882
refl 854
law 884
subst 857 853 693 883 885
spec 874 846 881
subst 852 854 694 886 887
+ 691 92
+ 123 136
= 890 864
= 136 1
* 310 690
* 310 691
= 894 1
* 39 690
* 309 690
+ 896 897
* 39 691
* 309 691
+ 899 900
= 901 1
+ 690 897
+ 691 900
= 904 809
= 900 1
+ 896 896
+ 899 899
= 908 1
+ 690 896
+ 691 899
= 911 809
spec 41 690 106
refl 910
law 914
subst 912 896 690 913 915
+ 1 899
= 908 917
refl 907
law 919
subst 918 896 690 913 920
subst 909 910 846 916 921
spec 443 690 450
subst 906 907 846 922 923
refl 903
law 925
subst 905 897 846 924 926
+ 1 900
= 901 928
refl 898
law 930
subst 929 896 690 913 931
subst 902 903 847 927 932
spec 465 690 466
subst 895 898 847 933 934
* 310 55
* 310 91
= 937 463
spec 602 1 603
refl 936
law 940
subst 938 55 690 939 941
* 1 91
= 136 943
refl 92
law 945
subst 944 77 310 678 946
subst 892 936 893 942 947
subst 892 893 847 935 948
refl 889
law 950
subst 891 92 847 949 951
+ 1 136
= 137 953
spec 610 5 611
refl 93
law 956
subst 954 91 691 955 957
subst 845 889 848 952 958
subst 845 848 694 888 959
refl 101
law 961
subst 844 93 694 960 962
subst 689 695 149 843 963
refl 104
law 965
subst 688 101 149 964 966
subst 146 305 155 686 967
subst 146 155 135 304 968
subst 145 104 135 969 966
+ 122 122
+ 122 971
+ 120 972
+ 120 973
+ 120 974
+ 129 975
+ 165 159
+ 165 977
+ 165 978
+ 164 164
+ 164 980
+ 157 981
+ 157 982
+ 157 983
+ 979 984
= 985 1
+ 122 128
+ 122 987
+ 122 988
+ 120 989
+ 120 990
+ 120 991
+ 124 992
+ 164 978
+ 164 994
+ 164 995
+ 157 996
+ 157 997
+ 157 998
+ 165 999
= 1000 1
+ 124 991
+ 120 1002
+ 165 998
+ 157 1004
= 1005 177
= 1004 1
+ 124 990
+ 120 1008
+ 165 997
+ 157 1010
= 1011 177
= 1010 1
+ 124 989
+ 120 1014
+ 165 996
+ 157 1016
= 1017 177
= 1016 1
+ 124 988
+ 122 1020
+ 165 995
+ 164 1022
= 1023 196
= 1022 1
+ 124 987
+ 122 1026
+ 165 994
+ 164 1028
= 1029 196
spec 336 128 344
refl 1027
law 1032
subst 1030 1026 130 1031 1033
spec 336 987 344
subst 1025 1027 131 1034 1035
refl 1021
law 1037
subst 1024 1020 131 1036 1038
spec 336 988 344
subst 1019 1021 132 1039 1040
refl 1015
law 1042
subst 1018 1014 132 1041 1043
+ 165 177
+ 157 215
= 1045 1046
spec 342 120 343
spec 1047 989 1048
subst 1013 1015 133 1044 1049
refl 1009
law 1051
subst 1012 1008 133 1050 1052
spec 1047 990 1048
subst 1007 1009 134 1053 1054
refl 1003
law 1056
subst 1006 1002 134 1055 1057
spec 1047 991 1048
subst 1001 1003 135 1058 1059
+ 128 975
+ 124 1061
+ 978 984
+ 165 1063
= 1064 215
= 1063 1
+ 122 127
+ 122 1067
+ 122 1068
+ 120 1069
+ 120 1070
+ 120 1071
+ 124 1072
+ 164 977
+ 164 1074
+ 164 1075
+ 157 1076
+ 157 1077
+ 157 1078
+ 165 1079
= 1080 1
+ 124 1071
+ 120 1082
+ 165 1078
+ 157 1084
= 1085 177
= 1084 1
+ 124 1070
+ 120 1088
+ 165 1077
+ 157 1090
= 1091 177
= 1090 1
+ 124 1069
+ 120 1094
+ 165 1076
+ 157 1096
= 1097 177
= 1096 1
+ 124 1068
+ 122 1100
+ 165 1075
+ 164 1102
= 1103 196
= 1102 1
+ 124 1067
+ 122 1106
+ 165 1074
+ 164 1108
= 1109 196
spec 336 127 344
refl 1107
law 1112
subst 1110 1106 987 1111 1113
spec 336 1067 344
subst 1105 1107 988 1114 1115
refl 1101
law 1117
subst 1104 1100 988 1116 1118
spec 336 1068 344
subst 1099 1101 989 1119 1120
refl 1095
law 1122
subst 1098 1094 989 1121 1123
spec 1047 1069 1048
subst 1093 1095 990 1124 1125
refl 1089
law 1127
subst 1092 1088 990 1126 1128
spec 1047 1070 1048
subst 1087 1089 991 1129 1130
refl 1083
law 1132
subst 1086 1082 991 1131 1133
spec 1047 1071 1048
subst 1081 1083 992 1134 1135
+ 127 975
+ 124 1137
+ 977 984
+ 165 1139
= 1140 215
= 1139 1
+ 122 126
+ 122 1143
+ 122 1144
+ 120 1145
+ 120 1146
+ 120 1147
+ 124 1148
+ 164 159
+ 164 1150
+ 164 1151
+ 157 1152
+ 157 1153
+ 157 1154
+ 165 1155
= 1156 1
+ 124 1147
+ 120 1158
+ 165 1154
+ 157 1160
= 1161 177
= 1160 1
+ 124 1146
+ 120 1164
+ 165 1153
+ 157 1166
= 1167 177
= 1166 1
+ 124 1145
+ 120 1170
+ 165 1152
+ 157 1172
= 1173 177
= 1172 1
+ 124 1144
+ 122 1176
+ 165 1151
+ 164 1178
= 1179 196
= 1178 1
+ 124 1143
+ 122 1182
+ 165 1150
+ 164 1184
= 1185 196
spec 336 126 344
refl 1183
law 1188
subst 1186 1182 1067 1187 1189
spec 336 1143 344
subst 1181 1183 1068 1190 1191
refl 1177
law 1193
subst 1180 1176 1068 1192 1194
spec 336 1144 344
subst 1175 1177 1069 1195 1196
refl 1171
law 1198
subst 1174 1170 1069 1197 1199
spec 1047 1145 1048
subst 1169 1171 1070 1200 1201
refl 1165
law 1203
subst 1168 1164 1070 1202 1204
spec 1047 1146 1048
subst 1163 1165 1071 1205 1206
refl 1159
law 1208
subst 1162 1158 1071 1207 1209
spec 1047 1147 1048
subst 1157 1159 1072 1210 1211
+ 126 975
+ 124 1213
+ 159 984
+ 165 1215
= 1216 215
= 1215 1
+ 126 974
+ 120 1219
+ 159 983
+ 157 1221
= 1222 177
= 1221 1
+ 126 973
+ 120 1225
+ 159 982
+ 157 1227
= 1228 177
= 1227 1
+ 126 972
+ 120 1231
+ 159 981
+ 157 1233
= 1234 177
= 1233 1
+ 126 971
+ 122 1237
+ 159 980
+ 164 1239
= 1240 196
= 1239 1
+ 126 122
+ 122 1243
+ 159 164
+ 164 1245
= 1246 196
spec 225 122 226
refl 1244
law 1249
subst 1247 1243 1143 1248 1250
spec 256 122 257
subst 1242 1244 1144 1251 1252
refl 1238
law 1254
subst 1241 1237 1144 1253 1255
spec 256 971 257
subst 1236 1238 1145 1256 1257
refl 1232
law 1259
subst 1235 1231 1145 1258 1260
+ 159 177
= 1262 274
spec 241 120 242
spec 1263 972 1264
subst 1230 1232 1146 1261 1265
refl 1226
law 1267
subst 1229 1225 1146 1266 1268
spec 1263 973 1264
subst 1224 1226 1147 1269 1270
refl 1220
law 1272
subst 1223 1219 1147 1271 1273
spec 1263 974 1264
subst 1218 1220 1148 1274 1275
refl 1214
law 1277
subst 1217 1213 1148 1276 1278
+ 977 1
= 1280 232
+ 337 5
+ 1282 1
= 1283 338
all 1284
spec 23 124 106
spec 1285 126 1286
spec 1281 975 1287
subst 1142 1214 1149 1279 1288
subst 1142 1149 1072 1212 1289
refl 1138
law 1291
subst 1141 1137 1072 1290 1292
+ 978 1
+ 165 1280
= 1294 1295
spec 1285 127 1286
spec 1296 975 1297
subst 1066 1138 1073 1293 1298
subst 1066 1073 992 1136 1299
refl 1062
law 1301
subst 1065 1061 992 1300 1302
+ 979 1
+ 165 1294
= 1304 1305
spec 1285 128 1286
spec 1306 975 1307
subst 986 1062 993 1303 1308
subst 986 993 135 1060 1309
+ 129 99
+ 979 116
= 1312 1304
= 116 1
+ 120 122
* 310 1315
+ 157 164
* 310 1317
= 1318 1
+ 120 971
+ 120 1320
+ 1315 1321
+ 157 980
+ 157 1323
+ 1317 1324
= 1325 1
+ 122 1321
+ 120 1327
+ 164 1324
+ 157 1329
= 1330 177
= 1329 1
+ 122 1320
+ 120 1333
+ 164 1323
+ 157 1335
= 1336 177
+ 164 177
+ 157 196
= 1338 1339
+ 357 1
+ 5 1341
= 360 1342
all 1343
spec 34 122 106
spec 1344 120 1345
spec 1340 971 1346
refl 1334
law 1348
subst 1337 1333 973 1347 1349
spec 1340 1320 1346
subst 1332 1334 974 1350 1351
refl 1328
law 1353
subst 1331 1327 974 1352 1354
+ 1317 1
= 1356 1339
spec 282 122 283
spec 1357 1321 1358
subst 1326 1328 975 1355 1359
* 39 1315
* 309 1315
+ 1361 1362
* 39 1317
* 309 1317
+ 1364 1365
= 1366 1
+ 1315 1362
+ 1317 1365
= 1369 1356
= 1365 1
+ 1315 1315
+ 1317 1317
= 1373 1
+ 122 1315
+ 120 1375
+ 164 1317
+ 157 1377
= 1378 177
spec 1340 122 1346
refl 1376
law 1381
subst 1379 1375 1320 1380 1382
spec 1357 1315 1358
subst 1374 1376 1321 1383 1384
+ 1361 1361
+ 1364 1364
= 1387 1
+ 1315 1361
+ 1317 1364
= 1390 1356
= 1364 1
* 39 120
+ 1393 399
* 39 157
+ 1395 402
= 1396 1
+ 120 399
+ 157 402
= 1399 177
refl 1398
law 1401
subst 1400 399 122 415 1402
+ 1 402
= 1396 1404
spec 41 120 106
refl 1394
law 1407
subst 1405 1393 120 1406 1408
subst 1397 1398 1315 1403 1409
* 39 177
+ 1395 40
= 1411 1412
spec 427 120 428
spec 1413 122 1414
subst 1392 1394 1315 1410 1415
refl 1389
law 1417
subst 1391 1361 1315 1416 1418
+ 1 1364
= 1387 1420
refl 1386
law 1422
subst 1421 1361 1315 1416 1423
subst 1388 1389 1372 1419 1424
spec 443 1315 450
subst 1371 1386 1372 1425 1426
subst 1371 1372 1321 1385 1427
refl 1368
law 1429
subst 1370 1362 1321 1428 1430
+ 1 1365
= 1366 1432
refl 1363
law 1434
subst 1433 1361 1315 1416 1435
subst 1367 1368 1322 1431 1436
spec 465 1315 466
subst 1319 1363 1322 1437 1438
subst 1319 1322 975 1360 1439
* 310 98
* 310 115
= 1442 463
= 115 1
+ 119 121
* 1445 1
+ 156 163
* 1447 5
= 1448 1
* 121 1
+ 506 1450
* 156 5
* 163 5
+ 1452 1453
= 1454 1
+ 120 1450
+ 157 1453
= 1457 177
= 1453 1
* 74 552
* 78 554
= 1461 1
* 474 78
* 478 1
* 5 561
= 1464 1465
spec 70 74 558
spec 1466 78 1467
* 88 78
* 139 73
= 1470 498
refl 1469
law 1472
subst 1471 88 474 612 1473
= 1 1470
* 139 1
* 78 44
= 1476 1477
all 573
spec 71 74 106
spec 1479 1 1480
spec 1478 78 1481
subst 1475 1469 1460 1482 1473
subst 1462 1469 1463 1474 1483
subst 1462 1463 122 1468 1484
* 74 561
* 78 563
= 1487 561
refl 1486
law 1489
subst 1488 561 552 566 1490
* 163 1
* 78 497
= 1492 1493
spec 1479 78 1480
spec 1494 1 1495
subst 1459 1486 1460 1491 1496
subst 1459 1460 122 1485 1497
refl 1456
law 1499
subst 1458 1450 122 1498 1500
+ 1 1453
= 1454 1502
= 1452 1
* 17 498
* 74 785
= 1506 1
* 690 73
* 691 1
* 5 88
= 1509 1510
spec 70 17 558
spec 1511 73 1512
* 55 73
* 91 107
= 1515 733
refl 1514
law 1517
subst 1516 55 690 939 1518
= 1 1515
all 1478
spec 71 17 106
spec 1521 1 1522
spec 511 73 1523
subst 1520 1514 1505 1524 1518
subst 1507 1514 1508 1519 1525
subst 1507 1508 120 1513 1526
* 74 527
= 1528 88
refl 507
law 1530
subst 1529 497 498 794 1531
* 156 1
* 74 589
= 1533 1534
spec 1521 73 1522
spec 1535 1 1536
subst 1504 507 1505 1532 1537
subst 1504 1505 120 1527 1538
refl 1451
law 1540
subst 1503 506 120 1539 1541
subst 1455 1456 1315 1501 1542
* 1447 1
+ 1533 1492
= 1544 1545
+ 276 5
* 1547 1
* 276 1
+ 1549 44
= 1548 1550
all 1551
spec 65 119 106
spec 1552 121 1553
spec 1546 1 1554
subst 1449 1451 1315 1543 1555
= 115 49
= 114 1
+ 119 84
+ 156 113
+ 156 1
= 1560 1561
refl 1559
law 1563
subst 1562 84 121 548 1564
+ 1 113
= 114 1566
refl 85
law 1568
subst 1567 83 119 780 1569
subst 1558 1559 1445 1565 1570
refl 98
law 1572
subst 1557 85 1445 1571 1573
subst 1444 1446 1315 1556 1574
refl 1441
law 1576
subst 1443 98 1315 1575 1577
* 1 115
= 116 1579
refl 99
law 1581
subst 1580 77 310 678 1582
subst 1314 1441 1316 1578 1583
subst 1314 1316 975 1440 1584
refl 1311
law 1586
subst 1313 99 975 1585 1587
+ 1 116
= 117 1589
= 111 1
+ 123 125
+ 123 1592
+ 123 1593
* 1594 5
+ 125 158
+ 125 1596
+ 125 1597
* 1598 17
= 1599 1
* 123 5
* 1593 5
+ 1601 1602
* 125 17
* 1597 17
+ 1604 1605
= 1606 1
+ 124 1602
+ 165 1605
= 1609 215
= 1605 1
* 1592 5
+ 1601 1612
* 1596 17
+ 1604 1614
= 1615 1
+ 124 1612
+ 165 1614
= 1618 215
= 1614 1
* 125 5
+ 1601 1621
* 158 17
+ 1604 1623
= 1624 1
+ 124 1621
+ 165 1623
= 1627 215
= 1623 1
* 74 554
* 78 741
= 1631 1
* 691 73
* 123 1
* 17 561
= 1634 1635
spec 512 74 513
spec 1636 73 1637
* 91 73
* 79 107
= 1640 733
refl 1639
law 1642
subst 1641 91 691 955 1643
= 1 1640
* 79 1
* 78 55
= 1646 1647
spec 1479 5 1480
spec 1648 73 1649
subst 1645 1639 1630 1650 1643
subst 1632 1639 1633 1644 1651
subst 1632 1633 126 1638 1652
* 74 563
* 78 748
= 1655 561
refl 1654
law 1657
subst 1656 563 554 751 1658
* 158 1
* 78 589
= 1660 1661
spec 1479 73 1480
spec 1662 5 1663
subst 1629 1654 1630 1659 1664
subst 1629 1630 126 1653 1665
refl 1626
law 1667
subst 1628 1621 126 1666 1668
+ 1 1623
= 1624 1670
= 1604 1
* 17 478
* 74 119
= 1674 1
* 475 78
* 479 1
* 17 88
= 1677 1678
spec 512 17 513
spec 1679 78 1680
* 54 78
* 140 73
= 1683 498
refl 1682
law 1685
subst 1684 54 475 604 1686
= 1 1683
* 140 1
* 74 55
= 1689 1690
spec 1521 5 1522
spec 1691 78 1692
subst 1688 1682 1673 1693 1686
subst 1675 1682 1676 1687 1694
subst 1675 1676 124 1681 1695
* 17 139
* 74 83
= 1698 88
refl 1697
law 1700
subst 1699 139 478 519 1701
* 125 1
* 74 497
= 1703 1704
spec 1521 78 1522
spec 1705 5 1706
subst 1672 1697 1673 1702 1707
subst 1672 1673 124 1696 1708
refl 1622
law 1710
subst 1671 1601 124 1709 1711
subst 1625 1626 127 1669 1712
* 1596 1
+ 1703 1660
= 1714 1715
+ 158 5
* 1717 1
+ 1660 44
= 1718 1719
all 1720
spec 65 123 106
spec 1721 125 1722
spec 1716 5 1723
subst 1620 1622 127 1713 1724
refl 1617
law 1726
subst 1619 1612 127 1725 1727
+ 1 1614
= 1615 1729
refl 1613
law 1731
subst 1730 1601 124 1709 1732
subst 1616 1617 128 1728 1733
* 1597 1
+ 1703 1714
= 1735 1736
spec 1721 1592 1722
spec 1737 5 1738
subst 1611 1613 128 1734 1739
refl 1608
law 1741
subst 1610 1602 128 1740 1742
+ 1 1605
= 1606 1744
refl 1603
law 1746
subst 1745 1601 124 1709 1747
subst 1607 1608 129 1743 1748
* 1598 1
+ 1703 1735
= 1750 1751
spec 1721 1593 1722
spec 1752 5 1753
subst 1600 1603 129 1749 1754
= 111 690
= 110 1
+ 123 123
+ 123 1758
+ 125 1759
+ 125 125
+ 125 1761
+ 158 1762
= 1763 1
+ 125 1758
+ 123 1765
+ 158 1761
+ 125 1767
= 1768 876
= 1767 1
+ 125 123
+ 123 1771
+ 158 125
+ 125 1773
= 1774 876
+ 158 1
+ 1 158
= 1776 1777
spec 15 125 106
spec 1778 123 1779
refl 1772
law 1781
subst 1775 1771 1592 1780 1782
+ 158 876
+ 125 1776
= 1784 1785
+ 235 8
+ 235 1
+ 5 1788
= 1787 1789
all 1790
spec 34 125 106
spec 1791 123 1792
spec 1786 123 1793
subst 1770 1772 1593 1783 1794
refl 1766
law 1796
subst 1769 1765 1593 1795 1797
spec 1786 1758 1793
subst 1764 1766 1594 1798 1799
+ 125 80
+ 158 109
= 1802 1776
= 109 1
* 310 123
* 310 125
= 1806 1
* 39 123
* 309 123
+ 1808 1809
* 39 125
* 309 125
+ 1811 1812
= 1813 1
+ 123 1809
+ 125 1812
= 1816 876
= 1812 1
+ 1808 1808
+ 1811 1811
= 1820 1
+ 123 1808
+ 125 1811
= 1823 876
spec 41 123 106
refl 1822
law 1826
subst 1824 1808 123 1825 1827
+ 1 1811
= 1820 1829
refl 1819
law 1831
subst 1830 1808 123 1825 1832
subst 1821 1822 1758 1828 1833
spec 443 123 450
subst 1818 1819 1758 1834 1835
refl 1815
law 1837
subst 1817 1809 1758 1836 1838
+ 1 1812
= 1813 1840
refl 1810
law 1842
subst 1841 1808 123 1825 1843
subst 1814 1815 1759 1839 1844
spec 465 123 466
subst 1807 1810 1759 1845 1846
* 310 79
* 310 75
= 1849 463
refl 1848
law 1851
subst 1850 79 123 501 1852
* 1 75
= 109 1854
refl 80
law 1856
subst 1855 77 310 678 1857
subst 1804 1848 1805 1853 1858
subst 1804 1805 1759 1847 1859
refl 1801
law 1861
subst 1803 80 1759 1860 1862
+ 1 109
= 110 1864
refl 81
law 1866
subst 1865 75 125 736 1867
subst 1757 1801 1760 1863 1868
subst 1757 1760 1594 1800 1869
refl 97
law 1871
subst 1756 81 1594 1870 1872
subst 1591 1595 129 1755 1873
refl 100
law 1875
subst 1590 97 129 1874 1876
subst 118 1311 976 1588 1877
subst 118 976 135 1310 1878
subst 118 135 104 970 1879
mp 105 106 1880
* 110 5
* 114 17
+ 1882 1883
= 1884 1
* 1 123
* 1 125
* 5 119
* 5 121
+ 1888 1889
+ 1887 1890
+ 1886 1891
+ 1886 1892
+ 1886 1893
* 107 141
* 73 137
+ 1895 1896
= 1 1897
= 1897 1
+ 1887 1888
+ 1886 1889
+ 1886 1901
+ 1886 1902
+ 1900 1903
* 5 158
* 17 156
+ 1905 1906
* 17 163
+ 126 1908
+ 126 1909
+ 126 1910
+ 1907 1911
= 1912 1
+ 1886 1890
+ 1886 1914
+ 1886 1915
+ 1887 1916
+ 1906 1908
+ 126 1918
+ 126 1919
+ 126 1920
+ 1905 1921
= 1922 1
+ 1887 1915
+ 1886 1924
+ 1905 1920
+ 126 1926
+ 126 1
= 1927 1928
= 1926 1
+ 1887 1914
+ 1886 1931
+ 1905 1919
+ 126 1933
= 1934 1928
+ 1905 1928
+ 1905 1
+ 126 1937
= 1936 1938
* 17 235
+ 1940 8
+ 1940 1
+ 5 1942
= 1941 1943
all 1944
spec 34 1887 106
spec 1945 1886 1946
spec 1939 1890 1947
refl 1932
law 1949
subst 1935 1931 1892 1948 1950
spec 1939 1914 1947
subst 1930 1932 1893 1951 1952
refl 1925
law 1954
subst 1929 1924 1893 1953 1955
spec 1939 1915 1947
subst 1923 1925 1894 1956 1957
+ 1888 1903
+ 1887 1959
+ 1906 1911
+ 1905 1961
= 1962 1937
= 1961 1
+ 1888 1902
+ 1886 1965
+ 1906 1910
+ 126 1967
= 1968 1928
= 1967 1
+ 1888 1901
+ 1886 1971
+ 1906 1909
+ 126 1973
= 1974 1928
+ 1906 1928
+ 1906 1
+ 126 1977
= 1976 1978
* 74 276
+ 1980 8
+ 1980 1
+ 5 1982
= 1981 1983
all 1984
spec 34 1888 106
spec 1985 1886 1986
spec 1979 1889 1987
refl 1972
law 1989
subst 1975 1971 1914 1988 1990
spec 1979 1901 1987
subst 1970 1972 1915 1991 1992
refl 1966
law 1994
subst 1969 1965 1915 1993 1995
spec 1979 1902 1987
subst 1964 1966 1916 1996 1997
refl 1960
law 1999
subst 1963 1959 1916 1998 2000
+ 1907 1
+ 1905 1977
= 2002 2003
+ 1940 5
+ 2005 1
= 2006 1941
all 2007
spec 23 1887 106
spec 2008 1888 2009
spec 2004 1903 2010
subst 1913 1960 1917 2001 2011
subst 1913 1917 1894 1958 2012
+ 1900 94
+ 1907 1896
= 2015 2002
= 1896 1
* 78 694
* 73 698
= 2019 1
* 78 690
* 78 693
+ 2021 2022
* 73 697
+ 721 2024
= 2025 1
+ 1886 2022
+ 126 2024
= 2028 1928
= 2024 1
* 78 692
+ 2021 2031
* 73 696
+ 721 2033
= 2034 1
+ 1886 2031
+ 126 2033
= 2037 1928
= 2033 1
* 78 691
+ 2021 2040
* 73 123
+ 721 2042
= 2043 1
+ 1886 2040
+ 126 2042
= 2046 1928
= 2042 1
* 5 84
* 17 113
= 2050 55
refl 2049
law 2052
subst 2051 84 121 548 2053
* 478 74
spec 508 74 514
* 139 74
* 83 78
= 2058 552
refl 2057
law 2060
subst 2059 139 478 519 2061
= 1 2058
spec 526 74 533
subst 2063 2057 2040 2064 2061
subst 2048 2057 2055 2062 2065
subst 2048 2055 2049 2056 2066
subst 2048 2049 1889 2054 2067
refl 2045
law 2069
subst 2047 2040 1889 2068 2070
+ 1 2042
= 2043 2072
= 721 1
* 1 79
= 730 44
refl 2075
law 2077
subst 2076 79 123 501 2078
* 552 17
spec 557 17 559
* 561 17
= 747 474
refl 2082
law 2084
subst 2083 561 552 566 2085
= 1 747
spec 573 17 574
subst 2087 2082 2021 2088 2085
subst 2074 2082 2080 2086 2089
subst 2074 2080 2075 2081 2090
subst 2074 2075 1886 2079 2091
refl 2041
law 2093
subst 2073 2021 1886 2092 2094
subst 2044 2045 1901 2071 2095
* 73 809
+ 721 497
= 2097 2098
spec 592 690 593
spec 2099 691 2100
subst 2039 2041 1901 2096 2101
refl 2036
law 2103
subst 2038 2031 1901 2102 2104
+ 1 2033
= 2034 2106
refl 2032
law 2108
subst 2107 2021 1886 2092 2109
subst 2035 2036 1902 2105 2110
spec 2099 692 2100
subst 2030 2032 1902 2111 2112
refl 2027
law 2114
subst 2029 2022 1902 2113 2115
+ 1 2024
= 2025 2117
refl 2023
law 2119
subst 2118 2021 1886 2092 2120
subst 2026 2027 1903 2116 2121
spec 2099 693 2100
subst 2020 2023 1903 2122 2123
= 1896 497
refl 94
law 2126
subst 2125 93 694 960 2127
subst 2017 2018 1903 2124 2128
refl 2014
law 2130
subst 2016 94 1903 2129 2131
+ 1 1896
= 1897 2133
= 1895 1
* 73 476
* 107 480
= 2137 1
* 73 474
* 73 475
+ 2139 2140
* 107 478
* 107 479
+ 2142 2143
= 2144 1
+ 1887 2140
+ 1905 2143
= 2147 1937
= 2143 1
* 5 83
* 17 112
= 2151 55
refl 2150
law 2153
subst 2152 83 119 780 2154
* 554 17
spec 744 17 745
* 563 17
* 748 74
= 2159 474
refl 2158
law 2161
subst 2160 563 554 751 2162
= 1 2159
spec 758 17 765
subst 2164 2158 2140 2165 2162
subst 2149 2158 2156 2163 2166
subst 2149 2156 2150 2157 2167
subst 2149 2150 1888 2155 2168
refl 2146
law 2170
subst 2148 2140 1888 2169 2171
+ 1 2143
= 2144 2173
= 2142 1
* 5 108
= 2176 44
refl 1854
law 2178
subst 2177 75 125 736 2179
* 498 74
spec 788 74 789
* 497 74
* 527 78
= 2184 552
refl 2183
law 2186
subst 2185 497 498 794 2187
= 1 2184
spec 530 74 799
subst 2189 2183 2139 2190 2187
subst 2175 2183 2181 2188 2191
subst 2175 2181 1854 2182 2192
subst 2175 1854 1887 2180 2193
refl 2141
law 2195
subst 2174 2139 1887 2194 2196
subst 2145 2146 1900 2172 2197
* 107 584
+ 2142 589
= 2199 2200
spec 817 474 818
spec 2201 475 2202
subst 2138 2141 1900 2198 2203
= 1895 589
refl 90
law 2206
subst 2205 89 476 616 2207
subst 2135 2136 1900 2204 2208
refl 95
law 2210
subst 2134 90 1900 2209 2211
subst 1899 2014 1904 2132 2212
subst 1899 1904 1894 2013 2213
subst 1898 95 1894 2214 2211
+ 1886 1887
+ 1886 2216
+ 1886 2217
+ 2218 1890
+ 126 1905
+ 126 2220
+ 126 2221
+ 2222 1918
= 2223 1
+ 2217 1890
+ 1886 2225
+ 2221 1918
+ 126 2227
= 2228 1928
= 2227 1
+ 2216 1890
+ 1886 2231
+ 2220 1918
+ 126 2233
= 2234 1928
+ 2220 1
= 2236 1938
+ 159 5
+ 2238 1
+ 159 8
= 2239 2240
all 2241
spec 23 1886 106
spec 2242 1887 2243
spec 2237 1890 2244
refl 2232
law 2246
subst 2235 2231 1892 2245 2247
+ 2221 1
+ 126 2236
= 2249 2250
spec 2242 2216 2243
spec 2251 1890 2252
subst 2230 2232 1893 2248 2253
refl 2226
law 2255
subst 2229 2225 1893 2254 2256
+ 2222 1
+ 126 2249
= 2258 2259
spec 2242 2217 2243
spec 2260 1890 2261
subst 2224 2226 1894 2257 2262
+ 2218 86
+ 2222 1883
= 2265 2258
= 1883 1
* 1445 5
* 1447 17
= 2269 1
* 119 5
* 121 5
+ 2271 2272
* 156 17
* 163 17
+ 2274 2275
= 2276 1
+ 1888 2272
+ 1906 2275
= 2279 1977
= 2275 1
* 74 478
* 78 119
= 2283 1
* 691 78
spec 1636 78 1637
* 91 78
* 79 73
= 2288 498
refl 2287
law 2290
subst 2289 91 691 955 2291
= 1 2288
spec 1648 78 1649
subst 2293 2287 2282 2294 2291
subst 2284 2287 2285 2292 2295
subst 2284 2285 1889 2286 2296
* 74 139
* 78 83
= 2299 561
refl 2298
law 2301
subst 2300 139 478 519 2302
spec 1494 5 1495
subst 2281 2298 2282 2303 2304
subst 2281 2282 1889 2297 2305
refl 2278
law 2307
subst 2280 2272 1889 2306 2308
+ 1 2275
= 2276 2310
= 2274 1
* 17 554
* 74 741
= 2314 1
* 475 73
spec 1679 73 1680
* 54 73
* 140 107
= 2319 733
refl 2318
law 2321
subst 2320 54 475 604 2322
= 1 2319
spec 1691 73 1692
subst 2324 2318 2313 2325 2322
subst 2315 2318 2316 2323 2326
subst 2315 2316 1888 2317 2327
* 17 563
* 74 748
= 2330 88
refl 2329
law 2332
subst 2331 563 554 751 2333
spec 1535 5 1536
subst 2312 2329 2313 2334 2335
subst 2312 2313 1888 2328 2336
refl 2273
law 2338
subst 2311 2271 1888 2337 2339
subst 2277 2278 1890 2309 2340
spec 1546 5 1554
subst 2270 2273 1890 2341 2342
= 1883 690
refl 86
law 2345
subst 2344 85 1445 1571 2346
subst 2267 2268 1890 2343 2347
refl 2264
law 2349
subst 2266 86 1890 2348 2350
+ 1 1883
= 1884 2352
= 1882 1
* 1594 1
* 1598 5
= 2356 1
* 1593 1
+ 1634 2358
* 1597 5
+ 1621 2360
= 2361 1
+ 1886 2358
+ 126 2360
= 2364 1928
= 2360 1
* 1592 1
+ 1634 2367
* 1596 5
+ 1621 2369
= 2370 1
+ 1886 2367
+ 126 2369
= 2373 1928
= 2369 1
+ 1634 1703
* 158 5
+ 1621 2377
= 2378 1
+ 1886 1703
+ 126 2377
= 2381 1928
= 2377 1
* 74 498
* 78 785
= 2385 1
* 474 73
spec 1466 73 1467
* 88 73
* 139 107
= 2390 733
refl 2389
law 2392
subst 2391 88 474 612 2393
= 1 2390
spec 1478 73 1481
subst 2395 2389 2384 2396 2393
subst 2386 2389 2387 2394 2397
subst 2386 2387 1887 2388 2398
* 78 527
= 2400 561
refl 1704
law 2402
subst 2401 497 498 794 2403
spec 1662 1 1663
subst 2383 1704 2384 2404 2405
subst 2383 2384 1887 2399 2406
refl 2380
law 2408
subst 2382 1703 1887 2407 2409
+ 1 2377
= 2378 2411
= 1621 1
* 17 552
= 1630 1
* 690 78
spec 1511 78 1512
* 55 78
= 1639 498
refl 2418
law 2420
subst 2419 55 690 939 2421
= 1 1639
spec 511 78 1523
subst 2423 2418 2414 2424 2421
subst 2415 2418 2416 2422 2425
subst 2415 2416 1886 2417 2426
= 1654 88
refl 1635
law 2429
subst 2428 561 552 566 2430
spec 1705 1 1706
subst 2413 1635 2414 2431 2432
subst 2413 2414 1886 2427 2433
refl 2376
law 2435
subst 2412 1634 1886 2434 2436
subst 2379 2380 2216 2410 2437
spec 1716 1 1723
subst 2375 2376 2216 2438 2439
refl 2372
law 2441
subst 2374 2367 2216 2440 2442
+ 1 2369
= 2370 2444
refl 2368
law 2446
subst 2445 1634 1886 2434 2447
subst 2371 2372 2217 2443 2448
spec 1737 1 1738
subst 2366 2368 2217 2449 2450
refl 2363
law 2452
subst 2365 2358 2217 2451 2453
+ 1 2360
= 2361 2455
refl 2359
law 2457
subst 2456 1634 1886 2434 2458
subst 2362 2363 2218 2454 2459
spec 1752 1 1753
subst 2357 2359 2218 2460 2461
= 1882 49
refl 82
law 2464
subst 2463 81 1594 1870 2465
subst 2354 2355 2218 2462 2466
refl 87
law 2468
subst 2353 82 2218 2467 2469
subst 1885 2264 2219 2351 2470
subst 1885 2219 1894 2263 2471
subst 1885 1894 95 2215 2472
mp 96 1881 2473
intro 2474
gen 2475
gen 2476
gen 2477
gen 2478
gen 2479
gen 2480
intro 2481
* 54 644
* 5 644
* 17 2484
= 2483 2485
imp 69 2486
all 2487
* 44 0
* 1 0
* 5 2490
= 2489 2491
ind 69
* 54 0
= 2494 1
= 0 1
* 5 0
* 17 0
= 2498 55
= 1 2497
mul0 1
law 2501
refl 2490
law 2503
subst 2500 2490 0 2502 2504
refl 2497
law 2506
subst 2499 0 2490 2505 2507
= 1 2498
mul0 5
law 2510
subst 2509 2497 0 2511 2507
subst 2496 2497 2491 2508 2512
mul0 44
law 2514
subst 2495 0 2491 2513 2515
mp 2492 2493 2516
* 140 6
= 2518 1
+ 67 54
* 140 5
+ 2521 140
= 2522 1
+ 68 54
* 74 54
+ 2525 140
= 2526 1
+ 44 5
* 17 2528
+ 54 17
* 74 2530
= 2531 88
* 17 6
= 1 2533
mulS 5 1
law 2535
refl 2484
law 2537
subst 2534 2484 2528 2536 2538
refl 2529
law 2540
subst 2532 2528 2484 2539 2541
= 1 2531
+ 54 1
* 74 2544
+ 2525 88
= 2545 2546
* 78 8
+ 139 561
= 2548 2549
all 2550
spec 59 17 106
spec 2551 44 2552
spec 2547 5 2553
subst 2543 2529 2524 2554 2541
subst 2527 2529 2485 2542 2555
= 2522 608
refl 2520
law 2558
subst 2557 67 68 106 2559
subst 2523 2524 2485 2556 2560
mulS 54 1
law 2562
subst 2519 2520 2485 2561 2563
intro 2564
gen 2565
mp 2488 2517 2566
gen 2567
gen 2568
mp 72 2482 2569
intro 2570
+ 74 17
* 2572 5
= 2573 1
* 1 18
* 5 2572
= 2576 1
+ 690 49
+ 691 475
= 2579 1
+ 55 49
+ 91 475
+ 91 1
= 2582 2583
spec 51 1 106
spec 50 5 2585
refl 2581
law 2587
subst 2584 49 44 2586 2588
+ 1 475
= 2579 2590
spec 50 17 2585
refl 2578
law 2593
subst 2591 690 55 2592 2594
subst 2580 2581 62 2589 2595
+ 74 1
* 5 2597
+ 691 44
= 2598 2599
spec 59 1 106
spec 58 17 2601
spec 2600 5 2602
subst 2577 2578 62 2596 2603
* 2572 1
* 1 2572
= 2605 2606
spec 51 18 106
spec 2607 1 2608
subst 2574 2575 62 2604 2609
gen 2610
gen 2611
gen 2612
mp 66 2571 2613
intro 2614
+ 5 644
* 17 2616
* 17 644
+ 54 2618
= 2617 2619
imp 57 2620
all 2621
+ 1 0
* 5 2623
+ 44 2497
= 2624 2625
ind 57
+ 5 0
* 17 2628
= 2629 1
= 54 1
+ 44 0
+ 54 0
= 2633 2544
refl 2632
law 2635
subst 2634 0 2497 2512 2636
= 1 2633
add0 44
law 2639
subst 2638 2632 44 2640 2636
subst 2631 2632 2625 2637 2641
= 2629 55
add0 1
law 2644
refl 2624
law 2646
subst 2643 2623 1 2645 2647
subst 2630 44 2625 2642 2648
mp 2626 2627 2649
+ 17 6
* 74 2651
= 2652 1
* 17 9
s 18
* 74 2655
= 2656 1
+ 53 17
* 74 18
+ 2659 74
= 2660 1
+ 56 17
+ 140 91
+ 2663 74
= 2664 1
+ 55 17
+ 54 2666
+ 91 74
+ 140 2668
+ 140 1
= 2669 2670
* 74 6
= 1 2672
mulS 17 1
law 2674
refl 2618
law 2676
subst 2673 2618 2666 2675 2677
refl 2667
law 2679
subst 2671 2666 2618 2678 2680
+ 2663 1
+ 140 2583
= 2682 2683
+ 84 5
+ 2685 1
+ 84 8
= 2686 2687
all 2688
spec 23 54 106
spec 2689 55 2690
spec 2684 17 2691
subst 2665 2667 2619 2681 2692
+ 1 74
= 2660 2694
refl 2658
law 2696
subst 2695 53 56 106 2697
subst 2661 2662 2619 2693 2698
mulS 17 8
law 2700
subst 2657 2658 2619 2699 2701
= 2652 88
addS 5 1
law 2704
refl 2617
law 2706
subst 2703 2616 9 2705 2707
subst 2653 2654 2619 2702 2708
intro 2709
gen 2710
mp 2622 2650 2711
gen 2712
gen 2713
mp 60 2615 2714
intro 2715
* 644 5
= 2484 2717
imp 50 2718
all 2719
= 2490 36
ind 50
= 2497 1
* 0 5
= 1 2724
spec 37 1 106
refl 36
law 2727
subst 2725 36 0 2726 2728
subst 2723 0 36 2729 2502
mp 2721 2722 2730
= 2533 1
= 2530 1
+ 49 5
* 6 17
= 1 2735
spec 47 1 106
spec 46 5 2737
refl 2717
law 2739
subst 2736 2717 2734 2738 2740
+ 1 17
= 2530 2742
refl 2528
law 2744
subst 2743 44 49 106 2745
subst 2733 2734 2717 2741 2746
subst 2732 2528 2717 2747 2536
intro 2748
gen 2749
mp 2720 2731 2750
gen 2751
mp 52 2716 2752
intro 2753
* 6 644
+ 2484 644
= 2755 2756
imp 46 2757
all 2758
* 644 0
+ 2490 0
= 2760 2761
ind 46
* 6 0
= 2764 1
+ 2497 0
= 1 2766
add0 2490
law 2768
refl 2761
law 2770
subst 2767 2761 2490 2769 2771
subst 2496 2490 2761 2772 2505
mul0 644
law 2774
subst 2765 0 2761 2773 2775
mp 2762 2763 2776
s 17
* 2778 6
= 2779 1
+ 43 6
* 2778 5
+ 2782 2778
= 2783 1
+ 45 6
+ 54 5
+ 2786 2778
= 2787 1
+ 45 5
s 2789
+ 2786 17
s 2791
= 2792 1
+ 2528 1
s 2794
+ 2530 5
s 2796
= 2797 1
+ 2528 644
+ 2530 6
+ 1 6
= 2800 2801
refl 2799
law 2803
subst 2802 2528 2484 2539 2804
= 1 2800
addS 2528 1
law 2807
subst 2806 2799 2795 2808 2804
subst 2798 2799 2756 2805 2809
= 2792 644
+ 2786 1
+ 2544 5
= 2812 2813
+ 140 5
+ 2815 1
+ 2670 5
= 2816 2817
all 2818
spec 29 44 106
spec 2819 1 2820
spec 2814 5 2821
refl 2790
law 2823
subst 2811 2789 2794 2822 2824
subst 2793 2795 2756 2810 2825
addS 45 5
law 2827
subst 2788 2790 2756 2826 2828
+ 1 2778
= 2783 2830
refl 2781
law 2832
subst 2831 43 45 106 2833
subst 2784 2785 2756 2829 2834
mulS 6 1
law 2836
subst 2780 2781 2756 2835 2837
intro 2838
gen 2839
mp 2759 2777 2840
gen 2841
mp 48 2754 2842
intro 2843
* 39 644
= 2845 644
imp 41 2846
all 2847
* 39 0
= 2849 0
ind 41
mul0 39
law 2852
mp 2850 2851 2853
* 39 6
= 2855 1
+ 40 39
+ 424 39
= 2858 1
+ 40 0
s 2860
+ 424 0
s 2862
= 2863 1
s 40
s 424
= 2866 644
refl 2865
law 2868
subst 2867 40 1 106 2869
= 2863 644
add0 40
law 2872
refl 2861
law 2874
subst 2871 2860 40 2873 2875
subst 2864 2865 644 2870 2876
addS 40 0
law 2878
subst 2859 2861 644 2877 2879
mulS 39 1
law 2881
subst 2856 2857 644 2880 2882
intro 2883
gen 2884
mp 2848 2854 2885
mp 42 2844 2886
intro 2887
* 0 644
= 2889 0
imp 37 2890
all 2891
* 0 0
= 2893 0
ind 37
mul0 0
law 2896
mp 2894 2895 2897
* 0 6
= 2899 1
+ 36 0
+ 2724 0
= 2902 1
add0 36
law 2904
subst 2903 36 0 106 2905
mulS 0 1
law 2907
subst 2900 2901 0 2906 2908
intro 2909
gen 2910
mp 2892 2898 2911
mp 38 2888 2912
intro 2913
+ 74 18
= 2915 1
+ 2572 5
= 2917 1
+ 5 17
+ 2919 1
+ 17 74
+ 2921 1
+ 17 2597
= 2922 2923
+ 74 5
+ 2925 1
+ 74 8
= 2926 2927
all 2928
spec 23 5 106
spec 2929 17 2930
spec 2924 1 2931
= 2917 13
= 2597 2694
spec 15 17 106
spec 2934 5 2935
refl 19
law 2937
subst 2933 18 2919 2936 2938
subst 2918 2920 31 2932 2939
= 1 2917
+ 2572 1
+ 74 25
= 2942 2943
+ 78 5
+ 2945 1
+ 78 8
= 2946 2947
all 2948
spec 23 17 106
spec 2949 5 2950
spec 2944 1 2951
subst 2941 19 20 2952 2938
subst 2916 19 31 2940 2953
gen 2954
gen 2955
gen 2956
mp 35 2914 2957
intro 2958
+ 17 13
+ 2925 17
= 1 2961
spec 2949 1 2950
spec 2928 5 2963
refl 26
law 2965
subst 2962 26 2960 2964 2966
= 2915 2597
= 25 2742
spec 15 5 106
spec 2969 1 2970
refl 20
law 2972
subst 2968 8 13 2971 2973
subst 2916 2960 26 2967 2974
subst 2918 20 26 2975 2952
gen 2976
gen 2977
gen 2978
mp 30 2959 2979
intro 2980
+ 18 644
+ 17 2616
= 2982 2983
imp 21 2984
all 2985
+ 8 0
+ 5 2623
= 2987 2988
ind 21
+ 18 0
= 2991 1
= 18 25
= 1 2628
refl 2623
law 2995
subst 2994 2623 1 2645 2996
refl 8
law 2998
subst 2993 1 2623 2997 2999
add0 8
law 3001
subst 2992 8 2988 3000 3002
mp 2989 2990 3003
+ 2572 6
= 3005 1
s 19
s 2917
= 3008 1
s 20
s 2915
= 3011 1
+ 17 9
+ 74 2655
= 3014 2597
= 1 2651
refl 2616
law 3017
subst 3016 2616 9 2705 3018
refl 3013
law 3020
subst 3015 9 2616 3019 3021
= 1 3014
addS 17 8
law 3024
subst 3023 3013 3010 3025 3021
subst 3012 3013 2983 3022 3026
= 3008 644
refl 3007
law 3029
subst 3028 19 20 106 3030
subst 3009 3010 2983 3027 3031
addS 18 1
law 3033
subst 3006 3007 2983 3032 3034
intro 3035
gen 3036
mp 2986 3004 3037
gen 3038
gen 3039
mp 24 2981 3040
intro 3041
+ 644 5
= 2616 3043
imp 14 3044
all 3045
= 2623 2
ind 14
= 2628 1
+ 0 5
= 1 3050
spec 3 1 106
refl 2
law 3053
subst 3051 2 1 3052 3054
subst 3049 1 2 3055 2645
mp 3047 3048 3056
= 2651 1
= 2655 1
s 13
+ 6 17
= 1 3061
spec 11 1 106
spec 10 5 3063
refl 3043
law 3065
subst 3062 3043 3060 3064 3066
= 2655 644
refl 9
law 3069
subst 3068 8 13 106 3070
subst 3059 3060 3043 3067 3071
subst 3058 9 3043 3072 2705
intro 3073
gen 3074
mp 3046 3057 3075
gen 3076
mp 16 3042 3077
intro 3078
+ 6 644
s 2616
= 3080 3081
imp 10 3082
all 3083
+ 644 0
s 2623
= 3085 3086
ind 10
+ 6 0
= 3089 1
= 6 644
refl 644
law 3092
subst 3091 1 2623 2997 3093
add0 644
law 3095
subst 3090 644 3086 3094 3096
mp 3087 3088 3097
+ 2778 6
= 3099 1
s 7
+ 2778 5
s 3102
= 3103 1
s 9
s 2655
= 3106 644
refl 3105
law 3108
subst 3107 9 2616 3019 3109
= 3103 644
refl 3101
law 3112
subst 3111 7 9 106 3113
subst 3104 3105 3081 3110 3114
addS 6 1
law 3116
subst 3100 3101 3081 3115 3117
intro 3118
gen 3119
mp 3084 3098 3120
gen 3121
mp 12 3079 3122
intro 3123
+ 0 644
= 3125 644
imp 3 3126
all 3127
+ 0 0
= 3129 0
ind 3
add0 0
law 3132
mp 3130 3131 3133
+ 0 6
= 3135 1
s 2
s 3050
= 3138 644
refl 3137
law 3140
subst 3139 2 1 106 3141
addS 0 1
law 3143
subst 3136 3137 644 3142 3144
intro 3145
gen 3146
mp 3128 3134 3147
mp 4 3124 3148"
theorem verified : LLClosedAssocKernel.accept LLClosedAssocKernel.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((((n0 * n2) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (n1 * n3))) * n4) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (((n0 * n3) + (n1 * n2)) * n5))) = ((n0 * ((n2 * n4) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (n3 * n5)))) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (n1 * ((n2 * n5) + (n3 * n4)))))) → ((((((n0 * n2) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (n1 * n3))) * n5) + (((n0 * n3) + (n1 * n2)) * n4)) = ((n0 * ((n2 * n5) + (n3 * n4))) + (n1 * ((n2 * n4) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (n3 * n5)))))) → False)) → False))))))) :=
  LLClosedAssocKernel.export_negative verified LLClosedAssocKernel.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n0 * n2) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (n1 * n3))) * n4) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (((n0 * n3) + (n1 * n2)) * n5))) = ((n0 * ((n2 * n4) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (n3 * n5)))) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (n1 * ((n2 * n5) + (n3 * n4)))))) ∧ (((((n0 * n2) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (n1 * n3))) * n5) + (((n0 * n3) + (n1 * n2)) * n4)) = ((n0 * ((n2 * n5) + (n3 * n4))) + (n1 * ((n2 * n4) + ((Nat.succ (Nat.succ (Nat.succ 0))) * (n3 * n5))))))))))))) :=
  LLClosedAssocKernel.export_correct verified LLClosedAssocKernel.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end LLClosedAssocReplay

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace LLClosedAssocReplay
open LLClosedAssocKernel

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

end LLClosedAssocReplay
