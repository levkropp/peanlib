-- Self-contained FactorSublistKernel certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace FactorSublistKernel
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

end FactorSublistKernel



namespace FactorSublistKernel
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

end FactorSublistKernel



namespace FactorSublistKernel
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

end FactorSublistKernel



namespace FactorSublistKernel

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

end FactorSublistKernel



namespace FactorSublistKernel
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

end FactorSublistKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace FactorSublistKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``FactorSublistKernel.Term.var
  | "z" => some ``FactorSublistKernel.Term.zero
  | "s" => some ``FactorSublistKernel.Term.succ
  | "+" => some ``FactorSublistKernel.Term.add
  | "*" => some ``FactorSublistKernel.Term.mul
  | "bot" => some ``FactorSublistKernel.Form.bot
  | "=" => some ``FactorSublistKernel.Form.eq
  | "in" => some ``FactorSublistKernel.Form.mem
  | "imp" => some ``FactorSublistKernel.Form.imp
  | "all" => some ``FactorSublistKernel.Form.allN
  | "allS" => some ``FactorSublistKernel.Form.allS
  | "refl" => some ``FactorSublistKernel.Law.refl
  | "inj" => some ``FactorSublistKernel.Law.injective
  | "nz" => some ``FactorSublistKernel.Law.nonzero
  | "add0" => some ``FactorSublistKernel.Law.addZero
  | "addS" => some ``FactorSublistKernel.Law.addSucc
  | "mul0" => some ``FactorSublistKernel.Law.mulZero
  | "mulS" => some ``FactorSublistKernel.Law.mulSucc
  | "?" => some ``FactorSublistKernel.Proof.hole
  | "hyp" => some ``FactorSublistKernel.Proof.hyp
  | "law" => some ``FactorSublistKernel.Proof.law
  | "intro" => some ``FactorSublistKernel.Proof.intro
  | "mp" => some ``FactorSublistKernel.Proof.app
  | "dne" => some ``FactorSublistKernel.Proof.dne
  | "gen" => some ``FactorSublistKernel.Proof.genN
  | "genS" => some ``FactorSublistKernel.Proof.genS
  | "spec" => some ``FactorSublistKernel.Proof.specN
  | "specS" => some ``FactorSublistKernel.Proof.specS
  | "subst" => some ``FactorSublistKernel.Proof.subst
  | "ind" => some ``FactorSublistKernel.Proof.ind
  | "comp" => some ``FactorSublistKernel.Proof.comp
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

end FactorSublistKernel.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace FactorSublistKernel.ReplayBlock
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

end FactorSublistKernel.ReplayBlock


namespace FactorSublistReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : FactorSublistKernel.Form :=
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
z
s 82
s 83
+ 84 2
* 83 26
s 86
= 85 87
imp 88 10
all 89
imp 90 10
* 2 87
+ 92 83
= 33 93
imp 94 10
all 95
imp 96 10
imp 97 10
imp 91 98
imp 99 10
* 83 4
s 101
= 85 102
imp 103 10
all 104
imp 105 10
v n5
* 2 102
+ 108 83
= 107 109
imp 110 10
all 111
imp 112 10
imp 113 10
imp 106 114
imp 115 10
* 1 26
s 117
= 25 118
imp 119 10
all 120
imp 121 10
* 2 118
+ 123 14
= 33 124
imp 125 10
all 126
imp 127 10
imp 128 10
imp 122 129
imp 130 10
* 1 4
s 132
= 32 133
imp 134 10
all 135
imp 136 10
* 2 133
+ 138 6
= 107 139
imp 140 10
all 141
imp 142 10
imp 143 10
imp 137 144
imp 145 10
= 3 26
imp 147 10
all 148
imp 149 10
v n9
* 1 151
s 152
= 25 153
imp 154 10
all 155
imp 156 10
v n10
* 2 153
+ 159 14
= 158 160
imp 161 10
all 162
imp 163 10
imp 164 10
imp 157 165
imp 166 10
* 1 33
s 168
= 32 169
imp 170 10
all 171
imp 172 10
* 2 169
+ 174 6
= 40 175
imp 176 10
all 177
imp 178 10
imp 179 10
imp 173 180
imp 181 10
= 6 82
= 14 82
imp 183 184
+ 83 2
= 186 14
imp 187 10
all 188
imp 189 10
= 32 0
imp 191 10
all 192
imp 193 10
* 14 0
+ 195 2
= 196 6
imp 197 10
imp 194 198
imp 199 10
imp 200 10
all 201
imp 202 10
imp 190 203
imp 204 10
imp 185 205
imp 206 10
* 14 2
= 208 6
imp 209 10
all 210
imp 211 10
* 14 4
s 213
+ 214 2
s 107
s 216
v n11
* 217 218
s 219
= 215 220
imp 221 10
all 222
imp 223 10
v n12
* 2 220
+ 226 213
= 225 227
imp 228 10
all 229
imp 230 10
imp 231 10
imp 224 232
imp 233 10
* 217 151
s 235
= 32 236
imp 237 10
all 238
imp 239 10
* 2 236
+ 241 6
= 158 242
imp 243 10
all 244
imp 245 10
imp 246 10
imp 240 247
imp 248 10
imp 249 10
imp 234 250
imp 251 10
imp 252 10
imp 212 253
imp 254 10
imp 255 10
imp 207 256
imp 257 10
imp 258 10
all 259
imp 260 10
imp 261 10
all 262
imp 263 10
imp 182 264
imp 167 265
imp 150 266
all 267
all 268
all 269
= 6 2
imp 270 271
imp 146 272
imp 131 273
imp 116 274
imp 100 275
all 276
all 277
all 278
all 279
all 280
all 281
all 282
* 83 107
s 284
= 85 285
imp 286 10
all 287
imp 288 10
* 2 285
+ 290 83
= 26 291
imp 292 10
all 293
imp 294 10
imp 295 10
imp 289 296
imp 297 10
* 24 107
s 299
= 32 300
imp 301 10
all 302
imp 303 10
* 2 300
+ 305 6
= 26 306
imp 307 10
all 308
imp 309 10
imp 310 10
imp 304 311
imp 312 10
= 3 107
imp 314 10
all 315
imp 316 10
* 1 40
s 318
= 25 319
imp 320 10
all 321
imp 322 10
* 2 319
+ 324 14
= 151 325
imp 326 10
all 327
imp 328 10
imp 329 10
imp 323 330
imp 331 10
= 32 118
imp 333 10
all 334
imp 335 10
+ 123 6
= 33 337
imp 338 10
all 339
imp 340 10
imp 341 10
imp 336 342
imp 343 10
* 6 14
s 345
+ 346 2
s 1
* 348 40
s 349
= 347 350
imp 351 10
all 352
imp 353 10
* 2 350
+ 355 345
= 151 356
imp 357 10
all 358
imp 359 10
imp 360 10
imp 354 361
imp 362 10
imp 344 363
imp 332 364
imp 317 365
all 366
all 367
all 368
= 25 4
imp 370 10
all 371
imp 372 10
* 6 2
= 374 0
imp 375 10
all 376
imp 377 10
imp 313 378
imp 373 379
all 380
all 381
imp 369 382
imp 313 383
imp 298 384
all 385
all 386
all 387
all 388
all 389
all 390
* 84 2
= 392 6
imp 393 10
all 394
imp 395 10
imp 396 10
= 85 6
imp 398 10
all 399
imp 400 10
s 84
= 32 402
imp 403 10
all 404
imp 405 10
= 374 14
imp 407 10
all 408
imp 409 10
imp 410 10
imp 406 411
imp 401 412
all 413
imp 397 414
all 415
= 85 84
imp 417 10
all 418
imp 419 10
= 32 84
imp 421 10
all 422
imp 423 10
imp 424 411
imp 401 425
all 426
imp 427 10
imp 396 428
imp 429 10
imp 430 10
imp 420 431
imp 432 10
imp 396 433
all 434
* 84 14
+ 436 83
= 32 437
imp 438 10
all 439
imp 440 10
imp 378 10
imp 441 442
imp 401 443
all 444
* 84 6
+ 446 83
* 447 2
= 448 14
imp 449 10
all 450
imp 451 10
imp 452 10
= 392 14
imp 454 10
all 455
imp 456 10
imp 457 10
s 437
s 459
= 32 460
imp 461 10
all 462
imp 463 10
imp 464 442
imp 401 465
all 466
imp 458 467
imp 453 468
imp 445 469
all 470
all 471
= 85 14
imp 473 10
all 474
imp 475 10
* 6 6
= 25 477
imp 478 10
all 479
imp 480 10
= 32 14
imp 482 10
all 483
imp 484 10
imp 485 442
imp 401 486
all 487
= 208 14
imp 489 10
all 490
imp 491 10
imp 194 442
imp 401 493
all 494
imp 495 10
imp 492 496
imp 497 10
imp 498 10
imp 476 499
imp 500 10
imp 488 501
imp 481 502
imp 401 503
imp 476 504
all 505
all 506
imp 488 10
imp 410 508
imp 509 10
imp 510 10
imp 401 511
imp 512 10
= 2 83
imp 514 10
= 2 6
imp 515 516
imp 410 517
all 518
imp 519 10
imp 401 520
imp 521 10
imp 513 522
all 523
all 524
= 2 14
imp 515 526
imp 378 527
all 528
imp 529 10
imp 476 530
imp 531 10
* 348 151
s 533
= 347 534
imp 535 10
all 536
imp 537 10
* 2 534
+ 539 345
= 158 540
imp 541 10
all 542
imp 543 10
imp 544 10
imp 538 545
imp 546 10
imp 182 547
imp 167 548
imp 150 549
all 550
all 551
all 552
= 25 107
imp 554 10
all 555
imp 556 10
* 24 26
s 558
= 32 559
imp 560 10
all 561
imp 562 10
* 2 559
+ 564 6
= 33 565
imp 566 10
all 567
imp 568 10
imp 569 10
imp 563 570
imp 571 10
imp 572 522
imp 557 573
all 574
all 575
= 32 4
imp 577 10
all 578
imp 579 10
* 31 107
s 581
= 3 582
imp 583 10
all 584
imp 585 10
* 2 582
+ 587 0
= 26 588
imp 589 10
all 590
imp 591 10
imp 592 10
imp 586 593
imp 594 10
imp 595 10
imp 580 596
imp 597 10
imp 598 10
all 599
imp 600 10
imp 576 601
imp 553 602
imp 212 603
imp 344 604
imp 100 605
imp 532 606
all 607
all 608
all 609
all 610
all 611
all 612
all 613
= 186 0
imp 615 10
all 616
imp 617 10
* 14 6
= 619 208
imp 620 271
imp 618 621
all 622
all 623
all 624
= 208 4
imp 626 10
all 627
imp 628 10
= 374 107
imp 630 10
all 631
imp 632 10
imp 633 10
imp 194 634
imp 401 635
all 636
imp 637 10
imp 629 638
imp 639 10
imp 640 10
imp 476 641
imp 642 10
= 374 4
imp 644 10
all 645
imp 646 10
imp 647 10
imp 485 648
imp 401 649
all 650
imp 651 10
imp 378 652
imp 653 10
imp 654 10
imp 401 655
imp 656 10
= 196 4
imp 658 10
imp 194 659
imp 660 10
imp 661 10
all 662
imp 663 10
imp 190 664
imp 665 10
imp 185 666
imp 667 10
+ 14 2
= 669 6
imp 670 10
all 671
imp 672 10
imp 668 673
imp 657 674
imp 643 675
all 676
all 677
all 678
all 679
+ 5 2
= 681 0
imp 682 10
all 683
imp 684 10
* 5 26
s 686
= 25 687
imp 688 10
all 689
imp 690 10
* 2 687
+ 692 14
= 33 693
imp 694 10
all 695
imp 696 10
imp 697 10
imp 691 698
imp 699 10
+ 348 2
= 701 40
imp 702 10
all 703
imp 704 10
= 32 534
imp 706 10
all 707
imp 708 10
+ 539 6
= 158 710
imp 711 10
all 712
imp 713 10
imp 714 10
imp 709 715
imp 716 10
imp 717 673
imp 167 718
imp 705 719
all 720
all 721
all 722
imp 723 673
imp 344 724
imp 700 725
imp 317 726
imp 685 727
all 728
all 729
all 730
all 731
all 732
all 733
all 734
imp 735 10
imp 680 736
imp 737 10
imp 738 10
imp 625 739
imp 740 10
imp 741 10
imp 614 742
imp 743 10
imp 744 10
imp 525 745
imp 746 10
imp 747 10
imp 507 748
imp 749 10
imp 750 10
imp 472 751
imp 752 10
imp 753 10
imp 435 754
imp 755 10
imp 756 10
imp 416 757
imp 758 10
imp 759 10
imp 391 760
imp 761 10
imp 762 10
imp 283 763
imp 764 10
imp 765 10
imp 81 766
imp 767 10"
noncomputable def certificate : FactorSublistKernel.Proof :=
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
= 695 394
imp 747 89
all 748
imp 749 89
* 142 127
+ 751 17
= 752 394
imp 753 89
imp 750 754
imp 755 89
= 7 394
imp 757 89
all 758
imp 759 89
* 142 5
+ 761 1
= 762 394
imp 763 89
imp 760 764
imp 765 89
= 127 5
= 17 1
imp 768 89
imp 767 769
imp 770 89
imp 766 771
imp 756 772
all 773
all 774
all 775
all 776
all 777
all 778
= 17 0
= 5 0
imp 780 781
= 7 142
imp 783 89
all 784
imp 785 89
+ 378 1
= 787 142
imp 788 89
imp 786 789
imp 790 89
imp 791 89
all 792
imp 793 89
imp 523 794
imp 795 89
imp 782 796
imp 797 89
imp 780 206
+ 163 1
= 800 142
imp 801 89
imp 786 802
imp 803 89
imp 804 89
all 805
imp 806 89
imp 523 807
imp 808 89
imp 799 809
imp 810 89
imp 811 119
imp 798 812
all 813
all 814
all 815
all 816
+ 69 1
= 818 127
imp 819 89
imp 453 820
imp 821 89
imp 822 798
all 823
all 824
all 825
all 826
= 800 17
imp 828 89
imp 786 829
imp 830 89
imp 831 89
all 832
imp 833 89
imp 523 834
imp 835 89
imp 799 836
imp 837 89
= 70 5
imp 838 839
imp 272 840
all 841
all 842
all 843
s 51
+ 845 1
* 51 542
s 847
= 846 848
imp 849 89
all 850
imp 851 89
* 1 848
+ 853 51
= 549 854
imp 855 89
all 856
imp 857 89
imp 858 89
imp 852 859
imp 860 89
* 51 142
s 862
= 846 863
imp 864 89
all 865
imp 866 89
* 1 863
+ 868 51
= 394 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 867 874
imp 875 89
* 313 542
s 877
= 184 878
imp 879 89
all 880
imp 881 89
* 1 878
+ 883 17
= 549 884
imp 885 89
all 886
imp 887 89
imp 888 89
imp 882 889
imp 890 89
= 695 542
imp 892 89
all 893
imp 894 89
v n9
* 313 896
s 897
= 184 898
imp 899 89
all 900
imp 901 89
v n10
* 1 898
+ 904 17
= 903 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 902 910
imp 911 89
* 313 549
s 913
= 7 914
imp 915 89
all 916
imp 917 89
* 1 914
+ 919 5
= 720 920
imp 921 89
all 922
imp 923 89
imp 924 89
imp 918 925
imp 926 89
imp 781 780
* 17 127
+ 929 1
= 930 5
imp 931 89
imp 453 932
imp 933 89
imp 934 89
all 935
imp 936 89
imp 255 937
imp 938 89
imp 928 939
imp 940 89
imp 839 89
all 942
imp 943 89
* 17 142
s 945
+ 946 1
s 593
v n11
* 948 949
s 950
= 947 951
imp 952 89
all 953
imp 954 89
v n12
* 1 951
+ 957 945
= 956 958
imp 959 89
all 960
imp 961 89
imp 962 89
imp 955 963
imp 964 89
* 948 896
s 966
= 7 967
imp 968 89
all 969
imp 970 89
* 1 967
+ 972 5
= 903 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 971 978
imp 979 89
imp 980 89
imp 965 981
imp 982 89
imp 983 89
imp 944 984
imp 985 89
imp 986 89
imp 941 987
imp 988 89
imp 989 89
all 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 927 995
imp 912 996
imp 895 997
all 998
all 999
all 1000
imp 1001 119
imp 654 1002
imp 891 1003
imp 876 1004
imp 861 1005
all 1006
all 1007
all 1008
all 1009
all 1010
all 1011
all 1012
* 51 394
s 1014
= 846 1015
imp 1016 89
all 1017
imp 1018 89
* 1 1015
+ 1020 51
= 542 1021
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
imp 1019 1026
imp 1027 89
= 7 411
imp 1029 89
all 1030
imp 1031 89
* 1 411
+ 1033 5
= 542 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 1032 1039
imp 1040 89
* 313 720
s 1042
= 184 1043
imp 1044 89
all 1045
imp 1046 89
* 1 1043
+ 1048 17
= 896 1049
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
imp 1047 1054
imp 1055 89
= 7 878
imp 1057 89
all 1058
imp 1059 89
+ 883 5
= 549 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1060 1066
imp 1067 89
* 5 17
s 1069
+ 1070 1
s 313
* 1072 720
s 1073
= 1071 1074
imp 1075 89
all 1076
imp 1077 89
* 1 1074
+ 1079 1069
= 896 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1078 1085
imp 1086 89
imp 1068 1087
imp 1056 1088
imp 750 1089
all 1090
all 1091
all 1092
= 184 142
imp 1094 89
all 1095
imp 1096 89
imp 1041 446
imp 1097 1098
all 1099
all 1100
imp 1093 1101
imp 1041 1102
imp 1028 1103
all 1104
all 1105
all 1106
all 1107
all 1108
all 1109
* 845 1
= 1111 5
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
= 846 5
imp 1117 89
all 1118
imp 1119 89
s 845
= 7 1121
imp 1122 89
all 1123
imp 1124 89
imp 298 89
imp 1125 1126
imp 1120 1127
all 1128
imp 1116 1129
all 1130
= 846 845
imp 1132 89
all 1133
imp 1134 89
= 7 845
imp 1136 89
all 1137
imp 1138 89
imp 1139 1126
imp 1120 1140
all 1141
imp 1142 89
imp 1115 1143
imp 1144 89
imp 1145 89
imp 1135 1146
imp 1147 89
imp 1115 1148
all 1149
= 268 5
imp 1151 89
all 1152
imp 1153 89
imp 944 1154
imp 272 1155
all 1156
all 1157
all 1158
imp 201 89
imp 1160 219
all 1161
all 1162
* 845 17
+ 1164 51
= 7 1165
imp 1166 89
all 1167
imp 1168 89
imp 446 89
imp 1169 1170
imp 1120 1171
all 1172
* 845 5
+ 1174 51
* 1175 1
= 1176 17
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
= 1111 17
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
s 1165
s 1187
= 7 1188
imp 1189 89
all 1190
imp 1191 89
imp 1192 1170
imp 1120 1193
all 1194
imp 1186 1195
imp 1181 1196
imp 1173 1197
all 1198
all 1199
= 5 51
imp 1201 89
= 1 51
imp 1203 89
= 1 5
imp 1204 1205
imp 298 1206
all 1207
imp 1208 89
imp 1120 1209
imp 1210 89
imp 1211 89
imp 202 1212
imp 1202 1213
imp 944 1214
all 1215
all 1216
= 846 17
imp 1218 89
all 1219
imp 1220 89
imp 201 1212
imp 1221 1222
imp 944 1223
all 1224
all 1225
* 0 0
+ 1227 1
= 1228 0
imp 1229 89
all 1230
imp 1231 89
* 51 51
= 246 1233
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
imp 1232 1238
imp 1239 89
s 369
+ 1241 1
* 6 6
= 1242 1243
imp 1244 89
all 1245
imp 1246 89
all 1247
+ 369 1
= 1249 369
imp 1250 89
all 1251
imp 1252 89
imp 1247 89
imp 1253 1254
imp 1255 89
all 1256
= 1249 17
imp 1258 89
all 1259
imp 1260 89
= 184 1243
imp 1262 89
all 1263
imp 1264 89
imp 1265 89
imp 1261 1266
imp 1267 89
= 1249 313
imp 1269 89
all 1270
imp 1271 89
+ 1072 1
= 1273 1243
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1272 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1268 1283
all 1284
all 1285
imp 1268 89
all 1287
imp 1288 89
all 1289
= 592 127
imp 1291 89
all 1292
imp 1293 89
s 161
+ 1295 1
= 1296 163
imp 1297 89
all 1298
imp 1299 89
imp 123 1300
imp 255 1301
imp 1294 1302
all 1303
all 1304
all 1305
all 1306
= 7 369
imp 1308 89
all 1309
imp 1310 89
imp 1120 1311
all 1312
imp 1268 409
imp 1221 1314
all 1315
all 1316
all 1314
imp 1120 1318
all 1319
imp 1205 89
imp 1321 89
imp 1204 1322
imp 1323 89
imp 1324 89
imp 298 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1212 1330
imp 1120 1331
all 1332
= 48 5
imp 1334 89
all 1335
imp 1336 89
imp 1337 206
all 1338
imp 781 89
imp 207 1340
imp 944 1341
all 1342
all 1343
imp 207 123
imp 944 1345
all 1346
all 1347
imp 409 89
imp 1120 1349
imp 1350 89
imp 1351 89
imp 298 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1212 1357
imp 1120 1358
all 1359
* 17 17
+ 1361 1
= 1362 127
imp 1363 89
all 1364
imp 1365 89
= 1249 127
imp 1367 89
all 1368
imp 1369 89
= 695 1243
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
imp 1370 1375
imp 1376 89
imp 1377 123
imp 1366 1378
all 1379
all 1380
all 1381
all 1378
imp 1383 1126
imp 1120 1384
all 1385
imp 1386 89
imp 1120 1387
imp 1388 89
imp 1211 1389
imp 1389 1211
imp 1391 89
imp 1390 1392
imp 1393 89
all 1394
imp 219 1170
imp 1120 1396
all 1397
= 1 17
imp 1204 1399
imp 446 1400
all 1401
imp 1402 89
imp 1221 1403
imp 1404 89
imp 1398 1405
imp 1265 1406
imp 1221 1407
all 1408
all 1409
= 184 369
imp 1411 89
all 1412
imp 1413 89
imp 409 1170
imp 1120 1415
all 1416
imp 1417 1405
imp 1414 1418
imp 1120 1419
imp 1221 1420
all 1421
all 1422
= 70 17
imp 1424 89
all 1425
imp 1426 89
imp 453 1170
imp 1120 1428
all 1429
imp 1430 89
imp 1427 1431
imp 1432 89
imp 1433 89
imp 1221 1434
imp 1435 89
imp 1417 1436
imp 1414 1437
imp 1120 1438
imp 1221 1439
all 1440
all 1441
imp 409 1126
imp 1120 1443
all 1444
imp 1445 89
imp 1120 1446
imp 1447 89
imp 1211 1448
imp 1448 1211
imp 1450 89
imp 1449 1451
imp 1452 89
all 1453
imp 1417 89
imp 298 1455
imp 1456 89
imp 1457 89
imp 1120 1458
imp 1459 89
imp 1460 1211
all 1461
all 1462
imp 298 119
imp 944 1464
all 1465
all 1466
= 59 51
imp 1468 89
all 1469
imp 1470 89
imp 1471 1203
all 1472
imp 1471 89
imp 1211 1474
all 1475
imp 231 89
all 1477
imp 1478 89
imp 1479 206
all 1480
imp 298 298
imp 102 1482
all 1483
imp 1484 89
imp 92 1485
imp 1486 89
imp 1487 89
imp 102 1488
imp 1489 89
all 1490
imp 822 89
all 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 259 1497
all 1498
all 1499
= 1 127
imp 780 1501
+ 268 5
= 1503 142
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
imp 453 1508
imp 1509 89
imp 523 1510
imp 1511 89
imp 1502 1512
imp 1513 89
imp 822 1514
all 1515
all 1516
all 1517
all 1518
imp 781 1399
+ 70 5
= 1521 127
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 409 1526
imp 1527 89
imp 255 1528
imp 1529 89
imp 1520 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
all 1535
all 1536
imp 446 298
imp 527 1538
all 1539
imp 1540 89
imp 298 1541
imp 1542 89
imp 1543 89
imp 446 1544
imp 1545 89
imp 527 298
imp 446 1547
all 1548
imp 1549 89
imp 446 1550
imp 1551 89
imp 1552 89
imp 298 1553
imp 1554 89
imp 1546 1555
all 1556
all 1557
all 1558
= 268 18
imp 1560 89
all 1561
imp 1562 89
imp 1563 1154
imp 272 1564
all 1565
all 1566
all 1567
imp 1563 272
imp 1154 1569
all 1570
all 1571
all 1572
+ 17 163
+ 0 268
= 1574 1575
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 944
all 1583
all 1584
* 394 5
+ 142 1586
* 394 1
+ 127 1588
= 1587 1589
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
+ 127 1586
+ 17 1588
= 1597 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
= 1587 1598
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
imp 1605 1612
imp 1596 1613
all 1614
all 1615
all 1616
all 1617
+ 127 761
* 142 1
+ 17 1620
= 1619 1621
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
+ 17 761
+ 127 1620
= 1629 1630
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1628 1637
all 1638
all 1639
all 1640
= 1620 127
imp 1642 89
all 1643
imp 1644 89
imp 1628 1605
imp 1645 1646
all 1647
all 1648
all 1649
all 1650
imp 944 1582
all 1652
all 1653
imp 398 298
imp 527 1655
all 1656
imp 1657 89
imp 527 1658
imp 1659 89
imp 1660 89
imp 446 1661
imp 1662 89
imp 446 1655
all 1664
imp 1665 89
imp 527 1666
imp 1667 89
imp 1668 89
imp 298 1669
imp 1670 89
imp 1663 1671
imp 1596 1672
all 1673
all 1674
all 1675
all 1676
imp 781 206
imp 255 1494
imp 1679 89
imp 1678 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
all 1685
all 1686
imp 1514 822
imp 798 1688
imp 523 1689
all 1690
all 1691
all 1692
all 1693
imp 1514 819
imp 798 1695
all 1696
all 1697
all 1698
all 1699
+ 142 268
= 1574 1701
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
imp 1532 1708
all 1709
all 1710
all 1711
= 127 0
= 5 17
imp 1713 1714
+ 1620 17
= 1716 127
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
imp 1097 1721
imp 1722 89
imp 389 1723
imp 1724 89
imp 1715 1725
imp 1726 89
imp 398 1547
all 1728
imp 1729 89
imp 446 1730
imp 1731 89
imp 1732 89
imp 527 1733
imp 1734 89
imp 1671 1735
imp 1727 1736
all 1737
all 1738
all 1739
all 1740
imp 1546 89
all 1742
imp 1743 89
imp 405 1744
all 1745
all 1746
all 1747
all 1744
all 1749
* 378 1
= 1751 163
imp 1752 89
all 1753
imp 1754 89
imp 944 1755
all 1756
all 1757
all 1758
imp 780 89
imp 1755 944
imp 1760 1761
all 1762
all 1763
all 1764
= 268 394
imp 1766 89
all 1767
imp 1768 89
= 268 142
imp 1770 89
all 1771
imp 1772 89
= 59 542
imp 1774 89
all 1775
imp 1776 89
imp 398 527
imp 1777 1778
all 1779
imp 1780 89
imp 1773 1781
imp 1782 89
imp 1783 89
imp 1769 1784
imp 1785 89
* 17 394
= 59 1787
imp 1788 89
all 1789
imp 1790 89
= 59 945
imp 1792 89
all 1793
imp 1794 89
= 59 929
imp 1796 89
all 1797
imp 1798 89
imp 1795 1799
imp 1791 1800
imp 1786 1801
all 1802
all 1803
all 1804
all 1805
all 1806
imp 119 944
all 1808
all 1809
imp 298 1203
imp 446 1811
all 1812
= 55 17
imp 1814 89
all 1815
imp 1816 89
imp 298 1471
imp 446 1818
all 1819
imp 1820 89
imp 97 1821
imp 1822 89
imp 1823 89
imp 1817 1824
imp 1825 89
imp 1813 1826
all 1827
all 1828
imp 446 1203
imp 298 1830
all 1831
= 59 378
imp 1833 89
all 1834
imp 1835 89
imp 1836 446
imp 446 1836
imp 1838 89
imp 1837 1839
imp 1840 89
imp 1832 1841
all 1842
all 1843
all 1844
imp 527 1203
imp 298 1846
all 1847
imp 1836 298
imp 298 1836
imp 1850 89
imp 1849 1851
imp 1852 89
imp 1848 1853
all 1854
all 1855
all 1856
= 846 127
imp 1858 89
all 1859
imp 1860 89
imp 1204 1501
imp 527 1862
all 1863
imp 1864 89
imp 1861 1865
imp 1866 89
imp 272 89
imp 1868 1154
imp 276 1869
imp 1869 276
imp 1871 89
imp 1870 1872
imp 1873 89
imp 1867 1874
all 1875
all 1876
all 1877
imp 944 119
imp 1808 89
imp 1879 1880
imp 1881 89
imp 1211 1882
imp 1405 1883
all 1884
all 1885
* 1072 896
s 1887
= 1071 1888
imp 1889 89
all 1890
imp 1891 89
* 1 1888
+ 1893 1069
= 903 1894
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
imp 1892 1899
imp 1900 89
imp 927 1901
imp 912 1902
imp 895 1903
all 1904
all 1905
all 1906
imp 558 1211
imp 541 1908
all 1909
all 1910
* 6 394
s 1912
= 695 1913
imp 1914 89
all 1915
imp 1916 89
* 1 1913
+ 1918 127
= 542 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 1917 1924
imp 1925 89
imp 1926 89
imp 786 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
imp 1911 1932
imp 1907 1933
imp 944 1934
imp 1068 1935
imp 861 1936
imp 1405 1937
all 1938
all 1939
all 1940
all 1941
all 1942
all 1943
all 1944
= 69 70
imp 1946 119
imp 523 1947
all 1948
all 1949
all 1950
= 70 127
imp 1952 89
all 1953
imp 1954 89
imp 527 89
imp 453 1956
imp 1120 1957
all 1958
imp 1959 89
imp 1955 1960
imp 1961 89
imp 1962 89
imp 1221 1963
imp 1964 89
imp 446 123
imp 1120 1966
imp 1965 1967
all 1968
all 1969
all 1970
= 70 142
imp 1972 89
all 1973
imp 1974 89
imp 398 89
imp 453 1976
imp 1120 1977
all 1978
imp 1979 89
imp 1975 1980
imp 1981 89
imp 1982 89
imp 1221 1983
imp 1984 89
imp 409 1956
imp 1120 1986
all 1987
imp 1988 89
imp 446 1989
imp 1990 89
imp 1991 89
imp 1120 1992
imp 1993 89
= 930 142
imp 1995 89
imp 453 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 255 2001
imp 2002 89
imp 928 2003
imp 2004 89
imp 2005 123
imp 1994 2006
imp 1985 2007
all 2008
all 2009
all 2010
all 2011
* 591 542
s 2013
= 184 2014
imp 2015 89
all 2016
imp 2017 89
* 1 2014
+ 2019 17
= 549 2020
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
imp 2018 2025
imp 2026 89
= 1273 720
imp 2028 89
all 2029
imp 2030 89
= 7 1888
imp 2032 89
all 2033
imp 2034 89
+ 1893 5
= 903 2036
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
imp 2035 2041
imp 2042 89
imp 2043 123
imp 912 2044
imp 2031 2045
all 2046
all 2047
all 2048
imp 2049 123
imp 1068 2050
imp 2027 2051
imp 750 2052
imp 1294 2053
all 2054
all 2055
all 2056
all 2057
all 2058
all 2059
all 2060
imp 2061 89
imp 2012 2062
imp 2063 89
imp 2064 89
imp 1951 2065
imp 2066 89
imp 2067 89
imp 1945 2068
imp 2069 89
imp 2070 89
imp 1463 2071
imp 2072 89
imp 2073 89
imp 1442 2074
imp 2075 89
imp 2076 89
imp 1200 2077
imp 2078 89
imp 2079 89
imp 1150 2080
imp 2081 89
imp 2082 89
imp 1131 2083
imp 2084 89
imp 2085 89
imp 1110 2086
imp 2087 89
imp 2088 89
imp 1013 2089
imp 2090 89
hyp
mp 746 2092 2092
mp 1013 2092 2092
mp 1110 2092 2092
mp 1131 2092 2092
mp 1150 2092 2092
mp 1200 2092 2092
mp 1442 2092 2092
mp 1463 2092 2092
mp 1945 2092 2092
mp 1951 2092 2092
mp 2012 2092 2092
mp 2061 2103 2092
intro 2104
mp 2064 2102 2105
intro 2106
mp 2067 2101 2107
intro 2108
mp 2070 2100 2109
intro 2110
mp 2073 2099 2111
intro 2112
mp 2076 2098 2113
intro 2114
mp 2079 2097 2115
intro 2116
mp 2082 2096 2117
intro 2118
mp 2085 2095 2119
intro 2120
mp 2088 2094 2121
intro 2122
mp 2091 2093 2123
intro 2124
intro 2125
= 7 542
imp 2127 89
all 2128
imp 2129 89
= 695 142
imp 2131 89
all 2132
imp 2133 89
* 313 903
s 2135
= 184 2136
imp 2137 89
all 2138
imp 2139 89
* 1 2136
+ 2141 17
= 949 2142
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
imp 2140 2147
imp 2148 89
* 591 903
s 2150
= 7 2151
imp 2152 89
all 2153
imp 2154 89
* 1 2151
+ 2156 5
= 949 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 2155 2162
imp 2163 89
imp 2164 123
imp 2149 2165
imp 2134 2166
all 2167
all 2168
all 2169
imp 2130 2170
all 2171
+ 593 1
= 2173 142
imp 2174 89
all 2175
imp 2176 89
* 593 549
s 2178
= 695 2179
imp 2180 89
all 2181
imp 2182 89
* 1 2179
+ 2184 127
= 720 2185
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 2183 2190
imp 2191 89
* 591 549
s 2193
= 7 2194
imp 2195 89
all 2196
imp 2197 89
* 1 2194
+ 2199 5
= 720 2200
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
imp 2198 2205
imp 2206 89
imp 2207 136
imp 2192 2208
imp 2177 2209
s 542
+ 2211 1
= 2212 394
imp 2213 89
all 2214
imp 2215 89
* 2211 720
s 2217
= 184 2218
imp 2219 89
all 2220
imp 2221 89
* 1 2218
+ 2223 17
= 896 2224
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
imp 2222 2229
imp 2230 89
* 593 720
s 2232
= 7 2233
imp 2234 89
all 2235
imp 2236 89
* 1 2233
+ 2238 5
= 896 2239
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
imp 2237 2244
imp 2245 89
imp 2246 123
imp 2231 2247
imp 2216 2248
all 2249
* 2211 896
s 2251
= 7 2252
imp 2253 89
all 2254
imp 2255 89
* 1 2252
+ 2257 5
= 903 2258
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
imp 2256 2263
imp 2264 89
imp 2265 123
imp 912 2266
imp 895 2267
all 2268
all 2269
spec 2171 17 2092
mp 750 2271 2092
spec 2270 127 2272
spec 2250 5 2273
spec 2210 1 2274
mp 1294 2275 2092
mp 2027 2276 2092
mp 1068 2277 2092
intro 2278
s 6
+ 2280 1
= 2281 542
imp 2282 89
all 2283
imp 2284 89
= 695 591
imp 2286 89
all 2287
imp 2288 89
s 591
* 2290 903
s 2291
= 7 2292
imp 2293 89
all 2294
imp 2295 89
* 1 2292
+ 2297 5
= 949 2298
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
imp 2296 2303
imp 2304 89
imp 2305 123
imp 2149 2306
imp 2289 2307
all 2308
all 2309
all 2310
imp 2285 2311
imp 2171 2312
all 2313
= 246 394
imp 2315 89
all 2316
imp 2317 89
= 695 0
imp 2319 89
all 2320
imp 2321 89
* 51 896
s 2323
= 7 2324
imp 2325 89
all 2326
imp 2327 89
* 1 2324
+ 2329 5
= 903 2330
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
imp 2328 2335
imp 2336 89
imp 2337 123
imp 912 2338
imp 2322 2339
all 2340
all 2341
all 2342
imp 2318 2343
ind 2171
= 695 127
imp 2346 89
all 2347
imp 2348 89
spec 196 17 2092
= 2 127
imp 2351 89
all 2352
imp 2353 89
= 592 0
imp 2355 89
all 2356
imp 2357 89
= 592 5
imp 2359 89
all 2360
imp 2361 89
imp 112 2362
imp 2358 2363
= 2173 17
imp 2365 89
all 2366
imp 2367 89
= 2173 5
imp 2369 89
all 2370
imp 2371 89
imp 123 2372
imp 2368 2373
all 2374
spec 140 183 2092
spec 2375 0 2376
spec 2364 17 2377
mp 2322 2378 2092
spec 112 17 2092
mp 2354 2379 2380
mp 2349 2350 2381
intro 2382
dne 2383
intro 2384
intro 2385
intro 2386
gen 2387
gen 2388
gen 2389
intro 2390
mp 2344 2345 2391
* 593 949
s 2393
= 7 2394
imp 2395 89
all 2396
imp 2397 89
* 1 2394
+ 2399 5
= 956 2400
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
imp 2398 2405
imp 2406 89
imp 2407 89
all 2408
* 183 956
s 2410
= 7 2411
imp 2412 89
all 2413
imp 2414 89
v n13
* 1 2411
+ 2417 5
= 2416 2418
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
imp 2415 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
v n14
= 2429 348
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
imp 337 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
all 2439
spec 365 903 2092
spec 2440 896 2441
spec 2428 127 2442
= 127 142
imp 2444 89
= 143 17
imp 2446 89
all 2447
imp 2448 89
imp 123 665
imp 2449 2450
+ 394 1
= 2452 17
imp 2453 89
all 2454
imp 2455 89
= 2452 5
imp 2457 89
all 2458
imp 2459 89
imp 123 2460
imp 2456 2461
all 2462
spec 140 17 2092
spec 2463 1 2464
spec 2451 5 2465
* 591 949
s 2467
= 695 2468
imp 2469 89
all 2470
imp 2471 89
* 1 2468
+ 2473 127
= 956 2474
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
imp 2472 2479
imp 2480 89
= 592 394
imp 2482 89
all 2483
imp 2484 89
= 2173 542
imp 2486 89
all 2487
imp 2488 89
* 593 956
s 2490
= 592 2491
imp 2492 89
all 2493
imp 2494 89
* 1 2491
+ 2496 142
= 2416 2497
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
imp 2495 2502
imp 2503 89
* 2211 956
s 2505
= 7 2506
imp 2507 89
all 2508
imp 2509 89
* 1 2506
+ 2511 5
= 2416 2512
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
imp 2510 2517
imp 2518 89
imp 2519 665
imp 2504 2520
imp 2489 2521
= 2212 549
imp 2523 89
all 2524
imp 2525 89
* 2211 2416
s 2527
= 184 2528
imp 2529 89
all 2530
imp 2531 89
* 1 2528
+ 2533 17
= 2429 2534
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
imp 2532 2539
imp 2540 89
s 549
* 2542 2416
s 2543
= 7 2544
imp 2545 89
all 2546
imp 2547 89
* 1 2544
+ 2549 5
= 2429 2550
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
imp 2548 2555
imp 2556 89
imp 2557 123
imp 2541 2558
imp 2526 2559
all 2560
= 695 720
imp 2562 89
all 2563
imp 2564 89
* 313 2429
s 2566
= 184 2567
imp 2568 89
all 2569
imp 2570 89
v n15
* 1 2567
+ 2573 17
= 2572 2574
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2571 2579
imp 2580 89
s 720
* 2582 2429
s 2583
= 7 2584
imp 2585 89
all 2586
imp 2587 89
* 1 2584
+ 2589 5
= 2572 2590
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
imp 2588 2595
imp 2596 89
imp 2597 123
imp 2581 2598
imp 2565 2599
all 2600
all 2601
= 2173 903
imp 2603 89
all 2604
imp 2605 89
= 2173 593
imp 2607 89
all 2608
imp 2609 89
= 2212 2211
imp 2611 89
all 2612
imp 2613 89
= 2212 5
imp 2615 89
all 2616
imp 2617 89
imp 2618 2618
imp 2614 2619
+ 2542 1
= 2621 17
imp 2622 89
all 2623
imp 2624 89
= 2621 5
imp 2626 89
all 2627
imp 2628 89
imp 123 2629
imp 2625 2630
all 2631
spec 140 591 2092
spec 2632 591 2633
spec 2620 896 2634
spec 107 591 2092
mp 2610 2635 2636
+ 948 1
= 2638 903
imp 2639 89
all 2640
imp 2641 89
= 2173 948
imp 2643 89
all 2644
imp 2645 89
s 2211
= 2212 2647
imp 2648 89
all 2649
imp 2650 89
+ 2647 1
= 2652 5
imp 2653 89
all 2654
imp 2655 89
imp 2656 2618
imp 2651 2657
spec 2632 2290 2633
spec 2658 896 2659
spec 117 591 2092
mp 2646 2660 2661
mp 2642 2662 2092
mp 2606 2637 2663
mp 2606 2092 2664
spec 2602 127 2665
spec 2561 17 2666
spec 2522 1 2667
= 143 394
imp 2669 89
all 2670
imp 2671 89
= 142 1
imp 2673 89
imp 2674 2372
imp 2460 2675
spec 225 127 2092
spec 2676 142 2677
= 2173 6
imp 2679 89
all 2680
imp 2681 89
imp 2682 2460
spec 282 127 2092
spec 2683 142 2684
mp 597 2685 2092
mp 2672 2678 2686
mp 2445 2687 2092
mp 2485 2668 2688
mp 2481 2689 2092
mp 2407 2690 2092
mp 136 2466 2691
= 184 951
imp 2693 89
all 2694
imp 2695 89
+ 957 17
= 956 2697
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
imp 2696 2702
imp 2703 89
= 2652 949
imp 2705 89
all 2706
imp 2707 89
= 184 2506
imp 2709 89
all 2710
imp 2711 89
+ 2511 17
= 2416 2713
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
imp 2712 2718
imp 2719 89
* 2647 956
s 2721
= 7 2722
imp 2723 89
all 2724
imp 2725 89
* 1 2722
+ 2727 5
= 2416 2728
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
imp 2726 2733
imp 2734 89
imp 2735 123
imp 2720 2736
imp 2708 2737
s 2542
+ 2739 1
= 2740 956
imp 2741 89
all 2742
imp 2743 89
= 184 2544
imp 2745 89
all 2746
imp 2747 89
+ 2549 17
= 2429 2749
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
imp 2748 2754
imp 2755 89
* 2739 2416
s 2757
= 7 2758
imp 2759 89
all 2760
imp 2761 89
* 1 2758
+ 2763 5
= 2429 2764
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
imp 2762 2769
imp 2770 89
imp 2771 123
imp 2756 2772
imp 2744 2773
all 2774
= 1273 2416
imp 2776 89
all 2777
imp 2778 89
* 1072 2429
s 2780
= 7 2781
imp 2782 89
all 2783
imp 2784 89
* 1 2781
+ 2786 5
= 2572 2787
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
imp 2785 2792
imp 2793 89
imp 2794 123
imp 2581 2795
imp 2779 2796
all 2797
all 2798
spec 2799 142 2092
spec 2775 1 2800
spec 2738 5 2801
mp 2642 2802 2092
mp 2407 2803 2092
mp 2704 2804 2092
mp 219 2692 2805
mp 132 2092 2806
intro 2807
= 695 2394
imp 2809 89
all 2810
imp 2811 89
+ 2399 127
= 956 2813
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
imp 2812 2818
imp 2819 89
= 592 2506
imp 2821 89
all 2822
imp 2823 89
+ 2511 142
= 2416 2825
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
imp 2824 2830
imp 2831 89
= 127 1
imp 2519 2833
imp 2832 2834
imp 2557 119
imp 2756 2836
all 2837
= 7 2567
imp 2839 89
all 2840
imp 2841 89
+ 2573 5
= 2572 2843
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
imp 2842 2848
imp 2849 89
imp 2850 119
imp 2581 2851
all 2852
all 2853
v n16
= 2855 492
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
imp 490 2860
imp 2861 89
= 2855 647
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
imp 646 2867
imp 2868 89
imp 2869 119
imp 2862 2870
all 2871
all 2872
all 2873
spec 660 949 2092
spec 2874 903 2875
spec 2854 142 2876
spec 2838 17 2877
spec 2835 1 2878
* 6 956
s 2880
= 592 2881
imp 2882 89
all 2883
imp 2884 89
* 1 2881
+ 2886 142
= 2416 2887
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
imp 2885 2892
imp 2893 89
subst 2894 127 142 2092 2092
mp 2820 2879 2895
mp 2407 2896 2092
refl 17
law 2898
subst 1501 17 1 2897 2899
subst 294 1 17 2900 2805
mp 132 2092 2901
intro 2902
mp 2445 2808 2903
intro 2904
dne 2905
mp 132 2092 2906
intro 2907
gen 2908
mp 2409 2443 2909
intro 2910
dne 2911
intro 2912
intro 2913
intro 2914
gen 2915
gen 2916
gen 2917
intro 2918
intro 2919
gen 2920
mp 2314 2392 2921
mp 2172 2279 2922
intro 2923
intro 2924
intro 2925
intro 2926
intro 2927
gen 2928
gen 2929
gen 2930
gen 2931
gen 2932
gen 2933
gen 2934
mp 2061 2126 2935
intro 2936
imp 1777 89
imp 786 2938
imp 1120 2939
all 2940
imp 2941 89
imp 1769 2942
imp 2943 89
imp 2944 89
imp 1861 2945
imp 2946 89
imp 398 136
imp 1120 2948
imp 2947 2949
= 70 542
imp 2951 89
all 2952
imp 2953 89
= 59 549
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
imp 453 2959
imp 1120 2960
all 2961
imp 2962 89
imp 2954 2963
imp 2964 89
imp 2965 89
imp 1221 2966
imp 2967 89
imp 1777 123
imp 1120 2969
imp 2968 2970
all 2971
spec 1970 127 2092
spec 2972 5 2973
spec 2950 1 2974
mp 1985 2975 2092
mp 1120 2976 2092
= 1620 5
imp 2978 89
all 2979
imp 2980 89
imp 2981 944
imp 1975 2982
spec 1158 1 2092
spec 1157 17 2984
spec 2983 127 2985
mp 446 2986 2092
= 69 127
spec 1771 5 2092
= 378 1
= 800 394
imp 2991 89
imp 786 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 523 2997
imp 2998 89
imp 799 2999
imp 3000 89
imp 3001 1972
imp 1769 3002
= 1620 17
imp 3004 89
all 3005
imp 3006 89
imp 1713 206
= 762 17
imp 3009 89
imp 760 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
imp 389 3015
imp 3016 89
imp 3008 3017
imp 3018 89
imp 3019 1151
imp 3007 3020
all 3021
spec 843 5 2092
spec 3022 127 3023
spec 3003 17 3024
mp 1975 3025 2092
mp 2005 3026 2092
* 1 127
= 268 3028
spec 66 17 2092
spec 3029 5 3030
subst 2990 1069 127 3027 3031
mp 2988 2989 3032
intro 3033
mp 1773 2987 3034
mp 527 2977 3035
intro 3036
mp 1988 2092 2092
intro 3038
intro 3039
mp 1990 2092 3040
intro 3041
dne 3042
mp 1988 3037 3043
intro 3044
mp 446 2092 2092
intro 3046
intro 3047
mp 1990 2092 3048
intro 3049
dne 3050
mp 446 3045 3051
intro 3052
mp 1991 2092 2092
intro 3054
intro 3055
mp 1993 2092 3056
intro 3057
dne 3058
mp 1991 3053 3059
intro 3060
mp 1120 2092 2092
intro 3062
intro 3063
mp 1993 2092 3064
intro 3065
dne 3066
mp 1120 3061 3067
intro 3068
mp 1994 3069 2092
intro 3070
mp 1979 2092 2092
intro 3072
intro 3073
mp 1981 2092 3074
intro 3075
dne 3076
mp 1979 3071 3077
intro 3078
mp 1975 2092 2092
intro 3080
intro 3081
mp 1981 2092 3082
intro 3083
dne 3084
mp 1975 3079 3085
intro 3086
mp 1982 2092 2092
intro 3088
intro 3089
mp 1984 2092 3090
intro 3091
dne 3092
mp 1982 3087 3093
intro 3094
mp 1221 2092 2092
intro 3096
intro 3097
mp 1984 2092 3098
intro 3099
dne 3100
mp 1221 3095 3101
intro 3102
mp 1985 3103 2092
intro 3104
intro 3105
intro 3106
gen 3107
gen 3108
gen 3109
gen 3110
mp 2012 2937 3111
intro 3112
spec 1162 1 2092
spec 1161 5 3114
spec 1958 1 2092
mp 1120 3116 2092
mp 409 3117 2092
mp 446 3118 2092
intro 3119
mp 1349 3115 3120
intro 3121
mp 1959 2092 2092
intro 3123
intro 3124
mp 1961 2092 3125
intro 3126
dne 3127
mp 1959 3122 3128
intro 3129
mp 1955 2092 2092
intro 3131
intro 3132
mp 1961 2092 3133
intro 3134
dne 3135
mp 1955 3130 3136
intro 3137
mp 1962 2092 2092
intro 3139
intro 3140
mp 1964 2092 3141
intro 3142
dne 3143
mp 1962 3138 3144
intro 3145
mp 1964 2092 3098
intro 3147
dne 3148
mp 1221 3146 3149
intro 3150
mp 1965 3151 2092
intro 3152
intro 3153
intro 3154
gen 3155
gen 3156
gen 3157
mp 1971 3113 3158
intro 3159
= 127 208
imp 3161 89
all 3162
spec 213 17 2092
= 0 17
= 0 1
imp 3166 89
imp 259 3167
spec 204 0 2092
spec 3168 17 3169
mp 523 3170 2092
subst 1501 17 0 2092 2899
mp 3165 3171 3172
intro 3173
mp 1760 3164 3174
* 127 208
= 3176 235
= 127 17
imp 3177 3178
* 142 208
= 3180 236
= 142 5
imp 3181 3182
all 3183
spec 244 17 2092
spec 3184 5 3185
spec 3179 1 3186
= 268 70
* 127 142
= 3189 1
* 5 127
= 751 1
* 1 142
= 1620 3193
spec 66 127 2092
spec 3194 5 3195
subst 3192 163 3191 3196 2092
= 1 751
spec 3194 17 3195
refl 378
law 3200
subst 3198 378 929 3199 3201
subst 3190 378 3191 3197 3202
subst 3188 127 208 2092 3203
mp 237 3187 3204
mp 37 2092 3205
intro 3206
gen 3207
mp 3163 3175 3208
intro 3209
dne 3210
intro 3211
intro 3212
gen 3213
gen 3214
gen 3215
mp 1951 3160 3216
intro 3217
* 183 720
s 3219
= 7 3220
imp 3221 89
all 3222
imp 3223 89
* 1 3220
+ 3225 5
= 896 3226
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
imp 3224 3231
imp 3232 89
* 6 549
s 3234
= 2173 3235
imp 3236 89
all 3237
imp 3238 89
* 1 3235
+ 3240 394
= 720 3241
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
imp 3239 3246
imp 3247 89
imp 3248 89
imp 453 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 2981 3254
imp 3233 3255
all 3256
imp 393 3257
all 3258
* 6 542
s 3260
= 592 3261
imp 3262 89
all 3263
imp 3264 89
* 1 3261
+ 3266 142
= 549 3267
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 3265 3272
imp 3273 89
imp 3274 89
imp 760 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
imp 1154 3280
imp 2207 3281
= 128 127
imp 3283 89
all 3284
imp 3285 89
spec 3258 17 2092
spec 107 17 2092
mp 3286 3287 3288
spec 3282 1 3289
mp 1068 3290 2092
mp 944 3291 2092
intro 3292
s 183
* 3294 720
s 3295
= 7 3296
imp 3297 89
all 3298
imp 3299 89
* 1 3296
+ 3301 5
= 896 3302
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
imp 3300 3307
imp 3308 89
imp 317 3249
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 2981 3314
imp 3309 3315
all 3316
imp 786 3317
imp 3258 3318
all 3319
* 51 549
s 3321
= 7 3322
imp 3323 89
all 3324
imp 3325 89
* 1 3322
+ 3327 5
= 720 3328
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
imp 3326 3333
imp 3334 89
= 7 0
imp 3336 89
all 3337
imp 3338 89
imp 3339 3275
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 1154 3344
imp 3335 3345
all 3346
imp 2354 3347
ind 3258
= 268 51
imp 3350 89
all 3351
imp 3352 89
spec 1475 17 2092
mp 1867 3354 2092
= 846 3322
imp 3356 89
all 3357
imp 3358 89
+ 3327 51
= 720 3360
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
imp 3359 3365
imp 3366 89
* 51 720
s 3368
= 184 3369
imp 3370 89
all 3371
imp 3372 89
* 1 3369
+ 3374 17
= 896 3375
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
imp 3373 3380
imp 3381 89
= 7 3369
imp 3383 89
all 3384
imp 3385 89
+ 3374 5
= 896 3387
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
imp 3386 3392
imp 3393 89
imp 3394 119
imp 3382 3395
= 184 2324
imp 3397 89
all 3398
imp 3399 89
+ 2329 17
= 903 3401
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
imp 3400 3406
imp 3407 89
imp 2337 119
imp 3408 3409
all 3410
= 7 2136
imp 3412 89
all 3413
imp 3414 89
+ 2141 5
= 949 3416
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
imp 3415 3421
imp 3422 89
imp 3423 119
imp 2149 3424
all 3425
all 3426
= 956 492
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 490 3432
imp 3433 89
= 956 647
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
imp 646 3439
imp 3440 89
imp 3441 119
imp 3434 3442
all 3443
all 3444
all 3445
spec 660 549 2092
spec 3446 542 3447
spec 3427 0 3448
spec 3411 1 3449
spec 3396 51 3450
mp 3335 3451 2092
mp 3367 3452 2092
subst 2981 1 51 3453 2092
mp 3353 3355 3454
intro 3455
dne 3456
intro 3457
intro 3458
gen 3459
intro 3460
mp 3348 3349 3461
= 7 898
imp 3463 89
all 3464
imp 3465 89
+ 904 5
= 903 3467
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
imp 3466 3472
imp 3473 89
imp 3474 89
all 3475
* 183 903
s 3477
= 7 3478
imp 3479 89
all 3480
imp 3481 89
* 1 3478
+ 3483 5
= 949 3484
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
imp 3482 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
= 956 348
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
imp 337 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
all 3504
spec 365 720 2092
spec 3505 549 3506
spec 3494 5 3507
= 7 591
imp 3509 89
all 3510
imp 3511 89
* 6 720
s 3513
= 2212 3514
imp 3515 89
all 3516
imp 3517 89
* 1 3514
+ 3519 542
= 896 3520
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
imp 3518 3525
imp 3526 89
imp 3527 89
imp 3512 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
* 591 720
s 3534
= 7 3535
imp 3536 89
all 3537
imp 3538 89
* 1 3535
+ 3540 5
= 896 3541
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
imp 3539 3546
imp 3547 89
imp 3548 89
all 3549
* 183 896
s 3551
= 7 3552
imp 3553 89
all 3554
imp 3555 89
* 1 3552
+ 3557 5
= 903 3558
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
imp 3556 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
= 949 348
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
imp 337 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
all 3578
spec 365 549 2092
spec 3579 542 3580
spec 3568 17 3581
= 7 593
imp 3583 89
all 3584
imp 3585 89
* 6 896
s 3587
= 2621 3588
imp 3589 89
all 3590
imp 3591 89
* 1 3588
+ 3593 549
= 903 3594
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
imp 3592 3599
imp 3600 89
imp 3601 89
imp 3586 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
* 542 1
= 3608 5
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
imp 760 3602
imp 3614 89
imp 3615 89
all 3616
= 3608 17
imp 3618 89
all 3619
imp 3620 89
= 184 2151
imp 3622 89
all 3623
imp 3624 89
+ 2156 17
= 949 3626
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
imp 3625 3631
imp 3632 89
* 549 1
= 3634 5
imp 3635 89
all 3636
imp 3637 89
+ 2582 1
* 6 903
s 3640
= 3639 3641
imp 3642 89
all 3643
imp 3644 89
* 1 3641
+ 3646 720
= 949 3647
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
imp 3645 3652
imp 3653 89
imp 3654 89
imp 2130 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 3638 3660
imp 2407 3661
= 143 549
imp 3663 89
all 3664
imp 3665 89
= 592 549
imp 3667 89
all 3668
imp 3669 89
= 143 591
imp 3671 89
all 3672
imp 3673 89
= 2452 593
imp 3675 89
all 3676
imp 3677 89
imp 2372 2460
imp 3678 3679
+ 542 1
= 3681 17
imp 3682 89
all 3683
imp 3684 89
= 3681 5
imp 3686 89
all 3687
imp 3688 89
imp 123 3689
imp 3685 3690
all 3691
spec 140 127 2092
spec 3692 313 3693
spec 3680 542 3694
spec 117 127 2092
mp 3674 3695 3696
mp 3670 3697 2092
mp 3666 2092 3698
spec 3662 5 3699
mp 3633 3700 2092
= 3608 1069
imp 3702 89
all 3703
imp 3704 89
imp 3613 3621
imp 3705 3706
imp 3706 3705
imp 3708 89
imp 3707 3709
= 846 542
imp 3711 89
all 3712
imp 3713 89
= 1 542
imp 1204 3715
imp 2958 3716
all 3717
imp 3718 89
imp 3714 3719
imp 3720 89
= 846 549
imp 3722 89
all 3723
imp 3724 89
= 59 720
imp 3726 89
all 3727
imp 3728 89
= 1 549
imp 1204 3730
imp 3729 3731
all 3732
imp 3733 89
imp 3725 3734
imp 3735 89
= 3634 69
imp 3737 89
all 3738
imp 3739 89
= 3634 17
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
imp 3745 3638
imp 3740 3746
imp 3746 3740
imp 3748 89
imp 3747 3749
imp 3750 89
imp 3736 3751
= 846 720
imp 3753 89
all 3754
imp 3755 89
= 59 896
imp 3757 89
all 3758
imp 3759 89
= 1 720
imp 1204 3761
imp 3760 3762
all 3763
imp 3764 89
imp 3756 3765
imp 3766 89
* 720 1
= 3768 69
imp 3769 89
all 3770
imp 3771 89
= 3768 17
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
= 3768 5
imp 3778 89
all 3779
imp 3780 89
imp 3777 3781
imp 3772 3782
imp 3782 3772
imp 3784 89
imp 3783 3785
imp 3786 89
imp 3767 3787
all 3788
spec 1877 394 2092
spec 3789 1 3790
spec 3752 5 3791
mp 3721 3792 2092
mp 3707 2092 2092
intro 3794
intro 3795
mp 3710 3793 3796
intro 3797
dne 3798
= 1 1069
= 695 2292
imp 3801 89
all 3802
imp 3803 89
+ 2297 127
= 949 3805
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
imp 3804 3810
imp 3811 89
= 1071 2292
imp 3813 89
all 3814
imp 3815 89
+ 2297 1069
= 949 3817
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
imp 3816 3822
imp 3823 89
s 929
+ 3825 1
= 3826 951
imp 3827 89
all 3828
imp 3829 89
+ 957 929
= 956 3831
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
imp 3830 3836
imp 3837 89
= 7 951
imp 3839 89
all 3840
imp 3841 89
+ 957 5
= 956 3843
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
imp 3842 3848
imp 3849 89
= 1069 1
imp 3850 3851
imp 3838 3852
= 184 2722
imp 3854 89
all 3855
imp 3856 89
+ 2727 17
= 2416 3858
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
imp 3857 3863
imp 3864 89
imp 2735 119
imp 3865 3866
all 3867
* 313 2416
s 3869
= 184 3870
imp 3871 89
all 3872
imp 3873 89
* 1 3870
+ 3875 17
= 2429 3876
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
imp 3874 3881
imp 3882 89
= 7 3870
imp 3884 89
all 3885
imp 3886 89
+ 3875 5
= 2429 3888
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
imp 3887 3893
imp 3894 89
imp 3895 119
imp 3883 3896
all 3897
all 3898
= 2572 492
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
imp 490 3904
imp 3905 89
= 2572 647
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 646 3911
imp 3912 89
imp 3913 119
imp 3906 3914
all 3915
all 3916
all 3917
spec 660 903 2092
spec 3918 896 3919
spec 3899 313 3920
spec 3868 64 3921
spec 3853 17 3922
= 2173 720
imp 3924 89
all 3925
imp 3926 89
* 593 896
s 3928
= 7 3929
imp 3930 89
all 3931
imp 3932 89
* 1 3929
+ 3934 5
= 903 3935
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
imp 3933 3940
imp 3941 89
s 3191
+ 3943 1
= 3944 951
imp 3945 89
all 3946
imp 3947 89
+ 957 3191
= 956 3949
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
imp 3948 3954
imp 3955 89
imp 3942 3956
imp 2820 3957
imp 3927 3958
= 2212 896
imp 3960 89
all 3961
imp 3962 89
* 2211 903
s 3964
= 7 3965
imp 3966 89
all 3967
imp 3968 89
* 1 3965
+ 3970 5
= 949 3971
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
imp 3969 3976
imp 3977 89
= 1071 2722
imp 3979 89
all 3980
imp 3981 89
+ 2727 1069
= 2416 3983
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
imp 3982 3988
imp 3989 89
imp 3978 3990
imp 2720 3991
imp 3963 3992
all 3993
= 695 903
imp 3995 89
all 3996
imp 3997 89
* 313 949
s 3999
= 7 4000
imp 4001 89
all 4002
imp 4003 89
* 1 4000
+ 4005 5
= 956 4006
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
imp 4004 4011
imp 4012 89
* 1072 2416
s 4014
= 1071 4015
imp 4016 89
all 4017
imp 4018 89
* 1 4015
+ 4020 1069
= 2429 4021
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
imp 4019 4026
imp 4027 89
imp 4013 4028
imp 3883 4029
imp 3998 4030
all 4031
all 4032
spec 4033 127 2092
spec 3994 5 4034
spec 3959 1 4035
mp 3670 4036 2092
mp 3633 4037 2092
mp 3548 4038 2092
mp 3824 3923 4039
mp 3812 4040 2092
refl 64
law 4042
subst 3800 64 17 4041 4043
subst 3638 17 64 4044 2092
mp 3705 3799 4045
mp 3613 4046 2092
mp 3621 3701 4047
= 7 2211
imp 4049 89
all 4050
imp 4051 89
imp 4052 3655
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
spec 4055 1 2092
imp 3689 201
imp 713 4059
= 695 17
imp 4061 89
all 4062
imp 4063 89
= 695 5
imp 4065 89
all 4066
imp 4067 89
imp 123 4068
imp 4064 4069
all 4070
spec 140 208 2092
spec 4071 142 4072
spec 4060 591 4073
mp 760 4074 2092
spec 117 142 2092
mp 3678 4075 4076
mp 3586 2092 4077
mp 3601 4078 2092
intro 4079
mp 3604 4058 4080
intro 4081
intro 4082
mp 3601 2092 2092
intro 4084
intro 4085
mp 3614 2092 4086
intro 4087
dne 4088
mp 3601 4083 4089
intro 4090
mp 760 2092 2092
intro 4092
intro 4093
mp 3614 2092 4094
intro 4095
dne 4096
mp 760 4091 4097
intro 4098
mp 3615 4099 2092
mp 4057 2092 4100
intro 4101
gen 4102
mp 3617 4048 4103
intro 4104
dne 4105
mp 3607 2092 4106
intro 4107
= 592 591
imp 4109 89
all 4110
imp 4111 89
= 2212 3535
imp 4113 89
all 4114
imp 4115 89
+ 3540 542
= 896 4117
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
imp 4116 4122
imp 4123 89
imp 4124 89
imp 4112 4125
imp 4126 89
spec 3605 127 2092
spec 107 313 2092
mp 4112 2092 4129
= 394 1
imp 3612 4131
imp 4131 3612
imp 4133 89
imp 4132 4134
= 542 1
imp 3638 4136
imp 4136 3638
imp 4138 89
imp 4137 4139
imp 4140 89
imp 1211 4141
imp 3736 4142
spec 1885 394 2092
spec 4143 1 4144
mp 3721 4145 2092
imp 3942 1211
imp 3927 4147
= 184 896
imp 4149 89
all 4150
imp 4151 89
imp 3491 1211
imp 4152 4153
all 4154
spec 4155 127 2092
spec 4148 1 4156
mp 3670 4157 2092
mp 3548 4158 2092
mp 1211 4146 4159
mp 4132 2092 2092
intro 4161
intro 4162
mp 4135 4160 4163
intro 4164
dne 4165
mp 3612 4166 2092
refl 394
law 4168
subst 3715 394 1 4167 4169
subst 3942 1 394 4170 2092
mp 4124 4130 4171
intro 4172
mp 4127 4128 4173
intro 4174
mp 3607 2092 4175
intro 4176
mp 3613 4108 4177
intro 4178
dne 4179
mp 3607 2092 4180
intro 4181
gen 4182
mp 3550 3582 4183
intro 4184
dne 4185
mp 3533 2092 4186
intro 4187
gen 4188
mp 3476 3508 4189
intro 4190
dne 4191
intro 4192
intro 4193
gen 4194
intro 4195
intro 4196
gen 4197
mp 3320 3462 4198
mp 3259 3293 4199
intro 4200
intro 4201
intro 4202
intro 4203
intro 4204
intro 4205
gen 4206
gen 4207
gen 4208
gen 4209
gen 4210
gen 4211
gen 4212
mp 1945 3218 4213
intro 4214
mp 1208 2092 2092
intro 4216
intro 4217
mp 1210 2092 4218
intro 4219
dne 4220
spec 1207 5 4221
mp 944 4222 2092
= 51 5
= 51 1
imp 4225 89
imp 1120 4226
spec 204 51 2092
spec 4227 5 4228
mp 1404 2092 3098
intro 4230
dne 4231
mp 1221 4229 4232
refl 5
law 4234
subst 1399 5 51 2092 4235
mp 4224 4233 4236
intro 4237
mp 1202 4223 4238
intro 4239
mp 1879 2092 4240
spec 92 5 2092
subst 1154 5 1 2092 4242
intro 4243
mp 1808 4241 4244
intro 4245
intro 4246
intro 4247
gen 4248
gen 4249
mp 1886 4215 4250
intro 4251
imp 276 1154
imp 1154 276
imp 4254 89
imp 4253 4255
imp 527 1830
all 4257
imp 398 1203
imp 298 4259
all 4260
= 59 161
imp 4262 89
all 4263
imp 4264 89
imp 4265 298
imp 298 4265
imp 4267 89
imp 4266 4268
imp 4269 89
imp 4261 4270
all 4271
spec 1856 5 2092
spec 4272 1 4273
spec 1854 17 4274
= 1 142
imp 1204 4276
imp 398 4277
= 846 142
imp 4279 89
all 4280
imp 4281 89
all 4278
imp 4283 89
imp 4282 4284
mp 4283 2092 2092
intro 4286
intro 4287
mp 4285 2092 4288
intro 4289
dne 4290
spec 4278 1 4291
mp 527 4292 2092
mp 1204 4293 2092
subst 527 1 127 4294 2092
mp 1645 2092 4295
intro 4296
dne 4297
intro 4298
intro 4299
gen 4300
mp 4258 4275 4301
mp 4253 2092 2092
intro 4303
intro 4304
mp 4256 4302 4305
intro 4306
dne 4307
mp 276 4308 2092
intro 4309
intro 4310
mp 1870 2092 4311
= 1 69
* 1 17
= 70 4314
spec 66 5 2092
spec 4315 1 4316
refl 59
law 4318
subst 4313 59 64 4317 4319
= 1620 69
imp 4321 89
all 4322
imp 4323 89
imp 3007 4324
= 1588 17
imp 4326 89
all 4327
imp 4328 89
= 1588 69
imp 4330 89
all 4331
imp 4332 89
imp 4329 4333
all 4334
spec 279 17 2092
spec 4335 1 4336
spec 4325 5 4337
mp 1868 2092 2092
mp 1154 4338 4339
subst 2981 64 59 4320 4340
mp 276 2092 4341
intro 4342
= 1620 163
imp 4344 89
all 4345
imp 4346 89
imp 1645 4347
spec 4335 5 4336
spec 4348 1 4349
mp 272 4350 2092
mp 276 2092 4351
intro 4352
mp 1868 4343 4353
intro 4354
dne 4355
intro 4356
mp 1871 4312 4357
intro 4358
intro 4359
gen 4360
gen 4361
gen 4362
mp 1878 4252 4363
intro 4364
imp 1799 298
imp 298 1799
imp 4367 89
imp 4366 4368
= 59 3189
imp 4370 89
all 4371
imp 4372 89
imp 4373 446
imp 446 4373
imp 4375 89
imp 4374 4376
imp 4377 89
imp 4261 4378
imp 4265 527
imp 527 4265
imp 4381 89
imp 4380 4382
imp 4383 89
imp 1832 4384
all 4385
spec 1844 5 2092
spec 4386 17 4387
spec 4379 1 4388
mp 1848 4389 2092
mp 4366 2092 2092
intro 4391
intro 4392
mp 4369 4390 4393
intro 4394
dne 4395
subst 944 69 1069 3031 2092
mp 1799 4396 4397
intro 4398
mp 1849 2092 4399
= 1 378
refl 69
law 4402
subst 4401 69 1069 3031 4403
= 70 163
imp 4405 89
all 4406
imp 4407 89
imp 1955 4408
spec 279 1 2092
spec 278 5 4410
spec 4409 17 4411
mp 298 4412 2092
subst 944 1069 69 4404 4413
intro 4414
mp 1850 4400 4415
intro 4416
intro 4417
gen 4418
gen 4419
gen 4420
mp 1857 4365 4421
intro 4422
* 17 51
spec 53 17 2092
= 59 163
imp 4426 89
all 4427
imp 4428 89
imp 446 1471
imp 298 4430
all 4431
imp 4432 89
imp 1817 4433
imp 4434 89
imp 4435 89
imp 97 4436
imp 4437 89
= 55 127
imp 4439 89
all 4440
imp 4441 89
imp 527 1471
imp 446 4443
all 4444
imp 4445 89
imp 4442 4446
imp 4447 89
imp 4448 89
imp 1817 4449
imp 4450 89
= 59 751
imp 4452 89
all 4453
imp 4454 89
* 142 51
= 59 4456
imp 4457 89
all 4458
imp 4459 89
imp 4455 4460
imp 4265 4461
imp 4451 4462
= 55 142
imp 4464 89
all 4465
imp 4466 89
imp 398 1471
imp 527 4468
all 4469
imp 4470 89
imp 4467 4471
imp 4472 89
imp 4473 89
imp 4442 4474
imp 4475 89
= 59 4424
imp 4477 89
all 4478
imp 4479 89
imp 1795 4480
imp 1799 4481
imp 4476 4482
all 4483
imp 1777 527
imp 398 4485
all 4486
imp 4487 89
imp 1769 4488
imp 4489 89
imp 4490 89
imp 1773 4491
imp 4492 89
imp 1791 1799
imp 1795 4494
imp 4493 4495
all 4496
all 4497
spec 1806 1 2092
spec 1805 5 4499
spec 4498 51 4500
spec 4484 17 4501
spec 4463 1 4502
spec 1828 1 2092
spec 1827 5 4504
mp 1832 4505 2092
mp 4438 4503 4506
= 4314 70
spec 4427 17 2092
= 1 163
spec 3029 1 3030
refl 70
law 4512
subst 4510 70 4314 4511 4513
mp 4508 4509 4514
intro 4515
mp 4429 4507 4516
mp 1836 4517 2092
subst 944 4424 17 4425 4518
intro 4519
mp 1837 2092 4520
= 70 761
imp 4522 89
all 4523
imp 4524 89
imp 1975 4525
spec 278 17 4410
spec 4526 5 4527
mp 446 4528 2092
intro 4529
mp 1838 4521 4530
intro 4531
intro 4532
gen 4533
gen 4534
gen 4535
mp 1845 4423 4536
intro 4537
spec 97 5 2092
mp 1817 2092 4539
spec 97 1 2092
mp 97 2092 4541
spec 1809 1 2092
spec 1808 51 4543
spec 4257 1 2092
mp 446 4545 2092
mp 298 4546 2092
mp 1203 4544 4547
intro 4548
intro 4549
gen 4550
mp 1820 4542 4551
intro 4552
mp 1823 4540 4553
intro 4554
intro 4555
gen 4556
gen 4557
mp 1829 4538 4558
intro 4559
gen 4244
gen 4561
mp 1810 4560 4562
intro 4563
* 127 542
= 59 4565
imp 4566 89
all 4567
imp 4568 89
* 127 394
= 59 4570
imp 4571 89
all 4572
imp 4573 89
* 142 549
= 59 4575
imp 4576 89
all 4577
imp 4578 89
* 142 542
= 59 4580
imp 4581 89
all 4582
imp 4583 89
imp 4584 298
imp 4579 4585
all 4586
imp 4587 89
imp 4574 4588
imp 4589 89
imp 4590 89
imp 4569 4591
imp 4592 89
imp 4593 89
all 4594
* 394 720
= 59 4596
imp 4597 89
all 4598
imp 4599 89
imp 4600 1538
all 4601
imp 4602 89
imp 298 4603
imp 4604 89
imp 4605 89
imp 4579 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
* 5 142
spec 1749 4612 2092
spec 4611 3191 4613
= 70 3189
imp 4615 89
all 4616
imp 4617 89
= 268 4570
imp 4619 89
all 4620
imp 4621 89
= 268 4565
imp 4623 89
all 4624
imp 4625 89
mp 4590 2092 2092
intro 4627
intro 4628
mp 4592 2092 4629
intro 4630
dne 4631
mp 4587 2092 2092
intro 4633
intro 4634
mp 4589 4632 4635
intro 4636
dne 4637
spec 4586 17 4638
= 1787 1787
spec 4624 394 2092
refl 1787
law 4642
mp 4640 4641 4643
intro 4644
mp 4626 4639 4645
= 945 945
spec 4620 142 2092
refl 945
law 4649
mp 4647 4648 4650
intro 4651
mp 4622 4646 4652
* 142 394
= 268 4654
imp 4655 89
all 4656
imp 4657 89
= 70 4654
imp 4659 89
all 4660
imp 4661 89
imp 1154 2981
imp 1645 4663
= 1588 5
imp 4665 89
all 4666
imp 4667 89
imp 944 4668
imp 4329 4669
all 4670
spec 1158 17 2092
spec 4671 5 4672
spec 4664 3189 4673
= 268 4580
imp 4675 89
all 4676
imp 4677 89
= 268 4575
imp 4679 89
all 4680
imp 4681 89
* 394 549
= 59 4683
imp 4684 89
all 4685
imp 4686 89
imp 4687 446
imp 4600 4688
= 70 4580
imp 4690 89
all 4691
imp 4692 89
all 4689
imp 4694 89
imp 4693 4695
= 70 4575
imp 4697 89
all 4698
imp 4699 89
imp 4696 89
imp 4701 89
imp 4700 4702
mp 4701 2092 2092
intro 4704
intro 4705
mp 4703 2092 4706
intro 4707
dne 4708
mp 4694 2092 2092
intro 4710
intro 4711
mp 4696 4709 4712
intro 4713
dne 4714
spec 4689 17 4715
mp 4682 4716 2092
mp 4678 4717 2092
mp 272 4674 4718
* 394 542
= 59 4720
imp 4721 89
all 4722
imp 4723 89
* 394 17
* 4725 1
= 4726 1586
imp 4727 89
all 4728
imp 4729 89
imp 944 4730
* 542 17
* 4732 1
* 542 5
= 4733 4734
imp 4735 89
all 4736
imp 4737 89
imp 944 4738
all 4739
spec 1758 127 2092
spec 4740 1 4741
spec 4731 142 4742
imp 2958 1777
imp 3729 4744
= 1588 542
imp 4746 89
all 4747
imp 4748 89
all 4745
imp 4750 89
imp 4749 4751
= 1588 549
imp 4753 89
all 4754
imp 4755 89
imp 4752 89
imp 4757 89
imp 4756 4758
mp 4757 2092 2092
intro 4760
intro 4761
mp 4759 2092 4762
intro 4763
dne 4764
mp 4750 2092 2092
intro 4766
intro 4767
mp 4752 4765 4768
intro 4769
dne 4770
spec 4745 1 4771
* 761 1
= 4773 4575
imp 4774 89
all 4775
imp 4776 89
imp 1713 89
= 142 0
imp 4779 89
imp 4730 944
imp 4780 4781
= 394 0
imp 4783 89
imp 4738 944
imp 4784 4785
all 4786
spec 1764 127 2092
spec 4787 1 4788
spec 4782 542 4789
mp 4778 4790 2092
= 1 761
refl 268
law 4793
subst 4792 268 5 2092 4794
mp 4700 2092 2092
intro 4796
intro 4797
mp 4703 2092 4798
intro 4799
dne 4800
subst 4600 5 268 4795 4801
mp 4777 4791 4802
mp 2958 4772 4803
= 4773 4580
imp 4805 89
all 4806
imp 4807 89
spec 4782 394 4789
mp 4778 4809 2092
mp 4693 2092 2092
intro 4811
intro 4812
mp 4696 4709 4813
intro 4814
dne 4815
subst 4687 5 268 4795 4816
mp 4808 4810 4817
mp 1777 4804 4818
mp 398 4743 4819
subst 4724 268 5 2092 4820
mp 4662 4719 4821
mp 4658 2092 4822
intro 4823
gen 4824
mp 1153 4653 4825
intro 4826
dne 4827
mp 4618 2092 4828
intro 4829
gen 4830
mp 4595 4614 4831
intro 4832
dne 4833
mp 1799 2092 4834
intro 4835
= 1 929
= 3028 0
subst 1399 5 0 2092 4235
spec 49 17 2092
subst 4838 0 5 4839 4840
refl 1069
law 4842
subst 4837 1069 0 4841 4843
spec 102 1 2092
subst 944 0 1069 4844 4845
mp 1799 2092 4846
intro 4847
mp 1340 4836 4848
intro 4849
dne 4850
intro 4851
intro 4852
intro 4853
gen 4854
gen 4855
gen 4856
gen 4857
gen 4858
mp 1807 4564 4859
intro 4860
spec 270 1 2092
= 142 208
imp 4863 89
all 4864
spec 213 127 2092
mp 4778 4866 2092
= 163 17
* 163 208
= 4869 235
* 161 208
= 4871 3176
= 161 127
imp 4872 4873
* 394 127
* 4875 208
= 4876 236
= 4875 5
imp 4877 4878
all 4879
spec 244 163 2092
spec 4880 17 4881
spec 4874 1 4882
* 161 1
= 4884 268
* 161 394
= 4886 1
* 751 5
* 394 142
* 4889 17
= 4890 1
* 1 394
= 1588 4892
spec 66 142 2092
spec 4893 17 4894
subst 4891 161 945 4895 2092
* 5 3189
= 1 4890
* 3189 5
* 4654 17
= 4900 1
* 127 4612
* 142 1787
= 4903 1
* 3191 142
* 945 1
* 17 1620
= 4906 4907
* 163 1
* 127 59
= 4909 4910
all 4911
spec 86 5 2092
spec 4912 127 4913
spec 4908 142 4914
* 163 142
= 4886 4892
refl 4916
law 4918
subst 4917 163 3191 3196 4919
= 1 4886
* 142 70
= 4884 4922
* 1586 1
* 394 59
= 4924 4925
all 4926
spec 86 127 2092
spec 4927 5 4928
spec 4923 142 4929
subst 4921 4916 4902 4930 4919
subst 4904 4916 4905 4920 4931
subst 4904 4905 4897 4915 4932
* 127 761
* 142 4725
= 4935 1620
spec 4893 5 4894
refl 4934
law 4938
subst 4936 761 4612 4937 4939
* 4654 1
* 142 1588
= 4941 4942
spec 4927 142 4928
spec 4943 5 4944
subst 4901 4934 4902 4940 4945
subst 4901 4902 4897 4933 4946
= 4890 4314
spec 4893 127 4894
refl 4888
law 4950
subst 4948 751 3189 4949 4951
subst 4891 4899 4897 4947 4952
subst 4898 4888 4897 4953 4951
subst 4887 4905 4897 4915 4920
subst 4887 4897 4888 4954 4955
subst 4887 4888 945 4896 4956
subst 4885 142 208 2092 4957
mp 4870 4883 4958
mp 4868 2092 4959
intro 4960
gen 4961
mp 4865 4867 4962
intro 4963
dne 4964
mp 839 4862 4965
intro 4966
mp 272 2092 4967
intro 4968
gen 4969
mp 1754 2092 4970
intro 4971
dne 4972
intro 4973
intro 4974
gen 4975
gen 4976
gen 4977
mp 1765 4861 4978
intro 4979
* 751 1
= 4981 161
imp 4982 89
all 4983
imp 4984 89
spec 4983 1 2092
= 4888 1
* 127 70
* 142 163
= 4989 1620
refl 4988
law 4991
subst 4990 70 5 2092 4992
* 1 929
= 1 4989
= 4989 1
* 127 4314
* 142 3191
= 4998 1
* 1 378
* 5 751
= 5001 59
refl 5000
law 5003
subst 5002 378 929 3199 5004
* 3028 17
* 4612 1
* 5 1620
= 5007 5008
spec 86 1 2092
spec 85 127 5010
spec 5009 17 5011
* 268 17
* 761 127
= 5014 3028
spec 3194 1 3195
refl 5013
law 5017
subst 5015 268 3028 5016 5018
= 1 5014
* 142 59
= 4773 5021
spec 4927 1 4928
spec 5022 17 5023
subst 5020 5013 4997 5024 5018
subst 4999 5013 5006 5019 5025
subst 4999 5006 5000 5012 5026
subst 4999 5000 4994 5005 5027
subst 4990 70 4314 4511 4992
subst 4996 4997 4994 5028 5029
subst 4995 4988 4994 5030 4992
* 929 1
= 4899 1
* 17 3028
= 4902 1
* 4314 127
* 3191 1
* 5 268
= 5037 5038
spec 85 17 5010
spec 5039 127 5040
* 70 127
= 4916 3193
refl 5042
law 5044
subst 5043 70 4314 4511 5045
= 1 4916
all 5022
spec 86 17 2092
spec 5048 1 5049
spec 4911 127 5050
subst 5047 5042 5034 5051 5045
subst 5035 5042 5036 5046 5052
subst 5035 5036 4994 5041 5053
* 17 268
= 4934 268
refl 5055
law 5057
subst 5056 268 3028 5016 5058
* 3189 1
* 127 1620
= 5060 5061
spec 5048 127 5049
spec 5062 1 5063
subst 5033 5055 5034 5059 5064
subst 5033 5034 4994 5054 5065
= 4888 64
refl 1751
law 5068
subst 5067 378 929 3199 5069
subst 4987 5032 4994 5066 5070
subst 4987 4994 4988 5031 5071
subst 4987 4988 163 4993 5072
mp 1752 4986 5073
intro 5074
mp 4985 2092 5075
intro 5076
gen 5077
mp 943 2092 5078
intro 5079
dne 5080
intro 5081
gen 5082
gen 5083
gen 5084
mp 1759 4980 5085
intro 5086
= 25 17
imp 5088 89
all 5089
imp 5090 89
imp 398 1538
all 5092
imp 5093 89
imp 298 5094
imp 5095 89
imp 5096 89
imp 527 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 3286 5102
= 25 142
imp 5104 89
all 5105
imp 5106 89
imp 5107 1744
all 5108
spec 1747 5 2092
spec 5109 5 5110
spec 5103 1 5111
spec 107 5 2092
mp 5091 5112 5113
gen 5114
gen 5115
mp 1750 5087 5116
intro 5117
= 25 313
imp 5119 89
all 5120
imp 5121 89
imp 5122 1744
all 5123
all 5124
imp 1747 5125
all 5126
= 25 0
imp 5128 89
all 5129
imp 5130 89
imp 5131 1744
all 5132
all 5133
ind 1747
imp 446 1482
all 5136
imp 5137 89
imp 92 5138
imp 5139 89
imp 5140 89
imp 298 5141
imp 5142 89
spec 1742 1 2092
imp 446 446
imp 298 5145
all 5146
imp 5147 89
imp 1427 5148
imp 5149 89
imp 5150 89
imp 944 5151
imp 5152 89
spec 1480 5 2092
mp 5131 5154 2092
subst 1399 5 0 5155 4235
spec 1490 1 2092
subst 5153 0 5 5156 5157
mp 5143 5144 5158
intro 5159
intro 5160
gen 5161
gen 5162
mp 5134 5135 5163
imp 780 1205
= 1503 17
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
imp 453 5170
imp 5171 89
imp 523 5172
imp 5173 89
imp 5165 5174
imp 5175 89
imp 5176 89
all 5177
spec 1536 1 2092
spec 1535 5 5179
imp 1735 89
all 5181
imp 5182 89
imp 1671 89
all 5184
= 25 394
imp 5186 89
all 5187
imp 5188 89
imp 5189 1744
= 25 542
imp 5191 89
all 5192
imp 5193 89
imp 5194 1744
all 5195
spec 5196 1 2092
spec 5190 17 5197
spec 282 1 2092
spec 281 127 5199
= 128 591
imp 5201 89
all 5202
imp 5203 89
imp 665 201
imp 1097 5205
spec 4071 17 4072
spec 5206 313 5207
mp 5173 2092 2092
intro 5209
intro 5210
mp 5175 2092 5211
intro 5212
dne 5213
imp 3165 89
imp 3167 259
imp 112 5216
spec 225 0 2092
spec 5217 17 5218
mp 2354 5219 2380
refl 0
law 5221
subst 206 0 17 2092 5222
mp 780 2092 5223
intro 5224
mp 5215 5220 5225
mp 523 5214 5226
mp 453 2092 2092
intro 5228
intro 5229
mp 5171 5227 5230
intro 5231
dne 5232
mp 453 5208 5233
mp 5204 5234 2092
mp 3512 5200 5235
mp 393 5198 5236
imp 1777 1655
all 5238
imp 5239 89
imp 527 5240
imp 5241 89
imp 5242 89
imp 398 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
spec 5246 1 2092
= 17 127
imp 4779 5250
+ 1588 127
= 5252 142
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
imp 750 5257
imp 5258 89
imp 2318 5259
imp 5260 89
imp 5251 5261
imp 5262 89
imp 1777 298
imp 527 5264
all 5265
imp 5266 89
imp 398 5267
imp 5268 89
imp 5269 89
imp 446 5270
imp 5271 89
imp 5272 5245
imp 5263 5273
= 5 142
imp 4783 5275
= 246 542
imp 5277 89
all 5278
imp 5279 89
+ 3608 17
= 5281 394
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
imp 713 5286
imp 5287 89
imp 5280 5288
imp 5289 89
imp 5276 5290
imp 5291 89
imp 2958 298
imp 446 5293
all 5294
imp 5295 89
imp 1777 5296
imp 5297 89
imp 5298 89
imp 298 5299
imp 5300 89
imp 2958 5264
all 5302
imp 5303 89
imp 398 5304
imp 5305 89
imp 5306 89
imp 1777 5307
imp 5308 89
imp 5301 5309
imp 5292 5310
all 5311
= 542 0
imp 5313 1714
= 246 549
imp 5315 89
all 5316
imp 5317 89
= 184 549
imp 5319 89
all 5320
imp 5321 89
+ 3634 17
= 5323 127
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
imp 5322 5328
imp 5329 89
imp 5318 5330
imp 5331 89
imp 5314 5332
imp 5333 89
imp 3729 298
imp 446 5335
all 5336
imp 5337 89
imp 2958 5338
imp 5339 89
imp 5340 89
imp 298 5341
imp 5342 89
imp 3729 1547
all 5344
imp 5345 89
imp 446 5346
imp 5347 89
imp 5348 89
imp 2958 5349
imp 5350 89
imp 5343 5351
imp 5334 5352
all 5353
all 5354
spec 1740 127 2092
spec 5355 17 5356
spec 5312 5 5357
spec 5274 1 5358
mp 1727 5359 2092
mp 1671 5360 2092
mp 1735 5249 5361
intro 5362
mp 5248 2092 5363
intro 5364
gen 5365
mp 5185 5237 5366
intro 5367
dne 5368
mp 5183 2092 5369
intro 5370
gen 5371
mp 5178 5180 5372
intro 5373
dne 5374
mp 1744 2092 5375
intro 5376
subst 5153 0 5 4839 5157
mp 5143 5144 5378
intro 5379
mp 1744 2092 5380
intro 5381
mp 1340 5377 5382
intro 5383
dne 5384
intro 5385
gen 5386
gen 5387
intro 5388
gen 5389
mp 5127 5164 5390
mp 1748 5118 5391
intro 5392
imp 398 5264
all 5394
imp 5395 89
imp 398 5396
imp 5397 89
imp 5398 89
imp 527 5399
imp 5400 89
imp 5401 5245
imp 1777 1538
all 5403
imp 5404 89
imp 298 5405
imp 5406 89
imp 5407 89
imp 398 5408
imp 5409 89
imp 446 5264
all 5411
imp 5412 89
imp 398 5413
imp 5414 89
imp 5415 89
imp 298 5416
imp 5417 89
imp 5410 5418
all 5419
spec 1558 17 2092
spec 5420 127 5421
spec 5402 1 5422
+ 142 1588
= 1597 5424
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
+ 142 4734
+ 394 3608
= 5432 5433
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
imp 5272 5401
imp 5440 5441
* 549 5
+ 394 5443
+ 127 3634
= 5444 5445
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
imp 398 5293
all 5453
imp 5454 89
imp 1777 5455
imp 5456 89
imp 5457 89
imp 527 5458
imp 5459 89
imp 5460 5301
imp 5452 5461
all 5462
* 720 5
+ 142 5464
+ 127 3768
= 5465 5466
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 527 5335
all 5474
imp 5475 89
imp 2958 5476
imp 5477 89
imp 5478 89
imp 446 5479
imp 5480 89
imp 5481 5343
imp 5473 5482
all 5483
all 5484
spec 1676 127 2092
spec 5485 5 5486
spec 5463 17 5487
spec 5442 1 5488
imp 4779 1501
+ 1588 5
= 5491 142
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
imp 760 5496
imp 5497 89
imp 2318 5498
imp 5499 89
imp 5490 5500
imp 5501 89
+ 17 4734
= 5503 5433
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5502 5510
imp 781 4276
= 1521 394
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
imp 409 5517
imp 5518 89
imp 255 5519
imp 5520 89
imp 5512 5521
imp 5522 89
+ 542 268
= 1574 5524
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 5523 5531
all 5532
spec 1711 17 2092
spec 5533 127 5534
spec 5511 5 5535
mp 1727 5536 2092
mp 5431 5489 5537
mp 1671 5538 2092
mp 1663 5423 5539
intro 5540
intro 5541
gen 5542
gen 5543
gen 5544
gen 5545
mp 1741 5393 5546
intro 5547
imp 811 89
all 5549
= 818 394
imp 5551 89
imp 453 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 255 5557
imp 5558 89
imp 1678 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
spec 1686 17 2092
spec 5564 5 5565
+ 394 1620
= 1619 5567
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
all 5572
imp 5573 89
spec 5572 1 2092
+ 5 70
* 17 0
+ 127 5577
= 5576 5578
spec 1703 0 2092
= 1574 1
+ 163 17
= 5582 1
* 127 0
+ 142 5584
= 1 5585
= 5585 1
+ 127 0
add0 127
law 5589
= 5585 143
mul0 17
law 5592
refl 5578
law 5594
subst 5591 5577 0 5593 5595
subst 5587 5588 127 5590 5596
subst 5586 5578 127 5597 5595
= 5 127
imp 780 5599
= 184 127
imp 5601 89
all 5602
imp 5603 89
+ 268 17
= 5605 142
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
imp 5604 5610
imp 5611 89
imp 523 5612
imp 5613 89
imp 5600 5614
imp 5615 89
imp 1713 781
= 162 394
imp 5618 89
imp 760 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
imp 389 5624
imp 5625 89
imp 5617 5626
imp 5627 89
imp 1713 4276
+ 1620 5
= 5630 394
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
imp 786 5635
imp 5636 89
imp 389 5637
imp 5638 89
imp 5629 5639
imp 5640 89
imp 5641 801
imp 5628 5642
imp 4779 781
+ 4725 1
= 5645 542
imp 5646 89
imp 2130 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
imp 2318 5652
imp 5653 89
imp 5644 5654
imp 5655 89
= 1 394
imp 4779 5657
= 5491 542
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
imp 760 5663
imp 5664 89
imp 2318 5665
imp 5666 89
imp 5658 5667
imp 5668 89
imp 5669 763
imp 5656 5670
all 5671
= 787 549
imp 5673 89
imp 786 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
imp 523 5679
imp 5680 89
imp 782 5681
imp 5682 89
imp 780 3715
= 1503 549
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
imp 453 5689
imp 5690 89
imp 523 5691
imp 5692 89
imp 5684 5693
imp 5694 89
= 818 542
imp 5695 5696
imp 5683 5697
all 5698
all 5699
spec 1699 127 2092
spec 5700 17 5701
spec 5672 1 5702
spec 5643 5 5703
mp 811 5704 2092
mp 5616 5705 2092
subst 5583 127 5578 5598 5706
+ 4314 5
= 1 5582
= 5582 42
refl 1521
law 5711
subst 5710 70 4314 4511 5712
subst 5709 1521 5708 5713 5712
+ 5 4314
= 25 42
spec 15 5 2092
spec 5716 4314 5717
= 1574 25
refl 5576
law 5720
subst 5719 70 4314 4511 5721
subst 5581 5715 5708 5718 5722
subst 5581 5708 1521 5714 5723
subst 5581 1521 5578 5707 5724
mp 5579 5580 5725
intro 5726
mp 1705 5575 5727
intro 5728
mp 5574 2092 5729
intro 5730
gen 5731
mp 5550 5566 5732
intro 5733
dne 5734
intro 5735
gen 5736
gen 5737
gen 5738
mp 1712 5548 5739
intro 5740
imp 1713 780
+ 751 1
= 5743 394
imp 5744 89
imp 760 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
imp 389 5750
imp 5751 89
imp 5742 5752
imp 5753 89
imp 5641 791
imp 5754 5755
imp 389 5756
imp 5669 766
imp 5656 5758
imp 2318 5759
all 5760
imp 5696 89
imp 453 5762
imp 5763 89
imp 5695 5764
imp 5683 5765
imp 523 5766
all 5767
all 5768
spec 1693 127 2092
spec 5769 17 5770
spec 5761 5 5771
spec 5757 1 5772
mp 523 5773 5226
mp 798 5774 2092
mp 1514 5775 2092
mp 819 2092 2092
intro 5777
intro 5778
mp 821 5776 5779
intro 5780
dne 5781
mp 819 2092 5782
intro 5783
= 475 1
mp 1502 2092 2092
intro 5786
intro 5787
mp 1513 2092 5788
intro 5789
dne 5790
mp 780 5791 2092
spec 3 1 2092
= 475 13
* 0 5
spec 49 5 2092
= 378 4314
subst 5797 17 0 2092 4403
subst 2990 5795 0 5796 5798
refl 818
law 5800
subst 5794 69 0 5799 5801
subst 5785 2 1 5793 5802
subst 5785 1 127 5792 5803
mp 819 2092 5804
intro 5805
mp 1760 5784 5806
intro 5807
dne 5808
intro 5809
intro 5810
gen 5811
gen 5812
gen 5813
gen 5814
mp 1700 5741 5815
intro 5816
mp 795 2092 2092
intro 5818
intro 5819
mp 797 2092 5820
intro 5821
dne 5822
mp 523 5823 2092
= 475 142
imp 5825 89
imp 1097 5826
imp 5827 89
= 1716 394
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
imp 1097 5833
imp 5834 89
imp 750 5830
imp 5836 89
+ 4889 1
= 5838 542
imp 5839 89
imp 2130 5840
imp 5841 89
imp 1714 89
imp 2833 5843
+ 751 5
= 5845 394
imp 5846 89
imp 541 5847
imp 5848 89
+ 4889 17
= 5850 542
imp 5851 89
imp 895 5852
imp 5853 89
+ 1586 1
= 5855 542
imp 5856 89
imp 2130 5857
imp 5858 89
imp 3182 769
imp 5860 89
imp 5859 5861
imp 5854 5862
* 542 394
+ 5864 127
= 5865 549
imp 5866 89
imp 3670 5867
imp 5868 89
= 7 549
imp 5870 89
all 5871
imp 5872 89
+ 4734 1
= 5874 549
imp 5875 89
imp 5873 5876
imp 5877 89
= 394 5
imp 2833 89
imp 5879 5880
imp 5881 89
imp 5878 5882
imp 5869 5883
all 5884
* 549 542
+ 5886 17
= 5887 720
imp 5888 89
imp 2565 5889
imp 5890 89
= 7 720
imp 5892 89
all 5893
imp 5894 89
+ 5443 1
= 5896 720
imp 5897 89
imp 5895 5898
imp 5899 89
= 542 5
imp 5901 769
imp 5902 89
imp 5900 5903
imp 5891 5904
all 5905
all 5906
= 695 896
imp 5908 89
all 5909
imp 5910 89
* 720 127
+ 5912 17
= 5913 896
imp 5914 89
imp 5911 5915
imp 5916 89
= 7 896
imp 5918 89
all 5919
imp 5920 89
+ 5464 1
= 5922 896
imp 5923 89
imp 5921 5924
imp 5925 89
imp 5926 771
imp 5917 5927
all 5928
all 5929
all 5930
= 752 903
imp 5932 89
imp 750 5933
imp 5934 89
= 762 903
imp 5936 89
imp 760 5937
imp 5938 89
imp 5939 771
imp 5935 5940
all 5941
all 5942
all 5943
all 5944
spec 778 394 2092
spec 5945 142 5946
spec 5931 127 5947
spec 5907 5 5948
spec 5885 1 5949
spec 5863 17 5950
mp 5849 5951 2092
mp 5837 5952 2092
mp 1714 2092 2092
intro 5954
intro 5955
mp 5844 5953 5956
intro 5957
dne 5958
subst 5842 5 17 5959 2092
intro 5960
mp 750 2092 2092
mp 5829 5962 2092
intro 5963
mp 5837 5961 5964
mp 756 2092 5965
intro 5966
gen 5967
mp 5831 2092 5968
intro 5969
dne 5970
intro 5971
mp 5832 2092 2092
intro 5973
intro 5974
mp 5834 2092 5975
intro 5976
dne 5977
mp 5832 5972 5978
intro 5979
mp 1097 2092 2092
intro 5981
intro 5982
mp 5834 2092 5983
intro 5984
dne 5985
mp 1097 5980 5986
intro 5987
imp 1713 5275
imp 389 5835
imp 5990 89
imp 5989 5991
mp 5990 2092 2092
intro 5993
intro 5994
mp 5992 2092 5995
intro 5996
dne 5997
mp 389 5998 2092
mp 5835 5988 5999
intro 6000
mp 788 2092 2092
intro 6002
intro 6003
mp 790 2092 6004
intro 6005
dne 6006
mp 788 6001 6007
intro 6008
mp 786 2092 2092
intro 6010
intro 6011
mp 790 2092 6012
intro 6013
dne 6014
mp 786 6009 6015
intro 6016
mp 791 6017 2092
mp 5828 2092 6018
intro 6019
gen 6020
mp 793 5824 6021
intro 6022
dne 6023
intro 6024
intro 6025
intro 6026
gen 6027
gen 6028
gen 6029
gen 6030
mp 1694 5817 6031
intro 6032
= 818 142
imp 6034 89
imp 453 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
imp 259 6043
spec 1499 5 2092
spec 6044 1 6045
spec 5217 1 5218
spec 112 1 2092
mp 112 6047 6048
subst 206 0 1 2092 5222
mp 206 2092 6050
intro 6051
mp 3167 6049 6052
mp 259 6046 6053
imp 5550 89
imp 766 89
all 6056
imp 6057 89
imp 389 6058
imp 6059 89
imp 3008 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
spec 6063 5 2092
imp 791 5754
imp 766 5656
all 6068
imp 5764 5683
all 6070
all 6071
spec 826 127 2092
spec 6072 17 6073
spec 6069 5 6074
spec 6067 1 6075
mp 822 6076 2092
mp 798 6066 6077
intro 6078
mp 6065 2092 6079
intro 6080
gen 6081
mp 1493 2092 6082
intro 6083
dne 6084
mp 6055 2092 6085
intro 6086
gen 6087
mp 1496 6054 6088
intro 6089
dne 6090
mp 1685 2092 6091
intro 6092
= 0 0
imp 206 6094
* 5 0
+ 6096 1
= 6097 17
imp 6098 89
imp 409 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 259 6104
imp 6105 89
imp 6095 6106
imp 6107 89
spec 1683 0 2092
intro 5222
mp 6095 2092 6110
spec 3168 1 3169
mp 259 6112 2092
refl 1
law 6114
subst 1205 1 0 2092 6115
mp 3166 6113 6116
intro 6117
dne 6118
intro 6119
mp 6105 6111 6120
intro 6121
mp 6108 6109 6122
intro 6123
mp 1685 2092 6124
intro 6125
mp 207 6093 6126
intro 6127
dne 6128
gen 6129
gen 6130
mp 1687 6033 6131
intro 6132
+ 127 69
+ 0 70
= 6134 6135
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
spec 1584 1 2092
spec 1583 5 6143
+ 142 69
= 6145 6135
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
+ 142 70
= 6134 6153
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
+ 142 163
+ 394 268
= 6161 6162
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
+ 394 163
+ 17 268
= 6170 6171
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
= 6161 6171
imp 6179 89
all 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
imp 6178 6185
imp 6169 6186
+ 394 761
= 6188 1630
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
= 6188 1621
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 1628 6202
imp 6195 6203
all 6204
spec 1617 1 2092
spec 1616 5 6206
spec 6205 17 6207
spec 6187 0 6208
+ 127 70
= 6145 6210
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
= 1574 6162
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
all 6222
imp 6223 89
imp 6178 6224
spec 1640 1 2092
spec 1639 17 6226
spec 6225 5 6227
= 70 394
imp 6229 89
all 6230
imp 6231 89
+ 394 4734
+ 17 3608
= 6233 6234
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
imp 6241 6178
imp 6232 6242
= 268 542
imp 6244 89
all 6245
imp 6246 89
+ 127 5443
+ 17 3634
= 6248 6249
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
imp 6256 1628
imp 6247 6257
all 6258
spec 1650 1 2092
spec 1649 127 6260
spec 6259 17 6261
spec 6243 5 6262
mp 1660 2092 2092
intro 6264
intro 6265
mp 1662 2092 6266
intro 6267
dne 6268
mp 527 2092 2092
intro 6270
intro 6271
mp 1659 6269 6272
intro 6273
dne 6274
mp 527 6263 6275
mp 1596 6276 2092
mp 6217 6228 6277
mp 6160 6209 6278
spec 1653 1 2092
spec 1652 17 6280
mp 1662 2092 3048
intro 6282
dne 6283
mp 446 6281 6284
mp 6152 6279 6285
mp 6142 6144 6286
mp 298 2092 6287
mp 527 2092 6275
imp 1777 446
imp 398 6290
all 6291
imp 6292 89
imp 6232 6293
imp 6294 89
imp 6295 89
imp 1975 6296
mp 6295 2092 2092
intro 6298
intro 6299
mp 6297 2092 6300
intro 6301
dne 6302
mp 6292 2092 2092
intro 6304
intro 6305
mp 6294 6303 6306
intro 6307
dne 6308
spec 6291 1 6309
+ 394 69
= 6311 6135
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
spec 1583 127 6143
= 6311 6153
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
+ 542 163
= 6327 6162
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
= 6327 6171
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
all 6339
imp 6340 89
imp 6178 6341
imp 6334 6342
+ 549 761
= 6344 1630
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
all 6349
imp 6350 89
= 6344 1621
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 1628 6358
imp 6351 6359
all 6360
spec 1616 127 6206
spec 6361 17 6362
spec 6343 0 6363
+ 394 70
= 6145 6365
imp 6366 89
all 6367
imp 6368 89
imp 6369 89
all 6370
imp 6371 89
spec 6225 127 6227
= 5444 6249
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 6380 6178
imp 2954 6381
= 268 549
imp 6383 89
all 6384
imp 6385 89
+ 127 5464
+ 17 3768
= 6387 6388
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 6395 1628
imp 6386 6396
all 6397
spec 1649 142 6260
spec 6398 17 6399
spec 6382 127 6400
mp 398 6401 2092
+ 142 3608
= 6233 6403
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
all 6408
imp 6409 89
+ 542 5443
= 6411 6249
imp 6412 89
all 6413
imp 6414 89
imp 6415 89
all 6416
imp 6417 89
+ 17 5443
+ 542 3634
= 6419 6420
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 6418 6427
+ 17 5464
= 6429 5466
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
imp 6395 6436
all 6437
spec 1640 142 2092
spec 6438 127 6439
spec 6428 17 6440
mp 6410 6441 2092
mp 5440 6402 6442
mp 6372 6373 6443
mp 6326 6364 6444
mp 446 6281 2092
mp 6152 6445 6446
mp 6318 6319 6447
mp 527 6310 6448
mp 398 6449 2092
intro 6450
intro 6451
gen 6452
mp 1665 6289 6453
intro 6454
mp 1668 6288 6455
intro 6456
intro 6457
intro 6458
gen 6459
gen 6460
gen 6461
gen 6462
mp 1677 6133 6463
intro 6464
+ 0 1620
= 1619 6466
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
+ 17 5584
= 6474 1575
imp 6475 89
all 6476
imp 6477 89
spec 6471 0 2092
+ 5 5577
= 6480 6135
spec 6476 1 2092
= 6474 1
= 163 1
+ 0 163
= 1 6485
= 6485 1
+ 0 4314
spec 3 4314 2092
= 6485 2
refl 6135
law 6491
subst 6490 70 4314 4511 6492
subst 6487 6488 4314 6489 6493
subst 6486 6135 4314 6494 6492
subst 6484 4314 6135 6495 4511
subst 4510 70 5 2092 4513
subst 768 70 6135 6496 6497
+ 5 0
add0 5
law 6500
= 6474 25
refl 6480
law 6503
subst 6502 5577 0 5593 6504
subst 6483 6499 5 6501 6505
subst 6483 5 6135 6498 6506
mp 6481 6482 6507
intro 6508
mp 6478 6479 6509
intro 6510
mp 6473 2092 6511
intro 6512
gen 6513
mp 943 2092 6514
intro 6515
dne 6516
intro 6517
gen 6518
gen 6519
mp 1654 6465 6520
intro 6521
+ 127 3608
= 5432 6523
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
+ 142 3634
= 5444 6531
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
+ 542 5464
+ 394 3768
= 6539 6540
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
* 549 378
+ 394 6548
= 6549 6531
imp 6550 89
all 6551
imp 6552 89
spec 6545 69 2092
* 542 69
+ 142 6555
* 542 70
+ 127 6557
= 6556 6558
spec 6551 70 2092
= 6549 1
* 4732 5
+ 142 6562
* 549 127
* 6564 17
+ 394 6565
= 6566 1
+ 394 4732
= 6568 1
= 5432 1
+ 127 4733
* 6564 5
+ 142 6572
= 6573 1
* 17 542
* 1 6575
+ 6576 127
* 549 163
+ 142 6578
= 1 6579
= 6579 1
+ 127 6576
+ 1 142
= 143 6583
spec 15 127 2092
spec 6584 6576 6585
= 6579 143
= 6578 1
* 542 4314
* 549 3191
= 6590 1
* 1 4732
* 5 6564
= 6593 59
* 1 549
= 3634 6595
spec 66 542 2092
spec 6596 17 6597
refl 6592
law 6599
subst 6594 4732 6575 6598 6600
* 1 542
* 6602 17
* 5 549
* 6604 1
* 5 3634
= 6605 6606
spec 85 542 5010
spec 6607 17 6608
* 3608 17
* 5443 127
= 6611 3028
spec 6596 1 6597
refl 6610
law 6614
subst 6612 3608 6602 6613 6615
= 1 6611
* 5443 1
* 549 59
= 6618 6619
* 5464 1
* 720 59
= 6621 6622
all 6623
spec 86 542 2092
spec 6624 1 6625
spec 6620 17 6626
subst 6617 6610 6589 6627 6615
subst 6591 6610 6603 6616 6628
subst 6591 6603 6592 6609 6629
subst 6591 6592 6576 6601 6630
= 6578 3634
refl 6557
law 6633
subst 6632 70 4314 4511 6634
subst 6588 6589 6576 6631 6635
refl 6558
law 6637
subst 6587 6557 6576 6636 6638
subst 6581 6582 6577 6586 6639
subst 6580 6558 6577 6640 6638
= 6573 143
= 6572 1
* 6575 1
* 127 549
* 6645 5
= 6646 1
* 17 6602
* 127 6604
= 6649 1
* 4314 542
spec 5039 542 5040
* 70 542
* 163 549
= 6654 6595
refl 6653
law 6656
subst 6655 70 4314 4511 6657
= 1 6654
spec 4911 542 5050
subst 6659 6653 6648 6660 6657
subst 6650 6653 6651 6658 6661
subst 6650 6651 6576 6652 6662
* 17 3608
* 127 5443
= 6665 268
refl 6664
law 6667
subst 6666 3608 6602 6613 6668
* 6645 1
* 127 3634
= 6670 6671
spec 5048 542 5049
spec 6672 1 6673
subst 6647 6664 6648 6669 6674
subst 6647 6648 6576 6663 6675
= 6572 64
refl 4733
law 6678
subst 6677 4732 6575 6598 6679
subst 6643 6644 6576 6676 6680
refl 6571
law 6682
subst 6642 4733 6576 6681 6683
subst 6574 6582 6577 6586 6684
subst 6574 6577 6558 6641 6685
+ 142 64
= 5432 6687
= 1 6564
refl 4732
law 6690
subst 6689 4732 394 2092 6691
refl 1589
law 6693
subst 6688 394 4732 6692 6694
subst 6570 6571 6558 6686 6695
subst 6569 1589 6558 6696 2092
+ 394 4314
= 6566 6698
refl 6563
law 6700
subst 6699 4732 394 2092 6701
subst 6567 1587 6558 6697 6702
* 5 6575
+ 6704 142
= 1 6566
+ 142 6704
+ 1 394
= 2452 6708
spec 15 142 2092
spec 6709 6704 6710
= 6566 2452
= 6565 1
* 6575 5
* 6645 17
= 6715 1
* 5 542
* 17 6717
* 17 549
* 127 6719
= 6720 1
* 1069 542
= 5032 5055
spec 4912 17 4913
spec 6723 542 6724
* 69 542
* 378 549
= 6727 6595
refl 6726
law 6729
subst 6728 69 1069 3031 6730
= 1 6727
= 1751 4988
spec 5048 5 5049
spec 6733 542 6734
subst 6732 6726 6718 6735 6730
subst 6721 6726 6722 6731 6736
subst 6721 6722 6704 6725 6737
* 17 4734
* 549 17
* 127 6740
= 6741 268
spec 6596 5 6597
refl 6739
law 6744
subst 6742 4734 6717 6743 6745
spec 6672 5 6673
subst 6716 6739 6718 6746 6747
subst 6716 6718 6704 6738 6748
= 6565 4314
refl 6562
law 6751
subst 6750 4732 6575 6598 6752
subst 6713 6714 6704 6749 6753
subst 6712 6562 6704 6754 6701
subst 6567 6707 6705 6711 6755
subst 6706 6563 6705 6756 6701
= 6549 2452
= 6548 1
* 542 1069
* 549 929
= 6761 1
* 5 4732
* 17 6564
= 6764 70
refl 6763
law 6766
subst 6765 4732 6575 6598 6767
* 6717 17
* 6719 1
* 17 3634
= 6770 6771
spec 4912 542 4913
spec 6772 17 6773
* 4734 17
* 6740 127
= 6776 3028
refl 6775
law 6778
subst 6777 4734 6717 6743 6779
= 1 6776
* 6740 1
* 549 70
= 6782 6783
spec 6624 5 6625
spec 6784 17 6785
subst 6781 6775 6760 6786 6779
subst 6762 6775 6769 6780 6787
subst 6762 6769 6763 6774 6788
subst 6762 6763 6704 6768 6789
= 6548 3634
refl 6555
law 6792
subst 6791 69 1069 3031 6793
subst 6759 6760 6704 6790 6794
refl 6556
law 6796
subst 6758 6555 6704 6795 6797
subst 6561 6707 6705 6711 6798
subst 6561 6705 6563 6757 6799
subst 6561 6563 6558 6703 6800
mp 6559 6560 6801
intro 6802
mp 6553 6554 6803
intro 6804
mp 6547 2092 6805
intro 6806
gen 6807
mp 1592 2092 6808
intro 6809
dne 6810
mp 6538 2092 6811
intro 6812
gen 6813
mp 1595 2092 6814
intro 6815
dne 6816
mp 6530 2092 6817
intro 6818
gen 6819
mp 1644 2092 6820
intro 6821
dne 6822
intro 6823
intro 6824
gen 6825
gen 6826
gen 6827
gen 6828
mp 1651 6522 6829
intro 6830
spec 5438 1 2092
= 1621 1619
spec 5426 5 2092
+ 142 4725
= 1 6835
refl 1619
law 6837
subst 6836 1619 1621 2092 6838
mp 6833 6834 6839
intro 6840
mp 5428 6832 6841
intro 6842
mp 5440 2092 6843
intro 6844
gen 6845
mp 1624 2092 6846
intro 6847
dne 6848
mp 5431 2092 6849
intro 6850
gen 6851
mp 1627 2092 6852
intro 6853
dne 6854
intro 6855
gen 6856
gen 6857
gen 6858
mp 1641 6831 6859
intro 6860
= 6233 6523
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
all 6866
imp 6867 89
= 6411 6531
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
+ 549 5464
= 6876 6540
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
all 6881
imp 6882 89
* 896 5
+ 720 6884
* 896 1
+ 542 6886
= 6885 6887
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
all 6892
imp 6893 89
* 720 148
+ 549 6895
= 6896 6540
imp 6897 89
all 6898
imp 6899 89
spec 6892 150 2092
* 549 150
+ 542 6902
* 549 25
+ 142 6904
= 6903 6905
spec 6898 25 2092
= 6896 1
+ 542 6564
+ 6909 5443
* 720 142
+ 549 6911
* 720 17
+ 6912 6913
= 6914 1
+ 394 6740
+ 6916 5443
+ 542 5912
+ 6918 6913
= 6919 1
+ 5444 6740
+ 542 6913
+ 6922 5912
= 6923 1
+ 6531 6740
+ 394 5464
+ 6926 5912
= 6927 1
+ 6719 142
+ 6595 6929
* 720 150
+ 394 6931
= 1 6932
= 6932 1
+ 6595 6719
+ 142 6935
* 5 720
* 127 720
+ 6937 6938
+ 394 6939
= 6940 1
+ 142 6719
+ 6595 6942
+ 394 6938
+ 6937 6944
+ 6937 1
= 6945 6946
spec 6709 6719 6710
refl 6943
law 6949
subst 6947 6942 6929 6948 6950
+ 394 6946
+ 6937 2452
= 6952 6953
+ 542 8
+ 5 3681
= 6955 6956
all 6957
spec 34 142 2092
spec 6958 6595 6959
spec 6954 6719 6960
subst 6941 6943 6930 6951 6961
= 6932 2452
= 6931 1
* 549 42
+ 5 127
* 720 6966
= 6967 1
+ 3634 6740
+ 5464 5912
= 6970 1
+ 6595 6740
+ 6937 5912
= 6973 6946
* 1 720
= 3768 6975
spec 66 549 2092
spec 6976 17 6977
refl 6972
law 6979
subst 6974 6740 6719 6978 6980
+ 1 5912
= 6970 6982
spec 6976 1 6977
refl 6969
law 6985
subst 6983 3634 6595 6984 6986
subst 6971 6972 6935 6981 6987
* 720 8
+ 5464 3768
= 6989 6990
* 896 8
+ 6884 6886
= 6992 6993
all 6994
spec 74 549 2092
spec 6995 1 6996
spec 6991 17 6997
subst 6968 6969 6935 6988 6998
= 6931 3768
+ 1 127
= 128 7001
spec 15 17 2092
spec 7002 1 7003
refl 6904
law 7005
subst 7000 25 42 7004 7006
subst 6964 6965 6935 6999 7007
refl 6905
law 7009
subst 6963 6904 6935 7008 7010
subst 6934 6936 6930 6962 7011
subst 6933 6905 6930 7012 7010
+ 6595 142
+ 7014 6719
+ 6937 394
+ 7016 6938
= 7017 1
+ 7016 1
= 7019 6953
* 17 896
+ 7021 5
+ 7022 1
+ 7021 8
= 7023 7024
all 7025
spec 23 6595 2092
spec 7026 142 7027
spec 7020 6719 7028
subst 7018 6943 6930 6951 7029
+ 7014 6740
+ 7016 5912
= 7032 7019
refl 7031
law 7034
subst 7033 6740 6719 6978 7035
= 6927 6982
= 6926 1
+ 142 6595
spec 6709 6595 6710
= 6926 2452
refl 6531
law 7042
subst 7041 3634 6595 6984 7043
subst 7038 7039 7014 7040 7044
refl 6925
law 7046
subst 7037 6531 7014 7045 7047
subst 6928 7031 7015 7036 7048
subst 6928 7015 6930 7030 7049
subst 6928 6930 6905 7013 7050
= 6923 6982
refl 6921
law 7053
subst 7052 5444 6531 2092 7054
subst 6924 6925 6905 7051 7055
+ 6719 394
+ 6604 7057
= 1 6923
+ 6604 394
+ 7060 6719
* 17 720
+ 7062 542
+ 7063 6938
= 7064 1
+ 394 6719
+ 6604 7066
+ 542 6938
+ 7062 7068
+ 7062 1
= 7069 7070
+ 1 542
= 3681 7072
spec 15 394 2092
spec 7073 6719 7074
refl 7067
law 7076
subst 7071 7066 7057 7075 7077
+ 7063 1
+ 7062 3681
= 7079 7080
* 127 896
+ 7082 5
+ 7083 1
+ 7082 8
= 7084 7085
all 7086
spec 23 6604 2092
spec 7087 394 7088
spec 7081 6719 7089
subst 7065 7067 7058 7078 7090
+ 7060 6740
+ 7063 5912
= 7093 7079
refl 7092
law 7095
subst 7094 6740 6719 6978 7096
= 6922 1
+ 394 6604
spec 7073 6604 7074
= 6922 3681
spec 6976 5 6977
refl 5444
law 7103
subst 7101 5443 6604 7102 7104
subst 7098 7099 7060 7100 7105
subst 7052 5444 7060 7106 7054
subst 6924 7092 7061 7097 7107
subst 6924 7061 7058 7091 7108
subst 7059 6921 7058 7109 7054
+ 7057 6604
+ 6938 542
+ 7112 7062
= 7113 1
+ 6719 7060
+ 6938 7070
+ 6938 1
+ 7062 7117
= 7116 7118
* 142 896
+ 7120 8
+ 7120 1
+ 5 7122
= 7121 7123
all 7124
spec 34 6719 2092
spec 7125 6604 7126
spec 7119 394 7127
+ 6719 7099
+ 542 7062
+ 6938 7130
= 7131 7117
refl 7129
law 7133
subst 7132 7099 7060 7100 7134
+ 7112 1
+ 6938 3681
= 7136 7137
+ 7120 5
+ 7139 1
= 7140 7121
all 7141
spec 23 6719 2092
spec 7142 394 7143
spec 7138 6604 7144
subst 7114 7129 7115 7135 7145
subst 7114 7115 7058 7128 7146
+ 7057 5443
+ 7112 6913
= 7149 7136
refl 7148
law 7151
subst 7150 5443 6604 7102 7152
+ 1 6913
= 6919 7154
= 6918 1
= 6918 3681
refl 6916
law 7158
subst 7157 6740 6719 6978 7159
subst 7156 7066 7057 7075 7160
refl 6917
law 7162
subst 7155 6916 7057 7161 7163
subst 6920 7148 7111 7153 7164
subst 6920 7111 7058 7147 7165
subst 6920 7058 6921 7110 7166
subst 6920 6921 6905 7056 7167
= 6914 7154
refl 6910
law 7170
subst 7169 6909 6916 2092 7171
subst 6915 6917 6905 7168 7172
+ 6645 542
+ 6604 7174
= 1 6914
+ 7174 6604
* 142 720
+ 7178 549
+ 7179 7062
= 7180 1
+ 6604 542
+ 6645 7182
+ 7178 7070
+ 7178 1
+ 7062 7185
= 7184 7186
* 394 896
+ 7188 8
+ 7188 1
+ 5 7190
= 7189 7191
all 7192
spec 34 6645 2092
spec 7193 6604 7194
spec 7187 542 7195
+ 542 6604
+ 6645 7197
+ 549 7062
+ 7178 7199
= 7200 7185
+ 549 1
+ 1 549
= 7202 7203
spec 15 542 2092
spec 7204 6604 7205
refl 7198
law 7207
subst 7201 7197 7182 7206 7208
+ 7179 1
+ 7178 7202
= 7210 7211
+ 7188 5
+ 7213 1
= 7214 7189
all 7215
spec 23 6645 2092
spec 7216 542 7217
spec 7212 6604 7218
subst 7181 7198 7183 7209 7219
subst 7181 7183 7175 7196 7220
+ 7174 5443
+ 7179 6913
= 7223 7210
refl 7222
law 7225
subst 7224 5443 6604 7102 7226
= 6912 1
+ 542 6645
spec 7204 6645 7205
= 6912 7202
spec 6976 127 6977
refl 6909
law 7233
subst 7231 6564 6645 7232 7234
subst 7228 7229 7174 7230 7235
subst 7169 6909 7174 7236 7171
subst 6915 7222 7177 7227 7237
subst 6915 7177 7175 7221 7238
subst 7176 6910 7175 7239 7171
+ 6604 6645
+ 542 7241
+ 7062 7178
+ 549 7243
= 7244 1
+ 6604 7229
+ 549 7178
+ 7062 7247
= 7248 7070
refl 7246
law 7250
subst 7249 7229 7174 7230 7251
+ 549 7070
+ 7062 7202
= 7253 7254
+ 720 8
+ 720 1
+ 5 7257
= 7256 7258
all 7259
spec 34 542 2092
spec 7260 6604 7261
spec 7255 6645 7262
subst 7245 7246 7175 7252 7263
= 6896 7202
= 6895 1
* 549 6966
+ 17 142
* 720 7268
= 7269 1
+ 5443 6564
+ 6913 6911
= 7272 1
+ 6604 6564
+ 7062 6911
= 7275 7070
refl 7274
law 7277
subst 7276 6564 6645 7232 7278
+ 1 6911
= 7272 7280
refl 7271
law 7282
subst 7281 5443 6604 7102 7283
subst 7273 7274 7241 7279 7284
* 720 25
+ 6913 3768
= 7286 7287
spec 6995 5 6996
spec 7288 127 7289
subst 7270 7271 7241 7285 7290
= 6895 3768
spec 6584 5 6585
refl 6902
law 7294
subst 7292 150 6966 7293 7295
subst 7266 7267 7241 7291 7296
refl 6903
law 7298
subst 7265 6902 7241 7297 7299
subst 6908 7242 7175 7264 7300
subst 6908 7175 6910 7240 7301
subst 6908 6910 6905 7173 7302
mp 6906 6907 7303
intro 7304
mp 6900 6901 7305
intro 7306
mp 6894 2092 7307
intro 7308
gen 7309
mp 6534 2092 7310
intro 7311
dne 7312
mp 6883 2092 7313
intro 7314
gen 7315
mp 6537 2092 7316
intro 7317
dne 7318
mp 6875 2092 7319
intro 7320
gen 7321
mp 1592 2092 7322
intro 7323
dne 7324
mp 6868 2092 7325
intro 7326
gen 7327
mp 1595 2092 7328
intro 7329
dne 7330
intro 7331
intro 7332
gen 7333
gen 7334
gen 7335
gen 7336
mp 1618 6861 7337
intro 7338
+ 127 161
= 1620 7340
imp 7341 89
all 7342
imp 7343 89
= 1620 161
imp 7345 89
all 7346
imp 7347 89
+ 142 5
= 1588 7349
imp 7350 89
all 7351
imp 7352 89
= 1588 142
imp 7354 89
all 7355
imp 7356 89
imp 7353 7357
imp 4668 7358
= 3608 18
imp 7360 89
all 7361
imp 7362 89
imp 7363 3621
imp 3612 7364
all 7365
spec 1572 127 2092
spec 7366 17 7367
spec 7359 163 7368
= 163 163
spec 7346 5 2092
refl 163
law 7372
mp 7370 7371 7373
intro 7374
mp 7348 7369 7375
= 268 1574
spec 7342 1 2092
= 761 1
= 1 7340
refl 1574
law 7381
subst 7380 1574 1575 2092 7382
+ 0 761
= 1 7384
= 7384 1
+ 0 3028
spec 3 3028 2092
= 7384 2
refl 1575
law 7390
subst 7389 268 3028 5016 7391
subst 7386 7387 3028 7388 7392
subst 7385 1575 3028 7393 7391
subst 7379 3028 1575 7394 5016
subst 7379 1575 1574 7383 7395
mp 7377 7378 7396
intro 7397
mp 7344 7376 7398
mp 1645 2092 7399
intro 7400
gen 7401
mp 1578 2092 7402
intro 7403
dne 7404
mp 272 2092 7405
intro 7406
gen 7407
mp 1581 2092 7408
intro 7409
dne 7410
intro 7411
gen 7412
gen 7413
mp 1585 7339 7414
intro 7415
+ 5 17
= 268 7417
imp 7418 89
all 7419
imp 7420 89
= 1620 18
imp 7422 89
all 7423
imp 7424 89
imp 7425 2981
imp 3007 7426
= 1588 18
imp 7428 89
all 7429
imp 7430 89
imp 7431 4668
imp 4329 7432
all 7433
spec 1567 17 2092
spec 7434 1 7435
spec 7427 5 7436
mp 1154 7437 2092
spec 5716 1 5717
subst 2981 8 13 7439 2092
mp 7421 7438 7440
intro 7441
intro 7442
gen 7443
gen 7444
gen 7445
mp 1573 7416 7446
intro 7447
+ 127 17
= 1620 7449
imp 7450 89
all 7451
= 1588 127
imp 7453 89
all 7454
imp 7455 89
+ 142 127
+ 7457 1
= 7458 142
imp 7459 89
all 7460
imp 7461 89
spec 102 142 2092
subst 3612 0 17 3172 7463
intro 7464
= 128 0
imp 7466 89
all 7467
imp 7468 89
spec 1480 17 2092
+ 127 142
+ 7471 1
+ 0 142
= 7472 7473
imp 7474 89
all 7475
imp 7476 89
+ 7349 1
+ 0 5
= 7478 7479
imp 7480 89
all 7481
imp 7482 89
= 143 0
imp 7484 89
all 7485
imp 7486 89
imp 7483 7487
+ 505 1
= 7489 18
imp 7490 89
all 7491
imp 7492 89
imp 7493 2456
all 7494
spec 181 17 2092
spec 7495 0 7496
spec 7488 127 7497
= 7458 7473
imp 7499 89
all 7500
imp 7501 89
= 7472 7457
imp 7503 89
all 7504
imp 7505 89
+ 142 394
+ 7507 1
+ 394 142
= 7508 7509
imp 7510 89
all 7511
imp 7512 89
+ 7509 1
= 7514 5
imp 7515 89
all 7516
imp 7517 89
= 7508 5
imp 7519 89
all 7520
imp 7521 89
imp 7518 7522
imp 7513 7523
+ 0 127
+ 394 542
+ 7526 1
= 7527 17
imp 7528 89
all 7529
imp 7530 89
= 7527 5
imp 7532 89
all 7533
imp 7534 89
imp 123 7535
imp 7531 7536
all 7537
+ 17 127
spec 140 7539 2092
spec 7538 7449 7540
spec 7524 7525 7541
= 7539 7449
= 7471 1
imp 7544 7522
spec 125 7539 2092
spec 7545 7449 7546
= 1 7457
spec 6584 17 6585
refl 7449
law 7550
subst 7548 7449 7539 7549 7551
mp 7543 7547 7552
mp 7506 7542 7553
= 143 7473
imp 7555 89
all 7556
imp 7557 89
= 7514 394
imp 7559 89
all 7560
imp 7561 89
imp 2460 7518
imp 7562 7563
+ 542 394
+ 7565 1
= 7566 17
imp 7567 89
all 7568
imp 7569 89
= 7566 5
imp 7571 89
all 7572
imp 7573 89
imp 123 7574
imp 7570 7575
all 7576
spec 140 7449 2092
spec 7577 127 7578
spec 7564 7525 7579
mp 7462 7580 2092
= 127 7525
imp 2673 2460
spec 125 127 2092
spec 7583 7525 7584
= 1 7473
spec 3 127 2092
refl 7525
law 7588
subst 7586 7525 127 7587 7589
mp 7582 7585 7590
mp 7558 7581 7591
mp 7502 7554 7592
mp 7477 7498 7593
mp 7469 7470 7594
mp 780 7465 7595
intro 7596
= 5855 142
imp 7598 89
all 7599
imp 7600 89
= 7458 1586
imp 7602 89
all 7603
imp 7604 89
= 7514 4732
imp 7606 89
all 7607
imp 7608 89
+ 4732 1
= 7610 5
imp 7611 89
all 7612
imp 7613 89
imp 7614 7518
imp 7609 7615
spec 7577 1620 7578
spec 7616 127 7617
= 7449 1620
= 7457 1
imp 7620 7518
spec 125 7449 2092
spec 7621 1620 7622
= 1 1586
refl 1620
law 7625
subst 7624 1620 7449 2092 7626
mp 7619 7623 7627
mp 7605 7618 7628
= 5645 142
imp 7630 89
all 7631
imp 7632 89
= 5855 4725
imp 7634 89
all 7635
imp 7636 89
* 542 127
= 7610 7638
imp 7639 89
all 7640
imp 7641 89
+ 7638 1
= 7643 5
imp 7644 89
all 7645
imp 7646 89
imp 7647 7614
imp 7642 7648
+ 6564 1
= 7650 17
imp 7651 89
all 7652
imp 7653 89
= 7650 5
imp 7655 89
all 7656
imp 7657 89
imp 123 7658
imp 7654 7659
all 7660
spec 140 1620 2092
spec 7661 761 7662
spec 7649 127 7663
= 2452 394
imp 7665 89
all 7666
imp 7667 89
= 3681 542
imp 7669 89
all 7670
imp 7671 89
= 7610 4734
imp 7673 89
all 7674
imp 7675 89
imp 123 7676
imp 7672 7677
= 7202 549
imp 7679 89
all 7680
imp 7681 89
+ 6740 1
= 7683 5443
imp 7684 89
all 7685
imp 7686 89
imp 123 7687
imp 7682 7688
all 7689
= 7257 127
imp 7691 89
all 7692
imp 7693 89
+ 6913 1
= 7695 163
imp 7696 89
all 7697
imp 7698 89
imp 123 7699
imp 7694 7700
all 7701
all 7702
spec 172 142 2092
spec 7703 142 7704
spec 7690 1 7705
spec 7678 5 7706
spec 107 142 2092
mp 7668 7707 7708
imp 302 294
spec 221 5 2092
spec 7710 1 7711
mp 215 7712 2092
mp 219 7709 7713
mp 7637 7664 7714
= 761 127
= 4725 1
imp 7717 7647
spec 125 761 2092
spec 7718 127 7719
mp 7716 7720 2092
mp 7633 7715 7721
mp 7601 7629 7722
mp 7462 7597 7723
mp 7456 2092 7724
intro 7725
= 3608 142
imp 7727 89
all 7728
imp 7729 89
spec 7728 1 2092
= 5424 7457
+ 1 4734
= 7733 6583
= 4734 142
imp 7734 7735
+ 1 6740
= 7737 13
= 6740 5
imp 7738 7739
all 7740
spec 46 1588 2092
spec 7741 127 7742
spec 7736 142 7743
= 6233 1
+ 4725 1588
+ 7638 4734
= 7747 1
* 394 25
* 542 150
= 7750 1
= 7750 3608
refl 7749
law 7753
subst 7752 25 5 2092 7754
subst 7751 1586 7457 2092 7755
= 1 7750
* 542 128
+ 7638 3608
= 7758 7759
* 549 8
+ 5443 3634
= 7761 7762
all 7763
spec 74 394 2092
spec 7764 17 7765
spec 7760 1 7766
subst 7757 7749 7746 7767 7754
subst 7748 7749 7457 7756 7768
= 6233 7733
= 1 7638
refl 4725
law 7772
subst 7771 4725 142 2092 7773
refl 5424
law 7775
subst 7770 142 4725 7774 7776
subst 7745 7746 7457 7769 7777
mp 7732 7744 7778
mp 7453 7731 7779
intro 7780
mp 7730 2092 7781
intro 7782
gen 7783
mp 122 2092 7784
intro 7785
dne 7786
mp 7456 2092 7787
intro 7788
mp 215 7726 7789
intro 7790
dne 7791
mp 7456 2092 7792
intro 7793
gen 7794
mp 7452 2092 7795
intro 7796
dne 7797
mp 3007 2092 7798
intro 7799
gen 7800
mp 271 2092 7801
intro 7802
dne 7803
intro 7804
intro 7805
gen 7806
gen 7807
gen 7808
mp 1568 7448 7809
intro 7810
mp 1543 2092 2092
intro 7812
intro 7813
mp 1545 2092 7814
intro 7815
dne 7816
mp 298 2092 2092
intro 7818
intro 7819
mp 1542 7817 7820
intro 7821
dne 7822
mp 298 2092 7823
mp 1545 2092 3048
intro 7825
dne 7826
mp 446 2092 7827
imp 527 446
imp 398 7829
all 7830
imp 7831 89
imp 1955 7832
imp 7833 89
imp 7834 89
imp 1975 7835
mp 7834 2092 2092
intro 7837
intro 7838
mp 7836 2092 7839
intro 7840
dne 7841
mp 7831 2092 2092
intro 7843
intro 7844
mp 7833 7842 7845
intro 7846
dne 7847
spec 7830 1 7848
mp 527 7849 2092
mp 446 7850 2092
intro 7851
intro 7852
gen 7853
mp 1549 7828 7854
intro 7855
mp 1552 7824 7856
intro 7857
intro 7858
gen 7859
gen 7860
gen 7861
mp 1559 7811 7862
intro 7863
imp 1514 89
all 7865
imp 7866 89
imp 5641 89
all 7868
imp 7869 89
spec 7868 1 2092
imp 791 5641
imp 766 5669
all 7873
imp 5764 5695
all 7875
all 7876
spec 1518 127 2092
spec 7877 17 7878
spec 7874 5 7879
spec 7872 1 7880
mp 822 7881 2092
mp 1514 7871 7882
intro 7883
mp 7870 2092 7884
intro 7885
gen 7886
mp 1493 2092 7887
intro 7888
dne 7889
mp 7867 2092 7890
intro 7891
gen 7892
mp 1496 6054 7893
intro 7894
dne 7895
mp 1535 2092 7896
intro 7897
= 5 5
imp 206 7899
+ 59 17
= 7901 17
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
imp 201 7906
imp 7907 89
imp 259 7908
imp 7909 89
imp 7900 7910
imp 7911 89
spec 1533 5 2092
intro 4235
mp 7900 2092 7914
mp 7909 7915 6120
intro 7916
mp 7912 7913 7917
intro 7918
mp 1535 2092 7919
intro 7920
mp 207 7898 7921
intro 7922
dne 7923
gen 7924
gen 7925
mp 1537 7864 7926
intro 7927
= 246 183
imp 7929 89
all 7930
imp 7931 89
imp 201 259
imp 7932 7933
imp 123 259
imp 255 7935
all 7936
spec 140 51 2092
spec 7937 208 7938
spec 7934 17 7939
imp 112 250
spec 190 0 2092
spec 7941 1 7942
mp 112 7943 6048
mp 250 7940 7944
mp 821 2092 5230
intro 7946
dne 7947
mp 453 7945 7948
mp 523 3170 7949
mp 3165 7950 3172
intro 7951
dne 7952
intro 7953
mp 1502 2092 7954
mp 453 2092 7948
spec 1505 5 2092
mp 821 2092 5779
intro 7958
dne 7959
mp 819 7957 7960
intro 7961
mp 1507 7956 7962
intro 7963
intro 7964
mp 1511 7955 7965
intro 7966
intro 7967
gen 7968
gen 7969
gen 7970
gen 7971
mp 1519 7928 7972
intro 7973
spec 367 1 2092
mp 259 7975 2092
imp 807 89
all 7977
imp 7978 89
imp 5557 89
all 7980
imp 7981 89
subst 1399 5 208 2092 4235
= 7 183
imp 7984 89
all 7985
imp 7986 89
* 183 1
+ 7988 5
= 7989 142
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
imp 7987 7994
imp 7995 89
imp 7996 89
all 7997
spec 330 1 2092
spec 329 17 7999
* 313 5
+ 8001 1
= 8002 394
imp 8003 89
imp 3512 8004
imp 8005 89
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
all 8010
imp 8011 89
+ 598 1
= 8013 542
imp 8014 89
imp 3586 8015
imp 8016 89
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
all 8021
imp 8022 89
spec 8021 1 2092
imp 616 7991
imp 8025 89
spec 8007 5 2092
mp 616 2092 2092
mp 7990 8028 2092
intro 8029
mp 8026 8027 8030
intro 8031
mp 8009 8024 8032
intro 8033
mp 8023 2092 8034
intro 8035
gen 8036
mp 7992 2092 8037
intro 8038
dne 8039
intro 8040
mp 7993 2092 2092
intro 8042
intro 8043
mp 7995 2092 8044
intro 8045
dne 8046
mp 7993 8041 8047
intro 8048
mp 7987 2092 2092
intro 8050
intro 8051
mp 7995 2092 8052
intro 8053
dne 8054
mp 7987 8049 8055
intro 8056
mp 7996 8057 2092
mp 8012 2092 8058
intro 8059
gen 8060
mp 7998 8000 8061
intro 8062
dne 8063
subst 7982 208 5 7983 8064
mp 7979 2092 8065
intro 8066
gen 8067
mp 211 7976 8068
intro 8069
dne 8070
intro 8071
gen 8072
gen 8073
mp 1500 7974 8074
intro 8075
mp 102 2092 4845
spec 92 1 2092
mp 92 2092 8078
intro 2092
intro 8080
gen 8081
mp 1484 8079 8082
intro 8083
mp 1487 8077 8084
intro 8085
gen 8086
mp 1491 8076 8087
intro 8088
spec 229 1 2092
spec 228 0 8090
mp 1479 8091 2092
mp 112 8092 6048
intro 8093
gen 8094
mp 1481 8089 8095
intro 8096
spec 4227 1 4228
mp 1210 2092 3064
intro 8099
dne 8100
mp 1120 8098 8101
subst 1205 1 51 2092 6115
mp 4225 8102 8103
intro 8104
spec 1472 1 2092
mp 1471 8106 2092
mp 1203 8105 8107
intro 8108
intro 8109
gen 8110
mp 1476 8097 8111
intro 8112
spec 1466 1 2092
spec 1465 51 8114
mp 1471 8115 2092
mp 97 8116 4541
intro 8117
gen 8118
mp 1473 8113 8119
intro 8120
imp 294 768
imp 136 8122
spec 229 5 2092
spec 8123 1 8124
imp 207 136
imp 1154 8126
spec 1347 5 2092
spec 8127 1 8128
mp 944 8129 2092
mp 207 8130 2092
mp 123 8125 8131
spec 1347 1 2092
spec 1346 5 8133
mp 298 8134 2092
mp 1340 8135 2092
mp 219 8132 8136
mp 119 2092 8137
intro 8138
subst 119 0 5 4839 2092
intro 8140
= 48 17
imp 8142 89
all 8143
imp 8144 89
spec 1338 5 2092
subst 446 1 0 2092 2092
mp 8145 8146 8147
mp 781 8141 8148
subst 1205 1 5 8149 6115
mp 119 2092 8150
intro 8151
mp 207 8139 8152
intro 8153
dne 8154
mp 119 2092 8155
intro 8156
subst 768 0 1 6116 2092
intro 8158
spec 1338 1 2092
subst 298 5 0 2092 2092
mp 1337 8160 8161
mp 206 8159 8162
mp 119 2092 8163
intro 8164
mp 1340 8157 8165
intro 8166
dne 8167
intro 8168
intro 8169
gen 8170
gen 8171
mp 1467 8121 8172
intro 8173
spec 1453 1 2092
mp 1450 2092 2092
intro 8176
intro 8177
mp 1452 8175 8178
intro 8179
dne 8180
imp 1154 944
imp 1955 8182
spec 1157 5 2984
spec 8183 17 8184
mp 298 8185 2092
mp 1955 8186 2092
mp 446 3118 8187
intro 8188
intro 8189
intro 8190
gen 8191
mp 1445 3062 8192
intro 8193
mp 1448 8181 8194
intro 8195
mp 1417 2092 2092
intro 8197
intro 8198
mp 1456 2092 8199
intro 8200
dne 8201
mp 1417 8196 8202
intro 8203
mp 1456 2092 7820
intro 8205
dne 8206
mp 298 8204 8207
intro 8208
mp 1457 2092 2092
intro 8210
intro 8211
mp 1459 2092 8212
intro 8213
dne 8214
mp 1457 8209 8215
intro 8216
mp 1459 2092 3064
intro 8218
dne 8219
mp 1120 8217 8220
intro 8221
mp 1460 8222 2092
intro 8223
gen 8224
gen 8225
mp 1463 8174 8226
intro 8227
mp 1120 2092 8101
spec 1225 1 2092
spec 1224 5 8230
mp 298 8231 2092
mp 1120 8232 2092
mp 409 8233 2092
mp 1405 8234 2092
intro 8235
intro 8236
intro 8237
gen 8238
mp 1445 8229 8239
intro 8240
intro 8241
mp 1449 2092 8242
spec 1359 1 2092
mp 1120 8244 2092
mp 1212 8245 2092
spec 1429 1 2092
mp 1120 8247 2092
mp 409 8248 2092
mp 298 8249 2092
intro 8250
mp 409 2092 2092
intro 8252
intro 8253
mp 1350 2092 8254
intro 8255
dne 8256
mp 409 8251 8257
intro 8258
mp 1350 2092 3064
intro 8260
dne 8261
mp 1120 8259 8262
intro 8263
mp 1351 2092 2092
intro 8265
intro 8266
mp 1353 2092 8267
intro 8268
dne 8269
mp 1351 8264 8270
intro 8271
mp 1353 2092 7820
intro 8273
dne 8274
mp 298 8272 8275
intro 8276
mp 1354 8277 2092
mp 89 2092 8278
intro 8279
gen 8280
mp 1356 8246 8281
intro 8282
dne 8283
intro 8284
dne 8285
intro 8286
mp 1445 2092 2092
intro 8288
intro 8289
mp 1447 2092 8290
intro 8291
dne 8292
mp 1445 8287 8293
intro 8294
mp 1447 2092 3064
intro 8296
dne 8297
mp 1120 8295 8298
intro 8299
mp 1448 8300 2092
intro 8301
mp 1450 8243 8302
intro 8303
gen 8304
mp 1454 8228 8305
intro 8306
mp 1427 2092 4242
spec 1224 17 8230
mp 446 8309 2092
mp 1120 8310 2092
mp 453 8311 2092
= 695 1361
imp 8313 89
all 8314
imp 8315 89
= 592 369
imp 8317 89
all 8318
imp 8319 89
imp 409 1976
imp 1120 8321
all 8322
imp 4285 89
imp 8323 8324
imp 8320 8325
imp 1120 8326
imp 4282 8327
spec 1422 17 2092
spec 8328 5 8329
mp 1861 8330 2092
mp 1221 8331 2092
mp 8316 8332 2092
mp 1959 8333 2092
mp 1867 8312 8334
intro 8335
intro 8336
intro 8337
gen 8338
mp 1430 8308 8339
intro 8340
mp 1433 3096 8341
intro 8342
intro 8343
intro 8344
intro 8345
intro 8346
gen 8347
gen 8348
mp 1442 8307 8349
intro 8350
= 246 845
imp 8352 89
all 8353
imp 8354 89
imp 1120 259
imp 8355 8356
spec 7937 845 7938
spec 8357 1 8358
spec 117 51 2092
mp 8355 8359 8360
mp 1120 8361 2092
mp 259 7975 8362
imp 219 1956
imp 1120 8364
all 8365
= 592 1243
imp 8367 89
all 8368
imp 8369 89
imp 219 1976
imp 1120 8371
all 8372
imp 8373 8324
imp 8370 8374
imp 4282 8375
spec 1409 17 2092
spec 8376 1 8377
mp 1861 8378 2092
subst 8320 5 208 2092 2092
mp 1374 8379 8380
imp 786 1976
imp 1120 8382
spec 8383 1 2092
mp 1120 8384 2092
subst 1501 17 6 2092 2899
spec 190 1 2092
spec 189 5 8387
mp 219 8388 2092
subst 201 6 17 8386 8389
mp 453 8385 8390
intro 8391
intro 8392
gen 8393
mp 8366 8381 8394
mp 1867 2092 8395
intro 8396
gen 8397
mp 211 8363 8398
intro 8399
dne 8400
intro 8401
intro 8402
intro 8403
intro 8404
gen 8405
gen 8406
mp 1423 8351 8407
intro 8408
= 1249 142
imp 8410 89
all 8411
imp 8412 89
imp 8370 89
imp 8413 8414
imp 8415 89
imp 8416 123
all 8417
imp 8418 1170
imp 1120 8419
all 8420
imp 8421 89
imp 1221 8422
imp 8423 89
imp 1405 8424
imp 8424 1405
imp 8426 89
imp 8425 8427
spec 1394 5 2092
mp 8426 2092 2092
intro 8430
intro 8431
mp 8428 8429 8432
intro 8433
dne 8434
imp 294 1956
imp 1120 8436
spec 8437 1 2092
mp 1120 8438 2092
imp 4068 89
imp 8440 294
spec 1162 5 2092
spec 8441 1 8442
imp 8416 89
all 8444
spec 1289 17 2092
= 592 142
imp 8447 89
all 8448
imp 8449 89
spec 196 127 2092
* 313 313
+ 8452 1
= 8453 142
imp 8454 89
all 8455
imp 8456 89
= 592 8452
imp 8458 89
all 8459
imp 8460 89
* 591 591
= 2173 8462
imp 8463 89
all 8464
imp 8465 89
+ 8462 1
= 8467 5
imp 8468 89
all 8469
imp 8470 89
imp 8471 2372
imp 8466 8472
= 2212 17
imp 8474 89
all 8475
imp 8476 89
imp 123 2618
imp 8477 8478
all 8479
* 183 183
spec 140 313 2092
spec 8480 8481 8482
spec 8473 127 8483
mp 8461 8484 2092
= 8453 369
imp 8486 89
all 8487
imp 8488 89
= 8467 1361
imp 8490 89
all 8491
imp 8492 89
= 1362 5
imp 8494 89
all 8495
imp 8496 89
imp 8497 8471
imp 8493 8498
* 593 593
+ 8500 1
= 8501 17
imp 8502 89
all 8503
imp 8504 89
= 8501 5
imp 8506 89
all 8507
imp 8508 89
imp 123 8509
imp 8505 8510
all 8511
* 1 1
spec 140 8481 2092
spec 8512 8513 8514
spec 8499 127 8515
= 592 17
imp 8517 89
all 8518
imp 8519 89
= 8467 69
imp 8521 89
all 8522
imp 8523 89
imp 2362 8524
imp 8520 8525
= 2173 127
imp 8527 89
all 8528
imp 8529 89
* 593 17
+ 8531 1
= 8532 163
imp 8533 89
all 8534
imp 8535 89
imp 123 8536
imp 8530 8537
all 8538
= 2212 127
imp 8540 89
all 8541
imp 8542 89
* 2211 17
+ 8544 1
= 8545 163
imp 8546 89
all 8547
imp 8548 89
imp 123 8549
imp 8543 8550
all 8551
all 8552
spec 172 183 2092
spec 8553 1 8554
spec 8539 183 8555
spec 8526 1 8556
imp 136 2362
imp 1294 8558
spec 2375 5 2376
spec 8559 1 8560
mp 4064 8561 2092
= 1249 394
imp 8563 89
all 8564
imp 8565 89
= 2173 1243
imp 8567 89
all 8568
imp 8569 89
imp 8570 89
imp 8566 8571
imp 8572 89
imp 8573 136
spec 8574 1 2092
mp 8416 8575 2092
mp 123 8562 8576
mp 4068 8557 8577
mp 4068 8578 8577
mp 8489 8516 8579
mp 8413 2092 2092
intro 8581
intro 8582
mp 8415 2092 8583
intro 8584
dne 8585
mp 8413 8580 8586
mp 8457 8485 8587
mp 8450 8451 8588
mp 89 2092 8589
intro 8590
gen 8591
mp 8445 8446 8592
intro 8593
dne 8594
intro 8595
mp 1160 8443 8596
mp 219 8439 8597
mp 446 8598 2092
intro 8599
intro 8600
intro 8601
gen 8602
mp 8421 3096 8603
intro 8604
mp 8424 8435 8605
intro 8606
intro 8607
intro 8608
gen 8609
gen 8610
mp 1410 8409 8611
intro 8612
imp 1377 89
all 8614
spec 1289 5 2092
imp 4068 1212
imp 1861 8617
imp 1154 8618
spec 1225 5 2092
spec 8619 17 8620
mp 1955 8621 2092
mp 1221 8622 2092
= 695 183
imp 8624 89
all 8625
imp 8626 89
imp 201 4068
imp 8627 8628
imp 123 2362
imp 8520 8630
all 8631
spec 140 6 2092
spec 8632 208 8633
spec 8629 17 8634
= 695 6
imp 8636 89
all 8637
imp 8638 89
imp 136 8639
spec 190 5 2092
spec 8640 1 8641
imp 8416 136
spec 8643 1 2092
mp 1377 8644 2092
mp 123 8642 8645
mp 188 8635 8646
imp 8416 786
spec 1319 17 2092
mp 1861 2092 2092
intro 8650
intro 8651
mp 1866 2092 8652
intro 8653
dne 8654
mp 1861 8649 8655
spec 8648 1 8656
mp 1377 8657 2092
mp 453 8647 8658
mp 5604 8623 8659
mp 1867 8660 2092
mp 89 2092 8661
intro 8662
gen 8663
mp 8615 8616 8664
intro 8665
dne 8666
intro 8667
intro 8668
intro 8669
gen 8670
mp 1386 8229 8671
intro 8672
intro 8673
mp 1390 2092 8674
imp 8573 123
all 8676
imp 8677 1956
imp 1120 8678
spec 8679 1 2092
imp 4226 1120
imp 259 8681
spec 225 51 2092
spec 8682 1 8683
spec 1343 1 2092
spec 1342 17 8685
= 64 17
spec 444 5 2092
subst 3851 59 17 2092 4320
mp 8687 8688 8689
intro 8690
mp 446 8686 8691
spec 8357 17 8358
mp 8355 8693 8360
mp 1861 8694 2092
mp 523 3170 8695
mp 3165 8696 3172
intro 8697
mp 1760 8692 8698
mp 206 8699 6050
intro 8700
mp 3167 6049 8701
mp 259 8684 8702
imp 4068 769
spec 204 5 2092
spec 8704 17 8705
mp 5604 8706 2092
spec 53 5 2092
subst 1424 51 1 8103 8708
subst 4313 59 5 8709 4319
subst 768 59 17 2092 8710
mp 1714 8707 8711
intro 8712
refl 51
law 8714
subst 1203 51 1 2092 8715
mp 1203 8713 8716
intro 8717
mp 4226 8703 8718
mp 1120 8680 8719
= 1362 142
imp 8721 89
all 8722
imp 8723 89
* 127 127
+ 8725 1
= 8726 394
imp 8727 89
all 8728
imp 8729 89
imp 8730 8574
= 1362 542
imp 8732 89
all 8733
imp 8734 89
= 1249 542
imp 8736 89
all 8737
imp 8738 89
= 2212 1243
imp 8740 89
all 8741
imp 8742 89
imp 8743 89
imp 8739 8744
imp 8745 89
imp 8746 123
imp 8735 8747
all 8748
spec 1381 127 2092
spec 8749 5 8750
spec 8731 1 8751
all 789
imp 8753 89
= 1362 378
imp 8755 89
all 8756
imp 8757 89
= 8726 751
imp 8759 89
all 8760
imp 8761 89
= 5743 5
imp 8763 89
all 8764
imp 8765 89
= 8726 5
imp 8767 89
all 8768
imp 8769 89
imp 8766 8770
imp 8762 8771
* 142 142
+ 8773 1
= 8774 17
imp 8775 89
all 8776
imp 8777 89
= 8774 5
imp 8779 89
all 8780
imp 8781 89
imp 123 8782
imp 8778 8783
all 8784
spec 140 369 2092
spec 8785 69 8786
spec 8772 127 8787
= 128 142
imp 8789 89
all 8790
imp 8791 89
= 8726 761
imp 8793 89
all 8794
imp 8795 89
imp 136 8796
imp 8792 8797
= 162 1586
imp 8799 89
all 8800
imp 8801 89
imp 123 8802
imp 2672 8803
all 8804
= 2452 127
imp 8806 89
all 8807
imp 8808 89
= 5645 163
imp 8810 89
all 8811
imp 8812 89
imp 123 8813
imp 8809 8814
all 8815
all 8816
spec 172 5 2092
spec 8817 17 8818
spec 8805 5 8819
spec 8798 5 8820
imp 132 89
imp 665 89
imp 8823 393
spec 221 17 2092
spec 8824 5 8825
mp 8822 8826 2092
mp 405 8821 8827
mp 5091 8828 5113
mp 8758 8788 8829
imp 2990 8766
spec 125 69 2092
spec 8831 127 8832
mp 2988 8833 2092
mp 8754 8830 8834
mp 8724 8752 8835
mp 8416 8836 2092
intro 8837
gen 8838
mp 8418 8720 8839
mp 446 8840 8691
mp 89 2092 8841
intro 8842
all 8643
spec 8679 5 2092
mp 1221 8845 2092
= 8726 142
imp 8847 89
all 8848
imp 8849 89
= 8774 394
imp 8851 89
all 8852
imp 8853 89
imp 8573 665
imp 8854 8855
spec 8749 17 8750
spec 8856 1 8857
= 8726 378
imp 8859 89
all 8860
imp 8861 89
= 8774 751
imp 8863 89
all 8864
imp 8865 89
imp 8766 8782
imp 8866 8867
* 394 394
+ 8869 1
= 8870 17
imp 8871 89
all 8872
imp 8873 89
= 8870 5
imp 8875 89
all 8876
imp 8877 89
imp 123 8878
imp 8874 8879
all 8880
spec 140 1361 2092
spec 8881 69 8882
spec 8868 127 8883
= 143 142
imp 8885 89
all 8886
imp 8887 89
= 8774 761
imp 8889 89
all 8890
imp 8891 89
imp 665 8892
imp 8888 8893
= 5645 1586
imp 8895 89
all 8896
imp 8897 89
imp 123 8898
imp 7668 8899
all 8900
= 3681 127
imp 8902 89
all 8903
imp 8904 89
= 7610 163
imp 8906 89
all 8907
imp 8908 89
imp 123 8909
imp 8905 8910
all 8911
all 8912
spec 172 17 2092
spec 8913 17 8914
spec 8901 17 8915
spec 8894 5 8916
mp 3286 8917 3288
mp 132 8918 2092
mp 8862 8884 8919
mp 8754 8920 8834
mp 8850 8858 8921
mp 8416 8922 2092
intro 8923
gen 8924
mp 8844 8846 8925
mp 1955 8926 2092
mp 89 2092 8927
intro 8928
mp 215 8843 8929
intro 8930
dne 8931
mp 89 2092 8932
intro 8933
gen 8934
mp 297 2092 8935
intro 8936
dne 8937
intro 8938
mp 409 8939 8257
intro 8940
mp 1120 8941 8262
intro 8942
mp 1351 8943 8270
intro 8944
mp 298 8945 8275
intro 8946
mp 1354 8947 2092
mp 89 2092 8948
intro 8949
gen 8950
mp 1356 8246 8951
intro 8952
dne 8953
intro 8954
dne 8955
intro 8956
mp 1386 2092 2092
intro 8958
intro 8959
mp 1388 2092 8960
intro 8961
dne 8962
mp 1386 8957 8963
intro 8964
mp 1388 2092 3064
intro 8966
dne 8967
mp 1120 8965 8968
intro 8969
mp 1389 8970 2092
intro 8971
mp 1391 8675 8972
intro 8973
gen 8974
mp 1395 8613 8975
intro 8976
+ 1243 1
= 8978 127
imp 8979 89
all 8980
imp 8981 89
= 592 8481
imp 8983 89
all 8984
imp 8985 89
+ 8481 1
= 8987 5
imp 8988 89
all 8989
imp 8990 89
imp 8991 2362
imp 8986 8992
* 208 208
spec 2375 8994 2376
spec 8993 17 8995
mp 1374 2092 2092
intro 8997
intro 8998
mp 1376 2092 8999
intro 9000
dne 9001
mp 1374 8996 9002
= 8978 1361
imp 9004 89
all 9005
imp 9006 89
= 8987 8725
imp 9008 89
all 9009
imp 9010 89
imp 8770 8991
imp 9011 9012
= 8453 17
imp 9014 89
all 9015
imp 9016 89
= 8453 5
imp 9018 89
all 9019
imp 9020 89
imp 123 9021
imp 9017 9022
all 9023
spec 140 8994 2092
spec 9024 369 9025
spec 9013 17 9026
= 8987 163
imp 9028 89
all 9029
imp 9030 89
imp 201 9031
imp 5604 9032
* 313 17
+ 9034 1
= 9035 761
imp 9036 89
all 9037
imp 9038 89
imp 123 9039
imp 2134 9040
all 9041
* 591 17
+ 9043 1
= 9044 163
imp 9045 89
all 9046
imp 9047 89
imp 123 9048
imp 1294 9049
all 9050
all 9051
spec 172 208 2092
spec 9052 5 9053
spec 9042 208 9054
spec 9033 5 9055
mp 409 9056 2092
mp 409 9057 2092
mp 9007 9027 9058
mp 1366 9059 2092
mp 8982 9003 9060
mp 2349 2350 9061
intro 9062
mp 1349 3115 9063
intro 9064
intro 9065
gen 9066
gen 9067
gen 9068
mp 1382 8977 9069
intro 9070
spec 1332 1 2092
mp 1120 9072 2092
mp 1212 9073 2092
imp 453 89
imp 1120 9075
imp 9076 89
imp 9077 89
imp 446 9078
imp 9079 89
imp 9080 89
all 9081
imp 9082 89
spec 9081 1 2092
spec 1342 5 8685
mp 298 9085 2092
= 0 5
spec 3168 5 3169
spec 8357 5 8358
mp 8355 9089 8360
mp 1221 9090 2092
mp 255 9088 9091
mp 9087 9092 4839
intro 9093
mp 1340 9086 9094
mp 206 9095 6050
intro 9096
mp 3167 6049 9097
mp 259 8684 9098
mp 1203 2092 8716
intro 9100
mp 4226 9099 9101
mp 1120 2092 9102
spec 225 1 2092
spec 224 5 9104
mp 1340 8135 9094
mp 219 9105 9106
mp 1321 9107 2092
mp 409 9103 9108
intro 9109
mp 1351 7818 9110
intro 9111
mp 1354 9084 9112
intro 9113
intro 9114
mp 1321 2092 2092
intro 9116
intro 9117
mp 1323 2092 9118
intro 9119
dne 9120
mp 1321 9115 9121
intro 9122
mp 1204 2092 2092
intro 9124
intro 9125
mp 1323 2092 9126
intro 9127
dne 9128
mp 1204 9123 9129
intro 9130
mp 1324 2092 2092
intro 9132
intro 9133
mp 1326 2092 9134
intro 9135
dne 9136
mp 1324 9131 9137
intro 9138
mp 1326 2092 7820
intro 9140
dne 9141
mp 298 9139 9142
intro 9143
mp 1327 9144 2092
mp 9083 2092 9145
intro 9146
gen 9147
mp 1329 9074 9148
intro 9149
dne 9150
intro 9151
intro 9152
gen 9153
mp 1360 9071 9154
intro 9155
all 829
imp 9157 89
= 128 163
imp 9159 89
all 9160
imp 9161 89
= 143 161
imp 9163 89
all 9164
imp 9165 89
= 162 5
imp 9167 89
all 9168
imp 9169 89
imp 9170 665
imp 9166 9171
spec 2463 70 2464
spec 9172 5 9173
= 143 761
imp 9175 89
all 9176
imp 9177 89
imp 259 9178
spec 289 17 2092
spec 9179 1 9180
mp 259 9181 6053
mp 9162 9174 9182
imp 6484 9170
spec 125 70 2092
spec 9184 5 9185
mp 839 9186 2092
mp 9158 9183 9187
intro 9188
= 163 268
subst 9190 1 0 2092 4513
subst 6484 5577 0 5593 9191
subst 768 70 0 9192 6497
mp 781 2092 9193
intro 9194
mp 207 9189 9195
mp 132 2092 9196
intro 9197
gen 9198
mp 943 2092 9199
intro 9200
dne 9201
intro 9202
intro 9203
gen 9204
gen 9205
mp 1348 9156 9206
intro 9207
mp 206 2092 8162
intro 9209
intro 9210
intro 9211
gen 9212
gen 9213
mp 1344 9208 9214
intro 9215
spec 49 1 2092
= 1 5795
refl 48
law 9219
subst 9218 48 5 2092 9220
subst 768 48 0 9217 9221
mp 781 2092 9222
intro 9223
gen 9224
mp 1336 2092 9225
intro 9226
dne 9227
intro 9228
gen 9229
mp 1339 9216 9230
intro 9231
imp 1399 89
imp 9233 89
imp 1204 9234
imp 9235 89
imp 9236 89
imp 446 9237
imp 9238 89
imp 9239 89
all 9240
imp 9241 89
spec 9240 1 2092
mp 1321 9124 2092
intro 9244
mp 1324 7818 9245
intro 9246
mp 1327 9243 9247
intro 9248
mp 9242 2092 9249
intro 9250
dne 9251
intro 9252
intro 9253
gen 9254
mp 1208 3062 9255
intro 9256
mp 1211 2092 9257
intro 9258
dne 9259
intro 9260
intro 9261
gen 9262
mp 1333 9232 9263
intro 9264
imp 1377 453
imp 1861 9266
spec 1316 5 2092
spec 9267 1 9268
mp 1221 9269 2092
mp 1268 9270 2092
intro 9271
gen 9272
intro 9273
gen 9274
mp 1320 9265 9275
intro 9276
imp 302 453
spec 589 5 2092
spec 9278 1 9279
= 184 17
imp 9281 89
all 9282
imp 9283 89
spec 196 5 2092
= 1362 17
imp 9286 89
all 9287
imp 9288 89
= 184 1361
imp 9290 89
all 9291
imp 9292 89
= 695 8725
imp 9294 89
all 9295
imp 9296 89
imp 8770 4068
imp 9297 9298
spec 8632 369 8633
spec 9299 5 9300
spec 1312 5 2092
mp 1221 9302 2092
mp 9293 9301 9303
= 1362 369
imp 9305 89
all 9306
imp 9307 89
= 8726 1361
imp 9309 89
all 9310
imp 9311 89
imp 8497 8770
imp 9312 9313
spec 8785 8513 8786
spec 9314 5 9315
= 8726 69
imp 9317 89
all 9318
imp 9319 89
imp 136 9320
imp 132 9321
spec 8817 1 8818
spec 170 5 9323
spec 9322 1 9324
mp 123 9325 2092
mp 123 9326 2092
mp 9308 9316 9327
mp 1261 2092 2092
intro 9329
intro 9330
mp 1267 2092 9331
intro 9332
dne 9333
mp 1261 9328 9334
mp 9289 9304 9335
mp 9284 9285 9336
intro 9337
mp 215 9280 9338
intro 9339
intro 9340
gen 9341
gen 9342
mp 1317 9277 9343
intro 9344
* 51 5
s 9346
+ 9347 1
= 9348 369
imp 9349 89
all 9350
imp 9351 89
= 7 9347
imp 9353 89
all 9354
imp 9355 89
* 51 17
s 9357
= 184 9358
imp 9359 89
all 9360
imp 9361 89
+ 9358 1
= 9363 5
imp 9364 89
all 9365
imp 9366 89
imp 9367 201
imp 9362 9368
s 55
spec 4071 9370 4072
spec 9369 8513 9371
= 208 9370
= 6 1
imp 9374 201
spec 125 208 2092
spec 9375 9370 9376
= 1 9347
= 9347 1
+ 1 51
spec 15 1 2092
spec 14 51 9381
+ 5 51
= 1 9383
= 9383 1
+ 1 0
s 9386
s 6499
= 9388 208
add0 1
law 9390
refl 9387
law 9392
subst 9389 9386 1 9391 9393
addS 1 0
law 9395
subst 9385 9387 208 9394 9396
refl 9380
law 9398
subst 9384 9380 208 9397 9399
= 9347 208
spec 56 1 2092
refl 9370
law 9403
subst 9401 55 1 9402 9404
subst 9379 208 9380 9400 9405
subst 9379 9380 246 9382 9406
subst 9378 9370 246 9407 9404
subst 9374 9380 246 9382 9400
subst 9374 246 9370 9408 9409
mp 9373 9377 9410
mp 9356 9372 9411
= 9363 1361
imp 9413 89
all 9414
imp 9415 89
imp 8497 9367
imp 9416 9417
* 51 127
s 9419
+ 9420 1
= 9421 17
imp 9422 89
all 9423
imp 9424 89
= 9421 5
imp 9426 89
all 9427
imp 9428 89
imp 123 9429
imp 9425 9430
all 9431
spec 140 9370 2092
spec 9432 8513 9433
spec 9418 8513 9434
= 9363 69
imp 9436 89
all 9437
imp 9438 89
imp 123 9439
imp 255 9440
imp 1221 9441
= 9363 163
imp 9443 89
all 9444
imp 9445 89
imp 123 9446
imp 255 9447
imp 1861 9448
all 9449
all 9450
spec 1306 51 2092
spec 9451 1 9452
spec 9450 1 9453
spec 9442 1 9454
mp 1120 9455 2092
mp 259 9456 8362
spec 107 1 2092
mp 107 9457 9458
mp 9352 9435 9459
= 8513 8513
= 369 1
imp 9462 8497
spec 125 8513 2092
spec 9463 8513 9464
refl 8513
law 9466
mp 9461 9465 9467
mp 1253 9460 9468
mp 9352 9412 9469
intro 9470
gen 9471
mp 1313 9345 9472
intro 9473
= 1296 9043
imp 9475 89
all 9476
imp 9477 89
s 4875
+ 9479 1
* 593 127
= 9480 9481
imp 9482 89
all 9483
imp 9484 89
+ 9481 1
= 9486 5
imp 9487 89
all 9488
imp 9489 89
= 9480 5
imp 9491 89
all 9492
imp 9493 89
imp 9490 9494
imp 9485 9495
* 542 142
s 9497
+ 9498 1
= 9499 17
imp 9500 89
all 9501
imp 9502 89
= 9499 5
imp 9504 89
all 9505
imp 9506 89
imp 123 9507
imp 9503 9508
all 9509
s 163
spec 140 9511 2092
spec 9510 8001 9512
spec 9496 70 9513
+ 161 51
+ 9515 1
= 9516 9043
imp 9517 89
all 9518
imp 9519 89
= 1296 9515
imp 9521 89
all 9522
imp 9523 89
+ 4875 51
= 9480 9525
imp 9526 89
all 9527
imp 9528 89
+ 9525 1
= 9530 5
imp 9531 89
all 9532
imp 9533 89
imp 9534 9494
imp 9529 9535
+ 163 51
spec 9510 9537 9512
spec 9536 8001 9538
= 9511 9537
= 1295 1
imp 9541 9494
spec 125 9511 2092
spec 9542 9537 9543
+ 51 3191
= 1 9515
= 9515 1
+ 3191 51
+ 945 1
+ 1 945
= 9549 9550
spec 15 3191 2092
spec 9551 51 9552
= 9515 9380
refl 9537
law 9555
subst 9554 163 3191 3196 9556
subst 9547 9548 9545 9553 9557
subst 9546 9537 9545 9558 9556
+ 945 51
= 1 9560
= 9560 1
+ 3191 0
s 9563
+ 945 0
s 9565
= 9566 208
add0 3191
law 9568
refl 9564
law 9570
subst 9567 9563 3191 9569 9571
addS 3191 0
law 9573
subst 9562 9564 3943 9572 9574
refl 9548
law 9576
subst 9561 9548 3943 9575 9577
= 1295 208
refl 9511
law 9580
subst 9579 163 3191 3196 9581
subst 9541 3943 9548 9578 9582
subst 9541 9548 9545 9553 9583
subst 9541 9545 9537 9559 9584
mp 9540 9544 9585
mp 9524 9539 9586
+ 161 17
+ 9588 1
= 9589 9043
imp 9590 89
all 9591
imp 9592 89
= 9516 9588
imp 9594 89
all 9595
imp 9596 89
+ 4875 127
= 9530 9598
imp 9599 89
all 9600
imp 9601 89
+ 9598 1
= 9603 5
imp 9604 89
all 9605
imp 9606 89
imp 9607 9534
imp 9602 9608
+ 9497 51
+ 9610 1
= 9611 17
imp 9612 89
all 9613
imp 9614 89
= 9611 5
imp 9616 89
all 9617
imp 9618 89
imp 123 9619
imp 9615 9620
all 9621
+ 163 5
spec 140 9537 2092
spec 9622 9623 9624
spec 9609 8001 9625
= 162 161
imp 9627 89
all 9628
imp 9629 89
+ 4875 1
= 9631 4875
imp 9632 89
all 9633
imp 9634 89
+ 4875 5
= 9530 9636
imp 9637 89
all 9638
imp 9639 89
imp 259 9640
imp 9635 9641
+ 9497 1
= 9643 9497
imp 9644 89
all 9645
imp 9646 89
+ 9497 17
+ 9648 1
+ 9497 5
= 9649 9650
imp 9651 89
all 9652
imp 9653 89
imp 123 9654
imp 9647 9655
all 9656
* 549 394
+ 9658 1
= 9659 127
imp 9660 89
all 9661
imp 9662 89
+ 9658 17
+ 9664 1
= 9665 150
imp 9666 89
all 9667
imp 9668 89
imp 123 9669
imp 9663 9670
all 9671
all 9672
spec 159 163 2092
spec 9673 163 9674
spec 9657 51 9675
spec 9642 5 9676
spec 107 163 2092
mp 9630 9677 9678
mp 255 9679 2092
mp 9597 9626 9680
= 9623 8001
= 9588 1
imp 9683 9607
spec 125 9623 2092
spec 9684 8001 9685
+ 5 3191
= 1 9043
= 9043 1
+ 51 127
* 9690 5
+ 51 142
* 9692 17
= 9693 1
+ 9346 163
+ 9357 161
= 9696 1
+ 5 163
+ 17 161
= 9699 25
refl 9698
law 9701
subst 9700 163 3191 3196 9702
+ 1 161
= 9696 9704
spec 56 5 2092
refl 9695
law 9707
subst 9705 9346 5 9706 9708
subst 9697 9698 9687 9703 9709
* 9692 1
+ 55 1620
= 9711 9712
+ 51 5
* 9714 1
+ 55 59
= 9715 9716
all 9717
spec 80 51 2092
spec 9718 127 9719
spec 9713 5 9720
subst 9694 9695 9687 9710 9721
= 9043 4314
= 591 1
+ 127 51
spec 6584 51 6585
+ 142 51
= 1 9727
= 9727 1
s 5588
+ 142 0
s 9731
= 9732 208
refl 9730
law 9734
subst 9733 5588 127 5590 9735
addS 127 0
law 9737
subst 9729 9730 313 9736 9738
refl 9725
law 9740
subst 9728 9725 313 9739 9741
subst 9724 9725 9690 9726 9742
refl 8001
law 9744
subst 9723 313 9690 9743 9745
subst 9689 9691 9687 9722 9746
subst 9688 8001 9687 9747 9745
+ 3191 5
spec 9551 5 9552
= 9588 42
refl 9623
law 9752
subst 9751 163 3191 3196 9753
subst 9683 9749 9687 9750 9754
subst 9683 9687 8001 9748 9755
mp 9682 9686 9756
mp 9593 9681 9757
mp 9520 9587 9758
mp 9478 9514 9759
= 9486 761
imp 9761 89
all 9762
imp 9763 89
imp 136 9764
imp 2177 9765
= 8545 1586
imp 9767 89
all 9768
imp 9769 89
imp 123 9770
imp 2216 9771
all 9772
= 2621 127
imp 9774 89
all 9775
imp 9776 89
* 2542 17
+ 9778 1
= 9779 163
imp 9780 89
all 9781
imp 9782 89
imp 123 9783
imp 9777 9784
all 9785
all 9786
spec 172 313 2092
spec 9787 17 9788
spec 9773 5 9789
spec 9766 1 9790
mp 1294 9791 2092
mp 123 9792 2092
mp 9048 9760 9793
intro 9794
intro 9795
intro 9796
gen 9797
gen 9798
gen 9799
gen 9800
mp 1307 9474 9801
intro 9802
= 1249 183
imp 9804 89
all 9805
imp 9806 89
+ 3294 1
= 9808 1243
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
imp 9807 9813
imp 9814 89
imp 9815 89
all 9816
imp 9817 89
imp 1289 9818
all 9819
= 1249 0
imp 9821 89
all 9822
imp 9823 89
= 246 1243
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
imp 9824 9829
imp 9830 89
imp 9831 89
all 9832
imp 9833 89
ind 1289
spec 9832 0 2092
mp 1240 9836 2092
intro 9837
mp 9834 9835 9838
= 1249 591
imp 9840 89
all 9841
imp 9842 89
+ 2290 1
= 9844 1243
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
imp 9843 9849
imp 9850 89
imp 9851 89
all 9852
imp 9853 89
imp 1377 9854
spec 1285 5 2092
spec 9855 1 9856
mp 1268 9857 2092
mp 1283 2092 9858
intro 9859
gen 9860
mp 1288 2092 9861
intro 9862
dne 9863
intro 9864
gen 9865
mp 9820 9839 9866
mp 1290 9803 9867
intro 9868
= 8978 183
imp 9870 89
all 9871
imp 9872 89
* 2280 2280
= 9808 9874
imp 9875 89
all 9876
imp 9877 89
imp 9878 89
imp 9873 9879
imp 9880 89
spec 1281 208 2092
* 3294 3294
= 7 9883
imp 9884 89
all 9885
imp 9886 89
imp 9887 89
imp 8991 9888
imp 9889 89
= 8 8481
imp 9891 89
all 9892
imp 9893 89
= 1243 1
imp 9894 9895
imp 8991 9896
spec 229 8994 2092
spec 9897 6 9898
= 1273 5
imp 9900 89
all 9901
imp 9902 89
imp 9903 89
= 8 313
imp 9905 89
all 9906
imp 9907 89
imp 9904 9908
spec 1162 6 2092
spec 9909 8994 9910
mp 9813 9911 2092
mp 9873 9899 9912
mp 1265 2092 2092
intro 9914
intro 9915
mp 1267 2092 9916
intro 9917
dne 9918
mp 1265 9913 9919
spec 1256 208 2092
subst 9890 8994 6 9920 9921
mp 9881 9882 9922
intro 9923
mp 1283 2092 9924
intro 9925
spec 1281 1 2092
= 25 183
imp 9928 89
all 9929
imp 9930 89
imp 136 8497
imp 1366 9932
= 8726 17
imp 9934 89
all 9935
imp 9936 89
imp 123 8770
imp 9937 9938
all 9939
spec 140 8513 2092
spec 9940 5 9941
spec 9933 6 9942
mp 1261 9943 9334
spec 117 5 2092
mp 9931 9944 9945
mp 9807 2092 9946
mp 9812 9947 2092
intro 9948
mp 9815 9927 9949
intro 9950
mp 1283 2092 9951
intro 9952
mp 9813 9926 9953
intro 9954
dne 9955
intro 9956
gen 9957
gen 9958
mp 1286 9869 9959
intro 9960
spec 107 8513 2092
mp 1253 2092 9962
spec 1247 1 2092
mp 1247 9963 9964
intro 9965
gen 9966
mp 1257 9961 9967
intro 9968
s 8513
+ 1 1
+ 9970 9971
= 9972 8994
spec 1245 9971 2092
+ 5 5
+ 1241 9975
= 9976 1
+ 1 8513
+ 1 9978
+ 51 9979
= 1 1243
* 246 246
* 9714 9714
= 9983 1
+ 246 9978
+ 9714 1
+ 51 8
= 9986 9987
all 9988
spec 23 51 2092
spec 9989 1 9990
spec 9988 9978 9991
* 51 246
* 1 246
+ 9993 9994
* 51 9714
* 5 9714
+ 9996 9997
= 9998 1
+ 246 9994
+ 9714 9997
= 10001 9986
= 9997 1
+ 52 8513
* 5 51
+ 10005 369
+ 1 369
= 10006 10007
spec 53 1 2092
refl 10004
law 10010
subst 10008 52 1 10009 10011
* 5 246
+ 10005 59
= 10013 10014
spec 74 1 2092
spec 73 51 10016
spec 10015 1 10017
subst 10003 10004 9978 10012 10018
refl 10000
law 10020
subst 10002 9994 9978 10019 10021
+ 1 9997
= 9998 10023
= 9996 1
+ 1233 55
+ 1233 9346
= 10027 1
+ 51 55
+ 51 9346
= 10030 246
refl 10029
law 10032
subst 10031 55 1 9402 10033
+ 1 9346
= 10027 10035
spec 56 51 2092
refl 10026
law 10038
subst 10036 1233 51 10037 10039
subst 10028 10029 246 10034 10040
= 9993 10026
* 51 8
+ 9346 55
= 10043 10044
all 10045
spec 74 51 2092
spec 10046 51 10047
spec 10042 1 10048
subst 10025 10026 246 10041 10049
refl 9995
law 10051
subst 10024 9993 246 10050 10052
subst 9999 10000 9985 10022 10053
spec 9718 1 9719
spec 9717 246 10055
subst 9984 9995 9985 10054 10056
subst 9984 9985 9980 9992 10057
* 246 208
* 9714 6
= 10060 9715
refl 10059
law 10062
subst 10061 208 246 9409 10063
* 1 6
= 1243 10065
refl 8994
law 10067
subst 10066 208 246 9409 10068
subst 9895 10059 9982 10064 10069
subst 9895 9982 9980 10058 10070
subst 9981 8994 9980 10071 10068
+ 51 8513
+ 10073 9971
+ 51 369
+ 10075 9975
= 10076 1
+ 8513 9971
+ 51 10078
+ 369 9975
+ 51 10080
= 10081 246
= 10080 1
+ 8513 1
+ 1 10084
+ 369 5
+ 5 10086
= 10087 8
= 1249 10007
spec 15 8513 2092
spec 10089 1 10090
refl 10085
law 10092
subst 10088 10084 9978 10091 10093
+ 369 8
+ 5 1249
= 10095 10096
+ 1361 8
+ 5 1362
= 10098 10099
all 10100
spec 34 8513 2092
spec 10101 1 10102
spec 10097 1 10103
subst 10083 10085 9979 10094 10104
refl 10079
law 10106
subst 10082 10078 9979 10105 10107
+ 10075 1
+ 51 1249
= 10109 10110
spec 9989 8513 9990
spec 10111 9971 10112
subst 10077 10079 9980 10108 10113
+ 1 9975
= 9976 10115
= 1241 1
+ 8513 51
spec 10089 51 10090
+ 369 51
= 1 10120
= 10120 1
+ 8513 0
s 10123
+ 369 0
s 10125
= 10126 208
add0 8513
law 10128
refl 10124
law 10130
subst 10127 10123 8513 10129 10131
addS 8513 0
law 10133
subst 10122 10124 9970 10132 10134
refl 10118
law 10136
subst 10121 10118 9970 10135 10137
subst 10117 10118 10073 10119 10138
refl 9972
law 10140
subst 10116 9970 10073 10139 10141
subst 9977 10074 9980 10114 10142
subst 9977 9980 8994 10072 10143
mp 9973 9974 10144
intro 10145
gen 10146
mp 1248 9969 10147
intro 10148
+ 1227 0
= 10150 0
spec 1230 0 2092
= 10150 1
+ 0 0
add0 0
law 10155
= 10150 9386
mul0 0
law 10158
refl 10150
law 10160
subst 10157 1227 0 10159 10161
subst 10153 10154 0 10156 10162
mp 10151 10152 10163
intro 10164
mp 1232 2092 10165
+ 51 0
= 10167 1233
spec 1235 0 2092
= 10167 1
= 1 1233
refl 1233
law 10172
subst 10171 1233 51 10037 10173
add0 51
law 10175
subst 10170 51 1233 10174 10176
mp 10168 10169 10177
intro 10178
mp 1237 10166 10179
intro 10180
mp 1240 10149 10181
intro 10182
= 17 51
imp 10184 89
imp 769 1212
imp 10185 10186
imp 1154 10187
spec 1216 5 2092
spec 10188 1 10189
mp 944 10190 2092
mp 1221 4229 2092
mp 4224 10192 4236
intro 10193
mp 1202 10191 10194
spec 8704 1 8705
mp 201 10196 2092
mp 202 10195 10197
intro 10198
intro 10199
intro 10200
gen 10201
gen 10202
mp 1226 10183 10203
intro 10204
mp 1202 4223 2092
mp 119 2092 10206
intro 10207
intro 10208
intro 10209
intro 10210
gen 10211
gen 10212
mp 1217 10205 10213
intro 10214
imp 1169 89
= 1 1175
imp 10217 89
= 1111 127
imp 10219 89
all 10220
imp 10221 89
imp 944 1115
imp 1185 10223
all 10224
spec 1158 845 2092
spec 10225 1 10226
spec 10224 17 10227
* 845 6
= 10229 1
spec 1113 6 2092
* 845 183
= 10232 1
s 1175
+ 1187 1
= 10235 5
imp 10236 89
all 10237
imp 10238 89
= 8 1187
imp 10240 89
all 10241
imp 10242 89
spec 228 10234 8090
spec 281 10234 5199
mp 1192 10245 2092
mp 10243 10244 10246
= 1175 1
imp 10248 89
+ 1165 1
= 10250 5
imp 10251 89
all 10252
imp 10253 89
* 845 127
+ 10255 51
+ 10256 1
= 10257 5
imp 10258 89
all 10259
imp 10260 89
= 1165 1
imp 10262 89
s 10256
+ 10264 1
= 10265 5
imp 10266 89
all 10267
imp 10268 89
imp 10263 10269
imp 10261 10270
spec 225 1175 2092
spec 10271 1 10272
spec 1161 1175 3114
mp 10216 10274 2092
mp 10254 10273 10275
= 1 1165
refl 1175
law 10278
subst 10277 1175 1 2092 10279
mp 10217 2092 10280
intro 10281
mp 10249 10276 10282
mp 10239 10247 10283
subst 1205 1 10234 10284 6115
+ 51 9975
+ 51 10286
= 1 1187
= 1187 1
+ 10286 51
+ 17 17
+ 51 10291
+ 10292 51
= 10293 1
+ 9975 51
+ 51 10295
+ 10291 51
+ 51 10297
= 10298 246
= 10297 1
+ 5 9714
+ 17 246
+ 51 25
= 10302 10303
+ 127 8
+ 5 128
= 10305 10306
all 10307
spec 34 5 2092
spec 10308 51 10309
spec 10304 5 10310
+ 5 9383
+ 17 51
+ 17 10313
= 10314 25
spec 5716 51 5717
refl 10312
law 10317
subst 10315 9383 9714 10316 10318
+ 10291 1
+ 17 25
= 10320 10321
= 174 10305
all 10323
spec 23 5 2092
spec 10324 5 10325
spec 10322 51 10326
subst 10300 10312 10301 10319 10327
subst 10300 10301 10286 10311 10328
refl 10296
law 10330
subst 10299 10295 10286 10329 10331
+ 10292 1
+ 51 10320
= 10333 10334
spec 9989 9975 9990
spec 10335 51 10336
subst 10294 10296 10287 10332 10337
s 10286
= 1 10293
+ 10286 0
s 10341
+ 10292 0
s 10343
= 10344 208
add0 10286
law 10346
refl 10342
law 10348
subst 10345 10341 10286 10347 10349
addS 10286 0
law 10351
subst 10294 10342 10339 10350 10352
refl 10290
law 10354
subst 10340 10290 10339 10353 10355
= 1187 208
= 1165 9380
= 1164 1
+ 51 51
* 10360 5
* 10360 17
= 10362 1
+ 9346 9346
+ 9357 9357
= 10365 1
+ 5 9346
+ 17 9357
= 10368 25
refl 10367
law 10370
subst 10369 9346 5 9706 10371
+ 1 9357
= 10365 10373
refl 10364
law 10375
subst 10374 9346 5 9706 10376
subst 10366 10367 9975 10372 10377
* 10360 1
+ 55 55
= 10379 10380
spec 9718 51 9719
spec 10381 5 10382
subst 10363 10364 9975 10378 10383
= 1164 4314
= 1 10360
= 10360 1
s 10167
= 10388 208
refl 10388
law 10390
subst 10389 10167 51 10176 10391
addS 51 0
law 10393
subst 10387 10388 845 10392 10394
refl 10360
law 10396
subst 10386 10360 845 10395 10397
refl 1174
law 10399
subst 10385 845 10360 10398 10400
subst 10359 10361 9975 10384 10401
subst 10358 1174 9975 10402 10279
subst 10262 10295 10286 10329 10403
refl 10234
law 10405
subst 10357 1175 10286 10404 10406
subst 10289 10339 10290 10356 10407
subst 10289 10290 10287 10338 10408
subst 10288 10234 10287 10409 10406
* 10360 9714
+ 51 17
* 10360 10412
= 10413 1
+ 9714 9714
+ 10412 10412
= 10416 1
+ 51 10301
+ 17 10412
+ 51 10419
= 10420 246
refl 10418
law 10422
subst 10421 10301 10286 10311 10423
+ 10412 1
= 10425 10303
spec 9989 5 9990
spec 10426 9714 10427
subst 10417 10418 10287 10424 10428
+ 9996 9996
* 51 10412
+ 10431 10431
= 10432 1
+ 9714 9996
+ 10412 10431
= 10435 10425
= 10431 1
+ 1233 9357
= 10438 1
+ 51 9357
= 10440 246
refl 10030
law 10442
subst 10441 9346 5 9706 10443
= 10438 10373
refl 10027
law 10446
subst 10445 1233 51 10037 10447
subst 10439 10030 9714 10444 10448
spec 10042 5 10048
subst 10437 10027 9714 10449 10450
refl 10434
law 10452
subst 10436 9996 9714 10451 10453
+ 1 10431
= 10432 10455
refl 10430
law 10457
subst 10456 9996 9714 10451 10458
subst 10433 10434 10415 10454 10459
spec 10381 9714 10382
subst 10414 10430 10415 10460 10461
subst 10414 10415 10287 10429 10462
* 10360 6
* 10360 183
= 10465 10379
= 183 1
= 1 10313
= 10313 1
+ 17 0
s 10470
= 10471 208
refl 9388
law 10473
subst 10472 6499 5 6501 10474
addS 5 0
law 10476
subst 10469 9388 6 10475 10477
refl 9383
law 10479
subst 10468 9383 6 10478 10480
subst 10467 9383 9714 10316 10481
refl 10464
law 10483
subst 10466 6 9714 10482 10484
* 1 183
= 10232 10486
refl 10229
law 10488
subst 10487 845 10360 10398 10489
subst 10233 10464 10411 10485 10490
subst 10233 10411 10287 10463 10491
subst 10233 10287 10234 10410 10492
subst 10233 10234 1 10285 10493
mp 10230 10231 10494
intro 10495
mp 1115 10228 10496
mp 446 10497 2092
mp 10222 2092 10498
intro 10499
mp 1170 2092 10500
intro 10501
subst 1205 1 1175 2092 6115
subst 1956 1175 1 10503 2092
mp 1170 2092 10504
intro 10505
mp 10218 10502 10506
intro 10507
dne 10508
mp 1170 2092 10509
intro 10510
= 7 10256
imp 10512 89
all 10513
imp 10514 89
imp 10515 1956
imp 1120 10516
spec 10517 1 2092
mp 1120 10518 2092
mp 1169 10519 2092
mp 1170 2092 10520
intro 10521
mp 10216 10511 10522
intro 10523
dne 10524
intro 10525
intro 10526
gen 10527
intro 10528
intro 10529
intro 10530
gen 10531
gen 10532
mp 1200 10215 10533
intro 10534
imp 219 89
spec 589 1 2092
spec 588 5 10537
mp 10536 10538 2092
mp 201 2092 10539
intro 10540
dne 10541
intro 10542
gen 10543
gen 10544
mp 1163 10535 10545
intro 10546
= 5021 17
spec 7454 59 2092
* 394 69
= 10550 1
* 4725 5
= 10552 1
= 10552 64
refl 4773
law 10555
subst 10554 761 127 2092 10556
subst 10553 268 17 2092 10557
= 1 10552
* 394 70
= 4726 10560
* 4734 1
* 542 59
= 10562 10563
all 10564
spec 86 142 2092
spec 10565 5 10566
spec 10561 1 10567
subst 10559 4773 5021 10568 10556
subst 10551 4773 17 10558 10569
mp 10548 10549 10570
intro 10571
mp 7456 2092 10572
intro 10573
gen 10574
mp 271 2092 10575
intro 10576
dne 10577
mp 3007 2092 10578
intro 10579
gen 10580
mp 271 2092 10581
intro 10582
dne 10583
intro 10584
intro 10585
gen 10586
gen 10587
gen 10588
mp 1159 10547 10589
intro 10590
spec 107 845 2092
mp 1135 2092 10592
mp 1115 2092 2092
spec 196 1 2092
= 184 845
imp 10596 89
all 10597
imp 10598 89
imp 1120 201
imp 10599 10600
spec 4071 845 4072
spec 10601 1 10602
mp 1139 10603 2092
mp 1120 10604 2092
mp 195 10595 10605
intro 10606
dne 10607
intro 10608
intro 10609
gen 10610
mp 1142 10594 10611
intro 10612
mp 1145 10593 10613
intro 10614
intro 10615
gen 10616
mp 1150 10591 10617
intro 10618
= 8 845
imp 10620 89
all 10621
imp 10622 89
spec 228 845 8090
spec 281 845 5199
mp 1125 10625 2092
mp 10623 10624 10626
mp 1120 10627 2092
subst 1205 1 845 10628 6115
subst 1170 845 1 10629 2092
intro 10630
intro 10631
gen 10632
intro 10633
gen 10634
mp 1131 10619 10635
intro 10636
imp 729 446
imp 1097 10638
all 10639
all 10640
imp 729 10641
all 10642
imp 294 10643
all 10644
imp 558 446
imp 541 10646
all 10647
all 10648
imp 1068 10649
spec 10644 5 2092
mp 5091 10651 5113
spec 10650 1 10652
mp 1041 10653 2092
intro 10654
* 3294 549
s 10656
= 7 10657
imp 10658 89
all 10659
imp 10660 89
* 1 10657
+ 10662 5
= 720 10663
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
imp 10661 10668
imp 10669 89
= 184 591
imp 10671 89
all 10672
imp 10673 89
imp 10674 10638
all 10675
all 10676
imp 10670 10677
all 10678
imp 453 10679
imp 10644 10680
all 10681
= 2 17
imp 10683 89
all 10684
imp 10685 89
= 7 848
imp 10687 89
all 10688
imp 10689 89
+ 853 5
= 549 10691
imp 10692 89
all 10693
imp 10694 89
imp 10695 89
imp 10690 10696
imp 10697 89
= 184 0
imp 10699 89
all 10700
imp 10701 89
imp 10702 10646
all 10703
all 10704
imp 10698 10705
all 10706
imp 10686 10707
ind 10644
imp 112 4068
imp 2322 10710
spec 8632 0 8633
spec 10711 5 10712
mp 10702 10713 2092
spec 112 5 2092
mp 10686 10714 10715
mp 9284 9285 10716
intro 10717
dne 10718
intro 10719
intro 10720
gen 10721
gen 10722
intro 10723
gen 10724
intro 10725
mp 10708 10709 10726
* 593 903
s 10728
= 7 10729
imp 10730 89
all 10731
imp 10732 89
* 1 10729
+ 10734 5
= 949 10735
imp 10736 89
all 10737
imp 10738 89
imp 10739 89
imp 10733 10740
imp 10741 89
imp 10742 89
all 10743
* 183 949
s 10745
= 7 10746
imp 10747 89
all 10748
imp 10749 89
* 1 10746
+ 10751 5
= 956 10752
imp 10753 89
all 10754
imp 10755 89
imp 10756 89
imp 10750 10757
imp 10758 89
imp 10759 89
all 10760
imp 10761 89
= 2416 348
imp 10763 89
all 10764
imp 10765 89
imp 10766 89
imp 337 10767
imp 10768 89
imp 10769 89
all 10770
imp 10771 89
all 10772
spec 365 896 2092
spec 10773 720 10774
spec 10762 127 10775
imp 2265 89
all 10777
spec 3494 142 3507
= 127 394
imp 10780 89
* 2647 949
s 10782
= 2173 10783
imp 10784 89
all 10785
imp 10786 89
* 1 10783
+ 10788 394
= 956 10789
imp 10790 89
all 10791
imp 10792 89
imp 10793 89
imp 10787 10794
imp 10795 89
= 1071 10783
imp 10797 89
all 10798
imp 10799 89
+ 10788 1069
= 956 10801
imp 10802 89
all 10803
imp 10804 89
imp 10805 89
imp 10800 10806
imp 10807 89
* 2739 956
s 10809
= 3826 10810
imp 10811 89
all 10812
imp 10813 89
* 1 10810
+ 10815 929
= 2416 10816
imp 10817 89
all 10818
imp 10819 89
imp 10820 89
imp 10814 10821
imp 10822 89
= 7 10810
imp 10824 89
all 10825
imp 10826 89
+ 10815 5
= 2416 10828
imp 10829 89
all 10830
imp 10831 89
imp 10832 89
imp 10827 10833
imp 10834 89
imp 10835 3851
imp 10823 10836
s 2582
* 10838 2416
s 10839
= 184 10840
imp 10841 89
all 10842
imp 10843 89
* 1 10840
+ 10845 17
= 2429 10846
imp 10847 89
all 10848
imp 10849 89
imp 10850 89
imp 10844 10851
imp 10852 89
= 7 10840
imp 10854 89
all 10855
imp 10856 89
+ 10845 5
= 2429 10858
imp 10859 89
all 10860
imp 10861 89
imp 10862 89
imp 10857 10863
imp 10864 89
imp 10865 119
imp 10853 10866
all 10867
spec 2854 593 2876
spec 10868 64 10869
spec 10837 142 10870
* 2211 949
s 10872
= 184 10873
imp 10874 89
all 10875
imp 10876 89
* 1 10873
+ 10878 17
= 956 10879
imp 10880 89
all 10881
imp 10882 89
imp 10883 89
imp 10877 10884
imp 10885 89
= 2212 720
imp 10887 89
all 10888
imp 10889 89
= 2621 896
imp 10891 89
all 10892
imp 10893 89
* 2542 956
s 10895
= 695 10896
imp 10897 89
all 10898
imp 10899 89
* 1 10896
+ 10901 127
= 2416 10902
imp 10903 89
all 10904
imp 10905 89
imp 10906 89
imp 10900 10907
imp 10908 89
* 2542 903
s 10910
= 7 10911
imp 10912 89
all 10913
imp 10914 89
* 1 10911
+ 10916 5
= 949 10917
imp 10918 89
all 10919
imp 10920 89
imp 10921 89
imp 10915 10922
imp 10923 89
= 3944 10810
imp 10925 89
all 10926
imp 10927 89
+ 10815 3191
= 2416 10929
imp 10930 89
all 10931
imp 10932 89
imp 10933 89
imp 10928 10934
imp 10935 89
imp 10924 10936
imp 10909 10937
imp 10894 10938
= 3639 903
imp 10940 89
all 10941
imp 10942 89
* 2582 2416
s 10944
= 184 10945
imp 10946 89
all 10947
imp 10948 89
* 1 10945
+ 10950 17
= 2429 10951
imp 10952 89
all 10953
imp 10954 89
imp 10955 89
imp 10949 10956
imp 10957 89
* 2582 949
s 10959
= 7 10960
imp 10961 89
all 10962
imp 10963 89
* 1 10960
+ 10965 5
= 956 10966
imp 10967 89
all 10968
imp 10969 89
imp 10970 89
imp 10964 10971
imp 10972 89
= 1071 10840
imp 10974 89
all 10975
imp 10976 89
+ 10845 1069
= 2429 10978
imp 10979 89
all 10980
imp 10981 89
imp 10982 89
imp 10977 10983
imp 10984 89
imp 10973 10985
imp 10958 10986
imp 10943 10987
all 10988
= 695 949
imp 10990 89
all 10991
imp 10992 89
* 313 956
s 10994
= 7 10995
imp 10996 89
all 10997
imp 10998 89
* 1 10995
+ 11000 5
= 2416 11001
imp 11002 89
all 11003
imp 11004 89
imp 11005 89
imp 10999 11006
imp 11007 89
= 1071 2781
imp 11009 89
all 11010
imp 11011 89
+ 2786 1069
= 2572 11013
imp 11014 89
all 11015
imp 11016 89
imp 11017 89
imp 11012 11018
imp 11019 89
imp 11008 11020
imp 2581 11021
imp 10993 11022
all 11023
all 11024
spec 11025 394 2092
spec 10989 5 11026
spec 10939 1 11027
mp 10890 11028 2092
mp 10886 11029 2092
mp 2265 11030 2092
mp 10808 10871 11031
mp 10796 11032 2092
* 591 896
s 11034
= 695 11035
imp 11036 89
all 11037
imp 11038 89
* 1 11035
+ 11040 127
= 903 11041
imp 11042 89
all 11043
imp 11044 89
imp 11045 89
imp 11039 11046
imp 11047 89
= 592 542
imp 11049 89
all 11050
imp 11051 89
= 2173 549
imp 11053 89
all 11054
imp 11055 89
imp 10742 446
imp 11056 11057
= 184 720
imp 11059 89
all 11060
imp 11061 89
imp 10759 527
imp 11062 11063
all 11064
= 7 10896
imp 11066 89
all 11067
imp 11068 89
+ 10901 5
= 2416 11070
imp 11071 89
all 11072
imp 11073 89
imp 11074 89
imp 11069 11075
imp 11076 89
imp 2425 446
imp 4152 11078
all 11079
all 11080
imp 11077 11081
= 3681 720
imp 11083 89
all 11084
imp 11085 89
= 3681 2211
imp 11087 89
all 11088
imp 11089 89
= 7202 2542
imp 11091 89
all 11092
imp 11093 89
= 7202 5
imp 11095 89
all 11096
imp 11097 89
imp 2629 11098
imp 11094 11099
= 7257 17
imp 11101 89
all 11102
imp 11103 89
= 7257 5
imp 11105 89
all 11106
imp 11107 89
imp 123 11108
imp 11104 11109
all 11110
spec 140 394 2092
spec 11111 593 11112
spec 11100 549 11113
spec 117 394 2092
mp 11090 11114 11115
mp 10890 11116 2092
mp 11086 2092 11117
spec 11082 5 11118
mp 10886 11119 2092
spec 11065 127 11120
spec 11058 17 11121
= 143 542
imp 11123 89
all 11124
imp 11125 89
spec 2676 394 2677
= 592 2211
imp 11128 89
all 11129
imp 11130 89
spec 2683 394 2684
mp 11131 11132 2092
mp 11126 11127 11133
mp 10781 11134 2092
mp 11052 11122 11135
mp 11048 11136 2092
mp 272 4350 11137
subst 2981 59 64 4317 11138
subst 2981 64 142 11033 11139
mp 1769 2092 11140
intro 11141
= 695 2252
imp 11143 89
all 11144
imp 11145 89
+ 2257 127
= 903 11147
imp 11148 89
all 11149
imp 11150 89
imp 11151 89
imp 11146 11152
imp 11153 89
= 592 10911
imp 11155 89
all 11156
imp 11157 89
+ 10916 142
= 949 11159
imp 11160 89
all 11161
imp 11162 89
imp 11163 89
imp 11158 11164
imp 11165 89
imp 10924 2833
imp 11166 11167
= 184 10960
imp 11169 89
all 11170
imp 11171 89
+ 10965 17
= 956 11173
imp 11174 89
all 11175
imp 11176 89
imp 11177 89
imp 11172 11178
imp 11179 89
imp 10973 119
imp 11180 11181
all 11182
= 184 10995
imp 11184 89
all 11185
imp 11186 89
+ 11000 17
= 2416 11188
imp 11189 89
all 11190
imp 11191 89
imp 11192 89
imp 11187 11193
imp 11194 89
imp 11008 119
imp 11195 11196
all 11197
all 11198
= 2429 492
imp 11200 89
all 11201
imp 11202 89
imp 11203 89
imp 490 11204
imp 11205 89
= 2429 647
imp 11207 89
all 11208
imp 11209 89
imp 11210 89
imp 646 11211
imp 11212 89
imp 11213 119
imp 11206 11214
all 11215
all 11216
all 11217
spec 660 896 2092
spec 11218 720 11219
spec 11199 394 11220
spec 11183 17 11221
spec 11168 1 11222
= 592 3641
imp 11224 89
all 11225
imp 11226 89
+ 3646 142
= 949 11228
imp 11229 89
all 11230
imp 11231 89
imp 11232 89
imp 11227 11233
imp 11234 89
subst 11235 127 394 2092 2092
mp 11154 11223 11236
mp 2265 11237 2092
subst 1501 17 1 11238 2899
= 64 64
= 59 1069
imp 11241 89
spec 11242 5 2092
mp 11240 11243 4043
intro 11244
subst 944 64 142 11033 11245
subst 1777 1 17 11239 11246
mp 1769 2092 11247
intro 11248
mp 10781 11142 11249
intro 11250
dne 11251
mp 1769 2092 11252
intro 11253
gen 11254
mp 10778 10779 11255
intro 11256
dne 11257
mp 1975 2092 11258
intro 11259
gen 11260
mp 10744 10776 11261
intro 11262
dne 11263
intro 11264
intro 11265
gen 11266
gen 11267
intro 11268
gen 11269
intro 11270
intro 11271
gen 11272
mp 10682 10727 11273
mp 10645 10655 11274
intro 11275
intro 11276
intro 11277
gen 11278
gen 11279
gen 11280
gen 11281
gen 11282
gen 11283
mp 1110 10637 11284
intro 11285
imp 927 119
imp 912 11287
all 11288
all 11289
imp 393 11290
all 11291
= 695 2194
imp 11293 89
all 11294
imp 11295 89
+ 2199 127
= 720 11297
imp 11298 89
all 11299
imp 11300 89
imp 11301 89
imp 11296 11302
imp 11303 89
* 591 394
s 11305
= 7 11306
imp 11307 89
all 11308
imp 11309 89
* 1 11306
+ 11311 5
= 542 11312
imp 11313 89
all 11314
imp 11315 89
imp 11316 89
imp 11310 11317
imp 11318 89
imp 11319 768
imp 11304 11320
= 184 2233
imp 11322 89
all 11323
imp 11324 89
+ 2238 17
= 896 11326
imp 11327 89
all 11328
imp 11329 89
imp 11330 89
imp 11325 11331
imp 11332 89
* 593 542
s 11334
= 7 11335
imp 11336 89
all 11337
imp 11338 89
* 1 11335
+ 11340 5
= 549 11341
imp 11342 89
all 11343
imp 11344 89
imp 11345 89
imp 11339 11346
imp 11347 89
imp 11348 119
imp 11333 11349
all 11350
spec 11291 17 2092
mp 3286 11352 3288
spec 11351 5 11353
spec 11321 1 11354
mp 891 11355 2092
mp 654 11356 2092
intro 11357
= 184 1888
imp 11359 89
all 11360
imp 11361 89
+ 1893 17
= 903 11363
imp 11364 89
all 11365
imp 11366 89
imp 11367 89
imp 11362 11368
imp 11369 89
* 1072 549
s 11371
= 7 11372
imp 11373 89
all 11374
imp 11375 89
* 1 11372
+ 11377 5
= 720 11378
imp 11379 89
all 11380
imp 11381 89
imp 11382 89
imp 11376 11383
imp 11384 89
imp 11385 119
imp 11370 11386
all 11387
all 11388
imp 786 11389
imp 11291 11390
all 11391
imp 10698 119
imp 3382 11393
all 11394
all 11395
imp 2354 11396
ind 11291
= 184 3322
imp 11399 89
all 11400
imp 11401 89
+ 3327 17
= 720 11403
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
imp 11402 11408
imp 11409 89
imp 3335 119
imp 11410 11411
all 3396
imp 3474 119
imp 912 11414
all 11415
all 11416
= 949 492
imp 11418 89
all 11419
imp 11420 89
imp 11421 89
imp 490 11422
imp 11423 89
= 949 647
imp 11425 89
all 11426
imp 11427 89
imp 11428 89
imp 646 11429
imp 11430 89
imp 11431 119
imp 11424 11432
all 11433
all 11434
all 11435
spec 660 542 2092
spec 11436 394 11437
spec 11417 0 11438
spec 11413 1 11439
spec 11412 51 11440
mp 10698 11441 2092
mp 861 11442 2092
subst 1205 1 51 11443 6115
= 846 3369
imp 11445 89
all 11446
imp 11447 89
+ 3374 51
= 896 11449
imp 11450 89
all 11451
imp 11452 89
imp 11453 89
imp 11448 11454
imp 11455 89
= 695 2324
imp 11457 89
all 11458
imp 11459 89
+ 2329 127
= 903 11461
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
imp 11460 11466
imp 11467 89
imp 2337 768
imp 11468 11469
* 51 903
s 11471
= 184 11472
imp 11473 89
all 11474
imp 11475 89
* 1 11472
+ 11477 17
= 949 11478
imp 11479 89
all 11480
imp 11481 89
imp 11482 89
imp 11476 11483
imp 11484 89
= 7 11472
imp 11486 89
all 11487
imp 11488 89
+ 11477 5
= 949 11490
imp 11491 89
all 11492
imp 11493 89
imp 11494 89
imp 11489 11495
imp 11496 89
imp 11497 119
imp 11485 11498
all 11499
= 184 4000
imp 11501 89
all 11502
imp 11503 89
+ 4005 17
= 956 11505
imp 11506 89
all 11507
imp 11508 89
imp 11509 89
imp 11504 11510
imp 11511 89
imp 4013 119
imp 11512 11513
all 11514
all 11515
= 2416 492
imp 11517 89
all 11518
imp 11519 89
imp 11520 89
imp 490 11521
imp 11522 89
= 2416 647
imp 11524 89
all 11525
imp 11526 89
imp 11527 89
imp 646 11528
imp 11529 89
imp 11530 119
imp 11523 11531
all 11532
all 11533
all 11534
spec 660 720 2092
spec 11535 549 11536
spec 11516 0 11537
spec 11500 5 11538
spec 11470 51 11539
mp 3382 11540 2092
mp 11456 11541 2092
subst 768 51 1 11444 11542
intro 11543
intro 11544
gen 11545
gen 11546
intro 11547
mp 11397 11398 11548
imp 2164 89
all 11550
spec 10762 17 10775
imp 3942 89
all 11553
spec 3494 127 3507
= 947 2758
imp 11556 89
all 11557
imp 11558 89
+ 2763 945
= 2429 11560
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
imp 11559 11565
imp 11566 89
* 2739 949
s 11568
= 7 11569
imp 11570 89
all 11571
imp 11572 89
* 1 11569
+ 11574 5
= 956 11575
imp 11576 89
all 11577
imp 11578 89
imp 11579 89
imp 11573 11580
imp 11581 89
imp 11582 89
imp 11567 11583
imp 11584 89
imp 11585 89
imp 944 11586
imp 11587 89
imp 11588 89
imp 941 11589
imp 11590 89
imp 11591 89
all 11592
imp 11593 89
imp 11594 89
all 11595
= 184 2394
imp 11597 89
all 11598
imp 11599 89
+ 2399 17
= 956 11601
imp 11602 89
all 11603
imp 11604 89
imp 11605 89
imp 11600 11606
imp 11607 89
= 695 2506
imp 11609 89
all 11610
imp 11611 89
+ 2511 127
= 2416 11613
imp 11614 89
all 11615
imp 11616 89
imp 11617 89
imp 11612 11618
imp 11619 89
s 1787
+ 11621 1
* 10838 2429
s 11623
= 11622 11624
imp 11625 89
all 11626
imp 11627 89
* 1 11624
+ 11629 1787
= 2572 11630
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
imp 11628 11635
imp 11636 89
* 10838 956
s 11638
= 7 11639
imp 11640 89
all 11641
imp 11642 89
* 1 11639
+ 11644 5
= 2416 11645
imp 11646 89
all 11647
imp 11648 89
imp 11649 89
imp 11643 11650
imp 11651 89
imp 11652 89
imp 11637 11653
imp 11654 89
imp 11655 89
imp 944 11656
imp 11657 89
imp 11658 89
imp 941 11659
imp 11660 89
imp 11661 89
all 11662
imp 11663 89
imp 11664 89
all 11665
imp 11666 89
imp 3978 11667
imp 11620 11668
imp 3963 11669
= 2621 903
imp 11671 89
all 11672
imp 11673 89
* 2542 949
s 11675
= 7 11676
imp 11677 89
all 11678
imp 11679 89
* 1 11676
+ 11681 5
= 956 11682
imp 11683 89
all 11684
imp 11685 89
imp 11686 89
imp 11680 11687
imp 11688 89
s 896
s 11690
* 11691 2572
s 11692
= 947 11693
imp 11694 89
all 11695
imp 11696 89
* 1 11693
+ 11698 945
= 2855 11699
imp 11700 89
all 11701
imp 11702 89
imp 11703 89
imp 11697 11704
imp 11705 89
* 11691 2416
s 11707
= 7 11708
imp 11709 89
all 11710
imp 11711 89
* 1 11708
+ 11713 5
= 2429 11714
imp 11715 89
all 11716
imp 11717 89
imp 11718 89
imp 11712 11719
imp 11720 89
imp 11721 89
imp 11706 11722
imp 11723 89
imp 11724 89
imp 944 11725
imp 11726 89
imp 11727 89
imp 941 11728
imp 11729 89
imp 11730 89
all 11731
imp 11732 89
imp 11733 89
all 11734
imp 11735 89
imp 11689 11736
imp 2756 11737
imp 11674 11738
all 11739
* 948 2855
s 11741
= 947 11742
imp 11743 89
all 11744
imp 11745 89
v n17
* 1 11742
+ 11748 945
= 11747 11749
imp 11750 89
all 11751
imp 11752 89
imp 11753 89
imp 11746 11754
imp 11755 89
* 948 2429
s 11757
= 7 11758
imp 11759 89
all 11760
imp 11761 89
* 1 11758
+ 11763 5
= 2572 11764
imp 11765 89
all 11766
imp 11767 89
imp 11768 89
imp 11762 11769
imp 11770 89
imp 11771 89
imp 11756 11772
imp 11773 89
imp 11774 89
imp 944 11775
imp 11776 89
imp 11777 89
imp 941 11778
imp 11779 89
imp 11780 89
all 11781
imp 11782 89
imp 11783 89
all 11784
imp 11785 89
imp 11008 11786
imp 2581 11787
imp 10993 11788
all 11789
all 11790
spec 11791 142 2092
spec 11740 5 11792
spec 11670 1 11793
mp 3927 11794 2092
mp 11608 11795 2092
mp 3942 11796 2092
= 142 127
= 394 142
= 945 1
= 929 1
= 2173 11569
imp 11802 89
all 11803
imp 11804 89
+ 11574 394
= 956 11806
imp 11807 89
all 11808
imp 11809 89
imp 11810 89
imp 11805 11811
imp 11812 89
= 184 11639
imp 11814 89
all 11815
imp 11816 89
+ 11644 17
= 2416 11818
imp 11819 89
all 11820
imp 11821 89
imp 11822 89
imp 11817 11823
imp 11824 89
imp 11652 119
imp 11825 11826
= 184 11708
imp 11828 89
all 11829
imp 11830 89
+ 11713 17
= 2429 11832
imp 11833 89
all 11834
imp 11835 89
imp 11836 89
imp 11831 11837
imp 11838 89
imp 11721 119
imp 11839 11840
all 11841
spec 2854 2211 2876
spec 11842 1 11843
spec 11827 142 11844
mp 11582 11845 2092
mp 11813 11846 2092
spec 3022 1 3023
spec 841 17 11848
mp 944 11849 2092
mp 941 11850 2092
subst 11801 1 142 11847 11851
= 70 929
= 695 11676
imp 11854 89
all 11855
imp 11856 89
+ 11681 127
= 956 11858
imp 11859 89
all 11860
imp 11861 89
imp 11862 89
imp 11857 11863
imp 11864 89
= 592 2544
imp 11866 89
all 11867
imp 11868 89
+ 2549 142
= 2429 11870
imp 11871 89
all 11872
imp 11873 89
imp 11874 89
imp 11869 11875
imp 11876 89
= 2173 2584
imp 11878 89
all 11879
imp 11880 89
+ 2589 394
= 2572 11882
imp 11883 89
all 11884
imp 11885 89
imp 11886 89
imp 11881 11887
imp 11888 89
* 2582 956
s 11890
= 7 11891
imp 11892 89
all 11893
imp 11894 89
* 1 11891
+ 11896 5
= 2416 11897
imp 11898 89
all 11899
imp 11900 89
imp 11901 89
imp 11895 11902
imp 11903 89
imp 11904 2673
imp 11889 11905
* 11690 2572
s 11907
= 184 11908
imp 11909 89
all 11910
imp 11911 89
* 1 11908
+ 11913 17
= 2855 11914
imp 11915 89
all 11916
imp 11917 89
imp 11918 89
imp 11912 11919
imp 11920 89
* 11690 2416
s 11922
= 7 11923
imp 11924 89
all 11925
imp 11926 89
* 1 11923
+ 11928 5
= 2429 11929
imp 11930 89
all 11931
imp 11932 89
imp 11933 89
imp 11927 11934
imp 11935 89
imp 11936 119
imp 11921 11937
all 11938
= 7202 903
imp 11940 89
all 11941
imp 11942 89
= 7257 2582
imp 11944 89
all 11945
imp 11946 89
= 3639 5
imp 11948 89
all 11949
imp 11950 89
imp 11951 11108
imp 11947 11952
+ 896 1
= 11954 17
imp 11955 89
all 11956
imp 11957 89
= 11954 5
imp 11959 89
all 11960
imp 11961 89
imp 123 11962
imp 11958 11963
all 11964
spec 140 542 2092
spec 11965 2211 11966
spec 11953 896 11967
spec 117 542 2092
mp 11094 11968 11969
mp 11674 11970 2092
mp 11943 2092 11971
spec 11939 127 11972
spec 11906 17 11973
mp 11877 11974 2092
mp 11865 11975 2092
refl 127
law 11977
subst 4276 127 17 11976 11978
subst 11853 17 127 11979 4843
subst 11800 1069 142 11852 11980
= 2212 2758
imp 11982 89
all 11983
imp 11984 89
+ 2763 542
= 2429 11986
imp 11987 89
all 11988
imp 11989 89
imp 11990 89
imp 11985 11991
imp 11992 89
= 2621 11624
imp 11994 89
all 11995
imp 11996 89
+ 11629 549
= 2572 11998
imp 11999 89
all 12000
imp 12001 89
imp 12002 89
imp 11997 12003
imp 12004 89
= 7 11624
imp 12006 89
all 12007
imp 12008 89
+ 11629 5
= 2572 12010
imp 12011 89
all 12012
imp 12013 89
imp 12014 89
imp 12009 12015
imp 12016 89
imp 12017 4136
imp 12005 12018
= 184 11693
imp 12020 89
all 12021
imp 12022 89
+ 11698 17
= 2855 12024
imp 12025 89
all 12026
imp 12027 89
imp 12028 89
imp 12023 12029
imp 12030 89
= 7 11693
imp 12032 89
all 12033
imp 12034 89
+ 11698 5
= 2855 12036
imp 12037 89
all 12038
imp 12039 89
imp 12040 89
imp 12035 12041
imp 12042 89
imp 12043 119
imp 12031 12044
all 12045
* 313 2855
s 12047
= 184 12048
imp 12049 89
all 12050
imp 12051 89
* 1 12048
+ 12053 17
= 11747 12054
imp 12055 89
all 12056
imp 12057 89
imp 12058 89
imp 12052 12059
imp 12060 89
= 7 12048
imp 12062 89
all 12063
imp 12064 89
+ 12053 5
= 11747 12066
imp 12067 89
all 12068
imp 12069 89
imp 12070 89
imp 12065 12071
imp 12072 89
imp 12073 119
imp 12061 12074
all 12075
all 12076
v n18
= 12078 492
imp 12079 89
all 12080
imp 12081 89
imp 12082 89
imp 490 12083
imp 12084 89
= 12078 647
imp 12086 89
all 12087
imp 12088 89
imp 12089 89
imp 646 12090
imp 12091 89
imp 12092 119
imp 12085 12093
all 12094
all 12095
all 12096
spec 660 2416 2092
spec 12097 956 12098
spec 12077 2211 12099
spec 12046 394 12100
spec 12019 3191 12101
mp 11993 12102 2092
mp 11567 12103 2092
subst 4136 3191 142 11981 12104
intro 12105
mp 11582 2092 2092
intro 12107
intro 12108
mp 11584 2092 12109
intro 12110
dne 12111
mp 11582 12106 12112
intro 12113
mp 11567 2092 2092
intro 12115
intro 12116
mp 11584 2092 12117
intro 12118
dne 12119
mp 11567 12114 12120
intro 12121
mp 11585 2092 2092
intro 12123
intro 12124
mp 11587 2092 12125
intro 12126
dne 12127
mp 11585 12122 12128
intro 12129
mp 944 2092 2092
intro 12131
intro 12132
mp 11587 2092 12133
intro 12134
dne 12135
mp 944 12130 12136
intro 12137
mp 11588 2092 2092
intro 12139
intro 12140
mp 11590 2092 12141
intro 12142
dne 12143
mp 11588 12138 12144
intro 12145
mp 941 2092 2092
intro 12147
intro 12148
mp 11590 2092 12149
intro 12150
dne 12151
mp 941 12146 12152
intro 12153
mp 11591 12154 2092
mp 11799 2092 12155
intro 12156
gen 12157
mp 11593 2092 12158
intro 12159
dne 12160
mp 11798 2092 12161
intro 12162
gen 12163
mp 11596 11797 12164
intro 12165
dne 12166
mp 3178 2092 12167
intro 12168
gen 12169
mp 11554 11555 12170
intro 12171
dne 12172
mp 37 2092 12173
intro 12174
gen 12175
mp 11551 11552 12176
intro 12177
dne 12178
intro 12179
intro 12180
gen 12181
gen 12182
intro 12183
intro 12184
gen 12185
mp 11392 11549 12186
mp 11292 11358 12187
intro 12188
intro 12189
intro 12190
intro 12191
intro 12192
gen 12193
gen 12194
gen 12195
gen 12196
gen 12197
gen 12198
gen 12199
mp 1013 11286 12200
intro 12201
= 161 1
= 161 1620
= 762 127
imp 12205 89
imp 760 12206
imp 12207 89
imp 12208 89
all 12209
imp 12210 89
imp 389 12211
imp 12212 89
imp 3008 12213
imp 12214 89
= 162 127
imp 12216 89
imp 760 12217
imp 12218 89
imp 12219 89
all 12220
imp 12221 89
imp 389 12222
imp 12223 89
imp 5617 12224
imp 12225 89
imp 4779 780
= 9631 142
imp 12228 89
imp 2130 12229
imp 12230 89
imp 12231 89
all 12232
imp 12233 89
imp 2318 12234
imp 12235 89
imp 12227 12236
imp 12237 89
imp 4779 206
imp 2130 7599
imp 12240 89
imp 12241 89
all 12242
imp 12243 89
imp 2318 12244
imp 12245 89
imp 12239 12246
imp 12247 89
imp 12248 768
imp 12238 12249
imp 4783 781
= 7610 394
imp 12252 89
imp 5873 12253
imp 12254 89
imp 12255 89
all 12256
imp 12257 89
imp 5280 12258
imp 12259 89
imp 12251 12260
imp 12261 89
imp 4783 206
= 5874 394
imp 12264 89
imp 5873 12265
imp 12266 89
imp 12267 89
all 12268
imp 12269 89
imp 5280 12270
imp 12271 89
imp 12263 12272
imp 12273 89
imp 12274 119
imp 12262 12275
all 12276
= 787 542
imp 12278 89
imp 786 12279
imp 12280 89
imp 12281 89
all 12282
imp 12283 89
imp 523 12284
imp 12285 89
imp 782 12286
imp 12287 89
= 800 542
imp 12289 89
imp 786 12290
imp 12291 89
imp 12292 89
all 12293
imp 12294 89
imp 523 12295
imp 12296 89
imp 799 12297
imp 12298 89
imp 12299 119
imp 12288 12300
all 12301
all 12302
spec 816 17 2092
spec 12303 127 12304
spec 12277 5 12305
spec 12250 1 12306
mp 12226 12307 2092
+ 268 0
= 12309 17
imp 12310 89
imp 389 12311
imp 12312 89
imp 2130 7631
imp 12314 89
imp 12315 89
all 12316
imp 12317 89
imp 2318 12318
imp 12319 89
imp 5644 12320
imp 12321 89
imp 12208 12322
imp 12241 12262
all 12324
imp 5554 12288
all 12326
all 12327
spec 826 17 2092
spec 12328 127 12329
spec 12325 1 12330
spec 12323 0 12331
= 0 127
imp 12333 89
= 2 142
imp 12335 89
all 12336
imp 12337 89
spec 5217 127 5218
spec 112 127 2092
mp 12338 12339 12340
subst 206 0 127 2092 5222
mp 1713 2092 12342
intro 12343
mp 12334 12341 12344
mp 389 2092 12345
+ 761 0
= 12347 1
subst 4792 268 3028 5016 4794
+ 3028 0
add0 3028
law 12351
= 12347 9386
refl 12309
law 12354
subst 12353 268 3028 5016 12355
subst 12348 12350 3028 12352 12356
subst 12348 3028 268 12349 12357
subst 12348 268 17 2092 12358
mp 12310 12346 12359
intro 12360
mp 12313 12332 12361
mp 12215 12308 12362
subst 12204 5 1 12363 7373
subst 12203 268 17 2092 12364
mp 4868 2092 12365
intro 12366
* 0 17
= 12368 1
= 5795 1
= 5795 64
subst 4276 127 0 2092 11978
subst 12371 0 127 12372 9220
subst 12370 268 17 2092 12373
subst 9218 48 0 9217 9220
subst 12369 0 48 12375 5796
subst 12369 48 17 12374 12376
= 161 4314
subst 12378 127 0 2092 7373
subst 12203 5795 17 12377 12379
mp 4868 2092 12380
intro 12381
mp 4778 12367 12382
intro 12383
dne 12384
mp 4868 2092 12385
intro 12386
gen 12387
mp 271 2092 12388
intro 12389
dne 12390
intro 12391
intro 12392
gen 12393
gen 12394
gen 12395
mp 844 12202 12396
intro 12397
mp 782 2092 7954
spec 792 1 2092
mp 822 12400 2092
intro 12401
intro 12402
mp 795 12399 12403
intro 12404
intro 12405
gen 12406
gen 12407
gen 12408
gen 12409
mp 827 12398 12410
intro 12411
mp 523 5823 5226
mp 5625 2092 2092
intro 12414
intro 12415
mp 5627 2092 12416
intro 12417
dne 12418
mp 389 12419 12345
imp 3178 202
= 9631 542
imp 12422 89
imp 2130 12423
imp 12424 89
imp 11798 769
imp 12426 89
imp 12425 12427
imp 5854 12428
spec 5885 17 5949
spec 12429 1 12430
mp 5849 12431 2092
mp 5621 12432 2092
mp 3178 2092 2092
intro 12434
intro 12435
mp 12421 12433 12436
intro 12437
dne 12438
intro 12439
mp 5618 2092 2092
intro 12441
intro 12442
mp 5620 2092 12443
intro 12444
dne 12445
mp 5618 12440 12446
intro 12447
mp 5620 2092 4094
intro 12449
dne 12450
mp 760 12448 12451
intro 12452
mp 5621 12453 2092
mp 3178 2092 12454
intro 12455
gen 12456
mp 5623 12420 12457
intro 12458
dne 12459
intro 12460
mp 788 12461 6007
intro 12462
mp 786 12463 6015
intro 12464
mp 791 12465 2092
mp 37 2092 12466
intro 12467
gen 12468
mp 793 12413 12469
intro 12470
dne 12471
mp 119 2092 12472
intro 12473
mp 799 2092 2092
intro 12475
intro 12476
mp 810 2092 12477
intro 12478
dne 12479
mp 780 12480 2092
subst 1205 1 0 12481 6115
mp 782 2092 2092
intro 12483
intro 12484
mp 797 2092 12485
intro 12486
dne 12487
mp 780 12488 2092
subst 768 0 1 12482 12489
mp 119 2092 12490
intro 12491
mp 1760 12474 12492
intro 12493
dne 12494
intro 12495
intro 12496
gen 12497
gen 12498
gen 12499
gen 12500
mp 817 12412 12501
intro 12502
= 394 208
imp 12504 89
all 12505
spec 367 142 2092
= 246 313
imp 12508 89
all 12509
imp 12510 89
= 246 591
imp 12512 89
all 12513
imp 12514 89
imp 2362 259
imp 12515 12516
spec 7937 183 7938
spec 12517 142 12518
spec 7941 17 7942
mp 2354 12520 2380
mp 12511 12519 12521
intro 5962
intro 12523
mp 755 2092 12524
intro 12525
dne 12526
mp 750 12522 12527
mp 2318 12507 12528
= 142 17
imp 767 89
imp 12530 12531
imp 12532 89
= 592 6
imp 12534 89
all 12535
imp 12536 89
* 208 142
+ 12538 127
= 12539 542
imp 12540 89
imp 12537 12541
imp 12542 89
* 208 17
+ 12544 5
= 12545 542
imp 12546 89
imp 188 12547
imp 12548 89
= 128 394
imp 12550 89
all 12551
imp 12552 89
= 8 542
imp 12554 89
all 12555
imp 12556 89
imp 12557 4131
imp 3689 12558
spec 229 142 2092
spec 12559 17 12560
* 6 127
+ 12562 17
= 12563 549
+ 58 142
= 12565 549
imp 12566 393
imp 12564 12567
imp 8627 12568
= 592 313
imp 12570 89
all 12571
imp 12572 89
* 183 5
+ 12574 127
= 12575 720
+ 7988 394
= 12577 720
imp 12578 219
imp 12576 12579
imp 12573 12580
all 12581
= 2173 591
imp 12583 89
all 12584
imp 12585 89
+ 8001 142
= 12587 896
= 617 896
imp 12589 219
imp 12588 12590
imp 12586 12591
all 12592
all 12593
= 599 903
= 602 903
imp 12596 219
imp 12595 12597
imp 597 12598
all 12599
all 12600
all 12601
= 599 949
= 602 949
imp 12604 219
imp 12603 12605
imp 597 12606
all 12607
all 12608
all 12609
all 12610
spec 611 542 2092
spec 12611 1 12612
spec 12602 5 12613
spec 12594 127 12614
spec 12582 17 12615
spec 12569 142 12616
mp 188 12617 2092
mp 12546 12618 2092
mp 12540 12619 2092
mp 8809 12561 12620
= 2173 183
imp 12622 89
all 12623
imp 12624 89
+ 1912 142
= 12626 549
+ 58 17
= 12628 549
imp 12629 12557
imp 12627 12630
imp 12625 12631
= 2212 313
imp 12633 89
all 12634
imp 12635 89
+ 12574 394
= 12637 720
+ 7988 127
= 12639 720
imp 12640 219
imp 12638 12641
imp 12636 12642
all 12643
= 2621 591
imp 12645 89
all 12646
imp 12647 89
+ 8001 542
= 12649 896
imp 12650 12590
imp 12648 12651
all 12652
all 12653
spec 12602 127 12613
spec 12654 5 12655
spec 12644 142 12656
spec 12632 17 12657
mp 12537 12658 2092
mp 12540 12659 2092
mp 12546 12660 2092
mp 12553 12621 12661
mp 12530 2092 12662
+ 12538 5
= 12539 12664
= 6583 42
imp 12666 12530
= 6708 13
imp 12668 5879
all 12669
spec 46 127 2092
spec 12670 5 12671
spec 12667 12538 12672
= 12626 1
= 549 1
= 12563 12628
refl 142
law 12677
subst 5657 142 17 12662 12678
refl 12545
law 12680
subst 12676 17 142 12679 12681
= 1 12563
subst 12683 12545 542 2092 12681
subst 12675 12545 12664 12682 12684
subst 12674 542 12664 12685 2092
mp 12665 12673 12686
mp 767 12663 12687
intro 12688
intro 12689
mp 12546 2092 2092
intro 12691
intro 12692
mp 12548 2092 12693
intro 12694
dne 12695
mp 12546 12690 12696
intro 12697
mp 188 2092 2092
intro 12699
intro 12700
mp 12548 2092 12701
intro 12702
dne 12703
mp 188 12698 12704
intro 12705
+ 3028 17
= 12707 549
imp 12708 89
imp 4068 12709
imp 12710 89
subst 12711 394 208 2092 2092
mp 12549 12706 12712
intro 12713
mp 12540 2092 2092
intro 12715
intro 12716
mp 12542 2092 12717
intro 12718
dne 12719
mp 12540 12714 12720
intro 12721
mp 12537 2092 2092
intro 12723
intro 12724
mp 12542 2092 12725
intro 12726
dne 12727
mp 12537 12722 12728
intro 12729
+ 4892 142
= 12731 549
imp 12732 89
imp 2372 12733
imp 12734 89
subst 12735 394 208 2092 2092
mp 12543 12730 12736
mp 12533 2092 12737
intro 12738
gen 12739
mp 12506 12529 12740
intro 12741
dne 12742
intro 12743
intro 12744
gen 12745
gen 12746
gen 12747
gen 12748
gen 12749
gen 12750
mp 779 12503 12751
intro 12752
imp 393 298
imp 259 12754
all 12755
+ 394 17
+ 12757 1
= 12758 5
imp 12759 89
all 12760
imp 12761 89
imp 12762 89
imp 12756 12763
imp 12764 89
imp 12765 89
imp 259 12766
imp 12767 89
imp 12768 89
all 12769
+ 542 127
+ 12771 1
= 12772 5
imp 12773 89
all 12774
imp 12775 89
imp 12776 89
imp 301 12777
imp 12778 89
imp 12779 89
imp 259 12780
imp 12781 89
imp 12782 89
all 12783
imp 12784 89
spec 311 128 2092
spec 12785 5 12786
* 593 5
s 12788
= 592 12789
imp 12790 89
all 12791
imp 12792 89
* 1 12789
+ 12794 142
= 17 12795
imp 12796 89
all 12797
imp 12798 89
imp 12799 89
imp 12793 12800
imp 12801 89
imp 3233 355
imp 5322 12803
all 12804
all 12805
imp 12806 89
imp 12802 12807
imp 12808 89
imp 12809 89
all 12810
imp 12811 89
imp 12812 89
all 12813
imp 12814 89
imp 729 680
imp 713 12816
all 12817
all 12818
imp 12819 89
all 12820
= 8 394
imp 12822 89
all 12823
imp 12824 89
imp 12825 298
imp 259 12826
all 12827
imp 3233 680
imp 5322 12829
all 12830
all 12831
imp 12832 89
all 12833
imp 12834 89
imp 3689 12835
imp 12828 12836
imp 259 12837
imp 3565 680
imp 541 12839
all 12840
all 12841
imp 12842 89
all 12843
imp 12844 89
imp 11098 12845
imp 301 12846
imp 259 12847
all 12848
= 949 551
imp 12850 89
all 12851
imp 12852 89
imp 12853 89
imp 548 12854
imp 12855 89
imp 12856 680
imp 541 12857
all 12858
all 12859
imp 12860 89
all 12861
imp 12862 89
imp 11108 12863
imp 301 12864
imp 259 12865
all 12866
all 12867
spec 693 142 2092
spec 12868 127 12869
spec 12849 17 12870
spec 12838 1 12871
mp 259 12872 2092
mp 12756 12873 2092
= 2452 12757
imp 12875 89
all 12876
imp 12877 89
= 3681 12771
imp 12879 89
all 12880
imp 12881 89
imp 12776 3689
imp 12882 12883
= 7202 17
imp 12885 89
all 12886
imp 12887 89
imp 123 11098
imp 12888 12889
all 12890
spec 140 142 2092
spec 12891 7349 12892
spec 12884 1 12893
= 7349 7349
spec 12876 5 2092
refl 7349
law 12897
mp 12895 12896 12898
intro 12899
mp 12878 12894 12900
mp 12762 12901 2092
mp 2460 12874 12902
* 2211 5
s 12904
= 2173 12905
imp 12906 89
all 12907
imp 12908 89
* 1 12905
+ 12910 394
= 17 12911
imp 12912 89
all 12913
imp 12914 89
imp 12915 89
imp 12909 12916
imp 12917 89
imp 3565 355
imp 11062 12919
all 12920
all 12921
imp 12922 89
imp 12918 12923
imp 12924 89
imp 12925 89
all 12926
imp 12927 89
imp 12928 89
all 12929
imp 12930 89
s 9481
= 592 12932
imp 12933 89
all 12934
imp 12935 89
* 1 12932
+ 12937 142
= 5 12938
imp 12939 89
all 12940
imp 12941 89
imp 12942 89
imp 12936 12943
imp 12944 89
= 142 1034
imp 12946 89
all 12947
imp 12948 89
imp 12949 89
imp 1032 12950
imp 12951 89
= 127 1034
imp 12953 89
all 12954
imp 12955 89
imp 12956 89
imp 1032 12957
imp 12958 89
imp 12952 12959
imp 5322 12960
all 12961
all 12962
imp 12963 89
imp 12945 12964
imp 12965 89
imp 12966 89
all 12967
imp 12825 446
imp 259 12969
all 12970
imp 12557 527
imp 259 12972
all 12973
* 2211 142
s 12975
= 184 12976
imp 12977 89
all 12978
imp 12979 89
* 1 12976
+ 12981 17
= 5 12982
imp 12983 89
all 12984
imp 12985 89
imp 12986 89
imp 12980 12987
imp 12988 89
= 394 551
imp 12990 89
all 12991
imp 12992 89
imp 12993 89
imp 548 12994
imp 12995 89
imp 12996 565
imp 11062 12997
all 12998
all 12999
imp 13000 89
imp 12989 13001
imp 13002 89
imp 13003 89
all 13004
imp 13005 89
imp 294 13006
imp 12974 13007
imp 523 13008
imp 294 398
imp 259 13010
all 13011
= 184 414
imp 13013 89
all 13014
imp 13015 89
* 1 414
+ 13017 17
= 5 13018
imp 13019 89
all 13020
imp 13021 89
imp 13022 89
imp 13016 13023
imp 13024 89
= 542 722
imp 13026 89
all 13027
imp 13028 89
imp 13029 89
imp 719 13030
imp 13031 89
= 127 722
imp 13033 89
all 13034
imp 13035 89
imp 13036 89
imp 719 13037
imp 13038 89
imp 13032 13039
imp 541 13040
all 13041
all 13042
imp 13043 89
imp 13025 13044
imp 13045 89
imp 13046 89
all 13047
imp 13048 89
imp 393 13049
imp 13012 13050
imp 389 13051
all 13052
spec 581 1 2092
spec 580 5 13054
spec 13053 127 13055
spec 13009 17 13056
mp 255 13057 2092
mp 12971 13058 2092
= 12772 17
imp 13060 89
all 13061
imp 13062 89
= 128 12771
imp 13064 89
all 13065
imp 13066 89
+ 549 142
= 143 13068
imp 13069 89
all 13070
imp 13071 89
+ 13068 1
= 13073 5
imp 13074 89
all 13075
imp 13076 89
imp 13077 665
imp 13072 13078
spec 2463 12757 2464
spec 13079 5 13080
+ 17 394
= 13082 12757
spec 13065 394 2092
spec 7002 394 7003
mp 13083 13084 13085
intro 13086
mp 13067 13081 13087
mp 13063 13088 2092
mp 132 13059 13089
* 2542 5
s 13091
= 2212 13092
imp 13093 89
all 13094
imp 13095 89
* 1 13092
+ 13097 542
= 17 13098
imp 13099 89
all 13100
imp 13101 89
imp 13102 89
imp 13096 13103
imp 13104 89
imp 3491 355
imp 4152 13106
all 13107
all 13108
imp 13109 89
imp 13105 13110
imp 13111 89
imp 13112 89
all 13113
imp 13114 89
imp 13115 89
all 13116
imp 13117 89
spec 13116 1 2092
imp 3233 12959
imp 5322 13120
all 13121
all 13122
imp 13123 89
imp 12945 13124
imp 13125 89
spec 12926 17 2092
mp 12945 2092 2092
= 394 1061
imp 13129 89
all 13130
imp 13131 89
imp 13132 89
imp 1060 13133
imp 13134 89
= 142 1061
imp 13136 89
all 13137
imp 13138 89
imp 13139 89
imp 1060 13140
imp 13141 89
imp 13135 13142
imp 2565 13143
= 394 722
imp 13145 89
all 13146
imp 13147 89
imp 13148 89
imp 719 13149
imp 13150 89
imp 13032 13151
imp 4152 13152
all 13153
spec 13154 5 2092
spec 13144 1 13155
mp 5322 13156 2092
imp 3474 13135
imp 2565 13158
imp 3491 13032
imp 4152 13160
all 13161
spec 13162 5 2092
spec 13159 1 13163
mp 5322 13164 2092
mp 3233 13165 2092
mp 12952 13157 13166
intro 13167
intro 13168
gen 13169
gen 13170
mp 13123 13128 13171
intro 13172
mp 13126 13127 13173
intro 13174
mp 12928 13119 13175
intro 13176
intro 13177
mp 12963 2092 2092
intro 13179
intro 13180
mp 12965 2092 13181
intro 13182
dne 13183
mp 12963 13178 13184
intro 13185
intro 13128
intro 13187
mp 12965 2092 13188
intro 13189
dne 13190
mp 12945 13186 13191
intro 13192
mp 12966 13193 2092
mp 13118 2092 13194
intro 13195
gen 13196
mp 12968 13090 13197
intro 13198
dne 13199
mp 12931 2092 13200
intro 13201
gen 13202
mp 12821 12903 13203
intro 13204
dne 13205
intro 13206
mp 12762 2092 2092
intro 13208
intro 13209
mp 12764 2092 13210
intro 13211
dne 13212
mp 12762 13207 13213
intro 13214
mp 12756 2092 2092
intro 13216
intro 13217
mp 12764 2092 13218
intro 13219
dne 13220
mp 12756 13215 13221
intro 13222
mp 12765 2092 2092
intro 13224
intro 13225
mp 12767 2092 13226
intro 13227
dne 13228
mp 12765 13223 13229
intro 13230
mp 259 2092 2092
intro 13232
intro 13233
mp 12767 2092 13234
intro 13235
dne 13236
mp 259 13231 13237
intro 13238
mp 12768 13239 2092
mp 12815 2092 13240
intro 13241
gen 13242
mp 12770 12787 13243
intro 13244
dne 13245
gen 13246
gen 13247
gen 13248
gen 13249
mp 746 12753 13250
intro 13251
imp 729 12959
imp 1097 13253
all 13254
all 13255
imp 13256 89
all 13257
imp 13258 89
imp 294 13259
all 13260
spec 13260 5 2092
mp 5091 13262 5113
intro 13263
imp 10674 13253
all 13265
all 13266
imp 13267 89
all 13268
imp 13269 89
imp 453 13270
imp 13260 13271
all 13272
imp 10702 681
all 13274
all 13275
imp 13276 89
all 13277
imp 13278 89
imp 10686 13279
ind 13260
= 0 348
imp 13282 89
all 13283
imp 13284 89
imp 13285 89
imp 337 13286
imp 13287 89
imp 1041 13288
imp 10702 13289
all 13290
all 13291
spec 13277 0 2092
mp 13292 13293 10723
intro 13294
intro 13295
mp 13280 13281 13296
mp 294 2092 2092
= 184 593
imp 13299 89
all 13300
imp 13301 89
imp 3233 565
imp 13302 13303
all 13304
all 13305
imp 13306 89
all 13307
imp 13308 89
imp 1068 89
all 13310
imp 729 89
all 13312
imp 13313 89
= 896 348
imp 13315 89
all 13316
imp 13317 89
imp 13318 89
imp 337 13319
imp 13320 89
imp 13321 89
all 13322
imp 13323 89
all 13324
spec 365 394 2092
spec 13325 142 13326
spec 13314 5 13327
= 184 2211
imp 13329 89
all 13330
imp 13331 89
imp 3565 13039
imp 13332 13333
all 13334
all 13335
imp 13336 89
all 13337
imp 13338 89
= 184 11306
imp 13340 89
all 13341
imp 13342 89
+ 11311 17
= 5 13344
imp 13345 89
all 13346
imp 13347 89
imp 13348 89
imp 13343 13349
imp 13350 89
imp 13151 13039
imp 713 13352
all 13353
all 13354
imp 13355 89
imp 13351 13356
imp 13357 89
imp 13358 89
all 13359
imp 12825 1777
imp 259 13361
all 13362
= 184 11335
imp 13364 89
all 13365
imp 13366 89
+ 11340 17
= 5 13368
imp 13369 89
all 13370
imp 13371 89
imp 13372 89
imp 13367 13373
imp 13374 89
= 542 3226
imp 13376 89
all 13377
imp 13378 89
imp 13379 89
imp 3224 13380
imp 13381 89
= 127 3226
imp 13383 89
all 13384
imp 13385 89
imp 13386 89
imp 3224 13387
imp 13388 89
imp 13382 13389
imp 5322 13390
all 13391
all 13392
imp 13393 89
imp 13375 13394
imp 13395 89
imp 13396 89
all 13397
imp 13398 89
imp 12825 13399
imp 13363 13400
imp 2318 13401
imp 294 2958
imp 259 13403
all 13404
= 184 914
imp 13406 89
all 13407
imp 13408 89
+ 919 17
= 5 13410
imp 13411 89
all 13412
imp 13413 89
imp 13414 89
imp 13409 13415
imp 13416 89
= 549 3558
imp 13418 89
all 13419
imp 13420 89
imp 13421 89
imp 3556 13422
imp 13423 89
= 127 3558
imp 13425 89
all 13426
imp 13427 89
imp 13428 89
imp 3556 13429
imp 13430 89
imp 13424 13431
imp 541 13432
all 13433
all 13434
imp 13435 89
imp 13417 13436
imp 13437 89
imp 13438 89
all 13439
imp 13440 89
imp 12557 13441
imp 13405 13442
imp 5280 13443
all 13444
= 720 551
imp 13446 89
all 13447
imp 13448 89
imp 13449 89
imp 548 13450
imp 13451 89
imp 13452 565
imp 541 13453
all 13454
all 13455
imp 13456 89
imp 537 13457
imp 13458 89
imp 13459 89
all 13460
imp 13461 89
imp 294 13462
imp 530 13463
imp 523 13464
all 13465
all 13466
spec 581 5 2092
spec 13467 127 13468
spec 13445 17 13469
spec 13402 1 13470
mp 389 13471 2092
= 8 549
imp 13473 89
all 13474
imp 13475 89
imp 13476 1777
imp 259 13477
spec 13478 1 2092
mp 259 13479 2092
imp 2460 123
imp 5189 13481
spec 140 1 2092
spec 139 127 13483
spec 13482 394 13484
mp 393 13485 2092
mp 11126 13486 2092
mp 12557 13480 13487
intro 13488
intro 13489
gen 13490
mp 401 13472 13491
= 7202 142
imp 13493 89
all 13494
imp 13495 89
= 25 720
imp 13497 89
all 13498
imp 13499 89
imp 11108 123
imp 13500 13501
spec 139 542 13483
spec 13502 127 13503
= 8 720
imp 13505 89
all 13506
imp 13507 89
imp 2207 13508
= 8 896
imp 13510 89
all 13511
imp 13512 89
imp 3233 13513
all 13514
= 903 348
imp 13516 89
all 13517
imp 13518 89
imp 13519 89
imp 337 13520
imp 13521 89
= 8 903
imp 13523 89
all 13524
imp 13525 89
imp 13522 13526
all 13527
all 13528
spec 586 542 2092
spec 13529 394 13530
spec 13515 17 13531
spec 13509 1 13532
mp 1068 13533 2092
mp 13476 13504 13534
mp 13496 13535 2092
mp 393 13492 13536
= 184 2542
imp 13538 89
all 13539
imp 13540 89
imp 3491 13389
imp 13541 13542
all 13543
all 13544
imp 13545 89
all 13546
imp 13547 89
spec 13546 1 2092
= 5 394
imp 13550 89
= 695 549
imp 13552 89
all 13553
imp 13554 89
= 7 1043
imp 13556 89
all 13557
imp 13558 89
+ 1048 5
= 542 13560
imp 13561 89
all 13562
imp 13563 89
imp 13564 89
imp 13559 13565
imp 13566 89
= 142 13560
imp 13568 89
all 13569
imp 13570 89
imp 13571 89
imp 13559 13572
imp 13573 89
imp 13567 13574
imp 13555 13575
= 394 3558
imp 13577 89
all 13578
imp 13579 89
imp 13580 89
imp 3556 13581
imp 13582 89
imp 13424 13583
imp 11062 13584
all 13585
spec 13586 5 2092
spec 13576 1 13587
mp 713 13588 2092
imp 3423 13567
imp 13555 13590
imp 10759 13424
imp 11062 13592
all 13593
spec 13594 5 2092
spec 13591 1 13595
mp 713 13596 2092
mp 3565 13597 2092
mp 13151 13589 13598
intro 13599
imp 769 4068
imp 136 13601
spec 225 5 2092
spec 13602 394 13603
imp 8639 136
spec 282 5 2092
spec 13605 394 13606
mp 13332 13607 2092
mp 5194 13604 13608
mp 13551 13609 2092
mp 713 13600 13610
mp 13039 2092 13611
intro 13612
= 184 3514
imp 13614 89
all 13615
imp 13616 89
+ 3519 17
= 142 13618
imp 13619 89
all 13620
imp 13621 89
imp 13622 89
imp 13617 13623
imp 13624 89
subst 1399 5 394 2092 4235
* 2542 720
s 13627
= 7 13628
imp 13629 89
all 13630
imp 13631 89
* 1 13628
+ 13633 5
= 142 13634
imp 13635 89
all 13636
imp 13637 89
imp 13638 89
imp 13632 13639
imp 13640 89
= 592 2252
imp 13642 89
all 13643
imp 13644 89
+ 2257 142
= 903 13646
imp 13647 89
all 13648
imp 13649 89
imp 13650 89
imp 13645 13651
imp 13652 89
= 2173 10911
imp 13654 89
all 13655
imp 13656 89
+ 10916 394
= 949 13658
imp 13659 89
all 13660
imp 13661 89
imp 13662 89
imp 13657 13663
imp 13664 89
imp 10924 2673
imp 13665 13666
spec 11183 127 11221
spec 13667 1 13668
mp 13653 13669 2092
mp 2265 13670 2092
subst 13641 127 1 13671 2092
intro 13672
= 184 3641
imp 13674 89
all 13675
imp 13676 89
+ 3646 17
= 949 13678
imp 13679 89
all 13680
imp 13681 89
imp 13682 89
imp 13677 13683
imp 13684 89
subst 3715 394 5 13626 4169
subst 13685 5 394 13686 2092
mp 2265 13673 13687
subst 13625 394 5 13626 13688
mp 13039 2092 13689
intro 13690
mp 13551 13613 13691
intro 13692
dne 13693
intro 13694
intro 13695
gen 13696
gen 13697
mp 13336 13549 13698
intro 13699
intro 13700
mp 13355 2092 2092
intro 13702
intro 13703
mp 13357 2092 13704
intro 13705
dne 13706
mp 13355 13701 13707
intro 13708
mp 13351 2092 2092
intro 13710
intro 13711
mp 13357 2092 13712
intro 13713
dne 13714
mp 13351 13709 13715
intro 13716
mp 13358 13717 2092
mp 13548 2092 13718
intro 13719
gen 13720
mp 13360 13537 13721
intro 13722
dne 13723
mp 13339 2092 13724
intro 13725
gen 13726
mp 13311 13328 13727
intro 13728
dne 13729
mp 13309 2092 13730
intro 13731
gen 13732
mp 13258 13298 13733
intro 13734
dne 13735
intro 13736
imp 201 123
imp 9931 13738
spec 139 208 13483
spec 13739 17 13740
spec 117 1 2092
mp 117 13741 13742
mp 453 13743 2092
mp 294 13737 13744
intro 13745
intro 13746
gen 13747
mp 13273 13297 13748
mp 13261 13264 13749
intro 13750
intro 13751
intro 13752
gen 13753
gen 13754
gen 13755
gen 13756
mp 694 13252 13757
intro 13758
+ 500 5
= 13760 394
imp 13761 89
all 13762
imp 13763 89
imp 13764 89
imp 646 13765
imp 13766 89
+ 500 17
= 13768 394
imp 13769 89
all 13770
imp 13771 89
imp 13772 89
imp 490 13773
imp 13774 89
= 695 11306
imp 13776 89
all 13777
imp 13778 89
* 11306 1
+ 13780 127
= 13781 542
imp 13782 89
all 13783
imp 13784 89
imp 13785 89
imp 13779 13786
imp 13787 89
+ 13780 5
= 13789 542
imp 13790 89
all 13791
imp 13792 89
imp 13793 89
imp 11310 13794
imp 13795 89
imp 13796 768
imp 13788 13797
* 11335 1
+ 13799 17
= 13800 549
imp 13801 89
all 13802
imp 13803 89
imp 13804 89
imp 13367 13805
imp 13806 89
+ 13799 5
= 13808 549
imp 13809 89
all 13810
imp 13811 89
imp 13812 89
imp 11339 13813
imp 13814 89
imp 13815 119
imp 13807 13816
all 13817
= 617 720
imp 13819 89
all 13820
imp 13821 89
imp 13822 89
imp 616 13823
imp 13824 89
= 319 720
imp 13826 89
all 13827
imp 13828 89
imp 13829 89
imp 317 13830
imp 13831 89
imp 13832 119
imp 13825 13833
all 13834
all 13835
spec 636 142 2092
spec 13836 332 13837
spec 13818 5 13838
spec 13798 1 13839
imp 11319 13796
* 544 1
+ 13842 5
= 13843 549
imp 13844 89
all 13845
imp 13846 89
imp 13847 89
imp 548 13848
imp 13849 89
imp 558 13850
all 13851
= 720 348
imp 13853 89
all 13854
imp 13855 89
imp 13856 89
imp 337 13857
imp 13858 89
= 339 720
imp 13860 89
all 13861
imp 13862 89
imp 13863 89
imp 337 13864
imp 13865 89
imp 13859 13866
all 13867
all 13868
spec 641 142 2092
spec 13869 127 13870
spec 13852 17 13871
spec 13841 5 13872
mp 499 13873 2092
mp 13775 13840 13874
spec 13841 1 13872
mp 654 13876 2092
mp 13767 13875 13877
intro 13878
intro 13879
gen 13880
gen 13881
gen 13882
gen 13883
gen 13884
mp 661 13759 13885
intro 13886
mp 337 2092 2092
intro 13888
intro 13889
mp 354 2092 13890
intro 13891
dne 13892
mp 337 2092 13893
mp 352 2092 2092
intro 13895
intro 13896
mp 354 2092 13897
intro 13898
dne 13899
spec 13770 1 2092
* 458 5
+ 13902 17
= 13903 1
subst 5657 142 348 2092 12678
= 13903 42
= 500 491
spec 66 333 2092
spec 13907 1 13908
refl 339
law 13910
subst 13906 338 347 13909 13911
subst 13904 348 142 13905 13912
mp 340 13901 13913
intro 13914
mp 13772 2092 13915
intro 13916
gen 13917
mp 351 13900 13918
intro 13919
dne 13920
mp 343 13894 13921
intro 13922
intro 13923
gen 13924
gen 13925
gen 13926
gen 13927
mp 642 13887 13928
intro 13929
imp 603 89
all 13931
+ 598 17
= 599 13933
= 6583 7001
imp 13935 11798
spec 12670 17 12671
spec 13936 598 13937
+ 8531 142
= 13939 1
* 593 1
+ 13941 127
+ 8531 127
= 13942 13943
= 695 593
imp 13945 89
all 13946
imp 13947 89
+ 12788 127
= 13949 542
+ 13941 142
= 13951 542
imp 13952 219
imp 13950 13953
imp 11131 13954
= 2173 2542
imp 13956 89
all 13957
imp 13958 89
+ 12904 142
= 13960 549
* 2211 1
+ 13962 394
= 13963 549
imp 13964 219
imp 13961 13965
imp 13959 13966
all 13967
= 2212 2582
imp 13969 89
all 13970
imp 13971 89
+ 13091 394
= 13973 720
* 2542 1
+ 13975 17
= 13976 720
imp 13977 219
imp 13974 13978
imp 13972 13979
all 13980
all 13981
= 592 11690
imp 13983 89
all 13984
imp 13985 89
* 2582 5
+ 13987 127
= 13988 896
* 2582 1
+ 13990 17
= 13991 896
imp 13992 219
imp 13989 13993
imp 13986 13994
all 13995
all 13996
all 13997
all 12602
spec 611 394 2092
spec 13999 142 14000
spec 13998 17 14001
spec 13982 127 14002
spec 13968 1 14003
spec 13955 5 14004
mp 13948 14005 2092
mp 603 14006 2092
mp 600 14007 2092
mp 123 8125 14008
= 2173 2211
imp 14010 89
all 14011
imp 14012 89
= 13939 542
= 13942 542
imp 14015 294
imp 14014 14016
imp 14013 14017
= 2212 2542
imp 14019 89
all 14020
imp 14021 89
+ 12904 394
= 14023 549
+ 13962 142
= 14025 549
imp 14026 219
imp 14024 14027
imp 14022 14028
all 14029
= 2621 2582
imp 14031 89
all 14032
imp 14033 89
+ 13091 542
= 14035 720
imp 14036 13978
imp 14034 14037
all 14038
all 14039
spec 13998 127 14001
spec 14040 17 14041
spec 14030 5 14042
spec 14018 1 14043
mp 597 14044 2092
mp 600 14045 2092
mp 603 14046 2092
mp 219 14009 14047
subst 1399 5 1 14048 4235
subst 1205 1 5 14049 6115
refl 13933
law 14051
subst 13944 5 1 14050 14052
= 1 13949
refl 602
law 14055
subst 14054 602 394 2092 14056
subst 4136 602 13933 14053 14057
subst 13940 394 13933 14058 2092
mp 13934 13938 14059
mp 3178 2092 14060
intro 14061
gen 14062
mp 13932 2092 14063
intro 14064
dne 14065
mp 37 2092 14066
intro 14067
gen 14068
mp 620 2092 14069
intro 14070
dne 14071
intro 14072
mp 628 2092 2092
intro 14074
intro 14075
mp 630 2092 14076
intro 14077
dne 14078
mp 628 14073 14079
intro 14080
mp 317 2092 2092
intro 14082
intro 14083
mp 630 2092 14084
intro 14085
dne 14086
mp 317 14081 14087
intro 14088
mp 631 14089 2092
intro 14090
mp 621 2092 2092
intro 14092
intro 14093
mp 623 2092 14094
intro 14095
dne 14096
mp 621 14091 14097
intro 14098
intro 8028
intro 14100
mp 623 2092 14101
intro 14102
dne 14103
mp 616 14099 14104
intro 14105
mp 624 14106 2092
intro 14107
intro 14108
gen 14109
gen 14110
gen 14111
gen 14112
mp 637 13930 14113
intro 14114
s 13939
+ 14116 1
= 14117 13939
imp 14118 89
all 14119
imp 14120 89
spec 196 599 2092
+ 13949 1
= 14123 13939
imp 14124 89
all 14125
imp 14126 89
= 14117 13949
imp 14128 89
all 14129
imp 14130 89
* 2211 127
+ 14132 394
s 14133
+ 14134 1
+ 8544 142
= 14135 14136
imp 14137 89
all 14138
imp 14139 89
+ 14136 1
= 14141 5
imp 14142 89
all 14143
imp 14144 89
= 14135 5
imp 14146 89
all 14147
imp 14148 89
imp 14145 14149
imp 14140 14150
* 2542 142
+ 14152 542
s 14153
+ 14154 1
= 14155 17
imp 14156 89
all 14157
imp 14158 89
= 14155 5
imp 14160 89
all 14161
imp 14162 89
imp 123 14163
imp 14159 14164
all 14165
s 599
spec 140 14167 2092
spec 14166 602 14168
spec 14151 599 14169
+ 8531 593
+ 14171 1
= 14172 13949
imp 14173 89
all 14174
imp 14175 89
= 14117 14171
imp 14177 89
all 14178
imp 14179 89
+ 14132 2211
= 14135 14181
imp 14182 89
all 14183
imp 14184 89
+ 14181 1
= 14186 5
imp 14187 89
all 14188
imp 14189 89
imp 14190 14149
imp 14185 14191
+ 598 591
spec 14166 14193 14168
spec 14192 602 14194
+ 8531 591
+ 14196 1
= 14197 14171
imp 14198 89
all 14199
imp 14200 89
= 14117 14196
imp 14202 89
all 14203
imp 14204 89
+ 14132 593
= 14135 14206
imp 14207 89
all 14208
imp 14209 89
+ 14206 1
= 14211 5
imp 14212 89
all 14213
imp 14214 89
imp 14215 14149
imp 14210 14216
+ 598 313
spec 14166 14218 14168
spec 14217 14193 14219
= 14167 14218
= 14116 1
imp 14222 14149
spec 125 14167 2092
spec 14223 14218 14224
= 1 14196
addS 598 127
law 14227
refl 14218
law 14229
subst 14226 14218 14167 14228 14230
mp 14221 14225 14231
mp 14205 14220 14232
= 8532 8531
imp 14234 89
all 14235
imp 14236 89
+ 14132 1
= 14238 14132
imp 14239 89
all 14240
imp 14241 89
+ 14132 5
= 14211 14243
imp 14244 89
all 14245
imp 14246 89
imp 2372 14247
imp 14242 14248
+ 14152 1
= 14250 14152
imp 14251 89
all 14252
imp 14253 89
+ 14152 17
+ 14255 1
+ 14152 5
= 14256 14257
imp 14258 89
all 14259
imp 14260 89
imp 123 14261
imp 14254 14262
all 14263
* 2582 394
+ 14265 1
= 14266 127
imp 14267 89
all 14268
imp 14269 89
+ 14265 17
+ 14271 1
= 14272 150
imp 14273 89
all 14274
imp 14275 89
imp 123 14276
imp 14270 14277
all 14278
all 14279
spec 159 598 2092
spec 14280 598 14281
spec 14264 313 14282
spec 14249 591 14283
spec 107 598 2092
mp 14237 14284 14285
mp 597 14286 2092
mp 14201 14233 14287
mp 14180 14195 14288
+ 12788 1
= 14290 13949
imp 14291 89
all 14292
imp 14293 89
= 14172 12788
imp 14295 89
all 14296
imp 14297 89
= 14186 8544
imp 14299 89
all 14300
imp 14301 89
= 8545 5
imp 14303 89
all 14304
imp 14305 89
imp 14306 14190
imp 14302 14307
+ 14152 2542
+ 14309 1
= 14310 17
imp 14311 89
all 14312
imp 14313 89
= 14310 5
imp 14315 89
all 14316
imp 14317 89
imp 123 14318
imp 14314 14319
all 14320
spec 140 14193 2092
spec 14321 601 14322
spec 14308 602 14323
* 593 183
+ 14325 1
= 14326 12788
imp 14327 89
all 14328
imp 14329 89
= 14172 14325
imp 14331 89
all 14332
imp 14333 89
* 2211 313
= 14186 14335
imp 14336 89
all 14337
imp 14338 89
+ 14335 1
= 14340 5
imp 14341 89
all 14342
imp 14343 89
imp 14344 14190
imp 14339 14345
* 591 6
spec 14321 14347 14322
spec 14346 601 14348
= 14193 14347
= 14171 1
imp 14351 14190
spec 125 14193 2092
spec 14352 14347 14353
= 1 14325
mulS 591 5
law 14356
refl 14347
law 14358
subst 14355 14347 14193 14357 14359
mp 14350 14354 14360
mp 14334 14349 14361
= 14340 12904
imp 14363 89
all 14364
imp 14365 89
imp 4068 14366
imp 2614 14367
= 2621 2542
imp 14369 89
all 14370
imp 14371 89
= 9779 13091
imp 14373 89
all 14374
imp 14375 89
imp 123 14376
imp 14372 14377
all 14378
= 3639 127
imp 14380 89
all 14381
imp 14382 89
* 2582 17
+ 14384 1
= 14385 163
imp 14386 89
all 14387
imp 14388 89
imp 123 14389
imp 14383 14390
all 14391
all 14392
spec 172 591 2092
spec 14393 591 14394
spec 14379 6 14395
spec 14368 1 14396
mp 2610 14397 2636
mp 201 14398 2092
mp 14330 14362 14399
mp 14298 14324 14400
= 602 602
spec 14292 17 2092
mp 14402 14403 14056
intro 14404
mp 14294 14401 14405
mp 14176 14289 14406
mp 14131 14170 14407
= 602 599
= 13949 1
imp 14410 14145
spec 125 602 2092
spec 14411 599 14412
= 1 13939
refl 599
law 14415
subst 14414 599 394 2092 14416
subst 14410 394 599 14417 2092
mp 14409 14413 14418
mp 14127 14408 14419
mp 14121 14122 14420
intro 14421
mp 201 14422 10539
intro 14423
dne 14424
intro 14425
intro 14426
intro 14427
gen 14428
gen 14429
gen 14430
gen 14431
gen 14432
gen 14433
mp 612 14115 14434
intro 14435
mp 219 9105 7713
imp 768 136
spec 125 5 2092
spec 14438 1 14439
subst 1205 1 5 2092 6115
mp 119 14440 14441
mp 123 2092 14442
intro 14443
mp 1321 14437 14444
intro 14445
gen 14446
gen 14447
mp 590 14436 14448
intro 14449
+ 5 347
= 14451 142
spec 5187 347 2092
* 5 458
+ 17 14454
= 14455 1
spec 5716 347 5717
subst 14456 348 142 13905 14457
mp 14452 14453 14458
intro 14459
mp 5189 2092 14460
intro 14461
gen 14462
mp 351 13900 14463
intro 14464
dne 14465
intro 14466
gen 14467
gen 14468
gen 14469
gen 14470
mp 587 14450 14471
intro 14472
* 1913 1
* 11306 17
s 14475
= 14474 14476
imp 14477 89
all 14478
imp 14479 89
imp 786 14480
all 14481
imp 14482 89
all 14483
imp 219 398
imp 259 14485
all 14486
* 3261 1
* 878 17
s 14489
= 14488 14490
imp 14491 89
all 14492
imp 14493 89
imp 453 14494
all 14495
imp 14496 89
all 14497
imp 14498 89
imp 14487 14499
imp 389 14500
spec 472 17 2092
spec 14501 5 14502
mp 523 14503 2092
mp 530 14504 2092
+ 11311 127
= 5 14506
imp 14507 89
all 14508
imp 14509 89
imp 14510 89
imp 13779 14511
imp 14512 89
imp 729 13039
imp 713 14514
all 14515
all 14516
imp 14517 89
imp 14513 14518
imp 14519 89
imp 14520 89
all 14521
imp 14522 89
s 13902
* 457 394
+ 14525 17
* 14524 14526
+ 394 14527
= 14528 492
imp 14529 89
all 14530
imp 14531 89
imp 14532 89
imp 490 14533
imp 14534 89
* 11335 127
s 14536
* 11334 549
+ 14538 142
* 14537 14539
+ 549 14540
= 14541 551
imp 14542 89
all 14543
imp 14544 89
imp 14545 89
imp 548 14546
imp 14547 89
imp 558 14548
imp 541 14549
all 14550
all 14551
imp 14552 89
imp 14535 14553
imp 14554 89
s 338
* 332 142
+ 14557 5
* 14556 14558
+ 142 14559
spec 14521 14560 2092
= 25 457
imp 14562 89
all 14563
imp 14564 89
spec 8640 332 8641
= 143 457
imp 14567 89
all 14568
imp 14569 89
imp 2460 136
imp 12553 14571
all 2451
spec 140 5 2092
spec 14573 127 14574
spec 14572 332 14575
mp 5107 14576 2092
+ 862 1
= 14578 457
imp 14579 89
all 14580
imp 14581 89
= 143 862
imp 14583 89
all 14584
imp 14585 89
= 2452 1014
imp 14587 89
all 14588
imp 14589 89
+ 1014 1
= 14591 5
imp 14592 89
all 14593
imp 14594 89
imp 14595 2460
imp 14590 14596
spec 3692 9419 3693
spec 14597 332 14598
= 127 9419
spec 7583 9419 7584
= 1 862
spec 56 127 2092
refl 9419
law 14604
subst 14602 9419 127 14603 14605
mp 14600 14601 14606
mp 14586 14599 14607
= 14591 598
imp 14609 89
all 14610
imp 14611 89
imp 2460 14612
imp 12515 14613
= 246 593
imp 14615 89
all 14616
imp 14617 89
+ 9357 1
= 14619 12788
imp 14620 89
all 14621
imp 14622 89
imp 123 14623
imp 14618 14624
all 14625
= 14619 163
imp 14627 89
all 14628
imp 14629 89
imp 123 14630
imp 523 14631
all 14632
all 14633
spec 172 51 2092
spec 14634 183 14635
spec 14626 127 14636
spec 14614 127 14637
spec 250 17 2092
mp 12511 14638 14639
spec 107 127 2092
mp 8888 14640 14641
mp 14582 14608 14642
mp 14570 14577 14643
mp 14565 14566 14644
mp 490 2092 14645
* 1 14558
+ 14647 142
* 14648 333
+ 14649 5
= 14560 14650
spec 14530 14648 2092
s 500
* 14653 14526
+ 394 14654
* 1 14526
+ 14656 394
* 14657 458
+ 14658 17
= 14655 14659
s 13780
* 11305 542
+ 14662 5
* 14661 14663
+ 542 14664
* 1 14663
+ 14666 542
* 14667 11306
+ 14668 5
= 14665 14669
all 14670
s 13799
* 11334 17
+ 14673 5
* 14672 14674
+ 17 14675
* 1 14674
+ 14677 17
* 14678 11335
+ 14679 5
= 14676 14680
all 14681
all 14682
spec 485 332 2092
spec 14683 142 14684
spec 14671 5 14685
spec 14660 1 14686
mp 14651 14652 14687
intro 14688
mp 14532 14646 14689
intro 14690
mp 14535 2092 14691
= 13842 14540
imp 14693 89
all 14694
imp 14695 89
= 720 13410
imp 14697 89
all 14698
imp 14699 89
imp 14700 89
imp 13409 14701
imp 14702 89
* 914 1
= 14704 5
imp 14705 89
all 14706
imp 14707 89
+ 720 5
= 14709 13410
imp 14710 89
all 14711
imp 14712 89
imp 14713 89
imp 13409 14714
imp 14715 89
imp 14708 14716
imp 14703 14717
+ 14662 127
* 14476 14719
= 184 3535
imp 14721 89
all 14722
imp 14723 89
+ 3540 17
= 896 14725
imp 14726 89
all 14727
imp 14728 89
imp 14729 89
imp 14724 14730
imp 14731 89
* 3535 1
= 14733 5
imp 14734 89
all 14735
imp 14736 89
+ 896 5
= 14738 14725
imp 14739 89
all 14740
imp 14741 89
imp 14742 89
imp 14724 14743
imp 14744 89
imp 14737 14745
imp 14732 14746
all 14747
* 898 1
= 14749 5
imp 14750 89
all 14751
imp 14752 89
+ 903 5
= 14754 905
imp 14755 89
all 14756
imp 14757 89
imp 14758 89
imp 902 14759
imp 14760 89
imp 14753 14761
imp 912 14762
all 14763
all 14764
+ 949 5
= 14766 492
imp 14767 89
all 14768
imp 14769 89
imp 14770 89
imp 490 14771
imp 14772 89
imp 504 14773
imp 11424 14774
all 14775
all 14776
all 14777
spec 518 542 2092
spec 14778 394 14779
spec 14765 5 14780
spec 14748 1 14781
spec 14718 14720 14782
mp 558 14783 2092
= 13842 14537
imp 14785 89
all 14786
imp 14787 89
* 2211 549
s 14789
* 14790 142
s 14791
= 14704 14792
imp 14793 89
all 14794
imp 14795 89
* 14792 5
= 14704 14797
imp 14798 89
all 14799
imp 14800 89
imp 14796 14801
= 14733 17
imp 14803 89
all 14804
imp 14805 89
= 14733 69
imp 14807 89
all 14808
imp 14809 89
imp 14806 14810
all 14811
spec 279 1913 2092
spec 14812 14476 14813
spec 14802 14719 14814
* 3235 1
= 14816 14792
imp 14817 89
all 14818
imp 14819 89
imp 2130 14820
spec 14821 5 2092
mp 541 14822 2092
mp 14788 14815 14823
mp 14696 14784 14824
intro 14825
intro 14826
gen 14827
gen 14828
mp 14552 14692 14829
intro 14830
mp 14555 14561 14831
intro 14832
mp 14523 2092 14833
intro 14834
gen 14835
mp 14484 14505 14836
intro 14837
dne 14838
intro 14839
intro 14840
intro 14841
gen 14842
gen 14843
gen 14844
gen 14845
mp 582 14473 14846
intro 14847
mp 490 2092 2092
intro 14849
intro 14850
mp 498 2092 14851
intro 14852
dne 14853
mp 490 2092 14854
mp 496 2092 2092
intro 14856
intro 14857
mp 498 2092 14858
intro 14859
dne 14860
+ 542 17
= 14862 14506
imp 14863 89
all 14864
imp 14865 89
= 13780 17
imp 14867 89
all 14868
+ 549 127
+ 11340 142
= 14870 14871
imp 14872 89
all 14873
imp 14874 89
* 8 11306
+ 14876 127
= 14862 14877
spec 14873 8 2092
* 18 11335
+ 14880 142
= 7001 14881
* 5 11306
+ 14883 127
refl 542
law 14885
subst 3730 542 14884 2092 14886
* 17 11335
+ 14888 142
+ 14889 1
= 14890 14881
* 11335 5
= 1 14892
refl 13780
law 14894
subst 14893 13780 17 2092 14895
subst 1501 17 13780 14896 2899
+ 14889 14892
= 14898 1
* 1 4654
* 5 4654
* 5 394
+ 14902 127
+ 14901 14903
+ 5 14904
+ 4892 14905
+ 14900 14906
+ 1 14907
= 1 14881
= 14881 1
+ 14901 14902
+ 5 14911
+ 4892 14912
+ 14900 14913
+ 1 14914
+ 14915 127
* 5 4720
* 17 4720
+ 14918 6575
+ 17 14919
+ 6717 14920
+ 14917 14921
+ 5 14922
+ 14923 142
= 14924 1
+ 14914 127
+ 1 14926
+ 14922 142
+ 5 14928
= 14929 8
= 14928 1
+ 14913 127
+ 14900 14932
+ 14921 142
+ 14917 14934
+ 14917 1
= 14935 14936
= 14934 1
+ 14912 127
+ 4892 14939
+ 14920 142
+ 6717 14941
+ 6717 1
= 14942 14943
= 14941 1
+ 14911 127
+ 5 14946
+ 14919 142
+ 17 14948
= 14949 25
+ 14919 1
+ 6575 1
+ 14918 14952
= 14951 14953
* 542 549
* 127 14955
+ 14956 5
+ 14957 1
+ 14956 8
= 14958 14959
all 14960
spec 23 14901 2092
spec 14961 14902 14962
spec 14954 127 14963
refl 14947
law 14965
subst 14950 14946 14904 14964 14966
+ 14920 1
+ 17 14951
= 14968 14969
spec 10324 14911 10325
spec 14970 127 14971
subst 14945 14947 14905 14967 14972
refl 14940
law 14974
subst 14944 14939 14905 14973 14975
+ 14921 1
+ 6717 14968
= 14977 14978
+ 6719 5
+ 14980 1
+ 6719 8
= 14981 14982
all 14983
spec 23 4892 2092
spec 14984 14912 14985
spec 14979 127 14986
subst 14938 14940 14906 14976 14987
refl 14933
law 14989
subst 14937 14932 14906 14988 14990
+ 14922 1
+ 14917 14977
= 14992 14993
* 17 14955
+ 14995 5
+ 14996 1
+ 14995 8
= 14997 14998
all 14999
spec 23 14900 2092
spec 15000 14913 15001
spec 14994 127 15002
subst 14931 14933 14907 14991 15003
refl 14927
law 15005
subst 14930 14926 14907 15004 15006
+ 14923 1
+ 5 14992
= 15008 15009
spec 23 1 2092
spec 22 14914 15011
spec 15010 127 15012
subst 14925 14927 14908 15007 15013
= 14881 6583
= 14880 1
+ 4654 394
+ 51 15017
* 13 15018
+ 4720 542
+ 51 15020
* 7417 15021
= 15022 1
+ 14900 4892
+ 1 15024
+ 15025 14912
+ 14917 6717
+ 5 15027
+ 15028 14920
= 15029 1
+ 15024 14912
+ 1 15031
+ 15027 14920
+ 5 15033
= 15034 8
+ 15027 1
+ 14917 14943
= 15036 15037
spec 15000 4892 15001
spec 15038 14912 15039
refl 15032
law 15041
subst 15035 15031 14914 15040 15042
+ 15028 1
+ 5 15036
= 15044 15045
spec 22 15024 15011
spec 15046 14912 15047
subst 15030 15032 14915 15043 15048
* 1 15018
* 5 15018
+ 15050 15051
* 5 15021
* 17 15021
+ 15053 15054
= 15055 1
+ 15025 15051
+ 15028 15054
= 15058 15044
= 15054 1
* 5 15017
+ 10005 15061
* 17 15020
+ 4424 15063
= 15064 1
+ 5 15061
+ 17 15063
= 15067 25
+ 4720 1
* 17 15069
+ 14918 70
= 15070 15071
* 127 8
+ 163 268
= 15073 15074
all 15075
spec 74 5 2092
spec 15076 4654 15077
spec 15072 394 15078
refl 15066
law 15080
subst 15068 15061 14911 15079 15081
+ 1 15063
= 15064 15083
refl 15062
law 15085
subst 15084 10005 5 8708 15086
subst 15065 15066 14912 15082 15087
* 17 246
+ 4424 70
= 15089 15090
spec 15076 51 15077
spec 15091 15017 15092
subst 15060 15062 14912 15088 15093
refl 15057
law 15095
subst 15059 15051 14912 15094 15096
+ 1 15054
= 15055 15098
= 15053 1
* 1 15017
+ 52 15101
* 5 15020
+ 10005 15103
= 15104 1
+ 1 15101
+ 5 15103
= 15107 8
* 5 15069
+ 14917 59
= 15109 15110
spec 73 4654 10016
spec 15111 394 15112
refl 15106
law 15114
subst 15108 15101 15024 15113 15115
+ 1 15103
= 15104 15117
refl 15102
law 15119
subst 15118 52 1 10009 15120
subst 15105 15106 15025 15116 15121
spec 10015 15017 10017
subst 15100 15102 15025 15122 15123
refl 15052
law 15125
subst 15099 15050 15025 15124 15126
subst 15056 15057 15026 15097 15127
* 7417 1
+ 59 70
= 15129 15130
spec 80 1 2092
spec 79 5 15132
spec 15131 15018 15133
subst 15023 15052 15026 15128 15134
subst 15023 15026 14915 15049 15135
* 13 11306
* 7417 11335
= 15138 15129
= 11335 1
+ 15017 51
+ 15020 51
= 15142 1
+ 51 394
+ 4654 15144
+ 4720 246
+ 51 15069
= 15146 15147
+ 14955 8
+ 14955 1
+ 5 15150
= 15149 15151
all 15152
spec 34 4654 2092
spec 15153 51 15154
spec 15148 394 15155
+ 394 51
+ 4654 15157
+ 542 51
+ 4720 15159
= 15160 15069
spec 7073 51 7074
refl 15158
law 15163
subst 15161 15157 15144 15162 15164
+ 15020 1
+ 4720 3681
= 15166 15167
+ 14955 5
+ 15169 1
= 15170 15149
all 15171
spec 23 4654 2092
spec 15172 394 15173
spec 15168 51 15174
subst 15143 15158 15145 15165 15175
subst 15143 15145 15018 15156 15176
s 15017
= 1 15142
+ 15017 0
s 15180
+ 15020 0
s 15182
= 15183 208
add0 15017
law 15185
refl 15181
law 15187
subst 15184 15180 15017 15186 15188
addS 15017 0
law 15190
subst 15143 15181 15178 15189 15191
refl 15141
law 15193
subst 15179 15141 15178 15192 15194
= 11335 208
= 11334 1
* 9692 394
* 15144 542
= 15199 1
+ 394 4654
spec 7073 4654 7074
+ 1014 4654
+ 847 4720
+ 1 4720
= 15204 15205
spec 56 394 2092
refl 15203
law 15208
subst 15206 1014 394 15207 15209
* 15144 1
+ 55 1588
= 15211 15212
spec 9718 142 9719
spec 15213 394 15214
subst 15200 15203 15201 15210 15215
subst 15200 15201 15017 15202 15216
= 11334 6602
= 593 1
spec 6709 51 6710
= 1 15157
= 15157 1
+ 394 0
s 15223
= 15224 208
add0 142
law 15226
refl 9732
law 15228
subst 15225 9731 142 15227 15229
addS 142 0
law 15231
subst 15222 9732 591 15230 15232
refl 9727
law 15234
subst 15221 9727 591 15233 15235
subst 15219 9727 9692 15220 15236
refl 11305
law 15238
subst 15218 591 9692 15237 15239
subst 15197 15198 15017 15217 15240
refl 11306
law 15242
subst 15196 11305 15017 15241 15243
subst 15140 15178 15141 15195 15244
subst 15140 15141 15018 15177 15245
refl 15137
law 15247
subst 15139 11306 15018 15246 15248
= 14880 11340
refl 14876
law 15251
subst 15250 8 13 7439 15252
subst 15016 15137 15019 15249 15253
subst 15016 15019 14915 15136 15254
refl 14877
law 15256
subst 15015 14876 14915 15255 15257
subst 14910 14916 14908 15014 15258
subst 14909 14877 14908 15259 15257
+ 14905 15025
+ 6575 142
+ 14918 15262
+ 17 15263
+ 15264 15028
= 15265 1
+ 4892 14904
+ 14900 15267
+ 1 15268
+ 5 15269
+ 6717 15263
+ 14917 15271
+ 5 15272
+ 17 15273
= 15274 1
+ 5 15268
+ 1 15276
+ 17 15272
+ 5 15278
= 15279 8
= 15278 1
+ 5 15267
+ 14900 15282
+ 17 15271
+ 14917 15284
= 15285 14936
+ 17 14943
+ 6717 25
= 15287 15288
spec 10308 4892 10309
spec 15289 14904 15290
refl 15283
law 15292
subst 15286 15282 14906 15291 15293
+ 17 14936
+ 14917 25
= 15295 15296
spec 10308 14900 10309
spec 15297 15267 15298
subst 15281 15283 14907 15294 15299
refl 15277
law 15301
subst 15280 15276 14907 15300 15302
spec 10308 1 10309
spec 32 15268 15304
subst 15275 15277 14908 15303 15305
+ 14904 15025
+ 5 15307
+ 15263 15028
+ 17 15309
= 15310 25
= 15309 1
+ 4892 14903
+ 14900 15313
+ 1 15314
+ 14901 15315
+ 6717 15262
+ 14917 15317
+ 5 15318
+ 14918 15319
= 15320 1
+ 14901 15314
+ 1 15322
+ 14918 15318
+ 5 15324
= 15325 8
= 15324 1
+ 14901 15313
+ 14900 15328
+ 14918 15317
+ 14917 15330
= 15331 14936
+ 14918 14943
+ 14918 1
+ 6717 15334
= 15333 15335
+ 14956 1
+ 5 15337
= 14959 15338
all 15339
spec 34 14901 2092
spec 15340 4892 15341
spec 15336 14903 15342
refl 15329
law 15344
subst 15332 15328 15267 15343 15345
+ 14918 14936
+ 14917 15334
= 15347 15348
spec 15340 14900 15341
spec 15349 15313 15350
subst 15327 15329 15268 15346 15351
refl 15323
law 15353
subst 15326 15322 15268 15352 15354
+ 14918 8
+ 5 15334
= 15356 15357
spec 15340 1 15341
spec 15358 15314 15359
subst 15321 15323 15269 15355 15360
+ 14903 15025
+ 14901 15362
+ 15262 15028
+ 14918 15364
= 15365 15334
= 15364 1
+ 4892 127
+ 14900 15368
+ 1 15369
+ 14902 15370
+ 6717 142
+ 14917 15372
+ 5 15373
+ 6575 15374
= 15375 1
+ 14902 15369
+ 1 15377
+ 6575 15373
+ 5 15379
= 15380 8
= 15379 1
+ 14902 15368
+ 14900 15383
+ 6575 15372
+ 14917 15385
= 15386 14936
+ 6575 14943
+ 6717 14952
= 15388 15389
+ 6645 8
+ 6645 1
+ 5 15392
= 15391 15393
all 15394
spec 34 14902 2092
spec 15395 4892 15396
spec 15390 127 15397
refl 15384
law 15399
subst 15387 15383 15313 15398 15400
+ 6575 14936
+ 14917 14952
= 15402 15403
spec 15395 14900 15396
spec 15404 15368 15405
subst 15382 15384 15314 15401 15406
refl 15378
law 15408
subst 15381 15377 15314 15407 15409
+ 6575 8
+ 5 14952
= 15411 15412
spec 15395 1 15396
spec 15413 15369 15414
subst 15376 15378 15315 15410 15415
+ 127 15025
+ 14902 15417
+ 142 15028
+ 6575 15419
= 15420 14952
= 15419 1
+ 127 15024
+ 1 15423
+ 142 15027
+ 5 15425
= 15426 8
= 15425 1
+ 127 4892
+ 14900 15429
+ 142 6717
+ 14917 15431
= 15432 14936
spec 6584 4892 6585
refl 15430
law 15435
subst 15433 15429 15368 15434 15436
+ 142 14936
+ 14917 143
= 15438 15439
+ 394 8
+ 5 2452
= 15441 15442
all 15443
spec 34 127 2092
spec 15444 14900 15445
spec 15440 4892 15446
subst 15428 15430 15369 15437 15447
refl 15424
law 15449
subst 15427 15423 15369 15448 15450
+ 142 8
+ 5 143
= 15452 15453
spec 15444 1 15445
spec 15454 15024 15455
subst 15422 15424 15370 15451 15456
refl 15418
law 15458
subst 15421 15417 15370 15457 15459
+ 15262 1
+ 6575 143
= 15461 15462
+ 6645 5
+ 15464 1
= 15465 15391
all 15466
spec 23 14902 2092
spec 15467 127 15468
spec 15463 15025 15469
subst 15367 15418 15371 15460 15470
subst 15367 15371 15315 15416 15471
refl 15363
law 15473
subst 15366 15362 15315 15472 15474
+ 15263 1
+ 14918 15461
= 15476 15477
spec 14961 14903 14962
spec 15478 15025 15479
subst 15312 15363 15316 15475 15480
subst 15312 15316 15269 15361 15481
refl 15308
law 15483
subst 15311 15307 15269 15482 15484
+ 15264 1
+ 17 15476
= 15486 15487
spec 10324 14904 10325
spec 15488 15025 15489
subst 15266 15308 15270 15485 15490
subst 15266 15270 14908 15306 15491
+ 14905 13780
+ 15264 14892
= 15494 15486
= 14892 1
* 15018 1
* 15021 5
= 15498 1
* 15017 1
+ 55 15500
* 15020 5
+ 9346 15502
= 15503 1
+ 1 15500
+ 5 15502
= 15506 8
= 15502 1
+ 4941 1588
* 4720 5
+ 15510 4734
= 15511 1
+ 14900 1588
+ 14917 4734
= 15514 14936
= 3608 6602
spec 66 394 2092
spec 15516 1 15517
refl 15513
law 15519
subst 15515 1588 4892 15518 15520
= 15511 7733
= 15510 1
* 142 4892
* 394 6717
= 15525 1
* 3193 394
* 14902 1
* 5 1588
= 15528 15529
spec 85 142 5010
spec 15530 394 15531
* 1620 394
* 1586 542
= 15534 6602
spec 4893 1 4894
refl 15533
law 15537
subst 15535 1620 3193 15536 15538
= 1 15534
spec 10565 1 10566
spec 4926 394 15541
subst 15540 15533 15524 15542 15538
subst 15526 15533 15527 15539 15543
subst 15526 15527 14900 15532 15544
* 394 4734
= 15546 1588
refl 4942
law 15548
subst 15547 1588 4892 15518 15549
* 4720 1
* 394 3608
= 15551 15552
spec 10565 394 10566
spec 15553 1 15554
subst 15523 4942 15524 15550 15555
subst 15523 15524 14900 15545 15556
refl 15509
law 15558
subst 15522 4941 14900 15557 15559
subst 15512 15513 15024 15521 15560
* 15020 1
+ 15551 3608
= 15562 15563
* 15169 1
* 14955 1
+ 15566 59
= 15565 15567
all 15568
spec 80 4654 2092
spec 15569 394 15570
spec 15564 1 15571
subst 15508 15509 15024 15561 15572
refl 15505
law 15574
subst 15507 15500 15024 15573 15575
+ 1 15502
= 15503 15577
refl 15501
law 15579
subst 15578 55 1 9402 15580
subst 15504 15505 15025 15576 15581
* 15021 1
+ 55 15562
= 15583 15584
spec 9718 15017 9719
spec 15585 1 15586
subst 15499 15501 15025 15582 15587
= 14892 64
subst 15589 11306 15018 15246 14895
subst 15496 15497 15025 15588 15590
refl 15493
law 15592
subst 15495 13780 15025 15591 15593
+ 1 14892
= 14898 15595
= 14889 1
= 14889 6583
= 14888 1
= 14888 70
refl 14883
law 15601
subst 15600 11306 15018 15246 15602
subst 15599 15051 14912 15094 15603
refl 14884
law 15605
subst 15598 14883 14912 15604 15606
subst 15597 14939 14905 14973 15607
+ 14884 13780
refl 15609
law 15610
subst 15596 14884 14905 15608 15611
subst 14899 15493 15261 15594 15612
subst 14899 15261 14908 15492 15613
subst 14899 14908 14877 15260 15614
subst 14891 13780 17 14897 15615
subst 14882 14884 542 14887 15616
mp 14878 14879 15617
intro 15618
mp 14875 2092 15619
intro 15620
gen 15621
mp 14869 2092 15622
intro 15623
dne 15624
mp 14866 2092 15625
intro 15626
gen 15627
mp 495 14861 15628
intro 15629
dne 15630
mp 509 14855 15631
intro 15632
intro 15633
intro 15634
gen 15635
gen 15636
gen 15637
gen 15638
gen 15639
mp 519 14848 15640
intro 15641
* 696 752
+ 127 15643
= 15644 1
* 1 3191
* 17 8725
* 1 15647
+ 17 929
+ 5 15649
+ 15648 15650
+ 4994 15651
+ 15646 15652
+ 64 15653
* 5 752
+ 15655 127
* 15656 591
+ 15657 17
= 1 15658
= 15658 1
+ 15648 15649
+ 4994 15661
+ 15646 15662
+ 64 15663
+ 15664 5
* 5 945
* 127 8773
* 5 15667
+ 127 3189
+ 15668 15669
+ 4897 15670
+ 15666 15671
+ 1069 15672
+ 15673 17
= 15674 1
+ 15663 5
+ 64 15676
+ 15672 17
+ 1069 15678
+ 1069 1
= 15679 15680
= 15678 1
+ 15662 5
+ 15646 15683
+ 15671 17
+ 15666 15685
+ 15666 1
= 15686 15687
= 15685 1
+ 15661 5
+ 4994 15690
+ 15670 17
+ 4897 15692
+ 4897 1
= 15693 15694
= 15692 1
+ 15649 5
+ 15648 15697
+ 15669 17
+ 15668 15699
+ 15668 1
= 15700 15701
= 15699 1
+ 5 929
+ 17 15704
+ 127 25
+ 17 128
= 15706 15707
all 15454
spec 34 17 2092
spec 15709 5 15710
spec 15708 929 15711
+ 929 5
+ 17 15713
+ 3189 17
+ 127 15715
= 15716 128
+ 3189 1
+ 1 3189
= 15718 15719
spec 15 929 2092
spec 15720 5 15721
refl 15714
law 15723
subst 15717 15713 15704 15722 15724
+ 15669 1
+ 127 15718
= 15726 15727
= 7478 15452
all 15729
spec 23 17 2092
spec 15730 929 15731
spec 15728 5 15732
subst 15703 15714 15705 15725 15733
subst 15703 15705 15650 15712 15734
refl 15698
law 15736
subst 15702 15697 15650 15735 15737
+ 15670 1
+ 15668 15726
= 15739 15740
* 142 8869
* 17 15742
+ 15743 5
+ 15744 1
+ 15743 8
= 15745 15746
all 15747
spec 23 15648 2092
spec 15748 15649 15749
spec 15741 5 15750
subst 15696 15698 15651 15738 15751
refl 15691
law 15753
subst 15695 15690 15651 15752 15754
+ 15671 1
+ 4897 15739
= 15756 15757
* 17 4654
+ 15759 5
+ 15760 1
+ 15759 8
= 15761 15762
all 15763
spec 23 4994 2092
spec 15764 15661 15765
spec 15758 5 15766
subst 15689 15691 15652 15755 15767
refl 15684
law 15769
subst 15688 15683 15652 15768 15770
+ 15672 1
+ 15666 15756
= 15772 15773
* 17 4570
+ 15775 5
+ 15776 1
+ 15775 8
= 15777 15778
all 15779
spec 23 15646 2092
spec 15780 15662 15781
spec 15774 5 15782
subst 15682 15684 15653 15771 15783
refl 15677
law 15785
subst 15681 15676 15653 15784 15786
+ 15673 1
+ 1069 15772
= 15788 15789
+ 15713 1
+ 929 8
= 15791 15792
all 15793
spec 23 64 2092
spec 15794 15663 15795
spec 15790 5 15796
subst 15675 15677 15654 15787 15797
= 15658 42
= 15657 1
+ 4994 17
+ 64 15801
* 15802 9690
+ 4897 127
+ 1069 15804
* 15805 9692
= 15806 1
+ 64 15646
+ 15808 15662
+ 1069 15666
+ 15810 1
+ 1069 15687
= 15811 15812
spec 15794 15646 15795
spec 15813 15662 15814
* 64 9690
* 15801 9690
+ 15816 15817
* 1069 9692
* 15804 9692
+ 15819 15820
= 15821 1
+ 15808 15817
+ 15810 15820
= 15824 15811
= 15820 1
+ 4994 15648
+ 15827 15649
+ 4897 15668
+ 15829 1
+ 4897 15701
= 15830 15831
spec 15764 15648 15765
spec 15832 15649 15833
* 4994 9690
* 17 9690
+ 15835 15836
* 4897 9692
* 127 9692
+ 15838 15839
= 15840 1
+ 15827 15836
+ 15829 15839
= 15843 15830
= 15839 1
+ 4424 929
* 127 51
+ 15847 3189
= 15848 15719
refl 15846
law 15850
subst 15849 4424 17 4425 15851
* 127 246
+ 15847 268
= 15853 15854
* 142 8
+ 761 1620
= 15856 15857
all 15858
spec 74 17 2092
spec 15859 51 15860
spec 15855 127 15861
subst 15845 15846 15649 15852 15862
refl 15842
law 15864
subst 15844 15836 15649 15863 15865
+ 1 15839
= 15840 15867
= 15838 1
* 4994 51
* 4994 127
+ 15870 15871
* 4897 51
* 4897 142
+ 15873 15874
= 15875 1
+ 4994 15871
+ 4897 15874
= 15878 15694
= 15874 1
* 929 127
* 1 15881
* 3189 142
* 5 15883
= 15884 59
spec 5062 127 5063
refl 15882
law 15887
subst 15885 15881 15647 15886 15888
* 4897 1
* 5 5060
= 15890 15891
spec 85 929 5010
spec 15892 127 15893
subst 15880 15882 15648 15889 15894
refl 15877
law 15896
subst 15879 15871 15648 15895 15897
+ 1 15874
= 15875 15899
spec 53 4994 2092
refl 15872
law 15902
subst 15900 15870 4994 15901 15903
subst 15876 15877 15827 15898 15904
* 4897 246
+ 15873 15890
= 15906 15907
* 15759 8
* 15759 5
* 15759 1
+ 15910 15911
= 15909 15912
all 15913
spec 74 4994 2092
spec 15914 51 15915
spec 15908 127 15916
subst 15869 15872 15827 15905 15917
refl 15837
law 15919
subst 15868 15835 15827 15918 15920
subst 15841 15842 15828 15866 15921
* 15804 1
+ 15890 268
= 15923 15924
* 15760 1
+ 15911 59
= 15926 15927
all 15928
spec 80 4994 2092
spec 15929 17 15930
spec 15925 9690 15931
subst 15826 15837 15828 15922 15932
subst 15826 15828 15662 15834 15933
refl 15823
law 15935
subst 15825 15817 15662 15934 15936
+ 1 15820
= 15821 15938
= 15819 1
* 64 51
* 64 127
+ 15941 15942
* 1069 51
* 1069 142
+ 15944 15945
= 15946 1
+ 64 15942
+ 1069 15945
= 15949 15680
* 1069 1
* 5 70
= 15951 15952
spec 85 5 5010
spec 15953 127 15954
refl 15948
law 15956
subst 15950 15942 15646 15955 15957
+ 1 15945
= 15946 15959
spec 53 64 2092
refl 15943
law 15962
subst 15960 15941 64 15961 15963
subst 15947 15948 15808 15958 15964
* 1069 246
+ 15944 15951
= 15966 15967
* 929 8
* 929 5
+ 15970 5032
= 15969 15971
all 15972
spec 74 64 2092
spec 15973 51 15974
spec 15968 127 15975
subst 15940 15943 15808 15965 15976
refl 15818
law 15978
subst 15939 15816 15808 15977 15979
subst 15822 15823 15809 15937 15980
* 15805 1
+ 15951 15923
= 15982 15983
* 15713 1
+ 5032 59
= 15985 15986
all 15987
spec 80 64 2092
spec 15988 15801 15989
spec 15984 9690 15990
subst 15807 15818 15809 15981 15991
subst 15807 15809 15664 15815 15992
* 15802 313
* 15805 591
= 15995 15982
refl 15994
law 15997
subst 15996 313 9690 9743 15998
* 1 591
= 15657 16000
= 15656 1
+ 64 4994
+ 16003 17
+ 1069 4897
+ 16005 1
+ 1069 15694
= 16006 16007
spec 15794 4994 15795
spec 16008 17 16009
= 15656 7001
= 15655 1
* 1 15704
* 5 25
+ 1069 59
= 16014 16015
spec 73 5 10016
spec 16016 929 16017
= 15655 59
= 752 1
= 752 42
refl 475
law 16022
subst 16021 378 929 3199 16023
subst 16020 15713 15704 15722 16024
refl 478
law 16026
subst 16019 475 15704 16025 16027
subst 16012 16013 16003 16018 16028
refl 479
law 16030
subst 16011 478 16003 16029 16031
subst 16002 16004 15802 16010 16032
refl 480
law 16034
subst 16001 479 15802 16033 16035
subst 15800 15994 15803 15999 16036
subst 15800 15803 15664 15993 16037
refl 481
law 16039
subst 15799 480 15664 16038 16040
subst 15660 15665 15654 15798 16041
subst 15659 481 15654 16042 16040
+ 15648 15704
+ 4994 16044
+ 15646 16045
+ 64 16046
+ 17 16047
+ 17 3189
+ 15668 16049
+ 4897 16050
+ 15666 16051
+ 1069 16052
+ 127 16053
= 16054 1
+ 17 16046
+ 64 16056
+ 127 16052
+ 1069 16058
= 16059 15680
= 16058 1
+ 17 16045
+ 15646 16062
+ 127 16051
+ 15666 16064
= 16065 15687
= 16064 1
+ 17 16044
+ 4994 16068
+ 127 16050
+ 4897 16070
= 16071 15694
= 16070 1
+ 15648 15705
+ 127 16049
+ 15668 16075
= 16076 15701
refl 16074
law 16078
subst 16077 15705 15650 15712 16079
+ 127 15701
+ 15668 128
= 16081 16082
spec 15709 15648 15710
spec 16083 15704 16084
subst 16073 16074 15651 16080 16085
refl 16069
law 16087
subst 16072 16068 15651 16086 16088
+ 127 15694
+ 4897 128
= 16090 16091
spec 15709 4994 15710
spec 16092 16044 16093
subst 16067 16069 15652 16089 16094
refl 16063
law 16096
subst 16066 16062 15652 16095 16097
+ 127 15687
+ 15666 128
= 16099 16100
spec 15709 15646 15710
spec 16101 16045 16102
subst 16061 16063 15653 16098 16103
refl 16057
law 16105
subst 16060 16056 15653 16104 16106
+ 127 15680
+ 1069 128
= 16108 16109
spec 15709 64 15710
spec 16110 16046 16111
subst 16055 16057 15654 16107 16112
= 15644 128
= 15643 1
+ 1 3028
+ 51 16116
* 16117 15704
+ 5 4612
+ 51 16119
* 16120 16049
= 16121 1
+ 15646 15827
+ 64 16123
+ 15704 16124
+ 15666 15829
+ 1069 16126
+ 16049 16127
= 16128 1
+ 15648 929
+ 4994 16130
+ 15646 16131
+ 64 16132
+ 5 16133
+ 15668 3189
+ 4897 16135
+ 15666 16136
+ 1069 16137
+ 17 16138
= 16139 1
+ 5 16132
+ 64 16141
+ 17 16137
+ 1069 16143
= 16144 15680
= 16143 1
+ 5 16131
+ 15646 16147
+ 17 16136
+ 15666 16149
= 16150 15687
= 16149 1
+ 5 16130
+ 4994 16153
+ 17 16135
+ 4897 16155
= 16156 15694
+ 17 15701
+ 15668 25
= 16158 16159
spec 10308 15648 10309
spec 16160 929 16161
refl 16154
law 16163
subst 16157 16153 16044 16162 16164
+ 17 15694
+ 4897 25
= 16166 16167
spec 10308 4994 10309
spec 16168 16130 16169
subst 16152 16154 16045 16165 16170
refl 16148
law 16172
subst 16151 16147 16045 16171 16173
+ 17 15687
+ 15666 25
= 16175 16176
spec 10308 15646 10309
spec 16177 16131 16178
subst 16146 16148 16046 16174 16179
refl 16142
law 16181
subst 16145 16141 16046 16180 16182
+ 17 15680
+ 1069 25
= 16184 16185
spec 10308 64 10309
spec 16186 16132 16187
subst 16140 16142 16047 16183 16188
+ 929 16124
+ 5 16190
+ 3189 16127
+ 17 16192
= 16193 25
= 16192 1
+ 929 16123
+ 64 16196
+ 3189 16126
+ 1069 16198
= 16199 15680
= 16198 1
+ 929 15827
+ 15646 16202
+ 3189 15829
+ 15666 16204
= 16205 15687
= 16204 1
+ 929 15648
+ 4994 16208
+ 3189 15668
+ 4897 16210
= 16211 15694
spec 15720 15648 15721
refl 16209
law 16214
subst 16212 16208 16130 16213 16215
+ 3189 15694
+ 4897 15718
= 16217 16218
+ 4654 8
+ 4654 1
+ 5 16221
= 16220 16222
all 16223
spec 34 929 2092
spec 16224 4994 16225
spec 16219 15648 16226
subst 16207 16209 16131 16216 16227
refl 16203
law 16229
subst 16206 16202 16131 16228 16230
+ 3189 15687
+ 15666 15718
= 16232 16233
spec 16224 15646 16225
spec 16234 15827 16235
subst 16201 16203 16132 16231 16236
refl 16197
law 16238
subst 16200 16196 16132 16237 16239
+ 3189 15680
+ 1069 15718
= 16241 16242
spec 16224 64 16225
spec 16243 16123 16244
subst 16195 16197 16133 16240 16245
refl 16191
law 16247
subst 16194 16190 16133 16246 16248
+ 16049 1
+ 17 15718
= 16250 16251
spec 10324 929 10325
spec 16252 16124 16253
subst 16129 16191 16134 16249 16254
subst 16129 16134 16047 16189 16255
* 51 15704
* 16116 15704
+ 16257 16258
* 51 16049
* 16119 16049
+ 16260 16261
= 16262 1
+ 15704 16258
+ 16049 16261
= 16265 16250
= 16261 1
+ 15646 15648
+ 16003 16268
+ 15666 15668
+ 16005 16270
= 16271 1
+ 4994 16268
+ 64 16273
+ 4897 16270
+ 1069 16275
= 16276 15680
+ 4897 15687
+ 15666 15694
= 16278 16279
+ 15759 1
+ 5 16281
= 15762 16282
all 16283
spec 34 4994 2092
spec 16284 15646 16285
spec 16280 15648 16286
refl 16274
law 16288
subst 16277 16273 16123 16287 16289
spec 16008 16268 16009
subst 16272 16274 16124 16290 16291
* 3028 15704
+ 16013 16293
* 5 16049
* 4612 16049
+ 16295 16296
= 16297 1
+ 16003 16293
+ 16005 16296
= 16300 16006
= 16296 1
* 3028 5
* 3028 929
+ 16303 16304
* 4612 17
* 4612 3189
+ 16306 16307
= 16308 1
+ 15646 16304
+ 15666 16307
= 16311 15687
= 16307 1
* 127 929
* 1 16314
* 142 3189
* 5 16316
= 16317 59
= 16316 1
* 378 127
* 751 142
= 16321 3193
refl 16320
law 16323
subst 16322 378 929 3199 16324
= 1 16321
* 142 268
= 4981 16327
spec 4927 17 4928
spec 16328 127 16329
subst 16326 16320 16314 16330 16324
subst 16319 16320 15881 16325 16331
subst 16319 15881 15647 15886 16332
refl 16315
law 16334
subst 16318 16314 15647 16333 16335
spec 5009 929 5011
subst 16313 16315 15648 16336 16337
refl 16310
law 16339
subst 16312 16304 15648 16338 16340
+ 1 16307
= 16308 16342
= 16306 1
* 1 163
* 5 161
= 16346 59
refl 16345
law 16348
subst 16347 163 3191 3196 16349
spec 5009 5 5011
subst 16344 16345 15646 16350 16351
refl 16305
law 16353
subst 16343 16303 15646 16352 16354
subst 16309 16310 16268 16341 16355
* 4612 25
+ 16306 5007
= 16357 16358
* 1787 8
* 1787 5
* 1787 1
+ 16361 16362
= 16360 16363
all 16364
spec 74 3028 2092
spec 16365 5 16366
spec 16359 929 16367
subst 16302 16305 16268 16356 16368
refl 16299
law 16370
subst 16301 16293 16268 16369 16371
+ 1 16296
= 16297 16373
refl 16294
law 16375
subst 16374 16013 16003 16018 16376
subst 16298 16299 16269 16372 16377
* 16119 1
+ 59 5007
= 16379 16380
spec 79 3028 15132
spec 16381 15704 16382
subst 16267 16294 16269 16378 16383
subst 16267 16269 16124 16292 16384
refl 16264
law 16386
subst 16266 16258 16124 16385 16387
+ 1 16261
= 16262 16389
= 16260 1
* 51 929
+ 9346 16392
* 51 3189
+ 9357 16394
= 16395 1
+ 5 16392
+ 17 16394
= 16398 25
spec 56 929 2092
refl 16397
law 16401
subst 16399 16392 929 16400 16402
+ 1 16394
= 16395 16404
refl 16393
law 16406
subst 16405 9346 5 9706 16407
subst 16396 16397 15704 16403 16408
* 51 25
+ 9357 55
= 16410 16411
spec 10046 5 10047
spec 16412 929 16413
subst 16391 16393 15704 16409 16414
refl 16259
law 16416
subst 16390 16257 15704 16415 16417
subst 16263 16264 16125 16388 16418
* 16120 1
+ 55 16379
= 16420 16421
spec 9718 16116 9719
spec 16422 15704 16423
subst 16122 16259 16125 16419 16424
subst 16122 16125 16047 16256 16425
* 16117 475
* 16120 752
= 16428 16420
refl 16427
law 16430
subst 16429 475 15704 16025 16431
* 1 752
= 15643 16433
= 696 1
+ 16116 51
+ 16119 51
= 16437 1
+ 51 3028
+ 1 16439
+ 5 246
= 16441 9987
spec 34 1 2092
spec 33 51 16443
spec 16442 3028 16444
+ 3028 51
+ 1 16446
+ 4612 51
+ 5 16448
= 16449 8
+ 4612 1
+ 1 4612
= 16451 16452
spec 15 3028 2092
spec 16453 51 16454
refl 16447
law 16456
subst 16450 16446 16439 16455 16457
+ 16119 1
+ 5 16451
= 16459 16460
spec 22 3028 15011
spec 16461 51 16462
subst 16438 16447 16440 16458 16463
subst 16438 16440 16117 16445 16464
s 16116
= 1 16437
+ 16116 0
s 16468
+ 16119 0
s 16470
= 16471 208
add0 16116
law 16473
refl 16469
law 16475
subst 16472 16468 16116 16474 16476
addS 16116 0
law 16478
subst 16438 16469 16466 16477 16479
refl 16436
law 16481
subst 16467 16436 16466 16480 16482
= 696 208
= 598 1
* 9690 1
* 9692 5
= 16487 1
+ 55 268
+ 9346 761
= 16490 1
+ 1 268
+ 5 761
= 16493 8
refl 16492
law 16495
subst 16494 268 3028 5016 16496
+ 1 761
= 16490 16498
refl 16489
law 16500
subst 16499 55 1 9402 16501
subst 16491 16492 16116 16497 16502
spec 9713 1 9720
subst 16488 16489 16116 16503 16504
= 598 64
refl 318
law 16507
subst 16506 313 9690 9743 16508
subst 16485 16486 16116 16505 16509
refl 474
law 16511
subst 16484 318 16116 16510 16512
subst 16435 16466 16436 16483 16513
subst 16435 16436 16117 16465 16514
refl 476
law 16516
subst 16434 474 16117 16515 16517
subst 16115 16427 16118 16432 16518
subst 16115 16118 16047 16426 16519
refl 477
law 16521
subst 16114 476 16047 16520 16522
subst 15645 16048 15654 16113 16523
subst 15645 15654 481 16043 16524
gen 16525
gen 16526
gen 16527
gen 16528
mp 486 15642 16529
intro 16530
imp 453 14480
all 16532
imp 16533 89
all 16534
imp 16535 89
imp 219 16536
all 16537
spec 16537 1 2092
mp 107 16539 9458
intro 16540
imp 317 14480
all 16542
imp 16543 89
all 16544
imp 16545 89
imp 409 16546
imp 16537 16547
all 16548
imp 3339 464
all 16550
imp 16551 89
all 16552
imp 16553 89
imp 112 16554
ind 16537
s 12562
* 16557 1
* 333 0
s 16559
= 16558 16560
imp 16561 89
all 16562
imp 16563 89
imp 3339 16564
all 16565
spec 16552 0 2092
imp 112 201
imp 10702 16568
spec 4071 0 4072
spec 16569 1 16570
mp 3339 16571 2092
mp 112 16572 6048
mp 195 10595 16573
intro 16574
dne 16575
intro 16576
gen 16577
mp 16566 16567 16578
intro 16579
intro 16580
mp 16555 16556 16581
spec 13739 5 13740
mp 117 16583 13742
mp 409 16584 2092
mp 219 2092 16585
* 11335 17
s 16587
= 14488 16588
imp 16589 89
all 16590
imp 16591 89
imp 3512 16592
all 16593
imp 16594 89
all 16595
imp 16596 89
* 414 5
= 16598 14661
imp 16599 89
all 16600
imp 16601 89
imp 16602 89
all 16603
* 544 5
= 16605 14672
imp 16606 89
all 16607
imp 16608 89
imp 16609 89
all 16610
imp 16611 89
imp 786 16612
imp 8888 16613
imp 13363 16614
imp 2318 16615
imp 12557 2958
imp 259 16617
all 16618
* 715 5
s 14704
= 16620 16621
imp 16622 89
all 16623
imp 16624 89
imp 16625 89
all 16626
imp 16627 89
imp 409 16628
imp 5189 16629
imp 16619 16630
imp 5280 16631
all 16632
imp 393 3729
imp 259 16634
all 16635
* 3220 5
* 1043 1
s 16638
= 16637 16639
imp 16640 89
all 16641
imp 16642 89
imp 16643 89
all 16644
imp 16645 89
imp 409 16646
imp 405 16647
imp 16636 16648
imp 5318 16649
all 16650
all 16651
spec 430 127 2092
spec 16652 17 16653
spec 16633 17 16654
spec 16616 5 16655
mp 389 16656 2092
mp 401 16657 2092
mp 3286 16658 3288
mp 5604 16659 2092
* 14790 17
s 16661
= 14816 16662
imp 16663 89
all 16664
imp 16665 89
imp 3586 16666
all 16667
imp 16668 89
all 16669
imp 16670 89
* 3514 1
* 13628 17
s 16673
= 16672 16674
imp 16675 89
all 16676
imp 16677 89
imp 4052 16678
all 16679
imp 16680 89
all 16681
imp 16682 89
* 142 16662
+ 16684 17
* 14790 16685
s 16686
= 14816 16687
imp 16688 89
all 16689
imp 16690 89
imp 3586 16691
all 16692
* 17 14661
+ 16694 1
spec 16681 16695 2092
* 3220 1
= 16697 5
imp 16698 89
all 16699
imp 16700 89
s 14892
* 14537 16702
* 127 16702
+ 16704 5
* 11335 16705
s 16706
= 1 16687
* 14790 1
s 16709
* 142 16710
+ 16711 1
* 14790 16712
s 16713
* 14792 16710
= 16714 16715
* 13628 1
s 16717
* 5 16718
+ 16719 1
* 13628 16720
s 16721
* 13628 5
s 16723
* 16724 16718
= 16722 16725
all 16726
spec 441 11335 2092
spec 16727 127 16728
spec 16716 5 16729
refl 16707
law 16731
subst 16708 16707 16703 16730 16732
imp 4276 89
* 14792 16662
= 14816 16735
imp 16736 89
all 16737
imp 16738 89
* 13628 394
s 16740
= 16697 16741
imp 16742 89
all 16743
imp 16744 89
* 16741 5
= 16697 16746
imp 16747 89
all 16748
imp 16749 89
imp 16745 16750
= 14749 17
imp 16752 89
all 16753
imp 16754 89
= 14749 69
imp 16756 89
all 16757
imp 16758 89
imp 16755 16759
all 16760
* 208 542
s 16762
spec 279 16763 2092
spec 16761 14537 16764
spec 16751 16702 16765
= 16672 16741
imp 16767 89
all 16768
imp 16769 89
imp 2130 16770
spec 16771 1 2092
spec 224 142 9104
spec 281 142 5199
mp 3586 16774 2092
mp 12825 16773 16775
mp 16734 16776 2092
mp 760 16772 16777
mp 14820 16766 16778
mp 16739 2092 16779
intro 16780
* 13628 127
s 16782
* 16741 16783
= 16672 16784
imp 16785 89
all 16786
imp 16787 89
subst 1205 1 142 2092 6115
* 2218 1
= 16790 5
imp 16791 89
all 16792
imp 16793 89
* 16702 14537
= 1 16735
* 14792 1
* 1 14792
= 16797 16798
spec 66 14537 2092
spec 16799 16702 16800
refl 16703
law 16802
subst 16796 16703 16795 16801 16803
* 2179 1
= 16805 16662
imp 16806 89
all 16807
imp 16808 89
= 16790 16783
imp 16810 89
all 16811
imp 16812 89
* 16783 5
= 16790 16814
imp 16815 89
all 16816
imp 16817 89
imp 16813 16818
* 2542 896
s 16820
* 16821 1
= 16822 17
imp 16823 89
all 16824
imp 16825 89
= 16822 69
imp 16827 89
all 16828
imp 16829 89
imp 16826 16830
all 16831
spec 279 2014 2092
spec 16832 16702 16833
spec 16819 14537 16834
* 2014 17
= 16836 16702
spec 16807 17 2092
mp 16837 16838 2092
intro 16839
mp 16809 16835 16840
subst 16794 16795 16703 16804 16841
subst 16788 142 1 16789 16842
mp 16739 2092 16843
intro 16844
mp 16734 16781 16845
intro 16846
dne 16847
subst 16701 16703 16707 16733 16848
intro 16849
gen 16850
mp 16693 16696 16851
intro 16852
mp 16683 2092 16853
intro 16854
gen 16855
mp 16601 2092 16856
intro 16857
dne 16858
mp 16671 2092 16859
intro 16860
gen 16861
mp 16604 16660 16862
intro 16863
dne 16864
mp 16597 2092 16865
intro 16866
gen 16867
mp 16535 16586 16868
intro 16869
dne 16870
intro 16871
intro 16872
gen 16873
mp 16549 16582 16874
mp 16538 16541 16875
intro 16876
intro 16877
gen 16878
gen 16879
mp 473 16531 16880
intro 16881
* 17 9511
+ 16883 5
* 127 16884
s 16885
= 16886 1
* 5 1361
* 1 16888
+ 4314 1069
+ 16889 16890
+ 51 16891
s 378
* 16893 9511
= 1 16894
= 16894 1
+ 51 1069
+ 51 4314
* 16897 16898
+ 51 929
* 16900 9545
= 16901 1
+ 16889 1069
+ 16898 16903
* 5 15647
+ 16905 929
+ 9545 16906
= 16907 1
+ 4314 16903
+ 51 16909
+ 3191 16906
+ 51 16911
= 16912 246
+ 16905 1
+ 3191 16914
+ 3191 1
+ 16905 16916
= 16915 16917
+ 945 8
+ 5 9549
= 16919 16920
all 16921
spec 34 4314 2092
spec 16922 16889 16923
spec 16918 1069 16924
refl 16910
law 16926
subst 16913 16909 16891 16925 16927
+ 9545 1
+ 51 16916
= 16929 16930
spec 9989 4314 9990
spec 16931 16903 16932
subst 16908 16910 16892 16928 16933
* 51 16898
* 1069 16898
+ 16935 16936
* 51 9545
* 929 9545
+ 16938 16939
= 16940 1
+ 16898 16936
+ 9545 16939
= 16943 16929
= 16939 1
+ 1069 16889
+ 1 929
= 930 16947
spec 15 1069 2092
spec 16948 16889 16949
* 1069 4314
+ 15944 16951
* 929 51
* 929 3191
+ 16953 16954
= 16955 1
+ 1069 16951
+ 929 16954
= 16958 930
= 16954 1
* 1 1361
* 5 16961
* 5 8725
* 17 16963
= 16964 1
* 64 1361
spec 15953 1361 15954
* 59 1361
* 69 8725
* 1 8725
= 16969 16970
refl 16968
law 16972
subst 16971 59 64 4317 16973
= 1 16969
spec 4912 1 4913
spec 84 1361 16976
subst 16975 16968 16962 16977 16973
subst 16965 16968 16966 16974 16978
subst 16965 16966 16889 16967 16979
* 17 4314
* 5 16981
* 127 3191
* 17 16983
= 16984 70
= 16983 1
* 4314 17
spec 5039 17 5040
* 70 17
* 163 127
= 16990 3028
refl 16989
law 16992
subst 16991 70 4314 4511 16993
= 1 16990
spec 4911 17 5050
subst 16995 16989 16981 16996 16993
subst 16986 16989 16987 16994 16997
subst 16986 16987 16961 16988 16998
refl 16982
law 17000
subst 16985 16981 16961 16999 17001
spec 6723 4314 6724
subst 16960 16982 16962 17002 17003
subst 16960 16962 16889 16980 17004
refl 16957
law 17006
subst 16959 16951 16889 17005 17007
+ 1 16954
= 16955 17009
spec 53 1069 2092
refl 16952
law 17012
subst 17010 15944 1069 17011 17013
subst 16956 16957 16946 17008 17014
* 929 246
+ 16953 5032
= 17016 17017
* 3189 8
+ 4899 5060
= 17019 17020
all 17021
spec 74 1069 2092
spec 17022 51 17023
spec 17018 4314 17024
subst 16945 16952 16946 17015 17025
subst 16945 16946 16903 16950 17026
refl 16942
law 17028
subst 16944 16936 16903 17027 17029
+ 1 16939
= 16940 17031
= 16938 1
* 51 4314
+ 1233 17034
* 51 3191
+ 1233 17036
= 17037 1
+ 51 17034
+ 51 17036
= 17040 246
spec 56 4314 2092
refl 17039
law 17043
subst 17041 17034 4314 17042 17044
+ 1 17036
= 17037 17046
refl 17035
law 17048
subst 17047 1233 51 10037 17049
subst 17038 17039 16898 17045 17050
spec 10042 4314 10048
subst 17033 17035 16898 17051 17052
refl 16937
law 17054
subst 17032 16935 16898 17053 17055
subst 16941 16942 16904 17030 17056
* 16900 1
+ 55 5032
= 17058 17059
spec 9718 1069 9719
spec 17060 16898 17061
subst 16902 16937 16904 17057 17062
subst 16902 16904 16892 16934 17063
* 16897 432
* 16900 9511
= 17066 17058
= 9511 1
+ 4314 51
+ 1 3191
= 16916 17070
spec 15 4314 2092
spec 17071 51 17072
s 4314
= 1 9548
= 9548 1
+ 4314 0
s 17077
= 9564 208
add0 4314
law 17080
refl 17078
law 17082
subst 17079 17077 4314 17081 17083
addS 4314 0
law 17085
subst 17076 17078 17074 17084 17086
refl 17069
law 17088
subst 17075 17069 17074 17087 17089
= 9511 208
refl 432
law 17092
subst 17091 70 4314 4511 17093
subst 17068 17074 17069 17090 17094
subst 17068 17069 16898 17073 17095
refl 17065
law 17097
subst 17067 432 16898 17096 17098
* 1 9511
= 16894 17100
= 16893 1
+ 1069 51
spec 16948 51 16949
+ 929 51
= 1 17105
= 17105 1
+ 1069 0
s 17108
+ 929 0
s 17110
= 17111 208
add0 1069
law 17113
refl 17109
law 17115
subst 17112 17108 1069 17114 17116
addS 1069 0
law 17118
subst 17107 17109 1070 17117 17119
refl 17103
law 17121
subst 17106 17103 1070 17120 17122
= 16893 208
refl 437
law 17125
subst 17124 69 1069 3031 17126
subst 17102 1070 17103 17123 17127
subst 17102 17103 16897 17104 17128
refl 438
law 17130
subst 17101 437 16897 17129 17131
subst 16896 17065 16899 17099 17132
subst 16896 16899 16892 17064 17133
subst 16895 438 16892 17134 17131
+ 16891 51
+ 3191 929
+ 16905 17137
+ 17138 51
= 17139 1
+ 51 16890
+ 16889 17141
+ 16905 246
+ 51 16914
= 17143 17144
* 17 15667
+ 17146 8
+ 17146 1
+ 5 17148
= 17147 17149
all 17150
spec 34 16889 2092
spec 17151 51 17152
spec 17145 16890 17153
+ 16890 51
+ 16889 17155
+ 17137 51
+ 16905 17157
= 17158 16914
= 17157 1
+ 4314 16897
+ 3191 246
= 17162 16930
spec 16922 51 16923
spec 17163 1069 17164
+ 4314 17103
+ 3191 17105
= 17167 16916
refl 17166
law 17169
subst 17168 17103 16897 17104 17170
+ 17137 1
+ 3191 930
= 17172 17173
+ 945 5
+ 17175 1
= 17176 16919
all 17177
spec 23 4314 2092
spec 17178 1069 17179
spec 17174 51 17180
subst 17160 17166 17161 17171 17181
subst 17160 17161 17141 17165 17182
refl 17156
law 17184
subst 17159 17155 17141 17183 17185
+ 17138 1
+ 16905 17172
= 17187 17188
+ 17146 5
+ 17190 1
= 17191 17147
all 17192
spec 23 16889 2092
spec 17193 16890 17194
spec 17189 51 17195
subst 17140 17156 17142 17186 17196
subst 17140 17142 16892 17154 17197
s 16891
= 1 17139
+ 16891 0
s 17201
+ 17138 0
s 17203
= 17204 208
add0 16891
law 17206
refl 17202
law 17208
subst 17205 17201 16891 17207 17209
addS 16891 0
law 17211
subst 17140 17202 17199 17210 17212
refl 17136
law 17214
subst 17200 17136 17199 17213 17215
= 16886 208
= 16885 1
* 1 1069
+ 17219 5
+ 1 17220
* 17 17221
* 5 929
+ 17223 17
+ 5 17224
* 127 17225
= 17226 1
* 17 17220
+ 70 17228
* 127 17224
+ 163 17230
= 17231 1
+ 4314 17228
+ 3191 17230
= 17234 16916
= 17230 1
* 17 17219
+ 17237 69
* 127 17223
+ 17239 378
= 17240 1
+ 16889 69
+ 16905 378
= 17243 16914
refl 17242
law 17245
subst 17244 69 1069 3031 17246
+ 1 378
= 17240 17248
= 17239 1
* 17 1069
* 1 17251
* 5 16314
= 17253 59
= 16314 1
* 1069 17
spec 6723 17 6724
* 69 17
= 16320 3028
refl 17258
law 17260
subst 17259 69 1069 3031 17261
= 1 16320
spec 6733 17 6734
subst 17263 17258 17251 17264 17261
subst 17255 17258 17256 17262 17265
subst 17255 17256 16888 17257 17266
refl 17252
law 17268
subst 17254 17251 16888 17267 17269
* 4314 1069
spec 5039 1069 5040
* 70 1069
* 163 929
= 17274 4994
refl 17273
law 17276
subst 17275 70 4314 4511 17277
= 1 17274
spec 4911 1069 5050
subst 17279 17273 17237 17280 17277
subst 17250 17273 17271 17278 17281
subst 17250 17271 17252 17272 17282
subst 17250 17252 16889 17270 17283
refl 17238
law 17285
subst 17249 17237 16889 17284 17286
subst 17241 17242 16903 17247 17287
+ 17223 1
* 127 17289
+ 17239 268
= 17290 17291
spec 15859 17219 15860
spec 17292 5 17293
subst 17236 17238 16903 17288 17294
refl 17233
law 17296
subst 17235 17228 16903 17295 17297
+ 1 17230
= 17231 17299
refl 17229
law 17301
subst 17300 70 4314 4511 17302
subst 17232 17233 16909 17298 17303
spec 15859 1 15860
spec 15075 17220 17305
subst 17227 17229 16909 17304 17306
subst 17227 16909 16891 16925 17307
= 16885 268
= 16884 1
+ 17220 1
+ 17224 5
= 17312 1
+ 17219 13
+ 17223 8
+ 5 17289
= 17315 17316
* 17 3189
+ 17318 8
+ 17318 1
+ 5 17320
= 17319 17321
all 17322
spec 34 17219 2092
spec 17323 1 17324
spec 17317 5 17325
+ 17219 8
+ 17223 18
= 17328 17289
refl 17327
law 17330
subst 17329 8 13 7439 17331
+ 17224 1
+ 17223 25
= 17333 17334
+ 17318 5
+ 17336 1
= 17337 17319
all 17338
spec 23 17219 2092
spec 17339 5 17340
spec 17335 1 17341
subst 17313 17327 17314 17332 17342
subst 17313 17314 17221 17326 17343
= 16884 13
= 16883 1
* 5 16898
* 17 9545
= 17348 1
+ 5 17219
spec 5716 17219 5717
* 5 4314
+ 10005 17352
* 17 3191
+ 4424 17354
= 17355 1
+ 5 17352
+ 17 17354
= 17358 25
= 17354 1
* 64 17
spec 15953 17 15954
* 59 17
* 69 127
= 17364 3028
refl 17363
law 17366
subst 17365 59 64 4317 17367
= 1 17364
spec 84 17 16976
subst 17369 17363 17352 17370 17367
subst 17360 17363 17361 17368 17371
subst 17360 17361 17219 17362 17372
refl 17357
law 17374
subst 17359 17352 17219 17373 17375
+ 1 17354
= 17355 17377
refl 17353
law 17379
subst 17378 10005 5 8708 17380
subst 17356 17357 17350 17376 17381
spec 15091 4314 15092
subst 17349 17353 17350 17382 17383
subst 17349 17350 17220 17351 17384
= 16883 70
refl 433
law 17387
subst 17386 432 16898 17096 17388
subst 17346 17347 17220 17385 17389
refl 434
law 17391
subst 17345 433 17220 17390 17392
subst 17310 17311 17221 17344 17393
refl 435
law 17395
subst 17309 434 17221 17394 17396
subst 17218 17222 16891 17308 17397
refl 436
law 17399
subst 17217 435 16891 17398 17400
subst 16887 17199 17136 17216 17401
subst 16887 17136 16892 17198 17402
subst 16887 16892 438 17135 17403
gen 17404
gen 17405
gen 17406
mp 442 16882 17407
intro 17408
* 878 5
* 2014 1
s 17411
= 17410 17412
imp 17413 89
all 17414
imp 17415 89
imp 17416 89
all 17417
imp 17418 89
= 58 394
imp 17420 89
all 17421
spec 13362 208 2092
spec 250 1 2092
mp 250 17423 17424
spec 5206 127 5207
+ 208 5
= 17427 17
spec 451 5 2092
+ 6 17
= 17430 1
+ 51 13
+ 183 5
= 1 17433
= 17433 1
+ 10412 5
= 17436 1
+ 51 18
= 17438 246
refl 9987
law 17440
subst 17439 8 13 7439 17441
spec 10426 1 10427
subst 17437 9987 17432 17442 17443
= 17433 13
refl 7
law 17446
subst 17445 6 9714 10482 17447
subst 17435 9986 17432 17444 17448
subst 17434 7 17432 17449 17447
+ 246 5
spec 9988 5 9991
= 17430 42
refl 17427
law 17454
subst 17453 208 246 9409 17455
subst 17431 17451 17432 17452 17456
subst 17431 17432 7 17450 17457
subst 17431 7 17 2092 17458
mp 17428 17429 17459
intro 17460
mp 453 17426 17461
mp 8792 17462 2092
mp 786 17425 17463
* 2194 5
s 16805
= 17465 17466
imp 17467 89
all 17468
imp 17469 89
imp 17470 89
all 17471
imp 17472 89
* 878 1
* 877 877
* 877 17475
s 17476
= 17474 17477
imp 17478 89
all 17479
= 246 877
imp 17481 89
all 17482
imp 17483 89
spec 376 410 2092
= 246 598
imp 17486 89
all 17487
imp 17488 89
imp 259 17489
imp 12515 17490
spec 266 183 2092
spec 17491 394 17492
mp 12511 17493 14639
mp 5280 17494 2092
mp 17484 17485 17495
* 2233 5
s 16790
= 17497 17498
imp 17499 89
all 17500
imp 17501 89
imp 17502 89
all 17503
imp 17504 89
* 591 2193
* 9043 17506
+ 17507 5
* 2194 17508
= 17509 17466
imp 17510 89
all 17511
imp 17512 89
* 313 877
* 8001 17514
+ 17515 1
spec 17503 17516 2092
* 878 17516
* 2014 17515
s 17519
= 17518 17520
spec 17511 17515 2092
= 17509 1
* 878 17515
+ 17524 17474
* 2194 17507
+ 17526 17465
= 17527 1
+ 17524 17477
* 2193 2193
* 2193 17530
s 17531
+ 17526 17532
= 17533 1
* 543 17515
s 17535
+ 17524 17536
* 913 17507
s 17538
+ 17526 17539
= 17540 1
+ 878 543
* 17542 17515
s 17543
+ 2194 913
* 17545 17507
s 17546
* 1 17507
s 17548
= 17547 17549
= 1 2179
= 2179 1
+ 313 183
* 17553 542
s 17554
+ 591 313
* 17556 549
s 17557
= 17558 1
+ 877 543
s 17560
= 1 17545
+ 2194 1
+ 2193 1
s 17564
= 17563 17565
spec 11 877 2092
spec 17566 543 17567
refl 17542
law 17569
subst 17562 17542 17561 17568 17570
= 17558 208
* 17556 1
+ 601 318
= 17573 17574
+ 593 5
* 17576 1
+ 13941 59
= 17577 17578
all 17579
spec 80 313 2092
spec 17580 183 17581
spec 17575 542 17582
refl 17555
law 17584
subst 17572 17554 17560 17583 17585
subst 17559 17561 17542 17571 17586
s 6595
= 2179 17588
+ 313 17
s 17590
= 1 17556
addS 313 17
law 17593
refl 17553
law 17595
subst 17592 17553 17591 17594 17596
= 593 208
+ 591 127
= 1 17599
refl 17590
law 17601
subst 17600 17590 142 2092 17602
refl 591
law 17604
subst 17598 142 17590 17603 17605
subst 15219 17591 17553 17597 17606
refl 2014
law 17608
subst 17589 591 17553 17607 17609
subst 17552 17555 17542 17587 17610
subst 17551 2014 17542 17611 17609
refl 17544
law 17613
subst 17550 17542 2014 17612 17614
+ 17524 17535
s 17616
+ 17526 17538
s 17618
= 17619 208
= 1 17546
* 17545 1
* 2194 1
* 913 1
+ 17623 17624
= 17622 17625
+ 2233 5
* 17627 1
* 2233 1
+ 17629 59
= 17628 17630
all 17631
spec 80 878 2092
spec 17632 543 17633
spec 17626 17515 17634
refl 17543
law 17636
subst 17621 17543 17616 17635 17637
refl 17617
law 17639
subst 17620 17616 17543 17638 17640
addS 17524 17535
law 17642
subst 17541 17617 17544 17641 17643
subst 17541 17544 17520 17615 17644
+ 17526 208
= 17533 17646
= 1 17538
= 17538 1
* 183 8001
* 542 17514
* 17650 17651
* 549 17506
* 1 17653
= 17654 17531
* 313 9043
= 1 17656
= 17656 1
* 313 12574
* 591 9034
= 17660 601
refl 17659
law 17662
subst 17661 12574 542 2092 17663
+ 17223 3191
+ 1069 17665
+ 5 17666
= 1 17660
= 17660 1
+ 5 1069
* 9690 17670
* 9692 15649
= 17672 1
+ 17670 17665
+ 15649 1
+ 17 930
= 17675 17676
spec 10324 1069 10325
spec 17677 17665 17678
* 51 17670
* 127 17670
+ 17680 17681
* 51 15649
* 142 15649
+ 17683 17684
= 17685 1
+ 17670 17681
+ 15649 17684
= 17688 17675
= 17684 1
+ 3191 17223
spec 9551 17223 9552
* 127 1069
+ 163 17693
* 142 929
+ 161 17695
= 17696 1
+ 3191 17693
+ 945 17695
= 17699 9549
= 17695 1
* 5 378
* 17 751
= 17703 70
refl 17702
law 17705
subst 17704 378 929 3199 17706
* 3191 17
spec 4908 17 4914
* 163 17
* 161 127
= 17711 3028
refl 17710
law 17713
subst 17712 163 3191 3196 17714
= 1 17711
spec 4923 17 4929
subst 17716 17710 17693 17717 17714
subst 17701 17710 17708 17715 17718
subst 17701 17708 17702 17709 17719
subst 17701 17702 17223 17707 17720
refl 17698
law 17722
subst 17700 17693 17223 17721 17723
+ 1 17695
= 17696 17725
refl 17694
law 17727
subst 17726 163 3191 3196 17728
subst 17697 17698 17691 17724 17729
* 142 25
+ 161 1620
= 17731 17732
* 394 8
+ 1586 1588
= 17734 17735
all 17736
spec 74 127 2092
spec 17737 5 17738
spec 17733 1069 17739
subst 17690 17694 17691 17730 17740
subst 17690 17691 17665 17692 17741
refl 17687
law 17743
subst 17689 17681 17665 17742 17744
+ 1 17684
= 17685 17746
= 17683 1
* 51 1069
+ 9346 17749
+ 9357 16392
= 17751 1
+ 5 17749
+ 17 16392
= 17754 25
spec 56 1069 2092
refl 17753
law 17757
subst 17755 17749 1069 17756 17758
+ 1 16392
= 17751 17760
refl 17750
law 17762
subst 17761 9346 5 9706 17763
subst 17752 17753 17670 17759 17764
spec 16412 1069 16413
subst 17748 17750 17670 17765 17766
refl 17682
law 17768
subst 17747 17680 17670 17767 17769
subst 17686 17687 17674 17745 17770
spec 9713 17670 9720
subst 17673 17682 17674 17771 17772
subst 17673 17674 17667 17679 17773
* 9690 12574
* 9692 9034
= 17776 9711
= 9034 1
* 10412 5
* 9690 17
= 17780 1
+ 9346 69
+ 9357 378
= 17783 1
+ 5 69
+ 17 378
= 17786 25
refl 17785
law 17788
subst 17787 69 1069 3031 17789
= 17783 17248
refl 17782
law 17792
subst 17791 9346 5 9706 17793
subst 17784 17785 17670 17790 17794
= 16486 16489
spec 9718 17 9719
spec 17796 5 17797
subst 17781 17782 17670 17795 17798
= 9034 4314
= 313 1
spec 7002 51 7003
= 1 9725
= 9725 1
= 9730 208
add0 17
law 17806
refl 10471
law 17808
subst 17805 10470 17 17807 17809
addS 17 0
law 17811
subst 17804 10471 183 17810 17812
refl 10313
law 17814
subst 17803 10313 183 17813 17815
subst 17801 10313 10412 17802 17816
refl 12574
law 17818
subst 17800 183 10412 17817 17819
subst 17778 17779 17670 17799 17820
refl 17775
law 17822
subst 17777 12574 17670 17821 17823
* 1 9034
= 17660 17825
subst 17826 313 9690 9743 17663
subst 17669 17775 17671 17824 17827
subst 17669 17671 17667 17774 17828
subst 17668 17659 17667 17829 17663
* 10412 9687
+ 17 945
* 9690 17832
= 17833 1
+ 1069 17223
+ 9687 17835
+ 929 17318
+ 17832 17837
= 17838 1
+ 3191 17835
+ 5 17840
+ 945 17837
+ 17 17842
= 17843 25
= 17842 1
+ 1069 17691
+ 945 17318
+ 929 17847
= 17848 930
refl 17846
law 17850
subst 17849 17691 17665 17692 17851
+ 945 930
+ 929 9549
= 17853 17854
+ 4570 8
+ 4570 1
+ 5 17857
= 17856 17858
all 17859
spec 34 3191 2092
spec 17860 1069 17861
spec 17855 17223 17862
subst 17845 17846 17666 17852 17863
refl 17841
law 17865
subst 17844 17840 17666 17864 17866
+ 17832 1
+ 17 9549
= 17868 17869
spec 10324 3191 10325
spec 17870 17835 17871
subst 17839 17841 17667 17867 17872
* 51 9687
* 17 9687
+ 17874 17875
* 51 17832
* 127 17832
+ 17877 17878
= 17879 1
+ 9687 17875
+ 17832 17878
= 17882 17868
= 17878 1
+ 69 17354
* 127 945
+ 378 17886
= 17887 1
+ 1069 17354
+ 929 17886
= 17890 930
= 17886 1
* 1069 127
spec 6723 127 6724
* 378 142
= 17895 3193
refl 17364
law 17897
subst 17896 69 1069 3031 17898
= 1 17895
spec 6733 127 6734
subst 17900 17364 17354 17901 17898
subst 17892 17364 17893 17899 17902
subst 17892 17893 17223 17894 17903
refl 17889
law 17905
subst 17891 17354 17223 17904 17906
+ 1 17886
= 17887 17908
refl 17885
law 17910
subst 17909 69 1069 3031 17911
subst 17888 17889 17835 17907 17912
* 127 25
+ 378 268
= 17914 17915
spec 15859 5 15860
spec 17916 3191 17917
subst 17884 17885 17835 17913 17918
refl 17881
law 17920
subst 17883 17875 17835 17919 17921
+ 1 17878
= 17879 17923
= 17877 1
+ 9346 17036
* 51 945
+ 9357 17927
= 17928 1
+ 5 17036
+ 17 17927
= 17931 25
spec 56 3191 2092
refl 17930
law 17934
subst 17932 17036 3191 17933 17935
+ 1 17927
= 17928 17937
refl 17926
law 17939
subst 17938 9346 5 9706 17940
subst 17929 17930 9687 17936 17941
spec 16412 3191 16413
subst 17925 17926 9687 17942 17943
refl 17876
law 17945
subst 17924 17874 9687 17944 17946
subst 17880 17881 17836 17922 17947
spec 17796 9687 17797
subst 17834 17876 17836 17948 17949
subst 17834 17836 17667 17873 17950
* 10412 8001
* 9690 9043
= 17953 16486
refl 17952
law 17955
subst 17954 8001 9687 9747 17956
* 1 9043
= 17656 17958
refl 17650
law 17960
subst 17959 183 10412 17817 17961
subst 17658 17952 17831 17957 17962
subst 17658 17831 17667 17951 17963
subst 17658 17667 17659 17830 17964
subst 17658 17659 877 17664 17965
subst 17657 17650 877 17966 17961
* 2193 1
= 17968 17531
= 1 17653
= 17653 1
* 542 313
* 17972 877
* 549 591
* 17974 2193
* 1 2193
= 17975 17976
spec 6596 313 6597
refl 17973
law 17979
subst 17977 17972 877 17978 17980
= 1 17975
* 17974 1
* 549 601
= 17983 17984
spec 6624 313 6625
spec 17985 877 17986
subst 17982 17973 17651 17987 17980
subst 17971 17973 17475 17981 17988
refl 17651
law 17990
subst 17970 17651 17475 17989 17991
refl 17476
law 17993
subst 17969 17475 17651 17992 17994
subst 17655 877 17650 17967 17995
* 9043 1
* 913 17997
* 17656 3634
= 17998 17999
* 3534 59
* 598 3768
= 18001 18002
all 18003
* 8531 59
* 12788 70
= 18005 18006
all 18007
all 18008
spec 384 183 2092
spec 18009 542 18010
spec 18004 8001 18011
spec 18000 17514 18012
subst 17649 17652 17476 17996 18013
refl 17535
law 18015
subst 17648 17535 17476 18014 18016
refl 17529
law 18018
subst 17647 17476 17535 18017 18019
subst 17534 17537 17520 17645 18020
+ 17526 1
= 17527 18022
refl 17525
law 18024
subst 18023 17474 17477 2092 18025
subst 17528 17529 17520 18021 18026
+ 17507 1
* 2194 18028
+ 17526 17623
= 18029 18030
* 2233 8
+ 17497 17629
= 18032 18033
all 18034
spec 74 878 2092
spec 18035 17515 18036
spec 18031 1 18037
subst 17523 17525 17520 18027 18038
mp 17521 17522 18039
intro 18040
mp 17513 17517 18041
intro 18042
mp 17505 2092 18043
intro 18044
gen 18045
mp 17480 17496 18046
intro 18047
dne 18048
mp 17473 2092 18049
intro 18050
gen 18051
mp 17422 17464 18052
intro 18053
dne 18054
mp 17419 2092 18055
intro 18056
gen 18057
mp 408 2092 18058
intro 18059
dne 18060
intro 18061
intro 18062
intro 18063
intro 18064
gen 18065
gen 18066
gen 18067
gen 18068
mp 431 17409 18069
intro 18070
* 751 69
= 18072 1
* 127 83
* 127 69
* 142 18075
= 18076 1
* 127 15952
* 161 163
= 1 18079
spec 4923 70 4929
refl 380
law 18082
subst 18080 380 18078 18081 18083
= 18076 1620
= 18075 1
* 17 163
= 1 18087
= 18087 1
= 18087 70
refl 15952
law 18091
subst 18090 70 4314 4511 18092
subst 18089 17352 17219 17373 18093
subst 18088 15952 17219 18094 18092
* 17 64
= 17693 1
* 1 69
= 17702 59
refl 18098
law 18100
subst 18099 69 1069 3031 18101
* 4314 5
spec 5039 5 5040
* 70 5
= 17710 4314
refl 18105
law 18107
subst 18106 70 4314 4511 18108
= 1 17710
spec 4911 5 5050
subst 18110 18105 18096 18111 18108
subst 18097 18105 18103 18109 18112
subst 18097 18103 18098 18104 18113
subst 18097 18098 17219 18102 18114
= 18075 268
refl 83
law 18117
subst 18116 59 64 4317 18118
subst 18086 18096 17219 18115 18119
subst 18086 17219 15952 18095 18120
refl 18074
law 18122
subst 18085 83 15952 18121 18123
subst 18077 18078 380 18084 18124
spec 16328 59 16329
subst 18073 18074 380 18125 18126
gen 18127
gen 18128
gen 18129
gen 18130
mp 385 18071 18131
intro 18132
* 17 1361
s 18134
= 7988 18135
imp 18136 89
all 18137
imp 18138 89
s 59
* 6 18140
= 18141 371
spec 18137 18140 2092
s 64
* 208 18144
* 1 8513
s 18146
= 18145 18147
* 6 5
s 18149
* 2280 18150
= 18151 1
+ 8513 18146
+ 8513 18153
+ 8513 18154
+ 1 18155
+ 1 18156
+ 1 18157
+ 51 18158
+ 51 18159
* 208 8994
s 18161
* 6 1243
s 18163
= 1 18164
= 18164 1
+ 18159 51
+ 369 370
+ 369 18168
+ 369 18169
+ 5 18170
+ 5 18171
+ 5 18172
+ 51 18173
+ 18174 51
= 18175 1
+ 18158 51
+ 51 18177
+ 18173 51
+ 51 18179
= 18180 246
= 18179 1
+ 51 18157
+ 1 18183
spec 16442 18157 16444
+ 18157 51
+ 1 18186
+ 18172 51
+ 5 18188
= 18189 8
= 18188 1
+ 51 18156
+ 1 18192
spec 16442 18156 16444
+ 18156 51
+ 1 18195
+ 18171 51
+ 5 18197
= 18198 8
= 18197 1
+ 51 18155
+ 1 18201
spec 16442 18155 16444
+ 18155 51
+ 1 18204
+ 18170 51
+ 5 18206
= 18207 8
= 18206 1
+ 51 18154
+ 8513 18210
+ 369 246
= 18212 10110
spec 10101 51 10102
spec 18213 18154 18214
+ 18154 51
+ 8513 18216
+ 18169 51
+ 369 18218
= 18219 1249
= 18218 1
+ 51 18153
+ 8513 18222
spec 18213 18153 18214
+ 18153 51
+ 8513 18225
+ 18168 51
+ 369 18227
= 18228 1249
= 18227 1
+ 51 18146
+ 8513 18231
spec 18213 18146 18214
+ 18146 51
+ 8513 18234
+ 370 51
+ 369 18236
= 18237 1249
+ 370 1
+ 1 370
= 18239 18240
spec 15 18146 2092
spec 18241 51 18242
refl 18235
law 18244
subst 18238 18234 18231 18243 18245
+ 18168 1
+ 369 18239
= 18247 18248
+ 1361 5
+ 18250 1
= 18251 10098
all 18252
spec 23 8513 2092
spec 18253 18146 18254
spec 18249 51 18255
subst 18230 18235 18232 18246 18256
subst 18230 18232 18222 18233 18257
refl 18226
law 18259
subst 18229 18225 18222 18258 18260
+ 18169 1
+ 369 18247
= 18262 18263
spec 18253 18153 18254
spec 18264 51 18265
subst 18221 18226 18223 18261 18266
subst 18221 18223 18210 18224 18267
refl 18217
law 18269
subst 18220 18216 18210 18268 18270
+ 18170 1
+ 369 18262
= 18272 18273
spec 18253 18154 18254
spec 18274 51 18275
subst 18209 18217 18211 18271 18276
subst 18209 18211 18201 18215 18277
refl 18205
law 18279
subst 18208 18204 18201 18278 18280
+ 18171 1
+ 5 18272
= 18282 18283
spec 22 18155 15011
spec 18284 51 18285
subst 18200 18205 18202 18281 18286
subst 18200 18202 18192 18203 18287
refl 18196
law 18289
subst 18199 18195 18192 18288 18290
+ 18172 1
+ 5 18282
= 18292 18293
spec 22 18156 15011
spec 18294 51 18295
subst 18191 18196 18193 18291 18296
subst 18191 18193 18183 18194 18297
refl 18187
law 18299
subst 18190 18186 18183 18298 18300
+ 18173 1
+ 5 18292
= 18302 18303
spec 22 18157 15011
spec 18304 51 18305
subst 18182 18187 18184 18301 18306
subst 18182 18184 18159 18185 18307
refl 18178
law 18309
subst 18181 18177 18159 18308 18310
+ 18174 1
+ 51 18302
= 18312 18313
spec 9989 18158 9990
spec 18314 51 18315
subst 18176 18178 18160 18311 18316
s 18159
= 1 18175
+ 18159 0
s 18320
+ 18174 0
s 18322
= 18323 208
add0 18159
law 18325
refl 18321
law 18327
subst 18324 18320 18159 18326 18328
addS 18159 0
law 18330
subst 18176 18321 18318 18329 18331
refl 18167
law 18333
subst 18319 18167 18318 18332 18334
= 18164 208
= 18163 1
* 246 9980
+ 5 369
+ 5 18339
+ 51 18340
* 9714 18341
= 18342 1
+ 1 18154
+ 9980 18344
+ 5 18169
+ 18341 18346
= 18347 1
+ 9979 18344
+ 51 18349
+ 18340 18346
+ 51 18351
= 18352 246
= 18351 1
+ 9978 18344
+ 1 18355
+ 18339 18346
+ 5 18357
= 18358 8
= 18357 1
+ 8513 18344
+ 1 18361
+ 369 18346
+ 5 18363
= 18364 8
spec 10097 18154 10103
refl 18362
law 18367
subst 18365 18361 18156 18366 18368
+ 18339 1
= 18370 10096
spec 22 8513 15011
spec 18371 18344 18372
subst 18360 18362 18157 18369 18373
refl 18356
law 18375
subst 18359 18355 18157 18374 18376
+ 18340 1
+ 5 18370
= 18378 18379
spec 22 9978 15011
spec 18380 18344 18381
subst 18354 18356 18158 18377 18382
refl 18350
law 18384
subst 18353 18349 18158 18383 18385
+ 18341 1
+ 51 18378
= 18387 18388
spec 9989 9979 9990
spec 18389 18344 18390
subst 18348 18350 18159 18386 18391
* 51 9980
* 1 9980
+ 18393 18394
* 51 18341
* 5 18341
+ 18396 18397
= 18398 1
+ 9980 18394
+ 18341 18397
= 18401 18387
= 18397 1
* 1 9979
+ 52 18404
* 5 18340
+ 10005 18406
= 18407 1
+ 1 18404
+ 5 18406
= 18410 8
= 18406 1
* 1 9978
+ 8513 18413
* 5 18339
+ 369 18415
= 18416 1249
* 5 8
+ 369 59
= 18418 18419
spec 73 1 10016
spec 18420 8513 18421
refl 18414
law 18423
subst 18417 18413 18153 18422 18424
spec 18420 9978 18421
subst 18412 18414 18154 18425 18426
refl 18409
law 18428
subst 18411 18404 18154 18427 18429
+ 1 18406
= 18407 18431
refl 18405
law 18433
subst 18432 52 1 10009 18434
subst 18408 18409 18344 18430 18435
spec 10015 9979 10017
subst 18403 18405 18344 18436 18437
refl 18400
law 18439
subst 18402 18394 18344 18438 18440
+ 1 18397
= 18398 18442
= 18396 1
* 51 9979
+ 1233 18445
* 51 18340
+ 1233 18447
= 18448 1
+ 51 18445
+ 51 18447
= 18451 246
= 18447 1
* 51 9978
+ 55 18454
* 51 18339
+ 9346 18456
= 18457 1
+ 1 18454
+ 5 18456
= 18460 8
= 18456 1
* 51 8513
+ 55 18463
* 51 369
+ 9346 18465
= 18466 1
+ 1 18463
+ 5 18465
= 18469 8
spec 56 8513 2092
refl 18468
law 18472
subst 18470 18463 8513 18471 18473
+ 1 18465
= 18466 18475
refl 18464
law 18477
subst 18476 55 1 9402 18478
subst 18467 18468 9978 18474 18479
spec 10046 1 10047
spec 10045 8513 18481
subst 18462 18464 9978 18480 18482
refl 18459
law 18484
subst 18461 18454 9978 18483 18485
+ 1 18456
= 18457 18487
refl 18455
law 18489
subst 18488 55 1 9402 18490
subst 18458 18459 9979 18486 18491
spec 10045 9978 18481
subst 18453 18455 9979 18492 18493
refl 18450
law 18495
subst 18452 18445 9979 18494 18496
+ 1 18447
= 18448 18498
refl 18446
law 18500
subst 18499 1233 51 10037 18501
subst 18449 18450 9980 18497 18502
spec 10042 9979 10048
subst 18444 18446 9980 18503 18504
refl 18395
law 18506
subst 18443 18393 9980 18505 18507
subst 18399 18400 18345 18441 18508
spec 9717 9980 10055
subst 18343 18395 18345 18509 18510
subst 18343 18345 18159 18392 18511
* 246 8994
* 9714 1243
= 18514 9715
refl 18513
law 18516
subst 18515 8994 9980 10071 18517
* 1 1243
= 18163 18519
refl 18161
law 18521
subst 18520 208 246 9409 18522
subst 18337 18513 18338 18518 18523
subst 18337 18338 18159 18512 18524
refl 18162
law 18526
subst 18336 18161 18159 18525 18527
subst 18166 18318 18167 18335 18528
subst 18166 18167 18160 18317 18529
subst 18165 18162 18160 18530 18527
+ 51 246
+ 51 9978
* 18532 18533
+ 51 9714
+ 51 18339
* 18535 18536
= 18537 1
+ 1 18344
+ 51 18539
+ 18533 18540
+ 5 18346
+ 51 18542
+ 18536 18543
= 18544 1
+ 9978 18540
+ 51 18546
+ 18339 18543
+ 51 18548
= 18549 246
= 18548 1
+ 8513 18540
+ 1 18552
+ 369 18543
+ 5 18554
= 18555 8
= 18554 1
+ 8513 18539
+ 51 18558
+ 369 18542
+ 51 18560
= 18561 246
= 18560 1
spec 10097 18344 10103
subst 18563 18362 18157 18369 18564
refl 18559
law 18566
subst 18562 18558 18157 18565 18567
spec 18213 18539 18214
subst 18557 18559 18183 18568 18569
refl 18553
law 18571
subst 18556 18552 18183 18570 18572
spec 18371 18540 18372
subst 18551 18553 18184 18573 18574
subst 18551 18184 18159 18185 18575
refl 18547
law 18577
subst 18550 18546 18159 18576 18578
+ 18536 1
+ 51 18370
= 18580 18581
spec 9989 9978 9990
spec 18582 18540 18583
subst 18545 18547 18160 18579 18584
* 51 18533
* 246 18533
+ 18586 18587
* 51 18536
* 9714 18536
+ 18589 18590
= 18591 1
+ 18533 18587
+ 18536 18590
= 18594 18580
= 18590 1
+ 1 18153
+ 18533 18597
+ 5 18168
+ 18536 18599
= 18600 1
+ 9978 18597
+ 51 18602
+ 18339 18599
+ 51 18604
= 18605 246
= 18604 1
+ 8513 18597
+ 1 18608
+ 369 18599
+ 5 18610
= 18611 8
spec 10097 18153 10103
refl 18609
law 18614
subst 18612 18608 18344 18613 18615
spec 18371 18597 18372
subst 18607 18609 18539 18616 18617
refl 18603
law 18619
subst 18606 18602 18539 18618 18620
spec 18582 18597 18583
subst 18601 18603 18540 18621 18622
* 1 18533
+ 18586 18624
* 5 18536
+ 18589 18626
= 18627 1
+ 18533 18624
+ 18536 18626
= 18630 18580
= 18626 1
+ 52 18413
+ 10005 18415
= 18634 1
+ 1 18413
+ 5 18415
= 18637 8
refl 18636
law 18639
subst 18638 18413 18153 18422 18640
+ 1 18415
= 18634 18642
refl 18633
law 18644
subst 18643 52 1 10009 18645
subst 18635 18636 18597 18641 18646
spec 10015 9978 10017
subst 18632 18633 18597 18647 18648
refl 18629
law 18650
subst 18631 18624 18597 18649 18651
+ 1 18626
= 18627 18653
= 18589 1
+ 1233 18454
+ 1233 18456
= 18657 1
+ 51 18454
+ 51 18456
= 18660 246
refl 18659
law 18662
subst 18661 18454 9978 18483 18663
= 18657 18487
refl 18656
law 18666
subst 18665 1233 51 10037 18667
subst 18658 18659 18533 18664 18668
spec 10042 9978 10048
subst 18655 18656 18533 18669 18670
refl 18625
law 18672
subst 18654 18586 18533 18671 18673
subst 18628 18629 18598 18652 18674
spec 9717 18533 10055
subst 18596 18625 18598 18675 18676
subst 18596 18598 18540 18623 18677
refl 18593
law 18679
subst 18595 18587 18540 18678 18680
+ 1 18590
= 18591 18682
refl 18588
law 18684
subst 18683 18586 18533 18671 18685
subst 18592 18593 18541 18681 18686
* 18535 1
+ 55 9715
= 18688 18689
spec 9718 246 9719
spec 18690 18533 18691
subst 18538 18588 18541 18687 18692
subst 18538 18541 18160 18585 18693
* 208 1
s 18695
* 18532 18696
* 18535 18150
= 18698 18688
= 18150 1
+ 9978 51
+ 18339 51
= 18702 1
+ 1 10073
spec 16442 8513 16444
+ 1 10118
+ 5 10120
= 18707 8
refl 18706
law 18709
subst 18708 10118 10073 10119 18710
spec 18371 51 18372
subst 18703 18706 18704 18711 18712
subst 18703 18704 18533 18705 18713
s 9978
= 1 18702
+ 9978 0
s 18717
+ 18339 0
s 18719
= 18720 208
add0 9978
law 18722
refl 18718
law 18724
subst 18721 18717 9978 18723 18725
addS 9978 0
law 18727
subst 18703 18718 18715 18726 18728
refl 18701
law 18730
subst 18716 18701 18715 18729 18731
= 18150 208
= 18149 1
* 246 1
* 9714 5
= 18736 1
+ 55 8513
+ 9346 369
= 18739 10007
refl 18738
law 18741
subst 18740 55 1 9402 18742
spec 9717 1 10055
subst 18737 18738 9978 18743 18744
= 18149 64
refl 18695
law 18747
subst 18746 208 246 9409 18748
subst 18734 18735 9978 18745 18749
refl 18696
law 18751
subst 18733 18695 9978 18750 18752
subst 18700 18715 18701 18732 18753
subst 18700 18701 18533 18714 18754
refl 18697
law 18756
subst 18699 18696 18533 18755 18757
* 1 18150
= 18151 18759
s 208
= 2280 1
+ 246 51
+ 9714 51
= 18764 1
+ 51 9380
+ 51 9383
= 18767 246
refl 18766
law 18769
subst 18768 9380 246 9382 18770
spec 9988 51 9991
subst 18765 18766 18532 18771 18772
s 246
= 1 18764
+ 246 0
s 18776
+ 9714 0
s 18778
= 18779 208
add0 246
law 18781
refl 18777
law 18783
subst 18780 18776 246 18782 18784
addS 246 0
law 18786
subst 18765 18777 18774 18785 18787
refl 18763
law 18789
subst 18775 18763 18774 18788 18790
= 2280 208
refl 18761
law 18793
subst 18792 208 246 9409 18794
subst 18762 18774 18763 18791 18795
subst 18762 18763 18532 18773 18796
* 18761 18696
refl 18798
law 18799
subst 18760 18761 18532 18797 18800
subst 18152 18697 18534 18758 18801
subst 18152 18534 18160 18694 18802
subst 18152 18160 18162 18531 18803
subst 18148 208 5 7983 18804
mp 18142 18143 18805
intro 18806
mp 18139 2092 18807
intro 18808
gen 18809
mp 211 7976 18810
intro 18811
dne 18812
intro 18813
gen 18814
mp 377 18133 18815
intro 18816
spec 213 1 2092
mp 207 18818 6118
intro 18819
gen 18820
mp 368 18817 18821
intro 18822
imp 346 89
all 18824
= 13760 17
imp 18826 89
all 18827
imp 18828 89
imp 18829 89
imp 646 18830
imp 18831 89
imp 18832 89
all 18833
imp 18834 89
* 208 5
spec 330 18836 2092
spec 18835 17 18837
imp 654 89
all 18839
imp 18840 89
spec 18839 1 2092
imp 13767 654
* 411 1
+ 18844 5
= 18845 542
imp 18846 89
all 18847
imp 18848 89
imp 18849 89
imp 1032 18850
imp 18851 89
imp 18852 1041
all 18853
= 339 549
imp 18855 89
all 18856
imp 18857 89
imp 18858 89
imp 337 18859
imp 18860 89
= 549 348
imp 18862 89
all 18863
imp 18864 89
imp 18865 89
imp 337 18866
imp 18867 89
imp 18861 18868
all 18869
all 18870
spec 359 127 2092
spec 18871 17 18872
spec 18854 5 18873
spec 18843 1 18874
mp 346 18875 2092
mp 355 18842 18876
intro 18877
mp 18841 2092 18878
intro 18879
gen 18880
mp 18825 18838 18881
intro 18882
dne 18883
gen 18884
gen 18885
gen 18886
mp 366 18823 18887
intro 18888
mp 345 2092 13890
intro 18890
dne 18891
mp 337 2092 18892
mp 343 2092 2092
intro 18894
intro 18895
mp 345 2092 18896
intro 18897
dne 18898
spec 494 1 2092
= 1 13903
subst 18901 339 142 2092 13911
subst 4131 339 348 13912 18902
mp 349 18900 18903
intro 18904
mp 496 2092 18905
intro 18906
gen 18907
mp 342 18899 18908
intro 18909
dne 18910
mp 352 18893 18911
intro 18912
intro 18913
gen 18914
gen 18915
gen 18916
gen 18917
mp 360 18889 18918
intro 18919
= 319 183
imp 18921 89
all 18922
imp 18923 89
imp 18924 89
imp 317 18925
imp 18926 89
imp 18927 89
all 18928
imp 18929 89
imp 329 18930
all 18931
= 7989 0
imp 18933 89
all 18934
imp 18935 89
imp 18936 89
imp 7987 18937
imp 18938 89
imp 18939 89
all 18940
imp 18941 89
ind 329
+ 58 0
= 18944 0
imp 18945 89
all 18946
imp 18947 89
imp 18948 89
imp 250 18949
imp 18950 89
spec 18940 0 2092
mp 250 2092 17424
* 208 0
+ 18954 0
= 18955 0
spec 18946 0 2092
* 6 0
+ 18958 0
= 18959 1
mul0 208
law 18961
add0 18954
law 18963
subst 18960 18954 0 18962 18964
mp 18956 18957 18965
intro 18966
mp 18948 18953 18967
intro 18968
mp 18951 18952 18969
intro 18970
mp 18942 18943 18971
+ 601 5
= 18973 313
imp 18974 89
all 18975
imp 18976 89
imp 18977 89
imp 3512 18978
imp 18979 89
imp 18980 89
all 18981
imp 18982 89
mp 323 2092 2092
intro 18984
intro 18985
mp 325 2092 18986
intro 18987
dne 18988
+ 13941 5
= 18990 591
imp 18991 89
all 18992
imp 18993 89
imp 18994 89
imp 3586 18995
imp 18996 89
imp 18997 89
all 18998
imp 18999 89
= 6 313
imp 19001 89
= 9808 591
imp 19003 89
all 19004
imp 19005 89
+ 601 183
= 19007 313
imp 19008 89
all 19009
imp 19010 89
imp 19011 89
imp 19006 19012
imp 19013 89
spec 18998 6 2092
imp 10467 89
imp 19016 9903
imp 4068 19017
spec 225 6 2092
spec 19018 313 19019
mp 10674 19020 2092
mp 19002 19021 2092
mp 19006 2092 19022
+ 318 6
= 19024 183
spec 19009 1 2092
+ 598 183
= 19027 1
s 319
s 13933
= 19030 208
refl 19029
law 19032
subst 19031 319 17 2092 19033
addS 318 5
law 19035
subst 19028 19029 183 19034 19036
mp 19025 19026 19037
intro 19038
mp 19011 19023 19039
intro 19040
mp 19014 19015 19041
intro 19042
mp 19000 2092 19043
intro 19044
+ 601 0
= 19046 313
imp 19047 89
all 19048
imp 19049 89
imp 19050 89
imp 12515 19051
imp 19052 89
spec 18998 0 2092
spec 250 127 2092
mp 12515 2092 19055
* 313 208
+ 19057 0
= 19058 183
spec 19048 208 2092
+ 14347 0
= 19061 1
+ 318 313
= 14193 1
+ 64 1
+ 64 183
= 19065 19066
= 1 591
= 1 183
refl 6
law 19070
subst 19069 6 313 2092 19071
refl 313
law 19073
subst 19068 313 6 19072 19074
+ 58 6
refl 19076
law 19077
subst 19067 6 313 19075 19078
subst 19064 19024 183 19037 19079
mulS 313 1
law 19081
add0 19057
law 19083
subst 19062 19057 19063 19082 19084
subst 19062 19063 183 19080 19085
mp 19059 19060 19086
intro 19087
mp 19050 19056 19088
intro 19089
mp 19053 19054 19090
intro 19091
mp 19000 2092 19092
intro 19093
mp 19002 19045 19094
intro 19095
dne 19096
mp 19000 2092 19097
intro 19098
gen 19099
mp 322 18989 19100
intro 19101
dne 19102
intro 19103
mp 325 2092 14084
intro 19105
dne 19106
mp 317 19104 19107
mp 18983 2092 19108
intro 19109
gen 19110
mp 328 2092 19111
intro 19112
dne 19113
intro 19114
gen 19115
mp 18932 18972 19116
gen 19117
mp 331 18920 19118
intro 19119
imp 9908 298
imp 259 19121
all 19122
imp 19123 302
imp 19124 89
imp 19125 89
imp 259 19126
imp 19127 89
imp 19128 89
all 19129
imp 19130 89
imp 310 19131
all 19132
imp 1479 298
imp 259 19134
all 19135
imp 19136 215
imp 19137 89
imp 19138 89
imp 259 19139
imp 19140 89
imp 19141 89
all 19142
imp 19143 89
ind 310
= 59 183
imp 19146 89
all 19147
imp 19148 89
imp 1479 19149
imp 259 19150
all 19151
imp 117 89
imp 19152 19153
imp 19154 89
imp 19155 89
imp 250 19156
imp 19157 89
spec 19142 208 2092
= 246 0
imp 19160 89
all 19161
imp 19162 89
spec 196 0 2092
spec 7937 1 7938
spec 7936 0 19165
mp 259 19166 2092
mp 1479 19167 2092
mp 19163 19164 19168
intro 19169
dne 19170
intro 19171
intro 19172
gen 19173
mp 19152 2092 19174
mp 117 19175 13742
intro 19176
mp 19155 18953 19177
intro 19178
mp 19158 19159 19179
intro 19180
mp 19144 19145 19181
= 8 591
imp 19183 89
all 19184
imp 19185 89
imp 19186 298
imp 259 19187
all 19188
imp 19189 8823
imp 19190 89
imp 19191 89
imp 259 19192
imp 19193 89
imp 19194 89
all 19195
imp 19196 89
* 5 183
= 246 19198
imp 19199 89
all 19200
imp 19201 89
* 17 313
= 59 19203
imp 19204 89
all 19205
imp 19206 89
imp 9908 19207
imp 259 19208
all 19209
= 128 19198
imp 19211 89
all 19212
imp 19213 89
imp 19214 89
imp 19210 19215
imp 19216 89
imp 19217 89
imp 19202 19218
imp 19219 89
spec 19195 10065 2092
spec 266 1 2092
spec 265 6 19222
mp 259 19223 2092
spec 250 5 2092
mp 7932 19224 19225
mp 19202 2092 19226
imp 19069 89
spec 4409 183 4411
imp 393 446
imp 259 19230
spec 19231 1 2092
mp 259 19232 2092
spec 281 17 5199
spec 224 183 9104
mp 9908 19235 2092
mp 19228 19236 2092
mp 317 19234 19237
mp 294 19233 19238
mp 298 19229 19239
mp 19207 2092 19240
intro 19241
= 64 19198
spec 19205 5 2092
= 4314 19203
subst 1205 1 183 2092 6115
* 1 313
= 318 19247
spec 66 183 2092
spec 19248 5 19249
subst 19245 183 1 19246 19250
mp 19243 19244 19251
intro 19252
mp 19207 2092 19253
intro 19254
mp 19228 19242 19255
intro 19256
dne 19257
intro 19258
intro 19259
gen 19260
mp 19210 2092 19261
= 8 19198
imp 19263 89
all 19264
imp 19265 89
spec 2451 10065 2465
mp 136 19267 2092
spec 289 1 2092
spec 288 6 19269
mp 7932 19270 19225
mp 19266 19268 19271
mp 19214 19262 19272
intro 19273
mp 19217 19227 19274
intro 19275
mp 19220 19221 19276
intro 19277
intro 19278
mp 136 2092 2092
intro 19280
intro 19281
mp 303 2092 19282
intro 19283
dne 19284
mp 136 19279 19285
intro 19286
mp 301 2092 2092
intro 19288
intro 19289
mp 303 2092 19290
intro 19291
dne 19292
mp 301 19287 19293
intro 19294
mp 304 2092 2092
intro 19296
intro 19297
mp 306 2092 19298
intro 19299
dne 19300
mp 304 19295 19301
intro 19302
mp 306 2092 13234
intro 19304
dne 19305
mp 259 19303 19306
intro 19307
mp 307 19308 2092
mp 19197 2092 19309
intro 19310
gen 19311
mp 309 2092 19312
intro 19313
dne 19314
intro 19315
gen 19316
mp 19133 19182 19317
gen 19318
mp 312 19120 19319
intro 19320
+ 4424 1
= 19322 69
imp 19323 89
all 19324
imp 19325 89
= 25 4424
imp 19327 89
all 19328
imp 19329 89
= 128 15847
imp 19331 89
all 19332
imp 19333 89
+ 15847 1
= 19335 5
imp 19336 89
all 19337
imp 19338 89
imp 19339 136
imp 19334 19340
spec 14573 10005 14574
spec 19341 59 19342
= 5 10005
spec 14438 10005 14439
= 1 4424
refl 10005
law 19347
subst 19346 10005 5 8708 19348
mp 19344 19345 19349
mp 19330 19343 19350
= 19335 163
imp 19352 89
all 19353
imp 19354 89
imp 259 19355
imp 3286 19356
= 162 761
imp 19358 89
all 19359
imp 19360 89
imp 123 19361
imp 8888 19362
all 19363
spec 8817 5 8818
spec 19364 51 19365
spec 19357 1 19366
mp 5091 19367 5113
mp 259 19368 2092
mp 19326 19351 19369
intro 19370
gen 19371
gen 19372
mp 290 19321 19373
intro 19374
+ 10313 1
= 19376 9383
imp 19377 89
all 19378
imp 19379 89
= 7478 18
imp 19381 89
all 19382
imp 19383 89
imp 19384 2449
all 19385
spec 181 5 2092
spec 19386 1 19387
spec 179 51 19388
= 184 9383
imp 19390 89
all 19391
imp 19392 89
= 19376 183
imp 19394 89
all 19395
imp 19396 89
+ 9725 1
= 19398 313
imp 19399 89
all 19400
imp 19401 89
= 19398 5
imp 19403 89
all 19404
imp 19405 89
imp 4068 19406
imp 19402 19407
+ 9727 1
= 19409 17
imp 19410 89
all 19411
imp 19412 89
= 19409 5
imp 19414 89
all 19415
imp 19416 89
imp 123 19417
imp 19413 19418
all 19419
spec 140 9383 2092
spec 19420 6 19421
spec 19408 9380 19422
= 9383 6
imp 10469 19406
spec 125 9383 2092
spec 19425 6 19426
subst 19069 6 9714 10482 19071
subst 10469 9714 6 19428 10316
mp 19424 19427 19429
mp 19397 19423 19430
= 7 9383
imp 19432 89
all 19433
imp 19434 89
spec 8629 9380 8634
mp 188 19436 2092
= 208 9380
spec 9375 9380 9376
subst 9384 9380 246 9382 9399
subst 9374 246 9380 19440 9409
mp 19438 19439 19441
mp 19435 19437 19442
mp 19393 19431 19443
mp 19380 19389 19444
intro 19445
gen 19446
gen 19447
mp 283 19375 19448
intro 19449
= 1620 378
imp 19451 89
all 19452
imp 19453 89
* 127 64
= 19455 69
spec 19452 64 2092
* 142 1069
= 19458 1
* 268 5
* 761 17
= 19461 4314
refl 19460
law 19463
subst 19462 268 17 2092 19464
= 1 19461
spec 5022 5 5023
subst 19466 19460 19455 19467 19464
subst 19459 19460 69 19465 19468
mp 19456 19457 19469
intro 19470
mp 19454 2092 19471
intro 19472
gen 19473
mp 271 2092 19474
intro 19475
dne 19476
intro 19477
gen 19478
gen 19479
gen 19480
mp 280 19450 19481
intro 19482
+ 1233 1
= 19484 69
imp 19485 89
all 19486
imp 19487 89
= 19484 5
imp 19489 89
all 19490
imp 19491 89
imp 19492 259
imp 1237 19493
spec 7937 1233 7938
spec 19494 59 19495
= 51 1233
imp 4225 259
spec 125 51 2092
spec 19498 1233 19499
mp 19497 19500 10174
mp 1237 19496 19501
= 19484 163
imp 19503 89
all 19504
imp 19505 89
imp 259 19506
imp 523 19507
= 14619 761
imp 19509 89
all 19510
imp 19511 89
imp 123 19512
imp 389 19513
all 19514
spec 14634 5 14635
spec 19515 51 19516
spec 19508 1 19517
mp 255 19518 2092
mp 259 19519 2092
mp 19488 19502 19520
intro 19521
intro 19522
gen 19523
gen 19524
mp 267 19483 19525
intro 19526
gen 7944
mp 251 19527 19528
intro 19529
= 236 235
= 235 3176
imp 19532 5250
imp 8792 19533
= 3176 236
imp 19535 767
imp 2449 19536
all 19537
spec 241 5 2092
spec 19538 17 19539
spec 19534 1 19540
mp 405 19541 8827
* 127 6
= 1 19543
refl 235
law 19545
subst 19544 235 236 2092 19546
mp 19531 19542 19547
subst 1399 5 17 19548 4235
mp 37 2092 19549
intro 19550
imp 147 3179
imp 2456 3183
all 19553
spec 241 17 2092
spec 19554 5 19555
spec 19552 1 19556
mp 132 19557 2092
mp 237 19558 2092
mp 37 2092 19559
intro 19560
mp 8822 19551 19561
intro 19562
dne 19563
intro 19564
gen 19565
gen 19566
gen 19567
mp 245 19530 19568
intro 19569
= 10065 0
= 142 143
= 1 9731
refl 5588
law 19574
subst 19573 5588 127 5590 19575
subst 19572 0 1 6116 19576
subst 2673 128 17 2092 19577
intro 19578
= 19065 0
= 15680 0
imp 19581 206
spec 233 64 2092
spec 19582 1 19583
+ 1069 5
= 19585 1
= 1 19198
mulS 1 5
law 19588
refl 10065
law 19590
subst 19587 10065 19065 19589 19591
subst 19586 10065 0 2092 19592
mp 19580 19584 19593
mp 206 19579 19594
intro 19595
+ 19543 10065
+ 19543 0
= 19597 19598
+ 1 19198
= 19600 9386
= 19198 0
imp 19601 19602
+ 1 19203
= 19604 13
= 19203 5
imp 19605 19606
all 19607
spec 46 10065 2092
spec 19608 0 19609
spec 19603 19543 19610
* 142 183
+ 19612 19198
= 19613 1
* 128 6
* 7349 183
= 19616 1
* 17 6
* 127 183
= 19619 1
+ 19612 0
= 1 19621
add0 19543
law 19623
refl 19598
law 19625
subst 19622 19598 19543 19624 19626
= 1 19612
refl 19543
law 19629
subst 19628 19543 19618 2092 19630
subst 19620 19543 19598 19627 19631
= 19616 10486
refl 19615
law 19634
subst 19633 128 17 2092 19635
subst 19617 19618 19598 19632 19636
+ 3191 127
+ 64 19638
+ 1 19639
= 1 19616
* 7001 9714
+ 5 142
* 19643 10412
= 19644 1
+ 1 64
+ 19646 19638
+ 17670 1
+ 5 15680
= 19648 19649
spec 22 64 15011
spec 19650 19638 19651
* 1 9714
* 127 9714
+ 19653 19654
* 5 10412
* 142 10412
+ 19656 19657
= 19658 1
+ 19646 19654
+ 17670 19657
= 19661 19648
= 19657 1
+ 127 3191
spec 6584 3191 6585
+ 15847 163
+ 4456 161
= 19667 1
+ 127 163
+ 142 161
= 19670 143
refl 19669
law 19672
subst 19671 163 3191 3196 19673
= 19667 9704
spec 53 127 2092
refl 19666
law 19677
subst 19675 15847 127 19676 19678
subst 19668 19669 19664 19674 19679
* 142 246
+ 4456 1620
= 19681 19682
spec 17737 51 17738
spec 19683 5 19684
subst 19663 19666 19664 19680 19685
subst 19663 19664 19638 19665 19686
refl 19660
law 19688
subst 19662 19654 19638 19687 19689
+ 1 19657
= 19658 19691
= 19656 1
+ 52 64
+ 10005 1069
+ 1 1069
= 19695 19696
refl 19694
law 19698
subst 19697 52 1 10009 19699
spec 10015 5 10017
subst 19693 19694 19646 19700 19701
refl 19655
law 19703
subst 19692 19653 19646 19702 19704
subst 19659 19660 19647 19690 19705
* 19643 1
+ 59 1620
= 19707 19708
spec 79 127 15132
spec 19709 9714 19710
subst 19645 19655 19647 19706 19711
subst 19645 19647 19640 19652 19712
* 7001 6
* 19643 183
= 19715 19707
refl 19714
law 19717
subst 19716 6 9714 10482 19718
spec 6584 1 6585
subst 19633 128 7001 19720 19635
subst 19617 19714 19642 19719 19721
subst 19617 19642 19640 19713 19722
subst 19641 19615 19640 19723 19635
+ 19638 19646
+ 945 142
+ 19726 17670
= 19727 1
+ 64 127
+ 1 19729
+ 3191 19730
+ 1069 142
+ 5 19732
+ 945 19733
= 19734 1
+ 3191 19729
+ 1 19736
+ 945 19732
+ 5 19738
= 19739 8
+ 945 15680
+ 1069 9549
= 19741 19742
spec 17860 64 17861
spec 19743 127 19744
refl 19737
law 19746
subst 19740 19736 19639 19745 19747
spec 17860 1 17861
spec 16921 19729 19749
subst 19735 19737 19640 19748 19750
+ 127 19646
+ 3191 19752
+ 142 17670
+ 945 19754
= 19755 9549
= 19754 1
+ 127 64
+ 1 19758
+ 142 1069
+ 5 19760
= 19761 8
spec 6584 64 6585
refl 19759
law 19764
subst 19762 19758 19729 19763 19765
spec 15454 64 15455
subst 19757 19759 19730 19766 19767
refl 19753
law 19769
subst 19756 19752 19730 19768 19770
+ 19726 1
+ 945 143
= 19772 19773
+ 4570 5
+ 19775 1
= 19776 17856
all 19777
spec 23 3191 2092
spec 19778 127 19779
spec 19774 19646 19780
subst 19728 19753 19731 19771 19781
subst 19728 19731 19640 19751 19782
+ 19638 10065
+ 19726 19198
= 19785 19772
= 19198 1
= 19198 59
subst 19788 6 9714 10482 19591
subst 19787 19653 19646 19702 19789
refl 19784
law 19791
subst 19786 10065 19646 19790 19792
= 19613 19600
= 19612 1
= 19612 1620
subst 19796 6 9714 10482 19630
subst 19795 19654 19638 19687 19797
refl 19597
law 19799
subst 19794 19543 19638 19798 19800
subst 19614 19784 19725 19793 19801
subst 19614 19725 19640 19783 19802
subst 19614 19640 19615 19724 19803
subst 19614 19615 19598 19637 19804
mp 19599 19611 19805
mp 19571 19596 19806
mp 3178 2092 19807
intro 19808
gen 19809
mp 131 2092 19810
intro 19811
dne 19812
intro 19813
intro 19814
gen 19815
gen 19816
gen 19817
mp 242 19570 19818
intro 19819
+ 5 208
= 19821 0
= 208 0
imp 19822 19823
imp 232 19824
all 19825
= 9386 0
imp 19827 6094
ind 232
mp 19828 19829 6110
= 9 0
nz 8
law 19832
s 18
= 19834 1
+ 17 6
= 1 19836
addS 5 1
law 19838
refl 19821
law 19840
subst 19837 19821 9 19839 19841
subst 19835 19821 0 2092 19842
mp 19831 19833 19843
intro 19844
dne 19845
intro 19846
intro 19847
gen 19848
mp 19826 19830 19849
gen 19850
mp 234 19820 19851
intro 19852
spec 8632 1 8633
spec 4070 5 19854
spec 13602 1 13603
mp 123 19856 2092
mp 202 19857 2092
mp 201 19855 19858
mp 219 19859 2092
mp 9284 9285 19860
intro 19861
dne 19862
intro 19863
intro 19864
gen 19865
gen 19866
mp 230 19853 19867
intro 19868
mp 207 18818 2092
spec 1292 1 2092
+ 591 5
= 19872 1
= 1 148
refl 150
law 19875
subst 19874 150 17 2092 19876
subst 1501 17 150 19877 2899
= 19872 143
+ 51 7001
+ 127 208
+ 142 6
= 1 19882
= 19882 1
+ 127 246
+ 142 9714
= 19886 1
+ 51 128
+ 51 7349
= 19889 246
refl 19888
law 19891
subst 19890 128 7001 19720 19892
+ 142 246
+ 51 143
= 19894 19895
spec 15444 51 15445
spec 19896 1 19897
subst 19887 19888 19880 19893 19898
= 19882 143
refl 19881
law 19901
subst 19900 208 246 9409 19902
subst 19884 19885 19880 19899 19903
subst 19883 19881 19880 19904 19902
+ 9690 1
+ 9692 5
= 19907 1
+ 9692 1
= 19909 19895
spec 9989 127 9990
spec 19910 1 19911
subst 19908 19888 19880 19893 19912
= 19872 13
refl 695
law 19915
subst 19914 313 9690 9743 19916
subst 19873 19906 19880 19913 19917
subst 19873 19880 19881 19905 19918
subst 19879 208 5 7983 19919
subst 19873 150 17 19878 19920
mp 4061 19871 19921
intro 19922
mp 1294 2092 19923
intro 19924
gen 19925
mp 211 19870 19926
intro 19927
dne 19928
mp 4064 2092 19929
intro 19930
= 127 128
= 1 5588
refl 10470
law 19934
subst 19933 10470 17 17807 19935
subst 19932 0 1 6116 19936
subst 2833 25 5 2092 19937
mp 37 2092 19938
intro 19939
dne 19940
mp 4064 2092 19941
intro 19942
mp 207 19931 19943
intro 19944
dne 19945
mp 4064 2092 19946
intro 19947
gen 19948
mp 122 2092 19949
intro 19950
dne 19951
intro 19952
intro 19953
gen 19954
gen 19955
mp 226 19869 19956
intro 19957
= 8 183
imp 19959 89
all 19960
imp 19961 89
imp 1160 19962
all 19963
imp 221 19964
all 19965
imp 112 89
imp 19967 1479
all 19968
ind 221
mp 112 2092 6048
intro 19971
dne 19972
intro 19973
gen 19974
mp 19969 19970 19975
spec 189 17 8387
spec 8824 1 2092
imp 665 12537
spec 190 17 2092
spec 19979 1 19980
mp 136 19981 2092
subst 2362 208 5 7983 19982
mp 4064 2092 19983
intro 19984
mp 302 19978 19985
mp 294 19977 19986
subst 19186 208 5 7983 19987
mp 5122 2092 19988
intro 19989
gen 19990
mp 211 19870 19991
intro 19992
dne 19993
mp 19962 2092 19994
intro 19995
spec 112 6 2092
subst 9908 0 1 6116 19997
mp 19962 2092 19998
intro 19999
mp 207 19996 20000
intro 20001
dne 20002
intro 20003
gen 20004
intro 20005
gen 20006
mp 19966 19976 20007
mp 222 19958 20008
intro 20009
imp 19823 89
= 6 208
imp 20012 89
all 20013
imp 20014 89
imp 20011 20015
imp 213 20016
all 20017
imp 6094 89
= 0 208
imp 20020 89
all 20021
imp 20022 89
imp 20019 20023
ind 213
mp 6094 2092 5222
intro 20026
dne 20027
intro 20028
mp 20024 20025 20029
= 208 208
spec 20013 1 2092
refl 208
law 20033
mp 20031 20032 20034
intro 20035
intro 20036
intro 20037
gen 20038
mp 20018 20030 20039
mp 214 20010 20040
intro 20041
mp 201 19855 2092
spec 125 1 2092
spec 124 5 20044
subst 1399 5 1 2092 4235
mp 1205 20045 20046
mp 219 20043 20047
mp 9284 9285 20048
intro 20049
intro 20050
gen 20051
gen 20052
mp 205 20042 20053
intro 20054
nz 1
law 20056
= 19821 6499
+ 1 6
= 20059 9386
= 6 0
imp 20060 20061
+ 1 183
= 20063 13
= 183 5
imp 20064 20065
all 20066
spec 46 208 2092
spec 20067 0 20068
spec 20062 5 20069
= 19836 1
= 1 10470
refl 6499
law 20073
subst 20072 6499 5 6501 20074
subst 17435 5 6499 20075 2092
+ 17 9714
= 20077 1
spec 10304 1 10310
subst 20078 9987 17432 17442 20079
= 19836 25
subst 20081 208 246 9409 19841
subst 20071 16441 17432 20080 20082
subst 20071 17432 7 17450 20083
subst 20071 7 6499 20076 20084
mp 20058 20070 20085
mp 19823 20057 20086
mp 89 2092 20087
intro 20088
gen 20089
mp 194 2092 20090
intro 20091
dne 20092
intro 20093
gen 20094
mp 197 20055 20095
intro 20096
spec 8625 1 2092
+ 313 5
= 20099 208
= 1 150
refl 25
law 20102
subst 20101 25 5 2092 20103
subst 1399 5 25 20104 4235
= 20099 1
+ 51 42
s 25
s 150
= 1 20109
= 20109 1
+ 42 51
+ 6966 51
= 20113 1
+ 1 10412
spec 16442 17 16444
+ 1 10313
+ 5 9725
= 20118 8
refl 20117
law 20120
subst 20119 10313 10412 17802 20121
+ 6966 1
= 20123 10306
spec 22 17 15011
spec 20124 51 20125
subst 20114 20117 20115 20122 20126
subst 20114 20115 20107 20116 20127
s 42
= 1 20113
+ 42 0
s 20131
+ 6966 0
s 20133
= 20134 208
add0 42
law 20136
refl 20132
law 20138
subst 20135 20131 42 20137 20139
addS 42 0
law 20141
subst 20114 20132 20129 20140 20142
refl 20112
law 20144
subst 20130 20112 20129 20143 20145
= 20109 208
refl 20108
law 20148
subst 20147 25 42 7004 20149
subst 20111 20129 20112 20146 20150
subst 20111 20112 20107 20128 20151
subst 20110 20108 20107 20152 20149
+ 9690 5
= 20154 1
+ 51 150
= 20156 246
refl 10303
law 20158
subst 20157 25 42 7004 20159
= 19906 19888
spec 9989 17 9990
spec 20161 1 20162
subst 20155 10303 20107 20160 20163
= 20099 13
refl 184
law 20166
subst 20165 183 10412 17817 20167
subst 20106 10425 20107 20164 20168
subst 20106 20107 20108 20153 20169
subst 20100 25 5 20105 20170
mp 185 20098 20171
intro 20172
mp 8627 2092 20173
intro 20174
gen 20175
mp 122 2092 20176
intro 20177
dne 20178
intro 20179
gen 20180
gen 20181
mp 191 20097 20182
intro 20183
spec 145 1 2092
+ 128 5
= 20186 18
= 7478 128
= 7349 127
imp 20188 20189
= 12758 8
= 12757 5
imp 20191 20192
all 20193
spec 40 128 2092
spec 20194 17 20195
spec 20190 5 20196
+ 7349 17
= 20198 1
+ 1 6966
+ 148 5
= 1 20201
= 20201 1
+ 7268 5
= 20204 1
+ 5 7001
spec 32 127 15304
+ 17 7349
= 20208 25
refl 10306
law 20210
subst 20209 128 7001 19720 20211
+ 7268 1
+ 17 143
= 20213 20214
spec 10324 127 10325
spec 20215 1 20216
subst 20205 10306 20206 20212 20217
subst 20205 20206 20200 20207 20218
= 20201 13
refl 174
law 20221
subst 20220 150 6966 7293 20222
subst 20203 20123 20200 20219 20223
subst 20202 174 20200 20224 20222
+ 7001 5
+ 19643 17
= 20227 1
+ 1 150
+ 5 148
= 20230 8
refl 20229
law 20232
subst 20231 150 6966 7293 20233
+ 19643 1
= 20235 15453
spec 22 127 15011
spec 20236 5 20237
subst 20228 20229 20200 20234 20238
= 20198 42
refl 20186
law 20241
subst 20240 128 7001 19720 20242
subst 20199 20226 20200 20239 20243
subst 20199 20200 174 20225 20244
subst 20199 174 18 2092 20245
mp 20187 20197 20246
mp 129 20185 20247
intro 20248
mp 147 2092 20249
intro 20250
gen 20251
mp 177 2092 20252
intro 20253
dne 20254
intro 20255
gen 20256
gen 20257
gen 20258
mp 182 20184 20259
intro 20260
= 9631 161
imp 20262 89
all 20263
imp 20264 89
= 9643 4875
imp 20266 89
all 20267
imp 20268 89
+ 3191 1620
+ 4875 20270
= 20271 161
spec 20267 20270 2092
+ 945 64
+ 9497 20274
= 20275 3028
= 1 14862
refl 505
law 20278
subst 20277 505 142 2092 20279
subst 5657 142 505 20280 12678
* 14862 5
+ 945 20282
+ 9497 20283
* 14862 1
= 20284 20285
= 1 7349
refl 128
law 20288
subst 20287 128 17 2092 20289
subst 1501 17 128 20290 2899
= 20284 1
+ 3191 4570
+ 4892 20293
+ 64 20294
* 505 128
* 14862 7349
= 1 20297
= 20297 1
+ 5 394
* 20300 7001
+ 17 542
* 20302 19643
= 20303 1
+ 64 3191
+ 4892 4570
+ 20305 20306
+ 1069 945
+ 6717 4580
+ 20308 20309
= 20310 1
+ 3191 20306
+ 64 20312
+ 945 20309
+ 1069 20314
= 20315 15680
+ 945 14943
+ 6717 9549
= 20317 20318
spec 17860 4892 17861
spec 20319 4570 20320
refl 20313
law 20322
subst 20316 20312 20294 20321 20323
+ 20308 1
= 20325 19742
spec 15794 3191 15795
spec 20326 20306 20327
subst 20311 20313 20295 20324 20328
* 5 7001
* 394 7001
+ 20330 20331
* 17 19643
* 542 19643
+ 20333 20334
= 20335 1
+ 20305 20331
+ 20308 20334
= 20338 20325
= 20334 1
+ 1588 4875
+ 4734 9497
= 20342 1
+ 4892 4875
+ 6717 9497
= 20345 14943
spec 15516 127 15517
refl 20344
law 20348
subst 20346 4875 4570 20347 20349
+ 1 9497
= 20342 20351
refl 20341
law 20353
subst 20352 1588 4892 15518 20354
subst 20343 20344 20306 20350 20355
* 542 8
+ 4734 3608
= 20357 20358
spec 7764 1 7765
spec 20359 127 20360
subst 20340 20341 20306 20356 20361
refl 20337
law 20363
subst 20339 20331 20306 20362 20364
+ 1 20334
= 20335 20366
= 20333 1
+ 59 3191
+ 69 945
= 20370 9550
refl 20369
law 20372
subst 20371 59 64 4317 20373
spec 15076 1 15077
spec 72 127 20375
subst 20368 20369 20305 20374 20376
refl 20332
law 20378
subst 20367 20330 20305 20377 20379
subst 20336 20337 20307 20365 20380
* 20302 1
+ 70 3608
= 20382 20383
* 150 1
+ 268 59
= 20385 20386
all 20387
spec 80 5 2092
spec 20388 394 20389
spec 20384 7001 20390
subst 20304 20332 20307 20381 20391
subst 20304 20307 20295 20329 20392
* 20300 128
* 20302 7349
= 20395 20382
refl 20394
law 20397
subst 20396 128 7001 19720 20398
* 1 7349
= 20297 20400
spec 7073 5 7074
refl 20296
law 20403
subst 20401 505 20300 20402 20404
subst 20299 20394 20301 20399 20405
subst 20299 20301 20295 20393 20406
subst 20298 20296 20295 20407 20404
+ 4892 3191
+ 64 20409
+ 4570 20410
+ 6717 945
+ 1069 20412
+ 4580 20413
= 20414 1
+ 4570 20409
+ 64 20416
+ 4580 20412
+ 1069 20418
= 20419 15680
= 20418 1
+ 4570 3191
+ 4892 20422
+ 4580 945
+ 6717 20424
= 20425 14943
+ 4580 1
+ 1 4580
= 20427 20428
spec 15 4570 2092
spec 20429 3191 20430
refl 20423
law 20432
subst 20426 20422 20293 20431 20433
+ 4580 14943
+ 6717 20427
= 20435 20436
+ 4683 8
+ 4683 1
+ 5 20439
= 20438 20440
all 20441
spec 34 4570 2092
spec 20442 4892 20443
spec 20437 3191 20444
subst 20421 20423 20294 20434 20445
refl 20417
law 20447
subst 20420 20416 20294 20446 20448
+ 4580 15680
+ 1069 20427
= 20450 20451
spec 20442 64 20443
spec 20452 20409 20453
subst 20415 20417 20295 20449 20454
* 505 1
+ 3191 20456
+ 4570 20457
+ 4580 20283
= 20459 20427
= 20283 1
+ 64 4892
+ 3191 20462
+ 1069 6717
+ 945 20464
= 20465 1
+ 3191 4892
+ 64 20467
+ 945 6717
+ 1069 20469
= 20470 15680
spec 9551 4892 9552
refl 20468
law 20473
subst 20471 20467 20409 20472 20474
spec 19743 4892 19744
subst 20466 20468 20410 20475 20476
= 20283 9549
= 20282 1
* 20300 1
* 20302 5
= 20481 1
+ 59 1588
+ 69 4734
= 20484 1
+ 64 1588
+ 1069 4734
= 20487 15680
refl 20486
law 20489
subst 20488 1588 4892 15518 20490
= 20484 7733
refl 20483
law 20493
subst 20492 59 64 4317 20494
subst 20485 20486 20462 20491 20495
spec 20384 1 20390
subst 20482 20483 20462 20496 20497
= 20282 64
refl 20456
law 20500
subst 20499 505 20300 20402 20501
subst 20479 20480 20462 20498 20502
refl 20457
law 20504
subst 20478 20456 20462 20503 20505
subst 20461 20463 20410 20477 20506
refl 20458
law 20508
subst 20460 20457 20410 20507 20509
+ 1 20283
= 20284 20511
+ 4875 20457
refl 20513
law 20514
subst 20512 4875 4570 20347 20515
subst 20292 20458 20411 20510 20516
subst 20292 20411 20295 20455 20517
subst 20292 20295 20296 20408 20518
subst 20286 128 17 20291 20519
subst 20276 505 142 20281 20520
mp 20272 20273 20521
intro 20522
mp 20269 2092 20523
intro 20524
gen 20525
mp 131 2092 20526
intro 20527
dne 20528
mp 20265 2092 20529
intro 20530
gen 20531
mp 146 2092 20532
intro 20533
dne 20534
intro 20535
intro 20536
gen 20537
gen 20538
gen 20539
gen 20540
mp 173 20261 20541
intro 20542
+ 394 127
+ 20544 1
= 20545 148
imp 20546 89
all 20547
imp 20548 89
+ 542 142
+ 20550 1
= 20551 20544
imp 20552 89
all 20553
imp 20554 89
+ 20544 8
= 20556 148
spec 20553 8 2092
+ 20550 18
= 20559 7001
+ 14862 1
= 20559 20561
= 20559 1
+ 127 394
+ 5 20564
+ 1 20565
+ 505 128
+ 14862 7349
= 1 20568
= 20568 1
+ 20300 7001
+ 20302 19643
= 20572 1
+ 1 20564
+ 5 20574
spec 32 20564 15304
+ 394 7001
+ 5 20577
+ 542 19643
+ 17 20579
= 20580 25
= 20579 1
+ 1 20544
+ 5 20550
= 20584 8
spec 7073 127 7074
refl 20583
law 20587
subst 20585 20544 20564 20586 20588
+ 549 8
+ 5 7202
= 20590 20591
all 20592
spec 34 394 2092
spec 20593 1 20594
spec 6957 127 20595
subst 20582 20583 20574 20589 20596
refl 20578
law 20598
subst 20581 20577 20574 20597 20599
+ 20302 1
+ 17 3681
= 20601 20602
spec 10324 394 10325
spec 20603 7001 20604
subst 20573 20578 20575 20600 20605
subst 20573 20575 20566 20576 20606
+ 20300 128
+ 20302 7349
= 20609 20601
refl 20608
law 20611
subst 20610 128 7001 19720 20612
+ 1 7349
= 20568 20614
refl 20567
law 20616
subst 20615 505 20300 20402 20617
subst 20570 20608 20571 20613 20618
subst 20570 20571 20566 20607 20619
subst 20569 20567 20566 20620 20617
+ 20564 13
+ 142 542
+ 20623 7417
= 20624 1
+ 1 20300
+ 127 20626
+ 5 20302
+ 142 20628
= 20629 1
+ 127 20300
+ 1 20631
+ 142 20302
+ 5 20633
= 20634 8
+ 142 25
= 20636 20214
spec 15444 5 15445
spec 20637 394 20638
refl 20632
law 20640
subst 20635 20631 20565 20639 20641
spec 15454 20300 15455
subst 20630 20632 20566 20642 20643
+ 394 13
+ 127 20645
+ 542 7417
+ 142 20647
= 20648 143
= 20647 1
+ 1 505
+ 5 14862
= 20652 8
refl 20651
law 20654
subst 20653 505 20300 20402 20655
spec 6957 5 20595
subst 20650 20651 20626 20656 20657
refl 20646
law 20659
subst 20649 20645 20626 20658 20660
+ 20623 1
+ 142 3681
= 20662 20663
= 7489 15441
all 20665
spec 23 127 2092
spec 20666 394 20667
spec 20664 13 20668
subst 20625 20646 20627 20661 20669
subst 20625 20627 20566 20644 20670
+ 20564 8
+ 20623 18
= 20673 20662
refl 20672
law 20675
subst 20674 8 13 7439 20676
+ 1 18
= 20559 20678
refl 20556
law 20680
subst 20679 20544 20564 20586 20681
subst 20563 20672 20622 20677 20682
subst 20563 20622 20566 20671 20683
subst 20563 20566 20567 20621 20684
subst 20562 128 17 20291 20685
subst 20560 505 142 20281 20686
mp 20557 20558 20687
intro 20688
mp 20555 2092 20689
intro 20690
gen 20691
mp 131 2092 20692
intro 20693
dne 20694
mp 20549 2092 20695
intro 20696
gen 20697
mp 146 2092 20698
intro 20699
dne 20700
intro 20701
intro 20702
gen 20703
gen 20704
gen 20705
gen 20706
mp 160 20543 20707
intro 20708
= 15452 17
spec 8807 8 2092
+ 394 18
= 20712 1
= 20712 13
= 1 12757
subst 20715 7349 127 2092 12898
subst 4276 127 7349 20716 11978
+ 1 19643
+ 12757 5
= 1 20719
= 20719 1
+ 13082 5
= 20722 1
+ 5 6583
spec 32 142 15304
+ 17 505
= 20726 25
spec 6709 1 6710
refl 15453
law 20729
subst 20727 143 6583 20728 20730
+ 13082 1
+ 17 2452
= 20732 20733
spec 10324 142 10325
spec 20734 1 20735
subst 20723 15453 20724 20731 20736
subst 20723 20724 20718 20725 20737
= 20719 13
spec 6709 5 6710
refl 7478
law 20741
subst 20739 7349 19643 20740 20742
subst 20721 20235 20718 20738 20743
subst 20720 7478 20718 20744 20742
+ 142 13
+ 394 7417
= 20747 1
+ 5 12757
= 20749 8
refl 20614
law 20751
subst 20750 7349 19643 20740 20752
spec 6958 1 6959
spec 15443 5 20754
subst 20748 20614 20718 20753 20755
= 20712 2452
refl 15452
law 20758
subst 20757 8 13 7439 20759
subst 20713 20746 20718 20756 20760
subst 20713 20718 7478 20745 20761
subst 20714 7349 127 20717 20762
subst 20713 128 17 20291 20763
mp 20710 20711 20764
intro 20765
mp 8809 2092 20766
intro 20767
gen 20768
mp 131 2092 20769
intro 20770
dne 20771
mp 2449 2092 20772
intro 20773
gen 20774
mp 131 2092 20775
intro 20776
dne 20777
intro 20778
intro 20779
gen 20780
gen 20781
gen 20782
mp 141 20709 20783
intro 20784
= 6499 1
spec 121 0 2092
= 10470 1
subst 20788 5 1 2092 6501
mp 20786 20787 20789
intro 20790
intro 20791
gen 20792
gen 20793
mp 126 20785 20794
intro 20795
= 9380 208
spec 115 51 2092
= 1 6
subst 20799 208 246 9409 20034
subst 9385 246 208 20800 9382
mp 20797 20798 20801
intro 20802
gen 20803
mp 118 20796 20804
intro 20805
spec 110 1 2092
mp 3 20807 5793
intro 20808
gen 20809
mp 113 20806 20810
intro 20811
= 9386 1
spec 105 0 2092
mp 20813 20814 9391
intro 20815
gen 20816
mp 108 20812 20817
intro 20818
* 1 0
= 20820 0
spec 100 0 2092
mul0 1
law 20823
mp 20821 20822 20824
intro 20825
gen 20826
mp 103 20819 20827
intro 20828
spec 95 1 2092
mp 56 20830 9402
intro 20831
gen 20832
mp 98 20829 20833
intro 20834
spec 90 51 2092
mp 53 20836 10009
intro 20837
gen 20838
mp 93 20835 20839
intro 20840
* 69 208
* 17 236
= 20842 20843
imp 84 20844
all 20845
* 59 0
* 5 20820
= 20847 20848
ind 84
* 69 0
= 20851 1
= 5577 70
= 1 6096
refl 20820
law 20855
subst 20854 20820 0 20824 20856
refl 6096
law 20858
subst 20853 0 20820 20857 20859
= 1 5577
mul0 5
law 20862
subst 20861 6096 0 20863 20859
subst 3166 6096 20848 20860 20864
mul0 59
law 20866
subst 20852 0 20848 20865 20867
mp 20849 20850 20868
* 378 6
= 20870 1
+ 82 69
* 378 5
+ 20873 378
= 20874 1
+ 83 69
+ 18075 378
= 20877 1
+ 59 5
* 17 20879
+ 69 17
* 127 20881
= 20882 268
= 1 19618
mulS 5 1
law 20885
refl 236
law 20887
subst 20884 236 20879 20886 20888
refl 20880
law 20890
subst 20883 20879 236 20889 20891
= 1 20882
* 127 818
+ 18075 268
= 20894 20895
spec 15859 59 15860
spec 20896 5 20897
subst 20893 20880 20876 20898 20891
subst 20878 20880 20843 20892 20899
= 20874 17248
refl 20872
law 20902
subst 20901 82 83 2092 20903
subst 20875 20876 20843 20900 20904
mulS 69 1
law 20906
subst 20871 20872 20843 20905 20907
intro 20908
gen 20909
mp 20846 20869 20910
gen 20911
gen 20912
mp 87 20841 20913
intro 20914
* 7449 5
= 20916 1
* 1 18
* 5 7449
= 20919 1
+ 4314 64
+ 3191 1069
= 20922 1
+ 70 64
+ 163 1069
= 20925 800
spec 66 1 2092
spec 65 5 20927
refl 20924
law 20929
subst 20926 64 59 20928 20930
= 20922 19696
spec 65 17 20927
refl 20921
law 20934
subst 20932 4314 70 20933 20935
subst 20923 20924 77 20931 20936
* 5 128
+ 3191 59
= 20938 20939
spec 73 17 10016
spec 20940 5 20941
subst 20920 20921 77 20937 20942
* 7449 1
* 1 7449
= 20944 20945
spec 66 18 2092
spec 20946 1 20947
subst 20917 20918 77 20943 20948
gen 20949
gen 20950
gen 20951
mp 81 20915 20952
intro 20953
* 17 19821
+ 69 235
= 20955 20956
imp 72 20957
all 20958
* 5 9386
+ 59 6096
= 20960 20961
ind 72
* 17 6499
= 20964 1
= 69 1
+ 59 0
+ 69 0
= 20968 818
refl 20967
law 20970
subst 20969 0 6096 20864 20971
= 1 20968
add0 59
law 20974
subst 20973 20967 59 20975 20971
subst 20966 20967 20961 20972 20976
= 20964 70
refl 20960
law 20979
subst 20978 9386 1 9391 20980
subst 20965 59 20961 20977 20981
mp 20962 20963 20982
* 127 19836
= 20984 1
* 17 9
* 127 19834
= 20987 1
+ 68 17
* 127 18
+ 20990 127
= 20991 1
+ 71 17
+ 378 163
+ 20994 127
= 20995 1
+ 70 17
+ 69 20997
+ 163 127
+ 378 20999
= 21000 787
mulS 17 1
law 21002
subst 19544 235 20997 21003 19546
refl 20998
law 21005
subst 21001 20997 235 21004 21006
+ 20994 1
+ 378 800
= 21008 21009
+ 5845 1
+ 751 8
= 21011 21012
all 21013
spec 23 69 2092
spec 21014 70 21015
spec 21010 17 21016
subst 20996 20998 20956 21007 21017
= 20991 7001
refl 20989
law 21020
subst 21019 68 71 2092 21021
subst 20992 20993 20956 21018 21022
mulS 17 8
law 21024
subst 20988 20989 20956 21023 21025
= 20984 268
refl 20955
law 21028
subst 21027 19821 9 19839 21029
subst 20985 20986 20956 21026 21030
intro 21031
gen 21032
mp 20959 20983 21033
gen 21034
gen 21035
mp 75 20954 21036
intro 21037
= 236 18836
imp 65 21039
all 21040
= 20820 48
ind 65
= 6096 1
subst 21044 0 48 12375 20824
mp 21042 21043 21045
= 19618 1
= 20881 1
+ 64 5
* 6 17
= 1 21050
spec 62 1 2092
spec 61 5 21052
refl 18836
law 21054
subst 21051 18836 21049 21053 21055
= 20881 42
refl 20879
law 21058
subst 21057 59 64 2092 21059
subst 21048 21049 18836 21056 21060
subst 21047 20879 18836 21061 20886
intro 21062
gen 21063
mp 21041 21046 21064
gen 21065
mp 67 21038 21066
intro 21067
* 6 208
+ 236 208
= 21069 21070
imp 61 21071
all 21072
+ 20820 0
= 18954 21074
ind 61
= 18958 1
+ 6096 0
= 1 21078
add0 20820
law 21080
refl 21074
law 21082
subst 21079 21074 20820 21081 21083
subst 3166 20820 21074 21084 20857
subst 21077 0 21074 21085 18962
mp 21075 21076 21086
* 183 6
= 21088 1
+ 12574 183
= 21090 1
+ 60 6
+ 69 5
+ 21093 183
= 21094 1
+ 60 5
s 21096
+ 21093 17
s 21098
= 21099 1
+ 20879 1
s 21101
+ 20881 5
s 21103
= 21104 1
+ 20879 208
+ 20881 6
= 21107 20059
refl 21106
law 21109
subst 21108 20879 236 20889 21110
= 1 21107
addS 20879 1
law 21113
subst 21112 21106 21102 21114 21110
subst 21105 21106 21070 21111 21115
= 21099 208
+ 21093 1
+ 818 5
= 21118 21119
+ 475 1
+ 787 5
= 21121 21122
all 21123
spec 29 59 2092
spec 21124 1 21125
spec 21120 5 21126
refl 21097
law 21128
subst 21117 21096 21101 21127 21129
subst 21100 21102 21070 21116 21130
addS 60 5
law 21132
subst 21095 21097 21070 21131 21133
= 21090 20063
subst 21135 58 60 2092 19078
subst 21091 21092 21070 21134 21136
mulS 6 1
law 21138
subst 21089 19076 21070 21137 21139
intro 21140
gen 21141
mp 21073 21087 21142
gen 21143
mp 63 21068 21144
intro 21145
* 51 208
= 21147 208
imp 56 21148
all 21149
* 51 0
= 21151 0
ind 56
mul0 51
law 21154
mp 21152 21153 21155
* 51 6
= 21157 1
+ 55 51
+ 9346 51
= 21160 1
+ 55 0
s 21162
+ 9346 0
s 21164
= 21165 1
subst 9401 55 1 2092 9404
= 21165 208
add0 55
law 21169
refl 21163
law 21171
subst 21168 21162 55 21170 21172
subst 21166 9370 208 21167 21173
addS 55 0
law 21175
subst 21161 21163 208 21174 21176
mulS 51 1
law 21178
subst 21158 21159 208 21177 21179
intro 21180
gen 21181
mp 21150 21156 21182
mp 57 21146 21183
intro 21184
= 10005 1
+ 20820 1
+ 6096 5
= 21188 1
= 21188 13
refl 21187
law 21191
subst 21190 20820 0 20824 21192
subst 21189 2 1 5793 21193
mulS 1 0
law 21195
subst 21186 21187 1 21194 21196
gen 21197
mp 54 21185 21198
intro 21199
* 0 208
= 21201 0
imp 49 21202
all 21203
= 1227 0
ind 49
mp 21205 21206 10159
* 0 6
= 21208 1
+ 48 0
+ 5795 0
= 21211 1
add0 48
law 21213
subst 21212 48 0 2092 21214
mulS 0 1
law 21216
subst 21209 21210 0 21215 21217
intro 21218
gen 21219
mp 21204 21207 21220
mp 50 21200 21221
intro 21222
= 128 25
imp 21224 3178
= 143 8
imp 21226 3182
all 21227
spec 40 17 2092
spec 21228 5 21229
spec 21225 1 21230
= 150 1
= 6966 1
spec 14 5 9381
subst 21233 13 8 21234 2092
subst 21232 42 8 21235 7004
mp 36 21231 21236
intro 21237
gen 21238
gen 21239
gen 21240
mp 47 21223 21241
intro 21242
+ 17 208
= 21244 19821
imp 21245 37
imp 38 21246
all 21247
= 6499 9386
imp 21249 119
ind 38
subst 20788 9386 1 9391 2092
subst 768 6499 1 21252 20075
intro 21253
mp 21250 21251 21254
= 20108 9
inj 25 8
law 21257
+ 127 6
= 21259 1
subst 21260 19821 9 19839 2092
= 1 21259
addS 17 1
law 21263
refl 21244
law 21265
subst 21262 21244 20108 21264 21266
subst 20111 21244 9 21261 21267
mp 21256 21258 21268
mp 36 2092 21269
intro 21270
intro 21271
gen 21272
mp 21248 21255 21273
gen 21274
gen 21275
mp 41 21243 21276
intro 21277
+ 127 18
= 21279 1
+ 7449 5
= 21281 1
+ 7417 1
+ 7539 1
= 21284 15707
spec 10324 17 10325
spec 21285 1 21286
= 21281 13
spec 7002 5 7003
refl 19
law 21290
subst 21288 18 7417 21289 21291
subst 21282 21283 31 21287 21292
= 1 21281
+ 7449 1
= 21295 15706
spec 15730 5 15731
spec 21296 1 21297
subst 21294 19 20 21298 21291
subst 21280 19 31 21293 21299
gen 21300
gen 21301
gen 21302
mp 35 21278 21303
intro 21304
+ 17 13
+ 150 17
= 1 21307
spec 15730 1 15731
spec 10323 5 21309
refl 26
law 21311
subst 21308 26 21306 21310 21312
= 21279 128
refl 20
law 21315
subst 21314 8 13 7439 21316
subst 21280 21306 26 21313 21317
subst 21282 20 26 21318 21298
gen 21319
gen 21320
gen 21321
mp 30 21305 21322
intro 21323
+ 18 208
+ 17 19821
= 21325 21326
imp 21 21327
all 21328
+ 8 0
+ 5 9386
= 21330 21331
ind 21
+ 18 0
= 21334 1
= 18 25
= 1 6499
refl 9386
law 21338
subst 21337 9386 1 9391 21339
refl 8
law 21341
subst 21336 1 9386 21340 21342
add0 8
law 21344
subst 21335 8 21331 21343 21345
mp 21332 21333 21346
+ 7449 6
= 21348 1
s 19
s 21281
= 21351 1
s 20
s 21279
= 21354 1
+ 17 9
+ 127 19834
= 21357 128
refl 21356
law 21359
subst 21358 9 19821 19842 21360
= 1 21357
addS 17 8
law 21363
subst 21362 21356 21353 21364 21360
subst 21355 21356 21326 21361 21365
= 21351 208
refl 21350
law 21368
subst 21367 19 20 2092 21369
subst 21352 21353 21326 21366 21370
addS 18 1
law 21372
subst 21349 21350 21326 21371 21373
intro 21374
gen 21375
mp 21329 21347 21376
gen 21377
gen 21378
mp 24 21324 21379
intro 21380
= 19821 17427
imp 14 21382
all 21383
= 9386 2
ind 14
= 1 7479
refl 2
law 21388
subst 21387 2 1 5793 21389
subst 20786 1 2 21390 9391
mp 21385 21386 21391
s 13
= 1 17430
spec 11 1 2092
spec 10 5 21395
subst 21394 17427 21393 21396 17455
= 19834 208
refl 9
law 21399
subst 21398 8 13 2092 21400
subst 19835 21393 17427 21397 21401
subst 20071 9 17427 21402 19839
intro 21403
gen 21404
mp 21384 21392 21405
gen 21406
mp 16 21381 21407
intro 21408
+ 6 208
s 19821
= 21410 21411
imp 10 21412
all 21413
+ 208 0
= 21415 9387
ind 10
+ 6 0
= 21418 1
subst 20012 1 9386 21340 20034
add0 208
law 21421
subst 21419 208 9387 21420 21422
mp 21416 21417 21423
+ 183 6
= 21425 1
s 7
s 17433
= 21428 1
s 9
s 19834
= 21431 208
refl 21430
law 21433
subst 21432 9 19821 19842 21434
= 21428 208
refl 21427
law 21437
subst 21436 7 9 2092 21438
subst 21429 21430 21411 21435 21439
addS 6 1
law 21441
subst 21426 21427 21411 21440 21442
intro 21443
gen 21444
mp 21414 21424 21445
gen 21446
mp 12 21409 21447
intro 21448
+ 0 208
= 21450 208
imp 3 21451
all 21452
= 10154 0
ind 3
mp 21454 21455 10156
+ 0 6
= 21457 1
s 2
s 7479
= 21460 208
refl 21459
law 21462
subst 21461 2 1 2092 21463
addS 0 1
law 21465
subst 21458 21459 208 21464 21466
intro 21467
gen 21468
mp 21453 21456 21469
mp 4 21449 21470"
open FactorSublistKernel.ReplayBlock
theorem goalOk : allowed FactorSublistKernel.Theory.pa target := by decide +kernel
noncomputable def part0 := take FactorSublistKernel.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take FactorSublistKernel.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take FactorSublistKernel.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take FactorSublistKernel.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take FactorSublistKernel.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take FactorSublistKernel.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take FactorSublistKernel.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take FactorSublistKernel.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take FactorSublistKernel.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take FactorSublistKernel.Theory.pa part8.rest 13
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take FactorSublistKernel.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take FactorSublistKernel.Theory.pa part10.rest 13
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take FactorSublistKernel.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take FactorSublistKernel.Theory.pa part12.rest 10
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take FactorSublistKernel.Theory.pa part13.rest 10
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take FactorSublistKernel.Theory.pa part14.rest 2
theorem result15 : part15.passed := by decide +kernel
theorem bodyOk : done FactorSublistKernel.Theory.pa target part15.rest := by decide +kernel
theorem verified : FactorSublistKernel.accept FactorSublistKernel.Theory.pa target certificate := 
  finish FactorSublistKernel.Theory.pa target certificate goalOk
    (link FactorSublistKernel.Theory.pa target (start certificate) 24 result0
    (link FactorSublistKernel.Theory.pa target part0.rest 11 result1
    (link FactorSublistKernel.Theory.pa target part1.rest 12 result2
    (link FactorSublistKernel.Theory.pa target part2.rest 2 result3
    (link FactorSublistKernel.Theory.pa target part3.rest 2 result4
    (link FactorSublistKernel.Theory.pa target part4.rest 2 result5
    (link FactorSublistKernel.Theory.pa target part5.rest 5 result6
    (link FactorSublistKernel.Theory.pa target part6.rest 6 result7
    (link FactorSublistKernel.Theory.pa target part7.rest 7 result8
    (link FactorSublistKernel.Theory.pa target part8.rest 13 result9
    (link FactorSublistKernel.Theory.pa target part9.rest 9 result10
    (link FactorSublistKernel.Theory.pa target part10.rest 13 result11
    (link FactorSublistKernel.Theory.pa target part11.rest 7 result12
    (link FactorSublistKernel.Theory.pa target part12.rest 10 result13
    (link FactorSublistKernel.Theory.pa target part13.rest 10 result14
    (link FactorSublistKernel.Theory.pa target part14.rest 2 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((n10 = 0) → (n9 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n10) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n10) → False)) → False) → ((((n10 * n9) + n12) = n11) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n12 : Nat, (((n10 * n12) = n11) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n5 = n6))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))) → False)) → False) → False)) → False))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((n5 * n7) = n6) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))) → False)) → False) → False)) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n8) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8)))) → False)) → False))))) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → False)))) → False)) → False) → False)) → False) → (((((n2 = 0) → (n1 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → ((((n2 * n1) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n4) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((n8 + n10) = n9) → False)) → False))))))) → ((∀ n7 : Nat, (((n5 + n7) = n6) → False)) → False))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  FactorSublistKernel.export_negative verified FactorSublistKernel.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (∃ n10 : Nat, (∃ n11 : Nat, ((((n10 = 0) → (n9 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n10)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n10)) ∧ (((n10 * n9) + n12) = n11))))) ∧ ((∃ n12 : Nat, ((n10 * n12) = n11)) ∧ (((∃ n12 : Nat, (((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11))))))))))))))) → (n5 = n6))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (∃ n8 : Nat, ((n7 * n8) = n5))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n2 : Nat, ((n0 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∃ n7 : Nat, ((n5 * n7) = n6)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n8)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n8)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8))))))))) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) ∧ ((∃ n4 : Nat, ((n2 * n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) → ((∃ n5 : Nat, ((n4 * n5) = n0)) → False)))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ ((∃ n4 : Nat, ((n3 * n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → False)))))) → ((((n2 = 0) → (n1 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) ∧ (((n2 * n1) + n4) = n0))))) → (∃ n4 : Nat, ((n2 + n4) = n3))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n3) + n7) = n4)) → ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + n9)))) → (∃ n10 : Nat, ((n8 + n10) = n9)))))))) → (∃ n7 : Nat, ((n5 + n7) = n6))))))))))))))))))))))))) :=
  FactorSublistKernel.export_correct verified FactorSublistKernel.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end FactorSublistReplay

-- FactorSublistPA's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace FactorSublistReplay
open FactorSublistKernel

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

end FactorSublistReplay
