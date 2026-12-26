-- Self-contained FactorSingleKernel certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace FactorSingleKernel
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

end FactorSingleKernel



namespace FactorSingleKernel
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

end FactorSingleKernel



namespace FactorSingleKernel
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

end FactorSingleKernel



namespace FactorSingleKernel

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

end FactorSingleKernel



namespace FactorSingleKernel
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

end FactorSingleKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace FactorSingleKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``FactorSingleKernel.Term.var
  | "z" => some ``FactorSingleKernel.Term.zero
  | "s" => some ``FactorSingleKernel.Term.succ
  | "+" => some ``FactorSingleKernel.Term.add
  | "*" => some ``FactorSingleKernel.Term.mul
  | "bot" => some ``FactorSingleKernel.Form.bot
  | "=" => some ``FactorSingleKernel.Form.eq
  | "in" => some ``FactorSingleKernel.Form.mem
  | "imp" => some ``FactorSingleKernel.Form.imp
  | "all" => some ``FactorSingleKernel.Form.allN
  | "allS" => some ``FactorSingleKernel.Form.allS
  | "refl" => some ``FactorSingleKernel.Law.refl
  | "inj" => some ``FactorSingleKernel.Law.injective
  | "nz" => some ``FactorSingleKernel.Law.nonzero
  | "add0" => some ``FactorSingleKernel.Law.addZero
  | "addS" => some ``FactorSingleKernel.Law.addSucc
  | "mul0" => some ``FactorSingleKernel.Law.mulZero
  | "mulS" => some ``FactorSingleKernel.Law.mulSucc
  | "?" => some ``FactorSingleKernel.Proof.hole
  | "hyp" => some ``FactorSingleKernel.Proof.hyp
  | "law" => some ``FactorSingleKernel.Proof.law
  | "intro" => some ``FactorSingleKernel.Proof.intro
  | "mp" => some ``FactorSingleKernel.Proof.app
  | "dne" => some ``FactorSingleKernel.Proof.dne
  | "gen" => some ``FactorSingleKernel.Proof.genN
  | "genS" => some ``FactorSingleKernel.Proof.genS
  | "spec" => some ``FactorSingleKernel.Proof.specN
  | "specS" => some ``FactorSingleKernel.Proof.specS
  | "subst" => some ``FactorSingleKernel.Proof.subst
  | "ind" => some ``FactorSingleKernel.Proof.ind
  | "comp" => some ``FactorSingleKernel.Proof.comp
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

end FactorSingleKernel.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace FactorSingleKernel.ReplayBlock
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

end FactorSingleKernel.ReplayBlock


namespace FactorSingleReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : FactorSingleKernel.Form :=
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
= 374 84
imp 626 10
all 627
imp 628 10
= 2 84
imp 515 630
imp 629 631
all 632
imp 633 10
imp 420 634
imp 635 10
imp 636 10
imp 625 637
imp 638 10
imp 639 10
imp 614 640
imp 641 10
imp 642 10
imp 525 643
imp 644 10
imp 645 10
imp 507 646
imp 647 10
imp 648 10
imp 472 649
imp 650 10
imp 651 10
imp 435 652
imp 653 10
imp 654 10
imp 416 655
imp 656 10
imp 657 10
imp 391 658
imp 659 10
imp 660 10
imp 283 661
imp 662 10
imp 663 10
imp 81 664
imp 665 10"
noncomputable def certificate : FactorSingleKernel.Proof :=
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
= 59 845
imp 1952 89
all 1953
imp 1954 89
= 1 845
imp 1204 1956
imp 1955 1957
all 1958
imp 1959 89
imp 1135 1960
imp 1961 89
imp 1962 89
imp 1951 1963
imp 1964 89
imp 1965 89
imp 1945 1966
imp 1967 89
imp 1968 89
imp 1463 1969
imp 1970 89
imp 1971 89
imp 1442 1972
imp 1973 89
imp 1974 89
imp 1200 1975
imp 1976 89
imp 1977 89
imp 1150 1978
imp 1979 89
imp 1980 89
imp 1131 1981
imp 1982 89
imp 1983 89
imp 1110 1984
imp 1985 89
imp 1986 89
imp 1013 1987
imp 1988 89
hyp
mp 746 1990 1990
mp 1013 1990 1990
mp 1110 1990 1990
mp 1131 1990 1990
mp 1150 1990 1990
mp 1200 1990 1990
mp 1442 1990 1990
mp 1463 1990 1990
mp 1945 1990 1990
mp 1951 1990 1990
mp 1962 2000 1990
intro 2001
mp 1965 1999 2002
intro 2003
mp 1968 1998 2004
intro 2005
mp 1971 1997 2006
intro 2007
mp 1974 1996 2008
intro 2009
mp 1977 1995 2010
intro 2011
mp 1980 1994 2012
intro 2013
mp 1983 1993 2014
intro 2015
mp 1986 1992 2016
intro 2017
mp 1989 1991 2018
intro 2019
intro 2020
= 8 51
imp 2022 89
all 2023
imp 2024 89
imp 1955 89
imp 2025 2026
imp 1120 2027
all 2028
+ 1121 1
* 845 845
= 2030 2031
imp 2032 89
all 2033
imp 2034 89
= 2030 1243
imp 2036 89
all 2037
imp 2038 89
imp 219 2026
imp 1120 2040
all 2041
imp 2042 1962
imp 2039 2043
imp 1135 2044
spec 1409 845 1990
spec 2045 51 2046
+ 845 0
= 2048 845
spec 1133 0 1990
= 2048 1
+ 51 51
= 1 2052
= 2052 1
+ 51 0
s 2055
= 2056 208
add0 51
law 2058
refl 2056
law 2060
subst 2057 2055 51 2059 2061
addS 51 0
law 2063
subst 2054 2056 845 2062 2064
refl 2052
law 2066
subst 2053 2052 845 2065 2067
refl 845
law 2069
subst 1956 845 2052 2068 2070
+ 2052 0
add0 2052
law 2073
+ 1 0
= 2048 2075
refl 2048
law 2077
subst 2076 845 2052 2068 2078
subst 2051 2072 2052 2074 2079
subst 2051 2052 845 2071 2080
mp 2049 2050 2081
intro 2082
mp 1135 2047 2083
+ 1121 51
= 2085 2031
spec 2033 51 1990
= 2085 1
+ 51 2052
+ 51 2089
= 1 2031
= 2031 1
* 2052 2052
= 2093 1
+ 2052 2052
+ 2052 1
+ 51 246
= 2096 2097
+ 51 5
+ 2099 1
+ 51 8
= 2100 2101
all 2102
spec 23 51 1990
spec 2103 51 2104
spec 2098 2052 2105
* 51 2052
+ 2107 2107
= 2108 1
+ 2052 2107
= 2110 2096
= 2107 1
+ 1233 1233
= 2113 1
+ 51 1233
= 2115 246
spec 56 51 1990
refl 2115
law 2118
subst 2116 1233 51 2117 2119
+ 1 1233
= 2113 2121
refl 2113
law 2123
subst 2122 1233 51 2117 2124
subst 2114 2115 2052 2120 2125
* 51 246
+ 1233 55
= 2127 2128
* 51 8
* 51 5
+ 2131 55
= 2130 2132
all 2133
spec 74 51 1990
spec 2134 51 2135
spec 2129 51 2136
subst 2112 2113 2052 2126 2137
refl 2110
law 2139
subst 2111 2107 2052 2138 2140
+ 1 2107
= 2108 2142
refl 2108
law 2144
subst 2143 2107 2052 2138 2145
subst 2109 2110 2095 2141 2146
* 2052 1
+ 55 55
= 2148 2149
* 2099 1
+ 55 59
= 2151 2152
all 2153
spec 80 51 1990
spec 2154 51 2155
spec 2150 2052 2156
subst 2094 2108 2095 2147 2157
subst 2094 2095 2090 2106 2158
* 2052 845
= 2160 2148
refl 2160
law 2162
subst 2161 845 2052 2068 2163
* 1 845
= 2031 2165
refl 2031
law 2167
subst 2166 845 2052 2068 2168
subst 2092 2160 2093 2164 2169
subst 2092 2093 2090 2159 2170
subst 2091 2031 2090 2171 2168
+ 2089 51
= 2173 1
+ 2052 51
+ 51 2175
= 2176 246
spec 2098 51 2105
refl 2176
law 2179
subst 2177 2175 2089 2178 2180
+ 2089 1
+ 51 2096
= 2182 2183
spec 2103 2052 2104
spec 2184 51 2185
subst 2174 2176 2090 2181 2186
+ 1 51
= 2085 2188
= 1121 1
s 2052
= 1 2175
= 2175 1
s 2072
= 2194 208
refl 2194
law 2196
subst 2195 2072 2052 2074 2197
addS 2052 0
law 2199
subst 2193 2194 2191 2198 2200
refl 2175
law 2202
subst 2192 2175 2191 2201 2203
= 1121 208
refl 1121
law 2206
subst 2205 845 2052 2068 2207
subst 2190 2191 2175 2204 2208
subst 2190 2175 2089 2178 2209
refl 2085
law 2211
subst 2189 1121 2089 2210 2212
subst 2088 2173 2090 2187 2213
subst 2088 2090 2031 2172 2214
mp 2086 2087 2215
intro 2216
mp 2035 2084 2217
= 846 51
imp 2219 89
all 2220
imp 2221 89
spec 196 51 1990
imp 123 1120
imp 1221 2224
all 2225
spec 140 845 1990
spec 2226 1 2227
spec 2225 51 2228
mp 1120 2229 1990
mp 2025 2230 1990
mp 2222 2223 2231
intro 2232
intro 2233
intro 2234
gen 2235
mp 2029 2218 2236
mp 1962 2021 2237
intro 2238
= 127 208
imp 2240 89
all 2241
spec 213 17 1990
= 0 17
= 0 1
imp 2245 89
imp 259 2246
spec 204 0 1990
spec 2247 17 2248
mp 523 2249 1990
refl 17
law 2251
subst 1501 17 0 1990 2252
mp 2244 2250 2253
intro 2254
mp 1760 2243 2255
* 127 208
= 2257 235
= 127 17
imp 2258 2259
* 142 208
= 2261 236
= 142 5
imp 2262 2263
all 2264
spec 244 17 1990
spec 2265 5 2266
spec 2260 1 2267
= 268 70
* 127 142
= 2270 1
* 5 127
= 751 1
* 1 142
= 1620 2274
spec 66 127 1990
spec 2275 5 2276
subst 2273 163 2272 2277 1990
= 1 751
spec 2275 17 2276
refl 378
law 2281
subst 2279 378 929 2280 2282
subst 2271 378 2272 2278 2283
subst 2269 127 208 1990 2284
mp 237 2268 2285
mp 37 1990 2286
intro 2287
gen 2288
mp 2242 2256 2289
intro 2290
dne 2291
intro 2292
intro 2293
gen 2294
gen 2295
gen 2296
mp 1951 2239 2297
intro 2298
* 183 720
s 2300
= 7 2301
imp 2302 89
all 2303
imp 2304 89
* 1 2301
+ 2306 5
= 896 2307
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
imp 2305 2312
imp 2313 89
= 1620 5
imp 2315 89
all 2316
imp 2317 89
+ 593 1
* 6 549
s 2320
= 2319 2321
imp 2322 89
all 2323
imp 2324 89
* 1 2321
+ 2326 394
= 720 2327
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
imp 2325 2332
imp 2333 89
imp 2334 89
imp 453 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2318 2340
imp 2314 2341
all 2342
imp 393 2343
all 2344
* 591 549
s 2346
= 7 2347
imp 2348 89
all 2349
imp 2350 89
* 1 2347
+ 2352 5
= 720 2353
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
imp 2351 2358
imp 2359 89
* 6 542
s 2361
= 592 2362
imp 2363 89
all 2364
imp 2365 89
* 1 2362
+ 2367 142
= 549 2368
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
imp 2366 2373
imp 2374 89
imp 2375 89
imp 760 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 1154 2381
imp 2360 2382
= 128 127
imp 2384 89
all 2385
imp 2386 89
spec 2344 17 1990
spec 107 17 1990
mp 2387 2388 2389
spec 2383 1 2390
mp 1068 2391 1990
mp 944 2392 1990
intro 2393
s 183
* 2395 720
s 2396
= 7 2397
imp 2398 89
all 2399
imp 2400 89
* 1 2397
+ 2402 5
= 896 2403
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
imp 2401 2408
imp 2409 89
imp 317 2335
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2318 2415
imp 2410 2416
all 2417
imp 786 2418
imp 2344 2419
all 2420
= 2 127
imp 2422 89
all 2423
imp 2424 89
* 51 549
s 2426
= 7 2427
imp 2428 89
all 2429
imp 2430 89
* 1 2427
+ 2432 5
= 720 2433
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
imp 2431 2438
imp 2439 89
= 7 0
imp 2441 89
all 2442
imp 2443 89
imp 2444 2376
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 1154 2449
imp 2440 2450
all 2451
imp 2425 2452
ind 2344
= 268 51
imp 2455 89
all 2456
imp 2457 89
spec 1475 17 1990
mp 1867 2459 1990
= 846 2427
imp 2461 89
all 2462
imp 2463 89
+ 2432 51
= 720 2465
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
imp 2464 2470
imp 2471 89
* 51 720
s 2473
= 184 2474
imp 2475 89
all 2476
imp 2477 89
* 1 2474
+ 2479 17
= 896 2480
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
imp 2478 2485
imp 2486 89
= 7 2474
imp 2488 89
all 2489
imp 2490 89
+ 2479 5
= 896 2492
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
imp 2491 2497
imp 2498 89
imp 2499 119
imp 2487 2500
* 51 896
s 2502
= 184 2503
imp 2504 89
all 2505
imp 2506 89
* 1 2503
+ 2508 17
= 903 2509
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
imp 2507 2514
imp 2515 89
= 7 2503
imp 2517 89
all 2518
imp 2519 89
+ 2508 5
= 903 2521
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
imp 2520 2526
imp 2527 89
imp 2528 119
imp 2516 2529
all 2530
* 313 903
s 2532
= 184 2533
imp 2534 89
all 2535
imp 2536 89
* 1 2533
+ 2538 17
= 949 2539
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
imp 2537 2544
imp 2545 89
= 7 2533
imp 2547 89
all 2548
imp 2549 89
+ 2538 5
= 949 2551
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 2550 2556
imp 2557 89
imp 2558 119
imp 2546 2559
all 2560
all 2561
= 956 492
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
imp 490 2567
imp 2568 89
= 956 647
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
imp 646 2574
imp 2575 89
imp 2576 119
imp 2569 2577
all 2578
all 2579
all 2580
spec 660 549 1990
spec 2581 542 2582
spec 2562 0 2583
spec 2531 1 2584
spec 2501 51 2585
mp 2440 2586 1990
mp 2472 2587 1990
subst 2318 1 51 2588 1990
mp 2458 2460 2589
intro 2590
dne 2591
intro 2592
intro 2593
gen 2594
intro 2595
mp 2453 2454 2596
= 7 898
imp 2598 89
all 2599
imp 2600 89
+ 904 5
= 903 2602
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
imp 2601 2607
imp 2608 89
imp 2609 89
all 2610
* 183 903
s 2612
= 7 2613
imp 2614 89
all 2615
imp 2616 89
* 1 2613
+ 2618 5
= 949 2619
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
imp 2617 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
= 956 348
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
imp 337 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
all 2639
spec 365 720 1990
spec 2640 549 2641
spec 2629 5 2642
= 7 591
imp 2644 89
all 2645
imp 2646 89
s 542
+ 2648 1
* 6 720
s 2650
= 2649 2651
imp 2652 89
all 2653
imp 2654 89
* 1 2651
+ 2656 542
= 896 2657
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
imp 2655 2662
imp 2663 89
imp 2664 89
imp 2647 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
* 591 720
s 2671
= 7 2672
imp 2673 89
all 2674
imp 2675 89
* 1 2672
+ 2677 5
= 896 2678
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
imp 2676 2683
imp 2684 89
imp 2685 89
all 2686
* 183 896
s 2688
= 7 2689
imp 2690 89
all 2691
imp 2692 89
* 1 2689
+ 2694 5
= 903 2695
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
imp 2693 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
= 949 348
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 337 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
all 2715
spec 365 549 1990
spec 2716 542 2717
spec 2705 17 2718
= 7 593
imp 2720 89
all 2721
imp 2722 89
s 549
+ 2724 1
* 6 896
s 2726
= 2725 2727
imp 2728 89
all 2729
imp 2730 89
* 1 2727
+ 2732 549
= 903 2733
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
imp 2731 2738
imp 2739 89
imp 2740 89
imp 2723 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
* 542 1
= 2747 5
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
imp 760 2741
imp 2753 89
imp 2754 89
all 2755
= 2747 17
imp 2757 89
all 2758
imp 2759 89
* 591 903
s 2761
= 184 2762
imp 2763 89
all 2764
imp 2765 89
* 1 2762
+ 2767 17
= 949 2768
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
imp 2766 2773
imp 2774 89
* 593 949
s 2776
= 7 2777
imp 2778 89
all 2779
imp 2780 89
* 1 2777
+ 2782 5
= 956 2783
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 2781 2788
imp 2789 89
* 549 1
= 2791 5
imp 2792 89
all 2793
imp 2794 89
= 7 542
imp 2796 89
all 2797
imp 2798 89
s 720
+ 2800 1
* 6 903
s 2802
= 2801 2803
imp 2804 89
all 2805
imp 2806 89
* 1 2803
+ 2808 720
= 949 2809
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
imp 2807 2814
imp 2815 89
imp 2816 89
imp 2799 2817
imp 2818 89
imp 2819 89
all 2820
imp 2821 89
imp 2795 2822
imp 2790 2823
= 143 549
imp 2825 89
all 2826
imp 2827 89
= 592 549
imp 2829 89
all 2830
imp 2831 89
= 143 591
imp 2833 89
all 2834
imp 2835 89
+ 394 1
= 2837 593
imp 2838 89
all 2839
imp 2840 89
= 2319 5
imp 2842 89
all 2843
imp 2844 89
= 2837 5
imp 2846 89
all 2847
imp 2848 89
imp 2845 2849
imp 2841 2850
+ 542 1
= 2852 17
imp 2853 89
all 2854
imp 2855 89
= 2852 5
imp 2857 89
all 2858
imp 2859 89
imp 123 2860
imp 2856 2861
all 2862
spec 140 127 1990
spec 2863 313 2864
spec 2851 542 2865
spec 117 127 1990
mp 2836 2866 2867
mp 2832 2868 1990
mp 2828 1990 2869
spec 2824 5 2870
mp 2775 2871 1990
= 2747 1069
imp 2873 89
all 2874
imp 2875 89
imp 2752 2760
imp 2876 2877
imp 2877 2876
imp 2879 89
imp 2878 2880
= 846 542
imp 2882 89
all 2883
imp 2884 89
= 59 549
imp 2886 89
all 2887
imp 2888 89
= 1 542
imp 1204 2890
imp 2889 2891
all 2892
imp 2893 89
imp 2885 2894
imp 2895 89
= 846 549
imp 2897 89
all 2898
imp 2899 89
= 59 720
imp 2901 89
all 2902
imp 2903 89
= 1 549
imp 1204 2905
imp 2904 2906
all 2907
imp 2908 89
imp 2900 2909
imp 2910 89
= 2791 69
imp 2912 89
all 2913
imp 2914 89
= 2791 17
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
imp 2920 2795
imp 2915 2921
imp 2921 2915
imp 2923 89
imp 2922 2924
imp 2925 89
imp 2911 2926
= 846 720
imp 2928 89
all 2929
imp 2930 89
= 59 896
imp 2932 89
all 2933
imp 2934 89
= 1 720
imp 1204 2936
imp 2935 2937
all 2938
imp 2939 89
imp 2931 2940
imp 2941 89
* 720 1
= 2943 69
imp 2944 89
all 2945
imp 2946 89
= 2943 17
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
= 2943 5
imp 2953 89
all 2954
imp 2955 89
imp 2952 2956
imp 2947 2957
imp 2957 2947
imp 2959 89
imp 2958 2960
imp 2961 89
imp 2942 2962
all 2963
spec 1877 394 1990
spec 2964 1 2965
spec 2927 5 2966
mp 2896 2967 1990
mp 2878 1990 1990
intro 2969
intro 2970
mp 2881 2968 2971
intro 2972
dne 2973
= 1 1069
s 591
* 2976 903
s 2977
= 695 2978
imp 2979 89
all 2980
imp 2981 89
* 1 2978
+ 2983 127
= 949 2984
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
imp 2982 2989
imp 2990 89
= 1071 2978
imp 2992 89
all 2993
imp 2994 89
+ 2983 1069
= 949 2996
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
imp 2995 3001
imp 3002 89
s 929
+ 3004 1
= 3005 951
imp 3006 89
all 3007
imp 3008 89
+ 957 929
= 956 3010
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
imp 3009 3015
imp 3016 89
= 7 951
imp 3018 89
all 3019
imp 3020 89
+ 957 5
= 956 3022
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
imp 3021 3027
imp 3028 89
= 1069 1
imp 3029 3030
imp 3017 3031
s 2648
* 3033 956
s 3034
= 184 3035
imp 3036 89
all 3037
imp 3038 89
v n13
* 1 3035
+ 3041 17
= 3040 3042
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
imp 3039 3047
imp 3048 89
= 7 3035
imp 3050 89
all 3051
imp 3052 89
+ 3041 5
= 3040 3054
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
imp 3053 3059
imp 3060 89
imp 3061 119
imp 3049 3062
all 3063
* 313 3040
s 3065
= 184 3066
imp 3067 89
all 3068
imp 3069 89
v n14
* 1 3066
+ 3072 17
= 3071 3073
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
imp 3070 3078
imp 3079 89
= 7 3066
imp 3081 89
all 3082
imp 3083 89
+ 3072 5
= 3071 3085
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
imp 3084 3090
imp 3091 89
imp 3092 119
imp 3080 3093
all 3094
all 3095
v n15
= 3097 492
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
imp 490 3102
imp 3103 89
= 3097 647
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
imp 646 3109
imp 3110 89
imp 3111 119
imp 3104 3112
all 3113
all 3114
all 3115
spec 660 903 1990
spec 3116 896 3117
spec 3096 313 3118
spec 3064 64 3119
spec 3032 17 3120
= 2319 720
imp 3122 89
all 3123
imp 3124 89
= 695 2777
imp 3126 89
all 3127
imp 3128 89
+ 2782 127
= 956 3130
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
imp 3129 3135
imp 3136 89
* 593 896
s 3138
= 7 3139
imp 3140 89
all 3141
imp 3142 89
* 1 3139
+ 3144 5
= 903 3145
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
imp 3143 3150
imp 3151 89
s 2272
+ 3153 1
= 3154 951
imp 3155 89
all 3156
imp 3157 89
+ 957 2272
= 956 3159
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
imp 3158 3164
imp 3165 89
imp 3152 3166
imp 3137 3167
imp 3125 3168
= 2649 896
imp 3170 89
all 3171
imp 3172 89
* 2648 956
s 3174
= 184 3175
imp 3176 89
all 3177
imp 3178 89
* 1 3175
+ 3180 17
= 3040 3181
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
imp 3179 3186
imp 3187 89
* 2648 903
s 3189
= 7 3190
imp 3191 89
all 3192
imp 3193 89
* 1 3190
+ 3195 5
= 949 3196
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
imp 3194 3201
imp 3202 89
= 1071 3035
imp 3204 89
all 3205
imp 3206 89
+ 3041 1069
= 3040 3208
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
imp 3207 3213
imp 3214 89
imp 3203 3215
imp 3188 3216
imp 3173 3217
all 3218
= 695 903
imp 3220 89
all 3221
imp 3222 89
* 313 949
s 3224
= 7 3225
imp 3226 89
all 3227
imp 3228 89
* 1 3225
+ 3230 5
= 956 3231
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
imp 3229 3236
imp 3237 89
* 1072 3040
s 3239
= 1071 3240
imp 3241 89
all 3242
imp 3243 89
* 1 3240
+ 3245 1069
= 3071 3246
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
imp 3244 3251
imp 3252 89
imp 3238 3253
imp 3080 3254
imp 3223 3255
all 3256
all 3257
spec 3258 127 1990
spec 3219 5 3259
spec 3169 1 3260
mp 2832 3261 1990
mp 2775 3262 1990
mp 2685 3263 1990
mp 3003 3121 3264
mp 2991 3265 1990
refl 64
law 3267
subst 2975 64 17 3266 3268
subst 2795 17 64 3269 1990
mp 2876 2974 3270
mp 2752 3271 1990
mp 2760 2872 3272
= 7 2648
imp 3274 89
all 3275
imp 3276 89
imp 3277 2817
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
spec 3280 1 1990
imp 2860 201
imp 713 3284
= 695 17
imp 3286 89
all 3287
imp 3288 89
= 695 5
imp 3290 89
all 3291
imp 3292 89
imp 123 3293
imp 3289 3294
all 3295
spec 140 208 1990
spec 3296 142 3297
spec 3285 591 3298
mp 760 3299 1990
spec 117 142 1990
mp 2841 3300 3301
mp 2723 1990 3302
mp 2740 3303 1990
intro 3304
mp 2743 3283 3305
intro 3306
intro 3307
mp 2740 1990 1990
intro 3309
intro 3310
mp 2753 1990 3311
intro 3312
dne 3313
mp 2740 3308 3314
intro 3315
mp 760 1990 1990
intro 3317
intro 3318
mp 2753 1990 3319
intro 3320
dne 3321
mp 760 3316 3322
intro 3323
mp 2754 3324 1990
mp 3282 1990 3325
intro 3326
gen 3327
mp 2756 3273 3328
intro 3329
dne 3330
mp 2746 1990 3331
intro 3332
= 592 591
imp 3334 89
all 3335
imp 3336 89
= 2649 2672
imp 3338 89
all 3339
imp 3340 89
+ 2677 542
= 896 3342
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 3341 3347
imp 3348 89
imp 3349 89
imp 3337 3350
imp 3351 89
spec 2744 127 1990
spec 107 313 1990
mp 3337 1990 3354
= 394 1
imp 2751 3356
imp 3356 2751
imp 3358 89
imp 3357 3359
= 542 1
imp 2795 3361
imp 3361 2795
imp 3363 89
imp 3362 3364
imp 3365 89
imp 1211 3366
imp 2911 3367
spec 1885 394 1990
spec 3368 1 3369
mp 2896 3370 1990
imp 3152 1211
imp 3125 3372
= 184 896
imp 3374 89
all 3375
imp 3376 89
imp 2626 1211
imp 3377 3378
all 3379
spec 3380 127 1990
spec 3373 1 3381
mp 2832 3382 1990
mp 2685 3383 1990
mp 1211 3371 3384
mp 3357 1990 1990
intro 3386
intro 3387
mp 3360 3385 3388
intro 3389
dne 3390
mp 2751 3391 1990
refl 394
law 3393
subst 2890 394 1 3392 3394
subst 3152 1 394 3395 1990
mp 3349 3355 3396
intro 3397
mp 3352 3353 3398
intro 3399
mp 2746 1990 3400
intro 3401
mp 2752 3333 3402
intro 3403
dne 3404
mp 2746 1990 3405
intro 3406
gen 3407
mp 2687 2719 3408
intro 3409
dne 3410
mp 2670 1990 3411
intro 3412
gen 3413
mp 2611 2643 3414
intro 3415
dne 3416
intro 3417
intro 3418
gen 3419
intro 3420
intro 3421
gen 3422
mp 2421 2597 3423
mp 2345 2394 3424
intro 3425
intro 3426
intro 3427
intro 3428
intro 3429
intro 3430
gen 3431
gen 3432
gen 3433
gen 3434
gen 3435
gen 3436
gen 3437
mp 1945 2299 3438
intro 3439
mp 1208 1990 1990
intro 3441
intro 3442
mp 1210 1990 3443
intro 3444
dne 3445
spec 1207 5 3446
mp 944 3447 1990
= 51 5
= 51 1
imp 3450 89
imp 1120 3451
spec 204 51 1990
spec 3452 5 3453
mp 1221 1990 1990
intro 3455
intro 3456
mp 1404 1990 3457
intro 3458
dne 3459
mp 1221 3454 3460
refl 5
law 3462
subst 1399 5 51 1990 3463
mp 3449 3461 3464
intro 3465
mp 1202 3448 3466
intro 3467
mp 1879 1990 3468
spec 92 5 1990
subst 1154 5 1 1990 3470
intro 3471
mp 1808 3469 3472
intro 3473
intro 3474
intro 3475
gen 3476
gen 3477
mp 1886 3440 3478
intro 3479
imp 276 1154
imp 1154 276
imp 3482 89
imp 3481 3483
imp 527 1830
all 3485
imp 398 1203
imp 298 3487
all 3488
= 59 161
imp 3490 89
all 3491
imp 3492 89
imp 3493 298
imp 298 3493
imp 3495 89
imp 3494 3496
imp 3497 89
imp 3489 3498
all 3499
spec 1856 5 1990
spec 3500 1 3501
spec 1854 17 3502
= 1 142
imp 1204 3504
imp 398 3505
= 846 142
imp 3507 89
all 3508
imp 3509 89
all 3506
imp 3511 89
imp 3510 3512
mp 3511 1990 1990
intro 3514
intro 3515
mp 3513 1990 3516
intro 3517
dne 3518
spec 3506 1 3519
mp 527 3520 1990
mp 1204 3521 1990
subst 527 1 127 3522 1990
mp 1645 1990 3523
intro 3524
dne 3525
intro 3526
intro 3527
gen 3528
mp 3486 3503 3529
mp 3481 1990 1990
intro 3531
intro 3532
mp 3484 3530 3533
intro 3534
dne 3535
mp 276 3536 1990
intro 3537
intro 3538
mp 1870 1990 3539
= 1 69
* 1 17
= 70 3542
spec 66 5 1990
spec 3543 1 3544
refl 59
law 3546
subst 3541 59 64 3545 3547
= 1620 17
imp 3549 89
all 3550
imp 3551 89
= 1620 69
imp 3553 89
all 3554
imp 3555 89
imp 3552 3556
= 1588 17
imp 3558 89
all 3559
imp 3560 89
= 1588 69
imp 3562 89
all 3563
imp 3564 89
imp 3561 3565
all 3566
spec 279 17 1990
spec 3567 1 3568
spec 3557 5 3569
mp 1868 1990 1990
mp 1154 3570 3571
subst 2318 64 59 3548 3572
mp 276 1990 3573
intro 3574
= 1620 163
imp 3576 89
all 3577
imp 3578 89
imp 1645 3579
spec 3567 5 3568
spec 3580 1 3581
mp 272 3582 1990
mp 276 1990 3583
intro 3584
mp 1868 3575 3585
intro 3586
dne 3587
intro 3588
mp 1871 3540 3589
intro 3590
intro 3591
gen 3592
gen 3593
gen 3594
mp 1878 3480 3595
intro 3596
imp 1799 298
imp 298 1799
imp 3599 89
imp 3598 3600
= 59 2270
imp 3602 89
all 3603
imp 3604 89
imp 3605 446
imp 446 3605
imp 3607 89
imp 3606 3608
imp 3609 89
imp 3489 3610
imp 3493 527
imp 527 3493
imp 3613 89
imp 3612 3614
imp 3615 89
imp 1832 3616
all 3617
spec 1844 5 1990
spec 3618 17 3619
spec 3611 1 3620
mp 1848 3621 1990
mp 3598 1990 1990
intro 3623
intro 3624
mp 3601 3622 3625
intro 3626
dne 3627
* 1 127
= 268 3629
spec 66 17 1990
spec 3630 5 3631
subst 944 69 1069 3632 1990
mp 1799 3628 3633
intro 3634
mp 1849 1990 3635
= 1 378
refl 69
law 3638
subst 3637 69 1069 3632 3639
= 70 127
imp 3641 89
all 3642
imp 3643 89
= 70 163
imp 3645 89
all 3646
imp 3647 89
imp 3644 3648
spec 279 1 1990
spec 278 5 3650
spec 3649 17 3651
mp 298 3652 1990
subst 944 1069 69 3640 3653
intro 3654
mp 1850 3636 3655
intro 3656
intro 3657
gen 3658
gen 3659
gen 3660
mp 1857 3597 3661
intro 3662
* 17 51
spec 53 17 1990
= 59 163
imp 3666 89
all 3667
imp 3668 89
imp 446 1471
imp 298 3670
all 3671
imp 3672 89
imp 1817 3673
imp 3674 89
imp 3675 89
imp 97 3676
imp 3677 89
= 55 127
imp 3679 89
all 3680
imp 3681 89
imp 527 1471
imp 446 3683
all 3684
imp 3685 89
imp 3682 3686
imp 3687 89
imp 3688 89
imp 1817 3689
imp 3690 89
= 59 751
imp 3692 89
all 3693
imp 3694 89
* 142 51
= 59 3696
imp 3697 89
all 3698
imp 3699 89
imp 3695 3700
imp 3493 3701
imp 3691 3702
= 55 142
imp 3704 89
all 3705
imp 3706 89
imp 398 1471
imp 527 3708
all 3709
imp 3710 89
imp 3707 3711
imp 3712 89
imp 3713 89
imp 3682 3714
imp 3715 89
= 59 3664
imp 3717 89
all 3718
imp 3719 89
imp 1795 3720
imp 1799 3721
imp 3716 3722
all 3723
imp 1777 527
imp 398 3725
all 3726
imp 3727 89
imp 1769 3728
imp 3729 89
imp 3730 89
imp 1773 3731
imp 3732 89
imp 1791 1799
imp 1795 3734
imp 3733 3735
all 3736
all 3737
spec 1806 1 1990
spec 1805 5 3739
spec 3738 51 3740
spec 3724 17 3741
spec 3703 1 3742
spec 1828 1 1990
spec 1827 5 3744
mp 1832 3745 1990
mp 3678 3743 3746
= 3542 70
spec 3667 17 1990
= 1 163
spec 3630 1 3631
refl 70
law 3752
subst 3750 70 3542 3751 3753
mp 3748 3749 3754
intro 3755
mp 3669 3747 3756
mp 1836 3757 1990
subst 944 3664 17 3665 3758
intro 3759
mp 1837 1990 3760
= 70 142
imp 3762 89
all 3763
imp 3764 89
= 70 761
imp 3766 89
all 3767
imp 3768 89
imp 3765 3769
spec 278 17 3650
spec 3770 5 3771
mp 446 3772 1990
intro 3773
mp 1838 3761 3774
intro 3775
intro 3776
gen 3777
gen 3778
gen 3779
mp 1845 3663 3780
intro 3781
spec 97 5 1990
mp 1817 1990 3783
spec 97 1 1990
mp 97 1990 3785
spec 1809 1 1990
spec 1808 51 3787
spec 3485 1 1990
mp 446 3789 1990
mp 298 3790 1990
mp 1203 3788 3791
intro 3792
intro 3793
gen 3794
mp 1820 3786 3795
intro 3796
mp 1823 3784 3797
intro 3798
intro 3799
gen 3800
gen 3801
mp 1829 3782 3802
intro 3803
gen 3472
gen 3805
mp 1810 3804 3806
intro 3807
* 127 542
= 59 3809
imp 3810 89
all 3811
imp 3812 89
* 127 394
= 59 3814
imp 3815 89
all 3816
imp 3817 89
* 142 549
= 59 3819
imp 3820 89
all 3821
imp 3822 89
* 142 542
= 59 3824
imp 3825 89
all 3826
imp 3827 89
imp 3828 298
imp 3823 3829
all 3830
imp 3831 89
imp 3818 3832
imp 3833 89
imp 3834 89
imp 3813 3835
imp 3836 89
imp 3837 89
all 3838
* 394 720
= 59 3840
imp 3841 89
all 3842
imp 3843 89
imp 3844 1538
all 3845
imp 3846 89
imp 298 3847
imp 3848 89
imp 3849 89
imp 3823 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
* 5 142
spec 1749 3856 1990
spec 3855 2272 3857
= 70 2270
imp 3859 89
all 3860
imp 3861 89
= 268 3814
imp 3863 89
all 3864
imp 3865 89
= 268 3809
imp 3867 89
all 3868
imp 3869 89
mp 3834 1990 1990
intro 3871
intro 3872
mp 3836 1990 3873
intro 3874
dne 3875
mp 3831 1990 1990
intro 3877
intro 3878
mp 3833 3876 3879
intro 3880
dne 3881
spec 3830 17 3882
= 1787 1787
spec 3868 394 1990
refl 1787
law 3886
mp 3884 3885 3887
intro 3888
mp 3870 3883 3889
= 945 945
spec 3864 142 1990
refl 945
law 3893
mp 3891 3892 3894
intro 3895
mp 3866 3890 3896
* 142 394
= 268 3898
imp 3899 89
all 3900
imp 3901 89
= 70 3898
imp 3903 89
all 3904
imp 3905 89
imp 1154 2318
imp 1645 3907
= 1588 5
imp 3909 89
all 3910
imp 3911 89
imp 944 3912
imp 3561 3913
all 3914
spec 1158 17 1990
spec 3915 5 3916
spec 3908 2270 3917
= 268 3824
imp 3919 89
all 3920
imp 3921 89
= 268 3819
imp 3923 89
all 3924
imp 3925 89
* 394 549
= 59 3927
imp 3928 89
all 3929
imp 3930 89
imp 3931 446
imp 3844 3932
= 70 3824
imp 3934 89
all 3935
imp 3936 89
all 3933
imp 3938 89
imp 3937 3939
= 70 3819
imp 3941 89
all 3942
imp 3943 89
imp 3940 89
imp 3945 89
imp 3944 3946
mp 3945 1990 1990
intro 3948
intro 3949
mp 3947 1990 3950
intro 3951
dne 3952
mp 3938 1990 1990
intro 3954
intro 3955
mp 3940 3953 3956
intro 3957
dne 3958
spec 3933 17 3959
mp 3926 3960 1990
mp 3922 3961 1990
mp 272 3918 3962
* 394 542
= 59 3964
imp 3965 89
all 3966
imp 3967 89
* 394 17
* 3969 1
= 3970 1586
imp 3971 89
all 3972
imp 3973 89
imp 944 3974
* 542 17
* 3976 1
* 542 5
= 3977 3978
imp 3979 89
all 3980
imp 3981 89
imp 944 3982
all 3983
spec 1758 127 1990
spec 3984 1 3985
spec 3975 142 3986
imp 2889 1777
imp 2904 3988
= 1588 542
imp 3990 89
all 3991
imp 3992 89
all 3989
imp 3994 89
imp 3993 3995
= 1588 549
imp 3997 89
all 3998
imp 3999 89
imp 3996 89
imp 4001 89
imp 4000 4002
mp 4001 1990 1990
intro 4004
intro 4005
mp 4003 1990 4006
intro 4007
dne 4008
mp 3994 1990 1990
intro 4010
intro 4011
mp 3996 4009 4012
intro 4013
dne 4014
spec 3989 1 4015
* 761 1
= 4017 3819
imp 4018 89
all 4019
imp 4020 89
imp 1713 89
= 142 0
imp 4023 89
imp 3974 944
imp 4024 4025
= 394 0
imp 4027 89
imp 3982 944
imp 4028 4029
all 4030
spec 1764 127 1990
spec 4031 1 4032
spec 4026 542 4033
mp 4022 4034 1990
= 1 761
refl 268
law 4037
subst 4036 268 5 1990 4038
mp 3944 1990 1990
intro 4040
intro 4041
mp 3947 1990 4042
intro 4043
dne 4044
subst 3844 5 268 4039 4045
mp 4021 4035 4046
mp 2889 4016 4047
= 4017 3824
imp 4049 89
all 4050
imp 4051 89
spec 4026 394 4033
mp 4022 4053 1990
mp 3937 1990 1990
intro 4055
intro 4056
mp 3940 3953 4057
intro 4058
dne 4059
subst 3931 5 268 4039 4060
mp 4052 4054 4061
mp 1777 4048 4062
mp 398 3987 4063
subst 3968 268 5 1990 4064
mp 3906 3963 4065
mp 3902 1990 4066
intro 4067
gen 4068
mp 1153 3897 4069
intro 4070
dne 4071
mp 3862 1990 4072
intro 4073
gen 4074
mp 3839 3858 4075
intro 4076
dne 4077
mp 1799 1990 4078
intro 4079
= 1 929
= 3629 0
subst 1399 5 0 1990 3463
spec 49 17 1990
subst 4082 0 5 4083 4084
refl 1069
law 4086
subst 4081 1069 0 4085 4087
spec 102 1 1990
subst 944 0 1069 4088 4089
mp 1799 1990 4090
intro 4091
mp 1340 4080 4092
intro 4093
dne 4094
intro 4095
intro 4096
intro 4097
gen 4098
gen 4099
gen 4100
gen 4101
gen 4102
mp 1807 3808 4103
intro 4104
spec 270 1 1990
= 142 208
imp 4107 89
all 4108
spec 213 127 1990
mp 4022 4110 1990
= 163 17
* 163 208
= 4113 235
* 161 208
= 4115 2257
= 161 127
imp 4116 4117
* 394 127
* 4119 208
= 4120 236
= 4119 5
imp 4121 4122
all 4123
spec 244 163 1990
spec 4124 17 4125
spec 4118 1 4126
* 161 1
= 4128 268
* 161 394
= 4130 1
* 751 5
* 394 142
* 4133 17
= 4134 1
* 1 394
= 1588 4136
spec 66 142 1990
spec 4137 17 4138
subst 4135 161 945 4139 1990
* 5 2270
= 1 4134
* 2270 5
* 3898 17
= 4144 1
* 127 3856
* 142 1787
= 4147 1
* 2272 142
* 945 1
* 17 1620
= 4150 4151
* 163 1
* 127 59
= 4153 4154
all 4155
spec 86 5 1990
spec 4156 127 4157
spec 4152 142 4158
* 163 142
= 4130 4136
refl 4160
law 4162
subst 4161 163 2272 2277 4163
= 1 4130
* 142 70
= 4128 4166
* 1586 1
* 394 59
= 4168 4169
all 4170
spec 86 127 1990
spec 4171 5 4172
spec 4167 142 4173
subst 4165 4160 4146 4174 4163
subst 4148 4160 4149 4164 4175
subst 4148 4149 4141 4159 4176
* 127 761
* 142 3969
= 4179 1620
spec 4137 5 4138
refl 4178
law 4182
subst 4180 761 3856 4181 4183
* 3898 1
* 142 1588
= 4185 4186
spec 4171 142 4172
spec 4187 5 4188
subst 4145 4178 4146 4184 4189
subst 4145 4146 4141 4177 4190
= 4134 3542
spec 4137 127 4138
refl 4132
law 4194
subst 4192 751 2270 4193 4195
subst 4135 4143 4141 4191 4196
subst 4142 4132 4141 4197 4195
subst 4131 4149 4141 4159 4164
subst 4131 4141 4132 4198 4199
subst 4131 4132 945 4140 4200
subst 4129 142 208 1990 4201
mp 4114 4127 4202
mp 4112 1990 4203
intro 4204
gen 4205
mp 4109 4111 4206
intro 4207
dne 4208
mp 839 4106 4209
intro 4210
mp 272 1990 4211
intro 4212
gen 4213
mp 1754 1990 4214
intro 4215
dne 4216
intro 4217
intro 4218
gen 4219
gen 4220
gen 4221
mp 1765 4105 4222
intro 4223
* 751 1
= 4225 161
imp 4226 89
all 4227
imp 4228 89
spec 4227 1 1990
= 4132 1
* 127 70
* 142 163
= 4233 1620
refl 4232
law 4235
subst 4234 70 5 1990 4236
* 1 929
= 1 4233
= 4233 1
* 127 3542
* 142 2272
= 4242 1
* 1 378
* 5 751
= 4245 59
refl 4244
law 4247
subst 4246 378 929 2280 4248
* 3629 17
* 3856 1
* 5 1620
= 4251 4252
spec 86 1 1990
spec 85 127 4254
spec 4253 17 4255
* 268 17
* 761 127
= 4258 3629
spec 2275 1 2276
refl 4257
law 4261
subst 4259 268 3629 4260 4262
= 1 4258
* 142 59
= 4017 4265
spec 4171 1 4172
spec 4266 17 4267
subst 4264 4257 4241 4268 4262
subst 4243 4257 4250 4263 4269
subst 4243 4250 4244 4256 4270
subst 4243 4244 4238 4249 4271
subst 4234 70 3542 3751 4236
subst 4240 4241 4238 4272 4273
subst 4239 4232 4238 4274 4236
* 929 1
= 4143 1
* 17 3629
= 4146 1
* 3542 127
* 2272 1
* 5 268
= 4281 4282
spec 85 17 4254
spec 4283 127 4284
* 70 127
= 4160 2274
refl 4286
law 4288
subst 4287 70 3542 3751 4289
= 1 4160
all 4266
spec 86 17 1990
spec 4292 1 4293
spec 4155 127 4294
subst 4291 4286 4278 4295 4289
subst 4279 4286 4280 4290 4296
subst 4279 4280 4238 4285 4297
* 17 268
= 4178 268
refl 4299
law 4301
subst 4300 268 3629 4260 4302
* 2270 1
* 127 1620
= 4304 4305
spec 4292 127 4293
spec 4306 1 4307
subst 4277 4299 4278 4303 4308
subst 4277 4278 4238 4298 4309
= 4132 64
refl 1751
law 4312
subst 4311 378 929 2280 4313
subst 4231 4276 4238 4310 4314
subst 4231 4238 4232 4275 4315
subst 4231 4232 163 4237 4316
mp 1752 4230 4317
intro 4318
mp 4229 1990 4319
intro 4320
gen 4321
mp 943 1990 4322
intro 4323
dne 4324
intro 4325
gen 4326
gen 4327
gen 4328
mp 1759 4224 4329
intro 4330
= 25 17
imp 4332 89
all 4333
imp 4334 89
imp 398 1538
all 4336
imp 4337 89
imp 298 4338
imp 4339 89
imp 4340 89
imp 527 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 2387 4346
= 25 142
imp 4348 89
all 4349
imp 4350 89
imp 4351 1744
all 4352
spec 1747 5 1990
spec 4353 5 4354
spec 4347 1 4355
spec 107 5 1990
mp 4335 4356 4357
gen 4358
gen 4359
mp 1750 4331 4360
intro 4361
= 25 313
imp 4363 89
all 4364
imp 4365 89
imp 4366 1744
all 4367
all 4368
imp 1747 4369
all 4370
= 25 0
imp 4372 89
all 4373
imp 4374 89
imp 4375 1744
all 4376
all 4377
ind 1747
imp 446 1482
all 4380
imp 4381 89
imp 92 4382
imp 4383 89
imp 4384 89
imp 298 4385
imp 4386 89
spec 1742 1 1990
imp 446 446
imp 298 4389
all 4390
imp 4391 89
imp 1427 4392
imp 4393 89
imp 4394 89
imp 944 4395
imp 4396 89
spec 1480 5 1990
mp 4375 4398 1990
subst 1399 5 0 4399 3463
spec 1490 1 1990
subst 4397 0 5 4400 4401
mp 4387 4388 4402
intro 4403
intro 4404
gen 4405
gen 4406
mp 4378 4379 4407
imp 780 1205
= 1503 17
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
imp 453 4414
imp 4415 89
imp 523 4416
imp 4417 89
imp 4409 4418
imp 4419 89
imp 4420 89
all 4421
spec 1536 1 1990
spec 1535 5 4423
imp 1735 89
all 4425
imp 4426 89
imp 1671 89
all 4428
= 25 394
imp 4430 89
all 4431
imp 4432 89
imp 4433 1744
= 25 542
imp 4435 89
all 4436
imp 4437 89
imp 4438 1744
all 4439
spec 4440 1 1990
spec 4434 17 4441
spec 282 1 1990
spec 281 127 4443
= 128 591
imp 4445 89
all 4446
imp 4447 89
imp 665 201
imp 1097 4449
spec 3296 17 3297
spec 4450 313 4451
mp 4417 1990 1990
intro 4453
intro 4454
mp 4419 1990 4455
intro 4456
dne 4457
imp 2244 89
imp 2246 259
imp 112 4460
spec 225 0 1990
spec 4461 17 4462
spec 112 17 1990
mp 2425 4463 4464
refl 0
law 4466
subst 206 0 17 1990 4467
mp 780 1990 4468
intro 4469
mp 4459 4465 4470
mp 523 4458 4471
mp 453 1990 1990
intro 4473
intro 4474
mp 4415 4472 4475
intro 4476
dne 4477
mp 453 4452 4478
mp 4448 4479 1990
mp 2647 4444 4480
mp 393 4442 4481
imp 1777 1655
all 4483
imp 4484 89
imp 527 4485
imp 4486 89
imp 4487 89
imp 398 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
spec 4491 1 1990
= 17 127
imp 4023 4495
= 246 394
imp 4497 89
all 4498
imp 4499 89
+ 1588 127
= 4501 142
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
imp 750 4506
imp 4507 89
imp 4500 4508
imp 4509 89
imp 4496 4510
imp 4511 89
imp 1777 298
imp 527 4513
all 4514
imp 4515 89
imp 398 4516
imp 4517 89
imp 4518 89
imp 446 4519
imp 4520 89
imp 4521 4490
imp 4512 4522
= 5 142
imp 4027 4524
= 246 542
imp 4526 89
all 4527
imp 4528 89
+ 2747 17
= 4530 394
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
imp 713 4535
imp 4536 89
imp 4529 4537
imp 4538 89
imp 4525 4539
imp 4540 89
imp 2889 298
imp 446 4542
all 4543
imp 4544 89
imp 1777 4545
imp 4546 89
imp 4547 89
imp 298 4548
imp 4549 89
imp 2889 4513
all 4551
imp 4552 89
imp 398 4553
imp 4554 89
imp 4555 89
imp 1777 4556
imp 4557 89
imp 4550 4558
imp 4541 4559
all 4560
= 542 0
imp 4562 1714
= 246 549
imp 4564 89
all 4565
imp 4566 89
= 184 549
imp 4568 89
all 4569
imp 4570 89
+ 2791 17
= 4572 127
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
imp 4571 4577
imp 4578 89
imp 4567 4579
imp 4580 89
imp 4563 4581
imp 4582 89
imp 2904 298
imp 446 4584
all 4585
imp 4586 89
imp 2889 4587
imp 4588 89
imp 4589 89
imp 298 4590
imp 4591 89
imp 2904 1547
all 4593
imp 4594 89
imp 446 4595
imp 4596 89
imp 4597 89
imp 2889 4598
imp 4599 89
imp 4592 4600
imp 4583 4601
all 4602
all 4603
spec 1740 127 1990
spec 4604 17 4605
spec 4561 5 4606
spec 4523 1 4607
mp 1727 4608 1990
mp 1671 4609 1990
mp 1735 4494 4610
intro 4611
mp 4493 1990 4612
intro 4613
gen 4614
mp 4429 4482 4615
intro 4616
dne 4617
mp 4427 1990 4618
intro 4619
gen 4620
mp 4422 4424 4621
intro 4622
dne 4623
mp 1744 1990 4624
intro 4625
subst 4397 0 5 4083 4401
mp 4387 4388 4627
intro 4628
mp 1744 1990 4629
intro 4630
mp 1340 4626 4631
intro 4632
dne 4633
intro 4634
gen 4635
gen 4636
intro 4637
gen 4638
mp 4371 4408 4639
mp 1748 4362 4640
intro 4641
imp 398 4513
all 4643
imp 4644 89
imp 398 4645
imp 4646 89
imp 4647 89
imp 527 4648
imp 4649 89
imp 4650 4490
imp 1777 1538
all 4652
imp 4653 89
imp 298 4654
imp 4655 89
imp 4656 89
imp 398 4657
imp 4658 89
imp 446 4513
all 4660
imp 4661 89
imp 398 4662
imp 4663 89
imp 4664 89
imp 298 4665
imp 4666 89
imp 4659 4667
all 4668
spec 1558 17 1990
spec 4669 127 4670
spec 4651 1 4671
+ 142 1588
= 1597 4673
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
+ 142 3978
+ 394 2747
= 4681 4682
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
imp 4521 4650
imp 4689 4690
* 549 5
+ 394 4692
+ 127 2791
= 4693 4694
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 398 4542
all 4702
imp 4703 89
imp 1777 4704
imp 4705 89
imp 4706 89
imp 527 4707
imp 4708 89
imp 4709 4550
imp 4701 4710
all 4711
* 720 5
+ 142 4713
+ 127 2943
= 4714 4715
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 527 4584
all 4723
imp 4724 89
imp 2889 4725
imp 4726 89
imp 4727 89
imp 446 4728
imp 4729 89
imp 4730 4592
imp 4722 4731
all 4732
all 4733
spec 1676 127 1990
spec 4734 5 4735
spec 4712 17 4736
spec 4691 1 4737
imp 4023 1501
+ 1588 5
= 4740 142
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
imp 760 4745
imp 4746 89
imp 4500 4747
imp 4748 89
imp 4739 4749
imp 4750 89
+ 17 3978
= 4752 4682
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4751 4759
imp 781 3504
= 1521 394
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
imp 409 4766
imp 4767 89
imp 255 4768
imp 4769 89
imp 4761 4770
imp 4771 89
+ 542 268
= 1574 4773
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
all 4778
imp 4779 89
imp 4772 4780
all 4781
spec 1711 17 1990
spec 4782 127 4783
spec 4760 5 4784
mp 1727 4785 1990
mp 4680 4738 4786
mp 1671 4787 1990
mp 1663 4672 4788
intro 4789
intro 4790
gen 4791
gen 4792
gen 4793
gen 4794
mp 1741 4642 4795
intro 4796
imp 811 89
all 4798
= 818 394
imp 4800 89
imp 453 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 255 4806
imp 4807 89
imp 1678 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
spec 1686 17 1990
spec 4813 5 4814
+ 394 1620
= 1619 4816
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
spec 4821 1 1990
+ 5 70
* 17 0
+ 127 4826
= 4825 4827
spec 1703 0 1990
= 1574 1
+ 163 17
= 4831 1
* 127 0
+ 142 4833
= 1 4834
= 4834 1
+ 127 0
add0 127
law 4838
= 4834 143
mul0 17
law 4841
refl 4827
law 4843
subst 4840 4826 0 4842 4844
subst 4836 4837 127 4839 4845
subst 4835 4827 127 4846 4844
= 5 127
imp 780 4848
= 184 127
imp 4850 89
all 4851
imp 4852 89
+ 268 17
= 4854 142
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
imp 4853 4859
imp 4860 89
imp 523 4861
imp 4862 89
imp 4849 4863
imp 4864 89
imp 1713 781
= 162 394
imp 4867 89
imp 760 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 389 4873
imp 4874 89
imp 4866 4875
imp 4876 89
imp 1713 3504
+ 1620 5
= 4879 394
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
imp 786 4884
imp 4885 89
imp 389 4886
imp 4887 89
imp 4878 4888
imp 4889 89
imp 4890 801
imp 4877 4891
imp 4023 781
+ 3969 1
= 4894 542
imp 4895 89
imp 2799 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4500 4901
imp 4902 89
imp 4893 4903
imp 4904 89
= 1 394
imp 4023 4906
= 4740 542
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
imp 760 4912
imp 4913 89
imp 4500 4914
imp 4915 89
imp 4907 4916
imp 4917 89
imp 4918 763
imp 4905 4919
all 4920
= 787 549
imp 4922 89
imp 786 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 523 4928
imp 4929 89
imp 782 4930
imp 4931 89
imp 780 2890
= 1503 549
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
imp 453 4938
imp 4939 89
imp 523 4940
imp 4941 89
imp 4933 4942
imp 4943 89
= 818 542
imp 4944 4945
imp 4932 4946
all 4947
all 4948
spec 1699 127 1990
spec 4949 17 4950
spec 4921 1 4951
spec 4892 5 4952
mp 811 4953 1990
mp 4865 4954 1990
subst 4832 127 4827 4847 4955
+ 3542 5
= 1 4831
= 4831 42
refl 1521
law 4960
subst 4959 70 3542 3751 4961
subst 4958 1521 4957 4962 4961
+ 5 3542
= 25 42
spec 15 5 1990
spec 4965 3542 4966
= 1574 25
refl 4825
law 4969
subst 4968 70 3542 3751 4970
subst 4830 4964 4957 4967 4971
subst 4830 4957 1521 4963 4972
subst 4830 1521 4827 4956 4973
mp 4828 4829 4974
intro 4975
mp 1705 4824 4976
intro 4977
mp 4823 1990 4978
intro 4979
gen 4980
mp 4799 4815 4981
intro 4982
dne 4983
intro 4984
gen 4985
gen 4986
gen 4987
mp 1712 4797 4988
intro 4989
imp 1713 780
+ 751 1
= 4992 394
imp 4993 89
imp 760 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 389 4999
imp 5000 89
imp 4991 5001
imp 5002 89
imp 4890 791
imp 5003 5004
imp 389 5005
imp 4918 766
imp 4905 5007
imp 4500 5008
all 5009
imp 4945 89
imp 453 5011
imp 5012 89
imp 4944 5013
imp 4932 5014
imp 523 5015
all 5016
all 5017
spec 1693 127 1990
spec 5018 17 5019
spec 5010 5 5020
spec 5006 1 5021
mp 523 5022 4471
mp 798 5023 1990
mp 1514 5024 1990
mp 819 1990 1990
intro 5026
intro 5027
mp 821 5025 5028
intro 5029
dne 5030
mp 819 1990 5031
intro 5032
= 475 1
mp 1502 1990 1990
intro 5035
intro 5036
mp 1513 1990 5037
intro 5038
dne 5039
mp 780 5040 1990
spec 3 1 1990
= 475 13
= 378 1
* 0 5
spec 49 5 1990
= 378 3542
subst 5047 17 0 1990 3639
subst 5044 5045 0 5046 5048
refl 818
law 5050
subst 5043 69 0 5049 5051
subst 5034 2 1 5042 5052
subst 5034 1 127 5041 5053
mp 819 1990 5054
intro 5055
mp 1760 5033 5056
intro 5057
dne 5058
intro 5059
intro 5060
gen 5061
gen 5062
gen 5063
gen 5064
mp 1700 4990 5065
intro 5066
mp 795 1990 1990
intro 5068
intro 5069
mp 797 1990 5070
intro 5071
dne 5072
mp 523 5073 1990
= 475 142
imp 5075 89
imp 1097 5076
imp 5077 89
= 1716 394
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
imp 1097 5083
imp 5084 89
imp 750 5080
imp 5086 89
+ 4133 1
= 5088 542
imp 5089 89
imp 2799 5090
imp 5091 89
= 127 1
imp 1714 89
imp 5093 5094
+ 751 5
= 5096 394
imp 5097 89
imp 541 5098
imp 5099 89
+ 4133 17
= 5101 542
imp 5102 89
imp 895 5103
imp 5104 89
+ 1586 1
= 5106 542
imp 5107 89
imp 2799 5108
imp 5109 89
imp 2263 769
imp 5111 89
imp 5110 5112
imp 5105 5113
* 542 394
+ 5115 127
= 5116 549
imp 5117 89
imp 2832 5118
imp 5119 89
= 7 549
imp 5121 89
all 5122
imp 5123 89
+ 3978 1
= 5125 549
imp 5126 89
imp 5124 5127
imp 5128 89
= 394 5
imp 5093 89
imp 5130 5131
imp 5132 89
imp 5129 5133
imp 5120 5134
all 5135
= 695 720
imp 5137 89
all 5138
imp 5139 89
* 549 542
+ 5141 17
= 5142 720
imp 5143 89
imp 5140 5144
imp 5145 89
= 7 720
imp 5147 89
all 5148
imp 5149 89
+ 4692 1
= 5151 720
imp 5152 89
imp 5150 5153
imp 5154 89
= 542 5
imp 5156 769
imp 5157 89
imp 5155 5158
imp 5146 5159
all 5160
all 5161
= 695 896
imp 5163 89
all 5164
imp 5165 89
* 720 127
+ 5167 17
= 5168 896
imp 5169 89
imp 5166 5170
imp 5171 89
= 7 896
imp 5173 89
all 5174
imp 5175 89
+ 4713 1
= 5177 896
imp 5178 89
imp 5176 5179
imp 5180 89
imp 5181 771
imp 5172 5182
all 5183
all 5184
all 5185
= 752 903
imp 5187 89
imp 750 5188
imp 5189 89
= 762 903
imp 5191 89
imp 760 5192
imp 5193 89
imp 5194 771
imp 5190 5195
all 5196
all 5197
all 5198
all 5199
spec 778 394 1990
spec 5200 142 5201
spec 5186 127 5202
spec 5162 5 5203
spec 5136 1 5204
spec 5114 17 5205
mp 5100 5206 1990
mp 5087 5207 1990
mp 1714 1990 1990
intro 5209
intro 5210
mp 5095 5208 5211
intro 5212
dne 5213
subst 5092 5 17 5214 1990
intro 5215
mp 750 1990 1990
mp 5079 5217 1990
intro 5218
mp 5087 5216 5219
mp 756 1990 5220
intro 5221
gen 5222
mp 5081 1990 5223
intro 5224
dne 5225
intro 5226
mp 5082 1990 1990
intro 5228
intro 5229
mp 5084 1990 5230
intro 5231
dne 5232
mp 5082 5227 5233
intro 5234
mp 1097 1990 1990
intro 5236
intro 5237
mp 5084 1990 5238
intro 5239
dne 5240
mp 1097 5235 5241
intro 5242
imp 1713 4524
imp 389 5085
imp 5245 89
imp 5244 5246
mp 5245 1990 1990
intro 5248
intro 5249
mp 5247 1990 5250
intro 5251
dne 5252
mp 389 5253 1990
mp 5085 5243 5254
intro 5255
mp 788 1990 1990
intro 5257
intro 5258
mp 790 1990 5259
intro 5260
dne 5261
mp 788 5256 5262
intro 5263
mp 786 1990 1990
intro 5265
intro 5266
mp 790 1990 5267
intro 5268
dne 5269
mp 786 5264 5270
intro 5271
mp 791 5272 1990
mp 5078 1990 5273
intro 5274
gen 5275
mp 793 5074 5276
intro 5277
dne 5278
intro 5279
intro 5280
intro 5281
gen 5282
gen 5283
gen 5284
gen 5285
mp 1694 5067 5286
intro 5287
= 818 142
imp 5289 89
imp 453 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 259 5298
spec 1499 5 1990
spec 5299 1 5300
spec 4461 1 4462
spec 112 1 1990
mp 112 5302 5303
subst 206 0 1 1990 4467
mp 206 1990 5305
intro 5306
mp 2246 5304 5307
mp 259 5301 5308
imp 4799 89
imp 1713 206
imp 766 89
all 5312
imp 5313 89
imp 389 5314
imp 5315 89
imp 5311 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
spec 5319 5 1990
imp 791 5003
imp 766 4905
all 5324
imp 5013 4932
all 5326
all 5327
spec 826 127 1990
spec 5328 17 5329
spec 5325 5 5330
spec 5323 1 5331
mp 822 5332 1990
mp 798 5322 5333
intro 5334
mp 5321 1990 5335
intro 5336
gen 5337
mp 1493 1990 5338
intro 5339
dne 5340
mp 5310 1990 5341
intro 5342
gen 5343
mp 1496 5309 5344
intro 5345
dne 5346
mp 1685 1990 5347
intro 5348
= 0 0
imp 206 5350
* 5 0
+ 5352 1
= 5353 17
imp 5354 89
imp 409 5355
imp 5356 89
imp 5357 89
all 5358
imp 5359 89
imp 259 5360
imp 5361 89
imp 5351 5362
imp 5363 89
spec 1683 0 1990
intro 4467
mp 5351 1990 5366
spec 2247 1 2248
mp 259 5368 1990
refl 1
law 5370
subst 1205 1 0 1990 5371
mp 2245 5369 5372
intro 5373
dne 5374
intro 5375
mp 5361 5367 5376
intro 5377
mp 5364 5365 5378
intro 5379
mp 1685 1990 5380
intro 5381
mp 207 5349 5382
intro 5383
dne 5384
gen 5385
gen 5386
mp 1687 5288 5387
intro 5388
+ 127 69
+ 0 70
= 5390 5391
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
spec 1584 1 1990
spec 1583 5 5399
+ 142 69
= 5401 5391
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
+ 142 70
= 5390 5409
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
+ 142 163
+ 394 268
= 5417 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
all 5423
imp 5424 89
+ 394 163
+ 17 268
= 5426 5427
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
= 5417 5427
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5434 5441
imp 5425 5442
+ 394 761
= 5444 1630
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
= 5444 1621
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
imp 1628 5458
imp 5451 5459
all 5460
spec 1617 1 1990
spec 1616 5 5462
spec 5461 17 5463
spec 5443 0 5464
+ 127 70
= 5401 5466
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
= 1574 5418
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 5434 5480
spec 1640 1 1990
spec 1639 17 5482
spec 5481 5 5483
= 70 394
imp 5485 89
all 5486
imp 5487 89
+ 394 3978
+ 17 2747
= 5489 5490
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
imp 5497 5434
imp 5488 5498
= 268 542
imp 5500 89
all 5501
imp 5502 89
+ 127 4692
+ 17 2791
= 5504 5505
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
imp 5512 1628
imp 5503 5513
all 5514
spec 1650 1 1990
spec 1649 127 5516
spec 5515 17 5517
spec 5499 5 5518
mp 1660 1990 1990
intro 5520
intro 5521
mp 1662 1990 5522
intro 5523
dne 5524
mp 527 1990 1990
intro 5526
intro 5527
mp 1659 5525 5528
intro 5529
dne 5530
mp 527 5519 5531
mp 1596 5532 1990
mp 5473 5484 5533
mp 5416 5465 5534
spec 1653 1 1990
spec 1652 17 5536
mp 446 1990 1990
intro 5538
intro 5539
mp 1662 1990 5540
intro 5541
dne 5542
mp 446 5537 5543
mp 5408 5535 5544
mp 5398 5400 5545
mp 298 1990 5546
mp 527 1990 5531
imp 1777 446
imp 398 5549
all 5550
imp 5551 89
imp 5488 5552
imp 5553 89
imp 5554 89
imp 3765 5555
mp 5554 1990 1990
intro 5557
intro 5558
mp 5556 1990 5559
intro 5560
dne 5561
mp 5551 1990 1990
intro 5563
intro 5564
mp 5553 5562 5565
intro 5566
dne 5567
spec 5550 1 5568
+ 394 69
= 5570 5391
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
spec 1583 127 5399
= 5570 5409
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
+ 542 163
= 5586 5418
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
= 5586 5427
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5434 5600
imp 5593 5601
+ 549 761
= 5603 1630
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
= 5603 1621
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 1628 5617
imp 5610 5618
all 5619
spec 1616 127 5462
spec 5620 17 5621
spec 5602 0 5622
+ 394 70
= 5401 5624
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
spec 5481 127 5483
= 70 542
imp 5633 89
all 5634
imp 5635 89
= 4693 5505
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
imp 5643 5434
imp 5636 5644
= 268 549
imp 5646 89
all 5647
imp 5648 89
+ 127 4713
+ 17 2943
= 5650 5651
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 5658 1628
imp 5649 5659
all 5660
spec 1649 142 5516
spec 5661 17 5662
spec 5645 127 5663
mp 398 5664 1990
+ 142 2747
= 5489 5666
imp 5667 89
all 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
+ 542 4692
= 5674 5505
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
+ 17 4692
+ 542 2791
= 5682 5683
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 5681 5690
+ 17 4713
= 5692 4715
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
imp 5658 5699
all 5700
spec 1640 142 1990
spec 5701 127 5702
spec 5691 17 5703
mp 5673 5704 1990
mp 4689 5665 5705
mp 5631 5632 5706
mp 5585 5623 5707
mp 446 5537 1990
mp 5408 5708 5709
mp 5577 5578 5710
mp 527 5569 5711
mp 398 5712 1990
intro 5713
intro 5714
gen 5715
mp 1665 5548 5716
intro 5717
mp 1668 5547 5718
intro 5719
intro 5720
intro 5721
gen 5722
gen 5723
gen 5724
gen 5725
mp 1677 5389 5726
intro 5727
+ 0 1620
= 1619 5729
imp 5730 89
all 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
+ 17 4833
= 5737 1575
imp 5738 89
all 5739
imp 5740 89
spec 5734 0 1990
+ 5 4826
= 5743 5391
spec 5739 1 1990
= 5737 1
= 163 1
+ 0 163
= 1 5748
= 5748 1
+ 0 3542
spec 3 3542 1990
= 5748 2
refl 5391
law 5754
subst 5753 70 3542 3751 5755
subst 5750 5751 3542 5752 5756
subst 5749 5391 3542 5757 5755
subst 5747 3542 5391 5758 3751
subst 3750 70 5 1990 3753
subst 768 70 5391 5759 5760
+ 5 0
add0 5
law 5763
= 5737 25
refl 5743
law 5766
subst 5765 4826 0 4842 5767
subst 5746 5762 5 5764 5768
subst 5746 5 5391 5761 5769
mp 5744 5745 5770
intro 5771
mp 5741 5742 5772
intro 5773
mp 5736 1990 5774
intro 5775
gen 5776
mp 943 1990 5777
intro 5778
dne 5779
intro 5780
gen 5781
gen 5782
mp 1654 5728 5783
intro 5784
+ 127 2747
= 4681 5786
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
+ 142 2791
= 4693 5794
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
all 5799
imp 5800 89
+ 542 4713
+ 394 2943
= 5802 5803
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
* 549 378
+ 394 5811
= 5812 5794
imp 5813 89
all 5814
imp 5815 89
spec 5808 69 1990
* 542 69
+ 142 5818
* 542 70
+ 127 5820
= 5819 5821
spec 5814 70 1990
= 5812 1
* 3976 5
+ 142 5825
* 549 127
* 5827 17
+ 394 5828
= 5829 1
+ 394 3976
= 5831 1
= 4681 1
+ 127 3977
* 5827 5
+ 142 5835
= 5836 1
* 17 542
* 1 5838
+ 5839 127
* 549 163
+ 142 5841
= 1 5842
= 5842 1
+ 127 5839
+ 1 142
= 143 5846
spec 15 127 1990
spec 5847 5839 5848
= 5842 143
= 5841 1
* 542 3542
* 549 2272
= 5853 1
* 1 3976
* 5 5827
= 5856 59
* 1 549
= 2791 5858
spec 66 542 1990
spec 5859 17 5860
refl 5855
law 5862
subst 5857 3976 5838 5861 5863
* 1 542
* 5865 17
* 5 549
* 5867 1
* 5 2791
= 5868 5869
spec 85 542 4254
spec 5870 17 5871
* 2747 17
* 4692 127
= 5874 3629
spec 5859 1 5860
refl 5873
law 5877
subst 5875 2747 5865 5876 5878
= 1 5874
* 4692 1
* 549 59
= 5881 5882
* 4713 1
* 720 59
= 5884 5885
all 5886
spec 86 542 1990
spec 5887 1 5888
spec 5883 17 5889
subst 5880 5873 5852 5890 5878
subst 5854 5873 5866 5879 5891
subst 5854 5866 5855 5872 5892
subst 5854 5855 5839 5864 5893
= 5841 2791
refl 5820
law 5896
subst 5895 70 3542 3751 5897
subst 5851 5852 5839 5894 5898
refl 5821
law 5900
subst 5850 5820 5839 5899 5901
subst 5844 5845 5840 5849 5902
subst 5843 5821 5840 5903 5901
= 5836 143
= 5835 1
* 5838 1
* 127 549
* 5908 5
= 5909 1
* 17 5865
* 127 5867
= 5912 1
* 3542 542
spec 4283 542 4284
* 70 542
* 163 549
= 5917 5858
refl 5916
law 5919
subst 5918 70 3542 3751 5920
= 1 5917
spec 4155 542 4294
subst 5922 5916 5911 5923 5920
subst 5913 5916 5914 5921 5924
subst 5913 5914 5839 5915 5925
* 17 2747
* 127 4692
= 5928 268
refl 5927
law 5930
subst 5929 2747 5865 5876 5931
* 5908 1
* 127 2791
= 5933 5934
spec 4292 542 4293
spec 5935 1 5936
subst 5910 5927 5911 5932 5937
subst 5910 5911 5839 5926 5938
= 5835 64
refl 3977
law 5941
subst 5940 3976 5838 5861 5942
subst 5906 5907 5839 5939 5943
refl 5834
law 5945
subst 5905 3977 5839 5944 5946
subst 5837 5845 5840 5849 5947
subst 5837 5840 5821 5904 5948
+ 142 64
= 4681 5950
= 1 5827
refl 3976
law 5953
subst 5952 3976 394 1990 5954
refl 1589
law 5956
subst 5951 394 3976 5955 5957
subst 5833 5834 5821 5949 5958
subst 5832 1589 5821 5959 1990
+ 394 3542
= 5829 5961
refl 5826
law 5963
subst 5962 3976 394 1990 5964
subst 5830 1587 5821 5960 5965
* 5 5838
+ 5967 142
= 1 5829
+ 142 5967
+ 1 394
= 2837 5971
spec 15 142 1990
spec 5972 5967 5973
= 5829 2837
= 5828 1
* 5838 5
* 5908 17
= 5978 1
* 5 542
* 17 5980
* 17 549
* 127 5982
= 5983 1
* 1069 542
= 4276 4299
spec 4156 17 4157
spec 5986 542 5987
* 69 542
* 378 549
= 5990 5858
refl 5989
law 5992
subst 5991 69 1069 3632 5993
= 1 5990
= 1751 4232
spec 4292 5 4293
spec 5996 542 5997
subst 5995 5989 5981 5998 5993
subst 5984 5989 5985 5994 5999
subst 5984 5985 5967 5988 6000
* 17 3978
* 549 17
* 127 6003
= 6004 268
spec 5859 5 5860
refl 6002
law 6007
subst 6005 3978 5980 6006 6008
spec 5935 5 5936
subst 5979 6002 5981 6009 6010
subst 5979 5981 5967 6001 6011
= 5828 3542
refl 5825
law 6014
subst 6013 3976 5838 5861 6015
subst 5976 5977 5967 6012 6016
subst 5975 5825 5967 6017 5964
subst 5830 5970 5968 5974 6018
subst 5969 5826 5968 6019 5964
= 5812 2837
= 5811 1
* 542 1069
* 549 929
= 6024 1
* 5 3976
* 17 5827
= 6027 70
refl 6026
law 6029
subst 6028 3976 5838 5861 6030
* 5980 17
* 5982 1
* 17 2791
= 6033 6034
spec 4156 542 4157
spec 6035 17 6036
* 3978 17
* 6003 127
= 6039 3629
refl 6038
law 6041
subst 6040 3978 5980 6006 6042
= 1 6039
* 6003 1
* 549 70
= 6045 6046
spec 5887 5 5888
spec 6047 17 6048
subst 6044 6038 6023 6049 6042
subst 6025 6038 6032 6043 6050
subst 6025 6032 6026 6037 6051
subst 6025 6026 5967 6031 6052
= 5811 2791
refl 5818
law 6055
subst 6054 69 1069 3632 6056
subst 6022 6023 5967 6053 6057
refl 5819
law 6059
subst 6021 5818 5967 6058 6060
subst 5824 5970 5968 5974 6061
subst 5824 5968 5826 6020 6062
subst 5824 5826 5821 5966 6063
mp 5822 5823 6064
intro 6065
mp 5816 5817 6066
intro 6067
mp 5810 1990 6068
intro 6069
gen 6070
mp 1592 1990 6071
intro 6072
dne 6073
mp 5801 1990 6074
intro 6075
gen 6076
mp 1595 1990 6077
intro 6078
dne 6079
mp 5793 1990 6080
intro 6081
gen 6082
mp 1644 1990 6083
intro 6084
dne 6085
intro 6086
intro 6087
gen 6088
gen 6089
gen 6090
gen 6091
mp 1651 5785 6092
intro 6093
spec 4687 1 1990
= 1621 1619
spec 4675 5 1990
+ 142 3969
= 1 6098
refl 1619
law 6100
subst 6099 1619 1621 1990 6101
mp 6096 6097 6102
intro 6103
mp 4677 6095 6104
intro 6105
mp 4689 1990 6106
intro 6107
gen 6108
mp 1624 1990 6109
intro 6110
dne 6111
mp 4680 1990 6112
intro 6113
gen 6114
mp 1627 1990 6115
intro 6116
dne 6117
intro 6118
gen 6119
gen 6120
gen 6121
mp 1641 6094 6122
intro 6123
= 5489 5786
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
all 6129
imp 6130 89
= 5674 5794
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
+ 549 4713
= 6139 5803
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
* 896 5
+ 720 6147
* 896 1
+ 542 6149
= 6148 6150
imp 6151 89
all 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
* 720 148
+ 549 6158
= 6159 5803
imp 6160 89
all 6161
imp 6162 89
spec 6155 150 1990
* 549 150
+ 542 6165
* 549 25
+ 142 6167
= 6166 6168
spec 6161 25 1990
= 6159 1
+ 542 5827
+ 6172 4692
* 720 142
+ 549 6174
* 720 17
+ 6175 6176
= 6177 1
+ 394 6003
+ 6179 4692
+ 542 5167
+ 6181 6176
= 6182 1
+ 4693 6003
+ 542 6176
+ 6185 5167
= 6186 1
+ 5794 6003
+ 394 4713
+ 6189 5167
= 6190 1
+ 5982 142
+ 5858 6192
* 720 150
+ 394 6194
= 1 6195
= 6195 1
+ 5858 5982
+ 142 6198
* 5 720
* 127 720
+ 6200 6201
+ 394 6202
= 6203 1
+ 142 5982
+ 5858 6205
+ 394 6201
+ 6200 6207
+ 6200 1
= 6208 6209
spec 5972 5982 5973
refl 6206
law 6212
subst 6210 6205 6192 6211 6213
+ 394 6209
+ 6200 2837
= 6215 6216
+ 542 8
+ 5 2852
= 6218 6219
all 6220
spec 34 142 1990
spec 6221 5858 6222
spec 6217 5982 6223
subst 6204 6206 6193 6214 6224
= 6195 2837
= 6194 1
* 549 42
+ 5 127
* 720 6229
= 6230 1
+ 2791 6003
+ 4713 5167
= 6233 1
+ 5858 6003
+ 6200 5167
= 6236 6209
* 1 720
= 2943 6238
spec 66 549 1990
spec 6239 17 6240
refl 6235
law 6242
subst 6237 6003 5982 6241 6243
+ 1 5167
= 6233 6245
spec 6239 1 6240
refl 6232
law 6248
subst 6246 2791 5858 6247 6249
subst 6234 6235 6198 6244 6250
* 720 8
+ 4713 2943
= 6252 6253
* 896 8
+ 6147 6149
= 6255 6256
all 6257
spec 74 549 1990
spec 6258 1 6259
spec 6254 17 6260
subst 6231 6232 6198 6251 6261
= 6194 2943
+ 1 127
= 128 6264
spec 15 17 1990
spec 6265 1 6266
refl 6167
law 6268
subst 6263 25 42 6267 6269
subst 6227 6228 6198 6262 6270
refl 6168
law 6272
subst 6226 6167 6198 6271 6273
subst 6197 6199 6193 6225 6274
subst 6196 6168 6193 6275 6273
+ 5858 142
+ 6277 5982
+ 6200 394
+ 6279 6201
= 6280 1
+ 6279 1
= 6282 6216
* 17 896
+ 6284 5
+ 6285 1
+ 6284 8
= 6286 6287
all 6288
spec 23 5858 1990
spec 6289 142 6290
spec 6283 5982 6291
subst 6281 6206 6193 6214 6292
+ 6277 6003
+ 6279 5167
= 6295 6282
refl 6294
law 6297
subst 6296 6003 5982 6241 6298
= 6190 6245
= 6189 1
+ 142 5858
spec 5972 5858 5973
= 6189 2837
refl 5794
law 6305
subst 6304 2791 5858 6247 6306
subst 6301 6302 6277 6303 6307
refl 6188
law 6309
subst 6300 5794 6277 6308 6310
subst 6191 6294 6278 6299 6311
subst 6191 6278 6193 6293 6312
subst 6191 6193 6168 6276 6313
= 6186 6245
refl 6184
law 6316
subst 6315 4693 5794 1990 6317
subst 6187 6188 6168 6314 6318
+ 5982 394
+ 5867 6320
= 1 6186
+ 5867 394
+ 6323 5982
* 17 720
+ 6325 542
+ 6326 6201
= 6327 1
+ 394 5982
+ 5867 6329
+ 542 6201
+ 6325 6331
+ 6325 1
= 6332 6333
+ 1 542
= 2852 6335
spec 15 394 1990
spec 6336 5982 6337
refl 6330
law 6339
subst 6334 6329 6320 6338 6340
+ 6326 1
+ 6325 2852
= 6342 6343
* 127 896
+ 6345 5
+ 6346 1
+ 6345 8
= 6347 6348
all 6349
spec 23 5867 1990
spec 6350 394 6351
spec 6344 5982 6352
subst 6328 6330 6321 6341 6353
+ 6323 6003
+ 6326 5167
= 6356 6342
refl 6355
law 6358
subst 6357 6003 5982 6241 6359
= 6185 1
+ 394 5867
spec 6336 5867 6337
= 6185 2852
spec 6239 5 6240
refl 4693
law 6366
subst 6364 4692 5867 6365 6367
subst 6361 6362 6323 6363 6368
subst 6315 4693 6323 6369 6317
subst 6187 6355 6324 6360 6370
subst 6187 6324 6321 6354 6371
subst 6322 6184 6321 6372 6317
+ 6320 5867
+ 6201 542
+ 6375 6325
= 6376 1
+ 5982 6323
+ 6201 6333
+ 6201 1
+ 6325 6380
= 6379 6381
* 142 896
+ 6383 8
+ 6383 1
+ 5 6385
= 6384 6386
all 6387
spec 34 5982 1990
spec 6388 5867 6389
spec 6382 394 6390
+ 5982 6362
+ 542 6325
+ 6201 6393
= 6394 6380
refl 6392
law 6396
subst 6395 6362 6323 6363 6397
+ 6375 1
+ 6201 2852
= 6399 6400
+ 6383 5
+ 6402 1
= 6403 6384
all 6404
spec 23 5982 1990
spec 6405 394 6406
spec 6401 5867 6407
subst 6377 6392 6378 6398 6408
subst 6377 6378 6321 6391 6409
+ 6320 4692
+ 6375 6176
= 6412 6399
refl 6411
law 6414
subst 6413 4692 5867 6365 6415
+ 1 6176
= 6182 6417
= 6181 1
= 6181 2852
refl 6179
law 6421
subst 6420 6003 5982 6241 6422
subst 6419 6329 6320 6338 6423
refl 6180
law 6425
subst 6418 6179 6320 6424 6426
subst 6183 6411 6374 6416 6427
subst 6183 6374 6321 6410 6428
subst 6183 6321 6184 6373 6429
subst 6183 6184 6168 6319 6430
= 6177 6417
refl 6173
law 6433
subst 6432 6172 6179 1990 6434
subst 6178 6180 6168 6431 6435
+ 5908 542
+ 5867 6437
= 1 6177
+ 6437 5867
* 142 720
+ 6441 549
+ 6442 6325
= 6443 1
+ 5867 542
+ 5908 6445
+ 6441 6333
+ 6441 1
+ 6325 6448
= 6447 6449
* 394 896
+ 6451 8
+ 6451 1
+ 5 6453
= 6452 6454
all 6455
spec 34 5908 1990
spec 6456 5867 6457
spec 6450 542 6458
+ 542 5867
+ 5908 6460
+ 549 6325
+ 6441 6462
= 6463 6448
+ 549 1
+ 1 549
= 6465 6466
spec 15 542 1990
spec 6467 5867 6468
refl 6461
law 6470
subst 6464 6460 6445 6469 6471
+ 6442 1
+ 6441 6465
= 6473 6474
+ 6451 5
+ 6476 1
= 6477 6452
all 6478
spec 23 5908 1990
spec 6479 542 6480
spec 6475 5867 6481
subst 6444 6461 6446 6472 6482
subst 6444 6446 6438 6459 6483
+ 6437 4692
+ 6442 6176
= 6486 6473
refl 6485
law 6488
subst 6487 4692 5867 6365 6489
= 6175 1
+ 542 5908
spec 6467 5908 6468
= 6175 6465
spec 6239 127 6240
refl 6172
law 6496
subst 6494 5827 5908 6495 6497
subst 6491 6492 6437 6493 6498
subst 6432 6172 6437 6499 6434
subst 6178 6485 6440 6490 6500
subst 6178 6440 6438 6484 6501
subst 6439 6173 6438 6502 6434
+ 5867 5908
+ 542 6504
+ 6325 6441
+ 549 6506
= 6507 1
+ 5867 6492
+ 549 6441
+ 6325 6510
= 6511 6333
refl 6509
law 6513
subst 6512 6492 6437 6493 6514
+ 549 6333
+ 6325 6465
= 6516 6517
+ 720 8
+ 720 1
+ 5 6520
= 6519 6521
all 6522
spec 34 542 1990
spec 6523 5867 6524
spec 6518 5908 6525
subst 6508 6509 6438 6515 6526
= 6159 6465
= 6158 1
* 549 6229
+ 17 142
* 720 6531
= 6532 1
+ 4692 5827
+ 6176 6174
= 6535 1
+ 5867 5827
+ 6325 6174
= 6538 6333
refl 6537
law 6540
subst 6539 5827 5908 6495 6541
+ 1 6174
= 6535 6543
refl 6534
law 6545
subst 6544 4692 5867 6365 6546
subst 6536 6537 6504 6542 6547
* 720 25
+ 6176 2943
= 6549 6550
spec 6258 5 6259
spec 6551 127 6552
subst 6533 6534 6504 6548 6553
= 6158 2943
spec 5847 5 5848
refl 6165
law 6557
subst 6555 150 6229 6556 6558
subst 6529 6530 6504 6554 6559
refl 6166
law 6561
subst 6528 6165 6504 6560 6562
subst 6171 6505 6438 6527 6563
subst 6171 6438 6173 6503 6564
subst 6171 6173 6168 6436 6565
mp 6169 6170 6566
intro 6567
mp 6163 6164 6568
intro 6569
mp 6157 1990 6570
intro 6571
gen 6572
mp 5797 1990 6573
intro 6574
dne 6575
mp 6146 1990 6576
intro 6577
gen 6578
mp 5800 1990 6579
intro 6580
dne 6581
mp 6138 1990 6582
intro 6583
gen 6584
mp 1592 1990 6585
intro 6586
dne 6587
mp 6131 1990 6588
intro 6589
gen 6590
mp 1595 1990 6591
intro 6592
dne 6593
intro 6594
intro 6595
gen 6596
gen 6597
gen 6598
gen 6599
mp 1618 6124 6600
intro 6601
+ 127 161
= 1620 6603
imp 6604 89
all 6605
imp 6606 89
= 1620 161
imp 6608 89
all 6609
imp 6610 89
+ 142 5
= 1588 6612
imp 6613 89
all 6614
imp 6615 89
= 1588 142
imp 6617 89
all 6618
imp 6619 89
imp 6616 6620
imp 3912 6621
= 2747 18
imp 6623 89
all 6624
imp 6625 89
imp 6626 2760
imp 2751 6627
all 6628
spec 1572 127 1990
spec 6629 17 6630
spec 6622 163 6631
= 163 163
spec 6609 5 1990
refl 163
law 6635
mp 6633 6634 6636
intro 6637
mp 6611 6632 6638
= 268 1574
spec 6605 1 1990
= 761 1
= 1 6603
refl 1574
law 6644
subst 6643 1574 1575 1990 6645
+ 0 761
= 1 6647
= 6647 1
+ 0 3629
spec 3 3629 1990
= 6647 2
refl 1575
law 6653
subst 6652 268 3629 4260 6654
subst 6649 6650 3629 6651 6655
subst 6648 1575 3629 6656 6654
subst 6642 3629 1575 6657 4260
subst 6642 1575 1574 6646 6658
mp 6640 6641 6659
intro 6660
mp 6607 6639 6661
mp 1645 1990 6662
intro 6663
gen 6664
mp 1578 1990 6665
intro 6666
dne 6667
mp 272 1990 6668
intro 6669
gen 6670
mp 1581 1990 6671
intro 6672
dne 6673
intro 6674
gen 6675
gen 6676
mp 1585 6602 6677
intro 6678
+ 5 17
= 268 6680
imp 6681 89
all 6682
imp 6683 89
= 1620 18
imp 6685 89
all 6686
imp 6687 89
imp 6688 2318
imp 3552 6689
= 1588 18
imp 6691 89
all 6692
imp 6693 89
imp 6694 3912
imp 3561 6695
all 6696
spec 1567 17 1990
spec 6697 1 6698
spec 6690 5 6699
mp 1154 6700 1990
spec 4965 1 4966
subst 2318 8 13 6702 1990
mp 6684 6701 6703
intro 6704
intro 6705
gen 6706
gen 6707
gen 6708
mp 1573 6679 6709
intro 6710
+ 127 17
= 1620 6712
imp 6713 89
all 6714
= 1588 127
imp 6716 89
all 6717
imp 6718 89
+ 142 127
+ 6720 1
= 6721 142
imp 6722 89
all 6723
imp 6724 89
spec 102 142 1990
subst 2751 0 17 2253 6726
intro 6727
= 128 0
imp 6729 89
all 6730
imp 6731 89
spec 1480 17 1990
+ 127 142
+ 6734 1
+ 0 142
= 6735 6736
imp 6737 89
all 6738
imp 6739 89
+ 6612 1
+ 0 5
= 6741 6742
imp 6743 89
all 6744
imp 6745 89
= 143 0
imp 6747 89
all 6748
imp 6749 89
imp 6746 6750
+ 505 1
= 6752 18
imp 6753 89
all 6754
imp 6755 89
= 2837 17
imp 6757 89
all 6758
imp 6759 89
imp 6756 6760
all 6761
spec 181 17 1990
spec 6762 0 6763
spec 6751 127 6764
= 6721 6736
imp 6766 89
all 6767
imp 6768 89
= 6735 6720
imp 6770 89
all 6771
imp 6772 89
+ 142 394
+ 6774 1
+ 394 142
= 6775 6776
imp 6777 89
all 6778
imp 6779 89
+ 6776 1
= 6781 5
imp 6782 89
all 6783
imp 6784 89
= 6775 5
imp 6786 89
all 6787
imp 6788 89
imp 6785 6789
imp 6780 6790
+ 0 127
+ 394 542
+ 6793 1
= 6794 17
imp 6795 89
all 6796
imp 6797 89
= 6794 5
imp 6799 89
all 6800
imp 6801 89
imp 123 6802
imp 6798 6803
all 6804
+ 17 127
spec 140 6806 1990
spec 6805 6712 6807
spec 6791 6792 6808
= 6806 6712
= 6734 1
imp 6811 6789
spec 125 6806 1990
spec 6812 6712 6813
= 1 6720
spec 5847 17 5848
refl 6712
law 6817
subst 6815 6712 6806 6816 6818
mp 6810 6814 6819
mp 6773 6809 6820
= 143 6736
imp 6822 89
all 6823
imp 6824 89
= 6781 394
imp 6826 89
all 6827
imp 6828 89
imp 2849 6785
imp 6829 6830
+ 542 394
+ 6832 1
= 6833 17
imp 6834 89
all 6835
imp 6836 89
= 6833 5
imp 6838 89
all 6839
imp 6840 89
imp 123 6841
imp 6837 6842
all 6843
spec 140 6712 1990
spec 6844 127 6845
spec 6831 6792 6846
mp 6725 6847 1990
= 127 6792
= 142 1
imp 6850 2849
spec 125 127 1990
spec 6851 6792 6852
= 1 6736
spec 3 127 1990
refl 6792
law 6856
subst 6854 6792 127 6855 6857
mp 6849 6853 6858
mp 6825 6848 6859
mp 6769 6821 6860
mp 6740 6765 6861
mp 6732 6733 6862
mp 780 6728 6863
intro 6864
= 5106 142
imp 6866 89
all 6867
imp 6868 89
= 6721 1586
imp 6870 89
all 6871
imp 6872 89
= 6781 3976
imp 6874 89
all 6875
imp 6876 89
+ 3976 1
= 6878 5
imp 6879 89
all 6880
imp 6881 89
imp 6882 6785
imp 6877 6883
spec 6844 1620 6845
spec 6884 127 6885
= 6712 1620
= 6720 1
imp 6888 6785
spec 125 6712 1990
spec 6889 1620 6890
= 1 1586
refl 1620
law 6893
subst 6892 1620 6712 1990 6894
mp 6887 6891 6895
mp 6873 6886 6896
= 4894 142
imp 6898 89
all 6899
imp 6900 89
= 5106 3969
imp 6902 89
all 6903
imp 6904 89
* 542 127
= 6878 6906
imp 6907 89
all 6908
imp 6909 89
+ 6906 1
= 6911 5
imp 6912 89
all 6913
imp 6914 89
imp 6915 6882
imp 6910 6916
+ 5827 1
= 6918 17
imp 6919 89
all 6920
imp 6921 89
= 6918 5
imp 6923 89
all 6924
imp 6925 89
imp 123 6926
imp 6922 6927
all 6928
spec 140 1620 1990
spec 6929 761 6930
spec 6917 127 6931
= 2837 394
imp 6933 89
all 6934
imp 6935 89
= 2852 542
imp 6937 89
all 6938
imp 6939 89
= 6878 3978
imp 6941 89
all 6942
imp 6943 89
imp 123 6944
imp 6940 6945
= 6465 549
imp 6947 89
all 6948
imp 6949 89
+ 6003 1
= 6951 4692
imp 6952 89
all 6953
imp 6954 89
imp 123 6955
imp 6950 6956
all 6957
= 6520 127
imp 6959 89
all 6960
imp 6961 89
+ 6176 1
= 6963 163
imp 6964 89
all 6965
imp 6966 89
imp 123 6967
imp 6962 6968
all 6969
all 6970
spec 172 142 1990
spec 6971 142 6972
spec 6958 1 6973
spec 6946 5 6974
spec 107 142 1990
mp 6936 6975 6976
imp 302 294
spec 221 5 1990
spec 6978 1 6979
mp 215 6980 1990
mp 219 6977 6981
mp 6905 6932 6982
= 761 127
= 3969 1
imp 6985 6915
spec 125 761 1990
spec 6986 127 6987
mp 6984 6988 1990
mp 6901 6983 6989
mp 6869 6897 6990
mp 6725 6865 6991
mp 6719 1990 6992
intro 6993
= 2747 142
imp 6995 89
all 6996
imp 6997 89
spec 6996 1 1990
= 4673 6720
+ 1 3978
= 7001 5846
= 3978 142
imp 7002 7003
+ 1 6003
= 7005 13
= 6003 5
imp 7006 7007
all 7008
spec 46 1588 1990
spec 7009 127 7010
spec 7004 142 7011
= 5489 1
+ 3969 1588
+ 6906 3978
= 7015 1
* 394 25
* 542 150
= 7018 1
= 7018 2747
refl 7017
law 7021
subst 7020 25 5 1990 7022
subst 7019 1586 6720 1990 7023
= 1 7018
* 542 128
+ 6906 2747
= 7026 7027
* 549 8
+ 4692 2791
= 7029 7030
all 7031
spec 74 394 1990
spec 7032 17 7033
spec 7028 1 7034
subst 7025 7017 7014 7035 7022
subst 7016 7017 6720 7024 7036
= 5489 7001
= 1 6906
refl 3969
law 7040
subst 7039 3969 142 1990 7041
refl 4673
law 7043
subst 7038 142 3969 7042 7044
subst 7013 7014 6720 7037 7045
mp 7000 7012 7046
mp 6716 6999 7047
intro 7048
mp 6998 1990 7049
intro 7050
gen 7051
mp 122 1990 7052
intro 7053
dne 7054
mp 6719 1990 7055
intro 7056
mp 215 6994 7057
intro 7058
dne 7059
mp 6719 1990 7060
intro 7061
gen 7062
mp 6715 1990 7063
intro 7064
dne 7065
mp 3552 1990 7066
intro 7067
gen 7068
mp 271 1990 7069
intro 7070
dne 7071
intro 7072
intro 7073
gen 7074
gen 7075
gen 7076
mp 1568 6711 7077
intro 7078
mp 1543 1990 1990
intro 7080
intro 7081
mp 1545 1990 7082
intro 7083
dne 7084
mp 298 1990 1990
intro 7086
intro 7087
mp 1542 7085 7088
intro 7089
dne 7090
mp 298 1990 7091
mp 1545 1990 5540
intro 7093
dne 7094
mp 446 1990 7095
imp 527 446
imp 398 7097
all 7098
imp 7099 89
imp 3644 7100
imp 7101 89
imp 7102 89
imp 3765 7103
mp 7102 1990 1990
intro 7105
intro 7106
mp 7104 1990 7107
intro 7108
dne 7109
mp 7099 1990 1990
intro 7111
intro 7112
mp 7101 7110 7113
intro 7114
dne 7115
spec 7098 1 7116
mp 527 7117 1990
mp 446 7118 1990
intro 7119
intro 7120
gen 7121
mp 1549 7096 7122
intro 7123
mp 1552 7092 7124
intro 7125
intro 7126
gen 7127
gen 7128
gen 7129
mp 1559 7079 7130
intro 7131
imp 1514 89
all 7133
imp 7134 89
imp 4890 89
all 7136
imp 7137 89
spec 7136 1 1990
imp 791 4890
imp 766 4918
all 7141
imp 5013 4944
all 7143
all 7144
spec 1518 127 1990
spec 7145 17 7146
spec 7142 5 7147
spec 7140 1 7148
mp 822 7149 1990
mp 1514 7139 7150
intro 7151
mp 7138 1990 7152
intro 7153
gen 7154
mp 1493 1990 7155
intro 7156
dne 7157
mp 7135 1990 7158
intro 7159
gen 7160
mp 1496 5309 7161
intro 7162
dne 7163
mp 1535 1990 7164
intro 7165
= 5 5
imp 206 7167
+ 59 17
= 7169 17
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
imp 201 7174
imp 7175 89
imp 259 7176
imp 7177 89
imp 7168 7178
imp 7179 89
spec 1533 5 1990
intro 3463
mp 7168 1990 7182
mp 7177 7183 5376
intro 7184
mp 7180 7181 7185
intro 7186
mp 1535 1990 7187
intro 7188
mp 207 7166 7189
intro 7190
dne 7191
gen 7192
gen 7193
mp 1537 7132 7194
intro 7195
= 246 183
imp 7197 89
all 7198
imp 7199 89
imp 201 259
imp 7200 7201
imp 123 259
imp 255 7203
all 7204
spec 140 51 1990
spec 7205 208 7206
spec 7202 17 7207
imp 112 250
spec 190 0 1990
spec 7209 1 7210
mp 112 7211 5303
mp 250 7208 7212
mp 821 1990 4475
intro 7214
dne 7215
mp 453 7213 7216
mp 523 2249 7217
mp 2244 7218 2253
intro 7219
dne 7220
intro 7221
mp 1502 1990 7222
mp 453 1990 7216
spec 1505 5 1990
mp 821 1990 5028
intro 7226
dne 7227
mp 819 7225 7228
intro 7229
mp 1507 7224 7230
intro 7231
intro 7232
mp 1511 7223 7233
intro 7234
intro 7235
gen 7236
gen 7237
gen 7238
gen 7239
mp 1519 7196 7240
intro 7241
spec 367 1 1990
mp 259 7243 1990
imp 807 89
all 7245
imp 7246 89
imp 4806 89
all 7248
imp 7249 89
subst 1399 5 208 1990 3463
= 7 183
imp 7252 89
all 7253
imp 7254 89
* 183 1
+ 7256 5
= 7257 142
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
imp 7255 7262
imp 7263 89
imp 7264 89
all 7265
spec 330 1 1990
spec 329 17 7267
* 313 5
+ 7269 1
= 7270 394
imp 7271 89
imp 2647 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
+ 598 1
= 7281 542
imp 7282 89
imp 2723 7283
imp 7284 89
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
spec 7289 1 1990
imp 616 7259
imp 7293 89
spec 7275 5 1990
mp 616 1990 1990
mp 7258 7296 1990
intro 7297
mp 7294 7295 7298
intro 7299
mp 7277 7292 7300
intro 7301
mp 7291 1990 7302
intro 7303
gen 7304
mp 7260 1990 7305
intro 7306
dne 7307
intro 7308
mp 7261 1990 1990
intro 7310
intro 7311
mp 7263 1990 7312
intro 7313
dne 7314
mp 7261 7309 7315
intro 7316
mp 7255 1990 1990
intro 7318
intro 7319
mp 7263 1990 7320
intro 7321
dne 7322
mp 7255 7317 7323
intro 7324
mp 7264 7325 1990
mp 7280 1990 7326
intro 7327
gen 7328
mp 7266 7268 7329
intro 7330
dne 7331
subst 7250 208 5 7251 7332
mp 7247 1990 7333
intro 7334
gen 7335
mp 211 7244 7336
intro 7337
dne 7338
intro 7339
gen 7340
gen 7341
mp 1500 7242 7342
intro 7343
mp 102 1990 4089
spec 92 1 1990
mp 92 1990 7346
intro 1990
intro 7348
gen 7349
mp 1484 7347 7350
intro 7351
mp 1487 7345 7352
intro 7353
gen 7354
mp 1491 7344 7355
intro 7356
spec 229 1 1990
spec 228 0 7358
mp 1479 7359 1990
mp 112 7360 5303
intro 7361
gen 7362
mp 1481 7357 7363
intro 7364
spec 3452 1 3453
mp 1120 1990 1990
intro 7367
intro 7368
mp 1210 1990 7369
intro 7370
dne 7371
mp 1120 7366 7372
subst 1205 1 51 1990 5371
mp 3450 7373 7374
intro 7375
spec 1472 1 1990
mp 1471 7377 1990
mp 1203 7376 7378
intro 7379
intro 7380
gen 7381
mp 1476 7365 7382
intro 7383
spec 1466 1 1990
spec 1465 51 7385
mp 1471 7386 1990
mp 97 7387 3785
intro 7388
gen 7389
mp 1473 7384 7390
intro 7391
imp 294 768
imp 136 7393
spec 229 5 1990
spec 7394 1 7395
imp 207 136
imp 1154 7397
spec 1347 5 1990
spec 7398 1 7399
mp 944 7400 1990
mp 207 7401 1990
mp 123 7396 7402
spec 1347 1 1990
spec 1346 5 7404
mp 298 7405 1990
mp 1340 7406 1990
mp 219 7403 7407
mp 119 1990 7408
intro 7409
subst 119 0 5 4083 1990
intro 7411
= 48 17
imp 7413 89
all 7414
imp 7415 89
spec 1338 5 1990
subst 446 1 0 1990 1990
mp 7416 7417 7418
mp 781 7412 7419
subst 1205 1 5 7420 5371
mp 119 1990 7421
intro 7422
mp 207 7410 7423
intro 7424
dne 7425
mp 119 1990 7426
intro 7427
subst 768 0 1 5372 1990
intro 7429
spec 1338 1 1990
subst 298 5 0 1990 1990
mp 1337 7431 7432
mp 206 7430 7433
mp 119 1990 7434
intro 7435
mp 1340 7428 7436
intro 7437
dne 7438
intro 7439
intro 7440
gen 7441
gen 7442
mp 1467 7392 7443
intro 7444
spec 1453 1 1990
mp 1450 1990 1990
intro 7447
intro 7448
mp 1452 7446 7449
intro 7450
dne 7451
imp 527 89
imp 453 7453
imp 1120 7454
spec 7455 1 1990
mp 1120 7456 1990
mp 409 7457 1990
imp 1154 944
imp 3644 7459
spec 1158 1 1990
spec 1157 5 7461
spec 7460 17 7462
mp 298 7463 1990
mp 3644 7464 1990
mp 446 7458 7465
intro 7466
intro 7467
intro 7468
gen 7469
mp 1445 7367 7470
intro 7471
mp 1448 7452 7472
intro 7473
mp 1417 1990 1990
intro 7475
intro 7476
mp 1456 1990 7477
intro 7478
dne 7479
mp 1417 7474 7480
intro 7481
mp 1456 1990 7088
intro 7483
dne 7484
mp 298 7482 7485
intro 7486
mp 1457 1990 1990
intro 7488
intro 7489
mp 1459 1990 7490
intro 7491
dne 7492
mp 1457 7487 7493
intro 7494
mp 1459 1990 7369
intro 7496
dne 7497
mp 1120 7495 7498
intro 7499
mp 1460 7500 1990
intro 7501
gen 7502
gen 7503
mp 1463 7445 7504
intro 7505
mp 1120 1990 7372
spec 1225 1 1990
spec 1224 5 7508
mp 298 7509 1990
mp 1120 7510 1990
mp 409 7511 1990
mp 1405 7512 1990
intro 7513
intro 7514
intro 7515
gen 7516
mp 1445 7507 7517
intro 7518
intro 7519
mp 1449 1990 7520
spec 1359 1 1990
mp 1120 7522 1990
mp 1212 7523 1990
spec 1429 1 1990
mp 1120 7525 1990
mp 409 7526 1990
mp 298 7527 1990
intro 7528
mp 409 1990 1990
intro 7530
intro 7531
mp 1350 1990 7532
intro 7533
dne 7534
mp 409 7529 7535
intro 7536
mp 1350 1990 7369
intro 7538
dne 7539
mp 1120 7537 7540
intro 7541
mp 1351 1990 1990
intro 7543
intro 7544
mp 1353 1990 7545
intro 7546
dne 7547
mp 1351 7542 7548
intro 7549
mp 1353 1990 7088
intro 7551
dne 7552
mp 298 7550 7553
intro 7554
mp 1354 7555 1990
mp 89 1990 7556
intro 7557
gen 7558
mp 1356 7524 7559
intro 7560
dne 7561
intro 7562
dne 7563
intro 7564
mp 1445 1990 1990
intro 7566
intro 7567
mp 1447 1990 7568
intro 7569
dne 7570
mp 1445 7565 7571
intro 7572
mp 1447 1990 7369
intro 7574
dne 7575
mp 1120 7573 7576
intro 7577
mp 1448 7578 1990
intro 7579
mp 1450 7521 7580
intro 7581
gen 7582
mp 1454 7506 7583
intro 7584
mp 1427 1990 3470
spec 1224 17 7508
mp 446 7587 1990
mp 1120 7588 1990
mp 453 7589 1990
all 7455
= 695 1361
imp 7592 89
all 7593
imp 7594 89
= 592 369
imp 7596 89
all 7597
imp 7598 89
imp 398 89
imp 409 7600
imp 1120 7601
all 7602
imp 3513 89
imp 7603 7604
imp 7599 7605
imp 1120 7606
imp 3510 7607
spec 1422 17 1990
spec 7608 5 7609
mp 1861 7610 1990
mp 1221 7611 1990
mp 7595 7612 1990
mp 7591 7613 1990
mp 1867 7590 7614
intro 7615
intro 7616
intro 7617
gen 7618
mp 1430 7586 7619
intro 7620
mp 1433 3455 7621
intro 7622
intro 7623
intro 7624
intro 7625
intro 7626
gen 7627
gen 7628
mp 1442 7585 7629
intro 7630
= 246 845
imp 7632 89
all 7633
imp 7634 89
imp 1120 259
imp 7635 7636
spec 7205 845 7206
spec 7637 1 7638
spec 117 51 1990
mp 7635 7639 7640
mp 1120 7641 1990
mp 259 7243 7642
imp 219 7453
imp 1120 7644
all 7645
= 592 1243
imp 7647 89
all 7648
imp 7649 89
imp 219 7600
imp 1120 7651
all 7652
imp 7653 7604
imp 7650 7654
imp 3510 7655
spec 1409 17 1990
spec 7656 1 7657
mp 1861 7658 1990
subst 7599 5 208 1990 1990
mp 1374 7659 7660
imp 786 7600
imp 1120 7662
spec 7663 1 1990
mp 1120 7664 1990
subst 1501 17 6 1990 2252
spec 190 1 1990
spec 189 5 7667
mp 219 7668 1990
subst 201 6 17 7666 7669
mp 453 7665 7670
intro 7671
intro 7672
gen 7673
mp 7646 7661 7674
mp 1867 1990 7675
intro 7676
gen 7677
mp 211 7643 7678
intro 7679
dne 7680
intro 7681
intro 7682
intro 7683
intro 7684
gen 7685
gen 7686
mp 1423 7631 7687
intro 7688
= 1249 142
imp 7690 89
all 7691
imp 7692 89
imp 7650 89
imp 7693 7694
imp 7695 89
imp 7696 123
all 7697
imp 7698 1170
imp 1120 7699
all 7700
imp 7701 89
imp 1221 7702
imp 7703 89
imp 1405 7704
imp 7704 1405
imp 7706 89
imp 7705 7707
spec 1394 5 1990
mp 7706 1990 1990
intro 7710
intro 7711
mp 7708 7709 7712
intro 7713
dne 7714
imp 294 7453
imp 1120 7716
spec 7717 1 1990
mp 1120 7718 1990
imp 3293 89
imp 7720 294
spec 1162 5 1990
spec 7721 1 7722
imp 7696 89
all 7724
spec 1289 17 1990
= 592 142
imp 7727 89
all 7728
imp 7729 89
spec 196 127 1990
* 313 313
+ 7732 1
= 7733 142
imp 7734 89
all 7735
imp 7736 89
= 592 7732
imp 7738 89
all 7739
imp 7740 89
* 591 591
= 2319 7742
imp 7743 89
all 7744
imp 7745 89
+ 7742 1
= 7747 5
imp 7748 89
all 7749
imp 7750 89
imp 7751 2845
imp 7746 7752
= 2649 17
imp 7754 89
all 7755
imp 7756 89
= 2649 5
imp 7758 89
all 7759
imp 7760 89
imp 123 7761
imp 7757 7762
all 7763
* 183 183
spec 140 313 1990
spec 7764 7765 7766
spec 7753 127 7767
mp 7741 7768 1990
= 7733 369
imp 7770 89
all 7771
imp 7772 89
= 7747 1361
imp 7774 89
all 7775
imp 7776 89
= 1362 5
imp 7778 89
all 7779
imp 7780 89
imp 7781 7751
imp 7777 7782
* 593 593
+ 7784 1
= 7785 17
imp 7786 89
all 7787
imp 7788 89
= 7785 5
imp 7790 89
all 7791
imp 7792 89
imp 123 7793
imp 7789 7794
all 7795
* 1 1
spec 140 7765 1990
spec 7796 7797 7798
spec 7783 127 7799
= 592 17
imp 7801 89
all 7802
imp 7803 89
= 592 5
imp 7805 89
all 7806
imp 7807 89
= 7747 69
imp 7809 89
all 7810
imp 7811 89
imp 7808 7812
imp 7804 7813
= 2319 127
imp 7815 89
all 7816
imp 7817 89
* 593 17
+ 7819 1
= 7820 163
imp 7821 89
all 7822
imp 7823 89
imp 123 7824
imp 7818 7825
all 7826
= 2649 127
imp 7828 89
all 7829
imp 7830 89
* 2648 17
+ 7832 1
= 7833 163
imp 7834 89
all 7835
imp 7836 89
imp 123 7837
imp 7831 7838
all 7839
all 7840
spec 172 183 1990
spec 7841 1 7842
spec 7827 183 7843
spec 7814 1 7844
imp 136 7808
imp 1294 7846
= 2319 17
imp 7848 89
all 7849
imp 7850 89
imp 123 2845
imp 7851 7852
all 7853
spec 140 183 1990
spec 7854 5 7855
spec 7847 1 7856
mp 3289 7857 1990
= 1249 394
imp 7859 89
all 7860
imp 7861 89
= 2319 1243
imp 7863 89
all 7864
imp 7865 89
imp 7866 89
imp 7862 7867
imp 7868 89
imp 7869 136
spec 7870 1 1990
mp 7696 7871 1990
mp 123 7858 7872
mp 3293 7845 7873
mp 3293 7874 7873
mp 7773 7800 7875
mp 7693 1990 1990
intro 7877
intro 7878
mp 7695 1990 7879
intro 7880
dne 7881
mp 7693 7876 7882
mp 7737 7769 7883
mp 7730 7731 7884
mp 89 1990 7885
intro 7886
gen 7887
mp 7725 7726 7888
intro 7889
dne 7890
intro 7891
mp 1160 7723 7892
mp 219 7719 7893
mp 446 7894 1990
intro 7895
intro 7896
intro 7897
gen 7898
mp 7701 3455 7899
intro 7900
mp 7704 7715 7901
intro 7902
intro 7903
intro 7904
gen 7905
gen 7906
mp 1410 7689 7907
intro 7908
imp 1377 89
all 7910
spec 1289 5 1990
imp 3293 1212
imp 1861 7913
imp 1154 7914
spec 1225 5 1990
spec 7915 17 7916
mp 3644 7917 1990
mp 1221 7918 1990
= 695 183
imp 7920 89
all 7921
imp 7922 89
imp 201 3293
imp 7923 7924
imp 123 7808
imp 7804 7926
all 7927
spec 140 6 1990
spec 7928 208 7929
spec 7925 17 7930
= 695 6
imp 7932 89
all 7933
imp 7934 89
imp 136 7935
spec 190 5 1990
spec 7936 1 7937
imp 7696 136
spec 7939 1 1990
mp 1377 7940 1990
mp 123 7938 7941
mp 188 7931 7942
imp 7696 786
spec 1319 17 1990
mp 1861 1990 1990
intro 7946
intro 7947
mp 1866 1990 7948
intro 7949
dne 7950
mp 1861 7945 7951
spec 7944 1 7952
mp 1377 7953 1990
mp 453 7943 7954
mp 4853 7919 7955
mp 1867 7956 1990
mp 89 1990 7957
intro 7958
gen 7959
mp 7911 7912 7960
intro 7961
dne 7962
intro 7963
intro 7964
intro 7965
gen 7966
mp 1386 7507 7967
intro 7968
intro 7969
mp 1390 1990 7970
imp 7869 123
all 7972
imp 7973 7453
imp 1120 7974
spec 7975 1 1990
imp 3451 1120
imp 259 7977
spec 225 51 1990
spec 7978 1 7979
spec 1343 1 1990
spec 1342 17 7981
= 64 17
spec 444 5 1990
subst 3030 59 17 1990 3548
mp 7983 7984 7985
intro 7986
mp 446 7982 7987
spec 7637 17 7638
mp 7635 7989 7640
mp 1861 7990 1990
mp 523 2249 7991
mp 2244 7992 2253
intro 7993
mp 1760 7988 7994
mp 206 7995 5305
intro 7996
mp 2246 5304 7997
mp 259 7980 7998
imp 3293 769
spec 204 5 1990
spec 8000 17 8001
mp 4853 8002 1990
spec 53 5 1990
subst 1424 51 1 7374 8004
subst 3541 59 5 8005 3547
subst 768 59 17 1990 8006
mp 1714 8003 8007
intro 8008
refl 51
law 8010
subst 1203 51 1 1990 8011
mp 1203 8009 8012
intro 8013
mp 3451 7999 8014
mp 1120 7976 8015
= 1362 142
imp 8017 89
all 8018
imp 8019 89
* 127 127
+ 8021 1
= 8022 394
imp 8023 89
all 8024
imp 8025 89
imp 8026 7870
= 1362 542
imp 8028 89
all 8029
imp 8030 89
= 1249 542
imp 8032 89
all 8033
imp 8034 89
= 2649 1243
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
imp 8035 8040
imp 8041 89
imp 8042 123
imp 8031 8043
all 8044
spec 1381 127 1990
spec 8045 5 8046
spec 8027 1 8047
all 789
imp 8049 89
= 1362 378
imp 8051 89
all 8052
imp 8053 89
= 8022 751
imp 8055 89
all 8056
imp 8057 89
= 4992 5
imp 8059 89
all 8060
imp 8061 89
= 8022 5
imp 8063 89
all 8064
imp 8065 89
imp 8062 8066
imp 8058 8067
* 142 142
+ 8069 1
= 8070 17
imp 8071 89
all 8072
imp 8073 89
= 8070 5
imp 8075 89
all 8076
imp 8077 89
imp 123 8078
imp 8074 8079
all 8080
spec 140 369 1990
spec 8081 69 8082
spec 8068 127 8083
= 128 142
imp 8085 89
all 8086
imp 8087 89
= 8022 761
imp 8089 89
all 8090
imp 8091 89
imp 136 8092
imp 8088 8093
= 143 394
imp 8095 89
all 8096
imp 8097 89
= 162 1586
imp 8099 89
all 8100
imp 8101 89
imp 123 8102
imp 8098 8103
all 8104
= 2837 127
imp 8106 89
all 8107
imp 8108 89
= 4894 163
imp 8110 89
all 8111
imp 8112 89
imp 123 8113
imp 8109 8114
all 8115
all 8116
spec 172 5 1990
spec 8117 17 8118
spec 8105 5 8119
spec 8094 5 8120
imp 132 89
imp 665 89
imp 8123 393
spec 221 17 1990
spec 8124 5 8125
mp 8122 8126 1990
mp 405 8121 8127
mp 4335 8128 4357
mp 8054 8084 8129
= 69 127
imp 5044 8062
spec 125 69 1990
spec 8132 127 8133
mp 8131 8134 1990
mp 8050 8130 8135
mp 8020 8048 8136
mp 7696 8137 1990
intro 8138
gen 8139
mp 7698 8016 8140
mp 446 8141 7987
mp 89 1990 8142
intro 8143
all 7939
spec 7975 5 1990
mp 1221 8146 1990
= 8022 142
imp 8148 89
all 8149
imp 8150 89
= 8070 394
imp 8152 89
all 8153
imp 8154 89
imp 7869 665
imp 8155 8156
spec 8045 17 8046
spec 8157 1 8158
= 8022 378
imp 8160 89
all 8161
imp 8162 89
= 8070 751
imp 8164 89
all 8165
imp 8166 89
imp 8062 8078
imp 8167 8168
* 394 394
+ 8170 1
= 8171 17
imp 8172 89
all 8173
imp 8174 89
= 8171 5
imp 8176 89
all 8177
imp 8178 89
imp 123 8179
imp 8175 8180
all 8181
spec 140 1361 1990
spec 8182 69 8183
spec 8169 127 8184
= 143 142
imp 8186 89
all 8187
imp 8188 89
= 8070 761
imp 8190 89
all 8191
imp 8192 89
imp 665 8193
imp 8189 8194
= 4894 1586
imp 8196 89
all 8197
imp 8198 89
imp 123 8199
imp 6936 8200
all 8201
= 2852 127
imp 8203 89
all 8204
imp 8205 89
= 6878 163
imp 8207 89
all 8208
imp 8209 89
imp 123 8210
imp 8206 8211
all 8212
all 8213
spec 172 17 1990
spec 8214 17 8215
spec 8202 17 8216
spec 8195 5 8217
mp 2387 8218 2389
mp 132 8219 1990
mp 8163 8185 8220
mp 8050 8221 8135
mp 8151 8159 8222
mp 7696 8223 1990
intro 8224
gen 8225
mp 8145 8147 8226
mp 3644 8227 1990
mp 89 1990 8228
intro 8229
mp 215 8144 8230
intro 8231
dne 8232
mp 89 1990 8233
intro 8234
gen 8235
mp 297 1990 8236
intro 8237
dne 8238
intro 8239
mp 409 8240 7535
intro 8241
mp 1120 8242 7540
intro 8243
mp 1351 8244 7548
intro 8245
mp 298 8246 7553
intro 8247
mp 1354 8248 1990
mp 89 1990 8249
intro 8250
gen 8251
mp 1356 7524 8252
intro 8253
dne 8254
intro 8255
dne 8256
intro 8257
mp 1386 1990 1990
intro 8259
intro 8260
mp 1388 1990 8261
intro 8262
dne 8263
mp 1386 8258 8264
intro 8265
mp 1388 1990 7369
intro 8267
dne 8268
mp 1120 8266 8269
intro 8270
mp 1389 8271 1990
intro 8272
mp 1391 7971 8273
intro 8274
gen 8275
mp 1395 7909 8276
intro 8277
spec 1162 1 1990
spec 1161 5 8279
= 695 127
imp 8281 89
all 8282
imp 8283 89
spec 196 17 1990
+ 1243 1
= 8286 127
imp 8287 89
all 8288
imp 8289 89
= 592 7765
imp 8291 89
all 8292
imp 8293 89
+ 7765 1
= 8295 5
imp 8296 89
all 8297
imp 8298 89
imp 8299 7808
imp 8294 8300
* 208 208
spec 7854 8302 7855
spec 8301 17 8303
mp 1374 1990 1990
intro 8305
intro 8306
mp 1376 1990 8307
intro 8308
dne 8309
mp 1374 8304 8310
= 8286 1361
imp 8312 89
all 8313
imp 8314 89
= 8295 8021
imp 8316 89
all 8317
imp 8318 89
imp 8066 8299
imp 8319 8320
= 7733 17
imp 8322 89
all 8323
imp 8324 89
= 7733 5
imp 8326 89
all 8327
imp 8328 89
imp 123 8329
imp 8325 8330
all 8331
spec 140 8302 1990
spec 8332 369 8333
spec 8321 17 8334
= 8295 163
imp 8336 89
all 8337
imp 8338 89
imp 201 8339
imp 4853 8340
= 695 142
imp 8342 89
all 8343
imp 8344 89
* 313 17
+ 8346 1
= 8347 761
imp 8348 89
all 8349
imp 8350 89
imp 123 8351
imp 8345 8352
all 8353
* 591 17
+ 8355 1
= 8356 163
imp 8357 89
all 8358
imp 8359 89
imp 123 8360
imp 1294 8361
all 8362
all 8363
spec 172 208 1990
spec 8364 5 8365
spec 8354 208 8366
spec 8341 5 8367
mp 409 8368 1990
mp 409 8369 1990
mp 8315 8335 8370
mp 1366 8371 1990
mp 8290 8311 8372
mp 8284 8285 8373
intro 8374
mp 1349 8280 8375
intro 8376
intro 8377
gen 8378
gen 8379
gen 8380
mp 1382 8278 8381
intro 8382
spec 1332 1 1990
mp 1120 8384 1990
mp 1212 8385 1990
imp 453 89
imp 1120 8387
imp 8388 89
imp 8389 89
imp 446 8390
imp 8391 89
imp 8392 89
all 8393
imp 8394 89
spec 8393 1 1990
spec 1342 5 7981
mp 298 8397 1990
= 0 5
spec 2247 5 2248
spec 7637 5 7638
mp 7635 8401 7640
mp 1221 8402 1990
mp 255 8400 8403
mp 8399 8404 4083
intro 8405
mp 1340 8398 8406
mp 206 8407 5305
intro 8408
mp 2246 5304 8409
mp 259 7980 8410
mp 1203 1990 8012
intro 8412
mp 3451 8411 8413
mp 1120 1990 8414
spec 225 1 1990
spec 224 5 8416
mp 1340 7406 8406
mp 219 8417 8418
mp 1321 8419 1990
mp 409 8415 8420
intro 8421
mp 1351 7086 8422
intro 8423
mp 1354 8396 8424
intro 8425
intro 8426
mp 1321 1990 1990
intro 8428
intro 8429
mp 1323 1990 8430
intro 8431
dne 8432
mp 1321 8427 8433
intro 8434
mp 1204 1990 1990
intro 8436
intro 8437
mp 1323 1990 8438
intro 8439
dne 8440
mp 1204 8435 8441
intro 8442
mp 1324 1990 1990
intro 8444
intro 8445
mp 1326 1990 8446
intro 8447
dne 8448
mp 1324 8443 8449
intro 8450
mp 1326 1990 7088
intro 8452
dne 8453
mp 298 8451 8454
intro 8455
mp 1327 8456 1990
mp 8395 1990 8457
intro 8458
gen 8459
mp 1329 8386 8460
intro 8461
dne 8462
intro 8463
intro 8464
gen 8465
mp 1360 8383 8466
intro 8467
all 829
imp 8469 89
= 128 163
imp 8471 89
all 8472
imp 8473 89
= 143 161
imp 8475 89
all 8476
imp 8477 89
= 162 5
imp 8479 89
all 8480
imp 8481 89
imp 8482 665
imp 8478 8483
imp 123 2849
imp 6760 8485
all 8486
spec 140 17 1990
spec 8487 70 8488
spec 8484 5 8489
= 143 761
imp 8491 89
all 8492
imp 8493 89
imp 259 8494
spec 289 17 1990
spec 8495 1 8496
mp 259 8497 5308
mp 8474 8490 8498
imp 5747 8482
spec 125 70 1990
spec 8500 5 8501
mp 839 8502 1990
mp 8470 8499 8503
intro 8504
= 163 268
subst 8506 1 0 1990 3753
subst 5747 4826 0 4842 8507
subst 768 70 0 8508 5760
mp 781 1990 8509
intro 8510
mp 207 8505 8511
mp 132 1990 8512
intro 8513
gen 8514
mp 943 1990 8515
intro 8516
dne 8517
intro 8518
intro 8519
gen 8520
gen 8521
mp 1348 8468 8522
intro 8523
mp 206 1990 7433
intro 8525
intro 8526
intro 8527
gen 8528
gen 8529
mp 1344 8524 8530
intro 8531
spec 49 1 1990
= 1 5045
refl 48
law 8535
subst 8534 48 5 1990 8536
subst 768 48 0 8533 8537
mp 781 1990 8538
intro 8539
gen 8540
mp 1336 1990 8541
intro 8542
dne 8543
intro 8544
gen 8545
mp 1339 8532 8546
intro 8547
imp 1399 89
imp 8549 89
imp 1204 8550
imp 8551 89
imp 8552 89
imp 446 8553
imp 8554 89
imp 8555 89
all 8556
imp 8557 89
spec 8556 1 1990
mp 1321 8436 1990
intro 8560
mp 1324 7086 8561
intro 8562
mp 1327 8559 8563
intro 8564
mp 8558 1990 8565
intro 8566
dne 8567
intro 8568
intro 8569
gen 8570
mp 1208 7367 8571
intro 8572
mp 1211 1990 8573
intro 8574
dne 8575
intro 8576
intro 8577
gen 8578
mp 1333 8548 8579
intro 8580
imp 1377 453
imp 1861 8582
spec 1316 5 1990
spec 8583 1 8584
mp 1221 8585 1990
mp 1268 8586 1990
intro 8587
gen 8588
intro 8589
gen 8590
mp 1320 8581 8591
intro 8592
imp 302 453
spec 589 5 1990
spec 8594 1 8595
= 184 17
imp 8597 89
all 8598
imp 8599 89
spec 196 5 1990
= 1362 17
imp 8602 89
all 8603
imp 8604 89
= 184 1361
imp 8606 89
all 8607
imp 8608 89
= 695 8021
imp 8610 89
all 8611
imp 8612 89
imp 8066 3293
imp 8613 8614
spec 7928 369 7929
spec 8615 5 8616
spec 1312 5 1990
mp 1221 8618 1990
mp 8609 8617 8619
= 1362 369
imp 8621 89
all 8622
imp 8623 89
= 8022 1361
imp 8625 89
all 8626
imp 8627 89
imp 7781 8066
imp 8628 8629
spec 8081 7797 8082
spec 8630 5 8631
= 8022 69
imp 8633 89
all 8634
imp 8635 89
imp 136 8636
imp 132 8637
spec 8117 1 8118
spec 170 5 8639
spec 8638 1 8640
mp 123 8641 1990
mp 123 8642 1990
mp 8624 8632 8643
mp 1261 1990 1990
intro 8645
intro 8646
mp 1267 1990 8647
intro 8648
dne 8649
mp 1261 8644 8650
mp 8605 8620 8651
mp 8600 8601 8652
intro 8653
mp 215 8596 8654
intro 8655
intro 8656
gen 8657
gen 8658
mp 1317 8593 8659
intro 8660
s 2131
+ 8662 1
= 8663 369
imp 8664 89
all 8665
imp 8666 89
= 7 8662
imp 8668 89
all 8669
imp 8670 89
* 51 17
s 8672
= 184 8673
imp 8674 89
all 8675
imp 8676 89
+ 8673 1
= 8678 5
imp 8679 89
all 8680
imp 8681 89
imp 8682 201
imp 8677 8683
s 55
spec 3296 8685 3297
spec 8684 7797 8686
= 208 8685
= 6 1
imp 8689 201
spec 125 208 1990
spec 8690 8685 8691
= 1 8662
= 8662 1
spec 15 1 1990
spec 14 51 8695
+ 5 51
= 1 8697
= 8697 1
s 2075
s 5762
= 8701 208
add0 1
law 8703
refl 8700
law 8705
subst 8702 2075 1 8704 8706
addS 1 0
law 8708
subst 8699 8700 208 8707 8709
refl 2188
law 8711
subst 8698 2188 208 8710 8712
= 8662 208
spec 56 1 1990
refl 8685
law 8716
subst 8714 55 1 8715 8717
subst 8694 208 2188 8713 8718
subst 8694 2188 246 8696 8719
subst 8693 8685 246 8720 8717
subst 8689 2188 246 8696 8713
subst 8689 246 8685 8721 8722
mp 8688 8692 8723
mp 8671 8687 8724
= 8678 1361
imp 8726 89
all 8727
imp 8728 89
imp 7781 8682
imp 8729 8730
* 51 127
s 8732
+ 8733 1
= 8734 17
imp 8735 89
all 8736
imp 8737 89
= 8734 5
imp 8739 89
all 8740
imp 8741 89
imp 123 8742
imp 8738 8743
all 8744
spec 140 8685 1990
spec 8745 7797 8746
spec 8731 7797 8747
= 8678 69
imp 8749 89
all 8750
imp 8751 89
imp 123 8752
imp 255 8753
imp 1221 8754
= 8678 163
imp 8756 89
all 8757
imp 8758 89
imp 123 8759
imp 255 8760
imp 1861 8761
all 8762
all 8763
spec 1306 51 1990
spec 8764 1 8765
spec 8763 1 8766
spec 8755 1 8767
mp 1120 8768 1990
mp 259 8769 7642
spec 107 1 1990
mp 107 8770 8771
mp 8667 8748 8772
= 7797 7797
= 369 1
imp 8775 7781
spec 125 7797 1990
spec 8776 7797 8777
refl 7797
law 8779
mp 8774 8778 8780
mp 1253 8773 8781
mp 8667 8725 8782
intro 8783
gen 8784
mp 1313 8661 8785
intro 8786
= 1296 8355
imp 8788 89
all 8789
imp 8790 89
s 4119
+ 8792 1
* 593 127
= 8793 8794
imp 8795 89
all 8796
imp 8797 89
+ 8794 1
= 8799 5
imp 8800 89
all 8801
imp 8802 89
= 8793 5
imp 8804 89
all 8805
imp 8806 89
imp 8803 8807
imp 8798 8808
* 542 142
s 8810
+ 8811 1
= 8812 17
imp 8813 89
all 8814
imp 8815 89
= 8812 5
imp 8817 89
all 8818
imp 8819 89
imp 123 8820
imp 8816 8821
all 8822
s 163
spec 140 8824 1990
spec 8823 7269 8825
spec 8809 70 8826
+ 161 51
+ 8828 1
= 8829 8355
imp 8830 89
all 8831
imp 8832 89
= 1296 8828
imp 8834 89
all 8835
imp 8836 89
+ 4119 51
= 8793 8838
imp 8839 89
all 8840
imp 8841 89
+ 8838 1
= 8843 5
imp 8844 89
all 8845
imp 8846 89
imp 8847 8807
imp 8842 8848
+ 163 51
spec 8823 8850 8825
spec 8849 7269 8851
= 8824 8850
= 1295 1
imp 8854 8807
spec 125 8824 1990
spec 8855 8850 8856
+ 51 2272
= 1 8828
= 8828 1
+ 2272 51
+ 945 1
+ 1 945
= 8862 8863
spec 15 2272 1990
spec 8864 51 8865
= 8828 2188
refl 8850
law 8868
subst 8867 163 2272 2277 8869
subst 8860 8861 8858 8866 8870
subst 8859 8850 8858 8871 8869
+ 945 51
= 1 8873
= 8873 1
+ 2272 0
s 8876
+ 945 0
s 8878
= 8879 208
add0 2272
law 8881
refl 8877
law 8883
subst 8880 8876 2272 8882 8884
addS 2272 0
law 8886
subst 8875 8877 3153 8885 8887
refl 8861
law 8889
subst 8874 8861 3153 8888 8890
= 1295 208
refl 8824
law 8893
subst 8892 163 2272 2277 8894
subst 8854 3153 8861 8891 8895
subst 8854 8861 8858 8866 8896
subst 8854 8858 8850 8872 8897
mp 8853 8857 8898
mp 8837 8852 8899
+ 161 17
+ 8901 1
= 8902 8355
imp 8903 89
all 8904
imp 8905 89
= 8829 8901
imp 8907 89
all 8908
imp 8909 89
+ 4119 127
= 8843 8911
imp 8912 89
all 8913
imp 8914 89
+ 8911 1
= 8916 5
imp 8917 89
all 8918
imp 8919 89
imp 8920 8847
imp 8915 8921
+ 8810 51
+ 8923 1
= 8924 17
imp 8925 89
all 8926
imp 8927 89
= 8924 5
imp 8929 89
all 8930
imp 8931 89
imp 123 8932
imp 8928 8933
all 8934
+ 163 5
spec 140 8850 1990
spec 8935 8936 8937
spec 8922 7269 8938
= 162 161
imp 8940 89
all 8941
imp 8942 89
+ 4119 1
= 8944 4119
imp 8945 89
all 8946
imp 8947 89
+ 4119 5
= 8843 8949
imp 8950 89
all 8951
imp 8952 89
imp 259 8953
imp 8948 8954
+ 8810 1
= 8956 8810
imp 8957 89
all 8958
imp 8959 89
+ 8810 17
+ 8961 1
+ 8810 5
= 8962 8963
imp 8964 89
all 8965
imp 8966 89
imp 123 8967
imp 8960 8968
all 8969
* 549 394
+ 8971 1
= 8972 127
imp 8973 89
all 8974
imp 8975 89
+ 8971 17
+ 8977 1
= 8978 150
imp 8979 89
all 8980
imp 8981 89
imp 123 8982
imp 8976 8983
all 8984
all 8985
spec 159 163 1990
spec 8986 163 8987
spec 8970 51 8988
spec 8955 5 8989
spec 107 163 1990
mp 8943 8990 8991
mp 255 8992 1990
mp 8910 8939 8993
= 8936 7269
= 8901 1
imp 8996 8920
spec 125 8936 1990
spec 8997 7269 8998
+ 5 2272
= 1 8355
= 8355 1
+ 51 127
* 9003 5
+ 51 142
* 9005 17
= 9006 1
+ 2131 163
+ 8672 161
= 9009 1
+ 5 163
+ 17 161
= 9012 25
refl 9011
law 9014
subst 9013 163 2272 2277 9015
+ 1 161
= 9009 9017
spec 56 5 1990
refl 9008
law 9020
subst 9018 2131 5 9019 9021
subst 9010 9011 9000 9016 9022
* 9005 1
+ 55 1620
= 9024 9025
spec 2154 127 2155
spec 9026 5 9027
subst 9007 9008 9000 9023 9028
= 8355 3542
= 591 1
+ 127 51
spec 5847 51 5848
+ 142 51
= 1 9034
= 9034 1
s 4837
+ 142 0
s 9038
= 9039 208
refl 9037
law 9041
subst 9040 4837 127 4839 9042
addS 127 0
law 9044
subst 9036 9037 313 9043 9045
refl 9032
law 9047
subst 9035 9032 313 9046 9048
subst 9031 9032 9003 9033 9049
refl 7269
law 9051
subst 9030 313 9003 9050 9052
subst 9002 9004 9000 9029 9053
subst 9001 7269 9000 9054 9052
+ 2272 5
spec 8864 5 8865
= 8901 42
refl 8936
law 9059
subst 9058 163 2272 2277 9060
subst 8996 9056 9000 9057 9061
subst 8996 9000 7269 9055 9062
mp 8995 8999 9063
mp 8906 8994 9064
mp 8833 8900 9065
mp 8791 8827 9066
= 2319 142
imp 9068 89
all 9069
imp 9070 89
= 8799 761
imp 9072 89
all 9073
imp 9074 89
imp 136 9075
imp 9071 9076
= 2649 394
imp 9078 89
all 9079
imp 9080 89
= 7833 1586
imp 9082 89
all 9083
imp 9084 89
imp 123 9085
imp 9081 9086
all 9087
= 2725 127
imp 9089 89
all 9090
imp 9091 89
* 2724 17
+ 9093 1
= 9094 163
imp 9095 89
all 9096
imp 9097 89
imp 123 9098
imp 9092 9099
all 9100
all 9101
spec 172 313 1990
spec 9102 17 9103
spec 9088 5 9104
spec 9077 1 9105
mp 1294 9106 1990
mp 123 9107 1990
mp 8360 9067 9108
intro 9109
intro 9110
intro 9111
gen 9112
gen 9113
gen 9114
gen 9115
mp 1307 8787 9116
intro 9117
= 1249 183
imp 9119 89
all 9120
imp 9121 89
+ 2395 1
= 9123 1243
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
imp 9122 9128
imp 9129 89
imp 9130 89
all 9131
imp 9132 89
imp 1289 9133
all 9134
= 1249 0
imp 9136 89
all 9137
imp 9138 89
= 246 1243
imp 9140 89
all 9141
imp 9142 89
imp 9143 89
imp 9139 9144
imp 9145 89
imp 9146 89
all 9147
imp 9148 89
ind 1289
spec 9147 0 1990
mp 1240 9151 1990
intro 9152
mp 9149 9150 9153
= 1249 591
imp 9155 89
all 9156
imp 9157 89
+ 2976 1
= 9159 1243
imp 9160 89
all 9161
imp 9162 89
imp 9163 89
imp 9158 9164
imp 9165 89
imp 9166 89
all 9167
imp 9168 89
imp 1377 9169
spec 1285 5 1990
spec 9170 1 9171
mp 1268 9172 1990
mp 1283 1990 9173
intro 9174
gen 9175
mp 1288 1990 9176
intro 9177
dne 9178
intro 9179
gen 9180
mp 9135 9154 9181
mp 1290 9118 9182
intro 9183
= 8286 183
imp 9185 89
all 9186
imp 9187 89
s 6
* 9189 9189
= 9123 9190
imp 9191 89
all 9192
imp 9193 89
imp 9194 89
imp 9188 9195
imp 9196 89
spec 1281 208 1990
* 2395 2395
= 7 9199
imp 9200 89
all 9201
imp 9202 89
imp 9203 89
imp 8299 9204
imp 9205 89
= 8 7765
imp 9207 89
all 9208
imp 9209 89
= 1243 1
imp 9210 9211
imp 8299 9212
spec 229 8302 1990
spec 9213 6 9214
= 1273 5
imp 9216 89
all 9217
imp 9218 89
imp 9219 89
= 8 313
imp 9221 89
all 9222
imp 9223 89
imp 9220 9224
spec 1162 6 1990
spec 9225 8302 9226
mp 9128 9227 1990
mp 9188 9215 9228
mp 1265 1990 1990
intro 9230
intro 9231
mp 1267 1990 9232
intro 9233
dne 9234
mp 1265 9229 9235
spec 1256 208 1990
subst 9206 8302 6 9236 9237
mp 9197 9198 9238
intro 9239
mp 1283 1990 9240
intro 9241
spec 1281 1 1990
= 25 183
imp 9244 89
all 9245
imp 9246 89
imp 136 7781
imp 1366 9248
= 8022 17
imp 9250 89
all 9251
imp 9252 89
imp 123 8066
imp 9253 9254
all 9255
spec 140 7797 1990
spec 9256 5 9257
spec 9249 6 9258
mp 1261 9259 8650
spec 117 5 1990
mp 9247 9260 9261
mp 9122 1990 9262
mp 9127 9263 1990
intro 9264
mp 9130 9243 9265
intro 9266
mp 1283 1990 9267
intro 9268
mp 9128 9242 9269
intro 9270
dne 9271
intro 9272
gen 9273
gen 9274
mp 1286 9184 9275
intro 9276
spec 107 7797 1990
mp 1253 1990 9278
spec 1247 1 1990
mp 1247 9279 9280
intro 9281
gen 9282
mp 1257 9277 9283
intro 9284
s 7797
+ 1 1
+ 9286 9287
= 9288 8302
spec 1245 9287 1990
+ 5 5
+ 1241 9291
= 9292 1
+ 1 7797
+ 1 9294
+ 51 9295
= 1 1243
* 246 246
* 2099 2099
= 9299 1
+ 246 9294
spec 2103 1 2104
spec 2102 9294 9302
* 1 246
+ 2127 9304
* 51 2099
* 5 2099
+ 9306 9307
= 9308 1
+ 246 9304
+ 2099 9307
= 9311 2100
= 9307 1
+ 52 7797
* 5 51
+ 9315 369
+ 1 369
= 9316 9317
spec 53 1 1990
refl 9314
law 9320
subst 9318 52 1 9319 9321
* 5 246
+ 9315 59
= 9323 9324
spec 74 1 1990
spec 73 51 9326
spec 9325 1 9327
subst 9313 9314 9294 9322 9328
refl 9310
law 9330
subst 9312 9304 9294 9329 9331
+ 1 9307
= 9308 9333
= 9306 1
+ 1233 2131
= 9336 1
+ 51 55
+ 51 2131
= 9339 246
refl 9338
law 9341
subst 9340 55 1 8715 9342
+ 1 2131
= 9336 9344
refl 2128
law 9346
subst 9345 1233 51 2117 9347
subst 9337 9338 246 9343 9348
spec 2129 1 2136
subst 9335 2128 246 9349 9350
refl 9305
law 9352
subst 9334 2127 246 9351 9353
subst 9309 9310 9301 9332 9354
spec 2154 1 2155
spec 2153 246 9356
subst 9300 9305 9301 9355 9357
subst 9300 9301 9296 9303 9358
* 246 208
* 2099 6
= 9361 2151
refl 9360
law 9363
subst 9362 208 246 8722 9364
* 1 6
= 1243 9366
refl 8302
law 9368
subst 9367 208 246 8722 9369
subst 9211 9360 9298 9365 9370
subst 9211 9298 9296 9359 9371
subst 9297 8302 9296 9372 9369
+ 51 7797
+ 9374 9287
+ 51 369
+ 9376 9291
= 9377 1
+ 7797 9287
+ 51 9379
+ 369 9291
+ 51 9381
= 9382 246
= 9381 1
+ 7797 1
+ 1 9385
+ 369 5
+ 5 9387
= 9388 8
= 1249 9317
spec 15 7797 1990
spec 9390 1 9391
refl 9386
law 9393
subst 9389 9385 9294 9392 9394
+ 369 8
+ 5 1249
= 9396 9397
+ 1361 8
+ 5 1362
= 9399 9400
all 9401
spec 34 7797 1990
spec 9402 1 9403
spec 9398 1 9404
subst 9384 9386 9295 9395 9405
refl 9380
law 9407
subst 9383 9379 9295 9406 9408
+ 9376 1
+ 51 1249
= 9410 9411
spec 2103 7797 2104
spec 9412 9287 9413
subst 9378 9380 9296 9409 9414
+ 1 9291
= 9292 9416
= 1241 1
+ 7797 51
spec 9390 51 9391
+ 369 51
= 1 9421
= 9421 1
+ 7797 0
s 9424
+ 369 0
s 9426
= 9427 208
add0 7797
law 9429
refl 9425
law 9431
subst 9428 9424 7797 9430 9432
addS 7797 0
law 9434
subst 9423 9425 9286 9433 9435
refl 9419
law 9437
subst 9422 9419 9286 9436 9438
subst 9418 9419 9374 9420 9439
refl 9288
law 9441
subst 9417 9286 9374 9440 9442
subst 9293 9375 9296 9415 9443
subst 9293 9296 8302 9373 9444
mp 9289 9290 9445
intro 9446
gen 9447
mp 1248 9285 9448
intro 9449
+ 1227 0
= 9451 0
spec 1230 0 1990
= 9451 1
+ 0 0
add0 0
law 9456
= 9451 2075
mul0 0
law 9459
refl 9451
law 9461
subst 9458 1227 0 9460 9462
subst 9454 9455 0 9457 9463
mp 9452 9453 9464
intro 9465
mp 1232 1990 9466
= 2055 1233
spec 1235 0 1990
= 2055 1
= 1 1233
refl 1233
law 9472
subst 9471 1233 51 2117 9473
subst 9470 51 1233 9474 2059
mp 9468 9469 9475
intro 9476
mp 1237 9467 9477
intro 9478
mp 1240 9450 9479
intro 9480
= 17 51
imp 9482 89
imp 769 1212
imp 9483 9484
imp 1154 9485
spec 1216 5 1990
spec 9486 1 9487
mp 944 9488 1990
mp 1221 3454 1990
mp 3449 9490 3464
intro 9491
mp 1202 9489 9492
spec 8000 1 8001
mp 201 9494 1990
mp 202 9493 9495
intro 9496
intro 9497
intro 9498
gen 9499
gen 9500
mp 1226 9481 9501
intro 9502
mp 1202 3448 1990
mp 119 1990 9504
intro 9505
intro 9506
intro 9507
intro 9508
gen 9509
gen 9510
mp 1217 9503 9511
intro 9512
imp 1169 89
= 1 1175
imp 9515 89
= 1111 127
imp 9517 89
all 9518
imp 9519 89
imp 944 1115
imp 1185 9521
all 9522
spec 1158 845 1990
spec 9523 1 9524
spec 9522 17 9525
* 845 6
= 9527 1
spec 1113 6 1990
* 845 183
= 9530 1
s 1175
+ 1187 1
= 9533 5
imp 9534 89
all 9535
imp 9536 89
= 8 1187
imp 9538 89
all 9539
imp 9540 89
spec 228 9532 7358
spec 281 9532 4443
mp 1192 9543 1990
mp 9541 9542 9544
= 1175 1
imp 9546 89
+ 1165 1
= 9548 5
imp 9549 89
all 9550
imp 9551 89
* 845 127
+ 9553 51
+ 9554 1
= 9555 5
imp 9556 89
all 9557
imp 9558 89
= 1165 1
imp 9560 89
s 9554
+ 9562 1
= 9563 5
imp 9564 89
all 9565
imp 9566 89
imp 9561 9567
imp 9559 9568
spec 225 1175 1990
spec 9569 1 9570
spec 1161 1175 8279
mp 9514 9572 1990
mp 9552 9571 9573
= 1 1165
refl 1175
law 9576
subst 9575 1175 1 1990 9577
mp 9515 1990 9578
intro 9579
mp 9547 9574 9580
mp 9537 9545 9581
subst 1205 1 9532 9582 5371
+ 51 9291
+ 51 9584
= 1 1187
= 1187 1
+ 9584 51
+ 17 17
+ 51 9589
+ 9590 51
= 9591 1
+ 9291 51
+ 51 9593
+ 9589 51
+ 51 9595
= 9596 246
= 9595 1
+ 5 2099
+ 17 246
+ 51 25
= 9600 9601
+ 127 8
+ 5 128
= 9603 9604
all 9605
spec 34 5 1990
spec 9606 51 9607
spec 9602 5 9608
+ 5 8697
+ 17 51
+ 17 9611
= 9612 25
spec 4965 51 4966
refl 9610
law 9615
subst 9613 8697 2099 9614 9616
+ 9589 1
+ 17 25
= 9618 9619
= 174 9603
all 9621
spec 23 5 1990
spec 9622 5 9623
spec 9620 51 9624
subst 9598 9610 9599 9617 9625
subst 9598 9599 9584 9609 9626
refl 9594
law 9628
subst 9597 9593 9584 9627 9629
+ 9590 1
+ 51 9618
= 9631 9632
spec 2103 9291 2104
spec 9633 51 9634
subst 9592 9594 9585 9630 9635
s 9584
= 1 9591
+ 9584 0
s 9639
+ 9590 0
s 9641
= 9642 208
add0 9584
law 9644
refl 9640
law 9646
subst 9643 9639 9584 9645 9647
addS 9584 0
law 9649
subst 9592 9640 9637 9648 9650
refl 9588
law 9652
subst 9638 9588 9637 9651 9653
= 1187 208
= 1165 2188
= 1164 1
* 2052 5
* 2052 17
= 9659 1
+ 2131 2131
+ 8672 8672
= 9662 1
+ 5 2131
+ 17 8672
= 9665 25
refl 9664
law 9667
subst 9666 2131 5 9019 9668
+ 1 8672
= 9662 9670
refl 9661
law 9672
subst 9671 2131 5 9019 9673
subst 9663 9664 9291 9669 9674
spec 2150 5 2156
subst 9660 9661 9291 9675 9676
= 1164 3542
refl 1174
law 9679
subst 9678 845 2052 2068 9680
subst 9657 9658 9291 9677 9681
subst 9656 1174 9291 9682 9577
subst 9560 9593 9584 9627 9683
refl 9532
law 9685
subst 9655 1175 9584 9684 9686
subst 9587 9637 9588 9654 9687
subst 9587 9588 9585 9636 9688
subst 9586 9532 9585 9689 9686
* 2052 2099
+ 51 17
* 2052 9692
= 9693 1
+ 2099 2099
+ 9692 9692
= 9696 1
+ 51 9599
+ 17 9692
+ 51 9699
= 9700 246
refl 9698
law 9702
subst 9701 9599 9584 9609 9703
+ 9692 1
= 9705 9601
spec 2103 5 2104
spec 9706 2099 9707
subst 9697 9698 9585 9704 9708
+ 9306 9306
* 51 9692
+ 9711 9711
= 9712 1
+ 2099 9306
+ 9692 9711
= 9715 9705
= 9711 1
+ 1233 8672
= 9718 1
+ 51 8672
= 9720 246
refl 9339
law 9722
subst 9721 2131 5 9019 9723
= 9718 9670
refl 9336
law 9726
subst 9725 1233 51 2117 9727
subst 9719 9339 2099 9724 9728
spec 2129 5 2136
subst 9717 9336 2099 9729 9730
refl 9714
law 9732
subst 9716 9306 2099 9731 9733
+ 1 9711
= 9712 9735
refl 9710
law 9737
subst 9736 9306 2099 9731 9738
subst 9713 9714 9695 9734 9739
spec 2150 2099 2156
subst 9694 9710 9695 9740 9741
subst 9694 9695 9585 9709 9742
* 2052 6
* 2052 183
= 9745 2148
= 183 1
= 1 9611
= 9611 1
+ 17 0
s 9750
= 9751 208
refl 8701
law 9753
subst 9752 5762 5 5764 9754
addS 5 0
law 9756
subst 9749 8701 6 9755 9757
refl 8697
law 9759
subst 9748 8697 6 9758 9760
subst 9747 8697 2099 9614 9761
refl 9744
law 9763
subst 9746 6 2099 9762 9764
* 1 183
= 9530 9766
refl 9527
law 9768
subst 9767 845 2052 2068 9769
subst 9531 9744 9691 9765 9770
subst 9531 9691 9585 9743 9771
subst 9531 9585 9532 9690 9772
subst 9531 9532 1 9583 9773
mp 9528 9529 9774
intro 9775
mp 1115 9526 9776
mp 446 9777 1990
mp 9520 1990 9778
intro 9779
mp 1170 1990 9780
intro 9781
subst 1205 1 1175 1990 5371
subst 7453 1175 1 9783 1990
mp 1170 1990 9784
intro 9785
mp 9516 9782 9786
intro 9787
dne 9788
mp 1170 1990 9789
intro 9790
= 7 9554
imp 9792 89
all 9793
imp 9794 89
imp 9795 7453
imp 1120 9796
spec 9797 1 1990
mp 1120 9798 1990
mp 1169 9799 1990
mp 1170 1990 9800
intro 9801
mp 9514 9791 9802
intro 9803
dne 9804
intro 9805
intro 9806
gen 9807
intro 9808
intro 9809
intro 9810
gen 9811
gen 9812
mp 1200 9513 9813
intro 9814
imp 219 89
spec 589 1 1990
spec 588 5 9817
mp 9816 9818 1990
mp 201 1990 9819
intro 9820
dne 9821
intro 9822
gen 9823
gen 9824
mp 1163 9815 9825
intro 9826
= 4265 17
spec 6717 59 1990
* 394 69
= 9830 1
* 3969 5
= 9832 1
= 9832 64
refl 4017
law 9835
subst 9834 761 127 1990 9836
subst 9833 268 17 1990 9837
= 1 9832
* 394 70
= 3970 9840
* 3978 1
* 542 59
= 9842 9843
all 9844
spec 86 142 1990
spec 9845 5 9846
spec 9841 1 9847
subst 9839 4017 4265 9848 9836
subst 9831 4017 17 9838 9849
mp 9828 9829 9850
intro 9851
mp 6719 1990 9852
intro 9853
gen 9854
mp 271 1990 9855
intro 9856
dne 9857
mp 3552 1990 9858
intro 9859
gen 9860
mp 271 1990 9861
intro 9862
dne 9863
intro 9864
intro 9865
gen 9866
gen 9867
gen 9868
mp 1159 9827 9869
intro 9870
spec 107 845 1990
mp 1135 1990 9872
mp 1115 1990 1990
spec 196 1 1990
= 184 845
imp 9876 89
all 9877
imp 9878 89
imp 1120 201
imp 9879 9880
spec 3296 845 3297
spec 9881 1 9882
mp 1139 9883 1990
mp 1120 9884 1990
mp 195 9875 9885
intro 9886
dne 9887
intro 9888
intro 9889
gen 9890
mp 1142 9874 9891
intro 9892
mp 1145 9873 9893
intro 9894
intro 9895
gen 9896
mp 1150 9871 9897
intro 9898
= 8 845
imp 9900 89
all 9901
imp 9902 89
spec 228 845 7358
spec 281 845 4443
mp 1125 9905 1990
mp 9903 9904 9906
mp 1120 9907 1990
subst 1205 1 845 9908 5371
subst 1170 845 1 9909 1990
intro 9910
intro 9911
gen 9912
intro 9913
gen 9914
mp 1131 9899 9915
intro 9916
imp 729 446
imp 1097 9918
all 9919
all 9920
imp 729 9921
all 9922
imp 294 9923
all 9924
imp 558 446
imp 541 9926
all 9927
all 9928
imp 1068 9929
spec 9924 5 1990
mp 4335 9931 4357
spec 9930 1 9932
mp 1041 9933 1990
intro 9934
* 2395 549
s 9936
= 7 9937
imp 9938 89
all 9939
imp 9940 89
* 1 9937
+ 9942 5
= 720 9943
imp 9944 89
all 9945
imp 9946 89
imp 9947 89
imp 9941 9948
imp 9949 89
= 184 591
imp 9951 89
all 9952
imp 9953 89
imp 9954 9918
all 9955
all 9956
imp 9950 9957
all 9958
imp 453 9959
imp 9924 9960
all 9961
= 2 17
imp 9963 89
all 9964
imp 9965 89
= 7 848
imp 9967 89
all 9968
imp 9969 89
+ 853 5
= 549 9971
imp 9972 89
all 9973
imp 9974 89
imp 9975 89
imp 9970 9976
imp 9977 89
= 184 0
imp 9979 89
all 9980
imp 9981 89
imp 9982 9926
all 9983
all 9984
imp 9978 9985
all 9986
imp 9966 9987
ind 9924
= 695 0
imp 9990 89
all 9991
imp 9992 89
imp 112 3293
imp 9993 9994
spec 7928 0 7929
spec 9995 5 9996
mp 9982 9997 1990
spec 112 5 1990
mp 9966 9998 9999
mp 8600 8601 10000
intro 10001
dne 10002
intro 10003
intro 10004
gen 10005
gen 10006
intro 10007
gen 10008
intro 10009
mp 9988 9989 10010
* 593 903
s 10012
= 7 10013
imp 10014 89
all 10015
imp 10016 89
* 1 10013
+ 10018 5
= 949 10019
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
imp 10017 10024
imp 10025 89
imp 10026 89
all 10027
* 183 949
s 10029
= 7 10030
imp 10031 89
all 10032
imp 10033 89
* 1 10030
+ 10035 5
= 956 10036
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
imp 10034 10041
imp 10042 89
imp 10043 89
all 10044
imp 10045 89
= 3040 348
imp 10047 89
all 10048
imp 10049 89
imp 10050 89
imp 337 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
all 10056
spec 365 896 1990
spec 10057 720 10058
spec 10046 127 10059
* 2648 896
s 10061
= 7 10062
imp 10063 89
all 10064
imp 10065 89
* 1 10062
+ 10067 5
= 903 10068
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
imp 10066 10073
imp 10074 89
imp 10075 89
all 10076
spec 2629 142 2642
= 127 394
imp 10079 89
* 3033 949
s 10081
= 2319 10082
imp 10083 89
all 10084
imp 10085 89
* 1 10082
+ 10087 394
= 956 10088
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
imp 10086 10093
imp 10094 89
= 1071 10082
imp 10096 89
all 10097
imp 10098 89
+ 10087 1069
= 956 10100
imp 10101 89
all 10102
imp 10103 89
imp 10104 89
imp 10099 10105
imp 10106 89
s 2724
* 10108 956
s 10109
= 3005 10110
imp 10111 89
all 10112
imp 10113 89
* 1 10110
+ 10115 929
= 3040 10116
imp 10117 89
all 10118
imp 10119 89
imp 10120 89
imp 10114 10121
imp 10122 89
= 7 10110
imp 10124 89
all 10125
imp 10126 89
+ 10115 5
= 3040 10128
imp 10129 89
all 10130
imp 10131 89
imp 10132 89
imp 10127 10133
imp 10134 89
imp 10135 3030
imp 10123 10136
s 2800
* 10138 3040
s 10139
= 184 10140
imp 10141 89
all 10142
imp 10143 89
* 1 10140
+ 10145 17
= 3071 10146
imp 10147 89
all 10148
imp 10149 89
imp 10150 89
imp 10144 10151
imp 10152 89
= 7 10140
imp 10154 89
all 10155
imp 10156 89
+ 10145 5
= 3071 10158
imp 10159 89
all 10160
imp 10161 89
imp 10162 89
imp 10157 10163
imp 10164 89
imp 10165 119
imp 10153 10166
all 10167
* 313 3071
s 10169
= 184 10170
imp 10171 89
all 10172
imp 10173 89
* 1 10170
+ 10175 17
= 3097 10176
imp 10177 89
all 10178
imp 10179 89
imp 10180 89
imp 10174 10181
imp 10182 89
= 7 10170
imp 10184 89
all 10185
imp 10186 89
+ 10175 5
= 3097 10188
imp 10189 89
all 10190
imp 10191 89
imp 10192 89
imp 10187 10193
imp 10194 89
imp 10195 119
imp 10183 10196
all 10197
all 10198
v n16
= 10200 492
imp 10201 89
all 10202
imp 10203 89
imp 10204 89
imp 490 10205
imp 10206 89
= 10200 647
imp 10208 89
all 10209
imp 10210 89
imp 10211 89
imp 646 10212
imp 10213 89
imp 10214 119
imp 10207 10215
all 10216
all 10217
all 10218
spec 660 949 1990
spec 10219 903 10220
spec 10199 593 10221
spec 10168 64 10222
spec 10137 142 10223
* 2648 949
s 10225
= 184 10226
imp 10227 89
all 10228
imp 10229 89
* 1 10226
+ 10231 17
= 956 10232
imp 10233 89
all 10234
imp 10235 89
imp 10236 89
imp 10230 10237
imp 10238 89
= 2649 720
imp 10240 89
all 10241
imp 10242 89
= 2725 896
imp 10244 89
all 10245
imp 10246 89
* 2724 956
s 10248
= 695 10249
imp 10250 89
all 10251
imp 10252 89
* 1 10249
+ 10254 127
= 3040 10255
imp 10256 89
all 10257
imp 10258 89
imp 10259 89
imp 10253 10260
imp 10261 89
* 2724 903
s 10263
= 7 10264
imp 10265 89
all 10266
imp 10267 89
* 1 10264
+ 10269 5
= 949 10270
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
imp 10268 10275
imp 10276 89
= 3154 10110
imp 10278 89
all 10279
imp 10280 89
+ 10115 2272
= 3040 10282
imp 10283 89
all 10284
imp 10285 89
imp 10286 89
imp 10281 10287
imp 10288 89
imp 10277 10289
imp 10262 10290
imp 10247 10291
= 2801 903
imp 10293 89
all 10294
imp 10295 89
* 2800 3040
s 10297
= 184 10298
imp 10299 89
all 10300
imp 10301 89
* 1 10298
+ 10303 17
= 3071 10304
imp 10305 89
all 10306
imp 10307 89
imp 10308 89
imp 10302 10309
imp 10310 89
* 2800 949
s 10312
= 7 10313
imp 10314 89
all 10315
imp 10316 89
* 1 10313
+ 10318 5
= 956 10319
imp 10320 89
all 10321
imp 10322 89
imp 10323 89
imp 10317 10324
imp 10325 89
= 1071 10140
imp 10327 89
all 10328
imp 10329 89
+ 10145 1069
= 3071 10331
imp 10332 89
all 10333
imp 10334 89
imp 10335 89
imp 10330 10336
imp 10337 89
imp 10326 10338
imp 10311 10339
imp 10296 10340
all 10341
= 695 949
imp 10343 89
all 10344
imp 10345 89
* 313 956
s 10347
= 7 10348
imp 10349 89
all 10350
imp 10351 89
* 1 10348
+ 10353 5
= 3040 10354
imp 10355 89
all 10356
imp 10357 89
imp 10358 89
imp 10352 10359
imp 10360 89
* 1072 3071
s 10362
= 1071 10363
imp 10364 89
all 10365
imp 10366 89
* 1 10363
+ 10368 1069
= 3097 10369
imp 10370 89
all 10371
imp 10372 89
imp 10373 89
imp 10367 10374
imp 10375 89
imp 10361 10376
imp 10183 10377
imp 10346 10378
all 10379
all 10380
spec 10381 394 1990
spec 10342 5 10382
spec 10292 1 10383
mp 10243 10384 1990
mp 10239 10385 1990
mp 10075 10386 1990
mp 10107 10224 10387
mp 10095 10388 1990
* 591 896
s 10390
= 695 10391
imp 10392 89
all 10393
imp 10394 89
* 1 10391
+ 10396 127
= 903 10397
imp 10398 89
all 10399
imp 10400 89
imp 10401 89
imp 10395 10402
imp 10403 89
= 592 542
imp 10405 89
all 10406
imp 10407 89
= 2319 549
imp 10409 89
all 10410
imp 10411 89
imp 10026 446
imp 10412 10413
= 184 720
imp 10415 89
all 10416
imp 10417 89
imp 10043 527
imp 10418 10419
all 10420
= 7 10249
imp 10422 89
all 10423
imp 10424 89
+ 10254 5
= 3040 10426
imp 10427 89
all 10428
imp 10429 89
imp 10430 89
imp 10425 10431
imp 10432 89
* 183 956
s 10434
= 7 10435
imp 10436 89
all 10437
imp 10438 89
* 1 10435
+ 10440 5
= 3040 10441
imp 10442 89
all 10443
imp 10444 89
imp 10445 89
imp 10439 10446
imp 10447 89
imp 10448 446
imp 3377 10449
all 10450
all 10451
imp 10433 10452
= 2852 720
imp 10454 89
all 10455
imp 10456 89
= 2852 2648
imp 10458 89
all 10459
imp 10460 89
= 6465 2724
imp 10462 89
all 10463
imp 10464 89
= 2725 5
imp 10466 89
all 10467
imp 10468 89
= 6465 5
imp 10470 89
all 10471
imp 10472 89
imp 10469 10473
imp 10465 10474
= 6520 17
imp 10476 89
all 10477
imp 10478 89
= 6520 5
imp 10480 89
all 10481
imp 10482 89
imp 123 10483
imp 10479 10484
all 10485
spec 140 394 1990
spec 10486 593 10487
spec 10475 549 10488
spec 117 394 1990
mp 10461 10489 10490
mp 10243 10491 1990
mp 10457 1990 10492
spec 10453 5 10493
mp 10239 10494 1990
spec 10421 127 10495
spec 10414 17 10496
= 143 542
imp 10498 89
all 10499
imp 10500 89
imp 6850 89
imp 10502 2845
imp 2849 10503
spec 225 127 1990
spec 10504 394 10505
= 592 2648
imp 10507 89
all 10508
imp 10509 89
= 2319 6
imp 10511 89
all 10512
imp 10513 89
imp 10514 2849
spec 282 127 1990
spec 10515 394 10516
mp 10510 10517 1990
mp 10501 10506 10518
mp 10080 10519 1990
mp 10408 10497 10520
mp 10404 10521 1990
mp 272 3582 10522
subst 2318 59 64 3545 10523
subst 2318 64 142 10389 10524
mp 1769 1990 10525
intro 10526
= 695 10062
imp 10528 89
all 10529
imp 10530 89
+ 10067 127
= 903 10532
imp 10533 89
all 10534
imp 10535 89
imp 10536 89
imp 10531 10537
imp 10538 89
= 592 10264
imp 10540 89
all 10541
imp 10542 89
+ 10269 142
= 949 10544
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
imp 10543 10549
imp 10550 89
imp 10277 5093
imp 10551 10552
= 184 10313
imp 10554 89
all 10555
imp 10556 89
+ 10318 17
= 956 10558
imp 10559 89
all 10560
imp 10561 89
imp 10562 89
imp 10557 10563
imp 10564 89
imp 10326 119
imp 10565 10566
all 10567
= 184 10348
imp 10569 89
all 10570
imp 10571 89
+ 10353 17
= 3040 10573
imp 10574 89
all 10575
imp 10576 89
imp 10577 89
imp 10572 10578
imp 10579 89
imp 10361 119
imp 10580 10581
all 10582
all 10583
= 3071 492
imp 10585 89
all 10586
imp 10587 89
imp 10588 89
imp 490 10589
imp 10590 89
= 3071 647
imp 10592 89
all 10593
imp 10594 89
imp 10595 89
imp 646 10596
imp 10597 89
imp 10598 119
imp 10591 10599
all 10600
all 10601
all 10602
spec 660 896 1990
spec 10603 720 10604
spec 10584 394 10605
spec 10568 17 10606
spec 10553 1 10607
= 592 2803
imp 10609 89
all 10610
imp 10611 89
+ 2808 142
= 949 10613
imp 10614 89
all 10615
imp 10616 89
imp 10617 89
imp 10612 10618
imp 10619 89
subst 10620 127 394 1990 1990
mp 10539 10608 10621
mp 10075 10622 1990
subst 1501 17 1 10623 2252
= 64 64
= 59 1069
imp 10626 89
spec 10627 5 1990
mp 10625 10628 3268
intro 10629
subst 944 64 142 10389 10630
subst 1777 1 17 10624 10631
mp 1769 1990 10632
intro 10633
mp 10080 10527 10634
intro 10635
dne 10636
mp 1769 1990 10637
intro 10638
gen 10639
mp 10077 10078 10640
intro 10641
dne 10642
mp 3765 1990 10643
intro 10644
gen 10645
mp 10028 10060 10646
intro 10647
dne 10648
intro 10649
intro 10650
gen 10651
gen 10652
intro 10653
gen 10654
intro 10655
intro 10656
gen 10657
mp 9962 10011 10658
mp 9925 9935 10659
intro 10660
intro 10661
intro 10662
gen 10663
gen 10664
gen 10665
gen 10666
gen 10667
gen 10668
mp 1110 9917 10669
intro 10670
imp 927 119
imp 912 10672
all 10673
all 10674
imp 393 10675
all 10676
= 695 2347
imp 10678 89
all 10679
imp 10680 89
+ 2352 127
= 720 10682
imp 10683 89
all 10684
imp 10685 89
imp 10686 89
imp 10681 10687
imp 10688 89
* 591 394
s 10690
= 7 10691
imp 10692 89
all 10693
imp 10694 89
* 1 10691
+ 10696 5
= 542 10697
imp 10698 89
all 10699
imp 10700 89
imp 10701 89
imp 10695 10702
imp 10703 89
imp 10704 768
imp 10689 10705
* 593 720
s 10707
= 184 10708
imp 10709 89
all 10710
imp 10711 89
* 1 10708
+ 10713 17
= 896 10714
imp 10715 89
all 10716
imp 10717 89
imp 10718 89
imp 10712 10719
imp 10720 89
* 593 542
s 10722
= 7 10723
imp 10724 89
all 10725
imp 10726 89
* 1 10723
+ 10728 5
= 549 10729
imp 10730 89
all 10731
imp 10732 89
imp 10733 89
imp 10727 10734
imp 10735 89
imp 10736 119
imp 10721 10737
all 10738
spec 10676 17 1990
mp 2387 10740 2389
spec 10739 5 10741
spec 10706 1 10742
mp 891 10743 1990
mp 654 10744 1990
intro 10745
= 184 1888
imp 10747 89
all 10748
imp 10749 89
+ 1893 17
= 903 10751
imp 10752 89
all 10753
imp 10754 89
imp 10755 89
imp 10750 10756
imp 10757 89
* 1072 549
s 10759
= 7 10760
imp 10761 89
all 10762
imp 10763 89
* 1 10760
+ 10765 5
= 720 10766
imp 10767 89
all 10768
imp 10769 89
imp 10770 89
imp 10764 10771
imp 10772 89
imp 10773 119
imp 10758 10774
all 10775
all 10776
imp 786 10777
imp 10676 10778
all 10779
imp 9978 119
imp 2487 10781
all 10782
all 10783
imp 2425 10784
ind 10676
= 184 2427
imp 10787 89
all 10788
imp 10789 89
+ 2432 17
= 720 10791
imp 10792 89
all 10793
imp 10794 89
imp 10795 89
imp 10790 10796
imp 10797 89
imp 2440 119
imp 10798 10799
all 2501
imp 2609 119
imp 912 10802
all 10803
all 10804
= 949 492
imp 10806 89
all 10807
imp 10808 89
imp 10809 89
imp 490 10810
imp 10811 89
= 949 647
imp 10813 89
all 10814
imp 10815 89
imp 10816 89
imp 646 10817
imp 10818 89
imp 10819 119
imp 10812 10820
all 10821
all 10822
all 10823
spec 660 542 1990
spec 10824 394 10825
spec 10805 0 10826
spec 10801 1 10827
spec 10800 51 10828
mp 9978 10829 1990
mp 861 10830 1990
subst 1205 1 51 10831 5371
= 846 2474
imp 10833 89
all 10834
imp 10835 89
+ 2479 51
= 896 10837
imp 10838 89
all 10839
imp 10840 89
imp 10841 89
imp 10836 10842
imp 10843 89
= 695 2503
imp 10845 89
all 10846
imp 10847 89
+ 2508 127
= 903 10849
imp 10850 89
all 10851
imp 10852 89
imp 10853 89
imp 10848 10854
imp 10855 89
imp 2528 768
imp 10856 10857
* 51 903
s 10859
= 184 10860
imp 10861 89
all 10862
imp 10863 89
* 1 10860
+ 10865 17
= 949 10866
imp 10867 89
all 10868
imp 10869 89
imp 10870 89
imp 10864 10871
imp 10872 89
= 7 10860
imp 10874 89
all 10875
imp 10876 89
+ 10865 5
= 949 10878
imp 10879 89
all 10880
imp 10881 89
imp 10882 89
imp 10877 10883
imp 10884 89
imp 10885 119
imp 10873 10886
all 10887
= 184 3225
imp 10889 89
all 10890
imp 10891 89
+ 3230 17
= 956 10893
imp 10894 89
all 10895
imp 10896 89
imp 10897 89
imp 10892 10898
imp 10899 89
imp 3238 119
imp 10900 10901
all 10902
all 10903
= 3040 492
imp 10905 89
all 10906
imp 10907 89
imp 10908 89
imp 490 10909
imp 10910 89
= 3040 647
imp 10912 89
all 10913
imp 10914 89
imp 10915 89
imp 646 10916
imp 10917 89
imp 10918 119
imp 10911 10919
all 10920
all 10921
all 10922
spec 660 720 1990
spec 10923 549 10924
spec 10904 0 10925
spec 10888 5 10926
spec 10858 51 10927
mp 2487 10928 1990
mp 10844 10929 1990
subst 768 51 1 10832 10930
intro 10931
intro 10932
gen 10933
gen 10934
intro 10935
mp 10785 10786 10936
= 7 2762
imp 10938 89
all 10939
imp 10940 89
+ 2767 5
= 949 10942
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
imp 10941 10947
imp 10948 89
imp 10949 89
all 10950
spec 10046 17 10059
imp 3152 89
all 10953
spec 2629 127 2642
* 10108 3040
s 10956
= 947 10957
imp 10958 89
all 10959
imp 10960 89
* 1 10957
+ 10962 945
= 3071 10963
imp 10964 89
all 10965
imp 10966 89
imp 10967 89
imp 10961 10968
imp 10969 89
* 10108 949
s 10971
= 7 10972
imp 10973 89
all 10974
imp 10975 89
* 1 10972
+ 10977 5
= 956 10978
imp 10979 89
all 10980
imp 10981 89
imp 10982 89
imp 10976 10983
imp 10984 89
imp 10985 89
imp 10970 10986
imp 10987 89
imp 10988 89
imp 944 10989
imp 10990 89
imp 10991 89
imp 941 10992
imp 10993 89
imp 10994 89
all 10995
imp 10996 89
imp 10997 89
all 10998
= 184 2777
imp 11000 89
all 11001
imp 11002 89
+ 2782 17
= 956 11004
imp 11005 89
all 11006
imp 11007 89
imp 11008 89
imp 11003 11009
imp 11010 89
= 695 3175
imp 11012 89
all 11013
imp 11014 89
+ 3180 127
= 3040 11016
imp 11017 89
all 11018
imp 11019 89
imp 11020 89
imp 11015 11021
imp 11022 89
s 1787
+ 11024 1
* 10138 3071
s 11026
= 11025 11027
imp 11028 89
all 11029
imp 11030 89
* 1 11027
+ 11032 1787
= 3097 11033
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
imp 11031 11038
imp 11039 89
* 10138 956
s 11041
= 7 11042
imp 11043 89
all 11044
imp 11045 89
* 1 11042
+ 11047 5
= 3040 11048
imp 11049 89
all 11050
imp 11051 89
imp 11052 89
imp 11046 11053
imp 11054 89
imp 11055 89
imp 11040 11056
imp 11057 89
imp 11058 89
imp 944 11059
imp 11060 89
imp 11061 89
imp 941 11062
imp 11063 89
imp 11064 89
all 11065
imp 11066 89
imp 11067 89
all 11068
imp 11069 89
imp 3203 11070
imp 11023 11071
imp 3173 11072
= 2725 903
imp 11074 89
all 11075
imp 11076 89
* 2724 3040
s 11078
= 184 11079
imp 11080 89
all 11081
imp 11082 89
* 1 11079
+ 11084 17
= 3071 11085
imp 11086 89
all 11087
imp 11088 89
imp 11089 89
imp 11083 11090
imp 11091 89
* 2724 949
s 11093
= 7 11094
imp 11095 89
all 11096
imp 11097 89
* 1 11094
+ 11099 5
= 956 11100
imp 11101 89
all 11102
imp 11103 89
imp 11104 89
imp 11098 11105
imp 11106 89
s 896
s 11108
* 11109 3097
s 11110
= 947 11111
imp 11112 89
all 11113
imp 11114 89
* 1 11111
+ 11116 945
= 10200 11117
imp 11118 89
all 11119
imp 11120 89
imp 11121 89
imp 11115 11122
imp 11123 89
* 11109 3040
s 11125
= 7 11126
imp 11127 89
all 11128
imp 11129 89
* 1 11126
+ 11131 5
= 3071 11132
imp 11133 89
all 11134
imp 11135 89
imp 11136 89
imp 11130 11137
imp 11138 89
imp 11139 89
imp 11124 11140
imp 11141 89
imp 11142 89
imp 944 11143
imp 11144 89
imp 11145 89
imp 941 11146
imp 11147 89
imp 11148 89
all 11149
imp 11150 89
imp 11151 89
all 11152
imp 11153 89
imp 11107 11154
imp 11092 11155
imp 11077 11156
all 11157
* 948 10200
s 11159
= 947 11160
imp 11161 89
all 11162
imp 11163 89
v n17
* 1 11160
+ 11166 945
= 11165 11167
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
imp 11164 11172
imp 11173 89
* 948 3071
s 11175
= 7 11176
imp 11177 89
all 11178
imp 11179 89
* 1 11176
+ 11181 5
= 3097 11182
imp 11183 89
all 11184
imp 11185 89
imp 11186 89
imp 11180 11187
imp 11188 89
imp 11189 89
imp 11174 11190
imp 11191 89
imp 11192 89
imp 944 11193
imp 11194 89
imp 11195 89
imp 941 11196
imp 11197 89
imp 11198 89
all 11199
imp 11200 89
imp 11201 89
all 11202
imp 11203 89
imp 10361 11204
imp 10183 11205
imp 10346 11206
all 11207
all 11208
spec 11209 142 1990
spec 11158 5 11210
spec 11073 1 11211
mp 3125 11212 1990
mp 11011 11213 1990
mp 3152 11214 1990
= 142 127
= 394 142
= 945 1
= 929 1
= 2319 10972
imp 11220 89
all 11221
imp 11222 89
+ 10977 394
= 956 11224
imp 11225 89
all 11226
imp 11227 89
imp 11228 89
imp 11223 11229
imp 11230 89
= 184 11042
imp 11232 89
all 11233
imp 11234 89
+ 11047 17
= 3040 11236
imp 11237 89
all 11238
imp 11239 89
imp 11240 89
imp 11235 11241
imp 11242 89
imp 11055 119
imp 11243 11244
= 184 11126
imp 11246 89
all 11247
imp 11248 89
+ 11131 17
= 3071 11250
imp 11251 89
all 11252
imp 11253 89
imp 11254 89
imp 11249 11255
imp 11256 89
imp 11139 119
imp 11257 11258
all 11259
spec 10199 2648 10221
spec 11260 1 11261
spec 11245 142 11262
mp 10985 11263 1990
mp 11231 11264 1990
= 762 17
imp 11266 89
imp 760 11267
imp 11268 89
imp 11269 89
all 11270
imp 11271 89
imp 389 11272
imp 11273 89
imp 5311 11274
imp 11275 89
imp 11276 1151
imp 3552 11277
all 11278
spec 843 5 1990
spec 11279 1 11280
spec 841 17 11281
mp 944 11282 1990
mp 941 11283 1990
subst 11219 1 142 11265 11284
= 70 929
= 695 11094
imp 11287 89
all 11288
imp 11289 89
+ 11099 127
= 956 11291
imp 11292 89
all 11293
imp 11294 89
imp 11295 89
imp 11290 11296
imp 11297 89
= 592 11079
imp 11299 89
all 11300
imp 11301 89
+ 11084 142
= 3071 11303
imp 11304 89
all 11305
imp 11306 89
imp 11307 89
imp 11302 11308
imp 11309 89
* 2800 3071
s 11311
= 2319 11312
imp 11313 89
all 11314
imp 11315 89
* 1 11312
+ 11317 394
= 3097 11318
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
imp 11316 11323
imp 11324 89
* 2800 956
s 11326
= 7 11327
imp 11328 89
all 11329
imp 11330 89
* 1 11327
+ 11332 5
= 3040 11333
imp 11334 89
all 11335
imp 11336 89
imp 11337 89
imp 11331 11338
imp 11339 89
imp 11340 6850
imp 11325 11341
* 11108 3097
s 11343
= 184 11344
imp 11345 89
all 11346
imp 11347 89
* 1 11344
+ 11349 17
= 10200 11350
imp 11351 89
all 11352
imp 11353 89
imp 11354 89
imp 11348 11355
imp 11356 89
* 11108 3040
s 11358
= 7 11359
imp 11360 89
all 11361
imp 11362 89
* 1 11359
+ 11364 5
= 3071 11365
imp 11366 89
all 11367
imp 11368 89
imp 11369 89
imp 11363 11370
imp 11371 89
imp 11372 119
imp 11357 11373
all 11374
= 6465 903
imp 11376 89
all 11377
imp 11378 89
= 6520 2800
imp 11380 89
all 11381
imp 11382 89
= 2801 5
imp 11384 89
all 11385
imp 11386 89
imp 11387 10483
imp 11383 11388
+ 896 1
= 11390 17
imp 11391 89
all 11392
imp 11393 89
= 11390 5
imp 11395 89
all 11396
imp 11397 89
imp 123 11398
imp 11394 11399
all 11400
spec 140 542 1990
spec 11401 2648 11402
spec 11389 896 11403
spec 117 542 1990
mp 10465 11404 11405
mp 11077 11406 1990
mp 11379 1990 11407
spec 11375 127 11408
spec 11342 17 11409
mp 11310 11410 1990
mp 11298 11411 1990
refl 127
law 11413
subst 3504 127 17 11412 11414
subst 11286 17 127 11415 4087
subst 11218 1069 142 11285 11416
= 2649 10957
imp 11418 89
all 11419
imp 11420 89
+ 10962 542
= 3071 11422
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
imp 11421 11427
imp 11428 89
= 2725 11027
imp 11430 89
all 11431
imp 11432 89
+ 11032 549
= 3097 11434
imp 11435 89
all 11436
imp 11437 89
imp 11438 89
imp 11433 11439
imp 11440 89
= 7 11027
imp 11442 89
all 11443
imp 11444 89
+ 11032 5
= 3097 11446
imp 11447 89
all 11448
imp 11449 89
imp 11450 89
imp 11445 11451
imp 11452 89
imp 11453 3361
imp 11441 11454
= 184 11111
imp 11456 89
all 11457
imp 11458 89
+ 11116 17
= 10200 11460
imp 11461 89
all 11462
imp 11463 89
imp 11464 89
imp 11459 11465
imp 11466 89
= 7 11111
imp 11468 89
all 11469
imp 11470 89
+ 11116 5
= 10200 11472
imp 11473 89
all 11474
imp 11475 89
imp 11476 89
imp 11471 11477
imp 11478 89
imp 11479 119
imp 11467 11480
all 11481
* 313 10200
s 11483
= 184 11484
imp 11485 89
all 11486
imp 11487 89
* 1 11484
+ 11489 17
= 11165 11490
imp 11491 89
all 11492
imp 11493 89
imp 11494 89
imp 11488 11495
imp 11496 89
= 7 11484
imp 11498 89
all 11499
imp 11500 89
+ 11489 5
= 11165 11502
imp 11503 89
all 11504
imp 11505 89
imp 11506 89
imp 11501 11507
imp 11508 89
imp 11509 119
imp 11497 11510
all 11511
all 11512
v n18
= 11514 492
imp 11515 89
all 11516
imp 11517 89
imp 11518 89
imp 490 11519
imp 11520 89
= 11514 647
imp 11522 89
all 11523
imp 11524 89
imp 11525 89
imp 646 11526
imp 11527 89
imp 11528 119
imp 11521 11529
all 11530
all 11531
all 11532
spec 660 3040 1990
spec 11533 956 11534
spec 11513 2648 11535
spec 11482 394 11536
spec 11455 2272 11537
mp 11429 11538 1990
mp 10970 11539 1990
subst 3361 2272 142 11417 11540
intro 11541
mp 10985 1990 1990
intro 11543
intro 11544
mp 10987 1990 11545
intro 11546
dne 11547
mp 10985 11542 11548
intro 11549
mp 10970 1990 1990
intro 11551
intro 11552
mp 10987 1990 11553
intro 11554
dne 11555
mp 10970 11550 11556
intro 11557
mp 10988 1990 1990
intro 11559
intro 11560
mp 10990 1990 11561
intro 11562
dne 11563
mp 10988 11558 11564
intro 11565
mp 944 1990 1990
intro 11567
intro 11568
mp 10990 1990 11569
intro 11570
dne 11571
mp 944 11566 11572
intro 11573
mp 10991 1990 1990
intro 11575
intro 11576
mp 10993 1990 11577
intro 11578
dne 11579
mp 10991 11574 11580
intro 11581
mp 941 1990 1990
intro 11583
intro 11584
mp 10993 1990 11585
intro 11586
dne 11587
mp 941 11582 11588
intro 11589
mp 10994 11590 1990
mp 11217 1990 11591
intro 11592
gen 11593
mp 10996 1990 11594
intro 11595
dne 11596
mp 11216 1990 11597
intro 11598
gen 11599
mp 10999 11215 11600
intro 11601
dne 11602
mp 2259 1990 11603
intro 11604
gen 11605
mp 10954 10955 11606
intro 11607
dne 11608
mp 37 1990 11609
intro 11610
gen 11611
mp 10951 10952 11612
intro 11613
dne 11614
intro 11615
intro 11616
gen 11617
gen 11618
intro 11619
intro 11620
gen 11621
mp 10780 10937 11622
mp 10677 10746 11623
intro 11624
intro 11625
intro 11626
intro 11627
intro 11628
gen 11629
gen 11630
gen 11631
gen 11632
gen 11633
gen 11634
gen 11635
mp 1013 10671 11636
intro 11637
= 161 1
= 161 1620
= 762 127
imp 11641 89
imp 760 11642
imp 11643 89
imp 11644 89
all 11645
imp 11646 89
imp 389 11647
imp 11648 89
imp 5311 11649
imp 11650 89
= 162 127
imp 11652 89
imp 760 11653
imp 11654 89
imp 11655 89
all 11656
imp 11657 89
imp 389 11658
imp 11659 89
imp 4866 11660
imp 11661 89
imp 4023 780
= 8944 142
imp 11664 89
imp 2799 11665
imp 11666 89
imp 11667 89
all 11668
imp 11669 89
imp 4500 11670
imp 11671 89
imp 11663 11672
imp 11673 89
imp 4023 206
imp 2799 6867
imp 11676 89
imp 11677 89
all 11678
imp 11679 89
imp 4500 11680
imp 11681 89
imp 11675 11682
imp 11683 89
imp 11684 768
imp 11674 11685
imp 4027 781
= 6878 394
imp 11688 89
imp 5124 11689
imp 11690 89
imp 11691 89
all 11692
imp 11693 89
imp 4529 11694
imp 11695 89
imp 11687 11696
imp 11697 89
imp 4027 206
= 5125 394
imp 11700 89
imp 5124 11701
imp 11702 89
imp 11703 89
all 11704
imp 11705 89
imp 4529 11706
imp 11707 89
imp 11699 11708
imp 11709 89
imp 11710 119
imp 11698 11711
all 11712
= 787 542
imp 11714 89
imp 786 11715
imp 11716 89
imp 11717 89
all 11718
imp 11719 89
imp 523 11720
imp 11721 89
imp 782 11722
imp 11723 89
= 800 542
imp 11725 89
imp 786 11726
imp 11727 89
imp 11728 89
all 11729
imp 11730 89
imp 523 11731
imp 11732 89
imp 799 11733
imp 11734 89
imp 11735 119
imp 11724 11736
all 11737
all 11738
spec 816 17 1990
spec 11739 127 11740
spec 11713 5 11741
spec 11686 1 11742
mp 11662 11743 1990
+ 268 0
= 11745 17
imp 11746 89
imp 389 11747
imp 11748 89
imp 2799 6899
imp 11750 89
imp 11751 89
all 11752
imp 11753 89
imp 4500 11754
imp 11755 89
imp 4893 11756
imp 11757 89
imp 11644 11758
imp 11677 11698
all 11760
imp 4803 11724
all 11762
all 11763
spec 826 17 1990
spec 11764 127 11765
spec 11761 1 11766
spec 11759 0 11767
= 0 127
imp 11769 89
= 2 142
imp 11771 89
all 11772
imp 11773 89
spec 4461 127 4462
spec 112 127 1990
mp 11774 11775 11776
subst 206 0 127 1990 4467
mp 1713 1990 11778
intro 11779
mp 11770 11777 11780
mp 389 1990 11781
+ 761 0
= 11783 1
subst 4036 268 3629 4260 4038
+ 3629 0
add0 3629
law 11787
= 11783 2075
refl 11745
law 11790
subst 11789 268 3629 4260 11791
subst 11784 11786 3629 11788 11792
subst 11784 3629 268 11785 11793
subst 11784 268 17 1990 11794
mp 11746 11782 11795
intro 11796
mp 11749 11768 11797
mp 11651 11744 11798
subst 11640 5 1 11799 6636
subst 11639 268 17 1990 11800
mp 4112 1990 11801
intro 11802
* 0 17
= 11804 1
= 5045 1
= 5045 64
subst 3504 127 0 1990 11414
subst 11807 0 127 11808 8536
subst 11806 268 17 1990 11809
subst 8534 48 0 8533 8536
subst 11805 0 48 11811 5046
subst 11805 48 17 11810 11812
= 161 3542
subst 11814 127 0 1990 6636
subst 11639 5045 17 11813 11815
mp 4112 1990 11816
intro 11817
mp 4022 11803 11818
intro 11819
dne 11820
mp 4112 1990 11821
intro 11822
gen 11823
mp 271 1990 11824
intro 11825
dne 11826
intro 11827
intro 11828
gen 11829
gen 11830
gen 11831
mp 844 11638 11832
intro 11833
mp 782 1990 7222
spec 792 1 1990
mp 822 11836 1990
intro 11837
intro 11838
mp 795 11835 11839
intro 11840
intro 11841
gen 11842
gen 11843
gen 11844
gen 11845
mp 827 11834 11846
intro 11847
mp 523 5073 4471
mp 4874 1990 1990
intro 11850
intro 11851
mp 4876 1990 11852
intro 11853
dne 11854
mp 389 11855 11781
imp 2259 202
= 8944 542
imp 11858 89
imp 2799 11859
imp 11860 89
imp 11216 769
imp 11862 89
imp 11861 11863
imp 5105 11864
spec 5136 17 5204
spec 11865 1 11866
mp 5100 11867 1990
mp 4870 11868 1990
mp 2259 1990 1990
intro 11870
intro 11871
mp 11857 11869 11872
intro 11873
dne 11874
intro 11875
mp 4867 1990 1990
intro 11877
intro 11878
mp 4869 1990 11879
intro 11880
dne 11881
mp 4867 11876 11882
intro 11883
mp 4869 1990 3319
intro 11885
dne 11886
mp 760 11884 11887
intro 11888
mp 4870 11889 1990
mp 2259 1990 11890
intro 11891
gen 11892
mp 4872 11856 11893
intro 11894
dne 11895
intro 11896
mp 788 11897 5262
intro 11898
mp 786 11899 5270
intro 11900
mp 791 11901 1990
mp 37 1990 11902
intro 11903
gen 11904
mp 793 11849 11905
intro 11906
dne 11907
mp 119 1990 11908
intro 11909
mp 799 1990 1990
intro 11911
intro 11912
mp 810 1990 11913
intro 11914
dne 11915
mp 780 11916 1990
subst 1205 1 0 11917 5371
mp 782 1990 1990
intro 11919
intro 11920
mp 797 1990 11921
intro 11922
dne 11923
mp 780 11924 1990
subst 768 0 1 11918 11925
mp 119 1990 11926
intro 11927
mp 1760 11910 11928
intro 11929
dne 11930
intro 11931
intro 11932
gen 11933
gen 11934
gen 11935
gen 11936
mp 817 11848 11937
intro 11938
= 394 208
imp 11940 89
all 11941
spec 367 142 1990
= 246 313
imp 11944 89
all 11945
imp 11946 89
= 246 591
imp 11948 89
all 11949
imp 11950 89
imp 7808 259
imp 11951 11952
spec 7205 183 7206
spec 11953 142 11954
spec 7209 17 7210
mp 2425 11956 4464
mp 11947 11955 11957
intro 5217
intro 11959
mp 755 1990 11960
intro 11961
dne 11962
mp 750 11958 11963
mp 4500 11943 11964
= 142 17
imp 767 89
imp 11966 11967
imp 11968 89
= 592 6
imp 11970 89
all 11971
imp 11972 89
* 208 142
+ 11974 127
= 11975 542
imp 11976 89
imp 11973 11977
imp 11978 89
* 208 17
+ 11980 5
= 11981 542
imp 11982 89
imp 188 11983
imp 11984 89
= 128 394
imp 11986 89
all 11987
imp 11988 89
= 8 542
imp 11990 89
all 11991
imp 11992 89
imp 11993 3356
imp 2860 11994
spec 229 142 1990
spec 11995 17 11996
* 6 127
+ 11998 17
= 11999 549
+ 58 142
= 12001 549
imp 12002 393
imp 12000 12003
imp 7923 12004
= 592 313
imp 12006 89
all 12007
imp 12008 89
* 183 5
+ 12010 127
= 12011 720
+ 7256 394
= 12013 720
imp 12014 219
imp 12012 12015
imp 12009 12016
all 12017
= 2319 591
imp 12019 89
all 12020
imp 12021 89
+ 7269 142
= 12023 896
= 617 896
imp 12025 219
imp 12024 12026
imp 12022 12027
all 12028
all 12029
= 599 903
= 602 903
imp 12032 219
imp 12031 12033
imp 597 12034
all 12035
all 12036
all 12037
= 599 949
= 602 949
imp 12040 219
imp 12039 12041
imp 597 12042
all 12043
all 12044
all 12045
all 12046
spec 611 542 1990
spec 12047 1 12048
spec 12038 5 12049
spec 12030 127 12050
spec 12018 17 12051
spec 12005 142 12052
mp 188 12053 1990
mp 11982 12054 1990
mp 11976 12055 1990
mp 8109 11997 12056
= 2319 183
imp 12058 89
all 12059
imp 12060 89
+ 1912 142
= 12062 549
+ 58 17
= 12064 549
imp 12065 11993
imp 12063 12066
imp 12061 12067
= 2649 313
imp 12069 89
all 12070
imp 12071 89
+ 12010 394
= 12073 720
+ 7256 127
= 12075 720
imp 12076 219
imp 12074 12077
imp 12072 12078
all 12079
= 2725 591
imp 12081 89
all 12082
imp 12083 89
+ 7269 542
= 12085 896
imp 12086 12026
imp 12084 12087
all 12088
all 12089
spec 12038 127 12049
spec 12090 5 12091
spec 12080 142 12092
spec 12068 17 12093
mp 11973 12094 1990
mp 11976 12095 1990
mp 11982 12096 1990
mp 11989 12057 12097
mp 11966 1990 12098
+ 11974 5
= 11975 12100
= 5846 42
imp 12102 11966
= 5971 13
imp 12104 5130
all 12105
spec 46 127 1990
spec 12106 5 12107
spec 12103 11974 12108
= 12062 1
= 549 1
= 11999 12064
refl 142
law 12113
subst 4906 142 17 12098 12114
refl 11981
law 12116
subst 12112 17 142 12115 12117
= 1 11999
subst 12119 11981 542 1990 12117
subst 12111 11981 12100 12118 12120
subst 12110 542 12100 12121 1990
mp 12101 12109 12122
mp 767 12099 12123
intro 12124
intro 12125
mp 11982 1990 1990
intro 12127
intro 12128
mp 11984 1990 12129
intro 12130
dne 12131
mp 11982 12126 12132
intro 12133
mp 188 1990 1990
intro 12135
intro 12136
mp 11984 1990 12137
intro 12138
dne 12139
mp 188 12134 12140
intro 12141
+ 3629 17
= 12143 549
imp 12144 89
imp 3293 12145
imp 12146 89
subst 12147 394 208 1990 1990
mp 11985 12142 12148
intro 12149
mp 11976 1990 1990
intro 12151
intro 12152
mp 11978 1990 12153
intro 12154
dne 12155
mp 11976 12150 12156
intro 12157
mp 11973 1990 1990
intro 12159
intro 12160
mp 11978 1990 12161
intro 12162
dne 12163
mp 11973 12158 12164
intro 12165
+ 4136 142
= 12167 549
imp 12168 89
imp 2845 12169
imp 12170 89
subst 12171 394 208 1990 1990
mp 11979 12166 12172
mp 11969 1990 12173
intro 12174
gen 12175
mp 11942 11965 12176
intro 12177
dne 12178
intro 12179
intro 12180
gen 12181
gen 12182
gen 12183
gen 12184
gen 12185
gen 12186
mp 779 11939 12187
intro 12188
imp 393 298
imp 259 12190
all 12191
+ 394 17
+ 12193 1
= 12194 5
imp 12195 89
all 12196
imp 12197 89
imp 12198 89
imp 12192 12199
imp 12200 89
imp 12201 89
imp 259 12202
imp 12203 89
imp 12204 89
all 12205
+ 542 127
+ 12207 1
= 12208 5
imp 12209 89
all 12210
imp 12211 89
imp 12212 89
imp 301 12213
imp 12214 89
imp 12215 89
imp 259 12216
imp 12217 89
imp 12218 89
all 12219
imp 12220 89
spec 311 128 1990
spec 12221 5 12222
* 593 5
s 12224
= 592 12225
imp 12226 89
all 12227
imp 12228 89
* 1 12225
+ 12230 142
= 17 12231
imp 12232 89
all 12233
imp 12234 89
imp 12235 89
imp 12229 12236
imp 12237 89
imp 2314 355
imp 4571 12239
all 12240
all 12241
imp 12242 89
imp 12238 12243
imp 12244 89
imp 12245 89
all 12246
imp 12247 89
imp 12248 89
all 12249
imp 12250 89
imp 729 680
imp 713 12252
all 12253
all 12254
imp 12255 89
all 12256
= 8 394
imp 12258 89
all 12259
imp 12260 89
imp 12261 298
imp 259 12262
all 12263
imp 2314 680
imp 4571 12265
all 12266
all 12267
imp 12268 89
all 12269
imp 12270 89
imp 2860 12271
imp 12264 12272
imp 259 12273
imp 2702 680
imp 541 12275
all 12276
all 12277
imp 12278 89
all 12279
imp 12280 89
imp 10473 12281
imp 301 12282
imp 259 12283
all 12284
= 949 551
imp 12286 89
all 12287
imp 12288 89
imp 12289 89
imp 548 12290
imp 12291 89
imp 12292 680
imp 541 12293
all 12294
all 12295
imp 12296 89
all 12297
imp 12298 89
imp 10483 12299
imp 301 12300
imp 259 12301
all 12302
all 12303
spec 693 142 1990
spec 12304 127 12305
spec 12285 17 12306
spec 12274 1 12307
mp 259 12308 1990
mp 12192 12309 1990
= 2837 12193
imp 12311 89
all 12312
imp 12313 89
= 2852 12207
imp 12315 89
all 12316
imp 12317 89
imp 12212 2860
imp 12318 12319
= 6465 17
imp 12321 89
all 12322
imp 12323 89
imp 123 10473
imp 12324 12325
all 12326
spec 140 142 1990
spec 12327 6612 12328
spec 12320 1 12329
= 6612 6612
spec 12312 5 1990
refl 6612
law 12333
mp 12331 12332 12334
intro 12335
mp 12314 12330 12336
mp 12198 12337 1990
mp 2849 12310 12338
* 2648 5
s 12340
= 2319 12341
imp 12342 89
all 12343
imp 12344 89
* 1 12341
+ 12346 394
= 17 12347
imp 12348 89
all 12349
imp 12350 89
imp 12351 89
imp 12345 12352
imp 12353 89
imp 2702 355
imp 10418 12355
all 12356
all 12357
imp 12358 89
imp 12354 12359
imp 12360 89
imp 12361 89
all 12362
imp 12363 89
imp 12364 89
all 12365
imp 12366 89
s 8794
= 592 12368
imp 12369 89
all 12370
imp 12371 89
* 1 12368
+ 12373 142
= 5 12374
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
imp 12372 12379
imp 12380 89
= 142 1034
imp 12382 89
all 12383
imp 12384 89
imp 12385 89
imp 1032 12386
imp 12387 89
= 127 1034
imp 12389 89
all 12390
imp 12391 89
imp 12392 89
imp 1032 12393
imp 12394 89
imp 12388 12395
imp 4571 12396
all 12397
all 12398
imp 12399 89
imp 12381 12400
imp 12401 89
imp 12402 89
all 12403
imp 12261 446
imp 259 12405
all 12406
imp 11993 527
imp 259 12408
all 12409
* 2648 142
s 12411
= 184 12412
imp 12413 89
all 12414
imp 12415 89
* 1 12412
+ 12417 17
= 5 12418
imp 12419 89
all 12420
imp 12421 89
imp 12422 89
imp 12416 12423
imp 12424 89
= 394 551
imp 12426 89
all 12427
imp 12428 89
imp 12429 89
imp 548 12430
imp 12431 89
imp 12432 565
imp 10418 12433
all 12434
all 12435
imp 12436 89
imp 12425 12437
imp 12438 89
imp 12439 89
all 12440
imp 12441 89
imp 294 12442
imp 12410 12443
imp 523 12444
imp 294 398
imp 259 12446
all 12447
= 184 414
imp 12449 89
all 12450
imp 12451 89
* 1 414
+ 12453 17
= 5 12454
imp 12455 89
all 12456
imp 12457 89
imp 12458 89
imp 12452 12459
imp 12460 89
= 542 722
imp 12462 89
all 12463
imp 12464 89
imp 12465 89
imp 719 12466
imp 12467 89
= 127 722
imp 12469 89
all 12470
imp 12471 89
imp 12472 89
imp 719 12473
imp 12474 89
imp 12468 12475
imp 541 12476
all 12477
all 12478
imp 12479 89
imp 12461 12480
imp 12481 89
imp 12482 89
all 12483
imp 12484 89
imp 393 12485
imp 12448 12486
imp 389 12487
all 12488
spec 581 1 1990
spec 580 5 12490
spec 12489 127 12491
spec 12445 17 12492
mp 255 12493 1990
mp 12407 12494 1990
= 12208 17
imp 12496 89
all 12497
imp 12498 89
= 128 12207
imp 12500 89
all 12501
imp 12502 89
+ 549 142
= 143 12504
imp 12505 89
all 12506
imp 12507 89
+ 12504 1
= 12509 5
imp 12510 89
all 12511
imp 12512 89
imp 12513 665
imp 12508 12514
spec 8487 12193 8488
spec 12515 5 12516
+ 17 394
= 12518 12193
spec 12501 394 1990
spec 6265 394 6266
mp 12519 12520 12521
intro 12522
mp 12503 12517 12523
mp 12499 12524 1990
mp 132 12495 12525
* 2724 5
s 12527
= 2649 12528
imp 12529 89
all 12530
imp 12531 89
* 1 12528
+ 12533 542
= 17 12534
imp 12535 89
all 12536
imp 12537 89
imp 12538 89
imp 12532 12539
imp 12540 89
imp 2626 355
imp 3377 12542
all 12543
all 12544
imp 12545 89
imp 12541 12546
imp 12547 89
imp 12548 89
all 12549
imp 12550 89
imp 12551 89
all 12552
imp 12553 89
spec 12552 1 1990
imp 2314 12395
imp 4571 12556
all 12557
all 12558
imp 12559 89
imp 12381 12560
imp 12561 89
spec 12362 17 1990
mp 12381 1990 1990
= 394 1061
imp 12565 89
all 12566
imp 12567 89
imp 12568 89
imp 1060 12569
imp 12570 89
= 142 1061
imp 12572 89
all 12573
imp 12574 89
imp 12575 89
imp 1060 12576
imp 12577 89
imp 12571 12578
imp 5140 12579
= 394 722
imp 12581 89
all 12582
imp 12583 89
imp 12584 89
imp 719 12585
imp 12586 89
imp 12468 12587
imp 3377 12588
all 12589
spec 12590 5 1990
spec 12580 1 12591
mp 4571 12592 1990
imp 2609 12571
imp 5140 12594
imp 2626 12468
imp 3377 12596
all 12597
spec 12598 5 1990
spec 12595 1 12599
mp 4571 12600 1990
mp 2314 12601 1990
mp 12388 12593 12602
intro 12603
intro 12604
gen 12605
gen 12606
mp 12559 12564 12607
intro 12608
mp 12562 12563 12609
intro 12610
mp 12364 12555 12611
intro 12612
intro 12613
mp 12399 1990 1990
intro 12615
intro 12616
mp 12401 1990 12617
intro 12618
dne 12619
mp 12399 12614 12620
intro 12621
intro 12564
intro 12623
mp 12401 1990 12624
intro 12625
dne 12626
mp 12381 12622 12627
intro 12628
mp 12402 12629 1990
mp 12554 1990 12630
intro 12631
gen 12632
mp 12404 12526 12633
intro 12634
dne 12635
mp 12367 1990 12636
intro 12637
gen 12638
mp 12257 12339 12639
intro 12640
dne 12641
intro 12642
mp 12198 1990 1990
intro 12644
intro 12645
mp 12200 1990 12646
intro 12647
dne 12648
mp 12198 12643 12649
intro 12650
mp 12192 1990 1990
intro 12652
intro 12653
mp 12200 1990 12654
intro 12655
dne 12656
mp 12192 12651 12657
intro 12658
mp 12201 1990 1990
intro 12660
intro 12661
mp 12203 1990 12662
intro 12663
dne 12664
mp 12201 12659 12665
intro 12666
mp 259 1990 1990
intro 12668
intro 12669
mp 12203 1990 12670
intro 12671
dne 12672
mp 259 12667 12673
intro 12674
mp 12204 12675 1990
mp 12251 1990 12676
intro 12677
gen 12678
mp 12206 12223 12679
intro 12680
dne 12681
gen 12682
gen 12683
gen 12684
gen 12685
mp 746 12189 12686
intro 12687
imp 729 12395
imp 1097 12689
all 12690
all 12691
imp 12692 89
all 12693
imp 12694 89
imp 294 12695
all 12696
spec 12696 5 1990
mp 4335 12698 4357
intro 12699
imp 9954 12689
all 12701
all 12702
imp 12703 89
all 12704
imp 12705 89
imp 453 12706
imp 12696 12707
all 12708
imp 9982 681
all 12710
all 12711
imp 12712 89
all 12713
imp 12714 89
imp 9966 12715
ind 12696
= 0 348
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
imp 337 12722
imp 12723 89
imp 1041 12724
imp 9982 12725
all 12726
all 12727
spec 12713 0 1990
mp 12728 12729 10007
intro 12730
intro 12731
mp 12716 12717 12732
mp 294 1990 1990
= 184 593
imp 12735 89
all 12736
imp 12737 89
imp 2314 565
imp 12738 12739
all 12740
all 12741
imp 12742 89
all 12743
imp 12744 89
imp 1068 89
all 12746
imp 729 89
all 12748
imp 12749 89
= 896 348
imp 12751 89
all 12752
imp 12753 89
imp 12754 89
imp 337 12755
imp 12756 89
imp 12757 89
all 12758
imp 12759 89
all 12760
spec 365 394 1990
spec 12761 142 12762
spec 12750 5 12763
= 184 2648
imp 12765 89
all 12766
imp 12767 89
imp 2702 12475
imp 12768 12769
all 12770
all 12771
imp 12772 89
all 12773
imp 12774 89
= 184 10691
imp 12776 89
all 12777
imp 12778 89
+ 10696 17
= 5 12780
imp 12781 89
all 12782
imp 12783 89
imp 12784 89
imp 12779 12785
imp 12786 89
imp 12587 12475
imp 713 12788
all 12789
all 12790
imp 12791 89
imp 12787 12792
imp 12793 89
imp 12794 89
all 12795
imp 12261 1777
imp 259 12797
all 12798
= 184 10723
imp 12800 89
all 12801
imp 12802 89
+ 10728 17
= 5 12804
imp 12805 89
all 12806
imp 12807 89
imp 12808 89
imp 12803 12809
imp 12810 89
= 542 2307
imp 12812 89
all 12813
imp 12814 89
imp 12815 89
imp 2305 12816
imp 12817 89
= 127 2307
imp 12819 89
all 12820
imp 12821 89
imp 12822 89
imp 2305 12823
imp 12824 89
imp 12818 12825
imp 4571 12826
all 12827
all 12828
imp 12829 89
imp 12811 12830
imp 12831 89
imp 12832 89
all 12833
imp 12834 89
imp 12261 12835
imp 12799 12836
imp 4500 12837
imp 294 2889
imp 259 12839
all 12840
= 184 914
imp 12842 89
all 12843
imp 12844 89
+ 919 17
= 5 12846
imp 12847 89
all 12848
imp 12849 89
imp 12850 89
imp 12845 12851
imp 12852 89
= 549 2695
imp 12854 89
all 12855
imp 12856 89
imp 12857 89
imp 2693 12858
imp 12859 89
= 127 2695
imp 12861 89
all 12862
imp 12863 89
imp 12864 89
imp 2693 12865
imp 12866 89
imp 12860 12867
imp 541 12868
all 12869
all 12870
imp 12871 89
imp 12853 12872
imp 12873 89
imp 12874 89
all 12875
imp 12876 89
imp 11993 12877
imp 12841 12878
imp 4529 12879
all 12880
= 720 551
imp 12882 89
all 12883
imp 12884 89
imp 12885 89
imp 548 12886
imp 12887 89
imp 12888 565
imp 541 12889
all 12890
all 12891
imp 12892 89
imp 537 12893
imp 12894 89
imp 12895 89
all 12896
imp 12897 89
imp 294 12898
imp 530 12899
imp 523 12900
all 12901
all 12902
spec 581 5 1990
spec 12903 127 12904
spec 12881 17 12905
spec 12838 1 12906
mp 389 12907 1990
= 8 549
imp 12909 89
all 12910
imp 12911 89
imp 12912 1777
imp 259 12913
spec 12914 1 1990
mp 259 12915 1990
imp 2849 123
imp 4433 12917
spec 140 1 1990
spec 139 127 12919
spec 12918 394 12920
mp 393 12921 1990
mp 10501 12922 1990
mp 11993 12916 12923
intro 12924
intro 12925
gen 12926
mp 401 12908 12927
= 6465 142
imp 12929 89
all 12930
imp 12931 89
= 25 720
imp 12933 89
all 12934
imp 12935 89
imp 10483 123
imp 12936 12937
spec 139 542 12919
spec 12938 127 12939
= 8 720
imp 12941 89
all 12942
imp 12943 89
imp 2360 12944
= 8 896
imp 12946 89
all 12947
imp 12948 89
imp 2314 12949
all 12950
= 903 348
imp 12952 89
all 12953
imp 12954 89
imp 12955 89
imp 337 12956
imp 12957 89
= 8 903
imp 12959 89
all 12960
imp 12961 89
imp 12958 12962
all 12963
all 12964
spec 586 542 1990
spec 12965 394 12966
spec 12951 17 12967
spec 12945 1 12968
mp 1068 12969 1990
mp 12912 12940 12970
mp 12932 12971 1990
mp 393 12928 12972
= 184 2724
imp 12974 89
all 12975
imp 12976 89
imp 2626 12825
imp 12977 12978
all 12979
all 12980
imp 12981 89
all 12982
imp 12983 89
spec 12982 1 1990
= 5 394
imp 12986 89
= 695 549
imp 12988 89
all 12989
imp 12990 89
= 7 1043
imp 12992 89
all 12993
imp 12994 89
+ 1048 5
= 542 12996
imp 12997 89
all 12998
imp 12999 89
imp 13000 89
imp 12995 13001
imp 13002 89
= 142 12996
imp 13004 89
all 13005
imp 13006 89
imp 13007 89
imp 12995 13008
imp 13009 89
imp 13003 13010
imp 12991 13011
= 394 2695
imp 13013 89
all 13014
imp 13015 89
imp 13016 89
imp 2693 13017
imp 13018 89
imp 12860 13019
imp 10418 13020
all 13021
spec 13022 5 1990
spec 13012 1 13023
mp 713 13024 1990
imp 2558 13003
imp 12991 13026
imp 10043 12860
imp 10418 13028
all 13029
spec 13030 5 1990
spec 13027 1 13031
mp 713 13032 1990
mp 2702 13033 1990
mp 12587 13025 13034
intro 13035
imp 769 3293
imp 136 13037
spec 225 5 1990
spec 13038 394 13039
imp 7935 136
spec 282 5 1990
spec 13041 394 13042
mp 12768 13043 1990
mp 4438 13040 13044
mp 12987 13045 1990
mp 713 13036 13046
mp 12475 1990 13047
intro 13048
= 184 2651
imp 13050 89
all 13051
imp 13052 89
+ 2656 17
= 142 13054
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
imp 13053 13059
imp 13060 89
subst 1399 5 394 1990 3463
* 2724 720
s 13063
= 7 13064
imp 13065 89
all 13066
imp 13067 89
* 1 13064
+ 13069 5
= 142 13070
imp 13071 89
all 13072
imp 13073 89
imp 13074 89
imp 13068 13075
imp 13076 89
= 592 10062
imp 13078 89
all 13079
imp 13080 89
+ 10067 142
= 903 13082
imp 13083 89
all 13084
imp 13085 89
imp 13086 89
imp 13081 13087
imp 13088 89
= 2319 10264
imp 13090 89
all 13091
imp 13092 89
+ 10269 394
= 949 13094
imp 13095 89
all 13096
imp 13097 89
imp 13098 89
imp 13093 13099
imp 13100 89
imp 10277 6850
imp 13101 13102
spec 10568 127 10606
spec 13103 1 13104
mp 13089 13105 1990
mp 10075 13106 1990
subst 13077 127 1 13107 1990
intro 13108
= 184 2803
imp 13110 89
all 13111
imp 13112 89
+ 2808 17
= 949 13114
imp 13115 89
all 13116
imp 13117 89
imp 13118 89
imp 13113 13119
imp 13120 89
subst 2890 394 5 13062 3394
subst 13121 5 394 13122 1990
mp 10075 13109 13123
subst 13061 394 5 13062 13124
mp 12475 1990 13125
intro 13126
mp 12987 13049 13127
intro 13128
dne 13129
intro 13130
intro 13131
gen 13132
gen 13133
mp 12772 12985 13134
intro 13135
intro 13136
mp 12791 1990 1990
intro 13138
intro 13139
mp 12793 1990 13140
intro 13141
dne 13142
mp 12791 13137 13143
intro 13144
mp 12787 1990 1990
intro 13146
intro 13147
mp 12793 1990 13148
intro 13149
dne 13150
mp 12787 13145 13151
intro 13152
mp 12794 13153 1990
mp 12984 1990 13154
intro 13155
gen 13156
mp 12796 12973 13157
intro 13158
dne 13159
mp 12775 1990 13160
intro 13161
gen 13162
mp 12747 12764 13163
intro 13164
dne 13165
mp 12745 1990 13166
intro 13167
gen 13168
mp 12694 12734 13169
intro 13170
dne 13171
intro 13172
imp 201 123
imp 9247 13174
spec 139 208 12919
spec 13175 17 13176
spec 117 1 1990
mp 117 13177 13178
mp 453 13179 1990
mp 294 13173 13180
intro 13181
intro 13182
gen 13183
mp 12709 12733 13184
mp 12697 12700 13185
intro 13186
intro 13187
intro 13188
gen 13189
gen 13190
gen 13191
gen 13192
mp 694 12688 13193
intro 13194
+ 500 5
= 13196 394
imp 13197 89
all 13198
imp 13199 89
imp 13200 89
imp 646 13201
imp 13202 89
+ 500 17
= 13204 394
imp 13205 89
all 13206
imp 13207 89
imp 13208 89
imp 490 13209
imp 13210 89
= 695 10691
imp 13212 89
all 13213
imp 13214 89
* 10691 1
+ 13216 127
= 13217 542
imp 13218 89
all 13219
imp 13220 89
imp 13221 89
imp 13215 13222
imp 13223 89
+ 13216 5
= 13225 542
imp 13226 89
all 13227
imp 13228 89
imp 13229 89
imp 10695 13230
imp 13231 89
imp 13232 768
imp 13224 13233
* 10723 1
+ 13235 17
= 13236 549
imp 13237 89
all 13238
imp 13239 89
imp 13240 89
imp 12803 13241
imp 13242 89
+ 13235 5
= 13244 549
imp 13245 89
all 13246
imp 13247 89
imp 13248 89
imp 10727 13249
imp 13250 89
imp 13251 119
imp 13243 13252
all 13253
= 617 720
imp 13255 89
all 13256
imp 13257 89
imp 13258 89
imp 616 13259
imp 13260 89
= 319 720
imp 13262 89
all 13263
imp 13264 89
imp 13265 89
imp 317 13266
imp 13267 89
imp 13268 119
imp 13261 13269
all 13270
all 13271
spec 636 142 1990
spec 13272 332 13273
spec 13254 5 13274
spec 13234 1 13275
imp 10704 13232
* 544 1
+ 13278 5
= 13279 549
imp 13280 89
all 13281
imp 13282 89
imp 13283 89
imp 548 13284
imp 13285 89
imp 558 13286
all 13287
= 720 348
imp 13289 89
all 13290
imp 13291 89
imp 13292 89
imp 337 13293
imp 13294 89
= 339 720
imp 13296 89
all 13297
imp 13298 89
imp 13299 89
imp 337 13300
imp 13301 89
imp 13295 13302
all 13303
all 13304
spec 641 142 1990
spec 13305 127 13306
spec 13288 17 13307
spec 13277 5 13308
mp 499 13309 1990
mp 13211 13276 13310
spec 13277 1 13308
mp 654 13312 1990
mp 13203 13311 13313
intro 13314
intro 13315
gen 13316
gen 13317
gen 13318
gen 13319
gen 13320
mp 661 13195 13321
intro 13322
mp 337 1990 1990
intro 13324
intro 13325
mp 354 1990 13326
intro 13327
dne 13328
mp 337 1990 13329
mp 352 1990 1990
intro 13331
intro 13332
mp 354 1990 13333
intro 13334
dne 13335
spec 13206 1 1990
* 458 5
+ 13338 17
= 13339 1
subst 4906 142 348 1990 12114
= 13339 42
= 500 491
spec 66 333 1990
spec 13343 1 13344
refl 339
law 13346
subst 13342 338 347 13345 13347
subst 13340 348 142 13341 13348
mp 340 13337 13349
intro 13350
mp 13208 1990 13351
intro 13352
gen 13353
mp 351 13336 13354
intro 13355
dne 13356
mp 343 13330 13357
intro 13358
intro 13359
gen 13360
gen 13361
gen 13362
gen 13363
mp 642 13323 13364
intro 13365
imp 603 89
all 13367
+ 598 17
= 599 13369
= 5846 6264
imp 13371 11216
spec 12106 17 12107
spec 13372 598 13373
+ 7819 142
= 13375 1
* 593 1
+ 13377 127
+ 7819 127
= 13378 13379
= 695 593
imp 13381 89
all 13382
imp 13383 89
+ 12224 127
= 13385 542
+ 13377 142
= 13387 542
imp 13388 219
imp 13386 13389
imp 10510 13390
= 2319 2724
imp 13392 89
all 13393
imp 13394 89
+ 12340 142
= 13396 549
* 2648 1
+ 13398 394
= 13399 549
imp 13400 219
imp 13397 13401
imp 13395 13402
all 13403
= 2649 2800
imp 13405 89
all 13406
imp 13407 89
+ 12527 394
= 13409 720
* 2724 1
+ 13411 17
= 13412 720
imp 13413 219
imp 13410 13414
imp 13408 13415
all 13416
all 13417
= 592 11108
imp 13419 89
all 13420
imp 13421 89
* 2800 5
+ 13423 127
= 13424 896
* 2800 1
+ 13426 17
= 13427 896
imp 13428 219
imp 13425 13429
imp 13422 13430
all 13431
all 13432
all 13433
all 12038
spec 611 394 1990
spec 13435 142 13436
spec 13434 17 13437
spec 13418 127 13438
spec 13404 1 13439
spec 13391 5 13440
mp 13384 13441 1990
mp 603 13442 1990
mp 600 13443 1990
mp 123 7396 13444
= 2319 2648
imp 13446 89
all 13447
imp 13448 89
= 13375 542
= 13378 542
imp 13451 294
imp 13450 13452
imp 13449 13453
= 2649 2724
imp 13455 89
all 13456
imp 13457 89
+ 12340 394
= 13459 549
+ 13398 142
= 13461 549
imp 13462 219
imp 13460 13463
imp 13458 13464
all 13465
= 2725 2800
imp 13467 89
all 13468
imp 13469 89
+ 12527 542
= 13471 720
imp 13472 13414
imp 13470 13473
all 13474
all 13475
spec 13434 127 13437
spec 13476 17 13477
spec 13466 5 13478
spec 13454 1 13479
mp 597 13480 1990
mp 600 13481 1990
mp 603 13482 1990
mp 219 13445 13483
subst 1399 5 1 13484 3463
subst 1205 1 5 13485 5371
refl 13369
law 13487
subst 13380 5 1 13486 13488
= 1 13385
refl 602
law 13491
subst 13490 602 394 1990 13492
subst 3361 602 13369 13489 13493
subst 13376 394 13369 13494 1990
mp 13370 13374 13495
mp 2259 1990 13496
intro 13497
gen 13498
mp 13368 1990 13499
intro 13500
dne 13501
mp 37 1990 13502
intro 13503
gen 13504
mp 620 1990 13505
intro 13506
dne 13507
intro 13508
mp 628 1990 1990
intro 13510
intro 13511
mp 630 1990 13512
intro 13513
dne 13514
mp 628 13509 13515
intro 13516
mp 317 1990 1990
intro 13518
intro 13519
mp 630 1990 13520
intro 13521
dne 13522
mp 317 13517 13523
intro 13524
mp 631 13525 1990
intro 13526
mp 621 1990 1990
intro 13528
intro 13529
mp 623 1990 13530
intro 13531
dne 13532
mp 621 13527 13533
intro 13534
intro 7296
intro 13536
mp 623 1990 13537
intro 13538
dne 13539
mp 616 13535 13540
intro 13541
mp 624 13542 1990
intro 13543
intro 13544
gen 13545
gen 13546
gen 13547
gen 13548
mp 637 13366 13549
intro 13550
s 13375
+ 13552 1
= 13553 13375
imp 13554 89
all 13555
imp 13556 89
spec 196 599 1990
+ 13385 1
= 13559 13375
imp 13560 89
all 13561
imp 13562 89
= 13553 13385
imp 13564 89
all 13565
imp 13566 89
* 2648 127
+ 13568 394
s 13569
+ 13570 1
+ 7832 142
= 13571 13572
imp 13573 89
all 13574
imp 13575 89
+ 13572 1
= 13577 5
imp 13578 89
all 13579
imp 13580 89
= 13571 5
imp 13582 89
all 13583
imp 13584 89
imp 13581 13585
imp 13576 13586
* 2724 142
+ 13588 542
s 13589
+ 13590 1
= 13591 17
imp 13592 89
all 13593
imp 13594 89
= 13591 5
imp 13596 89
all 13597
imp 13598 89
imp 123 13599
imp 13595 13600
all 13601
s 599
spec 140 13603 1990
spec 13602 602 13604
spec 13587 599 13605
+ 7819 593
+ 13607 1
= 13608 13385
imp 13609 89
all 13610
imp 13611 89
= 13553 13607
imp 13613 89
all 13614
imp 13615 89
+ 13568 2648
= 13571 13617
imp 13618 89
all 13619
imp 13620 89
+ 13617 1
= 13622 5
imp 13623 89
all 13624
imp 13625 89
imp 13626 13585
imp 13621 13627
+ 598 591
spec 13602 13629 13604
spec 13628 602 13630
+ 7819 591
+ 13632 1
= 13633 13607
imp 13634 89
all 13635
imp 13636 89
= 13553 13632
imp 13638 89
all 13639
imp 13640 89
+ 13568 593
= 13571 13642
imp 13643 89
all 13644
imp 13645 89
+ 13642 1
= 13647 5
imp 13648 89
all 13649
imp 13650 89
imp 13651 13585
imp 13646 13652
+ 598 313
spec 13602 13654 13604
spec 13653 13629 13655
= 13603 13654
= 13552 1
imp 13658 13585
spec 125 13603 1990
spec 13659 13654 13660
= 1 13632
addS 598 127
law 13663
refl 13654
law 13665
subst 13662 13654 13603 13664 13666
mp 13657 13661 13667
mp 13641 13656 13668
= 7820 7819
imp 13670 89
all 13671
imp 13672 89
+ 13568 1
= 13674 13568
imp 13675 89
all 13676
imp 13677 89
+ 13568 5
= 13647 13679
imp 13680 89
all 13681
imp 13682 89
imp 2845 13683
imp 13678 13684
+ 13588 1
= 13686 13588
imp 13687 89
all 13688
imp 13689 89
+ 13588 17
+ 13691 1
+ 13588 5
= 13692 13693
imp 13694 89
all 13695
imp 13696 89
imp 123 13697
imp 13690 13698
all 13699
* 2800 394
+ 13701 1
= 13702 127
imp 13703 89
all 13704
imp 13705 89
+ 13701 17
+ 13707 1
= 13708 150
imp 13709 89
all 13710
imp 13711 89
imp 123 13712
imp 13706 13713
all 13714
all 13715
spec 159 598 1990
spec 13716 598 13717
spec 13700 313 13718
spec 13685 591 13719
spec 107 598 1990
mp 13673 13720 13721
mp 597 13722 1990
mp 13637 13669 13723
mp 13616 13631 13724
+ 12224 1
= 13726 13385
imp 13727 89
all 13728
imp 13729 89
= 13608 12224
imp 13731 89
all 13732
imp 13733 89
= 13622 7832
imp 13735 89
all 13736
imp 13737 89
= 7833 5
imp 13739 89
all 13740
imp 13741 89
imp 13742 13626
imp 13738 13743
+ 13588 2724
+ 13745 1
= 13746 17
imp 13747 89
all 13748
imp 13749 89
= 13746 5
imp 13751 89
all 13752
imp 13753 89
imp 123 13754
imp 13750 13755
all 13756
spec 140 13629 1990
spec 13757 601 13758
spec 13744 602 13759
* 593 183
+ 13761 1
= 13762 12224
imp 13763 89
all 13764
imp 13765 89
= 13608 13761
imp 13767 89
all 13768
imp 13769 89
* 2648 313
= 13622 13771
imp 13772 89
all 13773
imp 13774 89
+ 13771 1
= 13776 5
imp 13777 89
all 13778
imp 13779 89
imp 13780 13626
imp 13775 13781
* 591 6
spec 13757 13783 13758
spec 13782 601 13784
= 13629 13783
= 13607 1
imp 13787 13626
spec 125 13629 1990
spec 13788 13783 13789
= 1 13761
mulS 591 5
law 13792
refl 13783
law 13794
subst 13791 13783 13629 13793 13795
mp 13786 13790 13796
mp 13770 13785 13797
= 2319 593
imp 13799 89
all 13800
imp 13801 89
= 2649 2648
imp 13803 89
all 13804
imp 13805 89
= 13776 12340
imp 13807 89
all 13808
imp 13809 89
imp 3293 13810
imp 13806 13811
= 2725 2724
imp 13813 89
all 13814
imp 13815 89
= 9094 12527
imp 13817 89
all 13818
imp 13819 89
imp 123 13820
imp 13816 13821
all 13822
= 2801 127
imp 13824 89
all 13825
imp 13826 89
* 2800 17
+ 13828 1
= 13829 163
imp 13830 89
all 13831
imp 13832 89
imp 123 13833
imp 13827 13834
all 13835
all 13836
spec 172 591 1990
spec 13837 591 13838
spec 13823 6 13839
spec 13812 1 13840
spec 107 591 1990
mp 13802 13841 13842
mp 201 13843 1990
mp 13766 13798 13844
mp 13734 13760 13845
= 602 602
spec 13728 17 1990
mp 13847 13848 13492
intro 13849
mp 13730 13846 13850
mp 13612 13725 13851
mp 13567 13606 13852
= 602 599
= 13385 1
imp 13855 13581
spec 125 602 1990
spec 13856 599 13857
= 1 13375
refl 599
law 13860
subst 13859 599 394 1990 13861
subst 13855 394 599 13862 1990
mp 13854 13858 13863
mp 13563 13853 13864
mp 13557 13558 13865
intro 13866
mp 201 13867 9819
intro 13868
dne 13869
intro 13870
intro 13871
intro 13872
gen 13873
gen 13874
gen 13875
gen 13876
gen 13877
gen 13878
mp 612 13551 13879
intro 13880
mp 219 8417 6981
imp 768 136
spec 125 5 1990
spec 13883 1 13884
subst 1205 1 5 1990 5371
mp 119 13885 13886
mp 123 1990 13887
intro 13888
mp 1321 13882 13889
intro 13890
gen 13891
gen 13892
mp 590 13881 13893
intro 13894
+ 5 347
= 13896 142
spec 4431 347 1990
* 5 458
+ 17 13899
= 13900 1
spec 4965 347 4966
subst 13901 348 142 13341 13902
mp 13897 13898 13903
intro 13904
mp 4433 1990 13905
intro 13906
gen 13907
mp 351 13336 13908
intro 13909
dne 13910
intro 13911
gen 13912
gen 13913
gen 13914
gen 13915
mp 587 13895 13916
intro 13917
* 1913 1
* 10691 17
s 13920
= 13919 13921
imp 13922 89
all 13923
imp 13924 89
imp 786 13925
all 13926
imp 13927 89
all 13928
imp 219 398
imp 259 13930
all 13931
* 2362 1
* 878 17
s 13934
= 13933 13935
imp 13936 89
all 13937
imp 13938 89
imp 453 13939
all 13940
imp 13941 89
all 13942
imp 13943 89
imp 13932 13944
imp 389 13945
spec 472 17 1990
spec 13946 5 13947
mp 523 13948 1990
mp 530 13949 1990
+ 10696 127
= 5 13951
imp 13952 89
all 13953
imp 13954 89
imp 13955 89
imp 13215 13956
imp 13957 89
imp 729 12475
imp 713 13959
all 13960
all 13961
imp 13962 89
imp 13958 13963
imp 13964 89
imp 13965 89
all 13966
imp 13967 89
s 13338
* 457 394
+ 13970 17
* 13969 13971
+ 394 13972
= 13973 492
imp 13974 89
all 13975
imp 13976 89
imp 13977 89
imp 490 13978
imp 13979 89
* 10723 127
s 13981
* 10722 549
+ 13983 142
* 13982 13984
+ 549 13985
= 13986 551
imp 13987 89
all 13988
imp 13989 89
imp 13990 89
imp 548 13991
imp 13992 89
imp 558 13993
imp 541 13994
all 13995
all 13996
imp 13997 89
imp 13980 13998
imp 13999 89
s 338
* 332 142
+ 14002 5
* 14001 14003
+ 142 14004
spec 13966 14005 1990
= 25 457
imp 14007 89
all 14008
imp 14009 89
spec 7936 332 7937
= 143 457
imp 14012 89
all 14013
imp 14014 89
imp 2849 136
imp 11989 14016
= 143 17
imp 14018 89
all 14019
imp 14020 89
imp 123 665
imp 14021 14022
all 14023
spec 140 5 1990
spec 14024 127 14025
spec 14017 332 14026
mp 4351 14027 1990
+ 862 1
= 14029 457
imp 14030 89
all 14031
imp 14032 89
= 143 862
imp 14034 89
all 14035
imp 14036 89
= 2837 1014
imp 14038 89
all 14039
imp 14040 89
+ 1014 1
= 14042 5
imp 14043 89
all 14044
imp 14045 89
imp 14046 2849
imp 14041 14047
spec 2863 8732 2864
spec 14048 332 14049
= 127 8732
spec 6851 8732 6852
= 1 862
spec 56 127 1990
refl 8732
law 14055
subst 14053 8732 127 14054 14056
mp 14051 14052 14057
mp 14037 14050 14058
= 14042 598
imp 14060 89
all 14061
imp 14062 89
imp 2849 14063
imp 11951 14064
= 246 593
imp 14066 89
all 14067
imp 14068 89
+ 8672 1
= 14070 12224
imp 14071 89
all 14072
imp 14073 89
imp 123 14074
imp 14069 14075
all 14076
= 14070 163
imp 14078 89
all 14079
imp 14080 89
imp 123 14081
imp 523 14082
all 14083
all 14084
spec 172 51 1990
spec 14085 183 14086
spec 14077 127 14087
spec 14065 127 14088
spec 250 17 1990
mp 11947 14089 14090
spec 107 127 1990
mp 8189 14091 14092
mp 14033 14059 14093
mp 14015 14028 14094
mp 14010 14011 14095
mp 490 1990 14096
* 1 14003
+ 14098 142
* 14099 333
+ 14100 5
= 14005 14101
spec 13975 14099 1990
s 500
* 14104 13971
+ 394 14105
* 1 13971
+ 14107 394
* 14108 458
+ 14109 17
= 14106 14110
s 13216
* 10690 542
+ 14113 5
* 14112 14114
+ 542 14115
* 1 14114
+ 14117 542
* 14118 10691
+ 14119 5
= 14116 14120
all 14121
s 13235
* 10722 17
+ 14124 5
* 14123 14125
+ 17 14126
* 1 14125
+ 14128 17
* 14129 10723
+ 14130 5
= 14127 14131
all 14132
all 14133
spec 485 332 1990
spec 14134 142 14135
spec 14122 5 14136
spec 14111 1 14137
mp 14102 14103 14138
intro 14139
mp 13977 14097 14140
intro 14141
mp 13980 1990 14142
= 13278 13985
imp 14144 89
all 14145
imp 14146 89
= 720 12846
imp 14148 89
all 14149
imp 14150 89
imp 14151 89
imp 12845 14152
imp 14153 89
* 914 1
= 14155 5
imp 14156 89
all 14157
imp 14158 89
+ 720 5
= 14160 12846
imp 14161 89
all 14162
imp 14163 89
imp 14164 89
imp 12845 14165
imp 14166 89
imp 14159 14167
imp 14154 14168
+ 14113 127
* 13921 14170
= 184 2672
imp 14172 89
all 14173
imp 14174 89
+ 2677 17
= 896 14176
imp 14177 89
all 14178
imp 14179 89
imp 14180 89
imp 14175 14181
imp 14182 89
* 2672 1
= 14184 5
imp 14185 89
all 14186
imp 14187 89
+ 896 5
= 14189 14176
imp 14190 89
all 14191
imp 14192 89
imp 14193 89
imp 14175 14194
imp 14195 89
imp 14188 14196
imp 14183 14197
all 14198
* 898 1
= 14200 5
imp 14201 89
all 14202
imp 14203 89
+ 903 5
= 14205 905
imp 14206 89
all 14207
imp 14208 89
imp 14209 89
imp 902 14210
imp 14211 89
imp 14204 14212
imp 912 14213
all 14214
all 14215
+ 949 5
= 14217 492
imp 14218 89
all 14219
imp 14220 89
imp 14221 89
imp 490 14222
imp 14223 89
imp 504 14224
imp 10812 14225
all 14226
all 14227
all 14228
spec 518 542 1990
spec 14229 394 14230
spec 14216 5 14231
spec 14199 1 14232
spec 14169 14171 14233
mp 558 14234 1990
= 13278 13982
imp 14236 89
all 14237
imp 14238 89
* 2648 549
s 14240
* 14241 142
s 14242
= 14155 14243
imp 14244 89
all 14245
imp 14246 89
* 14243 5
= 14155 14248
imp 14249 89
all 14250
imp 14251 89
imp 14247 14252
= 14184 17
imp 14254 89
all 14255
imp 14256 89
= 14184 69
imp 14258 89
all 14259
imp 14260 89
imp 14257 14261
all 14262
spec 279 1913 1990
spec 14263 13921 14264
spec 14253 14170 14265
* 2321 1
= 14267 14243
imp 14268 89
all 14269
imp 14270 89
imp 2799 14271
spec 14272 5 1990
mp 541 14273 1990
mp 14239 14266 14274
mp 14147 14235 14275
intro 14276
intro 14277
gen 14278
gen 14279
mp 13997 14143 14280
intro 14281
mp 14000 14006 14282
intro 14283
mp 13968 1990 14284
intro 14285
gen 14286
mp 13929 13950 14287
intro 14288
dne 14289
intro 14290
intro 14291
intro 14292
gen 14293
gen 14294
gen 14295
gen 14296
mp 582 13918 14297
intro 14298
mp 490 1990 1990
intro 14300
intro 14301
mp 498 1990 14302
intro 14303
dne 14304
mp 490 1990 14305
mp 496 1990 1990
intro 14307
intro 14308
mp 498 1990 14309
intro 14310
dne 14311
+ 542 17
= 14313 13951
imp 14314 89
all 14315
imp 14316 89
= 13216 17
imp 14318 89
all 14319
+ 549 127
+ 10728 142
= 14321 14322
imp 14323 89
all 14324
imp 14325 89
* 8 10691
+ 14327 127
= 14313 14328
spec 14324 8 1990
* 18 10723
+ 14331 142
= 6264 14332
* 5 10691
+ 14334 127
refl 542
law 14336
subst 2905 542 14335 1990 14337
* 17 10723
+ 14339 142
+ 14340 1
= 14341 14332
* 10723 5
= 1 14343
refl 13216
law 14345
subst 14344 13216 17 1990 14346
subst 1501 17 13216 14347 2252
+ 14340 14343
= 14349 1
* 1 3898
* 5 3898
* 5 394
+ 14353 127
+ 14352 14354
+ 5 14355
+ 4136 14356
+ 14351 14357
+ 1 14358
= 1 14332
= 14332 1
+ 14352 14353
+ 5 14362
+ 4136 14363
+ 14351 14364
+ 1 14365
+ 14366 127
* 5 3964
* 17 3964
+ 14369 5838
+ 17 14370
+ 5980 14371
+ 14368 14372
+ 5 14373
+ 14374 142
= 14375 1
+ 14365 127
+ 1 14377
+ 14373 142
+ 5 14379
= 14380 8
= 14379 1
+ 14364 127
+ 14351 14383
+ 14372 142
+ 14368 14385
+ 14368 1
= 14386 14387
= 14385 1
+ 14363 127
+ 4136 14390
+ 14371 142
+ 5980 14392
+ 5980 1
= 14393 14394
= 14392 1
+ 14362 127
+ 5 14397
+ 14370 142
+ 17 14399
= 14400 25
+ 14370 1
+ 5838 1
+ 14369 14403
= 14402 14404
* 542 549
* 127 14406
+ 14407 5
+ 14408 1
+ 14407 8
= 14409 14410
all 14411
spec 23 14352 1990
spec 14412 14353 14413
spec 14405 127 14414
refl 14398
law 14416
subst 14401 14397 14355 14415 14417
+ 14371 1
+ 17 14402
= 14419 14420
spec 9622 14362 9623
spec 14421 127 14422
subst 14396 14398 14356 14418 14423
refl 14391
law 14425
subst 14395 14390 14356 14424 14426
+ 14372 1
+ 5980 14419
= 14428 14429
+ 5982 5
+ 14431 1
+ 5982 8
= 14432 14433
all 14434
spec 23 4136 1990
spec 14435 14363 14436
spec 14430 127 14437
subst 14389 14391 14357 14427 14438
refl 14384
law 14440
subst 14388 14383 14357 14439 14441
+ 14373 1
+ 14368 14428
= 14443 14444
* 17 14406
+ 14446 5
+ 14447 1
+ 14446 8
= 14448 14449
all 14450
spec 23 14351 1990
spec 14451 14364 14452
spec 14445 127 14453
subst 14382 14384 14358 14442 14454
refl 14378
law 14456
subst 14381 14377 14358 14455 14457
+ 14374 1
+ 5 14443
= 14459 14460
spec 23 1 1990
spec 22 14365 14462
spec 14461 127 14463
subst 14376 14378 14359 14458 14464
= 14332 5846
= 14331 1
+ 3898 394
+ 51 14468
* 13 14469
+ 3964 542
+ 51 14471
* 6680 14472
= 14473 1
+ 14351 4136
+ 1 14475
+ 14476 14363
+ 14368 5980
+ 5 14478
+ 14479 14371
= 14480 1
+ 14475 14363
+ 1 14482
+ 14478 14371
+ 5 14484
= 14485 8
+ 14478 1
+ 14368 14394
= 14487 14488
spec 14451 4136 14452
spec 14489 14363 14490
refl 14483
law 14492
subst 14486 14482 14365 14491 14493
+ 14479 1
+ 5 14487
= 14495 14496
spec 22 14475 14462
spec 14497 14363 14498
subst 14481 14483 14366 14494 14499
* 1 14469
* 5 14469
+ 14501 14502
* 5 14472
* 17 14472
+ 14504 14505
= 14506 1
+ 14476 14502
+ 14479 14505
= 14509 14495
= 14505 1
* 5 14468
+ 9315 14512
* 17 14471
+ 3664 14514
= 14515 1
+ 5 14512
+ 17 14514
= 14518 25
+ 3964 1
* 17 14520
+ 14369 70
= 14521 14522
* 127 8
+ 163 268
= 14524 14525
all 14526
spec 74 5 1990
spec 14527 3898 14528
spec 14523 394 14529
refl 14517
law 14531
subst 14519 14512 14362 14530 14532
+ 1 14514
= 14515 14534
refl 14513
law 14536
subst 14535 9315 5 8004 14537
subst 14516 14517 14363 14533 14538
* 17 246
+ 3664 70
= 14540 14541
spec 14527 51 14528
spec 14542 14468 14543
subst 14511 14513 14363 14539 14544
refl 14508
law 14546
subst 14510 14502 14363 14545 14547
+ 1 14505
= 14506 14549
= 14504 1
* 1 14468
+ 52 14552
* 5 14471
+ 9315 14554
= 14555 1
+ 1 14552
+ 5 14554
= 14558 8
* 5 14520
+ 14368 59
= 14560 14561
spec 73 3898 9326
spec 14562 394 14563
refl 14557
law 14565
subst 14559 14552 14475 14564 14566
+ 1 14554
= 14555 14568
refl 14553
law 14570
subst 14569 52 1 9319 14571
subst 14556 14557 14476 14567 14572
spec 9325 14468 9327
subst 14551 14553 14476 14573 14574
refl 14503
law 14576
subst 14550 14501 14476 14575 14577
subst 14507 14508 14477 14548 14578
* 6680 1
+ 59 70
= 14580 14581
spec 80 1 1990
spec 79 5 14583
spec 14582 14469 14584
subst 14474 14503 14477 14579 14585
subst 14474 14477 14366 14500 14586
* 13 10691
* 6680 10723
= 14589 14580
= 10723 1
+ 14468 51
+ 14471 51
= 14593 1
+ 51 394
+ 3898 14595
+ 3964 246
+ 51 14520
= 14597 14598
+ 14406 8
+ 14406 1
+ 5 14601
= 14600 14602
all 14603
spec 34 3898 1990
spec 14604 51 14605
spec 14599 394 14606
+ 394 51
+ 3898 14608
+ 542 51
+ 3964 14610
= 14611 14520
spec 6336 51 6337
refl 14609
law 14614
subst 14612 14608 14595 14613 14615
+ 14471 1
+ 3964 2852
= 14617 14618
+ 14406 5
+ 14620 1
= 14621 14600
all 14622
spec 23 3898 1990
spec 14623 394 14624
spec 14619 51 14625
subst 14594 14609 14596 14616 14626
subst 14594 14596 14469 14607 14627
s 14468
= 1 14593
+ 14468 0
s 14631
+ 14471 0
s 14633
= 14634 208
add0 14468
law 14636
refl 14632
law 14638
subst 14635 14631 14468 14637 14639
addS 14468 0
law 14641
subst 14594 14632 14629 14640 14642
refl 14592
law 14644
subst 14630 14592 14629 14643 14645
= 10723 208
= 10722 1
* 9005 394
* 14595 542
= 14650 1
+ 394 3898
spec 6336 3898 6337
+ 1014 3898
+ 847 3964
+ 1 3964
= 14655 14656
spec 56 394 1990
refl 14654
law 14659
subst 14657 1014 394 14658 14660
* 14595 1
+ 55 1588
= 14662 14663
spec 2154 142 2155
spec 14664 394 14665
subst 14651 14654 14652 14661 14666
subst 14651 14652 14468 14653 14667
= 10722 5865
= 593 1
spec 5972 51 5973
= 1 14608
= 14608 1
+ 394 0
s 14674
= 14675 208
add0 142
law 14677
refl 9039
law 14679
subst 14676 9038 142 14678 14680
addS 142 0
law 14682
subst 14673 9039 591 14681 14683
refl 9034
law 14685
subst 14672 9034 591 14684 14686
subst 14670 9034 9005 14671 14687
refl 10690
law 14689
subst 14669 591 9005 14688 14690
subst 14648 14649 14468 14668 14691
refl 10691
law 14693
subst 14647 10690 14468 14692 14694
subst 14591 14629 14592 14646 14695
subst 14591 14592 14469 14628 14696
refl 14588
law 14698
subst 14590 10691 14469 14697 14699
= 14331 10728
refl 14327
law 14702
subst 14701 8 13 6702 14703
subst 14467 14588 14470 14700 14704
subst 14467 14470 14366 14587 14705
refl 14328
law 14707
subst 14466 14327 14366 14706 14708
subst 14361 14367 14359 14465 14709
subst 14360 14328 14359 14710 14708
+ 14356 14476
+ 5838 142
+ 14369 14713
+ 17 14714
+ 14715 14479
= 14716 1
+ 4136 14355
+ 14351 14718
+ 1 14719
+ 5 14720
+ 5980 14714
+ 14368 14722
+ 5 14723
+ 17 14724
= 14725 1
+ 5 14719
+ 1 14727
+ 17 14723
+ 5 14729
= 14730 8
= 14729 1
+ 5 14718
+ 14351 14733
+ 17 14722
+ 14368 14735
= 14736 14387
+ 17 14394
+ 5980 25
= 14738 14739
spec 9606 4136 9607
spec 14740 14355 14741
refl 14734
law 14743
subst 14737 14733 14357 14742 14744
+ 17 14387
+ 14368 25
= 14746 14747
spec 9606 14351 9607
spec 14748 14718 14749
subst 14732 14734 14358 14745 14750
refl 14728
law 14752
subst 14731 14727 14358 14751 14753
spec 9606 1 9607
spec 32 14719 14755
subst 14726 14728 14359 14754 14756
+ 14355 14476
+ 5 14758
+ 14714 14479
+ 17 14760
= 14761 25
= 14760 1
+ 4136 14354
+ 14351 14764
+ 1 14765
+ 14352 14766
+ 5980 14713
+ 14368 14768
+ 5 14769
+ 14369 14770
= 14771 1
+ 14352 14765
+ 1 14773
+ 14369 14769
+ 5 14775
= 14776 8
= 14775 1
+ 14352 14764
+ 14351 14779
+ 14369 14768
+ 14368 14781
= 14782 14387
+ 14369 14394
+ 14369 1
+ 5980 14785
= 14784 14786
+ 14407 1
+ 5 14788
= 14410 14789
all 14790
spec 34 14352 1990
spec 14791 4136 14792
spec 14787 14354 14793
refl 14780
law 14795
subst 14783 14779 14718 14794 14796
+ 14369 14387
+ 14368 14785
= 14798 14799
spec 14791 14351 14792
spec 14800 14764 14801
subst 14778 14780 14719 14797 14802
refl 14774
law 14804
subst 14777 14773 14719 14803 14805
+ 14369 8
+ 5 14785
= 14807 14808
spec 14791 1 14792
spec 14809 14765 14810
subst 14772 14774 14720 14806 14811
+ 14354 14476
+ 14352 14813
+ 14713 14479
+ 14369 14815
= 14816 14785
= 14815 1
+ 4136 127
+ 14351 14819
+ 1 14820
+ 14353 14821
+ 5980 142
+ 14368 14823
+ 5 14824
+ 5838 14825
= 14826 1
+ 14353 14820
+ 1 14828
+ 5838 14824
+ 5 14830
= 14831 8
= 14830 1
+ 14353 14819
+ 14351 14834
+ 5838 14823
+ 14368 14836
= 14837 14387
+ 5838 14394
+ 5980 14403
= 14839 14840
+ 5908 8
+ 5908 1
+ 5 14843
= 14842 14844
all 14845
spec 34 14353 1990
spec 14846 4136 14847
spec 14841 127 14848
refl 14835
law 14850
subst 14838 14834 14764 14849 14851
+ 5838 14387
+ 14368 14403
= 14853 14854
spec 14846 14351 14847
spec 14855 14819 14856
subst 14833 14835 14765 14852 14857
refl 14829
law 14859
subst 14832 14828 14765 14858 14860
+ 5838 8
+ 5 14403
= 14862 14863
spec 14846 1 14847
spec 14864 14820 14865
subst 14827 14829 14766 14861 14866
+ 127 14476
+ 14353 14868
+ 142 14479
+ 5838 14870
= 14871 14403
= 14870 1
+ 127 14475
+ 1 14874
+ 142 14478
+ 5 14876
= 14877 8
= 14876 1
+ 127 4136
+ 14351 14880
+ 142 5980
+ 14368 14882
= 14883 14387
spec 5847 4136 5848
refl 14881
law 14886
subst 14884 14880 14819 14885 14887
+ 142 14387
+ 14368 143
= 14889 14890
+ 394 8
+ 5 2837
= 14892 14893
all 14894
spec 34 127 1990
spec 14895 14351 14896
spec 14891 4136 14897
subst 14879 14881 14820 14888 14898
refl 14875
law 14900
subst 14878 14874 14820 14899 14901
+ 142 8
+ 5 143
= 14903 14904
spec 14895 1 14896
spec 14905 14475 14906
subst 14873 14875 14821 14902 14907
refl 14869
law 14909
subst 14872 14868 14821 14908 14910
+ 14713 1
+ 5838 143
= 14912 14913
+ 5908 5
+ 14915 1
= 14916 14842
all 14917
spec 23 14353 1990
spec 14918 127 14919
spec 14914 14476 14920
subst 14818 14869 14822 14911 14921
subst 14818 14822 14766 14867 14922
refl 14814
law 14924
subst 14817 14813 14766 14923 14925
+ 14714 1
+ 14369 14912
= 14927 14928
spec 14412 14354 14413
spec 14929 14476 14930
subst 14763 14814 14767 14926 14931
subst 14763 14767 14720 14812 14932
refl 14759
law 14934
subst 14762 14758 14720 14933 14935
+ 14715 1
+ 17 14927
= 14937 14938
spec 9622 14355 9623
spec 14939 14476 14940
subst 14717 14759 14721 14936 14941
subst 14717 14721 14359 14757 14942
+ 14356 13216
+ 14715 14343
= 14945 14937
= 14343 1
* 14469 1
* 14472 5
= 14949 1
* 14468 1
+ 55 14951
* 14471 5
+ 2131 14953
= 14954 1
+ 1 14951
+ 5 14953
= 14957 8
= 14953 1
+ 4185 1588
* 3964 5
+ 14961 3978
= 14962 1
+ 14351 1588
+ 14368 3978
= 14965 14387
= 2747 5865
spec 66 394 1990
spec 14967 1 14968
refl 14964
law 14970
subst 14966 1588 4136 14969 14971
= 14962 7001
= 14961 1
* 142 4136
* 394 5980
= 14976 1
* 2274 394
* 14353 1
* 5 1588
= 14979 14980
spec 85 142 4254
spec 14981 394 14982
* 1620 394
* 1586 542
= 14985 5865
spec 4137 1 4138
refl 14984
law 14988
subst 14986 1620 2274 14987 14989
= 1 14985
spec 9845 1 9846
spec 4170 394 14992
subst 14991 14984 14975 14993 14989
subst 14977 14984 14978 14990 14994
subst 14977 14978 14351 14983 14995
* 394 3978
= 14997 1588
refl 4186
law 14999
subst 14998 1588 4136 14969 15000
* 3964 1
* 394 2747
= 15002 15003
spec 9845 394 9846
spec 15004 1 15005
subst 14974 4186 14975 15001 15006
subst 14974 14975 14351 14996 15007
refl 14960
law 15009
subst 14973 4185 14351 15008 15010
subst 14963 14964 14475 14972 15011
* 14471 1
+ 15002 2747
= 15013 15014
* 14620 1
* 14406 1
+ 15017 59
= 15016 15018
all 15019
spec 80 3898 1990
spec 15020 394 15021
spec 15015 1 15022
subst 14959 14960 14475 15012 15023
refl 14956
law 15025
subst 14958 14951 14475 15024 15026
+ 1 14953
= 14954 15028
refl 14952
law 15030
subst 15029 55 1 8715 15031
subst 14955 14956 14476 15027 15032
* 14472 1
+ 55 15013
= 15034 15035
spec 2154 14468 2155
spec 15036 1 15037
subst 14950 14952 14476 15033 15038
= 14343 64
subst 15040 10691 14469 14697 14346
subst 14947 14948 14476 15039 15041
refl 14944
law 15043
subst 14946 13216 14476 15042 15044
+ 1 14343
= 14349 15046
= 14340 1
= 14340 5846
= 14339 1
= 14339 70
refl 14334
law 15052
subst 15051 10691 14469 14697 15053
subst 15050 14502 14363 14545 15054
refl 14335
law 15056
subst 15049 14334 14363 15055 15057
subst 15048 14390 14356 14424 15058
+ 14335 13216
refl 15060
law 15061
subst 15047 14335 14356 15059 15062
subst 14350 14944 14712 15045 15063
subst 14350 14712 14359 14943 15064
subst 14350 14359 14328 14711 15065
subst 14342 13216 17 14348 15066
subst 14333 14335 542 14338 15067
mp 14329 14330 15068
intro 15069
mp 14326 1990 15070
intro 15071
gen 15072
mp 14320 1990 15073
intro 15074
dne 15075
mp 14317 1990 15076
intro 15077
gen 15078
mp 495 14312 15079
intro 15080
dne 15081
mp 509 14306 15082
intro 15083
intro 15084
intro 15085
gen 15086
gen 15087
gen 15088
gen 15089
gen 15090
mp 519 14299 15091
intro 15092
* 696 752
+ 127 15094
= 15095 1
* 1 2272
* 17 8021
* 1 15098
+ 17 929
+ 5 15100
+ 15099 15101
+ 4238 15102
+ 15097 15103
+ 64 15104
* 5 752
+ 15106 127
* 15107 591
+ 15108 17
= 1 15109
= 15109 1
+ 15099 15100
+ 4238 15112
+ 15097 15113
+ 64 15114
+ 15115 5
* 5 945
* 127 8069
* 5 15118
+ 127 2270
+ 15119 15120
+ 4141 15121
+ 15117 15122
+ 1069 15123
+ 15124 17
= 15125 1
+ 15114 5
+ 64 15127
+ 15123 17
+ 1069 15129
+ 1069 1
= 15130 15131
= 15129 1
+ 15113 5
+ 15097 15134
+ 15122 17
+ 15117 15136
+ 15117 1
= 15137 15138
= 15136 1
+ 15112 5
+ 4238 15141
+ 15121 17
+ 4141 15143
+ 4141 1
= 15144 15145
= 15143 1
+ 15100 5
+ 15099 15148
+ 15120 17
+ 15119 15150
+ 15119 1
= 15151 15152
= 15150 1
+ 5 929
+ 17 15155
+ 127 25
+ 17 128
= 15157 15158
all 14905
spec 34 17 1990
spec 15160 5 15161
spec 15159 929 15162
+ 929 5
+ 17 15164
+ 2270 17
+ 127 15166
= 15167 128
+ 2270 1
+ 1 2270
= 15169 15170
spec 15 929 1990
spec 15171 5 15172
refl 15165
law 15174
subst 15168 15164 15155 15173 15175
+ 15120 1
+ 127 15169
= 15177 15178
= 6741 14903
all 15180
spec 23 17 1990
spec 15181 929 15182
spec 15179 5 15183
subst 15154 15165 15156 15176 15184
subst 15154 15156 15101 15163 15185
refl 15149
law 15187
subst 15153 15148 15101 15186 15188
+ 15121 1
+ 15119 15177
= 15190 15191
* 142 8170
* 17 15193
+ 15194 5
+ 15195 1
+ 15194 8
= 15196 15197
all 15198
spec 23 15099 1990
spec 15199 15100 15200
spec 15192 5 15201
subst 15147 15149 15102 15189 15202
refl 15142
law 15204
subst 15146 15141 15102 15203 15205
+ 15122 1
+ 4141 15190
= 15207 15208
* 17 3898
+ 15210 5
+ 15211 1
+ 15210 8
= 15212 15213
all 15214
spec 23 4238 1990
spec 15215 15112 15216
spec 15209 5 15217
subst 15140 15142 15103 15206 15218
refl 15135
law 15220
subst 15139 15134 15103 15219 15221
+ 15123 1
+ 15117 15207
= 15223 15224
* 17 3814
+ 15226 5
+ 15227 1
+ 15226 8
= 15228 15229
all 15230
spec 23 15097 1990
spec 15231 15113 15232
spec 15225 5 15233
subst 15133 15135 15104 15222 15234
refl 15128
law 15236
subst 15132 15127 15104 15235 15237
+ 15124 1
+ 1069 15223
= 15239 15240
+ 15164 1
+ 929 8
= 15242 15243
all 15244
spec 23 64 1990
spec 15245 15114 15246
spec 15241 5 15247
subst 15126 15128 15105 15238 15248
= 15109 42
= 15108 1
+ 4238 17
+ 64 15252
* 15253 9003
+ 4141 127
+ 1069 15255
* 15256 9005
= 15257 1
+ 64 15097
+ 15259 15113
+ 1069 15117
+ 15261 1
+ 1069 15138
= 15262 15263
spec 15245 15097 15246
spec 15264 15113 15265
* 64 9003
* 15252 9003
+ 15267 15268
* 1069 9005
* 15255 9005
+ 15270 15271
= 15272 1
+ 15259 15268
+ 15261 15271
= 15275 15262
= 15271 1
+ 4238 15099
+ 15278 15100
+ 4141 15119
+ 15280 1
+ 4141 15152
= 15281 15282
spec 15215 15099 15216
spec 15283 15100 15284
* 4238 9003
* 17 9003
+ 15286 15287
* 4141 9005
* 127 9005
+ 15289 15290
= 15291 1
+ 15278 15287
+ 15280 15290
= 15294 15281
= 15290 1
+ 3664 929
* 127 51
+ 15298 2270
= 15299 15170
refl 15297
law 15301
subst 15300 3664 17 3665 15302
* 127 246
+ 15298 268
= 15304 15305
* 142 8
+ 761 1620
= 15307 15308
all 15309
spec 74 17 1990
spec 15310 51 15311
spec 15306 127 15312
subst 15296 15297 15100 15303 15313
refl 15293
law 15315
subst 15295 15287 15100 15314 15316
+ 1 15290
= 15291 15318
= 15289 1
* 4238 51
* 4238 127
+ 15321 15322
* 4141 51
* 4141 142
+ 15324 15325
= 15326 1
+ 4238 15322
+ 4141 15325
= 15329 15145
= 15325 1
* 929 127
* 1 15332
* 2270 142
* 5 15334
= 15335 59
spec 4306 127 4307
refl 15333
law 15338
subst 15336 15332 15098 15337 15339
* 4141 1
* 5 4304
= 15341 15342
spec 85 929 4254
spec 15343 127 15344
subst 15331 15333 15099 15340 15345
refl 15328
law 15347
subst 15330 15322 15099 15346 15348
+ 1 15325
= 15326 15350
spec 53 4238 1990
refl 15323
law 15353
subst 15351 15321 4238 15352 15354
subst 15327 15328 15278 15349 15355
* 4141 246
+ 15324 15341
= 15357 15358
* 15210 8
* 15210 5
* 15210 1
+ 15361 15362
= 15360 15363
all 15364
spec 74 4238 1990
spec 15365 51 15366
spec 15359 127 15367
subst 15320 15323 15278 15356 15368
refl 15288
law 15370
subst 15319 15286 15278 15369 15371
subst 15292 15293 15279 15317 15372
* 15255 1
+ 15341 268
= 15374 15375
* 15211 1
+ 15362 59
= 15377 15378
all 15379
spec 80 4238 1990
spec 15380 17 15381
spec 15376 9003 15382
subst 15277 15288 15279 15373 15383
subst 15277 15279 15113 15285 15384
refl 15274
law 15386
subst 15276 15268 15113 15385 15387
+ 1 15271
= 15272 15389
= 15270 1
* 64 51
* 64 127
+ 15392 15393
* 1069 51
* 1069 142
+ 15395 15396
= 15397 1
+ 64 15393
+ 1069 15396
= 15400 15131
* 1069 1
* 5 70
= 15402 15403
spec 85 5 4254
spec 15404 127 15405
refl 15399
law 15407
subst 15401 15393 15097 15406 15408
+ 1 15396
= 15397 15410
spec 53 64 1990
refl 15394
law 15413
subst 15411 15392 64 15412 15414
subst 15398 15399 15259 15409 15415
* 1069 246
+ 15395 15402
= 15417 15418
* 929 8
* 929 5
+ 15421 4276
= 15420 15422
all 15423
spec 74 64 1990
spec 15424 51 15425
spec 15419 127 15426
subst 15391 15394 15259 15416 15427
refl 15269
law 15429
subst 15390 15267 15259 15428 15430
subst 15273 15274 15260 15388 15431
* 15256 1
+ 15402 15374
= 15433 15434
* 15164 1
+ 4276 59
= 15436 15437
all 15438
spec 80 64 1990
spec 15439 15252 15440
spec 15435 9003 15441
subst 15258 15269 15260 15432 15442
subst 15258 15260 15115 15266 15443
* 15253 313
* 15256 591
= 15446 15433
refl 15445
law 15448
subst 15447 313 9003 9050 15449
* 1 591
= 15108 15451
= 15107 1
+ 64 4238
+ 15454 17
+ 1069 4141
+ 15456 1
+ 1069 15145
= 15457 15458
spec 15245 4238 15246
spec 15459 17 15460
= 15107 6264
= 15106 1
* 1 15155
* 5 25
+ 1069 59
= 15465 15466
spec 73 5 9326
spec 15467 929 15468
= 15106 59
= 752 1
= 752 42
refl 475
law 15473
subst 15472 378 929 2280 15474
subst 15471 15164 15155 15173 15475
refl 478
law 15477
subst 15470 475 15155 15476 15478
subst 15463 15464 15454 15469 15479
refl 479
law 15481
subst 15462 478 15454 15480 15482
subst 15453 15455 15253 15461 15483
refl 480
law 15485
subst 15452 479 15253 15484 15486
subst 15251 15445 15254 15450 15487
subst 15251 15254 15115 15444 15488
refl 481
law 15490
subst 15250 480 15115 15489 15491
subst 15111 15116 15105 15249 15492
subst 15110 481 15105 15493 15491
+ 15099 15155
+ 4238 15495
+ 15097 15496
+ 64 15497
+ 17 15498
+ 17 2270
+ 15119 15500
+ 4141 15501
+ 15117 15502
+ 1069 15503
+ 127 15504
= 15505 1
+ 17 15497
+ 64 15507
+ 127 15503
+ 1069 15509
= 15510 15131
= 15509 1
+ 17 15496
+ 15097 15513
+ 127 15502
+ 15117 15515
= 15516 15138
= 15515 1
+ 17 15495
+ 4238 15519
+ 127 15501
+ 4141 15521
= 15522 15145
= 15521 1
+ 15099 15156
+ 127 15500
+ 15119 15526
= 15527 15152
refl 15525
law 15529
subst 15528 15156 15101 15163 15530
+ 127 15152
+ 15119 128
= 15532 15533
spec 15160 15099 15161
spec 15534 15155 15535
subst 15524 15525 15102 15531 15536
refl 15520
law 15538
subst 15523 15519 15102 15537 15539
+ 127 15145
+ 4141 128
= 15541 15542
spec 15160 4238 15161
spec 15543 15495 15544
subst 15518 15520 15103 15540 15545
refl 15514
law 15547
subst 15517 15513 15103 15546 15548
+ 127 15138
+ 15117 128
= 15550 15551
spec 15160 15097 15161
spec 15552 15496 15553
subst 15512 15514 15104 15549 15554
refl 15508
law 15556
subst 15511 15507 15104 15555 15557
+ 127 15131
+ 1069 128
= 15559 15560
spec 15160 64 15161
spec 15561 15497 15562
subst 15506 15508 15105 15558 15563
= 15095 128
= 15094 1
+ 1 3629
+ 51 15567
* 15568 15155
+ 5 3856
+ 51 15570
* 15571 15500
= 15572 1
+ 15097 15278
+ 64 15574
+ 15155 15575
+ 15117 15280
+ 1069 15577
+ 15500 15578
= 15579 1
+ 15099 929
+ 4238 15581
+ 15097 15582
+ 64 15583
+ 5 15584
+ 15119 2270
+ 4141 15586
+ 15117 15587
+ 1069 15588
+ 17 15589
= 15590 1
+ 5 15583
+ 64 15592
+ 17 15588
+ 1069 15594
= 15595 15131
= 15594 1
+ 5 15582
+ 15097 15598
+ 17 15587
+ 15117 15600
= 15601 15138
= 15600 1
+ 5 15581
+ 4238 15604
+ 17 15586
+ 4141 15606
= 15607 15145
+ 17 15152
+ 15119 25
= 15609 15610
spec 9606 15099 9607
spec 15611 929 15612
refl 15605
law 15614
subst 15608 15604 15495 15613 15615
+ 17 15145
+ 4141 25
= 15617 15618
spec 9606 4238 9607
spec 15619 15581 15620
subst 15603 15605 15496 15616 15621
refl 15599
law 15623
subst 15602 15598 15496 15622 15624
+ 17 15138
+ 15117 25
= 15626 15627
spec 9606 15097 9607
spec 15628 15582 15629
subst 15597 15599 15497 15625 15630
refl 15593
law 15632
subst 15596 15592 15497 15631 15633
+ 17 15131
+ 1069 25
= 15635 15636
spec 9606 64 9607
spec 15637 15583 15638
subst 15591 15593 15498 15634 15639
+ 929 15575
+ 5 15641
+ 2270 15578
+ 17 15643
= 15644 25
= 15643 1
+ 929 15574
+ 64 15647
+ 2270 15577
+ 1069 15649
= 15650 15131
= 15649 1
+ 929 15278
+ 15097 15653
+ 2270 15280
+ 15117 15655
= 15656 15138
= 15655 1
+ 929 15099
+ 4238 15659
+ 2270 15119
+ 4141 15661
= 15662 15145
spec 15171 15099 15172
refl 15660
law 15665
subst 15663 15659 15581 15664 15666
+ 2270 15145
+ 4141 15169
= 15668 15669
+ 3898 8
+ 3898 1
+ 5 15672
= 15671 15673
all 15674
spec 34 929 1990
spec 15675 4238 15676
spec 15670 15099 15677
subst 15658 15660 15582 15667 15678
refl 15654
law 15680
subst 15657 15653 15582 15679 15681
+ 2270 15138
+ 15117 15169
= 15683 15684
spec 15675 15097 15676
spec 15685 15278 15686
subst 15652 15654 15583 15682 15687
refl 15648
law 15689
subst 15651 15647 15583 15688 15690
+ 2270 15131
+ 1069 15169
= 15692 15693
spec 15675 64 15676
spec 15694 15574 15695
subst 15646 15648 15584 15691 15696
refl 15642
law 15698
subst 15645 15641 15584 15697 15699
+ 15500 1
+ 17 15169
= 15701 15702
spec 9622 929 9623
spec 15703 15575 15704
subst 15580 15642 15585 15700 15705
subst 15580 15585 15498 15640 15706
* 51 15155
* 15567 15155
+ 15708 15709
* 51 15500
* 15570 15500
+ 15711 15712
= 15713 1
+ 15155 15709
+ 15500 15712
= 15716 15701
= 15712 1
+ 15097 15099
+ 15454 15719
+ 15117 15119
+ 15456 15721
= 15722 1
+ 4238 15719
+ 64 15724
+ 4141 15721
+ 1069 15726
= 15727 15131
+ 4141 15138
+ 15117 15145
= 15729 15730
+ 15210 1
+ 5 15732
= 15213 15733
all 15734
spec 34 4238 1990
spec 15735 15097 15736
spec 15731 15099 15737
refl 15725
law 15739
subst 15728 15724 15574 15738 15740
spec 15459 15719 15460
subst 15723 15725 15575 15741 15742
* 3629 15155
+ 15464 15744
* 5 15500
* 3856 15500
+ 15746 15747
= 15748 1
+ 15454 15744
+ 15456 15747
= 15751 15457
= 15747 1
* 3629 5
* 3629 929
+ 15754 15755
* 3856 17
* 3856 2270
+ 15757 15758
= 15759 1
+ 15097 15755
+ 15117 15758
= 15762 15138
= 15758 1
* 127 929
* 1 15765
* 142 2270
* 5 15767
= 15768 59
= 15767 1
* 378 127
* 751 142
= 15772 2274
refl 15771
law 15774
subst 15773 378 929 2280 15775
= 1 15772
* 142 268
= 4225 15778
spec 4171 17 4172
spec 15779 127 15780
subst 15777 15771 15765 15781 15775
subst 15770 15771 15332 15776 15782
subst 15770 15332 15098 15337 15783
refl 15766
law 15785
subst 15769 15765 15098 15784 15786
spec 4253 929 4255
subst 15764 15766 15099 15787 15788
refl 15761
law 15790
subst 15763 15755 15099 15789 15791
+ 1 15758
= 15759 15793
= 15757 1
* 1 163
* 5 161
= 15797 59
refl 15796
law 15799
subst 15798 163 2272 2277 15800
spec 4253 5 4255
subst 15795 15796 15097 15801 15802
refl 15756
law 15804
subst 15794 15754 15097 15803 15805
subst 15760 15761 15719 15792 15806
* 3856 25
+ 15757 4251
= 15808 15809
* 1787 8
* 1787 5
* 1787 1
+ 15812 15813
= 15811 15814
all 15815
spec 74 3629 1990
spec 15816 5 15817
spec 15810 929 15818
subst 15753 15756 15719 15807 15819
refl 15750
law 15821
subst 15752 15744 15719 15820 15822
+ 1 15747
= 15748 15824
refl 15745
law 15826
subst 15825 15464 15454 15469 15827
subst 15749 15750 15720 15823 15828
* 15570 1
+ 59 4251
= 15830 15831
spec 79 3629 14583
spec 15832 15155 15833
subst 15718 15745 15720 15829 15834
subst 15718 15720 15575 15743 15835
refl 15715
law 15837
subst 15717 15709 15575 15836 15838
+ 1 15712
= 15713 15840
= 15711 1
* 51 929
+ 2131 15843
* 51 2270
+ 8672 15845
= 15846 1
+ 5 15843
+ 17 15845
= 15849 25
spec 56 929 1990
refl 15848
law 15852
subst 15850 15843 929 15851 15853
+ 1 15845
= 15846 15855
refl 15844
law 15857
subst 15856 2131 5 9019 15858
subst 15847 15848 15155 15854 15859
* 51 25
+ 8672 55
= 15861 15862
spec 2134 5 2135
spec 15863 929 15864
subst 15842 15844 15155 15860 15865
refl 15710
law 15867
subst 15841 15708 15155 15866 15868
subst 15714 15715 15576 15839 15869
* 15571 1
+ 55 15830
= 15871 15872
spec 2154 15567 2155
spec 15873 15155 15874
subst 15573 15710 15576 15870 15875
subst 15573 15576 15498 15707 15876
* 15568 475
* 15571 752
= 15879 15871
refl 15878
law 15881
subst 15880 475 15155 15476 15882
* 1 752
= 15094 15884
= 696 1
+ 15567 51
+ 15570 51
= 15888 1
+ 51 3629
+ 1 15890
+ 5 246
= 15892 2101
spec 34 1 1990
spec 33 51 15894
spec 15893 3629 15895
+ 3629 51
+ 1 15897
+ 3856 51
+ 5 15899
= 15900 8
+ 3856 1
+ 1 3856
= 15902 15903
spec 15 3629 1990
spec 15904 51 15905
refl 15898
law 15907
subst 15901 15897 15890 15906 15908
+ 15570 1
+ 5 15902
= 15910 15911
spec 22 3629 14462
spec 15912 51 15913
subst 15889 15898 15891 15909 15914
subst 15889 15891 15568 15896 15915
s 15567
= 1 15888
+ 15567 0
s 15919
+ 15570 0
s 15921
= 15922 208
add0 15567
law 15924
refl 15920
law 15926
subst 15923 15919 15567 15925 15927
addS 15567 0
law 15929
subst 15889 15920 15917 15928 15930
refl 15887
law 15932
subst 15918 15887 15917 15931 15933
= 696 208
= 598 1
* 9003 1
* 9005 5
= 15938 1
+ 55 268
+ 2131 761
= 15941 1
+ 1 268
+ 5 761
= 15944 8
refl 15943
law 15946
subst 15945 268 3629 4260 15947
+ 1 761
= 15941 15949
refl 15940
law 15951
subst 15950 55 1 8715 15952
subst 15942 15943 15567 15948 15953
spec 9026 1 9027
subst 15939 15940 15567 15954 15955
= 598 64
refl 318
law 15958
subst 15957 313 9003 9050 15959
subst 15936 15937 15567 15956 15960
refl 474
law 15962
subst 15935 318 15567 15961 15963
subst 15886 15917 15887 15934 15964
subst 15886 15887 15568 15916 15965
refl 476
law 15967
subst 15885 474 15568 15966 15968
subst 15566 15878 15569 15883 15969
subst 15566 15569 15498 15877 15970
refl 477
law 15972
subst 15565 476 15498 15971 15973
subst 15096 15499 15105 15564 15974
subst 15096 15105 481 15494 15975
gen 15976
gen 15977
gen 15978
gen 15979
mp 486 15093 15980
intro 15981
imp 453 13925
all 15983
imp 15984 89
all 15985
imp 15986 89
imp 219 15987
all 15988
spec 15988 1 1990
mp 107 15990 8771
intro 15991
imp 317 13925
all 15993
imp 15994 89
all 15995
imp 15996 89
imp 409 15997
imp 15988 15998
all 15999
imp 2444 464
all 16001
imp 16002 89
all 16003
imp 16004 89
imp 112 16005
ind 15988
s 11998
* 16008 1
* 333 0
s 16010
= 16009 16011
imp 16012 89
all 16013
imp 16014 89
imp 2444 16015
all 16016
spec 16003 0 1990
imp 112 201
imp 9982 16019
spec 3296 0 3297
spec 16020 1 16021
mp 2444 16022 1990
mp 112 16023 5303
mp 195 9875 16024
intro 16025
dne 16026
intro 16027
gen 16028
mp 16017 16018 16029
intro 16030
intro 16031
mp 16006 16007 16032
spec 13175 5 13176
mp 117 16034 13178
mp 409 16035 1990
mp 219 1990 16036
* 10723 17
s 16038
= 13933 16039
imp 16040 89
all 16041
imp 16042 89
imp 2647 16043
all 16044
imp 16045 89
all 16046
imp 16047 89
* 414 5
= 16049 14112
imp 16050 89
all 16051
imp 16052 89
imp 16053 89
all 16054
* 544 5
= 16056 14123
imp 16057 89
all 16058
imp 16059 89
imp 16060 89
all 16061
imp 16062 89
imp 786 16063
imp 8189 16064
imp 12799 16065
imp 4500 16066
imp 11993 2889
imp 259 16068
all 16069
* 715 5
s 14155
= 16071 16072
imp 16073 89
all 16074
imp 16075 89
imp 16076 89
all 16077
imp 16078 89
imp 409 16079
imp 4433 16080
imp 16070 16081
imp 4529 16082
all 16083
imp 393 2904
imp 259 16085
all 16086
* 2301 5
* 1043 1
s 16089
= 16088 16090
imp 16091 89
all 16092
imp 16093 89
imp 16094 89
all 16095
imp 16096 89
imp 409 16097
imp 405 16098
imp 16087 16099
imp 4567 16100
all 16101
all 16102
spec 430 127 1990
spec 16103 17 16104
spec 16084 17 16105
spec 16067 5 16106
mp 389 16107 1990
mp 401 16108 1990
mp 2387 16109 2389
mp 4853 16110 1990
* 14241 17
s 16112
= 14267 16113
imp 16114 89
all 16115
imp 16116 89
imp 2723 16117
all 16118
imp 16119 89
all 16120
imp 16121 89
* 2651 1
* 13064 17
s 16124
= 16123 16125
imp 16126 89
all 16127
imp 16128 89
imp 3277 16129
all 16130
imp 16131 89
all 16132
imp 16133 89
* 142 16113
+ 16135 17
* 14241 16136
s 16137
= 14267 16138
imp 16139 89
all 16140
imp 16141 89
imp 2723 16142
all 16143
* 17 14112
+ 16145 1
spec 16132 16146 1990
* 2301 1
= 16148 5
imp 16149 89
all 16150
imp 16151 89
s 14343
* 13982 16153
* 127 16153
+ 16155 5
* 10723 16156
s 16157
= 1 16138
* 14241 1
s 16160
* 142 16161
+ 16162 1
* 14241 16163
s 16164
* 14243 16161
= 16165 16166
* 13064 1
s 16168
* 5 16169
+ 16170 1
* 13064 16171
s 16172
* 13064 5
s 16174
* 16175 16169
= 16173 16176
all 16177
spec 441 10723 1990
spec 16178 127 16179
spec 16167 5 16180
refl 16158
law 16182
subst 16159 16158 16154 16181 16183
imp 3504 89
* 14243 16113
= 14267 16186
imp 16187 89
all 16188
imp 16189 89
* 13064 394
s 16191
= 16148 16192
imp 16193 89
all 16194
imp 16195 89
* 16192 5
= 16148 16197
imp 16198 89
all 16199
imp 16200 89
imp 16196 16201
= 14200 17
imp 16203 89
all 16204
imp 16205 89
= 14200 69
imp 16207 89
all 16208
imp 16209 89
imp 16206 16210
all 16211
* 208 542
s 16213
spec 279 16214 1990
spec 16212 13982 16215
spec 16202 16153 16216
= 16123 16192
imp 16218 89
all 16219
imp 16220 89
imp 2799 16221
spec 16222 1 1990
spec 224 142 8416
spec 281 142 4443
mp 2723 16225 1990
mp 12261 16224 16226
mp 16185 16227 1990
mp 760 16223 16228
mp 14271 16217 16229
mp 16190 1990 16230
intro 16231
* 13064 127
s 16233
* 16192 16234
= 16123 16235
imp 16236 89
all 16237
imp 16238 89
subst 1205 1 142 1990 5371
* 2648 720
s 16241
* 16242 1
= 16243 5
imp 16244 89
all 16245
imp 16246 89
* 16153 13982
= 1 16186
* 14243 1
* 1 14243
= 16250 16251
spec 66 13982 1990
spec 16252 16153 16253
refl 16154
law 16255
subst 16249 16154 16248 16254 16256
* 593 549
s 16258
* 16259 1
= 16260 16113
imp 16261 89
all 16262
imp 16263 89
= 16243 16234
imp 16265 89
all 16266
imp 16267 89
* 16234 5
= 16243 16269
imp 16270 89
all 16271
imp 16272 89
imp 16268 16273
* 2724 896
s 16275
* 16276 1
= 16277 17
imp 16278 89
all 16279
imp 16280 89
= 16277 69
imp 16282 89
all 16283
imp 16284 89
imp 16281 16285
all 16286
* 591 542
s 16288
spec 279 16289 1990
spec 16287 16153 16290
spec 16274 13982 16291
* 16289 17
= 16293 16153
spec 16262 17 1990
mp 16294 16295 1990
intro 16296
mp 16264 16292 16297
subst 16247 16248 16154 16257 16298
subst 16239 142 1 16240 16299
mp 16190 1990 16300
intro 16301
mp 16185 16232 16302
intro 16303
dne 16304
subst 16152 16154 16158 16184 16305
intro 16306
gen 16307
mp 16144 16147 16308
intro 16309
mp 16134 1990 16310
intro 16311
gen 16312
mp 16052 1990 16313
intro 16314
dne 16315
mp 16122 1990 16316
intro 16317
gen 16318
mp 16055 16111 16319
intro 16320
dne 16321
mp 16048 1990 16322
intro 16323
gen 16324
mp 15986 16037 16325
intro 16326
dne 16327
intro 16328
intro 16329
gen 16330
mp 16000 16033 16331
mp 15989 15992 16332
intro 16333
intro 16334
gen 16335
gen 16336
mp 473 15982 16337
intro 16338
* 17 8824
+ 16340 5
* 127 16341
s 16342
= 16343 1
* 5 1361
* 1 16345
+ 3542 1069
+ 16346 16347
+ 51 16348
s 378
* 16350 8824
= 1 16351
= 16351 1
+ 51 1069
+ 51 3542
* 16354 16355
+ 51 929
* 16357 8858
= 16358 1
+ 16346 1069
+ 16355 16360
* 5 15098
+ 16362 929
+ 8858 16363
= 16364 1
+ 3542 16360
+ 51 16366
+ 2272 16363
+ 51 16368
= 16369 246
+ 16362 1
+ 2272 16371
+ 2272 1
+ 16362 16373
= 16372 16374
+ 945 8
+ 5 8862
= 16376 16377
all 16378
spec 34 3542 1990
spec 16379 16346 16380
spec 16375 1069 16381
refl 16367
law 16383
subst 16370 16366 16348 16382 16384
+ 8858 1
+ 51 16373
= 16386 16387
spec 2103 3542 2104
spec 16388 16360 16389
subst 16365 16367 16349 16385 16390
* 51 16355
* 1069 16355
+ 16392 16393
* 51 8858
* 929 8858
+ 16395 16396
= 16397 1
+ 16355 16393
+ 8858 16396
= 16400 16386
= 16396 1
+ 1069 16346
+ 1 929
= 930 16404
spec 15 1069 1990
spec 16405 16346 16406
* 1069 3542
+ 15395 16408
* 929 51
* 929 2272
+ 16410 16411
= 16412 1
+ 1069 16408
+ 929 16411
= 16415 930
= 16411 1
* 1 1361
* 5 16418
* 5 8021
* 17 16420
= 16421 1
* 64 1361
spec 15404 1361 15405
* 59 1361
* 69 8021
* 1 8021
= 16426 16427
refl 16425
law 16429
subst 16428 59 64 3545 16430
= 1 16426
spec 4156 1 4157
spec 84 1361 16433
subst 16432 16425 16419 16434 16430
subst 16422 16425 16423 16431 16435
subst 16422 16423 16346 16424 16436
* 17 3542
* 5 16438
* 127 2272
* 17 16440
= 16441 70
= 16440 1
* 3542 17
spec 4283 17 4284
* 70 17
* 163 127
= 16447 3629
refl 16446
law 16449
subst 16448 70 3542 3751 16450
= 1 16447
spec 4155 17 4294
subst 16452 16446 16438 16453 16450
subst 16443 16446 16444 16451 16454
subst 16443 16444 16418 16445 16455
refl 16439
law 16457
subst 16442 16438 16418 16456 16458
spec 5986 3542 5987
subst 16417 16439 16419 16459 16460
subst 16417 16419 16346 16437 16461
refl 16414
law 16463
subst 16416 16408 16346 16462 16464
+ 1 16411
= 16412 16466
spec 53 1069 1990
refl 16409
law 16469
subst 16467 15395 1069 16468 16470
subst 16413 16414 16403 16465 16471
* 929 246
+ 16410 4276
= 16473 16474
* 2270 8
+ 4143 4304
= 16476 16477
all 16478
spec 74 1069 1990
spec 16479 51 16480
spec 16475 3542 16481
subst 16402 16409 16403 16472 16482
subst 16402 16403 16360 16407 16483
refl 16399
law 16485
subst 16401 16393 16360 16484 16486
+ 1 16396
= 16397 16488
= 16395 1
* 51 3542
+ 1233 16491
* 51 2272
+ 1233 16493
= 16494 1
+ 51 16491
+ 51 16493
= 16497 246
spec 56 3542 1990
refl 16496
law 16500
subst 16498 16491 3542 16499 16501
+ 1 16493
= 16494 16503
refl 16492
law 16505
subst 16504 1233 51 2117 16506
subst 16495 16496 16355 16502 16507
spec 2129 3542 2136
subst 16490 16492 16355 16508 16509
refl 16394
law 16511
subst 16489 16392 16355 16510 16512
subst 16398 16399 16361 16487 16513
* 16357 1
+ 55 4276
= 16515 16516
spec 2154 1069 2155
spec 16517 16355 16518
subst 16359 16394 16361 16514 16519
subst 16359 16361 16349 16391 16520
* 16354 432
* 16357 8824
= 16523 16515
= 8824 1
+ 3542 51
+ 1 2272
= 16373 16527
spec 15 3542 1990
spec 16528 51 16529
s 3542
= 1 8861
= 8861 1
+ 3542 0
s 16534
= 8877 208
add0 3542
law 16537
refl 16535
law 16539
subst 16536 16534 3542 16538 16540
addS 3542 0
law 16542
subst 16533 16535 16531 16541 16543
refl 16526
law 16545
subst 16532 16526 16531 16544 16546
= 8824 208
refl 432
law 16549
subst 16548 70 3542 3751 16550
subst 16525 16531 16526 16547 16551
subst 16525 16526 16355 16530 16552
refl 16522
law 16554
subst 16524 432 16355 16553 16555
* 1 8824
= 16351 16557
= 16350 1
+ 1069 51
spec 16405 51 16406
+ 929 51
= 1 16562
= 16562 1
+ 1069 0
s 16565
+ 929 0
s 16567
= 16568 208
add0 1069
law 16570
refl 16566
law 16572
subst 16569 16565 1069 16571 16573
addS 1069 0
law 16575
subst 16564 16566 1070 16574 16576
refl 16560
law 16578
subst 16563 16560 1070 16577 16579
= 16350 208
refl 437
law 16582
subst 16581 69 1069 3632 16583
subst 16559 1070 16560 16580 16584
subst 16559 16560 16354 16561 16585
refl 438
law 16587
subst 16558 437 16354 16586 16588
subst 16353 16522 16356 16556 16589
subst 16353 16356 16349 16521 16590
subst 16352 438 16349 16591 16588
+ 16348 51
+ 2272 929
+ 16362 16594
+ 16595 51
= 16596 1
+ 51 16347
+ 16346 16598
+ 16362 246
+ 51 16371
= 16600 16601
* 17 15118
+ 16603 8
+ 16603 1
+ 5 16605
= 16604 16606
all 16607
spec 34 16346 1990
spec 16608 51 16609
spec 16602 16347 16610
+ 16347 51
+ 16346 16612
+ 16594 51
+ 16362 16614
= 16615 16371
= 16614 1
+ 3542 16354
+ 2272 246
= 16619 16387
spec 16379 51 16380
spec 16620 1069 16621
+ 3542 16560
+ 2272 16562
= 16624 16373
refl 16623
law 16626
subst 16625 16560 16354 16561 16627
+ 16594 1
+ 2272 930
= 16629 16630
+ 945 5
+ 16632 1
= 16633 16376
all 16634
spec 23 3542 1990
spec 16635 1069 16636
spec 16631 51 16637
subst 16617 16623 16618 16628 16638
subst 16617 16618 16598 16622 16639
refl 16613
law 16641
subst 16616 16612 16598 16640 16642
+ 16595 1
+ 16362 16629
= 16644 16645
+ 16603 5
+ 16647 1
= 16648 16604
all 16649
spec 23 16346 1990
spec 16650 16347 16651
spec 16646 51 16652
subst 16597 16613 16599 16643 16653
subst 16597 16599 16349 16611 16654
s 16348
= 1 16596
+ 16348 0
s 16658
+ 16595 0
s 16660
= 16661 208
add0 16348
law 16663
refl 16659
law 16665
subst 16662 16658 16348 16664 16666
addS 16348 0
law 16668
subst 16597 16659 16656 16667 16669
refl 16593
law 16671
subst 16657 16593 16656 16670 16672
= 16343 208
= 16342 1
* 1 1069
+ 16676 5
+ 1 16677
* 17 16678
* 5 929
+ 16680 17
+ 5 16681
* 127 16682
= 16683 1
* 17 16677
+ 70 16685
* 127 16681
+ 163 16687
= 16688 1
+ 3542 16685
+ 2272 16687
= 16691 16373
= 16687 1
* 17 16676
+ 16694 69
* 127 16680
+ 16696 378
= 16697 1
+ 16346 69
+ 16362 378
= 16700 16371
refl 16699
law 16702
subst 16701 69 1069 3632 16703
+ 1 378
= 16697 16705
= 16696 1
* 17 1069
* 1 16708
* 5 15765
= 16710 59
= 15765 1
* 1069 17
spec 5986 17 5987
* 69 17
= 15771 3629
refl 16715
law 16717
subst 16716 69 1069 3632 16718
= 1 15771
spec 5996 17 5997
subst 16720 16715 16708 16721 16718
subst 16712 16715 16713 16719 16722
subst 16712 16713 16345 16714 16723
refl 16709
law 16725
subst 16711 16708 16345 16724 16726
* 3542 1069
spec 4283 1069 4284
* 70 1069
* 163 929
= 16731 4238
refl 16730
law 16733
subst 16732 70 3542 3751 16734
= 1 16731
spec 4155 1069 4294
subst 16736 16730 16694 16737 16734
subst 16707 16730 16728 16735 16738
subst 16707 16728 16709 16729 16739
subst 16707 16709 16346 16727 16740
refl 16695
law 16742
subst 16706 16694 16346 16741 16743
subst 16698 16699 16360 16704 16744
+ 16680 1
* 127 16746
+ 16696 268
= 16747 16748
spec 15310 16676 15311
spec 16749 5 16750
subst 16693 16695 16360 16745 16751
refl 16690
law 16753
subst 16692 16685 16360 16752 16754
+ 1 16687
= 16688 16756
refl 16686
law 16758
subst 16757 70 3542 3751 16759
subst 16689 16690 16366 16755 16760
spec 15310 1 15311
spec 14526 16677 16762
subst 16684 16686 16366 16761 16763
subst 16684 16366 16348 16382 16764
= 16342 268
= 16341 1
+ 16677 1
+ 16681 5
= 16769 1
+ 16676 13
+ 16680 8
+ 5 16746
= 16772 16773
* 17 2270
+ 16775 8
+ 16775 1
+ 5 16777
= 16776 16778
all 16779
spec 34 16676 1990
spec 16780 1 16781
spec 16774 5 16782
+ 16676 8
+ 16680 18
= 16785 16746
refl 16784
law 16787
subst 16786 8 13 6702 16788
+ 16681 1
+ 16680 25
= 16790 16791
+ 16775 5
+ 16793 1
= 16794 16776
all 16795
spec 23 16676 1990
spec 16796 5 16797
spec 16792 1 16798
subst 16770 16784 16771 16789 16799
subst 16770 16771 16678 16783 16800
= 16341 13
= 16340 1
* 5 16355
* 17 8858
= 16805 1
+ 5 16676
spec 4965 16676 4966
* 5 3542
+ 9315 16809
* 17 2272
+ 3664 16811
= 16812 1
+ 5 16809
+ 17 16811
= 16815 25
= 16811 1
* 64 17
spec 15404 17 15405
* 59 17
* 69 127
= 16821 3629
refl 16820
law 16823
subst 16822 59 64 3545 16824
= 1 16821
spec 84 17 16433
subst 16826 16820 16809 16827 16824
subst 16817 16820 16818 16825 16828
subst 16817 16818 16676 16819 16829
refl 16814
law 16831
subst 16816 16809 16676 16830 16832
+ 1 16811
= 16812 16834
refl 16810
law 16836
subst 16835 9315 5 8004 16837
subst 16813 16814 16807 16833 16838
spec 14542 3542 14543
subst 16806 16810 16807 16839 16840
subst 16806 16807 16677 16808 16841
= 16340 70
refl 433
law 16844
subst 16843 432 16355 16553 16845
subst 16803 16804 16677 16842 16846
refl 434
law 16848
subst 16802 433 16677 16847 16849
subst 16767 16768 16678 16801 16850
refl 435
law 16852
subst 16766 434 16678 16851 16853
subst 16675 16679 16348 16765 16854
refl 436
law 16856
subst 16674 435 16348 16855 16857
subst 16344 16656 16593 16673 16858
subst 16344 16593 16349 16655 16859
subst 16344 16349 438 16592 16860
gen 16861
gen 16862
gen 16863
mp 442 16339 16864
intro 16865
* 878 5
* 16289 1
s 16868
= 16867 16869
imp 16870 89
all 16871
imp 16872 89
imp 16873 89
all 16874
imp 16875 89
= 58 394
imp 16877 89
all 16878
spec 12798 208 1990
spec 250 1 1990
mp 250 16880 16881
spec 4450 127 4451
+ 208 5
= 16884 17
spec 451 5 1990
+ 6 17
= 16887 1
+ 51 13
+ 183 5
= 1 16890
= 16890 1
+ 9692 5
= 16893 1
+ 51 18
= 16895 246
refl 2101
law 16897
subst 16896 8 13 6702 16898
spec 9706 1 9707
subst 16894 2101 16889 16899 16900
= 16890 13
refl 7
law 16903
subst 16902 6 2099 9762 16904
subst 16892 2100 16889 16901 16905
subst 16891 7 16889 16906 16904
+ 246 5
spec 2102 5 9302
= 16887 42
refl 16884
law 16911
subst 16910 208 246 8722 16912
subst 16888 16908 16889 16909 16913
subst 16888 16889 7 16907 16914
subst 16888 7 17 1990 16915
mp 16885 16886 16916
intro 16917
mp 453 16883 16918
mp 8088 16919 1990
mp 786 16882 16920
* 2347 5
s 16260
= 16922 16923
imp 16924 89
all 16925
imp 16926 89
imp 16927 89
all 16928
imp 16929 89
* 878 1
* 877 877
* 877 16932
s 16933
= 16931 16934
imp 16935 89
all 16936
= 246 877
imp 16938 89
all 16939
imp 16940 89
spec 376 410 1990
= 246 598
imp 16943 89
all 16944
imp 16945 89
imp 259 16946
imp 11951 16947
spec 266 183 1990
spec 16948 394 16949
mp 11947 16950 14090
mp 4529 16951 1990
mp 16941 16942 16952
* 10708 5
s 16243
= 16954 16955
imp 16956 89
all 16957
imp 16958 89
imp 16959 89
all 16960
imp 16961 89
* 591 2346
* 8355 16963
+ 16964 5
* 2347 16965
= 16966 16923
imp 16967 89
all 16968
imp 16969 89
* 313 877
* 7269 16971
+ 16972 1
spec 16960 16973 1990
* 878 16973
* 16289 16972
s 16976
= 16975 16977
spec 16968 16972 1990
= 16966 1
* 878 16972
+ 16981 16931
* 2347 16964
+ 16983 16922
= 16984 1
+ 16981 16934
* 2346 2346
* 2346 16987
s 16988
+ 16983 16989
= 16990 1
* 543 16972
s 16992
+ 16981 16993
* 913 16964
s 16995
+ 16983 16996
= 16997 1
+ 878 543
* 16999 16972
s 17000
+ 2347 913
* 17002 16964
s 17003
* 1 16964
s 17005
= 17004 17006
= 1 16259
= 16259 1
+ 313 183
* 17010 542
s 17011
+ 591 313
* 17013 549
s 17014
= 17015 1
+ 877 543
s 17017
= 1 17002
+ 2347 1
+ 2346 1
s 17021
= 17020 17022
spec 11 877 1990
spec 17023 543 17024
refl 16999
law 17026
subst 17019 16999 17018 17025 17027
= 17015 208
* 17013 1
+ 601 318
= 17030 17031
+ 593 5
* 17033 1
+ 13377 59
= 17034 17035
all 17036
spec 80 313 1990
spec 17037 183 17038
spec 17032 542 17039
refl 17012
law 17041
subst 17029 17011 17017 17040 17042
subst 17016 17018 16999 17028 17043
s 5858
= 16259 17045
+ 313 17
s 17047
= 1 17013
addS 313 17
law 17050
refl 17010
law 17052
subst 17049 17010 17048 17051 17053
= 593 208
+ 591 127
= 1 17056
refl 17047
law 17058
subst 17057 17047 142 1990 17059
refl 591
law 17061
subst 17055 142 17047 17060 17062
subst 14670 17048 17010 17054 17063
refl 16289
law 17065
subst 17046 591 17010 17064 17066
subst 17009 17012 16999 17044 17067
subst 17008 16289 16999 17068 17066
refl 17001
law 17070
subst 17007 16999 16289 17069 17071
+ 16981 16992
s 17073
+ 16983 16995
s 17075
= 17076 208
= 1 17003
* 17002 1
* 2347 1
* 913 1
+ 17080 17081
= 17079 17082
+ 10708 5
* 17084 1
* 10708 1
+ 17086 59
= 17085 17087
all 17088
spec 80 878 1990
spec 17089 543 17090
spec 17083 16972 17091
refl 17000
law 17093
subst 17078 17000 17073 17092 17094
refl 17074
law 17096
subst 17077 17073 17000 17095 17097
addS 16981 16992
law 17099
subst 16998 17074 17001 17098 17100
subst 16998 17001 16977 17072 17101
+ 16983 208
= 16990 17103
= 1 16995
= 16995 1
* 183 7269
* 542 16971
* 17107 17108
* 549 16963
* 1 17110
= 17111 16988
* 313 8355
= 1 17113
= 17113 1
* 313 12010
* 591 8346
= 17117 601
refl 17116
law 17119
subst 17118 12010 542 1990 17120
+ 16680 2272
+ 1069 17122
+ 5 17123
= 1 17117
= 17117 1
+ 5 1069
* 9003 17127
* 9005 15100
= 17129 1
+ 17127 17122
+ 15100 1
+ 17 930
= 17132 17133
spec 9622 1069 9623
spec 17134 17122 17135
* 51 17127
* 127 17127
+ 17137 17138
* 51 15100
* 142 15100
+ 17140 17141
= 17142 1
+ 17127 17138
+ 15100 17141
= 17145 17132
= 17141 1
+ 2272 16680
spec 8864 16680 8865
* 127 1069
+ 163 17150
* 142 929
+ 161 17152
= 17153 1
+ 2272 17150
+ 945 17152
= 17156 8862
= 17152 1
* 5 378
* 17 751
= 17160 70
refl 17159
law 17162
subst 17161 378 929 2280 17163
* 2272 17
spec 4152 17 4158
* 163 17
* 161 127
= 17168 3629
refl 17167
law 17170
subst 17169 163 2272 2277 17171
= 1 17168
spec 4167 17 4173
subst 17173 17167 17150 17174 17171
subst 17158 17167 17165 17172 17175
subst 17158 17165 17159 17166 17176
subst 17158 17159 16680 17164 17177
refl 17155
law 17179
subst 17157 17150 16680 17178 17180
+ 1 17152
= 17153 17182
refl 17151
law 17184
subst 17183 163 2272 2277 17185
subst 17154 17155 17148 17181 17186
* 142 25
+ 161 1620
= 17188 17189
* 394 8
+ 1586 1588
= 17191 17192
all 17193
spec 74 127 1990
spec 17194 5 17195
spec 17190 1069 17196
subst 17147 17151 17148 17187 17197
subst 17147 17148 17122 17149 17198
refl 17144
law 17200
subst 17146 17138 17122 17199 17201
+ 1 17141
= 17142 17203
= 17140 1
* 51 1069
+ 2131 17206
+ 8672 15843
= 17208 1
+ 5 17206
+ 17 15843
= 17211 25
spec 56 1069 1990
refl 17210
law 17214
subst 17212 17206 1069 17213 17215
+ 1 15843
= 17208 17217
refl 17207
law 17219
subst 17218 2131 5 9019 17220
subst 17209 17210 17127 17216 17221
spec 15863 1069 15864
subst 17205 17207 17127 17222 17223
refl 17139
law 17225
subst 17204 17137 17127 17224 17226
subst 17143 17144 17131 17202 17227
spec 9026 17127 9027
subst 17130 17139 17131 17228 17229
subst 17130 17131 17124 17136 17230
* 9003 12010
* 9005 8346
= 17233 9024
= 8346 1
* 9692 5
* 9003 17
= 17237 1
+ 2131 69
+ 8672 378
= 17240 1
+ 5 69
+ 17 378
= 17243 25
refl 17242
law 17245
subst 17244 69 1069 3632 17246
= 17240 16705
refl 17239
law 17249
subst 17248 2131 5 9019 17250
subst 17241 17242 17127 17247 17251
= 15937 15940
spec 2154 17 2155
spec 17253 5 17254
subst 17238 17239 17127 17252 17255
= 8346 3542
= 313 1
spec 6265 51 6266
= 1 9032
= 9032 1
= 9037 208
add0 17
law 17263
refl 9751
law 17265
subst 17262 9750 17 17264 17266
addS 17 0
law 17268
subst 17261 9751 183 17267 17269
refl 9611
law 17271
subst 17260 9611 183 17270 17272
subst 17258 9611 9692 17259 17273
refl 12010
law 17275
subst 17257 183 9692 17274 17276
subst 17235 17236 17127 17256 17277
refl 17232
law 17279
subst 17234 12010 17127 17278 17280
* 1 8346
= 17117 17282
subst 17283 313 9003 9050 17120
subst 17126 17232 17128 17281 17284
subst 17126 17128 17124 17231 17285
subst 17125 17116 17124 17286 17120
* 9692 9000
+ 17 945
* 9003 17289
= 17290 1
+ 1069 16680
+ 9000 17292
+ 929 16775
+ 17289 17294
= 17295 1
+ 2272 17292
+ 5 17297
+ 945 17294
+ 17 17299
= 17300 25
= 17299 1
+ 1069 17148
+ 945 16775
+ 929 17304
= 17305 930
refl 17303
law 17307
subst 17306 17148 17122 17149 17308
+ 945 930
+ 929 8862
= 17310 17311
+ 3814 8
+ 3814 1
+ 5 17314
= 17313 17315
all 17316
spec 34 2272 1990
spec 17317 1069 17318
spec 17312 16680 17319
subst 17302 17303 17123 17309 17320
refl 17298
law 17322
subst 17301 17297 17123 17321 17323
+ 17289 1
+ 17 8862
= 17325 17326
spec 9622 2272 9623
spec 17327 17292 17328
subst 17296 17298 17124 17324 17329
* 51 9000
* 17 9000
+ 17331 17332
* 51 17289
* 127 17289
+ 17334 17335
= 17336 1
+ 9000 17332
+ 17289 17335
= 17339 17325
= 17335 1
+ 69 16811
* 127 945
+ 378 17343
= 17344 1
+ 1069 16811
+ 929 17343
= 17347 930
= 17343 1
* 1069 127
spec 5986 127 5987
* 378 142
= 17352 2274
refl 16821
law 17354
subst 17353 69 1069 3632 17355
= 1 17352
spec 5996 127 5997
subst 17357 16821 16811 17358 17355
subst 17349 16821 17350 17356 17359
subst 17349 17350 16680 17351 17360
refl 17346
law 17362
subst 17348 16811 16680 17361 17363
+ 1 17343
= 17344 17365
refl 17342
law 17367
subst 17366 69 1069 3632 17368
subst 17345 17346 17292 17364 17369
* 127 25
+ 378 268
= 17371 17372
spec 15310 5 15311
spec 17373 2272 17374
subst 17341 17342 17292 17370 17375
refl 17338
law 17377
subst 17340 17332 17292 17376 17378
+ 1 17335
= 17336 17380
= 17334 1
+ 2131 16493
* 51 945
+ 8672 17384
= 17385 1
+ 5 16493
+ 17 17384
= 17388 25
spec 56 2272 1990
refl 17387
law 17391
subst 17389 16493 2272 17390 17392
+ 1 17384
= 17385 17394
refl 17383
law 17396
subst 17395 2131 5 9019 17397
subst 17386 17387 9000 17393 17398
spec 15863 2272 15864
subst 17382 17383 9000 17399 17400
refl 17333
law 17402
subst 17381 17331 9000 17401 17403
subst 17337 17338 17293 17379 17404
spec 17253 9000 17254
subst 17291 17333 17293 17405 17406
subst 17291 17293 17124 17330 17407
* 9692 7269
* 9003 8355
= 17410 15937
refl 17409
law 17412
subst 17411 7269 9000 9054 17413
* 1 8355
= 17113 17415
refl 17107
law 17417
subst 17416 183 9692 17274 17418
subst 17115 17409 17288 17414 17419
subst 17115 17288 17124 17408 17420
subst 17115 17124 17116 17287 17421
subst 17115 17116 877 17121 17422
subst 17114 17107 877 17423 17418
* 2346 1
= 17425 16988
= 1 17110
= 17110 1
* 542 313
* 17429 877
* 549 591
* 17431 2346
* 1 2346
= 17432 17433
spec 5859 313 5860
refl 17430
law 17436
subst 17434 17429 877 17435 17437
= 1 17432
* 17431 1
* 549 601
= 17440 17441
spec 5887 313 5888
spec 17442 877 17443
subst 17439 17430 17108 17444 17437
subst 17428 17430 16932 17438 17445
refl 17108
law 17447
subst 17427 17108 16932 17446 17448
refl 16933
law 17450
subst 17426 16932 17108 17449 17451
subst 17112 877 17107 17424 17452
* 8355 1
* 913 17454
* 17113 2791
= 17455 17456
* 2671 59
* 598 2943
= 17458 17459
all 17460
* 7819 59
* 12224 70
= 17462 17463
all 17464
all 17465
spec 384 183 1990
spec 17466 542 17467
spec 17461 7269 17468
spec 17457 16971 17469
subst 17106 17109 16933 17453 17470
refl 16992
law 17472
subst 17105 16992 16933 17471 17473
refl 16986
law 17475
subst 17104 16933 16992 17474 17476
subst 16991 16994 16977 17102 17477
+ 16983 1
= 16984 17479
refl 16982
law 17481
subst 17480 16931 16934 1990 17482
subst 16985 16986 16977 17478 17483
+ 16964 1
* 2347 17485
+ 16983 17080
= 17486 17487
* 10708 8
+ 16954 17086
= 17489 17490
all 17491
spec 74 878 1990
spec 17492 16972 17493
spec 17488 1 17494
subst 16980 16982 16977 17484 17495
mp 16978 16979 17496
intro 17497
mp 16970 16974 17498
intro 17499
mp 16962 1990 17500
intro 17501
gen 17502
mp 16937 16953 17503
intro 17504
dne 17505
mp 16930 1990 17506
intro 17507
gen 17508
mp 16879 16921 17509
intro 17510
dne 17511
mp 16876 1990 17512
intro 17513
gen 17514
mp 408 1990 17515
intro 17516
dne 17517
intro 17518
intro 17519
intro 17520
intro 17521
gen 17522
gen 17523
gen 17524
gen 17525
mp 431 16866 17526
intro 17527
* 751 69
= 17529 1
* 127 83
* 127 69
* 142 17532
= 17533 1
* 127 15403
* 161 163
= 1 17536
spec 4167 70 4173
refl 380
law 17539
subst 17537 380 17535 17538 17540
= 17533 1620
= 17532 1
* 17 163
= 1 17544
= 17544 1
= 17544 70
refl 15403
law 17548
subst 17547 70 3542 3751 17549
subst 17546 16809 16676 16830 17550
subst 17545 15403 16676 17551 17549
* 17 64
= 17150 1
* 1 69
= 17159 59
refl 17555
law 17557
subst 17556 69 1069 3632 17558
* 3542 5
spec 4283 5 4284
* 70 5
= 17167 3542
refl 17562
law 17564
subst 17563 70 3542 3751 17565
= 1 17167
spec 4155 5 4294
subst 17567 17562 17553 17568 17565
subst 17554 17562 17560 17566 17569
subst 17554 17560 17555 17561 17570
subst 17554 17555 16676 17559 17571
= 17532 268
refl 83
law 17574
subst 17573 59 64 3545 17575
subst 17543 17553 16676 17572 17576
subst 17543 16676 15403 17552 17577
refl 17531
law 17579
subst 17542 83 15403 17578 17580
subst 17534 17535 380 17541 17581
spec 15779 59 15780
subst 17530 17531 380 17582 17583
gen 17584
gen 17585
gen 17586
gen 17587
mp 385 17528 17588
intro 17589
* 17 1361
s 17591
= 7256 17592
imp 17593 89
all 17594
imp 17595 89
s 59
* 6 17597
= 17598 371
spec 17594 17597 1990
s 64
* 208 17601
* 1 7797
s 17603
= 17602 17604
* 6 5
s 17606
* 9189 17607
= 17608 1
+ 7797 17603
+ 7797 17610
+ 7797 17611
+ 1 17612
+ 1 17613
+ 1 17614
+ 51 17615
+ 51 17616
* 208 8302
s 17618
* 6 1243
s 17620
= 1 17621
= 17621 1
+ 17616 51
+ 369 370
+ 369 17625
+ 369 17626
+ 5 17627
+ 5 17628
+ 5 17629
+ 51 17630
+ 17631 51
= 17632 1
+ 17615 51
+ 51 17634
+ 17630 51
+ 51 17636
= 17637 246
= 17636 1
+ 51 17614
+ 1 17640
spec 15893 17614 15895
+ 17614 51
+ 1 17643
+ 17629 51
+ 5 17645
= 17646 8
= 17645 1
+ 51 17613
+ 1 17649
spec 15893 17613 15895
+ 17613 51
+ 1 17652
+ 17628 51
+ 5 17654
= 17655 8
= 17654 1
+ 51 17612
+ 1 17658
spec 15893 17612 15895
+ 17612 51
+ 1 17661
+ 17627 51
+ 5 17663
= 17664 8
= 17663 1
+ 51 17611
+ 7797 17667
+ 369 246
= 17669 9411
spec 9402 51 9403
spec 17670 17611 17671
+ 17611 51
+ 7797 17673
+ 17626 51
+ 369 17675
= 17676 1249
= 17675 1
+ 51 17610
+ 7797 17679
spec 17670 17610 17671
+ 17610 51
+ 7797 17682
+ 17625 51
+ 369 17684
= 17685 1249
= 17684 1
+ 51 17603
+ 7797 17688
spec 17670 17603 17671
+ 17603 51
+ 7797 17691
+ 370 51
+ 369 17693
= 17694 1249
+ 370 1
+ 1 370
= 17696 17697
spec 15 17603 1990
spec 17698 51 17699
refl 17692
law 17701
subst 17695 17691 17688 17700 17702
+ 17625 1
+ 369 17696
= 17704 17705
+ 1361 5
+ 17707 1
= 17708 9399
all 17709
spec 23 7797 1990
spec 17710 17603 17711
spec 17706 51 17712
subst 17687 17692 17689 17703 17713
subst 17687 17689 17679 17690 17714
refl 17683
law 17716
subst 17686 17682 17679 17715 17717
+ 17626 1
+ 369 17704
= 17719 17720
spec 17710 17610 17711
spec 17721 51 17722
subst 17678 17683 17680 17718 17723
subst 17678 17680 17667 17681 17724
refl 17674
law 17726
subst 17677 17673 17667 17725 17727
+ 17627 1
+ 369 17719
= 17729 17730
spec 17710 17611 17711
spec 17731 51 17732
subst 17666 17674 17668 17728 17733
subst 17666 17668 17658 17672 17734
refl 17662
law 17736
subst 17665 17661 17658 17735 17737
+ 17628 1
+ 5 17729
= 17739 17740
spec 22 17612 14462
spec 17741 51 17742
subst 17657 17662 17659 17738 17743
subst 17657 17659 17649 17660 17744
refl 17653
law 17746
subst 17656 17652 17649 17745 17747
+ 17629 1
+ 5 17739
= 17749 17750
spec 22 17613 14462
spec 17751 51 17752
subst 17648 17653 17650 17748 17753
subst 17648 17650 17640 17651 17754
refl 17644
law 17756
subst 17647 17643 17640 17755 17757
+ 17630 1
+ 5 17749
= 17759 17760
spec 22 17614 14462
spec 17761 51 17762
subst 17639 17644 17641 17758 17763
subst 17639 17641 17616 17642 17764
refl 17635
law 17766
subst 17638 17634 17616 17765 17767
+ 17631 1
+ 51 17759
= 17769 17770
spec 2103 17615 2104
spec 17771 51 17772
subst 17633 17635 17617 17768 17773
s 17616
= 1 17632
+ 17616 0
s 17777
+ 17631 0
s 17779
= 17780 208
add0 17616
law 17782
refl 17778
law 17784
subst 17781 17777 17616 17783 17785
addS 17616 0
law 17787
subst 17633 17778 17775 17786 17788
refl 17624
law 17790
subst 17776 17624 17775 17789 17791
= 17621 208
= 17620 1
* 246 9296
+ 5 369
+ 5 17796
+ 51 17797
* 2099 17798
= 17799 1
+ 1 17611
+ 9296 17801
+ 5 17626
+ 17798 17803
= 17804 1
+ 9295 17801
+ 51 17806
+ 17797 17803
+ 51 17808
= 17809 246
= 17808 1
+ 9294 17801
+ 1 17812
+ 17796 17803
+ 5 17814
= 17815 8
= 17814 1
+ 7797 17801
+ 1 17818
+ 369 17803
+ 5 17820
= 17821 8
spec 9398 17611 9404
refl 17819
law 17824
subst 17822 17818 17613 17823 17825
+ 17796 1
= 17827 9397
spec 22 7797 14462
spec 17828 17801 17829
subst 17817 17819 17614 17826 17830
refl 17813
law 17832
subst 17816 17812 17614 17831 17833
+ 17797 1
+ 5 17827
= 17835 17836
spec 22 9294 14462
spec 17837 17801 17838
subst 17811 17813 17615 17834 17839
refl 17807
law 17841
subst 17810 17806 17615 17840 17842
+ 17798 1
+ 51 17835
= 17844 17845
spec 2103 9295 2104
spec 17846 17801 17847
subst 17805 17807 17616 17843 17848
* 51 9296
* 1 9296
+ 17850 17851
* 51 17798
* 5 17798
+ 17853 17854
= 17855 1
+ 9296 17851
+ 17798 17854
= 17858 17844
= 17854 1
* 1 9295
+ 52 17861
* 5 17797
+ 9315 17863
= 17864 1
+ 1 17861
+ 5 17863
= 17867 8
= 17863 1
* 1 9294
+ 7797 17870
* 5 17796
+ 369 17872
= 17873 1249
* 5 8
+ 369 59
= 17875 17876
spec 73 1 9326
spec 17877 7797 17878
refl 17871
law 17880
subst 17874 17870 17610 17879 17881
spec 17877 9294 17878
subst 17869 17871 17611 17882 17883
refl 17866
law 17885
subst 17868 17861 17611 17884 17886
+ 1 17863
= 17864 17888
refl 17862
law 17890
subst 17889 52 1 9319 17891
subst 17865 17866 17801 17887 17892
spec 9325 9295 9327
subst 17860 17862 17801 17893 17894
refl 17857
law 17896
subst 17859 17851 17801 17895 17897
+ 1 17854
= 17855 17899
= 17853 1
* 51 9295
+ 1233 17902
* 51 17797
+ 1233 17904
= 17905 1
+ 51 17902
+ 51 17904
= 17908 246
= 17904 1
* 51 9294
+ 55 17911
* 51 17796
+ 2131 17913
= 17914 1
+ 1 17911
+ 5 17913
= 17917 8
= 17913 1
* 51 7797
+ 55 17920
* 51 369
+ 2131 17922
= 17923 1
+ 1 17920
+ 5 17922
= 17926 8
spec 56 7797 1990
refl 17925
law 17929
subst 17927 17920 7797 17928 17930
+ 1 17922
= 17923 17932
refl 17921
law 17934
subst 17933 55 1 8715 17935
subst 17924 17925 9294 17931 17936
spec 2134 1 2135
spec 2133 7797 17938
subst 17919 17921 9294 17937 17939
refl 17916
law 17941
subst 17918 17911 9294 17940 17942
+ 1 17913
= 17914 17944
refl 17912
law 17946
subst 17945 55 1 8715 17947
subst 17915 17916 9295 17943 17948
spec 2133 9294 17938
subst 17910 17912 9295 17949 17950
refl 17907
law 17952
subst 17909 17902 9295 17951 17953
+ 1 17904
= 17905 17955
refl 17903
law 17957
subst 17956 1233 51 2117 17958
subst 17906 17907 9296 17954 17959
spec 2129 9295 2136
subst 17901 17903 9296 17960 17961
refl 17852
law 17963
subst 17900 17850 9296 17962 17964
subst 17856 17857 17802 17898 17965
spec 2153 9296 9356
subst 17800 17852 17802 17966 17967
subst 17800 17802 17616 17849 17968
* 246 8302
* 2099 1243
= 17971 2151
refl 17970
law 17973
subst 17972 8302 9296 9372 17974
* 1 1243
= 17620 17976
refl 17618
law 17978
subst 17977 208 246 8722 17979
subst 17794 17970 17795 17975 17980
subst 17794 17795 17616 17969 17981
refl 17619
law 17983
subst 17793 17618 17616 17982 17984
subst 17623 17775 17624 17792 17985
subst 17623 17624 17617 17774 17986
subst 17622 17619 17617 17987 17984
+ 51 9294
* 2097 17989
+ 51 2099
+ 51 17796
* 17991 17992
= 17993 1
+ 1 17801
+ 51 17995
+ 17989 17996
+ 5 17803
+ 51 17998
+ 17992 17999
= 18000 1
+ 9294 17996
+ 51 18002
+ 17796 17999
+ 51 18004
= 18005 246
= 18004 1
+ 7797 17996
+ 1 18008
+ 369 17999
+ 5 18010
= 18011 8
= 18010 1
+ 7797 17995
+ 51 18014
+ 369 17998
+ 51 18016
= 18017 246
= 18016 1
spec 9398 17801 9404
subst 18019 17819 17614 17826 18020
refl 18015
law 18022
subst 18018 18014 17614 18021 18023
spec 17670 17995 17671
subst 18013 18015 17640 18024 18025
refl 18009
law 18027
subst 18012 18008 17640 18026 18028
spec 17828 17996 17829
subst 18007 18009 17641 18029 18030
subst 18007 17641 17616 17642 18031
refl 18003
law 18033
subst 18006 18002 17616 18032 18034
+ 17992 1
+ 51 17827
= 18036 18037
spec 2103 9294 2104
spec 18038 17996 18039
subst 18001 18003 17617 18035 18040
* 51 17989
* 246 17989
+ 18042 18043
* 51 17992
* 2099 17992
+ 18045 18046
= 18047 1
+ 17989 18043
+ 17992 18046
= 18050 18036
= 18046 1
+ 1 17610
+ 17989 18053
+ 5 17625
+ 17992 18055
= 18056 1
+ 9294 18053
+ 51 18058
+ 17796 18055
+ 51 18060
= 18061 246
= 18060 1
+ 7797 18053
+ 1 18064
+ 369 18055
+ 5 18066
= 18067 8
spec 9398 17610 9404
refl 18065
law 18070
subst 18068 18064 17801 18069 18071
spec 17828 18053 17829
subst 18063 18065 17995 18072 18073
refl 18059
law 18075
subst 18062 18058 17995 18074 18076
spec 18038 18053 18039
subst 18057 18059 17996 18077 18078
* 1 17989
+ 18042 18080
* 5 17992
+ 18045 18082
= 18083 1
+ 17989 18080
+ 17992 18082
= 18086 18036
= 18082 1
+ 52 17870
+ 9315 17872
= 18090 1
+ 1 17870
+ 5 17872
= 18093 8
refl 18092
law 18095
subst 18094 17870 17610 17879 18096
+ 1 17872
= 18090 18098
refl 18089
law 18100
subst 18099 52 1 9319 18101
subst 18091 18092 18053 18097 18102
spec 9325 9294 9327
subst 18088 18089 18053 18103 18104
refl 18085
law 18106
subst 18087 18080 18053 18105 18107
+ 1 18082
= 18083 18109
= 18045 1
+ 1233 17911
+ 1233 17913
= 18113 1
+ 51 17911
+ 51 17913
= 18116 246
refl 18115
law 18118
subst 18117 17911 9294 17940 18119
= 18113 17944
refl 18112
law 18122
subst 18121 1233 51 2117 18123
subst 18114 18115 17989 18120 18124
spec 2129 9294 2136
subst 18111 18112 17989 18125 18126
refl 18081
law 18128
subst 18110 18042 17989 18127 18129
subst 18084 18085 18054 18108 18130
spec 2153 17989 9356
subst 18052 18081 18054 18131 18132
subst 18052 18054 17996 18079 18133
refl 18049
law 18135
subst 18051 18043 17996 18134 18136
+ 1 18046
= 18047 18138
refl 18044
law 18140
subst 18139 18042 17989 18127 18141
subst 18048 18049 17997 18137 18142
* 17991 1
+ 55 2151
= 18144 18145
spec 2154 246 2155
spec 18146 17989 18147
subst 17994 18044 17997 18143 18148
subst 17994 17997 17617 18041 18149
* 208 1
s 18151
* 2097 18152
* 17991 17607
= 18154 18144
= 17607 1
+ 9294 51
+ 17796 51
= 18158 1
+ 1 9374
spec 15893 7797 15895
+ 1 9419
+ 5 9421
= 18163 8
refl 18162
law 18165
subst 18164 9419 9374 9420 18166
spec 17828 51 17829
subst 18159 18162 18160 18167 18168
subst 18159 18160 17989 18161 18169
s 9294
= 1 18158
+ 9294 0
s 18173
+ 17796 0
s 18175
= 18176 208
add0 9294
law 18178
refl 18174
law 18180
subst 18177 18173 9294 18179 18181
addS 9294 0
law 18183
subst 18159 18174 18171 18182 18184
refl 18157
law 18186
subst 18172 18157 18171 18185 18187
= 17607 208
= 17606 1
* 246 1
* 2099 5
= 18192 1
+ 55 7797
+ 2131 369
= 18195 9317
refl 18194
law 18197
subst 18196 55 1 8715 18198
spec 2153 1 9356
subst 18193 18194 9294 18199 18200
= 17606 64
refl 18151
law 18203
subst 18202 208 246 8722 18204
subst 18190 18191 9294 18201 18205
refl 18152
law 18207
subst 18189 18151 9294 18206 18208
subst 18156 18171 18157 18188 18209
subst 18156 18157 17989 18170 18210
refl 18153
law 18212
subst 18155 18152 17989 18211 18213
* 1 17607
= 17608 18215
s 208
= 9189 1
+ 246 51
+ 2099 51
= 18220 1
+ 51 2188
+ 51 8697
= 18223 246
refl 18222
law 18225
subst 18224 2188 246 8696 18226
spec 2102 51 9302
subst 18221 18222 2097 18227 18228
s 246
= 1 18220
+ 246 0
s 18232
+ 2099 0
s 18234
= 18235 208
add0 246
law 18237
refl 18233
law 18239
subst 18236 18232 246 18238 18240
addS 246 0
law 18242
subst 18221 18233 18230 18241 18243
refl 18219
law 18245
subst 18231 18219 18230 18244 18246
= 9189 208
refl 18217
law 18249
subst 18248 208 246 8722 18250
subst 18218 18230 18219 18247 18251
subst 18218 18219 2097 18229 18252
* 18217 18152
refl 18254
law 18255
subst 18216 18217 2097 18253 18256
subst 17609 18153 17990 18214 18257
subst 17609 17990 17617 18150 18258
subst 17609 17617 17619 17988 18259
subst 17605 208 5 7251 18260
mp 17599 17600 18261
intro 18262
mp 17596 1990 18263
intro 18264
gen 18265
mp 211 7244 18266
intro 18267
dne 18268
intro 18269
gen 18270
mp 377 17590 18271
intro 18272
spec 213 1 1990
mp 207 18274 5374
intro 18275
gen 18276
mp 368 18273 18277
intro 18278
imp 346 89
all 18280
= 13196 17
imp 18282 89
all 18283
imp 18284 89
imp 18285 89
imp 646 18286
imp 18287 89
imp 18288 89
all 18289
imp 18290 89
* 208 5
spec 330 18292 1990
spec 18291 17 18293
imp 654 89
all 18295
imp 18296 89
spec 18295 1 1990
imp 13203 654
* 411 1
+ 18300 5
= 18301 542
imp 18302 89
all 18303
imp 18304 89
imp 18305 89
imp 1032 18306
imp 18307 89
imp 18308 1041
all 18309
= 339 549
imp 18311 89
all 18312
imp 18313 89
imp 18314 89
imp 337 18315
imp 18316 89
= 549 348
imp 18318 89
all 18319
imp 18320 89
imp 18321 89
imp 337 18322
imp 18323 89
imp 18317 18324
all 18325
all 18326
spec 359 127 1990
spec 18327 17 18328
spec 18310 5 18329
spec 18299 1 18330
mp 346 18331 1990
mp 355 18298 18332
intro 18333
mp 18297 1990 18334
intro 18335
gen 18336
mp 18281 18294 18337
intro 18338
dne 18339
gen 18340
gen 18341
gen 18342
mp 366 18279 18343
intro 18344
mp 345 1990 13326
intro 18346
dne 18347
mp 337 1990 18348
mp 343 1990 1990
intro 18350
intro 18351
mp 345 1990 18352
intro 18353
dne 18354
spec 494 1 1990
= 1 13339
subst 18357 339 142 1990 13347
subst 3356 339 348 13348 18358
mp 349 18356 18359
intro 18360
mp 496 1990 18361
intro 18362
gen 18363
mp 342 18355 18364
intro 18365
dne 18366
mp 352 18349 18367
intro 18368
intro 18369
gen 18370
gen 18371
gen 18372
gen 18373
mp 360 18345 18374
intro 18375
= 319 183
imp 18377 89
all 18378
imp 18379 89
imp 18380 89
imp 317 18381
imp 18382 89
imp 18383 89
all 18384
imp 18385 89
imp 329 18386
all 18387
= 7257 0
imp 18389 89
all 18390
imp 18391 89
imp 18392 89
imp 7255 18393
imp 18394 89
imp 18395 89
all 18396
imp 18397 89
ind 329
+ 58 0
= 18400 0
imp 18401 89
all 18402
imp 18403 89
imp 18404 89
imp 250 18405
imp 18406 89
spec 18396 0 1990
mp 250 1990 16881
* 208 0
+ 18410 0
= 18411 0
spec 18402 0 1990
* 6 0
+ 18414 0
= 18415 1
mul0 208
law 18417
add0 18410
law 18419
subst 18416 18410 0 18418 18420
mp 18412 18413 18421
intro 18422
mp 18404 18409 18423
intro 18424
mp 18407 18408 18425
intro 18426
mp 18398 18399 18427
+ 601 5
= 18429 313
imp 18430 89
all 18431
imp 18432 89
imp 18433 89
imp 2647 18434
imp 18435 89
imp 18436 89
all 18437
imp 18438 89
mp 323 1990 1990
intro 18440
intro 18441
mp 325 1990 18442
intro 18443
dne 18444
+ 13377 5
= 18446 591
imp 18447 89
all 18448
imp 18449 89
imp 18450 89
imp 2723 18451
imp 18452 89
imp 18453 89
all 18454
imp 18455 89
= 6 313
imp 18457 89
= 9123 591
imp 18459 89
all 18460
imp 18461 89
+ 601 183
= 18463 313
imp 18464 89
all 18465
imp 18466 89
imp 18467 89
imp 18462 18468
imp 18469 89
spec 18454 6 1990
imp 9747 89
imp 18472 9219
imp 3293 18473
spec 225 6 1990
spec 18474 313 18475
mp 9954 18476 1990
mp 18458 18477 1990
mp 18462 1990 18478
+ 318 6
= 18480 183
spec 18465 1 1990
+ 598 183
= 18483 1
s 319
s 13369
= 18486 208
refl 18485
law 18488
subst 18487 319 17 1990 18489
addS 318 5
law 18491
subst 18484 18485 183 18490 18492
mp 18481 18482 18493
intro 18494
mp 18467 18479 18495
intro 18496
mp 18470 18471 18497
intro 18498
mp 18456 1990 18499
intro 18500
+ 601 0
= 18502 313
imp 18503 89
all 18504
imp 18505 89
imp 18506 89
imp 11951 18507
imp 18508 89
spec 18454 0 1990
spec 250 127 1990
mp 11951 1990 18511
* 313 208
+ 18513 0
= 18514 183
spec 18504 208 1990
+ 13783 0
= 18517 1
+ 318 313
= 13629 1
+ 64 1
+ 64 183
= 18521 18522
= 1 591
= 1 183
refl 6
law 18526
subst 18525 6 313 1990 18527
refl 313
law 18529
subst 18524 313 6 18528 18530
+ 58 6
refl 18532
law 18533
subst 18523 6 313 18531 18534
subst 18520 18480 183 18493 18535
mulS 313 1
law 18537
add0 18513
law 18539
subst 18518 18513 18519 18538 18540
subst 18518 18519 183 18536 18541
mp 18515 18516 18542
intro 18543
mp 18506 18512 18544
intro 18545
mp 18509 18510 18546
intro 18547
mp 18456 1990 18548
intro 18549
mp 18458 18501 18550
intro 18551
dne 18552
mp 18456 1990 18553
intro 18554
gen 18555
mp 322 18445 18556
intro 18557
dne 18558
intro 18559
mp 325 1990 13520
intro 18561
dne 18562
mp 317 18560 18563
mp 18439 1990 18564
intro 18565
gen 18566
mp 328 1990 18567
intro 18568
dne 18569
intro 18570
gen 18571
mp 18388 18428 18572
gen 18573
mp 331 18376 18574
intro 18575
imp 9224 298
imp 259 18577
all 18578
imp 18579 302
imp 18580 89
imp 18581 89
imp 259 18582
imp 18583 89
imp 18584 89
all 18585
imp 18586 89
imp 310 18587
all 18588
imp 1479 298
imp 259 18590
all 18591
imp 18592 215
imp 18593 89
imp 18594 89
imp 259 18595
imp 18596 89
imp 18597 89
all 18598
imp 18599 89
ind 310
= 59 183
imp 18602 89
all 18603
imp 18604 89
imp 1479 18605
imp 259 18606
all 18607
imp 117 89
imp 18608 18609
imp 18610 89
imp 18611 89
imp 250 18612
imp 18613 89
spec 18598 208 1990
= 246 0
imp 18616 89
all 18617
imp 18618 89
spec 196 0 1990
spec 7205 1 7206
spec 7204 0 18621
mp 259 18622 1990
mp 1479 18623 1990
mp 18619 18620 18624
intro 18625
dne 18626
intro 18627
intro 18628
gen 18629
mp 18608 1990 18630
mp 117 18631 13178
intro 18632
mp 18611 18409 18633
intro 18634
mp 18614 18615 18635
intro 18636
mp 18600 18601 18637
= 8 591
imp 18639 89
all 18640
imp 18641 89
imp 18642 298
imp 259 18643
all 18644
imp 18645 8123
imp 18646 89
imp 18647 89
imp 259 18648
imp 18649 89
imp 18650 89
all 18651
imp 18652 89
* 5 183
= 246 18654
imp 18655 89
all 18656
imp 18657 89
* 17 313
= 59 18659
imp 18660 89
all 18661
imp 18662 89
imp 9224 18663
imp 259 18664
all 18665
= 128 18654
imp 18667 89
all 18668
imp 18669 89
imp 18670 89
imp 18666 18671
imp 18672 89
imp 18673 89
imp 18658 18674
imp 18675 89
spec 18651 9366 1990
spec 266 1 1990
spec 265 6 18678
mp 259 18679 1990
spec 250 5 1990
mp 7200 18680 18681
mp 18658 1990 18682
imp 18525 89
spec 3649 183 3651
imp 393 446
imp 259 18686
spec 18687 1 1990
mp 259 18688 1990
spec 281 17 4443
spec 224 183 8416
mp 9224 18691 1990
mp 18684 18692 1990
mp 317 18690 18693
mp 294 18689 18694
mp 298 18685 18695
mp 18663 1990 18696
intro 18697
= 64 18654
spec 18661 5 1990
= 3542 18659
subst 1205 1 183 1990 5371
* 1 313
= 318 18703
spec 66 183 1990
spec 18704 5 18705
subst 18701 183 1 18702 18706
mp 18699 18700 18707
intro 18708
mp 18663 1990 18709
intro 18710
mp 18684 18698 18711
intro 18712
dne 18713
intro 18714
intro 18715
gen 18716
mp 18666 1990 18717
= 8 18654
imp 18719 89
all 18720
imp 18721 89
spec 8487 1 8488
spec 14023 9366 18723
mp 136 18724 1990
spec 289 1 1990
spec 288 6 18726
mp 7200 18727 18681
mp 18722 18725 18728
mp 18670 18718 18729
intro 18730
mp 18673 18683 18731
intro 18732
mp 18676 18677 18733
intro 18734
intro 18735
mp 136 1990 1990
intro 18737
intro 18738
mp 303 1990 18739
intro 18740
dne 18741
mp 136 18736 18742
intro 18743
mp 301 1990 1990
intro 18745
intro 18746
mp 303 1990 18747
intro 18748
dne 18749
mp 301 18744 18750
intro 18751
mp 304 1990 1990
intro 18753
intro 18754
mp 306 1990 18755
intro 18756
dne 18757
mp 304 18752 18758
intro 18759
mp 306 1990 12670
intro 18761
dne 18762
mp 259 18760 18763
intro 18764
mp 307 18765 1990
mp 18653 1990 18766
intro 18767
gen 18768
mp 309 1990 18769
intro 18770
dne 18771
intro 18772
gen 18773
mp 18589 18638 18774
gen 18775
mp 312 18576 18776
intro 18777
+ 3664 1
= 18779 69
imp 18780 89
all 18781
imp 18782 89
= 25 3664
imp 18784 89
all 18785
imp 18786 89
= 128 15298
imp 18788 89
all 18789
imp 18790 89
+ 15298 1
= 18792 5
imp 18793 89
all 18794
imp 18795 89
imp 18796 136
imp 18791 18797
spec 14024 9315 14025
spec 18798 59 18799
= 5 9315
spec 13883 9315 13884
= 1 3664
refl 9315
law 18804
subst 18803 9315 5 8004 18805
mp 18801 18802 18806
mp 18787 18800 18807
= 18792 163
imp 18809 89
all 18810
imp 18811 89
imp 259 18812
imp 2387 18813
= 162 761
imp 18815 89
all 18816
imp 18817 89
imp 123 18818
imp 8189 18819
all 18820
spec 8117 5 8118
spec 18821 51 18822
spec 18814 1 18823
mp 4335 18824 4357
mp 259 18825 1990
mp 18783 18808 18826
intro 18827
gen 18828
gen 18829
mp 290 18778 18830
intro 18831
+ 9611 1
= 18833 8697
imp 18834 89
all 18835
imp 18836 89
= 6741 18
imp 18838 89
all 18839
imp 18840 89
imp 18841 14021
all 18842
spec 181 5 1990
spec 18843 1 18844
spec 179 51 18845
= 184 8697
imp 18847 89
all 18848
imp 18849 89
= 18833 183
imp 18851 89
all 18852
imp 18853 89
+ 9032 1
= 18855 313
imp 18856 89
all 18857
imp 18858 89
= 18855 5
imp 18860 89
all 18861
imp 18862 89
imp 3293 18863
imp 18859 18864
+ 9034 1
= 18866 17
imp 18867 89
all 18868
imp 18869 89
= 18866 5
imp 18871 89
all 18872
imp 18873 89
imp 123 18874
imp 18870 18875
all 18876
spec 140 8697 1990
spec 18877 6 18878
spec 18865 2188 18879
= 8697 6
imp 9749 18863
spec 125 8697 1990
spec 18882 6 18883
subst 18525 6 2099 9762 18527
subst 9749 2099 6 18885 9614
mp 18881 18884 18886
mp 18854 18880 18887
= 7 8697
imp 18889 89
all 18890
imp 18891 89
spec 7925 2188 7930
mp 188 18893 1990
= 208 2188
spec 8690 2188 8691
subst 8698 2188 246 8696 8712
subst 8689 246 2188 18897 8722
mp 18895 18896 18898
mp 18892 18894 18899
mp 18850 18888 18900
mp 18837 18846 18901
intro 18902
gen 18903
gen 18904
mp 283 18832 18905
intro 18906
= 1620 378
imp 18908 89
all 18909
imp 18910 89
* 127 64
= 18912 69
spec 18909 64 1990
* 142 1069
= 18915 1
* 268 5
* 761 17
= 18918 3542
refl 18917
law 18920
subst 18919 268 17 1990 18921
= 1 18918
spec 4266 5 4267
subst 18923 18917 18912 18924 18921
subst 18916 18917 69 18922 18925
mp 18913 18914 18926
intro 18927
mp 18911 1990 18928
intro 18929
gen 18930
mp 271 1990 18931
intro 18932
dne 18933
intro 18934
gen 18935
gen 18936
gen 18937
mp 280 18907 18938
intro 18939
+ 1233 1
= 18941 69
imp 18942 89
all 18943
imp 18944 89
= 18941 5
imp 18946 89
all 18947
imp 18948 89
imp 18949 259
imp 1237 18950
spec 7205 1233 7206
spec 18951 59 18952
= 51 1233
imp 3450 259
spec 125 51 1990
spec 18955 1233 18956
mp 18954 18957 9474
mp 1237 18953 18958
= 18941 163
imp 18960 89
all 18961
imp 18962 89
imp 259 18963
imp 523 18964
= 14070 761
imp 18966 89
all 18967
imp 18968 89
imp 123 18969
imp 389 18970
all 18971
spec 14085 5 14086
spec 18972 51 18973
spec 18965 1 18974
mp 255 18975 1990
mp 259 18976 1990
mp 18945 18959 18977
intro 18978
intro 18979
gen 18980
gen 18981
mp 267 18940 18982
intro 18983
gen 7212
mp 251 18984 18985
intro 18986
= 236 235
= 235 2257
imp 18989 4495
imp 8088 18990
= 2257 236
imp 18992 767
imp 14021 18993
all 18994
spec 241 5 1990
spec 18995 17 18996
spec 18991 1 18997
mp 405 18998 8127
* 127 6
= 1 19000
refl 235
law 19002
subst 19001 235 236 1990 19003
mp 18988 18999 19004
subst 1399 5 17 19005 3463
mp 37 1990 19006
intro 19007
imp 147 2260
imp 6760 2264
all 19010
spec 241 17 1990
spec 19011 5 19012
spec 19009 1 19013
mp 132 19014 1990
mp 237 19015 1990
mp 37 1990 19016
intro 19017
mp 8122 19008 19018
intro 19019
dne 19020
intro 19021
gen 19022
gen 19023
gen 19024
mp 245 18987 19025
intro 19026
= 9366 0
= 142 143
= 1 9038
refl 4837
law 19031
subst 19030 4837 127 4839 19032
subst 19029 0 1 5372 19033
subst 6850 128 17 1990 19034
intro 19035
= 18521 0
= 15131 0
imp 19038 206
spec 233 64 1990
spec 19039 1 19040
+ 1069 5
= 19042 1
= 1 18654
mulS 1 5
law 19045
refl 9366
law 19047
subst 19044 9366 18521 19046 19048
subst 19043 9366 0 1990 19049
mp 19037 19041 19050
mp 206 19036 19051
intro 19052
+ 19000 9366
+ 19000 0
= 19054 19055
+ 1 18654
= 19057 2075
= 18654 0
imp 19058 19059
+ 1 18659
= 19061 13
= 18659 5
imp 19062 19063
all 19064
spec 46 9366 1990
spec 19065 0 19066
spec 19060 19000 19067
* 142 183
+ 19069 18654
= 19070 1
* 128 6
* 6612 183
= 19073 1
* 17 6
* 127 183
= 19076 1
+ 19069 0
= 1 19078
add0 19000
law 19080
refl 19055
law 19082
subst 19079 19055 19000 19081 19083
= 1 19069
refl 19000
law 19086
subst 19085 19000 19075 1990 19087
subst 19077 19000 19055 19084 19088
= 19073 9766
refl 19072
law 19091
subst 19090 128 17 1990 19092
subst 19074 19075 19055 19089 19093
+ 2272 127
+ 64 19095
+ 1 19096
= 1 19073
* 6264 2099
+ 5 142
* 19100 9692
= 19101 1
+ 1 64
+ 19103 19095
+ 17127 1
+ 5 15131
= 19105 19106
spec 22 64 14462
spec 19107 19095 19108
* 1 2099
* 127 2099
+ 19110 19111
* 5 9692
* 142 9692
+ 19113 19114
= 19115 1
+ 19103 19111
+ 17127 19114
= 19118 19105
= 19114 1
+ 127 2272
spec 5847 2272 5848
+ 15298 163
+ 3696 161
= 19124 1
+ 127 163
+ 142 161
= 19127 143
refl 19126
law 19129
subst 19128 163 2272 2277 19130
= 19124 9017
spec 53 127 1990
refl 19123
law 19134
subst 19132 15298 127 19133 19135
subst 19125 19126 19121 19131 19136
* 142 246
+ 3696 1620
= 19138 19139
spec 17194 51 17195
spec 19140 5 19141
subst 19120 19123 19121 19137 19142
subst 19120 19121 19095 19122 19143
refl 19117
law 19145
subst 19119 19111 19095 19144 19146
+ 1 19114
= 19115 19148
= 19113 1
+ 52 64
+ 9315 1069
+ 1 1069
= 19152 19153
refl 19151
law 19155
subst 19154 52 1 9319 19156
spec 9325 5 9327
subst 19150 19151 19103 19157 19158
refl 19112
law 19160
subst 19149 19110 19103 19159 19161
subst 19116 19117 19104 19147 19162
* 19100 1
+ 59 1620
= 19164 19165
spec 79 127 14583
spec 19166 2099 19167
subst 19102 19112 19104 19163 19168
subst 19102 19104 19097 19109 19169
* 6264 6
* 19100 183
= 19172 19164
refl 19171
law 19174
subst 19173 6 2099 9762 19175
spec 5847 1 5848
subst 19090 128 6264 19177 19092
subst 19074 19171 19099 19176 19178
subst 19074 19099 19097 19170 19179
subst 19098 19072 19097 19180 19092
+ 19095 19103
+ 945 142
+ 19183 17127
= 19184 1
+ 64 127
+ 1 19186
+ 2272 19187
+ 1069 142
+ 5 19189
+ 945 19190
= 19191 1
+ 2272 19186
+ 1 19193
+ 945 19189
+ 5 19195
= 19196 8
+ 945 15131
+ 1069 8862
= 19198 19199
spec 17317 64 17318
spec 19200 127 19201
refl 19194
law 19203
subst 19197 19193 19096 19202 19204
spec 17317 1 17318
spec 16378 19186 19206
subst 19192 19194 19097 19205 19207
+ 127 19103
+ 2272 19209
+ 142 17127
+ 945 19211
= 19212 8862
= 19211 1
+ 127 64
+ 1 19215
+ 142 1069
+ 5 19217
= 19218 8
spec 5847 64 5848
refl 19216
law 19221
subst 19219 19215 19186 19220 19222
spec 14905 64 14906
subst 19214 19216 19187 19223 19224
refl 19210
law 19226
subst 19213 19209 19187 19225 19227
+ 19183 1
+ 945 143
= 19229 19230
+ 3814 5
+ 19232 1
= 19233 17313
all 19234
spec 23 2272 1990
spec 19235 127 19236
spec 19231 19103 19237
subst 19185 19210 19188 19228 19238
subst 19185 19188 19097 19208 19239
+ 19095 9366
+ 19183 18654
= 19242 19229
= 18654 1
= 18654 59
subst 19245 6 2099 9762 19048
subst 19244 19110 19103 19159 19246
refl 19241
law 19248
subst 19243 9366 19103 19247 19249
= 19070 19057
= 19069 1
= 19069 1620
subst 19253 6 2099 9762 19087
subst 19252 19111 19095 19144 19254
refl 19054
law 19256
subst 19251 19000 19095 19255 19257
subst 19071 19241 19182 19250 19258
subst 19071 19182 19097 19240 19259
subst 19071 19097 19072 19181 19260
subst 19071 19072 19055 19094 19261
mp 19056 19068 19262
mp 19028 19053 19263
mp 2259 1990 19264
intro 19265
gen 19266
mp 131 1990 19267
intro 19268
dne 19269
intro 19270
intro 19271
gen 19272
gen 19273
gen 19274
mp 242 19027 19275
intro 19276
+ 5 208
= 19278 0
= 208 0
imp 19279 19280
imp 232 19281
all 19282
= 2075 0
imp 19284 5350
ind 232
mp 19285 19286 5366
= 9 0
nz 8
law 19289
s 18
= 19291 1
+ 17 6
= 1 19293
addS 5 1
law 19295
refl 19278
law 19297
subst 19294 19278 9 19296 19298
subst 19292 19278 0 1990 19299
mp 19288 19290 19300
intro 19301
dne 19302
intro 19303
intro 19304
gen 19305
mp 19283 19287 19306
gen 19307
mp 234 19277 19308
intro 19309
spec 7928 1 7929
spec 3295 5 19311
spec 13038 1 13039
mp 123 19313 1990
mp 202 19314 1990
mp 201 19312 19315
mp 219 19316 1990
mp 8600 8601 19317
intro 19318
dne 19319
intro 19320
intro 19321
gen 19322
gen 19323
mp 230 19310 19324
intro 19325
mp 207 18274 1990
spec 1292 1 1990
+ 591 5
= 19329 1
= 1 148
refl 150
law 19332
subst 19331 150 17 1990 19333
subst 1501 17 150 19334 2252
= 19329 143
+ 51 6264
+ 127 208
+ 142 6
= 1 19339
= 19339 1
+ 127 246
+ 142 2099
= 19343 1
+ 51 128
+ 51 6612
= 19346 246
refl 19345
law 19348
subst 19347 128 6264 19177 19349
+ 142 246
+ 51 143
= 19351 19352
spec 14895 51 14896
spec 19353 1 19354
subst 19344 19345 19337 19350 19355
= 19339 143
refl 19338
law 19358
subst 19357 208 246 8722 19359
subst 19341 19342 19337 19356 19360
subst 19340 19338 19337 19361 19359
+ 9003 1
+ 9005 5
= 19364 1
+ 9005 1
= 19366 19352
spec 2103 127 2104
spec 19367 1 19368
subst 19365 19345 19337 19350 19369
= 19329 13
refl 695
law 19372
subst 19371 313 9003 9050 19373
subst 19330 19363 19337 19370 19374
subst 19330 19337 19338 19362 19375
subst 19336 208 5 7251 19376
subst 19330 150 17 19335 19377
mp 3286 19328 19378
intro 19379
mp 1294 1990 19380
intro 19381
gen 19382
mp 211 19327 19383
intro 19384
dne 19385
mp 3289 1990 19386
intro 19387
= 127 128
= 1 4837
refl 9750
law 19391
subst 19390 9750 17 17264 19392
subst 19389 0 1 5372 19393
subst 5093 25 5 1990 19394
mp 37 1990 19395
intro 19396
dne 19397
mp 3289 1990 19398
intro 19399
mp 207 19388 19400
intro 19401
dne 19402
mp 3289 1990 19403
intro 19404
gen 19405
mp 122 1990 19406
intro 19407
dne 19408
intro 19409
intro 19410
gen 19411
gen 19412
mp 226 19326 19413
intro 19414
= 8 183
imp 19416 89
all 19417
imp 19418 89
imp 1160 19419
all 19420
imp 221 19421
all 19422
imp 112 89
imp 19424 1479
all 19425
ind 221
mp 112 1990 5303
intro 19428
dne 19429
intro 19430
gen 19431
mp 19426 19427 19432
spec 189 17 7667
spec 8124 1 1990
imp 665 11973
spec 190 17 1990
spec 19436 1 19437
mp 136 19438 1990
subst 7808 208 5 7251 19439
mp 3289 1990 19440
intro 19441
mp 302 19435 19442
mp 294 19434 19443
subst 18642 208 5 7251 19444
mp 4366 1990 19445
intro 19446
gen 19447
mp 211 19327 19448
intro 19449
dne 19450
mp 19419 1990 19451
intro 19452
spec 112 6 1990
subst 9224 0 1 5372 19454
mp 19419 1990 19455
intro 19456
mp 207 19453 19457
intro 19458
dne 19459
intro 19460
gen 19461
intro 19462
gen 19463
mp 19423 19433 19464
mp 222 19415 19465
intro 19466
imp 19280 89
= 6 208
imp 19469 89
all 19470
imp 19471 89
imp 19468 19472
imp 213 19473
all 19474
imp 5350 89
= 0 208
imp 19477 89
all 19478
imp 19479 89
imp 19476 19480
ind 213
mp 5350 1990 4467
intro 19483
dne 19484
intro 19485
mp 19481 19482 19486
= 208 208
spec 19470 1 1990
refl 208
law 19490
mp 19488 19489 19491
intro 19492
intro 19493
intro 19494
gen 19495
mp 19475 19487 19496
mp 214 19467 19497
intro 19498
mp 201 19312 1990
spec 125 1 1990
spec 124 5 19501
subst 1399 5 1 1990 3463
mp 1205 19502 19503
mp 219 19500 19504
mp 8600 8601 19505
intro 19506
intro 19507
gen 19508
gen 19509
mp 205 19499 19510
intro 19511
nz 1
law 19513
= 19278 5762
+ 1 6
= 19516 2075
= 6 0
imp 19517 19518
+ 1 183
= 19520 13
= 183 5
imp 19521 19522
all 19523
spec 46 208 1990
spec 19524 0 19525
spec 19519 5 19526
= 19293 1
= 1 9750
refl 5762
law 19530
subst 19529 5762 5 5764 19531
subst 16892 5 5762 19532 1990
+ 17 2099
= 19534 1
spec 9602 1 9608
subst 19535 2101 16889 16899 19536
= 19293 25
subst 19538 208 246 8722 19298
subst 19528 15892 16889 19537 19539
subst 19528 16889 7 16907 19540
subst 19528 7 5762 19533 19541
mp 19515 19527 19542
mp 19280 19514 19543
mp 89 1990 19544
intro 19545
gen 19546
mp 194 1990 19547
intro 19548
dne 19549
intro 19550
gen 19551
mp 197 19512 19552
intro 19553
spec 7921 1 1990
+ 313 5
= 19556 208
= 1 150
refl 25
law 19559
subst 19558 25 5 1990 19560
subst 1399 5 25 19561 3463
= 19556 1
+ 51 42
s 25
s 150
= 1 19566
= 19566 1
+ 42 51
+ 6229 51
= 19570 1
+ 1 9692
spec 15893 17 15895
+ 1 9611
+ 5 9032
= 19575 8
refl 19574
law 19577
subst 19576 9611 9692 17259 19578
+ 6229 1
= 19580 9604
spec 22 17 14462
spec 19581 51 19582
subst 19571 19574 19572 19579 19583
subst 19571 19572 19564 19573 19584
s 42
= 1 19570
+ 42 0
s 19588
+ 6229 0
s 19590
= 19591 208
add0 42
law 19593
refl 19589
law 19595
subst 19592 19588 42 19594 19596
addS 42 0
law 19598
subst 19571 19589 19586 19597 19599
refl 19569
law 19601
subst 19587 19569 19586 19600 19602
= 19566 208
refl 19565
law 19605
subst 19604 25 42 6267 19606
subst 19568 19586 19569 19603 19607
subst 19568 19569 19564 19585 19608
subst 19567 19565 19564 19609 19606
+ 9003 5
= 19611 1
+ 51 150
= 19613 246
refl 9601
law 19615
subst 19614 25 42 6267 19616
= 19363 19345
spec 2103 17 2104
spec 19618 1 19619
subst 19612 9601 19564 19617 19620
= 19556 13
refl 184
law 19623
subst 19622 183 9692 17274 19624
subst 19563 9705 19564 19621 19625
subst 19563 19564 19565 19610 19626
subst 19557 25 5 19562 19627
mp 185 19555 19628
intro 19629
mp 7923 1990 19630
intro 19631
gen 19632
mp 122 1990 19633
intro 19634
dne 19635
intro 19636
gen 19637
gen 19638
mp 191 19554 19639
intro 19640
spec 145 1 1990
+ 128 5
= 19643 18
= 6741 128
= 6612 127
imp 19645 19646
= 12194 8
= 12193 5
imp 19648 19649
all 19650
spec 40 128 1990
spec 19651 17 19652
spec 19647 5 19653
+ 6612 17
= 19655 1
+ 1 6229
+ 148 5
= 1 19658
= 19658 1
+ 6531 5
= 19661 1
+ 5 6264
spec 32 127 14755
+ 17 6612
= 19665 25
refl 9604
law 19667
subst 19666 128 6264 19177 19668
+ 6531 1
+ 17 143
= 19670 19671
spec 9622 127 9623
spec 19672 1 19673
subst 19662 9604 19663 19669 19674
subst 19662 19663 19657 19664 19675
= 19658 13
refl 174
law 19678
subst 19677 150 6229 6556 19679
subst 19660 19580 19657 19676 19680
subst 19659 174 19657 19681 19679
+ 6264 5
+ 19100 17
= 19684 1
+ 1 150
+ 5 148
= 19687 8
refl 19686
law 19689
subst 19688 150 6229 6556 19690
+ 19100 1
= 19692 14904
spec 22 127 14462
spec 19693 5 19694
subst 19685 19686 19657 19691 19695
= 19655 42
refl 19643
law 19698
subst 19697 128 6264 19177 19699
subst 19656 19683 19657 19696 19700
subst 19656 19657 174 19682 19701
subst 19656 174 18 1990 19702
mp 19644 19654 19703
mp 129 19642 19704
intro 19705
mp 147 1990 19706
intro 19707
gen 19708
mp 177 1990 19709
intro 19710
dne 19711
intro 19712
gen 19713
gen 19714
gen 19715
mp 182 19641 19716
intro 19717
= 8944 161
imp 19719 89
all 19720
imp 19721 89
= 8956 4119
imp 19723 89
all 19724
imp 19725 89
+ 2272 1620
+ 4119 19727
= 19728 161
spec 19724 19727 1990
+ 945 64
+ 8810 19731
= 19732 3629
= 1 14313
refl 505
law 19735
subst 19734 505 142 1990 19736
subst 4906 142 505 19737 12114
* 14313 5
+ 945 19739
+ 8810 19740
* 14313 1
= 19741 19742
= 1 6612
refl 128
law 19745
subst 19744 128 17 1990 19746
subst 1501 17 128 19747 2252
= 19741 1
+ 2272 3814
+ 4136 19750
+ 64 19751
* 505 128
* 14313 6612
= 1 19754
= 19754 1
+ 5 394
* 19757 6264
+ 17 542
* 19759 19100
= 19760 1
+ 64 2272
+ 4136 3814
+ 19762 19763
+ 1069 945
+ 5980 3824
+ 19765 19766
= 19767 1
+ 2272 19763
+ 64 19769
+ 945 19766
+ 1069 19771
= 19772 15131
+ 945 14394
+ 5980 8862
= 19774 19775
spec 17317 4136 17318
spec 19776 3814 19777
refl 19770
law 19779
subst 19773 19769 19751 19778 19780
+ 19765 1
= 19782 19199
spec 15245 2272 15246
spec 19783 19763 19784
subst 19768 19770 19752 19781 19785
* 5 6264
* 394 6264
+ 19787 19788
* 17 19100
* 542 19100
+ 19790 19791
= 19792 1
+ 19762 19788
+ 19765 19791
= 19795 19782
= 19791 1
+ 1588 4119
+ 3978 8810
= 19799 1
+ 4136 4119
+ 5980 8810
= 19802 14394
spec 14967 127 14968
refl 19801
law 19805
subst 19803 4119 3814 19804 19806
+ 1 8810
= 19799 19808
refl 19798
law 19810
subst 19809 1588 4136 14969 19811
subst 19800 19801 19763 19807 19812
* 542 8
+ 3978 2747
= 19814 19815
spec 7032 1 7033
spec 19816 127 19817
subst 19797 19798 19763 19813 19818
refl 19794
law 19820
subst 19796 19788 19763 19819 19821
+ 1 19791
= 19792 19823
= 19790 1
+ 59 2272
+ 69 945
= 19827 8863
refl 19826
law 19829
subst 19828 59 64 3545 19830
spec 14527 1 14528
spec 72 127 19832
subst 19825 19826 19762 19831 19833
refl 19789
law 19835
subst 19824 19787 19762 19834 19836
subst 19793 19794 19764 19822 19837
* 19759 1
+ 70 2747
= 19839 19840
* 150 1
+ 268 59
= 19842 19843
all 19844
spec 80 5 1990
spec 19845 394 19846
spec 19841 6264 19847
subst 19761 19789 19764 19838 19848
subst 19761 19764 19752 19786 19849
* 19757 128
* 19759 6612
= 19852 19839
refl 19851
law 19854
subst 19853 128 6264 19177 19855
* 1 6612
= 19754 19857
spec 6336 5 6337
refl 19753
law 19860
subst 19858 505 19757 19859 19861
subst 19756 19851 19758 19856 19862
subst 19756 19758 19752 19850 19863
subst 19755 19753 19752 19864 19861
+ 4136 2272
+ 64 19866
+ 3814 19867
+ 5980 945
+ 1069 19869
+ 3824 19870
= 19871 1
+ 3814 19866
+ 64 19873
+ 3824 19869
+ 1069 19875
= 19876 15131
= 19875 1
+ 3814 2272
+ 4136 19879
+ 3824 945
+ 5980 19881
= 19882 14394
+ 3824 1
+ 1 3824
= 19884 19885
spec 15 3814 1990
spec 19886 2272 19887
refl 19880
law 19889
subst 19883 19879 19750 19888 19890
+ 3824 14394
+ 5980 19884
= 19892 19893
+ 3927 8
+ 3927 1
+ 5 19896
= 19895 19897
all 19898
spec 34 3814 1990
spec 19899 4136 19900
spec 19894 2272 19901
subst 19878 19880 19751 19891 19902
refl 19874
law 19904
subst 19877 19873 19751 19903 19905
+ 3824 15131
+ 1069 19884
= 19907 19908
spec 19899 64 19900
spec 19909 19866 19910
subst 19872 19874 19752 19906 19911
* 505 1
+ 2272 19913
+ 3814 19914
+ 3824 19740
= 19916 19884
= 19740 1
+ 64 4136
+ 2272 19919
+ 1069 5980
+ 945 19921
= 19922 1
+ 2272 4136
+ 64 19924
+ 945 5980
+ 1069 19926
= 19927 15131
spec 8864 4136 8865
refl 19925
law 19930
subst 19928 19924 19866 19929 19931
spec 19200 4136 19201
subst 19923 19925 19867 19932 19933
= 19740 8862
= 19739 1
* 19757 1
* 19759 5
= 19938 1
+ 59 1588
+ 69 3978
= 19941 1
+ 64 1588
+ 1069 3978
= 19944 15131
refl 19943
law 19946
subst 19945 1588 4136 14969 19947
= 19941 7001
refl 19940
law 19950
subst 19949 59 64 3545 19951
subst 19942 19943 19919 19948 19952
spec 19841 1 19847
subst 19939 19940 19919 19953 19954
= 19739 64
refl 19913
law 19957
subst 19956 505 19757 19859 19958
subst 19936 19937 19919 19955 19959
refl 19914
law 19961
subst 19935 19913 19919 19960 19962
subst 19918 19920 19867 19934 19963
refl 19915
law 19965
subst 19917 19914 19867 19964 19966
+ 1 19740
= 19741 19968
+ 4119 19914
refl 19970
law 19971
subst 19969 4119 3814 19804 19972
subst 19749 19915 19868 19967 19973
subst 19749 19868 19752 19912 19974
subst 19749 19752 19753 19865 19975
subst 19743 128 17 19748 19976
subst 19733 505 142 19738 19977
mp 19729 19730 19978
intro 19979
mp 19726 1990 19980
intro 19981
gen 19982
mp 131 1990 19983
intro 19984
dne 19985
mp 19722 1990 19986
intro 19987
gen 19988
mp 146 1990 19989
intro 19990
dne 19991
intro 19992
intro 19993
gen 19994
gen 19995
gen 19996
gen 19997
mp 173 19718 19998
intro 19999
+ 394 127
+ 20001 1
= 20002 148
imp 20003 89
all 20004
imp 20005 89
+ 542 142
+ 20007 1
= 20008 20001
imp 20009 89
all 20010
imp 20011 89
+ 20001 8
= 20013 148
spec 20010 8 1990
+ 20007 18
= 20016 6264
+ 14313 1
= 20016 20018
= 20016 1
+ 127 394
+ 5 20021
+ 1 20022
+ 505 128
+ 14313 6612
= 1 20025
= 20025 1
+ 19757 6264
+ 19759 19100
= 20029 1
+ 1 20021
+ 5 20031
spec 32 20021 14755
+ 394 6264
+ 5 20034
+ 542 19100
+ 17 20036
= 20037 25
= 20036 1
+ 1 20001
+ 5 20007
= 20041 8
spec 6336 127 6337
refl 20040
law 20044
subst 20042 20001 20021 20043 20045
+ 549 8
+ 5 6465
= 20047 20048
all 20049
spec 34 394 1990
spec 20050 1 20051
spec 6220 127 20052
subst 20039 20040 20031 20046 20053
refl 20035
law 20055
subst 20038 20034 20031 20054 20056
+ 19759 1
+ 17 2852
= 20058 20059
spec 9622 394 9623
spec 20060 6264 20061
subst 20030 20035 20032 20057 20062
subst 20030 20032 20023 20033 20063
+ 19757 128
+ 19759 6612
= 20066 20058
refl 20065
law 20068
subst 20067 128 6264 19177 20069
+ 1 6612
= 20025 20071
refl 20024
law 20073
subst 20072 505 19757 19859 20074
subst 20027 20065 20028 20070 20075
subst 20027 20028 20023 20064 20076
subst 20026 20024 20023 20077 20074
+ 20021 13
+ 142 542
+ 20080 6680
= 20081 1
+ 1 19757
+ 127 20083
+ 5 19759
+ 142 20085
= 20086 1
+ 127 19757
+ 1 20088
+ 142 19759
+ 5 20090
= 20091 8
+ 142 25
= 20093 19671
spec 14895 5 14896
spec 20094 394 20095
refl 20089
law 20097
subst 20092 20088 20022 20096 20098
spec 14905 19757 14906
subst 20087 20089 20023 20099 20100
+ 394 13
+ 127 20102
+ 542 6680
+ 142 20104
= 20105 143
= 20104 1
+ 1 505
+ 5 14313
= 20109 8
refl 20108
law 20111
subst 20110 505 19757 19859 20112
spec 6220 5 20052
subst 20107 20108 20083 20113 20114
refl 20103
law 20116
subst 20106 20102 20083 20115 20117
+ 20080 1
+ 142 2852
= 20119 20120
= 6752 14892
all 20122
spec 23 127 1990
spec 20123 394 20124
spec 20121 13 20125
subst 20082 20103 20084 20118 20126
subst 20082 20084 20023 20101 20127
+ 20021 8
+ 20080 18
= 20130 20119
refl 20129
law 20132
subst 20131 8 13 6702 20133
+ 1 18
= 20016 20135
refl 20013
law 20137
subst 20136 20001 20021 20043 20138
subst 20020 20129 20079 20134 20139
subst 20020 20079 20023 20128 20140
subst 20020 20023 20024 20078 20141
subst 20019 128 17 19748 20142
subst 20017 505 142 19738 20143
mp 20014 20015 20144
intro 20145
mp 20012 1990 20146
intro 20147
gen 20148
mp 131 1990 20149
intro 20150
dne 20151
mp 20006 1990 20152
intro 20153
gen 20154
mp 146 1990 20155
intro 20156
dne 20157
intro 20158
intro 20159
gen 20160
gen 20161
gen 20162
gen 20163
mp 160 20000 20164
intro 20165
= 14903 17
spec 8107 8 1990
+ 394 18
= 20169 1
= 20169 13
= 1 12193
subst 20172 6612 127 1990 12334
subst 3504 127 6612 20173 11414
+ 1 19100
+ 12193 5
= 1 20176
= 20176 1
+ 12518 5
= 20179 1
+ 5 5846
spec 32 142 14755
+ 17 505
= 20183 25
spec 5972 1 5973
refl 14904
law 20186
subst 20184 143 5846 20185 20187
+ 12518 1
+ 17 2837
= 20189 20190
spec 9622 142 9623
spec 20191 1 20192
subst 20180 14904 20181 20188 20193
subst 20180 20181 20175 20182 20194
= 20176 13
spec 5972 5 5973
refl 6741
law 20198
subst 20196 6612 19100 20197 20199
subst 20178 19692 20175 20195 20200
subst 20177 6741 20175 20201 20199
+ 142 13
+ 394 6680
= 20204 1
+ 5 12193
= 20206 8
refl 20071
law 20208
subst 20207 6612 19100 20197 20209
spec 6221 1 6222
spec 14894 5 20211
subst 20205 20071 20175 20210 20212
= 20169 2837
refl 14903
law 20215
subst 20214 8 13 6702 20216
subst 20170 20203 20175 20213 20217
subst 20170 20175 6741 20202 20218
subst 20171 6612 127 20174 20219
subst 20170 128 17 19748 20220
mp 20167 20168 20221
intro 20222
mp 8109 1990 20223
intro 20224
gen 20225
mp 131 1990 20226
intro 20227
dne 20228
mp 14021 1990 20229
intro 20230
gen 20231
mp 131 1990 20232
intro 20233
dne 20234
intro 20235
intro 20236
gen 20237
gen 20238
gen 20239
mp 141 20166 20240
intro 20241
= 5762 1
spec 121 0 1990
= 9750 1
subst 20245 5 1 1990 5764
mp 20243 20244 20246
intro 20247
intro 20248
gen 20249
gen 20250
mp 126 20242 20251
intro 20252
= 2188 208
spec 115 51 1990
= 1 6
subst 20256 208 246 8722 19491
subst 8699 246 208 20257 8696
mp 20254 20255 20258
intro 20259
gen 20260
mp 118 20253 20261
intro 20262
spec 110 1 1990
mp 3 20264 5042
intro 20265
gen 20266
mp 113 20263 20267
intro 20268
= 2075 1
spec 105 0 1990
mp 20270 20271 8704
intro 20272
gen 20273
mp 108 20269 20274
intro 20275
* 1 0
= 20277 0
spec 100 0 1990
mul0 1
law 20280
mp 20278 20279 20281
intro 20282
gen 20283
mp 103 20276 20284
intro 20285
spec 95 1 1990
mp 56 20287 8715
intro 20288
gen 20289
mp 98 20286 20290
intro 20291
spec 90 51 1990
mp 53 20293 9319
intro 20294
gen 20295
mp 93 20292 20296
intro 20297
* 69 208
* 17 236
= 20299 20300
imp 84 20301
all 20302
* 59 0
* 5 20277
= 20304 20305
ind 84
* 69 0
= 20308 1
= 4826 70
= 1 5352
refl 20277
law 20312
subst 20311 20277 0 20281 20313
refl 5352
law 20315
subst 20310 0 20277 20314 20316
= 1 4826
mul0 5
law 20319
subst 20318 5352 0 20320 20316
subst 2245 5352 20305 20317 20321
mul0 59
law 20323
subst 20309 0 20305 20322 20324
mp 20306 20307 20325
* 378 6
= 20327 1
+ 82 69
* 378 5
+ 20330 378
= 20331 1
+ 83 69
+ 17532 378
= 20334 1
+ 59 5
* 17 20336
+ 69 17
* 127 20338
= 20339 268
= 1 19075
mulS 5 1
law 20342
refl 236
law 20344
subst 20341 236 20336 20343 20345
refl 20337
law 20347
subst 20340 20336 236 20346 20348
= 1 20339
* 127 818
+ 17532 268
= 20351 20352
spec 15310 59 15311
spec 20353 5 20354
subst 20350 20337 20333 20355 20348
subst 20335 20337 20300 20349 20356
= 20331 16705
refl 20329
law 20359
subst 20358 82 83 1990 20360
subst 20332 20333 20300 20357 20361
mulS 69 1
law 20363
subst 20328 20329 20300 20362 20364
intro 20365
gen 20366
mp 20303 20326 20367
gen 20368
gen 20369
mp 87 20298 20370
intro 20371
* 6712 5
= 20373 1
* 1 18
* 5 6712
= 20376 1
+ 3542 64
+ 2272 1069
= 20379 1
+ 70 64
+ 163 1069
= 20382 800
spec 66 1 1990
spec 65 5 20384
refl 20381
law 20386
subst 20383 64 59 20385 20387
= 20379 19153
spec 65 17 20384
refl 20378
law 20391
subst 20389 3542 70 20390 20392
subst 20380 20381 77 20388 20393
* 5 128
+ 2272 59
= 20395 20396
spec 73 17 9326
spec 20397 5 20398
subst 20377 20378 77 20394 20399
* 6712 1
* 1 6712
= 20401 20402
spec 66 18 1990
spec 20403 1 20404
subst 20374 20375 77 20400 20405
gen 20406
gen 20407
gen 20408
mp 81 20372 20409
intro 20410
* 17 19278
+ 69 235
= 20412 20413
imp 72 20414
all 20415
* 5 2075
+ 59 5352
= 20417 20418
ind 72
* 17 5762
= 20421 1
= 69 1
+ 59 0
+ 69 0
= 20425 818
refl 20424
law 20427
subst 20426 0 5352 20321 20428
= 1 20425
add0 59
law 20431
subst 20430 20424 59 20432 20428
subst 20423 20424 20418 20429 20433
= 20421 70
refl 20417
law 20436
subst 20435 2075 1 8704 20437
subst 20422 59 20418 20434 20438
mp 20419 20420 20439
* 127 19293
= 20441 1
* 17 9
* 127 19291
= 20444 1
+ 68 17
* 127 18
+ 20447 127
= 20448 1
+ 71 17
+ 378 163
+ 20451 127
= 20452 1
+ 70 17
+ 69 20454
+ 163 127
+ 378 20456
= 20457 787
mulS 17 1
law 20459
subst 19001 235 20454 20460 19003
refl 20455
law 20462
subst 20458 20454 235 20461 20463
+ 20451 1
+ 378 800
= 20465 20466
+ 5096 1
+ 751 8
= 20468 20469
all 20470
spec 23 69 1990
spec 20471 70 20472
spec 20467 17 20473
subst 20453 20455 20413 20464 20474
= 20448 6264
refl 20446
law 20477
subst 20476 68 71 1990 20478
subst 20449 20450 20413 20475 20479
mulS 17 8
law 20481
subst 20445 20446 20413 20480 20482
= 20441 268
refl 20412
law 20485
subst 20484 19278 9 19296 20486
subst 20442 20443 20413 20483 20487
intro 20488
gen 20489
mp 20416 20440 20490
gen 20491
gen 20492
mp 75 20411 20493
intro 20494
= 236 18292
imp 65 20496
all 20497
= 20277 48
ind 65
= 5352 1
subst 20501 0 48 11811 20281
mp 20499 20500 20502
= 19075 1
= 20338 1
+ 64 5
* 6 17
= 1 20507
spec 62 1 1990
spec 61 5 20509
refl 18292
law 20511
subst 20508 18292 20506 20510 20512
= 20338 42
refl 20336
law 20515
subst 20514 59 64 1990 20516
subst 20505 20506 18292 20513 20517
subst 20504 20336 18292 20518 20343
intro 20519
gen 20520
mp 20498 20503 20521
gen 20522
mp 67 20495 20523
intro 20524
* 6 208
+ 236 208
= 20526 20527
imp 61 20528
all 20529
+ 20277 0
= 18410 20531
ind 61
= 18414 1
+ 5352 0
= 1 20535
add0 20277
law 20537
refl 20531
law 20539
subst 20536 20531 20277 20538 20540
subst 2245 20277 20531 20541 20314
subst 20534 0 20531 20542 18418
mp 20532 20533 20543
* 183 6
= 20545 1
+ 12010 183
= 20547 1
+ 60 6
+ 69 5
+ 20550 183
= 20551 1
+ 60 5
s 20553
+ 20550 17
s 20555
= 20556 1
+ 20336 1
s 20558
+ 20338 5
s 20560
= 20561 1
+ 20336 208
+ 20338 6
= 20564 19516
refl 20563
law 20566
subst 20565 20336 236 20346 20567
= 1 20564
addS 20336 1
law 20570
subst 20569 20563 20559 20571 20567
subst 20562 20563 20527 20568 20572
= 20556 208
+ 20550 1
+ 818 5
= 20575 20576
+ 475 1
+ 787 5
= 20578 20579
all 20580
spec 29 59 1990
spec 20581 1 20582
spec 20577 5 20583
refl 20554
law 20585
subst 20574 20553 20558 20584 20586
subst 20557 20559 20527 20573 20587
addS 60 5
law 20589
subst 20552 20554 20527 20588 20590
= 20547 19520
subst 20592 58 60 1990 18534
subst 20548 20549 20527 20591 20593
mulS 6 1
law 20595
subst 20546 18532 20527 20594 20596
intro 20597
gen 20598
mp 20530 20544 20599
gen 20600
mp 63 20525 20601
intro 20602
* 51 208
= 20604 208
imp 56 20605
all 20606
* 51 0
= 20608 0
ind 56
mul0 51
law 20611
mp 20609 20610 20612
* 51 6
= 20614 1
+ 55 51
+ 2131 51
= 20617 1
+ 55 0
s 20619
+ 2131 0
s 20621
= 20622 1
subst 8714 55 1 1990 8717
= 20622 208
add0 55
law 20626
refl 20620
law 20628
subst 20625 20619 55 20627 20629
subst 20623 8685 208 20624 20630
addS 55 0
law 20632
subst 20618 20620 208 20631 20633
mulS 51 1
law 20635
subst 20615 20616 208 20634 20636
intro 20637
gen 20638
mp 20607 20613 20639
mp 57 20603 20640
intro 20641
= 9315 1
+ 20277 1
+ 5352 5
= 20645 1
= 20645 13
refl 20644
law 20648
subst 20647 20277 0 20281 20649
subst 20646 2 1 5042 20650
mulS 1 0
law 20652
subst 20643 20644 1 20651 20653
gen 20654
mp 54 20642 20655
intro 20656
* 0 208
= 20658 0
imp 49 20659
all 20660
= 1227 0
ind 49
mp 20662 20663 9460
* 0 6
= 20665 1
+ 48 0
+ 5045 0
= 20668 1
add0 48
law 20670
subst 20669 48 0 1990 20671
mulS 0 1
law 20673
subst 20666 20667 0 20672 20674
intro 20675
gen 20676
mp 20661 20664 20677
mp 50 20657 20678
intro 20679
= 128 25
imp 20681 2259
= 143 8
imp 20683 2263
all 20684
spec 40 17 1990
spec 20685 5 20686
spec 20682 1 20687
= 150 1
= 6229 1
spec 14 5 8695
subst 20690 13 8 20691 1990
subst 20689 42 8 20692 6267
mp 36 20688 20693
intro 20694
gen 20695
gen 20696
gen 20697
mp 47 20680 20698
intro 20699
+ 17 208
= 20701 19278
imp 20702 37
imp 38 20703
all 20704
= 5762 2075
imp 20706 119
ind 38
subst 20245 2075 1 8704 1990
subst 768 5762 1 20709 19532
intro 20710
mp 20707 20708 20711
= 19565 9
inj 25 8
law 20714
+ 127 6
= 20716 1
subst 20717 19278 9 19296 1990
= 1 20716
addS 17 1
law 20720
refl 20701
law 20722
subst 20719 20701 19565 20721 20723
subst 19568 20701 9 20718 20724
mp 20713 20715 20725
mp 36 1990 20726
intro 20727
intro 20728
gen 20729
mp 20705 20712 20730
gen 20731
gen 20732
mp 41 20700 20733
intro 20734
+ 127 18
= 20736 1
+ 6712 5
= 20738 1
+ 6680 1
+ 6806 1
= 20741 15158
spec 9622 17 9623
spec 20742 1 20743
= 20738 13
spec 6265 5 6266
refl 19
law 20747
subst 20745 18 6680 20746 20748
subst 20739 20740 31 20744 20749
= 1 20738
+ 6712 1
= 20752 15157
spec 15181 5 15182
spec 20753 1 20754
subst 20751 19 20 20755 20748
subst 20737 19 31 20750 20756
gen 20757
gen 20758
gen 20759
mp 35 20735 20760
intro 20761
+ 17 13
+ 150 17
= 1 20764
spec 15181 1 15182
spec 9621 5 20766
refl 26
law 20768
subst 20765 26 20763 20767 20769
= 20736 128
refl 20
law 20772
subst 20771 8 13 6702 20773
subst 20737 20763 26 20770 20774
subst 20739 20 26 20775 20755
gen 20776
gen 20777
gen 20778
mp 30 20762 20779
intro 20780
+ 18 208
+ 17 19278
= 20782 20783
imp 21 20784
all 20785
+ 8 0
+ 5 2075
= 20787 20788
ind 21
+ 18 0
= 20791 1
= 18 25
= 1 5762
refl 2075
law 20795
subst 20794 2075 1 8704 20796
refl 8
law 20798
subst 20793 1 2075 20797 20799
add0 8
law 20801
subst 20792 8 20788 20800 20802
mp 20789 20790 20803
+ 6712 6
= 20805 1
s 19
s 20738
= 20808 1
s 20
s 20736
= 20811 1
+ 17 9
+ 127 19291
= 20814 128
refl 20813
law 20816
subst 20815 9 19278 19299 20817
= 1 20814
addS 17 8
law 20820
subst 20819 20813 20810 20821 20817
subst 20812 20813 20783 20818 20822
= 20808 208
refl 20807
law 20825
subst 20824 19 20 1990 20826
subst 20809 20810 20783 20823 20827
addS 18 1
law 20829
subst 20806 20807 20783 20828 20830
intro 20831
gen 20832
mp 20786 20804 20833
gen 20834
gen 20835
mp 24 20781 20836
intro 20837
= 19278 16884
imp 14 20839
all 20840
= 2075 2
ind 14
= 1 6742
refl 2
law 20845
subst 20844 2 1 5042 20846
subst 20243 1 2 20847 8704
mp 20842 20843 20848
s 13
= 1 16887
spec 11 1 1990
spec 10 5 20852
subst 20851 16884 20850 20853 16912
= 19291 208
refl 9
law 20856
subst 20855 8 13 1990 20857
subst 19292 20850 16884 20854 20858
subst 19528 9 16884 20859 19296
intro 20860
gen 20861
mp 20841 20849 20862
gen 20863
mp 16 20838 20864
intro 20865
+ 6 208
s 19278
= 20867 20868
imp 10 20869
all 20870
+ 208 0
= 20872 8700
ind 10
+ 6 0
= 20875 1
subst 19469 1 2075 20797 19491
add0 208
law 20878
subst 20876 208 8700 20877 20879
mp 20873 20874 20880
+ 183 6
= 20882 1
s 7
s 16890
= 20885 1
s 9
s 19291
= 20888 208
refl 20887
law 20890
subst 20889 9 19278 19299 20891
= 20885 208
refl 20884
law 20894
subst 20893 7 9 1990 20895
subst 20886 20887 20868 20892 20896
addS 6 1
law 20898
subst 20883 20884 20868 20897 20899
intro 20900
gen 20901
mp 20871 20881 20902
gen 20903
mp 12 20866 20904
intro 20905
+ 0 208
= 20907 208
imp 3 20908
all 20909
= 9455 0
ind 3
mp 20911 20912 9457
+ 0 6
= 20914 1
s 2
s 6742
= 20917 208
refl 20916
law 20919
subst 20918 2 1 1990 20920
addS 0 1
law 20922
subst 20915 20916 208 20921 20923
intro 20924
gen 20925
mp 20910 20913 20926
mp 4 20906 20927"
open FactorSingleKernel.ReplayBlock
theorem goalOk : allowed FactorSingleKernel.Theory.pa target := by decide +kernel
noncomputable def part0 := take FactorSingleKernel.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take FactorSingleKernel.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take FactorSingleKernel.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take FactorSingleKernel.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take FactorSingleKernel.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take FactorSingleKernel.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take FactorSingleKernel.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take FactorSingleKernel.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take FactorSingleKernel.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take FactorSingleKernel.Theory.pa part8.rest 13
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take FactorSingleKernel.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take FactorSingleKernel.Theory.pa part10.rest 13
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take FactorSingleKernel.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take FactorSingleKernel.Theory.pa part12.rest 10
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take FactorSingleKernel.Theory.pa part13.rest 9
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take FactorSingleKernel.Theory.pa part14.rest 1
theorem result15 : part15.passed := by decide +kernel
theorem bodyOk : done FactorSingleKernel.Theory.pa target part15.rest := by decide +kernel
theorem verified : FactorSingleKernel.accept FactorSingleKernel.Theory.pa target certificate := 
  finish FactorSingleKernel.Theory.pa target certificate goalOk
    (link FactorSingleKernel.Theory.pa target (start certificate) 24 result0
    (link FactorSingleKernel.Theory.pa target part0.rest 11 result1
    (link FactorSingleKernel.Theory.pa target part1.rest 12 result2
    (link FactorSingleKernel.Theory.pa target part2.rest 2 result3
    (link FactorSingleKernel.Theory.pa target part3.rest 2 result4
    (link FactorSingleKernel.Theory.pa target part4.rest 2 result5
    (link FactorSingleKernel.Theory.pa target part5.rest 5 result6
    (link FactorSingleKernel.Theory.pa target part6.rest 6 result7
    (link FactorSingleKernel.Theory.pa target part7.rest 7 result8
    (link FactorSingleKernel.Theory.pa target part8.rest 13 result9
    (link FactorSingleKernel.Theory.pa target part9.rest 9 result10
    (link FactorSingleKernel.Theory.pa target part10.rest 13 result11
    (link FactorSingleKernel.Theory.pa target part11.rest 7 result12
    (link FactorSingleKernel.Theory.pa target part12.rest 10 result13
    (link FactorSingleKernel.Theory.pa target part13.rest 9 result14
    (link FactorSingleKernel.Theory.pa target part14.rest 1 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((n10 = 0) → (n9 = 0)) → ((((∀ n12 : Nat, ((((Nat.succ 0) + n12) = n10) → False)) → False) → ((∀ n12 : Nat, (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n10) → False)) → False) → ((((n10 * n9) + n12) = n11) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n12 : Nat, (((n10 * n12) = n11) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) → False)) → False) → (((∀ n12 : Nat, ((n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n5 = n6))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))) → False)) → False) → False)) → False))))))) → (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))))) → ((((∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) = n0) → False)) → False) → False) → (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0))))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (n1 * n1)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, (((n0 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((n5 * n7) = n6) → False)) → False) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))) → False)) → False) → False)) → False))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n4) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n9 : Nat, ((n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n8) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8)))) → False)) → False))))) → ((∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) → (((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 * n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  FactorSingleKernel.export_negative verified FactorSingleKernel.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n6)))) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (∃ n10 : Nat, (∃ n11 : Nat, ((((n10 = 0) → (n9 = 0)) ∧ ((∃ n12 : Nat, (((Nat.succ 0) + n12) = n10)) → (∃ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n10)) ∧ (((n10 * n9) + n12) = n11))))) ∧ ((∃ n12 : Nat, ((n10 * n12) = n11)) ∧ (((∃ n12 : Nat, (((Nat.succ (n10 * n8)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n10 * n8))))) ∧ ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n3)))) ∧ (∃ n12 : Nat, (n2 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n3))) + n11))))))))))))))) → (n5 = n6))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n6) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n6) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n7)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n1))) + (n8 * n7))))))))))) → (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n4)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n6) * n3))) + n7)))) → (∃ n8 : Nat, ((n7 * n8) = n5))))))))))))))) ∧ ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → False) → (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ (Nat.succ 0))))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → False)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → (((∃ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)) * n2) = n0)) → False) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) * n2) = n0)) → False) → (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ (((Nat.succ (Nat.succ 0)) * n1) + (Nat.succ 0)))))) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, (((Nat.succ n0) + n2) = (n1 * n1))) → ((∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n2 : Nat, ((n0 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → ((∃ n7 : Nat, ((n5 * n7) = n6)) → ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n8)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n1))) + (n9 * n8))))))))))) → ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n4)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n9 : Nat, (n2 = ((n9 * (Nat.succ ((Nat.succ n7) * n3))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n8)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n8)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n8))))))))) → (∃ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n7) * n3))) + n5))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((n0 * n1) = (n0 * n2)) → (n1 = n2)))))) ∧ ((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ 0)))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = (Nat.succ (Nat.succ 0)))) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0))))))))))))))))) :=
  FactorSingleKernel.export_correct verified FactorSingleKernel.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end FactorSingleReplay

-- FactorSinglePA's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace FactorSingleReplay
open FactorSingleKernel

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

end FactorSingleReplay
