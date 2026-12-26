-- Self-contained FactorDvdKernel certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace FactorDvdKernel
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

end FactorDvdKernel



namespace FactorDvdKernel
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

end FactorDvdKernel



namespace FactorDvdKernel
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

end FactorDvdKernel



namespace FactorDvdKernel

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

end FactorDvdKernel



namespace FactorDvdKernel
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

end FactorDvdKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace FactorDvdKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``FactorDvdKernel.Term.var
  | "z" => some ``FactorDvdKernel.Term.zero
  | "s" => some ``FactorDvdKernel.Term.succ
  | "+" => some ``FactorDvdKernel.Term.add
  | "*" => some ``FactorDvdKernel.Term.mul
  | "bot" => some ``FactorDvdKernel.Form.bot
  | "=" => some ``FactorDvdKernel.Form.eq
  | "in" => some ``FactorDvdKernel.Form.mem
  | "imp" => some ``FactorDvdKernel.Form.imp
  | "all" => some ``FactorDvdKernel.Form.allN
  | "allS" => some ``FactorDvdKernel.Form.allS
  | "refl" => some ``FactorDvdKernel.Law.refl
  | "inj" => some ``FactorDvdKernel.Law.injective
  | "nz" => some ``FactorDvdKernel.Law.nonzero
  | "add0" => some ``FactorDvdKernel.Law.addZero
  | "addS" => some ``FactorDvdKernel.Law.addSucc
  | "mul0" => some ``FactorDvdKernel.Law.mulZero
  | "mulS" => some ``FactorDvdKernel.Law.mulSucc
  | "?" => some ``FactorDvdKernel.Proof.hole
  | "hyp" => some ``FactorDvdKernel.Proof.hyp
  | "law" => some ``FactorDvdKernel.Proof.law
  | "intro" => some ``FactorDvdKernel.Proof.intro
  | "mp" => some ``FactorDvdKernel.Proof.app
  | "dne" => some ``FactorDvdKernel.Proof.dne
  | "gen" => some ``FactorDvdKernel.Proof.genN
  | "genS" => some ``FactorDvdKernel.Proof.genS
  | "spec" => some ``FactorDvdKernel.Proof.specN
  | "specS" => some ``FactorDvdKernel.Proof.specS
  | "subst" => some ``FactorDvdKernel.Proof.subst
  | "ind" => some ``FactorDvdKernel.Proof.ind
  | "comp" => some ``FactorDvdKernel.Proof.comp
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

end FactorDvdKernel.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace FactorDvdKernel.ReplayBlock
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

end FactorDvdKernel.ReplayBlock


namespace FactorDvdReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : FactorDvdKernel.Form :=
  peanis_table% "z
s 0
s 1
v n0
+ 2 3
v n3
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n4
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
= 3 0
imp 27 7
* 1 11
s 29
= 4 30
imp 31 7
all 32
imp 33 7
v n2
* 3 30
+ 36 1
= 35 37
imp 38 7
all 39
imp 40 7
imp 41 7
imp 34 42
imp 43 7
s 35
+ 45 3
v n7
= 46 47
imp 48 7
all 49
imp 50 7
s 11
+ 52 3
* 45 5
s 54
= 53 55
imp 56 7
all 57
imp 58 7
* 3 55
+ 60 11
= 13 61
imp 62 7
all 63
imp 64 7
imp 65 7
imp 59 66
imp 67 7
v n8
* 11 69
s 70
+ 71 3
s 45
* 73 5
s 74
= 72 75
imp 76 7
all 77
imp 78 7
* 3 75
+ 80 70
= 13 81
imp 82 7
all 83
imp 84 7
imp 85 7
imp 79 86
imp 87 7
imp 68 88
imp 51 89
all 90
all 91
s 5
+ 93 3
v n5
s 95
* 96 11
s 97
= 94 98
imp 99 7
all 100
imp 101 7
* 3 98
+ 103 5
= 35 104
imp 105 7
all 106
imp 107 7
imp 108 7
imp 102 109
imp 110 7
imp 111 7
imp 92 112
imp 113 7
imp 114 7
imp 44 115
imp 116 7
imp 117 7
all 118
imp 119 7
imp 120 7
all 121
imp 122 7
= 12 35
imp 124 7
all 125
imp 126 7
imp 123 127
all 128
= 4 13
imp 130 7
all 131
imp 132 7
= 12 95
imp 134 7
all 135
imp 136 7
= 3 13
imp 19 138
imp 137 139
all 140
imp 141 7
imp 133 142
imp 143 7
+ 95 3
= 145 1
imp 146 7
all 147
imp 148 7
= 11 0
imp 149 150
= 35 0
imp 152 150
v n10
* 11 154
s 155
+ 156 3
= 157 75
imp 158 7
all 159
imp 160 7
+ 80 155
= 13 162
imp 163 7
all 164
imp 165 7
imp 166 7
imp 161 167
imp 168 7
imp 68 169
imp 51 170
all 171
all 172
imp 173 112
imp 174 7
imp 175 7
imp 44 176
imp 177 7
imp 178 7
all 179
imp 180 7
imp 181 7
all 182
imp 183 7
* 3 11
= 185 5
imp 186 7
imp 184 187
imp 188 7
imp 189 7
all 190
imp 191 7
= 4 95
imp 193 7
all 194
imp 195 7
imp 152 7
* 95 3
= 198 11
imp 199 7
all 200
imp 201 7
imp 202 7
imp 197 203
imp 196 204
imp 205 7
imp 192 206
imp 207 7
imp 208 7
imp 153 209
imp 210 7
imp 211 7
imp 151 212
imp 213 7
imp 214 7
all 215
imp 216 7
imp 144 217
imp 144 7
imp 219 27
imp 220 7
imp 218 221
imp 222 7
+ 5 3
= 224 11
imp 225 7
all 226
imp 227 7
imp 223 228
all 229
imp 129 230
imp 230 129
imp 232 7
imp 231 233
imp 234 7
imp 28 235
imp 26 236
all 237
all 238
all 239"
noncomputable def certificate : FactorDvdKernel.Proof :=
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
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
v n5
* 5 267
s 268
+ 269 1
s 168
* 271 112
s 272
= 270 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 268
= 127 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
imp 266 286
imp 251 287
all 288
all 289
imp 247 89
imp 290 291
imp 292 89
imp 293 89
imp 247 294
imp 295 89
imp 296 89
all 297
imp 298 89
imp 299 89
all 300
imp 301 89
all 302
+ 51 1
= 304 6
imp 305 89
all 306
imp 307 89
all 308
= 304 17
imp 310 89
all 311
imp 312 89
= 304 5
imp 314 89
all 315
imp 316 89
= 304 69
imp 318 89
all 319
imp 320 89
imp 317 321
imp 313 322
all 323
all 324
* 112 1
= 326 17
imp 327 89
all 328
imp 329 89
= 326 69
imp 331 89
all 332
imp 333 89
imp 330 334
all 335
all 336
all 337
imp 173 108
all 339
all 340
= 25 69
imp 342 89
all 343
imp 344 89
imp 317 345
all 346
all 347
= 8 112
imp 349 89
all 350
imp 351 89
= 59 17
imp 353 89
all 354
imp 355 89
imp 352 356
imp 317 357
all 358
imp 121 89
imp 359 360
imp 361 89
imp 362 89
imp 317 363
imp 364 89
imp 365 89
all 366
imp 367 89
all 368
all 369
s 112
= 7 371
imp 372 89
all 373
imp 374 89
* 371 1
+ 376 5
= 377 17
imp 378 89
all 379
imp 380 89
imp 381 89
imp 375 382
imp 383 89
imp 384 89
all 385
imp 386 89
all 387
all 388
* 253 1
+ 390 5
= 391 127
imp 392 89
all 393
imp 394 89
imp 395 89
imp 257 396
imp 397 89
imp 398 266
all 399
all 400
all 401
all 402
imp 266 89
all 404
imp 405 89
all 406
all 407
all 408
imp 317 197
all 410
* 5 5
* 5 412
s 413
= 58 414
imp 415 89
all 416
imp 417 89
imp 317 418
all 419
* 112 17
* 421 59
* 148 70
= 422 423
all 424
all 425
all 426
all 427
= 304 127
imp 429 89
all 430
imp 431 89
= 8 127
imp 433 89
all 434
imp 435 89
= 59 267
imp 437 89
all 438
imp 439 89
imp 436 440
imp 317 441
all 442
= 25 112
imp 444 89
all 445
imp 446 89
= 7 17
imp 448 89
all 449
imp 450 89
* 168 267
s 452
* 453 5
* 371 267
s 455
* 456 1
s 457
= 454 458
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 451 465
imp 447 466
imp 443 467
imp 432 468
all 469
all 470
all 471
all 472
s 70
* 5 474
+ 475 1
* 17 476
s 477
s 69
* 479 474
= 478 480
all 481
all 482
all 483
= 59 112
imp 485 89
all 486
imp 487 89
imp 204 488
imp 317 489
all 490
= 7 112
imp 492 89
all 493
imp 494 89
* 6 127
s 496
* 497 1
* 371 127
s 499
* 500 17
s 501
= 498 502
imp 503 89
all 504
imp 505 89
imp 495 506
all 507
imp 508 89
all 509
imp 510 89
imp 491 511
imp 313 512
all 513
all 514
s 376
+ 421 5
* 516 517
+ 17 518
* 1 517
+ 520 17
* 521 371
+ 522 5
= 519 523
all 524
all 525
all 526
all 527
= 169 500
imp 529 89
all 530
imp 531 89
* 1 500
+ 533 17
= 267 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 532 539
imp 540 89
* 500 1
= 542 5
imp 543 89
all 544
imp 545 89
+ 267 5
= 547 534
imp 548 89
all 549
imp 550 89
imp 551 89
imp 532 552
imp 553 89
imp 546 554
imp 541 555
all 556
all 557
all 558
all 559
all 560
= 304 112
imp 562 89
all 563
imp 564 89
= 59 127
imp 566 89
all 567
imp 568 89
imp 352 569
imp 317 570
all 571
= 5 534
imp 573 89
all 574
imp 575 89
imp 576 89
imp 532 577
imp 578 89
= 169 267
imp 580 89
all 581
imp 582 89
v n6
* 168 584
s 585
= 7 586
imp 587 89
all 588
imp 589 89
v n7
* 1 586
+ 592 5
= 591 593
imp 594 89
all 595
imp 596 89
imp 597 89
imp 590 598
imp 599 89
= 112 593
imp 601 89
all 602
imp 603 89
imp 604 89
imp 590 605
imp 606 89
imp 600 607
imp 583 608
all 609
all 610
imp 611 89
imp 579 612
imp 613 89
imp 614 89
all 615
imp 616 89
imp 352 617
imp 572 618
imp 565 619
all 620
all 621
all 622
all 623
imp 266 436
all 625
all 626
all 627
all 628
imp 200 451
all 630
all 631
s 127
+ 633 1
s 267
= 634 635
imp 636 89
all 637
imp 638 89
* 633 5
+ 640 112
= 641 267
* 633 1
+ 643 17
= 644 267
imp 645 204
imp 642 646
imp 639 647
all 648
all 649
all 650
all 651
all 652
all 653
= 169 371
imp 655 89
all 656
imp 657 89
+ 376 17
= 659 127
imp 660 89
all 661
imp 662 89
imp 663 89
imp 658 664
imp 665 89
= 377 127
imp 667 89
all 668
imp 669 89
imp 670 89
imp 375 671
imp 672 89
imp 673 104
imp 666 674
all 675
all 676
all 677
all 678
imp 266 398
all 680
all 681
all 682
all 683
= 7 500
imp 685 89
all 686
imp 687 89
+ 533 5
= 267 689
imp 690 89
all 691
imp 692 89
imp 693 89
imp 688 694
imp 695 89
imp 696 104
imp 541 697
all 698
all 699
all 700
all 701
all 702
= 128 5
imp 704 89
all 705
imp 706 89
* 168 127
s 708
= 7 709
imp 710 89
all 711
imp 712 89
* 1 709
+ 714 5
= 112 715
imp 716 89
all 717
imp 718 89
imp 719 89
imp 713 720
imp 721 89
imp 600 722
imp 583 723
all 724
all 725
imp 726 89
all 727
imp 728 89
imp 707 729
imp 359 730
imp 317 731
all 732
all 733
all 734
all 735
+ 371 1
s 640
= 737 738
imp 739 89
all 740
imp 741 89
* 1 738
+ 743 112
= 17 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 742 749
imp 750 89
= 169 584
imp 752 89
all 753
imp 754 89
* 168 591
s 756
= 7 757
imp 758 89
all 759
imp 760 89
v n8
* 1 757
+ 763 5
= 762 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 761 769
imp 770 89
imp 771 266
imp 755 772
all 773
all 774
imp 775 89
imp 751 776
imp 777 89
imp 778 89
all 779
imp 780 89
imp 781 89
all 782
imp 783 89
all 784
all 785
all 786
all 787
* 168 762
s 789
= 7 790
imp 791 89
all 792
imp 793 89
v n9
* 1 790
+ 796 5
= 795 797
imp 798 89
all 799
imp 800 89
imp 801 89
imp 794 802
imp 803 89
imp 804 600
imp 583 805
all 806
all 807
= 169 112
imp 809 89
all 810
imp 811 89
= 267 715
imp 813 89
all 814
imp 815 89
imp 816 89
imp 713 817
imp 818 89
imp 819 600
imp 812 820
imp 808 821
all 822
all 823
all 824
all 825
all 826
all 827
all 828
* 5 591
s 830
+ 831 1
= 832 273
imp 833 89
all 834
imp 835 89
+ 278 830
= 127 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 836 842
imp 843 89
imp 266 844
imp 755 845
all 846
all 847
imp 751 89
imp 848 849
imp 850 89
imp 851 89
imp 247 852
imp 853 89
imp 854 89
all 855
imp 856 89
imp 857 89
all 858
imp 859 89
s 584
= 169 861
imp 862 89
all 863
imp 864 89
imp 865 845
all 866
all 867
* 112 267
s 869
+ 870 1
s 633
* 872 5
s 873
= 871 874
imp 875 89
all 876
imp 877 89
* 1 874
+ 879 869
= 17 880
imp 881 89
all 882
imp 883 89
imp 884 89
imp 878 885
imp 886 89
imp 887 89
imp 868 888
imp 889 89
imp 890 89
imp 247 891
imp 892 89
imp 893 89
all 894
imp 895 89
imp 896 89
all 897
imp 898 89
imp 860 899
all 900
all 901
all 902
imp 860 89
all 904
imp 905 89
all 906
all 907
= 70 5
imp 909 89
all 910
imp 911 89
= 326 5
imp 913 89
all 914
imp 915 89
imp 912 916
imp 330 917
all 918
all 919
all 920
* 5 584
s 922
+ 923 1
= 924 273
imp 925 89
all 926
imp 927 89
+ 278 922
= 127 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 928 934
imp 935 89
imp 266 936
imp 251 937
all 938
all 939
= 737 234
imp 941 89
all 942
imp 943 89
+ 239 112
= 17 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 944 950
imp 951 89
imp 952 89
imp 940 953
imp 954 89
imp 955 89
imp 247 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 961 89
all 962
imp 963 89
= 1 51
imp 964 965
all 966
all 967
= 737 874
imp 969 89
all 970
imp 971 89
+ 879 112
= 17 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 972 978
imp 979 89
imp 980 89
imp 868 981
imp 982 89
imp 983 89
imp 247 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
= 169 591
imp 993 89
all 994
imp 995 89
* 5 762
s 997
+ 998 1
= 999 273
imp 1000 89
all 1001
imp 1002 89
+ 278 997
= 127 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1003 1009
imp 1010 89
imp 266 1011
imp 996 1012
all 1013
all 1014
* 635 5
s 1016
= 737 1017
imp 1018 89
all 1019
imp 1020 89
* 1 1017
+ 1022 112
= 17 1023
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 1021 1028
imp 1029 89
imp 1030 89
imp 1015 1031
imp 1032 89
imp 1033 89
imp 247 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
* 1 112
= 5 1043
imp 1044 89
imp 1042 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 992 1050
all 1051
all 1052
all 1053
= 634 1017
imp 1055 89
all 1056
imp 1057 89
+ 1022 127
= 17 1059
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
imp 1058 1064
imp 1065 89
imp 1066 89
imp 1015 1067
imp 1068 89
imp 1069 89
imp 247 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
imp 1042 104
imp 1078 1079
all 1080
all 1081
all 1082
all 1083
* 5 795
s 1085
+ 1086 1
= 1087 273
imp 1088 89
all 1089
imp 1090 89
+ 278 1085
= 127 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1091 1097
imp 1098 89
imp 266 1099
imp 755 1100
all 1101
all 1102
imp 1103 849
imp 1104 89
imp 1105 89
imp 247 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
+ 762 584
= 169 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 1100
all 1120
all 1121
* 267 112
s 1123
+ 1124 1
+ 584 127
s 1126
* 1127 5
s 1128
= 1125 1129
imp 1130 89
all 1131
imp 1132 89
* 1 1129
+ 1134 1123
= 17 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
imp 1133 1140
imp 1141 89
imp 1142 89
imp 1122 1143
imp 1144 89
imp 1145 89
imp 247 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1114 1154
all 1155
all 1156
imp 860 1157
all 1158
all 1159
all 1160
= 169 762
imp 1162 89
all 1163
imp 1164 89
imp 1165 1100
all 1166
all 1167
* 861 5
s 1169
= 634 1170
imp 1171 89
all 1172
imp 1173 89
* 1 1170
+ 1175 127
= 17 1176
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 1174 1181
imp 1182 89
imp 1183 89
imp 1168 1184
imp 1185 89
imp 1186 89
imp 247 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 996 1100
all 1196
all 1197
imp 1198 1031
imp 1199 89
imp 1200 89
imp 247 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 912
imp 1195 1210
imp 132 1211
all 1212
all 1213
all 1214
all 1215
all 1216
= 17 0
imp 1218 89
* 421 1
= 1220 148
imp 1221 89
all 1222
imp 1223 89
imp 1224 912
imp 1219 1225
all 1226
all 1227
all 1228
= 232 267
imp 1230 89
all 1231
imp 1232 89
v n10
* 5 1234
s 1235
+ 1236 1
= 1237 273
imp 1238 89
all 1239
imp 1240 89
+ 278 1235
= 127 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1241 1247
imp 1248 89
imp 266 1249
imp 996 1250
all 1251
all 1252
imp 1253 1031
imp 1254 89
imp 1255 89
imp 247 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
= 64 112
imp 1264 1265
all 1266
* 267 1
= 1268 5
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
= 169 795
imp 1274 89
all 1275
imp 1276 89
imp 1277 1250
all 1278
all 1279
s 591
* 1281 5
s 1282
= 737 1283
imp 1284 89
all 1285
imp 1286 89
* 1 1283
+ 1288 112
= 17 1289
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
imp 1287 1294
imp 1295 89
imp 1296 89
imp 1280 1297
imp 1298 89
imp 1299 89
imp 247 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 1308 569
all 1309
= 128 17
imp 1311 89
all 1312
imp 1313 89
imp 1310 1314
imp 1314 1310
imp 1316 89
imp 1315 1317
imp 1318 89
imp 1273 1319
imp 1267 1320
imp 1219 1321
imp 1233 1322
all 1323
all 1324
all 1325
all 1326
all 1327
+ 267 1
= 1329 51
imp 1330 89
all 1331
imp 1332 89
imp 1333 1218
= 112 0
imp 1335 1218
imp 1165 1250
all 1337
all 1338
= 737 1170
imp 1340 89
all 1341
imp 1342 89
+ 1175 112
= 17 1344
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 1343 1349
imp 1350 89
imp 1351 89
imp 1339 1352
imp 1353 89
imp 1354 89
imp 247 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
* 1 17
= 1364 127
imp 1365 89
imp 1363 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1335 89
= 1268 17
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1372 1377
imp 1233 1378
imp 1379 89
imp 1371 1380
imp 1381 89
imp 1382 89
imp 1336 1383
imp 1384 89
imp 1385 89
imp 1334 1386
imp 1387 89
imp 1209 1265
imp 1388 1389
all 1390
all 1391
all 1392
all 1393
all 1394
= 128 51
imp 1396 89
all 1397
imp 1398 89
= 5 0
imp 1399 1400
imp 1218 1400
imp 1265 89
imp 1209 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
= 232 127
imp 1409 89
all 1410
imp 1411 89
* 127 1
= 1413 5
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
imp 1219 1418
imp 1412 1419
imp 1420 89
imp 1408 1421
imp 1422 89
imp 1423 89
imp 1402 1424
imp 1425 89
imp 1426 89
imp 1401 1427
imp 1428 89
all 1389
imp 1429 1430
all 1431
all 1432
all 1433
all 1434
imp 1429 1420
all 1436
all 1437
all 1438
all 1439
= 634 112
imp 1441 89
all 1442
imp 1443 89
s 146
+ 1445 1
= 1446 148
imp 1447 89
all 1448
imp 1449 89
imp 108 1450
imp 313 1451
imp 1444 1452
all 1453
all 1454
all 1455
all 1456
imp 1429 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
all 1463
all 1464
= 232 112
imp 1466 89
all 1467
imp 1468 89
imp 1042 356
all 1470
imp 1333 1400
imp 1264 1403
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
imp 1219 1273
imp 1233 1478
imp 1479 89
imp 1477 1480
imp 1481 89
imp 1482 89
imp 1402 1483
imp 1484 89
imp 1485 89
imp 1472 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
imp 1491 121
all 1492
imp 1471 1493
imp 1493 1471
imp 1495 89
imp 1494 1496
imp 1497 89
imp 192 1498
imp 1469 1499
all 1500
all 1501
all 1502
= 232 17
imp 1504 89
all 1505
imp 1506 89
imp 965 89
= 1 17
imp 1508 1509
imp 488 1510
all 1511
imp 1512 89
imp 1507 1513
imp 1514 89
= 113 51
imp 1516 89
all 1517
imp 1518 89
imp 1519 1400
imp 1335 1400
= 64 127
imp 1522 89
imp 1042 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 916 89
imp 1372 1529
imp 1469 1530
imp 1531 89
imp 1528 1532
imp 1533 89
imp 1534 89
imp 1521 1535
imp 1536 89
imp 1537 89
imp 1520 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
imp 1515 1543
imp 1515 89
imp 1545 191
imp 1546 89
imp 1544 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
all 1552
all 1553
imp 1209 569
all 1555
imp 1429 1556
all 1557
all 1558
all 1559
all 1560
= 0 0
imp 1562 1400
= 64 0
imp 1564 89
imp 1042 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 1562 89
imp 1571 1529
imp 1469 1572
imp 1573 89
imp 1570 1574
imp 1575 89
imp 1576 89
imp 1563 1577
imp 1578 89
imp 1579 89
imp 1520 1580
imp 1581 89
imp 1582 1400
all 1583
all 1584
all 1585
imp 1429 1401
all 1587
all 1588
all 1589
all 1590
+ 584 1
= 1592 51
imp 1593 89
all 1594
imp 1595 89
imp 1596 1335
= 127 0
imp 1598 1335
v n11
* 5 1600
s 1601
+ 1602 1
= 1603 273
imp 1604 89
all 1605
imp 1606 89
+ 278 1601
= 127 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 1607 1613
imp 1614 89
imp 266 1615
imp 1277 1616
all 1617
all 1618
imp 1619 1297
imp 1620 89
imp 1621 89
imp 247 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
= 1043 267
imp 1631 89
imp 1630 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
= 232 584
imp 1638 89
all 1639
imp 1640 89
imp 1598 89
* 584 1
= 1643 112
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
imp 1642 1648
imp 1641 1649
imp 1650 89
imp 1637 1651
imp 1652 89
imp 1653 89
imp 1599 1654
imp 1655 89
imp 1656 89
imp 1597 1657
imp 1658 89
imp 1596 1400
imp 1598 1400
imp 996 1616
all 1662
all 1663
imp 1664 1031
imp 1665 89
imp 1666 89
imp 247 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
= 64 267
imp 1676 89
imp 1675 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
= 1643 5
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
imp 1642 1687
imp 1641 1688
imp 1689 89
imp 1682 1690
imp 1691 89
imp 1692 89
imp 1661 1693
imp 1694 89
imp 1695 89
imp 1660 1696
imp 1697 89
= 112 5
imp 1698 1699
imp 1659 1700
all 1701
all 1702
all 1703
all 1704
all 1705
all 1706
imp 1363 1523
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1372 1273
imp 1233 1713
imp 1714 89
imp 1712 1715
imp 1716 89
imp 1717 89
imp 1336 1718
imp 1719 89
imp 1720 89
imp 1334 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1264 1523
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1731 1715
imp 1732 89
imp 1733 89
imp 1521 1734
imp 1735 89
imp 1736 89
imp 1472 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 1742 104
imp 1726 1743
all 1744
all 1745
all 1746
all 1747
= 1 127
imp 1508 1749
imp 440 1750
all 1751
imp 1752 89
imp 1412 1753
imp 1754 89
imp 1755 1491
imp 1755 89
imp 1757 191
imp 1758 89
imp 1756 1759
imp 1760 89
imp 1761 121
all 1762
imp 1763 1471
imp 1471 1763
hyp
imp 1675 1523
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1372 1687
imp 1641 1772
imp 1773 89
imp 1771 1774
imp 1775 89
imp 1776 89
imp 1521 1777
imp 1778 89
imp 1779 89
imp 1660 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
imp 1785 707
spec 1786 1 1766
mp 1756 1766 1766
intro 1788
intro 1789
mp 1760 1766 1790
intro 1791
dne 1792
mp 1755 1793 1766
mp 1491 1787 1794
intro 1795
gen 1796
intro 1797
imp 1168 1352
imp 1799 89
imp 1800 89
imp 247 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 356
all 1810
imp 1675 1403
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1219 1687
imp 1641 1817
imp 1818 89
imp 1816 1819
imp 1820 89
imp 1821 89
imp 1402 1822
imp 1823 89
imp 1824 89
imp 1660 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 707
all 1831
imp 1811 1832
imp 1832 1811
imp 1834 89
imp 1833 1835
imp 1836 89
imp 192 1837
imp 1412 1838
imp 1264 356
all 1840
+ 591 1
= 1842 51
imp 1843 89
all 1844
imp 1845 89
imp 1846 1400
v n12
* 5 1848
s 1849
+ 1850 1
= 1851 273
imp 1852 89
all 1853
imp 1854 89
+ 278 1849
= 127 1856
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
imp 1855 1861
imp 1862 89
imp 266 1863
imp 996 1864
all 1865
all 1866
imp 1867 1031
imp 1868 89
imp 1869 89
imp 247 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1878 1403
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
= 232 591
imp 1884 89
all 1885
imp 1886 89
* 591 1
= 1888 5
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
imp 1219 1893
imp 1887 1894
imp 1895 89
imp 1883 1896
imp 1897 89
imp 1898 89
imp 1402 1899
imp 1900 89
imp 1901 89
imp 1847 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1907 121
all 1908
imp 1841 1909
imp 1909 1841
imp 1911 89
imp 1910 1912
imp 1913 89
imp 192 1914
imp 1233 1915
all 1916
spec 1502 17 1766
spec 1917 5 1918
spec 1839 1 1919
= 1 112
imp 1508 1921
imp 569 1922
all 1923
imp 1924 89
imp 1469 1925
mp 1469 1766 1766
intro 1927
intro 1928
mp 1926 1766 1929
intro 1930
dne 1931
mp 1469 1920 1932
mp 192 1933 1766
mp 1494 1766 1766
intro 1935
intro 1936
mp 1497 1934 1937
intro 1938
dne 1939
mp 1471 1940 1766
mp 1493 1798 1941
intro 1942
mp 1765 1766 1943
mp 1495 1766 1766
intro 1945
intro 1946
mp 1497 1934 1947
intro 1948
dne 1949
= 59 584
imp 1951 89
all 1952
imp 1953 89
= 1 267
imp 1508 1955
imp 1954 1956
all 1957
imp 1958 89
imp 1233 1959
imp 1960 89
imp 1961 1785
imp 1961 89
imp 1963 191
imp 1964 89
imp 1962 1965
imp 1966 89
imp 1967 89
all 1968
imp 1042 1677
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 1642 1529
imp 1469 1975
imp 1976 89
imp 1974 1977
imp 1978 89
imp 1979 89
imp 1661 1980
imp 1981 89
imp 1982 89
imp 1520 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
imp 1515 1988
imp 1989 1547
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
spec 1553 5 1766
spec 1994 112 1995
= 1329 5
imp 1997 89
all 1998
imp 1999 89
imp 1596 1218
imp 1165 1616
all 2002
all 2003
imp 2004 1352
imp 2005 89
imp 2006 89
imp 247 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 2015 1523
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 2020 1774
imp 2021 89
imp 2022 89
imp 1336 2023
imp 2024 89
imp 2025 89
imp 2001 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 1846 1218
imp 1598 1218
imp 1165 1864
all 2034
all 2035
imp 2036 1352
imp 2037 89
imp 2038 89
imp 247 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 2047 1677
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
imp 1642 1893
imp 1887 2053
imp 2054 89
imp 2052 2055
imp 2056 89
imp 2057 89
imp 2033 2058
imp 2059 89
imp 2060 89
imp 2032 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 1878 1677
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
imp 2071 2055
imp 2072 89
imp 2073 89
imp 1661 2074
imp 2075 89
imp 2076 89
imp 1847 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 2082 104
imp 2066 2083
+ 762 1
= 2085 51
imp 2086 89
all 2087
imp 2088 89
imp 2089 1218
= 267 0
imp 2091 1218
v n13
* 5 2093
s 2094
+ 2095 1
= 2096 273
imp 2097 89
all 2098
imp 2099 89
+ 278 2094
= 127 2101
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
imp 2100 2106
imp 2107 89
imp 266 2108
imp 1165 2109
all 2110
all 2111
imp 2112 1352
imp 2113 89
imp 2114 89
imp 247 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
= 64 584
imp 2124 89
imp 2123 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
= 232 762
imp 2131 89
all 2132
imp 2133 89
imp 2091 89
* 762 1
= 2136 5
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
imp 2135 2141
imp 2134 2142
imp 2143 89
imp 2130 2144
imp 2145 89
imp 2146 89
imp 2092 2147
imp 2148 89
imp 2149 89
imp 2090 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 2089 1400
imp 2091 1400
imp 996 2109
all 2158
all 2159
imp 2160 1031
imp 2161 89
imp 2162 89
imp 247 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 2125
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2176 2144
imp 2177 89
imp 2178 89
imp 2157 2179
imp 2180 89
imp 2181 89
imp 2156 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 2187 104
imp 2155 2188
all 2189
+ 795 1
= 2191 51
imp 2192 89
all 2193
imp 2194 89
imp 2195 1218
v n14
* 5 2197
s 2198
+ 2199 1
= 2200 273
imp 2201 89
all 2202
imp 2203 89
+ 278 2198
= 127 2205
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
imp 2204 2210
imp 2211 89
imp 266 2212
imp 1165 2213
all 2214
all 2215
imp 2216 1352
imp 2217 89
imp 2218 89
imp 247 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
imp 2227 1523
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
= 232 795
imp 2233 89
all 2234
imp 2235 89
* 795 1
= 2237 5
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
imp 1372 2242
imp 2236 2243
imp 2244 89
imp 2232 2245
imp 2246 89
imp 2247 89
imp 1336 2248
imp 2249 89
imp 2250 89
imp 2196 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 2195 1400
imp 996 2213
all 2258
all 2259
imp 2260 1031
imp 2261 89
imp 2262 89
imp 247 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2271 1523
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 2245
imp 2277 89
imp 2278 89
imp 1521 2279
imp 2280 89
imp 2281 89
imp 2257 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 2287 104
imp 2256 2288
all 2289
all 2290
spec 1747 127 1766
spec 2291 17 2292
spec 2190 1 2293
spec 2084 5 2294
mp 1962 1766 1766
intro 2296
intro 2297
mp 1966 1766 2298
intro 2299
dne 2300
mp 1961 2301 1766
mp 1785 2295 2302
mp 2031 2303 1766
= 59 591
imp 2305 89
all 2306
imp 2307 89
= 1 584
imp 1508 2309
imp 2308 2310
all 2311
imp 2312 89
imp 1641 2313
imp 2314 89
imp 2315 2082
imp 2315 89
imp 2317 191
imp 2318 89
imp 2316 2319
imp 2320 89
imp 2321 2000
spec 2322 1 1766
mp 1967 2323 1766
subst 2000 1 5 2304 2324
mp 1314 1766 2325
intro 2326
gen 2327
mp 1969 1996 2328
intro 2329
dne 2330
intro 2331
gen 2332
mp 1493 1950 2333
intro 2334
mp 1764 1944 2335
intro 2336
intro 2337
intro 2338
gen 2339
gen 2340
gen 2341
intro 2342
imp 2015 1677
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2348 1690
imp 2349 89
imp 2350 89
imp 2033 2351
imp 2352 89
imp 2353 89
imp 2001 2354
imp 2355 89
imp 2356 89
all 2357
= 112 17
= 1364 267
imp 2360 89
imp 1630 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
= 1643 17
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
imp 1642 2371
imp 1641 2372
imp 2373 89
imp 2366 2374
imp 2375 89
imp 2376 89
imp 1599 2377
imp 2378 89
imp 2379 89
imp 1597 2380
imp 2381 89
imp 1846 1598
imp 2091 1598
= 169 1234
imp 2385 89
all 2386
imp 2387 89
imp 2388 1864
all 2389
all 2390
s 762
* 2392 5
s 2393
= 737 2394
imp 2395 89
all 2396
imp 2397 89
* 1 2394
+ 2399 112
= 17 2400
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
imp 2398 2405
imp 2406 89
imp 2407 89
imp 2391 2408
imp 2409 89
imp 2410 89
imp 247 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
= 1043 584
imp 2420 89
imp 2419 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
= 1888 112
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
imp 2135 2431
imp 1887 2432
imp 2433 89
imp 2426 2434
imp 2435 89
imp 2436 89
imp 2384 2437
imp 2438 89
imp 2439 89
imp 2383 2440
imp 2441 89
imp 1846 1335
imp 2091 1335
imp 1277 1864
all 2445
all 2446
imp 2447 1297
imp 2448 89
imp 2449 89
imp 247 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2458 2125
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2135 1893
imp 1887 2464
imp 2465 89
imp 2463 2466
imp 2467 89
imp 2468 89
imp 2444 2469
imp 2470 89
imp 2471 89
imp 2443 2472
imp 2473 89
= 127 112
imp 2474 2475
imp 2442 2476
imp 2089 2091
= 584 0
imp 2479 2091
= 169 1600
imp 2481 89
all 2482
imp 2483 89
imp 2484 2109
all 2485
all 2486
s 795
* 2488 5
s 2489
= 737 2490
imp 2491 89
all 2492
imp 2493 89
* 1 2490
+ 2495 112
= 17 2496
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
imp 2494 2501
imp 2502 89
imp 2503 89
imp 2487 2504
imp 2505 89
imp 2506 89
imp 247 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
* 1 127
= 2516 591
imp 2517 89
imp 2515 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2479 89
= 2136 127
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
imp 2524 2529
imp 2134 2530
imp 2531 89
imp 2523 2532
imp 2533 89
imp 2534 89
imp 2480 2535
imp 2536 89
imp 2537 89
imp 2478 2538
imp 2539 89
imp 2479 1400
= 64 591
imp 2542 89
imp 2171 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2524 2141
imp 2134 2549
imp 2550 89
imp 2548 2551
imp 2552 89
imp 2553 89
imp 2541 2554
imp 2555 89
imp 2556 89
imp 2156 2557
imp 2558 89
= 267 5
imp 2559 2560
imp 2540 2561
all 2562
imp 2195 2479
= 591 0
imp 2565 2479
= 169 1848
imp 2567 89
all 2568
imp 2569 89
imp 2570 2213
all 2571
all 2572
s 1234
* 2574 5
s 2575
= 737 2576
imp 2577 89
all 2578
imp 2579 89
* 1 2576
+ 2581 112
= 17 2582
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
imp 2580 2587
imp 2588 89
imp 2589 89
imp 2573 2590
imp 2591 89
imp 2592 89
imp 247 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
= 1043 762
imp 2602 89
imp 2601 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 2565 89
= 2237 112
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
imp 2609 2614
imp 2236 2615
imp 2616 89
imp 2608 2617
imp 2618 89
imp 2619 89
imp 2566 2620
imp 2621 89
imp 2622 89
imp 2564 2623
imp 2624 89
imp 2565 1400
= 64 762
imp 2627 89
imp 2271 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2609 2242
imp 2236 2634
imp 2635 89
imp 2633 2636
imp 2637 89
imp 2638 89
imp 2626 2639
imp 2640 89
imp 2641 89
imp 2257 2642
imp 2643 89
= 584 5
imp 2644 2645
imp 2625 2646
all 2647
all 2648
+ 1234 1
= 2650 51
imp 2651 89
all 2652
imp 2653 89
imp 2654 1335
= 762 0
imp 2656 1335
v n15
* 5 2658
s 2659
+ 2660 1
= 2661 273
imp 2662 89
all 2663
imp 2664 89
+ 278 2659
= 127 2666
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
imp 2665 2671
imp 2672 89
imp 266 2673
imp 1277 2674
all 2675
all 2676
imp 2677 1297
imp 2678 89
imp 2679 89
imp 247 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
= 1043 795
imp 2689 89
imp 2688 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
= 232 1234
imp 2696 89
all 2697
imp 2698 89
imp 2656 89
* 1234 1
= 2701 112
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
imp 2700 2706
imp 2699 2707
imp 2708 89
imp 2695 2709
imp 2710 89
imp 2711 89
imp 2657 2712
imp 2713 89
imp 2714 89
imp 2655 2715
imp 2716 89
imp 2654 1400
imp 2656 1400
imp 996 2674
all 2720
all 2721
imp 2722 1031
imp 2723 89
imp 2724 89
imp 247 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
= 64 795
imp 2734 89
imp 2733 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
= 2701 5
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
imp 2700 2745
imp 2699 2746
imp 2747 89
imp 2740 2748
imp 2749 89
imp 2750 89
imp 2719 2751
imp 2752 89
imp 2753 89
imp 2718 2754
imp 2755 89
imp 2756 1699
imp 2717 2757
all 2758
all 2759
all 2760
+ 1600 1
= 2762 51
imp 2763 89
all 2764
imp 2765 89
imp 2766 1335
v n16
* 5 2768
s 2769
+ 2770 1
= 2771 273
imp 2772 89
all 2773
imp 2774 89
+ 278 2769
= 127 2776
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
imp 2775 2781
imp 2782 89
imp 266 2783
imp 1277 2784
all 2785
all 2786
imp 2787 1297
imp 2788 89
imp 2789 89
imp 247 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 1632
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
= 232 1600
imp 2804 89
all 2805
imp 2806 89
* 1600 1
= 2808 112
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
imp 1642 2813
imp 2807 2814
imp 2815 89
imp 2803 2816
imp 2817 89
imp 2818 89
imp 1599 2819
imp 2820 89
imp 2821 89
imp 2767 2822
imp 2823 89
imp 2766 1400
imp 996 2784
all 2826
all 2827
imp 2828 1031
imp 2829 89
imp 2830 89
imp 247 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2839 1677
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
= 2808 5
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
imp 1642 2849
imp 2807 2850
imp 2851 89
imp 2844 2852
imp 2853 89
imp 2854 89
imp 1661 2855
imp 2856 89
imp 2857 89
imp 2825 2858
imp 2859 89
imp 2860 1699
imp 2824 2861
all 2862
all 2863
all 2864
all 2865
spec 1706 267 1766
spec 2866 127 2867
spec 2761 112 2868
spec 2649 5 2869
spec 2563 17 2870
spec 2477 1 2871
mp 2382 2872 1766
mp 2356 2873 1766
mp 2359 1766 2874
intro 2875
gen 2876
mp 2358 1766 2877
intro 2878
dne 2879
mp 37 1766 2880
intro 2881
gen 2882
mp 1725 1766 2883
intro 2884
dne 2885
intro 2886
intro 2887
gen 2888
gen 2889
gen 2890
gen 2891
mp 1748 2343 2892
intro 2893
imp 1596 89
= 25 127
imp 2896 89
all 2897
imp 2898 89
= 8 267
imp 2900 89
all 2901
imp 2902 89
= 127 1
imp 2903 2904
imp 2000 2905
spec 214 112 1766
spec 2906 5 2907
imp 1630 1954
all 2909
imp 2910 1314
imp 1314 2910
imp 2912 89
imp 2911 2913
imp 1675 1676
all 2915
imp 2047 2124
all 2917
imp 2419 2308
all 2919
= 1329 112
imp 2921 89
all 2922
imp 2923 89
imp 2920 2924
imp 2924 2920
imp 2926 89
imp 2925 2927
imp 2928 89
imp 1893 2929
imp 2918 2930
imp 2135 2931
imp 1887 2932
imp 2171 2542
all 2934
= 59 762
imp 2936 89
all 2937
imp 2938 89
imp 2515 2939
all 2940
= 1592 17
imp 2942 89
all 2943
imp 2944 89
imp 2941 2945
imp 2945 2941
imp 2947 89
imp 2946 2948
imp 2949 89
imp 2141 2950
imp 2935 2951
imp 2524 2952
imp 2134 2953
all 2954
imp 2271 1265
all 2956
imp 2601 569
all 2958
= 1842 17
imp 2960 89
all 2961
imp 2962 89
imp 2959 2963
imp 2963 2959
imp 2965 89
imp 2964 2966
imp 2967 89
imp 2242 2968
imp 2957 2969
imp 1219 2970
imp 2236 2971
all 2972
all 2973
imp 2733 1265
all 2975
imp 2688 569
all 2977
imp 2978 1314
imp 1314 2978
imp 2980 89
imp 2979 2981
imp 2982 89
imp 2745 2983
imp 2976 2984
imp 1219 2985
imp 2699 2986
all 2987
all 2988
all 2989
spec 1327 267 1766
spec 2990 112 2991
spec 2974 127 2992
spec 2955 5 2993
spec 2933 1 2994
= 1842 5
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
= 7 591
imp 3001 89
all 3002
imp 3003 89
imp 3000 3004
spec 631 267 1766
spec 3005 51 3006
mp 2895 3007 1766
mp 1641 2995 3008
mp 1642 3009 1766
imp 2047 2125
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
imp 3015 2466
imp 3016 89
imp 3017 89
imp 2092 3018
imp 3019 89
imp 3020 89
imp 2032 3021
imp 3022 89
imp 3023 2918
imp 2559 2935
all 3025
imp 2271 1403
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 1219 2242
imp 2236 3032
imp 3033 89
imp 3031 3034
imp 3035 89
imp 3036 89
imp 1402 3037
imp 3038 89
imp 3039 89
imp 2257 3040
imp 3041 89
imp 3042 2957
all 3043
all 3044
spec 1434 267 1766
spec 3045 127 3046
spec 3026 5 3047
spec 3024 1 3048
mp 1698 3049 1766
mp 2916 3010 3050
imp 3023 2465
imp 2559 2550
all 3053
imp 3042 3033
all 3055
all 3056
spec 1439 267 1766
spec 3057 127 3058
spec 3054 5 3059
spec 3052 1 3060
mp 1698 3061 1766
mp 1641 3062 3008
mp 1642 3063 1766
mp 1687 3051 3064
mp 2911 1766 1766
intro 3066
intro 3067
mp 2914 3065 3068
intro 3069
dne 3070
imp 2419 2125
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 2466
imp 3077 89
imp 3078 89
imp 2384 3079
imp 3080 89
imp 3081 89
imp 2383 3082
imp 3083 89
imp 3084 2920
imp 2171 2939
all 3086
imp 2559 3087
all 3088
imp 2271 569
all 3090
imp 3042 3091
all 3092
all 3093
spec 1560 267 1766
spec 3094 127 3095
spec 3089 112 3096
spec 3085 17 3097
mp 1659 3098 1766
mp 2910 3071 3099
mp 1314 2908 3100
imp 1675 1954
all 3102
imp 3103 2899
imp 2899 3103
imp 3105 89
imp 3104 3106
imp 1630 1631
all 3108
imp 2419 2124
all 3110
imp 2047 2308
all 3112
= 113 267
imp 3114 89
all 3115
imp 3116 89
imp 3113 3117
imp 3117 3113
imp 3119 89
imp 3118 3120
imp 3121 89
imp 1893 3122
imp 3111 3123
imp 2135 3124
imp 1887 3125
imp 1277 2109
all 3127
all 3128
imp 3129 1297
imp 3130 89
imp 3131 89
imp 247 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 2939
all 3141
imp 3142 1314
imp 1314 3142
imp 3144 89
imp 3143 3145
imp 3146 89
imp 2141 3147
imp 2935 3148
imp 2524 3149
imp 2134 3150
all 3151
imp 2388 2213
all 3153
all 3154
imp 3155 2408
imp 3156 89
imp 3157 89
imp 247 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3166 569
all 3167
= 1329 17
imp 3169 89
all 3170
imp 3171 89
imp 3168 3172
imp 3172 3168
imp 3174 89
imp 3173 3175
imp 3176 89
imp 2242 3177
imp 2957 3178
imp 1219 3179
imp 2236 3180
all 3181
all 3182
spec 2990 5 2991
spec 3183 127 3184
spec 3152 112 3185
spec 3126 17 3186
mp 1641 3187 3008
mp 1642 3188 1766
imp 3084 3111
spec 3026 112 3047
spec 3190 17 3191
mp 1659 3192 1766
mp 3109 3189 3193
imp 3084 2465
spec 3054 112 3059
spec 3195 17 3196
mp 1659 3197 1766
mp 1641 3198 3008
mp 1642 3199 1766
mp 1648 3194 3200
mp 3104 1766 1766
intro 3202
intro 3203
mp 3107 3201 3204
intro 3205
dne 3206
imp 3023 3113
spec 3089 5 3096
spec 3208 1 3209
mp 1698 3210 1766
mp 3103 3207 3211
mp 2899 3101 3212
mp 1699 1766 3213
intro 3214
imp 1675 1565
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 1571 1687
imp 1641 3221
imp 3222 89
imp 3220 3223
imp 3224 89
imp 3225 89
imp 1563 3226
imp 3227 89
imp 3228 89
imp 1660 3229
imp 3230 89
imp 1562 1218
imp 2047 1565
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
imp 1571 1893
imp 1887 3238
imp 3239 89
imp 3237 3240
imp 3241 89
imp 3242 89
imp 3232 3243
imp 3244 89
imp 3245 89
imp 2032 3246
imp 3247 89
imp 3248 1218
imp 2171 1565
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 1571 2141
imp 2134 3255
imp 3256 89
imp 3254 3257
imp 3258 89
imp 3259 89
imp 1563 3260
imp 3261 89
imp 3262 89
imp 2156 3263
imp 3264 89
imp 3265 1400
all 3266
spec 1585 267 1766
spec 3267 5 3268
spec 3249 1 3269
imp 191 1218
= 1364 5
imp 3272 89
imp 2047 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
= 1888 17
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
imp 192 3283
imp 1887 3284
imp 3285 89
imp 3278 3286
imp 3287 89
imp 3288 89
imp 3271 3289
imp 3290 89
imp 3291 89
imp 2032 3292
imp 3293 89
subst 3294 127 0 1766 1766
mp 3231 3270 3295
refl 5
law 3297
subst 1509 5 0 3296 3298
imp 1562 1335
= 1043 0
imp 3301 89
imp 1630 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 1571 1648
imp 1641 3308
imp 3309 89
imp 3307 3310
imp 3311 89
imp 3312 89
imp 3300 3313
imp 3314 89
imp 3315 89
imp 1597 3316
imp 3317 89
imp 1562 1598
imp 2419 1565
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 3240
imp 3325 89
imp 3326 89
imp 3319 3327
imp 3328 89
imp 3329 89
imp 2383 3330
imp 3331 89
imp 3332 1598
spec 3267 112 3268
spec 3333 17 3334
imp 191 1598
= 2516 5
imp 3337 89
imp 2419 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
= 1888 127
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
imp 192 3348
imp 1887 3349
imp 3350 89
imp 3343 3351
imp 3352 89
imp 3353 89
imp 3336 3354
imp 3355 89
imp 3356 89
imp 2383 3357
imp 3358 89
subst 3359 127 0 1766 1766
mp 3318 3335 3360
subst 2904 0 5 3299 3361
mp 1699 1766 3362
intro 3363
mp 1642 3215 3364
intro 3365
dne 3366
mp 1699 1766 3367
intro 3368
imp 3023 2032
imp 2559 2156
all 3371
imp 3042 2257
all 3373
all 3374
spec 1590 267 1766
spec 3375 127 3376
spec 3372 5 3377
spec 3370 1 3378
mp 1698 3379 1766
mp 1596 3380 1766
subst 1509 5 0 3381 3298
imp 3084 2383
spec 3372 112 3377
spec 3383 17 3384
mp 1659 3385 1766
mp 1596 3386 1766
subst 2904 0 5 3382 3387
mp 1699 1766 3388
intro 3389
mp 2895 3369 3390
intro 3391
dne 3392
intro 3393
intro 3394
gen 3395
gen 3396
gen 3397
gen 3398
gen 3399
gen 3400
mp 1707 2894 3401
intro 3402
mp 1399 1766 1766
intro 3404
mp 1420 1766 1766
intro 3406
intro 3407
mp 1422 1766 3408
intro 3409
dne 3410
mp 1420 3405 3411
intro 3412
mp 1408 1766 1766
intro 3414
intro 3415
mp 1422 1766 3416
intro 3417
dne 3418
mp 1408 3413 3419
intro 3420
mp 1423 1766 1766
intro 3422
intro 3423
mp 1425 1766 3424
intro 3425
dne 3426
mp 1423 3421 3427
intro 3428
mp 1402 1766 1766
intro 3430
intro 3431
mp 1425 1766 3432
intro 3433
dne 3434
mp 1402 3429 3435
intro 3436
mp 1426 1766 1766
intro 3438
intro 3439
mp 1428 1766 3440
intro 3441
dne 3442
mp 1426 3437 3443
intro 3444
mp 1401 1766 1766
intro 3446
intro 3447
mp 1428 1766 3448
intro 3449
dne 3450
mp 1401 3445 3451
intro 3452
mp 1429 3453 1766
intro 3454
intro 3455
gen 3456
gen 3457
gen 3458
gen 3459
mp 1591 3403 3460
intro 3461
refl 0
law 3463
mp 1562 1766 3464
intro 3465
mp 1573 1766 1766
intro 3467
intro 3468
mp 1575 1766 3469
intro 3470
dne 3471
mp 1573 3466 3472
intro 3473
mp 1570 1766 1766
intro 3475
intro 3476
mp 1575 1766 3477
intro 3478
dne 3479
mp 1570 3474 3480
intro 3481
mp 1576 1766 1766
intro 3483
intro 3484
mp 1578 1766 3485
intro 3486
dne 3487
mp 1576 3482 3488
intro 3489
mp 1563 1766 1766
intro 3491
intro 3492
mp 1578 1766 3493
intro 3494
dne 3495
mp 1563 3490 3496
intro 3497
mp 1579 1766 1766
intro 3499
intro 3500
mp 1581 1766 3501
intro 3502
dne 3503
mp 1579 3498 3504
intro 3505
mp 1520 1766 1766
intro 3507
intro 3508
mp 1581 1766 3509
intro 3510
dne 3511
mp 1520 3506 3512
intro 3513
mp 1582 3514 1766
intro 3515
gen 3516
gen 3517
gen 3518
mp 1586 3462 3519
intro 3520
spec 567 5 1766
imp 1363 1365
imp 1659 3523
= 1364 584
imp 3525 89
imp 2419 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 2135 3283
imp 1887 3532
imp 3533 89
imp 3531 3534
imp 3535 89
imp 3536 89
imp 2384 3537
imp 3538 89
imp 3539 89
imp 2383 3540
imp 3541 89
imp 1630 1676
imp 3542 3543
all 3544
imp 2479 1218
= 1364 591
imp 3547 89
imp 2123 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
= 2136 17
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
imp 2524 3558
imp 2134 3559
imp 3560 89
imp 3553 3561
imp 3562 89
imp 3563 89
imp 3546 3564
imp 3565 89
imp 3566 89
imp 2090 3567
imp 3568 89
imp 1878 2124
imp 3569 3570
all 3571
all 3572
imp 2227 1366
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
= 2237 17
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
imp 1372 3583
imp 2236 3584
imp 3585 89
imp 3578 3586
imp 3587 89
imp 3588 89
imp 1336 3589
imp 3590 89
imp 3591 89
imp 2196 3592
imp 3593 89
imp 2171 1265
imp 3594 3595
all 3596
all 3597
all 3598
spec 1394 127 1766
spec 3599 112 3600
spec 3573 17 3601
spec 3545 5 3602
spec 3524 1 3603
mp 1388 3604 1766
mp 1209 3605 1766
mp 1265 3522 3606
intro 3607
intro 3608
gen 3609
intro 3610
gen 3611
gen 3612
gen 3613
gen 3614
mp 1561 3521 3615
intro 3616
= 232 5
imp 3618 89
all 3619
imp 3620 89
= 1 5
imp 1508 3622
imp 356 3623
all 3624
imp 3625 89
imp 3621 3626
imp 3627 89
imp 3628 89
= 25 51
imp 3630 89
all 3631
imp 3632 89
imp 3633 1562
imp 1218 1562
imp 251 845
all 3636
all 3637
imp 3638 953
imp 3639 89
imp 3640 89
imp 247 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3649 1403
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 912 89
imp 1219 3655
imp 1507 3656
imp 3657 89
imp 3654 3658
imp 3659 89
imp 3660 89
imp 3635 3661
imp 3662 89
imp 3663 89
imp 3634 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3628 3669
imp 3629 1562
imp 3671 89
imp 3670 3672
imp 3673 89
spec 1550 0 1766
mp 3628 1766 1766
intro 3676
dne 3677
intro 3678
mp 3670 1766 3679
intro 3464
mp 3671 3680 3681
intro 3682
mp 3674 3675 3683
intro 3684
mp 1552 1766 3685
intro 3686
imp 1543 89
all 3688
spec 1464 1 1766
spec 1463 5 3690
imp 1926 89
imp 1209 1677
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 1642 1418
imp 1412 3698
imp 3699 89
imp 3697 3700
imp 3701 89
imp 3702 89
imp 1661 3703
imp 3704 89
imp 3705 89
imp 1401 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3692 3711
imp 3692 89
imp 3713 191
imp 3714 89
imp 3712 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
spec 3718 1 1766
intro 1766
mp 1544 1766 3722
mp 1515 1766 1766
intro 3724
dne 3725
intro 3726
mp 1546 3723 3727
intro 3728
mp 1549 3721 3729
intro 3730
mp 3720 1766 3731
intro 3732
gen 3733
mp 3689 3691 3734
intro 3735
dne 3736
mp 1552 1766 3737
intro 3738
mp 3629 3687 3739
intro 3740
dne 3741
gen 3742
gen 3743
mp 1554 3617 3744
intro 3745
imp 1491 89
all 3747
imp 3748 89
spec 1464 5 1766
spec 3749 1 3750
imp 1742 89
all 3752
imp 3753 89
imp 1698 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
spec 3758 5 1766
spec 1724 1 1766
mp 1429 3762 1766
intro 3763
mp 1726 3761 3764
intro 3765
mp 3760 1766 3766
intro 3767
gen 3768
mp 1459 1766 3769
intro 3770
dne 3771
mp 3754 1766 3772
intro 3773
gen 3774
mp 1462 3751 3775
intro 3776
dne 3777
gen 3778
gen 3779
mp 1465 3746 3780
intro 3781
imp 2015 1522
all 3783
imp 2388 1616
all 3785
all 3786
imp 3787 2408
imp 3788 89
imp 3789 89
imp 247 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 3798 440
all 3799
imp 3800 2924
imp 2924 3800
imp 3802 89
imp 3801 3803
imp 3804 89
imp 1687 3805
imp 3784 3806
imp 1372 3807
imp 1641 3808
imp 1878 1676
all 3810
imp 2484 1864
all 3812
all 3813
imp 3814 2504
imp 3815 89
imp 3816 89
imp 247 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 1954
all 3826
imp 3827 2945
imp 2945 3827
imp 3829 89
imp 3828 3830
imp 3831 89
imp 1893 3832
imp 3811 3833
imp 1642 3834
imp 1887 3835
all 3836
all 3595
imp 2570 2109
all 3839
all 3840
imp 3841 2590
imp 3842 89
imp 3843 89
imp 247 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3852 569
all 3853
imp 3854 2963
imp 2963 3854
imp 3856 89
imp 3855 3857
imp 3858 89
imp 2141 3859
imp 3838 3860
imp 1219 3861
imp 2134 3862
all 3863
all 3864
imp 1277 2213
all 3866
all 3867
imp 3868 1297
imp 3869 89
imp 3870 89
imp 247 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3879 569
all 3880
imp 3881 1314
imp 1314 3881
imp 3883 89
imp 3882 3884
imp 3885 89
imp 2242 3886
imp 2957 3887
imp 1219 3888
imp 2236 3889
all 3890
all 3891
all 3892
spec 1327 127 1766
spec 3893 112 3894
spec 3865 17 3895
spec 3837 5 3896
spec 3809 1 3897
mp 1233 3898 1766
mp 1219 3899 1766
imp 2028 3784
imp 2079 3811
all 3902
imp 2171 1403
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 1219 2141
imp 2134 3909
imp 3910 89
imp 3908 3911
imp 3912 89
imp 3913 89
imp 1402 3914
imp 3915 89
imp 3916 89
imp 2156 3917
imp 3918 89
imp 3919 3838
all 3920
all 3921
spec 1434 127 1766
spec 3922 17 3923
spec 3903 5 3924
spec 3901 1 3925
mp 1488 3926 1766
mp 1267 3900 3927
imp 2028 1773
imp 2079 2054
all 3930
imp 3919 3910
all 3932
all 3933
spec 1439 127 1766
spec 3934 17 3935
spec 3931 5 3936
spec 3929 1 3937
mp 1488 3938 1766
mp 1233 3939 1766
mp 1219 3940 1766
mp 1273 3928 3941
mp 1315 1766 1766
intro 3943
intro 3944
mp 1318 3942 3945
intro 3946
dne 3947
mp 1310 3948 1766
mp 1314 1766 3949
intro 3950
gen 3951
mp 1490 1766 3952
intro 3953
dne 3954
intro 3955
gen 3956
intro 3957
mp 1494 1766 3958
imp 1830 89
all 3960
imp 3961 89
spec 1464 17 1766
spec 3962 1 3963
imp 1809 488
all 3965
mp 1316 1766 1766
intro 3967
intro 3968
mp 1318 3942 3969
intro 3970
dne 3971
imp 2082 2000
spec 3973 5 1766
spec 2029 1 1766
mp 1488 3975 1766
intro 3976
mp 2031 3974 3977
mp 1314 3972 3978
mp 1310 1766 3979
intro 3980
gen 3981
mp 1490 1766 3982
intro 3983
dne 3984
mp 3966 1766 3985
intro 3986
gen 3987
mp 3748 3964 3988
intro 3989
dne 3990
intro 3991
mp 1495 3959 3992
intro 3993
intro 3994
intro 3995
gen 3996
gen 3997
gen 3998
mp 1503 3782 3999
intro 4000
imp 451 3749
all 4002
all 4003
= 7 6
imp 4005 89
all 4006
imp 4007 89
= 7 168
imp 4009 89
all 4010
imp 4011 89
imp 4012 3749
imp 451 3962
all 4014
spec 4015 193 1766
spec 4013 1 4016
spec 92 193 1766
mp 4008 4017 4018
gen 4019
intro 4020
all 4013
imp 4003 4022
all 4023
= 7 0
imp 4025 89
all 4026
imp 4027 89
imp 4028 1463
all 4029
ind 4003
spec 181 1 1766
imp 97 186
imp 251 4033
= 737 17
imp 4035 89
all 4036
imp 4037 89
= 737 5
imp 4039 89
all 4040
imp 4041 89
imp 108 4042
imp 4038 4043
all 4044
spec 125 193 1766
spec 4045 0 4046
spec 4034 1 4047
mp 4028 4048 1766
spec 97 1 1766
mp 97 4049 4050
mp 180 4032 4051
intro 4052
dne 4053
intro 4054
gen 4055
mp 4030 4031 4056
imp 1519 89
imp 1399 1562
imp 1400 1562
imp 251 1100
all 4061
all 4062
imp 4063 953
imp 4064 89
imp 4065 89
imp 247 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
= 64 17
imp 4075 89
imp 4074 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 1400 89
imp 4082 1418
imp 1412 4083
imp 4084 89
imp 4081 4085
imp 4086 89
imp 4087 89
imp 4060 4088
imp 4089 89
imp 4090 89
imp 4059 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
spec 3747 0 1766
imp 1519 1562
imp 191 1562
imp 251 1012
all 4100
all 4101
imp 4102 953
imp 4103 89
imp 4104 89
imp 247 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
= 64 5
imp 4114 89
imp 4113 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 192 1529
imp 1469 4121
imp 4122 89
imp 4120 4123
imp 4124 89
imp 4125 89
imp 4099 4126
imp 4127 89
imp 4128 89
imp 4098 4129
imp 4130 89
spec 4094 1 1766
mp 4098 1766 3681
mp 4099 1766 3681
imp 3638 291
imp 4135 89
imp 4136 89
imp 247 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 56 89
imp 4145 4146
imp 4147 89
spec 4118 51 1766
spec 302 17 1766
mp 4145 1766 4150
spec 56 1 1766
mp 56 4151 4152
intro 4153
mp 4148 4149 4154
intro 4155
mp 4120 1766 4156
intro 3722
mp 4122 4157 4158
intro 4159
mp 4125 4134 4160
intro 4161
mp 4128 4133 4162
intro 4163
mp 4131 4132 4164
intro 4165
mp 4096 4097 4166
intro 4167
mp 3749 1766 4168
intro 4169
imp 1785 89
all 4171
imp 4172 89
imp 1907 89
all 4174
imp 4175 89
imp 495 4176
spec 4177 1 1766
+ 234 1
= 4179 17
imp 4180 89
all 4181
imp 4182 89
= 7 234
imp 4184 89
all 4185
imp 4186 89
* 51 17
s 4188
= 169 4189
imp 4190 89
all 4191
imp 4192 89
+ 4189 1
= 4194 5
imp 4195 89
all 4196
imp 4197 89
imp 4198 186
imp 4193 4199
s 55
spec 4045 4201 4046
spec 4200 5 4202
= 193 4201
= 6 1
imp 4205 186
spec 110 193 1766
spec 4206 4201 4207
= 1 234
= 234 1
+ 1 51
spec 15 1 1766
spec 14 51 4212
+ 5 51
= 1 4214
= 4214 1
+ 1 0
s 4217
+ 5 0
s 4219
= 4220 193
add0 1
law 4222
refl 4218
law 4224
subst 4221 4217 1 4223 4225
addS 1 0
law 4227
subst 4216 4218 193 4226 4228
refl 4211
law 4230
subst 4215 4211 193 4229 4231
= 234 193
refl 4201
law 4234
subst 4233 55 1 4152 4235
subst 4210 193 4211 4232 4236
subst 4210 4211 304 4213 4237
subst 4209 4201 304 4238 4235
subst 4205 4211 304 4213 4232
subst 4205 304 4201 4239 4240
mp 4204 4208 4241
mp 4187 4203 4242
* 127 5
+ 4244 1
= 4245 17
imp 4246 89
all 4247
imp 4248 89
= 4179 4244
imp 4250 89
all 4251
imp 4252 89
* 267 17
= 4194 4254
imp 4255 89
all 4256
imp 4257 89
+ 4254 1
= 4259 5
imp 4260 89
all 4261
imp 4262 89
imp 4263 4198
imp 4258 4264
* 51 112
s 4266
+ 4267 1
= 4268 17
imp 4269 89
all 4270
imp 4271 89
= 4268 5
imp 4273 89
all 4274
imp 4275 89
imp 108 4276
imp 4272 4277
all 4278
spec 125 4201 1766
spec 4279 326 4280
spec 4265 5 4281
* 267 5
= 4194 4283
imp 4284 89
all 4285
imp 4286 89
imp 108 4287
imp 313 4288
imp 1233 4289
* 584 5
= 4194 4291
imp 4292 89
all 4293
imp 4294 89
imp 108 4295
imp 313 4296
imp 1641 4297
all 4298
= 4194 148
imp 4300 89
all 4301
imp 4302 89
imp 108 4303
imp 313 4304
imp 1469 4305
all 4306
all 4307
spec 1456 51 1766
spec 4308 112 4309
spec 4299 1 4310
spec 4290 1 4311
imp 1399 89
imp 2000 89
= 7 267
imp 4315 89
all 4316
imp 4317 89
imp 4314 4318
spec 631 112 1766
spec 4319 51 4320
mp 4313 4321 1766
mp 1412 4312 4322
= 0 1
imp 4324 89
imp 4325 317
imp 97 4326
spec 210 0 1766
spec 4327 1 4328
mp 97 4329 4050
= 17 1
= 1413 0
refl 1
law 4333
subst 3622 1 0 1766 4334
mul0 112
law 4336
subst 4332 0 1 4335 4337
= 1 4244
refl 326
law 4340
subst 4339 326 5 1766 4341
subst 4331 326 0 4338 4342
mp 1400 1766 4343
intro 4344
subst 191 0 1 1766 3464
mp 191 4345 4346
intro 4347
mp 4325 4330 4348
mp 317 4323 4349
spec 92 1 1766
mp 92 4350 4351
mp 4253 4282 4352
= 4244 1
imp 4354 4263
spec 110 326 1766
spec 4355 5 4356
mp 913 4357 1766
mp 4249 4353 4358
mp 4183 4243 4359
mp 451 4178 4360
imp 2082 89
all 4362
imp 4363 89
imp 2187 89
all 4365
imp 4366 89
imp 2271 2543
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 2524 2242
imp 2236 4373
imp 4374 89
imp 4372 4375
imp 4376 89
imp 4377 89
imp 2541 4378
imp 4379 89
imp 4380 89
imp 2257 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
= 371 0
imp 2089 4390
imp 2091 4390
= 169 2488
imp 4393 89
all 4394
imp 4395 89
imp 4396 2109
all 4397
all 4398
s 1281
* 4400 5
s 4401
= 737 4402
imp 4403 89
all 4404
imp 4405 89
* 1 4402
+ 4407 112
= 17 4408
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
imp 4406 4413
imp 4414 89
imp 4415 89
imp 4399 4416
imp 4417 89
imp 4418 89
imp 247 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
imp 4427 2125
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 2144
imp 4433 89
imp 4434 89
imp 4392 4435
imp 4436 89
imp 4437 89
imp 4391 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
spec 4387 168 1766
= 168 0
imp 1846 4445
imp 1598 4445
= 169 2392
imp 4448 89
all 4449
imp 4450 89
imp 4451 1864
all 4452
all 4453
s 861
* 4455 5
s 4456
= 737 4457
imp 4458 89
all 4459
imp 4460 89
* 1 4457
+ 4462 112
= 17 4463
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
imp 4461 4468
imp 4469 89
imp 4470 89
imp 4454 4471
imp 4472 89
imp 4473 89
imp 247 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 4482 2361
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 1642 3283
imp 1887 4488
imp 4489 89
imp 4487 4490
imp 4491 89
imp 4492 89
imp 4447 4493
imp 4494 89
imp 4495 89
imp 4446 4496
imp 4497 89
spec 4441 5 1766
mp 1846 1766 1766
intro 4500
dne 4501
intro 4502
mp 4446 1766 4503
mp 1598 1766 1766
intro 4505
dne 4506
intro 4507
mp 4447 1766 4508
= 169 1281
imp 4510 89
all 4511
imp 4512 89
imp 4513 1616
all 4514
all 4515
* 112 795
s 4517
+ 4518 1
s 635
* 4520 5
s 4521
= 4519 4522
imp 4523 89
all 4524
imp 4525 89
* 1 4522
+ 4527 4517
= 17 4528
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
imp 4526 4533
imp 4534 89
imp 4535 89
imp 4516 4536
imp 4537 89
imp 4538 89
imp 247 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
* 1 584
* 4548 5
= 4549 127
imp 4550 89
imp 4547 4551
imp 4552 89
spec 4485 4548 1766
* 112 1234
s 4555
+ 4556 1
= 4557 4457
imp 4558 89
all 4559
imp 4560 89
+ 4462 4555
= 17 4562
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
imp 4561 4567
imp 4568 89
imp 4569 89
imp 4454 4570
imp 4571 89
imp 4572 89
imp 247 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 2047 4581
imp 755 2109
all 4583
all 4584
imp 4585 849
imp 4586 89
imp 4587 89
imp 247 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 865 2109
all 4597
all 4598
* 112 1600
s 4600
+ 4601 1
= 4602 874
imp 4603 89
all 4604
imp 4605 89
+ 879 4600
= 17 4607
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
imp 4606 4612
imp 4613 89
imp 4614 89
imp 4599 4615
imp 4616 89
imp 4617 89
imp 247 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
imp 4596 4626
all 4627
spec 902 584 1766
spec 4628 17 4629
spec 4582 1 4630
mp 1675 4631 1766
mp 4547 1766 4632
* 830 17
= 4634 1
* 584 64
* 5 17
* 591 4637
= 4638 1
* 584 112
= 4638 1888
refl 4636
law 4642
subst 4641 64 112 1766 4643
subst 4639 4640 127 1766 4644
* 1 922
= 1 4638
* 1 4291
* 591 17
* 5 4649
= 4650 59
* 1 591
= 1888 4652
spec 66 584 1766
spec 4653 5 4654
refl 4648
law 4656
subst 4651 4291 922 4655 4657
* 830 1
* 5 1888
= 4659 4660
spec 86 1 1766
spec 85 584 4662
spec 4661 5 4663
* 1643 5
* 591 5
* 4666 17
= 4667 1364
spec 4653 1 4654
refl 4665
law 4670
subst 4668 1643 4548 4669 4671
= 1 4667
* 4666 1
* 591 59
= 4674 4675
* 762 5
* 4677 1
* 762 59
= 4678 4679
all 4680
spec 86 584 1766
spec 4681 1 4682
spec 4676 5 4683
subst 4673 4665 4636 4684 4671
subst 4639 4665 4549 4672 4685
subst 4639 4549 4648 4664 4686
subst 4639 4648 4646 4658 4687
subst 4647 4636 4646 4688 4643
subst 4635 4648 4646 4658 4664
subst 4635 4646 4636 4689 4690
subst 4635 4636 127 4645 4691
mp 4550 4633 4692
intro 4693
mp 4553 4554 4694
intro 4695
mp 4487 1766 4696
mp 1887 1766 1766
= 267 1
= 1888 0
refl 112
law 4701
subst 1749 112 0 1766 4702
mul0 584
law 4704
subst 4700 0 112 4703 4705
* 591 127
= 1 4707
refl 4640
law 4709
subst 4708 4640 127 1766 4710
subst 4699 4640 0 4706 4711
mp 1598 1766 4712
intro 4713
mp 1372 4698 4714
intro 4715
intro 4716
mp 4489 4697 4717
intro 4718
mp 4492 4509 4719
intro 4720
mp 4495 4504 4721
intro 4722
mp 4498 4499 4723
intro 4724
mp 4443 4444 4725
intro 4726
intro 4727
mp 1265 1766 1766
intro 4729
intro 4730
mp 1812 1766 4731
intro 4732
dne 4733
mp 1265 4728 4734
intro 4735
mp 1675 1766 1766
intro 4737
intro 4738
mp 1812 1766 4739
intro 4740
dne 4741
mp 1675 4736 4742
intro 4743
mp 1813 4744 1766
mp 4389 1766 4745
intro 4746
gen 4747
mp 1815 1766 4748
intro 4749
dne 4750
intro 4751
mp 1818 1766 1766
intro 4753
intro 4754
mp 1820 1766 4755
intro 4756
dne 4757
mp 1818 4752 4758
intro 4759
mp 1816 1766 1766
intro 4761
intro 4762
mp 1820 1766 4763
intro 4764
dne 4765
mp 1816 4760 4766
intro 4767
mp 1821 1766 1766
intro 4769
intro 4770
mp 1823 1766 4771
intro 4772
dne 4773
mp 1821 4768 4774
intro 4775
mp 1823 1766 3432
intro 4777
dne 4778
mp 1402 4776 4779
intro 4780
mp 1824 1766 1766
intro 4782
intro 4783
mp 1826 1766 4784
intro 4785
dne 4786
mp 1824 4781 4787
intro 4788
mp 1660 1766 1766
intro 4790
intro 4791
mp 1826 1766 4792
intro 4793
dne 4794
mp 1660 4789 4795
intro 4796
mp 1827 4797 1766
mp 4367 1766 4798
intro 4799
gen 4800
mp 1829 1766 4801
intro 4802
dne 4803
mp 4364 1766 4804
intro 4805
gen 4806
mp 3961 4361 4807
intro 4808
dne 4809
mp 4173 1766 4810
intro 4811
gen 4812
mp 915 1766 4813
intro 4814
dne 4815
mp 3749 1766 4816
intro 4817
mp 1529 4170 4818
intro 4819
dne 4820
mp 3749 1766 4821
intro 4822
mp 191 1766 1766
intro 4824
dne 4825
intro 4826
intro 4827
mp 4122 4157 4828
intro 4829
mp 4125 4134 4830
intro 4831
mp 4128 4133 4832
intro 4833
mp 4131 4132 4834
intro 4835
mp 4096 4097 4836
intro 4837
mp 3749 1766 4838
intro 4839
mp 192 4823 4840
intro 4841
dne 4842
mp 3749 1766 4843
intro 4844
= 232 51
imp 4846 89
all 4847
imp 4848 89
spec 181 51 1766
imp 707 3621
imp 1412 4851
imp 108 3621
imp 1507 4853
all 4854
spec 125 231 1766
spec 4855 17 4856
spec 4852 51 4857
mp 1469 4858 1766
mp 1519 4859 1766
mp 4849 4850 4860
intro 4861
dne 4862
intro 4863
intro 4864
mp 4122 4157 4865
intro 4866
mp 4125 4134 4867
intro 4868
mp 4128 4133 4869
intro 4870
mp 4131 4132 4871
intro 4872
mp 4096 4097 4873
intro 4874
mp 3749 1766 4875
intro 4876
mp 4058 4845 4877
intro 4878
dne 4879
intro 4880
= 7 127
imp 4882 89
all 4883
imp 4884 89
imp 4885 4176
spec 4886 1 1766
imp 121 186
imp 812 4888
spec 4045 5 4046
spec 4889 17 4890
mp 451 4891 1766
= 737 6
imp 4893 89
all 4894
imp 4895 89
imp 4896 121
spec 340 5 1766
spec 4897 17 4898
mp 658 4899 1766
mp 447 4892 4900
mp 495 4887 4901
intro 4902
gen 4903
mp 4015 4881 4904
intro 4905
gen 4906
intro 4907
gen 4908
mp 4024 4057 4909
mp 4004 4021 4910
gen 4911
mp 1465 4001 4912
intro 4913
* 633 17
+ 4915 1
= 4916 148
imp 4917 89
all 4918
imp 4919 89
= 1446 4915
imp 4921 89
all 4922
imp 4923 89
* 635 112
= 1125 4925
imp 4926 89
all 4927
imp 4928 89
+ 4925 1
= 4930 5
imp 4931 89
all 4932
imp 4933 89
= 1125 5
imp 4935 89
all 4936
imp 4937 89
imp 4934 4938
imp 4929 4939
* 584 127
s 4941
+ 4942 1
= 4943 17
imp 4944 89
all 4945
imp 4946 89
= 4943 5
imp 4948 89
all 4949
imp 4950 89
imp 108 4951
imp 4947 4952
all 4953
* 371 5
s 148
spec 125 4956 1766
spec 4954 4955 4957
spec 4940 70 4958
+ 146 51
+ 4960 1
= 4961 4915
imp 4962 89
all 4963
imp 4964 89
= 1446 4960
imp 4966 89
all 4967
imp 4968 89
+ 1123 51
= 1125 4970
imp 4971 89
all 4972
imp 4973 89
+ 4970 1
= 4975 5
imp 4976 89
all 4977
imp 4978 89
imp 4979 4938
imp 4974 4980
+ 148 51
spec 4954 4982 4957
spec 4981 4955 4983
= 4956 4982
= 1445 1
imp 4986 4938
spec 110 4956 1766
spec 4987 4982 4988
* 5 112
+ 51 4990
= 1 4960
= 4960 1
+ 4990 51
* 17 127
+ 4995 1
+ 1 4995
= 4996 4997
spec 15 4990 1766
spec 4998 51 4999
= 4960 4211
= 1413 2516
spec 66 112 1766
spec 5002 5 5003
refl 4982
law 5005
subst 5001 148 4990 5004 5006
subst 4993 4994 4991 5000 5007
subst 4992 4982 4991 5008 5006
s 4990
+ 4995 51
= 1 5011
= 5011 1
+ 4990 0
s 5014
+ 4995 0
s 5016
= 5017 193
add0 4990
law 5019
refl 5015
law 5021
subst 5018 5014 4990 5020 5022
addS 4990 0
law 5024
subst 5013 5015 5010 5023 5025
refl 4994
law 5027
subst 5012 4994 5010 5026 5028
= 1445 193
refl 4956
law 5031
subst 5030 148 4990 5004 5032
subst 4986 5010 4994 5029 5033
subst 4986 4994 4991 5000 5034
subst 4986 4991 4982 5009 5035
mp 4985 4989 5036
mp 4969 4984 5037
+ 146 17
+ 5039 1
= 5040 4915
imp 5041 89
all 5042
imp 5043 89
= 4961 5039
imp 5045 89
all 5046
imp 5047 89
+ 1123 112
= 4975 5049
imp 5050 89
all 5051
imp 5052 89
+ 5049 1
= 5054 5
imp 5055 89
all 5056
imp 5057 89
imp 5058 4979
imp 5053 5059
+ 4941 51
+ 5061 1
= 5062 17
imp 5063 89
all 5064
imp 5065 89
= 5062 5
imp 5067 89
all 5068
imp 5069 89
imp 108 5070
imp 5066 5071
all 5072
+ 148 5
spec 125 4982 1766
spec 5073 5074 5075
spec 5060 4955 5076
= 147 146
imp 5078 89
all 5079
imp 5080 89
+ 1123 1
= 5082 1123
imp 5083 89
all 5084
imp 5085 89
+ 1123 5
= 4975 5087
imp 5088 89
all 5089
imp 5090 89
imp 317 5091
imp 5086 5092
+ 4941 1
= 5094 4941
imp 5095 89
all 5096
imp 5097 89
+ 4941 17
+ 5099 1
+ 4941 5
= 5100 5101
imp 5102 89
all 5103
imp 5104 89
imp 108 5105
imp 5098 5106
all 5107
* 591 267
+ 5109 1
= 5110 112
imp 5111 89
all 5112
imp 5113 89
+ 5109 17
+ 5115 1
= 5116 135
imp 5117 89
all 5118
imp 5119 89
imp 108 5120
imp 5114 5121
all 5122
all 5123
spec 144 148 1766
spec 5124 148 5125
spec 5108 51 5126
spec 5093 5 5127
spec 92 148 1766
mp 5081 5128 5129
mp 313 5130 1766
mp 5048 5077 5131
= 5074 4955
= 5039 1
imp 5134 5058
spec 110 5074 1766
spec 5135 4955 5136
+ 5 4990
= 1 4915
= 4915 1
+ 51 112
* 5141 5
+ 51 127
* 5143 17
= 5144 1
+ 233 148
+ 4188 146
= 5147 1
+ 5 148
+ 17 146
= 5150 25
refl 5149
law 5152
subst 5151 148 4990 5004 5153
+ 1 146
= 5147 5155
spec 56 5 1766
refl 5146
law 5158
subst 5156 233 5 5157 5159
subst 5148 5149 5138 5154 5160
* 5143 1
+ 55 1413
= 5162 5163
+ 51 5
* 5165 1
+ 55 59
= 5166 5167
all 5168
spec 80 51 1766
spec 5169 112 5170
spec 5164 5 5171
subst 5145 5146 5138 5161 5172
= 4915 1364
= 633 1
+ 112 51
+ 1 127
= 128 5177
spec 15 112 1766
spec 5178 51 5179
+ 127 51
= 1 5181
= 5181 1
+ 112 0
s 5184
+ 127 0
s 5186
= 5187 193
add0 112
law 5189
refl 5185
law 5191
subst 5188 5184 112 5190 5192
addS 112 0
law 5194
subst 5183 5185 371 5193 5195
refl 5176
law 5197
subst 5182 5176 371 5196 5198
subst 5175 5176 5141 5180 5199
refl 4955
law 5201
subst 5174 371 5141 5200 5202
subst 5140 5142 5138 5173 5203
subst 5139 4955 5138 5204 5202
+ 4990 5
spec 4998 5 4999
= 5039 42
refl 5074
law 5209
subst 5208 148 4990 5004 5210
subst 5134 5206 5138 5207 5211
subst 5134 5138 4955 5205 5212
mp 5133 5137 5213
mp 5044 5132 5214
mp 4965 5038 5215
mp 4924 4959 5216
+ 635 1
= 5218 127
imp 5219 89
all 5220
imp 5221 89
= 4930 4244
imp 5223 89
all 5224
imp 5225 89
imp 121 5226
imp 5222 5227
+ 861 1
= 5229 267
imp 5230 89
all 5231
imp 5232 89
* 861 17
+ 5234 1
= 5235 4283
imp 5236 89
all 5237
imp 5238 89
imp 108 5239
imp 5233 5240
all 5241
+ 1281 1
= 5243 112
imp 5244 89
all 5245
imp 5246 89
* 1281 17
+ 5248 1
= 5249 148
imp 5250 89
all 5251
imp 5252 89
imp 108 5253
imp 5247 5254
all 5255
all 5256
spec 157 371 1766
spec 5257 17 5258
spec 5242 5 5259
spec 5228 1 5260
mp 1444 5261 1766
mp 108 5262 1766
mp 4920 5217 5263
intro 5264
intro 5265
intro 5266
gen 5267
gen 5268
gen 5269
gen 5270
mp 1457 4914 5271
intro 5272
mp 1412 1766 1766
mp 1219 5274 1766
intro 5275
mp 1420 5276 3411
intro 5277
mp 1408 5278 3419
intro 5279
mp 1423 5280 3427
intro 5281
mp 1402 5282 3435
intro 5283
mp 1426 5284 3443
intro 5285
mp 1401 5286 3451
intro 5287
mp 1429 5288 1766
intro 5289
intro 5290
intro 5291
gen 5292
gen 5293
gen 5294
gen 5295
mp 1440 5273 5296
intro 5297
intro 3606
gen 5299
intro 5300
gen 5301
gen 5302
gen 5303
gen 5304
mp 1435 5298 5305
intro 5306
= 4637 127
imp 1339 1184
imp 5309 89
imp 5310 89
imp 247 5311
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
all 5317
imp 5318 89
= 634 1283
imp 5320 89
all 5321
imp 5322 89
+ 1288 127
= 17 5324
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
imp 5323 5329
imp 5330 89
imp 5331 89
imp 1619 5332
imp 5333 89
imp 5334 89
imp 247 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 1630 104
imp 5343 5344
= 634 2394
imp 5346 89
all 5347
imp 5348 89
+ 2399 127
= 17 5350
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
imp 5349 5355
imp 5356 89
imp 5357 89
imp 2391 5358
imp 5359 89
imp 5360 89
imp 247 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 2419 104
imp 5369 5370
all 5371
imp 2160 1067
imp 5373 89
imp 5374 89
imp 247 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 2171 104
imp 5383 5384
all 5385
all 5386
spec 1083 267 1766
spec 5387 112 5388
spec 5372 1 5389
spec 5345 5 5390
mp 1363 5391 1766
mp 5319 5392 1766
subst 1631 1 5 5393 1766
intro 5394
mp 1365 1766 1766
intro 5396
intro 5397
mp 1367 1766 5398
intro 5399
dne 5400
mp 1365 5395 5401
intro 5402
mp 1363 1766 1766
intro 5404
intro 5405
mp 1367 1766 5406
intro 5407
dne 5408
mp 1363 5403 5409
intro 5410
mp 1368 5411 1766
mp 5308 1766 5412
intro 5413
gen 5414
mp 1370 1766 5415
intro 5416
dne 5417
intro 5418
mp 1379 1766 1766
intro 5420
intro 5421
mp 1381 1766 5422
intro 5423
dne 5424
mp 1379 5419 5425
intro 5426
mp 1371 1766 1766
intro 5428
intro 5429
mp 1381 1766 5430
intro 5431
dne 5432
mp 1371 5427 5433
intro 5434
mp 1382 1766 1766
intro 5436
intro 5437
mp 1384 1766 5438
intro 5439
dne 5440
mp 1382 5435 5441
intro 5442
mp 1336 1766 1766
intro 5444
intro 5445
mp 1384 1766 5446
intro 5447
dne 5448
mp 1336 5443 5449
intro 5450
mp 1385 1766 1766
intro 5452
intro 5453
mp 1387 1766 5454
intro 5455
dne 5456
mp 1385 5451 5457
intro 5458
mp 1334 1766 1766
intro 5460
intro 5461
mp 1387 1766 5462
intro 5463
dne 5464
mp 1334 5459 5465
intro 5466
mp 1388 5467 1766
intro 5468
intro 5469
gen 5470
gen 5471
gen 5472
gen 5473
gen 5474
mp 1395 5307 5475
intro 5476
imp 1264 89
all 5478
imp 755 1616
all 5480
all 5481
imp 5482 849
imp 5483 89
imp 5484 89
imp 247 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
spec 907 127 1766
spec 5496 5 5497
imp 3798 89
all 5499
imp 755 1864
all 5501
all 5502
imp 5503 849
imp 5504 89
imp 5505 89
imp 247 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
spec 907 267 1766
spec 5517 127 5518
* 17 591
* 5520 1
= 5521 267
imp 5522 89
all 5523
imp 5524 89
* 17 112
= 5521 5526
imp 5527 89
all 5528
imp 5529 89
* 112 762
* 5531 1
= 5532 148
imp 5533 89
all 5534
imp 5535 89
imp 5536 2140
imp 1219 5537
* 146 1
= 5539 4244
imp 5540 89
all 5541
imp 5542 89
imp 5543 912
imp 1372 5544
all 5545
spec 1228 5 1766
spec 5546 584 5547
spec 5538 17 5548
subst 1509 5 0 1766 3298
spec 49 17 1766
subst 3301 0 5 5550 5551
= 1 5526
refl 4637
law 5554
subst 5553 4637 127 1766 5555
subst 4699 4637 0 5552 5556
mp 1598 1766 5557
intro 5558
mp 4082 5549 5559
= 5532 5
imp 5561 89
all 5562
imp 5563 89
subst 5564 127 4637 5556 1766
mp 5530 5560 5565
mp 2430 1766 5566
intro 5567
= 5521 5
imp 5569 89
all 5570
imp 5571 89
= 5532 17
imp 5573 89
all 5574
imp 5575 89
imp 912 5564
imp 5576 5577
* 127 795
* 5579 1
= 5580 17
imp 5581 89
all 5582
imp 5583 89
= 5580 5
imp 5585 89
all 5586
imp 5587 89
imp 912 5588
imp 5584 5589
all 5590
spec 920 922 1766
spec 5591 1 5592
spec 5578 127 5593
imp 4451 1616
all 5595
all 5596
s 5579
+ 5598 1
= 5599 4457
imp 5600 89
all 5601
imp 5602 89
+ 4462 5579
= 17 5604
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
imp 5603 5609
imp 5610 89
imp 5611 89
imp 5597 5612
imp 5613 89
imp 5614 89
imp 247 5615
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
= 634 584
imp 5624 89
all 5625
imp 5626 89
= 5218 591
imp 5628 89
all 5629
imp 5630 89
imp 4396 1864
all 5632
all 5633
* 267 1234
s 5635
+ 5636 1
= 5637 4402
imp 5638 89
all 5639
imp 5640 89
+ 4407 5635
= 17 5642
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 5641 5647
imp 5648 89
imp 5649 89
imp 5634 5650
imp 5651 89
imp 5652 89
imp 247 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 3825 5564
imp 5661 5662
imp 5631 5663
= 5229 762
imp 5665 89
all 5666
imp 5667 89
= 169 2574
imp 5669 89
all 5670
imp 5671 89
imp 5672 2109
all 5673
all 5674
s 2392
* 5676 5
s 5677
= 634 5678
imp 5679 89
all 5680
imp 5681 89
* 1 5678
+ 5683 127
= 17 5684
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
imp 5682 5689
imp 5690 89
imp 5691 89
imp 5675 5692
imp 5693 89
imp 5694 89
imp 247 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 3852 912
imp 5703 5704
imp 5668 5705
all 5706
s 1600
= 169 5708
imp 5709 89
all 5710
imp 5711 89
imp 5712 2213
all 5713
all 5714
s 2488
* 5716 5
s 5717
= 634 5718
imp 5719 89
all 5720
imp 5721 89
* 1 5718
+ 5723 127
= 17 5724
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
imp 5722 5729
imp 5730 89
imp 5731 89
imp 5715 5732
imp 5733 89
imp 5734 89
imp 247 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 2271 912
imp 5743 5744
imp 5247 5745
all 5746
all 5747
imp 1165 2674
all 5749
all 5750
imp 5751 1184
imp 5752 89
imp 5753 89
imp 247 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
all 5760
imp 5761 89
imp 2733 912
imp 5762 5763
imp 132 5764
all 5765
all 5766
all 5767
spec 1216 584 1766
spec 5768 371 5769
spec 5748 267 5770
spec 5707 922 5771
spec 5664 1 5772
= 1592 127
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
spec 3005 112 3006
mp 5778 5779 1766
mp 5627 5773 5780
imp 2004 1184
imp 5782 89
imp 5783 89
imp 247 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
= 4557 4402
imp 5793 89
all 5794
imp 5795 89
+ 4407 4555
= 17 5797
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
imp 5796 5802
imp 5803 89
imp 5804 89
imp 5634 5805
imp 5806 89
imp 5807 89
imp 247 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 2458 5816
spec 4628 112 4629
spec 5817 5 5818
mp 5792 5819 1766
mp 5623 5781 5820
mp 3798 5821 1766
mp 5572 5594 5822
spec 3826 1 1766
mp 3798 5824 1766
mp 440 5823 5825
mp 5525 5568 5826
intro 5827
imp 2458 1631
spec 5829 5 1766
mp 5792 5830 1766
mp 5308 5828 5831
mp 89 1766 5832
intro 5833
gen 5834
mp 5500 5519 5835
intro 5836
dne 5837
mp 89 1766 5838
intro 5839
gen 5840
mp 5479 5498 5841
intro 5842
dne 5843
intro 5844
dne 5845
intro 5846
mp 1315 1766 5847
imp 2015 89
all 5849
spec 5517 17 5518
= 70 267
imp 5852 89
all 5853
imp 5854 89
= 1413 17
imp 5856 89
all 5857
imp 5858 89
imp 912 1417
imp 5859 5860
all 5861
spec 920 5 1766
spec 5862 1 5863
spec 918 127 5864
imp 3787 5358
imp 5866 89
imp 5867 89
imp 247 5868
imp 5869 89
imp 5870 89
all 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
= 1842 267
imp 5877 89
all 5878
imp 5879 89
= 5218 2490
imp 5881 89
all 5882
imp 5883 89
+ 2495 267
= 17 5885
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
imp 5884 5890
imp 5891 89
imp 5892 89
imp 3814 5893
imp 5894 89
imp 5895 89
imp 247 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 2458 916
imp 5904 5905
imp 5880 5906
= 2085 584
imp 5908 89
all 5909
imp 5910 89
= 634 2576
imp 5912 89
all 5913
imp 5914 89
+ 2581 127
= 17 5916
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
imp 5915 5921
imp 5922 89
imp 5923 89
imp 3841 5924
imp 5925 89
imp 5926 89
imp 247 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
imp 2388 2109
all 5936
all 5937
imp 5938 2408
imp 5939 89
imp 5940 89
imp 247 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 5949 912
imp 5935 5950
imp 5911 5951
all 5952
= 2191 112
imp 5954 89
all 5955
imp 5956 89
= 169 2093
imp 5958 89
all 5959
imp 5960 89
imp 5961 2213
all 5962
all 5963
* 5708 5
s 5965
= 634 5966
imp 5967 89
all 5968
imp 5969 89
* 1 5966
+ 5971 127
= 17 5972
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
imp 5970 5977
imp 5978 89
imp 5979 89
imp 5964 5980
imp 5981 89
imp 5982 89
imp 247 5983
imp 5984 89
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 5991 5744
imp 5957 5992
all 5993
all 5994
spec 5768 267 5769
spec 5995 112 5996
spec 5953 5 5997
spec 5907 1 5998
mp 5777 5999 1766
mp 5876 6000 1766
mp 2015 6001 1766
mp 912 5865 6002
spec 438 17 1766
spec 5829 1 1766
mp 2015 6005 1766
mp 1365 6004 6006
intro 6007
mp 440 6003 6008
mp 5855 1766 6009
intro 6010
gen 6011
mp 5850 5851 6012
intro 6013
dne 6014
intro 6015
gen 6016
intro 6017
mp 1316 5848 6018
intro 6019
intro 6020
intro 6021
intro 6022
intro 6023
gen 6024
gen 6025
gen 6026
gen 6027
gen 6028
mp 1328 5477 6029
intro 6030
spec 328 1 1766
= 127 193
imp 6033 89
all 6034
spec 198 112 1766
mp 1372 6036 1766
= 148 17
* 148 193
= 6039 220
* 146 193
* 112 193
= 6041 6042
= 146 112
imp 6043 6044
* 1123 193
= 6046 221
= 1123 5
imp 6047 6048
all 6049
spec 229 148 1766
spec 6050 17 6051
spec 6045 1 6052
= 5539 326
* 146 267
= 6055 1
* 127 112
* 6057 5
* 267 127
* 6059 17
= 6060 1
* 1 267
= 1268 6062
spec 66 127 1766
spec 6063 17 6064
subst 6061 146 4995 6065 1766
* 112 127
* 5 6067
= 1 6060
* 6067 5
* 127 267
* 6071 17
= 6072 1
* 5 127
* 112 6074
* 17 267
* 127 6076
= 6077 1
* 4990 127
* 4995 1
* 17 1413
= 6080 6081
* 148 1
* 112 59
= 6083 6084
all 6085
spec 86 5 1766
spec 6086 112 6087
spec 6082 127 6088
* 148 127
= 6055 6062
refl 6090
law 6092
subst 6091 148 4990 5004 6093
= 1 6055
* 127 70
= 5539 6096
* 4283 1
* 267 59
= 6098 6099
all 6100
spec 86 112 1766
spec 6101 5 6102
spec 6097 127 6103
subst 6095 6090 6075 6104 6093
subst 6078 6090 6079 6094 6105
subst 6078 6079 6068 6089 6106
* 112 4244
* 127 4254
= 6109 1413
spec 6063 5 6064
refl 6108
law 6112
subst 6110 4244 6074 6111 6113
* 6071 1
* 127 1268
= 6115 6116
spec 6101 127 6102
spec 6117 5 6118
subst 6073 6108 6075 6114 6119
subst 6073 6075 6068 6107 6120
= 6060 1364
spec 6063 112 6064
refl 6058
law 6124
subst 6122 6057 6067 6123 6125
subst 6061 6070 6068 6121 6126
subst 6069 6058 6068 6127 6125
subst 6056 6079 6068 6089 6094
subst 6056 6068 6058 6128 6129
subst 6056 6058 4995 6066 6130
subst 6054 127 193 1766 6131
mp 6040 6053 6132
mp 6038 1766 6133
intro 6134
gen 6135
mp 6035 6037 6136
intro 6137
dne 6138
mp 909 6032 6139
intro 6140
mp 330 1766 6141
intro 6142
gen 6143
mp 1223 1766 6144
intro 6145
dne 6146
intro 6147
intro 6148
gen 6149
gen 6150
gen 6151
mp 1229 6031 6152
intro 6153
spec 5517 1 5518
= 1413 112
imp 6156 89
all 6157
imp 6158 89
= 5218 1283
imp 6160 89
all 6161
imp 6162 89
+ 1288 267
= 17 6164
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
imp 6163 6169
imp 6170 89
imp 6171 89
imp 1619 6172
imp 6173 89
imp 6174 89
imp 247 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
s 4640
+ 6184 1
= 6185 1283
imp 6186 89
all 6187
imp 6188 89
+ 1288 4640
= 17 6190
imp 6191 89
all 6192
imp 6193 89
imp 6194 89
imp 6189 6195
imp 6196 89
imp 6197 89
imp 1619 6198
imp 6199 89
imp 6200 89
imp 247 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
all 6207
imp 6208 89
s 4707
+ 6210 1
= 6211 2394
imp 6212 89
all 6213
imp 6214 89
+ 2399 4707
= 17 6216
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
imp 6215 6221
imp 6222 89
imp 6223 89
imp 2391 6224
imp 6225 89
imp 6226 89
imp 247 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 2419 4354
imp 6235 6236
= 634 2490
imp 6238 89
all 6239
imp 6240 89
+ 2495 127
= 17 6242
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
imp 6241 6247
imp 6248 89
imp 6249 89
imp 2487 6250
imp 6251 89
imp 6252 89
imp 247 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
imp 2515 104
imp 6261 6262
all 6263
imp 2260 1067
imp 6265 89
imp 6266 89
imp 247 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 2271 104
imp 6275 6276
all 6277
all 6278
spec 1083 584 1766
spec 6279 127 6280
spec 6264 326 6281
spec 6237 17 6282
imp 583 1864
all 6284
all 6285
s 4955
= 6211 6287
imp 6288 89
all 6289
imp 6290 89
* 1 6287
+ 6292 4707
= 17 6293
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
imp 6291 6298
imp 6299 89
imp 6300 89
imp 6286 6301
imp 6302 89
imp 6303 89
imp 247 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
+ 1600 591
= 169 6313
imp 6314 89
all 6315
imp 6316 89
imp 6317 1864
all 6318
all 6319
* 591 112
s 6321
+ 6322 1
+ 795 267
s 6324
* 6325 5
s 6326
= 6323 6327
imp 6328 89
all 6329
imp 6330 89
* 1 6327
+ 6332 6321
= 17 6333
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
imp 6331 6338
imp 6339 89
imp 6340 89
imp 6320 6341
imp 6342 89
imp 6343 89
imp 247 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 1878 6352
+ 1848 584
= 169 6354
imp 6355 89
all 6356
imp 6357 89
imp 6358 2109
all 6359
all 6360
* 762 112
s 6362
+ 6363 1
+ 1234 127
s 6365
* 6366 5
s 6367
= 6364 6368
imp 6369 89
all 6370
imp 6371 89
* 1 6368
+ 6373 6362
= 17 6374
imp 6375 89
all 6376
imp 6377 89
imp 6378 89
imp 6372 6379
imp 6380 89
imp 6381 89
imp 6361 6382
imp 6383 89
imp 6384 89
imp 247 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
imp 4596 6393
all 6394
= 5229 2394
imp 6396 89
all 6397
imp 6398 89
+ 2399 584
= 17 6400
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
imp 6399 6405
imp 6406 89
imp 6407 89
imp 3787 6408
imp 6409 89
imp 6410 89
imp 247 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 755 2213
all 6420
all 6421
imp 6422 849
imp 6423 89
imp 6424 89
imp 247 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
+ 2093 584
= 169 6434
imp 6435 89
all 6436
imp 6437 89
imp 6438 2213
all 6439
all 6440
+ 1600 127
s 6442
* 6443 5
s 6444
= 1125 6445
imp 6446 89
all 6447
imp 6448 89
* 1 6445
+ 6450 1123
= 17 6451
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
imp 6449 6456
imp 6457 89
imp 6458 89
imp 6441 6459
imp 6460 89
imp 6461 89
imp 247 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 6433 6470
all 6471
all 6472
imp 3825 6473
imp 755 2674
all 6475
all 6476
imp 6477 849
imp 6478 89
imp 6479 89
imp 247 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
imp 1119 2674
all 6489
all 6490
imp 6491 1143
imp 6492 89
imp 6493 89
imp 247 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 6488 6502
all 6503
all 6504
imp 4596 6505
all 6506
spec 1160 584 1766
spec 6507 267 6508
spec 6474 112 6509
mp 6419 6510 1766
spec 6395 5 6511
spec 6353 1 6512
mp 5493 6513 1766
subst 6312 547 127 1766 6514
mp 6209 6283 6515
mp 6183 6516 1766
= 326 326
= 1413 4244
imp 6519 89
spec 6520 1 1766
mp 6518 6521 4341
intro 6522
subst 1272 326 17 6517 6523
mp 6159 1766 6524
intro 6525
gen 6526
mp 5495 6155 6527
intro 6528
dne 6529
mp 330 1766 6530
intro 6531
gen 6532
mp 131 1766 6533
intro 6534
dne 6535
intro 6536
intro 6537
intro 6538
gen 6539
gen 6540
gen 6541
gen 6542
gen 6543
mp 1217 6154 6544
intro 6545
imp 865 1100
all 6547
all 6548
imp 6549 981
imp 6550 89
imp 6551 89
imp 247 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
+ 762 861
= 169 6561
imp 6562 89
all 6563
imp 6564 89
imp 6565 1100
all 6566
all 6567
+ 584 633
s 6569
* 6570 5
s 6571
= 1125 6572
imp 6573 89
all 6574
imp 6575 89
* 1 6572
+ 6577 1123
= 17 6578
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
imp 6576 6583
imp 6584 89
imp 6585 89
imp 6568 6586
imp 6587 89
imp 6588 89
imp 247 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 6560 6597
all 6598
imp 1156 6599
all 6600
+ 591 0
= 169 6602
imp 6603 89
all 6604
imp 6605 89
imp 6606 1012
all 6607
all 6608
s 6057
+ 6610 1
+ 267 0
s 6612
* 6613 5
s 6614
= 6611 6615
imp 6616 89
all 6617
imp 6618 89
* 1 6615
+ 6620 6057
= 17 6621
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
imp 6619 6626
imp 6627 89
imp 6628 89
imp 6609 6629
imp 6630 89
imp 6631 89
imp 247 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
imp 4113 6640
all 6641
ind 1156
+ 762 0
= 169 6644
imp 6645 89
all 6646
imp 6647 89
imp 6648 1100
all 6649
all 6650
+ 584 0
s 6652
* 6653 5
s 6654
= 737 6655
imp 6656 89
all 6657
imp 6658 89
* 1 6655
+ 6660 112
= 17 6661
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
imp 6659 6666
imp 6667 89
imp 6668 89
imp 6651 6669
imp 6670 89
imp 6671 89
imp 247 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
= 1 69
= 70 17
imp 4074 965
spec 967 112 1766
spec 6683 1 6684
mp 4113 6685 1766
subst 3622 1 51 6686 4334
spec 53 5 1766
subst 6682 51 1 6687 6688
refl 59
law 6690
subst 6681 59 5 6689 6691
imp 583 1100
all 6693
all 6694
= 5218 6287
imp 6696 89
all 6697
imp 6698 89
+ 6292 267
= 17 6700
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
imp 6699 6705
imp 6706 89
imp 6707 89
imp 6695 6708
imp 6709 89
imp 6710 89
imp 247 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
all 6717
imp 6718 89
+ 17 0
= 1 5184
add0 17
law 6722
refl 6720
law 6724
subst 6721 6720 17 6723 6725
subst 6719 17 6720 6726 1766
subst 6680 5 59 6692 6727
intro 6728
gen 6729
mp 6642 6643 6730
= 5 6062
imp 6732 89
imp 1264 6733
imp 6734 89
imp 6735 89
all 6736
imp 4513 1250
all 6738
all 6739
= 737 4522
imp 6741 89
all 6742
imp 6743 89
+ 4527 112
= 17 6745
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
imp 6744 6750
imp 6751 89
imp 6752 89
imp 6740 6753
imp 6754 89
imp 6755 89
imp 247 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
= 5 4548
imp 6765 89
imp 2015 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 6764 6771
imp 865 1616
all 6773
all 6774
imp 6775 981
imp 6776 89
imp 6777 89
imp 247 6778
imp 6779 89
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
all 6784
imp 6785 89
= 5 4652
imp 6787 89
imp 1878 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
imp 6786 6793
all 6794
spec 1053 127 1766
spec 6795 5 6796
spec 6772 1 6797
mp 6560 6798 1766
+ 795 1281
= 169 6800
imp 6801 89
all 6802
imp 6803 89
imp 6804 1250
all 6805
all 6806
+ 591 635
s 6808
* 6809 5
s 6810
= 4943 6811
imp 6812 89
all 6813
imp 6814 89
* 1 6811
+ 6816 4941
= 17 6817
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
imp 6815 6822
imp 6823 89
imp 6824 89
imp 6807 6825
imp 6826 89
imp 6827 89
imp 247 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
+ 1234 2392
= 169 6837
imp 6838 89
all 6839
imp 6840 89
imp 6841 1616
all 6842
all 6843
s 6561
* 6845 5
s 6846
= 737 6847
imp 6848 89
all 6849
imp 6850 89
* 1 6847
+ 6852 112
= 17 6853
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
imp 6851 6858
imp 6859 89
imp 6860 89
imp 6844 6861
imp 6862 89
imp 6863 89
imp 247 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
* 326 267
* 4244 584
= 6874 1
* 112 6062
* 127 922
= 6877 1413
subst 1509 5 6062 1766 3298
refl 6876
law 6880
subst 6878 6062 5 6879 6881
* 1 869
= 1 6877
= 6877 1
* 1043 267
* 6074 1
* 5 1413
= 6887 6888
spec 85 112 4662
spec 6889 267 6890
= 6874 4548
spec 5002 1 5003
refl 6873
law 6894
subst 6892 326 1043 6893 6895
= 1 6874
* 4244 1
* 127 59
= 6898 6899
spec 6101 1 6102
spec 6900 267 6901
subst 6897 6873 6876 6902 6895
subst 6885 6873 6886 6896 6903
subst 6885 6886 6883 6891 6904
subst 6884 6876 6883 6905 6881
subst 6875 6886 6883 6891 6896
subst 6875 6883 6876 6906 6907
subst 6875 6876 148 6882 6908
imp 583 1616
all 6910
all 6911
* 4707 795
s 6913
+ 6914 1
= 6915 6287
imp 6916 89
all 6917
imp 6918 89
+ 6292 6913
= 17 6920
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
imp 6919 6925
imp 6926 89
imp 6927 89
imp 6912 6928
imp 6929 89
imp 6930 89
imp 247 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
all 6937
imp 6938 89
s 133
+ 127 168
+ 267 112
s 6942
= 6943 1
+ 17 127
+ 51 6945
+ 267 371
= 1 6947
= 6947 1
+ 51 17
+ 127 6950
+ 267 5141
= 6952 1
+ 51 133
+ 51 6942
= 6955 304
+ 1 267
= 1329 6957
spec 15 127 1766
spec 6958 17 6959
refl 6954
law 6961
subst 6956 133 6945 6960 6962
+ 267 304
+ 51 1329
= 6964 6965
+ 584 8
+ 5 1592
= 6967 6968
all 6969
spec 34 127 1766
spec 6970 51 6971
spec 6966 17 6972
subst 6953 6954 6946 6963 6973
= 6947 1329
= 371 1
+ 17 51
+ 1 112
= 113 6978
spec 15 17 1766
spec 6979 51 6980
= 1 5176
= 5176 1
s 6720
= 5185 193
refl 6984
law 6986
subst 6985 6720 17 6723 6987
addS 17 0
law 6989
subst 6983 6984 168 6988 6990
refl 6977
law 6992
subst 6982 6977 168 6991 6993
subst 6976 6977 6950 6981 6994
refl 6941
law 6996
subst 6975 168 6950 6995 6997
subst 6949 6951 6946 6974 6998
subst 6948 6941 6946 6999 6997
+ 6945 51
+ 112 267
+ 7002 51
= 7003 1
+ 17 5143
+ 112 304
+ 51 113
= 7006 7007
+ 127 8
+ 5 128
= 7009 7010
all 7011
spec 34 17 1766
spec 7012 51 7013
spec 7008 127 7014
+ 17 5181
+ 267 51
+ 112 7017
= 7018 113
spec 6958 51 6959
refl 7016
law 7021
subst 7019 5181 5143 7020 7022
+ 7002 1
+ 112 1329
= 7024 7025
+ 127 5
+ 7027 1
= 7028 7009
all 7029
spec 23 17 1766
spec 7030 127 7031
spec 7026 51 7032
subst 7004 7016 7005 7023 7033
subst 7004 7005 6946 7015 7034
s 6945
= 1 7003
+ 6945 0
s 7038
+ 7002 0
s 7040
= 7041 193
add0 6945
law 7043
refl 7039
law 7045
subst 7042 7038 6945 7044 7046
addS 6945 0
law 7048
subst 7004 7039 7036 7047 7049
refl 7001
law 7051
subst 7037 7001 7036 7050 7052
= 6943 193
refl 6940
law 7055
subst 7054 133 6945 6960 7056
subst 6944 7036 7001 7053 7057
subst 6944 7001 6946 7035 7058
subst 6944 6946 6941 7000 7059
+ 795 591
= 169 7061
imp 7062 89
all 7063
imp 7064 89
imp 7065 1250
all 7066
all 7067
+ 591 267
s 7069
* 7070 5
s 7071
= 6185 7072
imp 7073 89
all 7074
imp 7075 89
* 1 7072
+ 7077 4640
= 17 7078
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
imp 7076 7083
imp 7084 89
imp 7085 89
imp 7068 7086
imp 7087 89
imp 7088 89
imp 247 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
+ 1234 762
= 169 7098
imp 7099 89
all 7100
imp 7101 89
imp 7102 1616
all 7103
all 7104
s 1115
* 7106 5
s 7107
= 737 7108
imp 7109 89
all 7110
imp 7111 89
* 1 7108
+ 7113 112
= 17 7114
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
imp 7112 7119
imp 7120 89
imp 7121 89
imp 7105 7122
imp 7123 89
imp 7124 89
imp 247 7125
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
s 7098
= 169 7134
imp 7135 89
all 7136
imp 7137 89
imp 7138 1616
all 7139
all 7140
s 7106
* 7142 5
s 7143
= 4519 7144
imp 7145 89
all 7146
imp 7147 89
* 1 7144
+ 7149 4517
= 17 7150
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
imp 7148 7155
imp 7156 89
imp 7157 89
imp 7141 7158
imp 7159 89
imp 7160 89
imp 247 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
all 7167
imp 7168 89
imp 7133 7169
imp 865 1864
all 7171
all 7172
= 4557 874
imp 7174 89
all 7175
imp 7176 89
+ 879 4555
= 17 7178
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
imp 7177 7183
imp 7184 89
imp 7185 89
imp 7173 7186
imp 7187 89
imp 7188 89
imp 247 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
imp 5514 7197
all 7198
spec 902 267 1766
spec 7199 133 7200
spec 7170 326 7201
= 6323 7108
imp 7203 89
all 7204
imp 7205 89
+ 7113 6321
= 17 7207
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
imp 7206 7212
imp 7213 89
imp 7214 89
imp 7105 7215
imp 7216 89
imp 7217 89
imp 247 7218
imp 7219 89
imp 7220 89
all 7221
imp 7222 89
imp 7223 89
all 7224
imp 7225 89
imp 2015 7226
spec 7227 1 1766
mp 1264 7228 1766
mp 7097 7202 7229
subst 6939 6940 6941 7060 7230
subst 6872 6873 148 6909 7231
intro 7232
mp 6732 1766 1766
intro 7234
intro 7235
mp 6734 1766 7236
intro 7237
dne 7238
mp 6732 7233 7239
intro 7240
mp 1264 1766 1766
intro 7242
intro 7243
mp 6734 1766 7244
intro 7245
dne 7246
mp 1264 7241 7247
intro 7248
mp 6735 7249 1766
mp 6836 1766 7250
intro 7251
gen 7252
mp 6737 6799 7253
intro 7254
dne 7255
intro 7256
gen 7257
intro 7258
gen 7259
mp 6601 6731 7260
intro 7261
gen 7262
gen 7263
gen 7264
mp 1161 6546 7265
intro 7266
imp 4513 1012
all 7268
all 7269
= 634 4522
imp 7271 89
all 7272
imp 7273 89
+ 4527 127
= 17 7275
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
imp 7274 7280
imp 7281 89
imp 7282 89
imp 7270 7283
imp 7284 89
imp 7285 89
imp 247 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
imp 7270 6753
imp 7295 89
imp 7296 89
imp 247 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
imp 7305 104
imp 7294 7306
all 7307
all 7308
imp 1082 7309
all 7310
= 634 234
imp 7312 89
all 7313
imp 7314 89
+ 239 127
= 17 7316
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
imp 7315 7321
imp 7322 89
imp 7323 89
imp 3638 7324
imp 7325 89
imp 7326 89
imp 247 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
imp 7332 89
all 7333
imp 7334 89
imp 3649 104
imp 7335 7336
all 7337
all 7338
ind 1082
imp 4113 965
spec 967 17 1766
spec 7341 1 7342
mp 3649 7343 1766
subst 3622 1 51 7344 4334
spec 7341 5 7342
mp 7335 7346 1766
subst 4331 51 1 7345 7347
intro 7348
intro 7349
gen 7350
gen 7351
mp 7339 7340 7352
= 17 2516
imp 7354 89
imp 1809 7355
imp 7356 89
imp 7357 89
all 7358
imp 4451 1100
all 7360
all 7361
imp 7362 4471
imp 7363 89
imp 7364 89
imp 247 7365
imp 7366 89
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
all 7371
imp 7372 89
imp 1308 6733
imp 7374 89
imp 7375 89
all 7376
imp 7377 89
imp 7373 7378
imp 865 1250
all 7380
all 7381
imp 7382 981
imp 7383 89
imp 7384 89
imp 247 7385
imp 7386 89
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
all 7391
imp 7392 89
imp 1675 6766
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
imp 7393 7398
all 7399
spec 1053 112 1766
spec 7400 17 7401
spec 7379 5 7402
mp 7294 7403 1766
= 17 6062
imp 7405 89
imp 1308 7406
imp 7407 89
imp 7408 89
all 7409
= 634 4457
imp 7411 89
all 7412
imp 7413 89
+ 4462 127
= 17 7415
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
imp 7414 7420
imp 7421 89
imp 7422 89
imp 7362 7423
imp 7424 89
imp 7425 89
imp 247 7426
imp 7427 89
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
imp 4396 1250
all 7435
all 7436
imp 7437 4416
imp 7438 89
imp 7439 89
imp 247 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 3798 6766
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
imp 7448 7453
spec 6795 112 6796
spec 7454 5 7455
mp 7434 7456 1766
* 17 584
= 7458 1
mp 7405 1766 1766
intro 7460
intro 7461
mp 7407 1766 7462
intro 7463
dne 7464
refl 17
law 7466
subst 1921 17 6062 7465 7467
= 7458 4548
imp 1280 5332
imp 7470 89
imp 7471 89
imp 247 7472
imp 7473 89
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
= 5218 2394
imp 7481 89
all 7482
imp 7483 89
+ 2399 267
= 17 7485
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
imp 7484 7490
imp 7491 89
imp 7492 89
imp 3787 7493
imp 7494 89
imp 7495 89
imp 247 7496
imp 7497 89
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 3798 4331
imp 7504 7505
imp 3814 6250
imp 7507 89
imp 7508 89
imp 247 7509
imp 7510 89
imp 7511 89
all 7512
imp 7513 89
imp 7514 89
all 7515
imp 7516 89
imp 3825 104
imp 7517 7518
all 7519
spec 7520 5 1766
spec 7506 1 7521
= 112 268
imp 7523 89
imp 7480 7524
mp 7480 1766 1766
intro 7526
intro 7527
mp 7525 1766 7528
intro 7529
dne 7530
mp 7480 7522 7531
mp 1308 1766 1766
intro 7533
intro 7534
mp 7407 1766 7535
intro 7536
dne 7537
mp 1308 7532 7538
refl 268
law 7540
subst 7469 5 1 7539 7541
subst 7459 6062 17 7468 7542
mp 7523 1766 1766
intro 7544
intro 7545
mp 7525 1766 7546
intro 7547
dne 7548
subst 2904 268 17 7543 7549
mp 2359 1766 7550
intro 7551
gen 7552
mp 7410 7457 7553
intro 7554
dne 7555
mp 37 1766 7556
intro 7557
gen 7558
mp 7359 7404 7559
intro 7560
dne 7561
intro 7562
intro 7563
gen 7564
gen 7565
intro 7566
gen 7567
mp 7311 7353 7568
gen 7569
mp 1084 7267 7570
intro 7571
imp 7359 89
= 112 6062
imp 7574 89
imp 1308 7575
imp 7576 89
imp 7577 89
all 7578
imp 7579 89
* 635 17
s 7581
= 7 7582
imp 7583 89
all 7584
imp 7585 89
* 1 7582
+ 7587 5
= 112 7588
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
imp 7586 7593
imp 7594 89
imp 7595 89
all 7596
= 267 259
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
imp 257 7602
imp 7603 89
imp 7604 89
all 7605
imp 7606 89
all 7607
spec 408 5 1766
spec 7608 1 7609
spec 406 112 7610
= 127 4548
imp 7612 89
imp 3798 7613
imp 7614 89
imp 7615 89
all 7616
imp 7617 89
spec 7616 1 1766
= 127 240
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
imp 238 7624
imp 7625 89
= 584 259
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
imp 257 7631
imp 7632 89
= 584 1092
imp 7634 89
all 7635
imp 7636 89
imp 7637 89
imp 1091 7638
imp 7639 89
imp 7633 7640
imp 1165 7641
all 7642
all 7643
= 169 1170
imp 7645 89
all 7646
imp 7647 89
+ 1175 17
= 127 7649
imp 7650 89
all 7651
imp 7652 89
imp 7653 89
imp 7648 7654
imp 7655 89
imp 7656 89
imp 7644 7657
imp 7658 89
imp 7659 89
imp 7626 7660
imp 7661 89
imp 7662 89
all 7663
imp 7664 89
spec 1306 17 1766
= 232 4189
imp 7667 89
all 7668
imp 7669 89
* 1 4189
+ 7671 51
= 112 7672
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
imp 7670 7677
imp 7678 89
* 271 127
s 7680
= 999 7681
imp 7682 89
all 7683
imp 7684 89
* 1 7681
+ 7686 997
= 267 7687
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
imp 7685 7692
imp 7693 89
imp 819 7694
imp 996 7695
all 7696
all 7697
imp 7698 7596
imp 7699 89
imp 7700 89
imp 7679 7701
imp 7702 89
spec 7663 5 1766
mp 7679 1766 1766
= 737 2392
imp 7706 89
all 7707
imp 7708 89
= 7 456
imp 7710 89
all 7711
imp 7712 89
* 1 456
+ 7714 5
= 584 7715
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
imp 7713 7720
imp 7721 89
s 371
* 7723 267
s 7724
= 1087 7725
imp 7726 89
all 7727
imp 7728 89
* 1 7725
+ 7730 1085
= 584 7731
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
imp 7729 7736
imp 7737 89
imp 7722 7738
imp 7709 7739
* 271 584
s 7741
= 1237 7742
imp 7743 89
all 7744
imp 7745 89
* 1 7742
+ 7747 1235
= 591 7748
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
imp 7746 7753
imp 7754 89
imp 600 7755
imp 4396 7756
all 7757
spec 7758 5 1766
spec 7740 1 7759
= 1842 1281
imp 7761 89
all 7762
imp 7763 89
= 737 762
imp 7765 89
all 7766
imp 7767 89
= 2085 5
imp 7769 89
all 7770
imp 7771 89
imp 7772 4042
imp 7768 7773
= 634 17
imp 7775 89
all 7776
imp 7777 89
= 634 5
imp 7779 89
all 7780
imp 7781 89
imp 108 7782
imp 7778 7783
all 7784
spec 125 6 1766
spec 7785 584 7786
spec 7774 861 7787
mp 996 7788 1766
spec 102 584 1766
mp 7764 7789 7790
mp 4513 7760 7791
mp 819 7792 1766
intro 7793
intro 7794
gen 7795
gen 7796
mp 7698 1766 7797
mp 7595 7798 1766
intro 7799
mp 7700 7705 7800
intro 7801
mp 7703 7704 7802
intro 7803
mp 7665 7666 7804
intro 7805
mp 1308 1766 7806
* 4520 17
s 7808
= 924 7809
imp 7810 89
all 7811
imp 7812 89
* 1 7809
+ 7814 922
= 112 7815
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
imp 7813 7820
imp 7821 89
= 634 7809
imp 7823 89
all 7824
imp 7825 89
+ 7814 127
= 112 7827
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
imp 7826 7832
imp 7833 89
* 4455 112
s 7835
= 5218 7836
imp 7837 89
all 7838
imp 7839 89
* 1 7836
+ 7841 267
= 127 7842
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
imp 7840 7847
imp 7848 89
= 7 7836
imp 7850 89
all 7851
imp 7852 89
+ 7841 5
= 127 7854
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
imp 7853 7859
imp 7860 89
imp 7861 2904
imp 7849 7862
* 4400 127
s 7864
= 169 7865
imp 7866 89
all 7867
imp 7868 89
* 1 7865
+ 7870 17
= 267 7871
imp 7872 89
all 7873
imp 7874 89
imp 7875 89
imp 7869 7876
imp 7877 89
= 7 7865
imp 7879 89
all 7880
imp 7881 89
+ 7870 5
= 267 7883
imp 7884 89
all 7885
imp 7886 89
imp 7887 89
imp 7882 7888
imp 7889 89
imp 7890 104
imp 7878 7891
all 7892
= 169 456
imp 7894 89
all 7895
imp 7896 89
+ 7714 17
= 584 7898
imp 7899 89
all 7900
imp 7901 89
imp 7902 89
imp 7897 7903
imp 7904 89
imp 7722 104
imp 7905 7906
all 7907
all 7908
= 591 534
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
imp 532 7914
imp 7915 89
= 591 689
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
imp 688 7921
imp 7922 89
imp 7923 104
imp 7916 7924
all 7925
all 7926
all 7927
spec 702 17 1766
spec 7928 5 7929
spec 7909 633 7930
spec 7893 112 7931
spec 7863 6062 7932
mp 7834 7933 1766
= 5218 635
imp 7935 89
all 7936
imp 7937 89
= 5229 861
imp 7939 89
all 7940
imp 7941 89
* 861 112
s 7943
= 7 7944
imp 7945 89
all 7946
imp 7947 89
* 1 7944
+ 7949 5
= 127 7950
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
imp 7948 7955
imp 7956 89
= 832 7836
imp 7958 89
all 7959
imp 7960 89
+ 7841 830
= 127 7962
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
imp 7961 7967
imp 7968 89
imp 7957 7969
imp 7942 7970
imp 4513 7695
all 7972
spec 7973 127 1766
spec 7971 1 7974
spec 92 633 1766
mp 7938 7975 7976
mp 7595 7977 1766
mp 7822 7934 7978
mp 7574 7807 7979
intro 7980
mp 7577 7619 7981
intro 7982
mp 7618 1766 7983
intro 7984
gen 7985
mp 7597 7611 7986
intro 7987
dne 7988
intro 7989
mp 980 1766 1766
intro 7991
intro 7992
mp 982 1766 7993
intro 7994
dne 7995
mp 980 7990 7996
intro 7997
mp 868 1766 1766
intro 7999
intro 8000
mp 982 1766 8001
intro 8002
dne 8003
mp 868 7998 8004
intro 8005
mp 983 1766 1766
intro 8007
intro 8008
mp 985 1766 8009
intro 8010
dne 8011
mp 983 8006 8012
intro 8013
mp 247 1766 1766
intro 8015
intro 8016
mp 985 1766 8017
intro 8018
dne 8019
mp 247 8014 8020
intro 8021
mp 986 8022 1766
mp 7580 1766 8023
intro 8024
gen 8025
mp 988 1766 8026
intro 8027
dne 8028
mp 7573 1766 8029
intro 8030
gen 8031
mp 991 1766 8032
intro 8033
dne 8034
intro 8035
gen 8036
gen 8037
gen 8038
mp 1054 7572 8039
intro 8040
= 5 51
= 17 51
= 634 4189
imp 8044 89
all 8045
imp 8046 89
+ 7671 127
= 112 8048
imp 8049 89
all 8050
imp 8051 89
imp 8052 89
imp 8047 8053
imp 8054 89
= 7 4189
imp 8056 89
all 8057
imp 8058 89
+ 7671 5
= 112 8060
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
imp 8059 8065
imp 8066 89
= 112 1
imp 8067 8068
imp 8055 8069
= 169 4267
imp 8071 89
all 8072
imp 8073 89
* 1 4267
+ 8075 17
= 127 8076
imp 8077 89
all 8078
imp 8079 89
imp 8080 89
imp 8074 8081
imp 8082 89
= 7 4267
imp 8084 89
all 8085
imp 8086 89
+ 8075 5
= 127 8088
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
imp 8087 8093
imp 8094 89
imp 8095 104
imp 8083 8096
all 8097
= 584 534
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
imp 532 8103
imp 8104 89
= 584 689
imp 8106 89
all 8107
imp 8108 89
imp 8109 89
imp 688 8110
imp 8111 89
imp 8112 104
imp 8105 8113
all 8114
all 8115
all 8116
spec 702 5 1766
spec 8117 1 8118
spec 700 0 8119
spec 8098 17 8120
spec 8070 51 8121
mp 952 8122 1766
mp 247 8123 1766
intro 8124
mp 952 1766 1766
intro 8126
intro 8127
mp 954 1766 8128
intro 8129
dne 8130
mp 952 8125 8131
intro 8132
mp 940 1766 1766
intro 8134
intro 8135
mp 954 1766 8136
intro 8137
dne 8138
mp 940 8133 8139
intro 8140
mp 955 1766 1766
intro 8142
intro 8143
mp 957 1766 8144
intro 8145
dne 8146
mp 955 8141 8147
intro 8148
mp 957 1766 8017
intro 8150
dne 8151
mp 247 8149 8152
intro 8153
mp 958 8154 1766
mp 8043 1766 8155
intro 8156
gen 8157
mp 960 1766 8158
intro 8159
dne 8160
mp 8042 1766 8161
intro 8162
gen 8163
mp 963 1766 8164
intro 8165
dne 8166
intro 8167
gen 8168
gen 8169
mp 968 8041 8170
intro 8171
= 1268 112
imp 8173 89
all 8174
imp 8175 89
= 6899 17
spec 8174 59 1766
* 267 69
= 8179 1
* 4254 5
= 8181 1
= 8181 64
refl 6898
law 8184
subst 8183 4244 112 1766 8185
subst 8182 326 17 1766 8186
= 1 8181
* 4254 1
* 267 70
= 8189 8190
* 4291 1
* 584 59
= 8192 8193
all 8194
spec 86 127 1766
spec 8195 5 8196
spec 8191 1 8197
subst 8188 6898 6899 8198 8185
subst 8180 6898 17 8187 8199
mp 8177 8178 8200
intro 8201
mp 8176 1766 8202
intro 8203
gen 8204
mp 329 1766 8205
intro 8206
dne 8207
mp 5859 1766 8208
intro 8209
gen 8210
mp 329 1766 8211
intro 8212
dne 8213
intro 8214
intro 8215
gen 8216
gen 8217
gen 8218
mp 921 8172 8219
intro 8220
imp 992 89
all 8222
imp 8223 89
imp 906 8224
all 8225
imp 964 89
all 8227
imp 8228 89
ind 906
spec 8227 51 1766
spec 302 1 1766
mp 302 8231 8232
intro 8233
mp 8229 8230 8234
imp 7305 89
all 8236
imp 8237 89
spec 8236 1364 1766
* 112 584
s 8240
+ 8241 1
= 8242 4522
imp 8243 89
all 8244
imp 8245 89
+ 4527 8240
= 17 8247
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
imp 8246 8252
imp 8253 89
imp 8254 89
imp 7270 8255
imp 8256 89
imp 8257 89
imp 247 8258
imp 8259 89
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
imp 1042 8266
* 112 591
s 8268
+ 8269 1
= 8270 874
imp 8271 89
all 8272
imp 8273 89
+ 879 8268
= 17 8275
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
imp 8274 8280
imp 8281 89
imp 8282 89
imp 6549 8283
imp 8284 89
imp 8285 89
imp 247 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 1114 8294
all 8295
spec 902 17 1766
spec 8296 5 8297
spec 8267 1 8298
mp 860 8299 1766
mp 899 8239 8300
intro 8301
mp 8238 1766 8302
intro 8303
gen 8304
mp 905 1766 8305
intro 8306
dne 8307
intro 8308
gen 8309
mp 8226 8235 8310
gen 8311
mp 908 8221 8312
intro 8313
* 127 584
s 8315
+ 8316 1
= 8317 4522
imp 8318 89
all 8319
imp 8320 89
+ 4527 8315
= 17 8322
imp 8323 89
all 8324
imp 8325 89
imp 8326 89
imp 8321 8327
imp 8328 89
imp 8329 89
imp 7270 8330
imp 8331 89
imp 8332 89
imp 247 8333
imp 8334 89
imp 8335 89
all 8336
imp 8337 89
imp 8338 89
all 8339
imp 8340 89
* 267 591
s 8342
+ 8343 1
= 8344 4457
imp 8345 89
all 8346
imp 8347 89
+ 4462 8342
= 17 8349
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
imp 8348 8354
imp 8355 89
imp 8356 89
imp 7362 8357
imp 8358 89
imp 8359 89
imp 247 8360
imp 8361 89
imp 8362 89
all 8363
imp 8364 89
imp 8365 89
all 8366
imp 8367 89
= 7 453
imp 8369 89
all 8370
imp 8371 89
* 1 453
+ 8373 5
= 584 8374
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
imp 8372 8379
imp 8380 89
imp 8381 266
imp 4451 8382
all 8383
all 8384
imp 8385 89
imp 8356 8386
imp 8387 89
imp 8388 89
all 8389
imp 8390 89
imp 8391 89
all 8392
imp 600 266
imp 4396 8394
all 8395
all 8396
imp 8397 89
imp 4415 8398
imp 8399 89
imp 8400 89
all 8401
imp 8402 89
imp 8403 89
all 8404
imp 8405 89
= 795 764
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
imp 761 8411
imp 8412 89
imp 8413 266
imp 755 8414
all 8415
all 8416
imp 8417 89
imp 751 8418
imp 8419 89
imp 8420 89
all 8421
imp 8422 89
imp 8423 89
all 8424
imp 8425 89
all 8426
all 8427
spec 787 5 1766
spec 8428 1 8429
spec 785 371 8430
spec 8406 4995 8431
* 584 762
s 8433
+ 8434 1
= 8435 4402
imp 8436 89
all 8437
imp 8438 89
+ 4407 8433
= 17 8440
imp 8441 89
all 8442
imp 8443 89
imp 8444 89
imp 8439 8445
imp 8446 89
imp 8447 89
imp 7437 8448
imp 8449 89
imp 8450 89
imp 247 8451
imp 8452 89
imp 8453 89
all 8454
imp 8455 89
imp 8456 89
all 8457
imp 8458 89
imp 5672 1616
all 8460
all 8461
* 591 795
s 8463
+ 8464 1
= 8465 5678
imp 8466 89
all 8467
imp 8468 89
+ 5683 8463
= 17 8470
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
imp 8469 8475
imp 8476 89
imp 8477 89
imp 8462 8478
imp 8479 89
imp 8480 89
imp 247 8481
imp 8482 89
imp 8483 89
all 8484
imp 8485 89
imp 8486 89
all 8487
imp 8488 89
= 112 240
imp 8490 89
all 8491
imp 8492 89
imp 8493 89
imp 238 8494
imp 8495 89
= 267 1242
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
imp 1241 8501
imp 8502 89
imp 7604 8503
imp 4396 8504
all 8505
all 8506
= 112 8440
imp 8508 89
all 8509
imp 8510 89
imp 8511 89
imp 8439 8512
imp 8513 89
imp 8514 89
imp 8507 8515
imp 8516 89
imp 8517 89
imp 8496 8518
imp 8519 89
imp 8520 89
all 8521
imp 8522 89
spec 8487 5 1766
spec 8521 1 1766
= 232 4267
imp 8526 89
all 8527
imp 8528 89
+ 8075 51
= 127 8530
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
imp 8529 8535
imp 8536 89
= 304 861
imp 8538 89
all 8539
imp 8540 89
= 304 1281
imp 8542 89
all 8543
imp 8544 89
* 51 127
s 8546
= 7 8547
imp 8548 89
all 8549
imp 8550 89
* 1 8547
+ 8552 5
= 267 8553
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
imp 8551 8558
imp 8559 89
imp 8560 8067
imp 8545 8561
spec 8384 0 1766
spec 8562 51 8563
spec 308 267 1766
mp 8541 8564 8565
mp 8537 8566 1766
mp 247 1766 8567
= 5 591
imp 8569 89
* 271 267
s 8571
= 1087 8572
imp 8573 89
all 8574
imp 8575 89
* 1 8572
+ 8577 1085
= 584 8578
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
imp 8576 8583
imp 8584 89
+ 271 1
= 8586 2392
imp 8587 89
all 8588
imp 8589 89
+ 7723 1
= 8591 2488
imp 8592 89
all 8593
imp 8594 89
* 7723 584
s 8596
= 7 8597
imp 8598 89
all 8599
imp 8600 89
* 1 8597
+ 8602 5
= 591 8603
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
imp 8601 8608
imp 8609 89
* 7723 127
s 8611
= 7 8612
imp 8613 89
all 8614
imp 8615 89
* 1 8612
+ 8617 5
= 267 8618
imp 8619 89
all 8620
imp 8621 89
imp 8622 89
imp 8616 8623
imp 8624 89
imp 8610 8625
imp 8595 8626
* 1 762
imp 771 8381
imp 5672 8629
all 8630
spec 8631 6 1766
spec 8627 8628 8632
= 8591 6
imp 8634 89
all 8635
imp 8636 89
imp 4042 8637
spec 175 6 1766
spec 8638 591 8639
mp 1165 8640 1766
mp 8590 8633 8641
= 737 795
imp 8643 89
all 8644
imp 8645 89
* 371 584
s 8647
= 7 8648
imp 8649 89
all 8650
imp 8651 89
* 1 8648
+ 8653 5
= 591 8654
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
imp 8652 8659
imp 8660 89
= 1237 8597
imp 8662 89
all 8663
imp 8664 89
+ 8602 1235
= 591 8666
imp 8667 89
all 8668
imp 8669 89
imp 8670 89
imp 8665 8671
imp 8672 89
imp 8661 8673
imp 8646 8674
* 271 591
s 8676
= 1603 8677
imp 8678 89
all 8679
imp 8680 89
* 1 8677
+ 8682 1601
= 762 8683
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
imp 8681 8688
imp 8689 89
imp 771 8690
imp 2388 8691
all 8692
spec 8693 5 1766
spec 8675 1 8694
mp 1165 8695 1766
all 8631
imp 5712 805
all 8698
all 8699
= 737 2488
imp 8701 89
all 8702
imp 8703 89
imp 696 8661
imp 8704 8705
imp 8700 8706
s 1848
= 169 8708
imp 8709 89
all 8710
imp 8711 89
* 168 795
s 8713
= 7 8714
imp 8715 89
all 8716
imp 8717 89
* 1 8714
+ 8719 5
= 1234 8720
imp 8721 89
all 8722
imp 8723 89
imp 8724 89
imp 8718 8725
imp 8726 89
imp 8727 771
imp 8712 8728
all 8729
all 8730
imp 8381 771
imp 5672 8732
imp 8731 8733
all 8734
* 168 1234
s 8736
= 7 8737
imp 8738 89
all 8739
imp 8740 89
* 1 8737
+ 8742 5
= 1600 8743
imp 8744 89
all 8745
imp 8746 89
imp 8747 89
imp 8741 8748
imp 8749 89
imp 8750 804
imp 583 8751
all 8752
all 8753
imp 600 804
imp 812 8755
imp 8754 8756
all 8757
all 8758
* 168 1600
s 8760
= 7 8761
imp 8762 89
all 8763
imp 8764 89
* 1 8761
+ 8766 5
= 1848 8767
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
imp 8765 8772
imp 8773 89
= 1234 593
imp 8775 89
all 8776
imp 8777 89
imp 8778 89
imp 590 8779
imp 8780 89
imp 8774 8781
imp 583 8782
all 8783
all 8784
= 762 715
imp 8786 89
all 8787
imp 8788 89
imp 8789 89
imp 713 8790
imp 8791 89
imp 8792 8727
imp 812 8793
imp 8785 8794
all 8795
all 8796
all 8797
* 168 1848
s 8799
= 7 8800
imp 8801 89
all 8802
imp 8803 89
* 1 8800
+ 8805 5
= 2093 8806
imp 8807 89
all 8808
imp 8809 89
imp 8810 89
imp 8804 8811
imp 8812 89
imp 8813 600
imp 583 8814
all 8815
all 8816
imp 819 8750
imp 812 8818
imp 8817 8819
all 8820
all 8821
all 8822
all 8823
= 2197 797
imp 8825 89
all 8826
imp 8827 89
imp 8828 89
imp 794 8829
imp 8830 89
imp 8831 600
imp 583 8832
all 8833
all 8834
= 1848 593
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
imp 590 8840
imp 8841 89
imp 819 8842
imp 812 8843
imp 8835 8844
all 8845
all 8846
all 8847
all 8848
all 8849
spec 828 267 1766
spec 8850 127 8851
spec 8824 112 8852
spec 8798 17 8853
spec 8759 1281 8854
spec 8735 5 8855
spec 8707 1 8856
mp 8697 8857 1766
mp 4451 8858 1766
mp 266 8859 1766
mp 8381 8696 8860
mp 8585 8642 8861
intro 8862
= 25 762
imp 8864 89
all 8865
imp 8866 89
imp 4331 89
imp 8868 4042
imp 121 8869
spec 210 5 1766
spec 8870 591 8871
spec 4897 591 4898
mp 4451 8873 1766
mp 8867 8872 8874
mp 8570 8875 1766
mp 1165 8863 8876
mp 1099 1766 8877
intro 8878
* 17 1234
s 8880
+ 8881 1
s 6
* 8883 127
s 8884
= 8882 8885
imp 8886 89
all 8887
imp 8888 89
* 1 8885
+ 8890 8880
= 267 8891
imp 8892 89
all 8893
imp 8894 89
imp 8895 89
imp 8889 8896
imp 8897 89
subst 1509 5 591 1766 3298
* 5716 127
s 8900
= 1237 8901
imp 8902 89
all 8903
imp 8904 89
* 1 8901
+ 8906 1235
= 267 8907
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
imp 8905 8912
imp 8913 89
* 2392 112
s 8915
= 7 8916
imp 8917 89
all 8918
imp 8919 89
* 1 8916
+ 8921 5
= 127 8922
imp 8923 89
all 8924
imp 8925 89
imp 8926 89
imp 8920 8927
imp 8928 89
= 5243 8916
imp 8930 89
all 8931
imp 8932 89
+ 8921 591
= 127 8934
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
imp 8933 8939
imp 8940 89
+ 2392 1
* 2488 127
s 8943
= 8942 8944
imp 8945 89
all 8946
imp 8947 89
* 1 8944
+ 8949 762
= 267 8950
imp 8951 89
all 8952
imp 8953 89
imp 8954 89
imp 8948 8955
imp 8956 89
= 7 8944
imp 8958 89
all 8959
imp 8960 89
+ 8949 5
= 267 8962
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
imp 8961 8967
imp 8968 89
= 591 1
imp 8969 8970
imp 8957 8971
* 2574 267
s 8973
= 169 8974
imp 8975 89
all 8976
imp 8977 89
* 1 8974
+ 8979 17
= 584 8980
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
imp 8978 8985
imp 8986 89
= 7 8974
imp 8988 89
all 8989
imp 8990 89
+ 8979 5
= 584 8992
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
imp 8991 8997
imp 8998 89
imp 8999 104
imp 8987 9000
all 9001
= 169 8648
imp 9003 89
all 9004
imp 9005 89
+ 8653 17
= 591 9007
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
imp 9006 9012
imp 9013 89
imp 8661 104
imp 9014 9015
all 9016
all 9017
= 762 534
imp 9019 89
all 9020
imp 9021 89
imp 9022 89
imp 532 9023
imp 9024 89
= 762 689
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
imp 688 9030
imp 9031 89
imp 9032 104
imp 9025 9033
all 9034
all 9035
all 9036
spec 702 112 1766
spec 9037 17 9038
spec 9018 591 9039
spec 9002 584 9040
spec 8972 1 9041
* 2392 267
s 9043
= 5243 9044
imp 9045 89
all 9046
imp 9047 89
* 1 9044
+ 9049 591
= 584 9050
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
imp 9048 9055
imp 9056 89
= 8942 2392
imp 9058 89
all 9059
imp 9060 89
+ 2488 1
= 9062 2488
imp 9063 89
all 9064
imp 9065 89
* 2488 584
s 9067
= 7 9068
imp 9069 89
all 9070
imp 9071 89
* 1 9068
+ 9073 5
= 591 9074
imp 9075 89
all 9076
imp 9077 89
imp 9078 89
imp 9072 9079
imp 9080 89
imp 9081 8969
imp 9066 9082
spec 8631 591 1766
spec 9083 584 9084
spec 92 1281 1766
mp 9061 9085 9086
mp 9057 9087 1766
mp 8941 9042 9088
= 169 497
imp 9090 89
all 9091
imp 9092 89
* 1 497
+ 9094 17
= 267 9095
imp 9096 89
all 9097
imp 9098 89
imp 9099 89
imp 9093 9100
imp 9101 89
subst 9102 5 591 1766 1766
mp 8929 9089 9103
subst 8914 584 1 9104 1766
subst 8898 591 5 8899 9105
mp 1099 1766 9106
intro 9107
mp 8570 8879 9108
intro 9109
dne 9110
intro 9111
intro 9112
gen 9113
gen 9114
mp 7362 1766 9115
mp 8356 9116 1766
intro 9117
mp 8359 8568 9118
intro 9119
mp 8362 8525 9120
intro 9121
mp 8523 8524 9122
intro 9123
intro 9124
mp 8385 1766 1766
intro 9126
intro 9127
mp 8387 1766 9128
intro 9129
dne 9130
mp 8385 9125 9131
intro 9132
mp 8356 1766 1766
intro 9134
intro 9135
mp 8387 1766 9136
intro 9137
dne 9138
mp 8356 9133 9139
intro 9140
mp 8388 9141 1766
mp 8489 1766 9142
intro 9143
gen 9144
mp 8390 1766 9145
intro 9146
dne 9147
mp 8459 1766 9148
intro 9149
gen 9150
mp 8393 8432 9151
intro 9152
dne 9153
intro 9154
mp 751 1766 1766
intro 9156
intro 9157
mp 850 1766 9158
intro 9159
dne 9160
mp 751 9155 9161
intro 9162
mp 848 1766 1766
intro 9164
intro 9165
mp 850 1766 9166
intro 9167
dne 9168
mp 848 9163 9169
intro 9170
mp 851 1766 1766
intro 9172
intro 9173
mp 853 1766 9174
intro 9175
dne 9176
mp 851 9171 9177
intro 9178
mp 853 1766 8017
intro 9180
dne 9181
mp 247 9179 9182
intro 9183
mp 854 9184 1766
mp 8368 1766 9185
intro 9186
gen 9187
mp 856 1766 9188
intro 9189
dne 9190
mp 8341 1766 9191
intro 9192
gen 9193
mp 859 1766 9194
intro 9195
dne 9196
intro 9197
gen 9198
gen 9199
gen 9200
mp 903 8314 9201
intro 9202
* 371 591
s 9204
= 7 9205
imp 9206 89
all 9207
imp 9208 89
* 1 9205
+ 9210 5
= 762 9211
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
imp 9209 9216
imp 9217 89
imp 9218 89
all 9219
imp 804 89
all 9221
imp 9222 89
= 1234 259
imp 9224 89
all 9225
imp 9226 89
imp 9227 89
imp 257 9228
imp 9229 89
imp 9230 89
all 9231
imp 9232 89
all 9233
spec 408 584 1766
spec 9234 267 9235
spec 9223 5 9236
= 169 9205
imp 9238 89
all 9239
imp 9240 89
+ 9210 17
= 762 9242
imp 9243 89
all 9244
imp 9245 89
imp 9246 89
imp 9241 9247
imp 9248 89
* 633 762
s 9250
= 7 9251
imp 9252 89
all 9253
imp 9254 89
* 1 9251
+ 9256 5
= 795 9257
imp 9258 89
all 9259
imp 9260 89
imp 9261 89
imp 9255 9262
imp 9263 89
* 633 584
s 9265
= 169 9266
imp 9267 89
all 9268
imp 9269 89
* 1 9266
+ 9271 17
= 591 9272
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
imp 9270 9277
imp 9278 89
= 7 9266
imp 9280 89
all 9281
imp 9282 89
+ 9271 5
= 591 9284
imp 9285 89
all 9286
imp 9287 89
imp 9288 89
imp 9283 9289
imp 9290 89
imp 9291 104
imp 9279 9292
* 635 591
s 9294
= 169 9295
imp 9296 89
all 9297
imp 9298 89
* 1 9295
+ 9300 17
= 762 9301
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
imp 9299 9306
imp 9307 89
= 7 9295
imp 9309 89
all 9310
imp 9311 89
+ 9300 5
= 762 9313
imp 9314 89
all 9315
imp 9316 89
imp 9317 89
imp 9312 9318
imp 9319 89
imp 9320 104
imp 9308 9321
all 9322
* 371 762
s 9324
= 169 9325
imp 9326 89
all 9327
imp 9328 89
* 1 9325
+ 9330 17
= 795 9331
imp 9332 89
all 9333
imp 9334 89
imp 9335 89
imp 9329 9336
imp 9337 89
= 7 9325
imp 9339 89
all 9340
imp 9341 89
+ 9330 5
= 795 9343
imp 9344 89
all 9345
imp 9346 89
imp 9347 89
imp 9342 9348
imp 9349 89
imp 9350 104
imp 9338 9351
all 9352
all 9353
= 1234 534
imp 9355 89
all 9356
imp 9357 89
imp 9358 89
imp 532 9359
imp 9360 89
= 1234 689
imp 9362 89
all 9363
imp 9364 89
imp 9365 89
imp 688 9366
imp 9367 89
imp 9368 104
imp 9361 9369
all 9370
all 9371
all 9372
spec 702 267 1766
spec 9373 127 9374
spec 9354 17 9375
spec 9323 1 9376
spec 9293 5 9377
= 737 127
imp 9379 89
all 9380
imp 9381 89
= 634 267
imp 9383 89
all 9384
imp 9385 89
imp 9264 9291
imp 9386 9387
imp 755 8728
all 9389
spec 9390 17 1766
spec 9388 1 9391
mp 9382 9392 1766
mp 9218 9393 1766
mp 7722 9378 9394
mp 7905 9395 1766
subst 9264 1 5 9396 1766
mp 9249 1766 9397
intro 9398
gen 9399
mp 9220 9237 9400
intro 9401
dne 9402
intro 9403
intro 9404
intro 9405
gen 9406
gen 9407
gen 9408
gen 9409
gen 9410
gen 9411
gen 9412
mp 829 9203 9413
intro 9414
imp 436 356
imp 317 9416
all 9417
+ 267 17
+ 9419 1
= 9420 5
imp 9421 89
all 9422
imp 9423 89
imp 9424 89
imp 9418 9425
imp 9426 89
imp 9427 89
imp 317 9428
imp 9429 89
imp 9430 89
all 9431
+ 584 112
+ 9433 1
= 9434 5
imp 9435 89
all 9436
imp 9437 89
imp 9438 89
imp 359 9439
imp 9440 89
imp 9441 89
imp 317 9442
imp 9443 89
imp 9444 89
all 9445
imp 9446 89
spec 369 113 1766
spec 9447 5 9448
imp 804 266
imp 996 9450
all 9451
all 9452
imp 9453 89
imp 1066 9454
imp 9455 89
imp 9456 89
all 9457
imp 9458 89
imp 9459 89
all 9460
imp 9461 89
imp 771 722
imp 755 9463
all 9464
all 9465
imp 9466 89
all 9467
imp 2903 356
imp 317 9469
all 9470
= 1592 5
imp 9472 89
all 9473
imp 9474 89
imp 804 722
imp 996 9476
all 9477
all 9478
imp 9479 89
all 9480
imp 9481 89
imp 9475 9482
imp 9471 9483
imp 317 9484
imp 8727 722
imp 583 9486
all 9487
all 9488
imp 9489 89
all 9490
imp 9491 89
imp 2999 9492
imp 359 9493
imp 317 9494
all 9495
= 1600 593
imp 9497 89
all 9498
imp 9499 89
imp 9500 89
imp 590 9501
imp 9502 89
imp 9503 722
imp 583 9504
all 9505
all 9506
imp 9507 89
all 9508
imp 9509 89
imp 7772 9510
imp 359 9511
imp 317 9512
all 9513
all 9514
spec 735 127 1766
spec 9515 112 9516
spec 9496 17 9517
spec 9485 1 9518
mp 317 9519 1766
mp 9418 9520 1766
= 1329 9419
imp 9522 89
all 9523
imp 9524 89
= 1592 9433
imp 9526 89
all 9527
imp 9528 89
imp 9438 9475
imp 9529 9530
imp 108 2999
imp 2963 9532
all 9533
spec 125 127 1766
spec 9534 7027 9535
spec 9531 1 9536
= 7027 7027
spec 9523 5 1766
refl 7027
law 9540
mp 9538 9539 9541
intro 9542
mp 9525 9537 9543
mp 9424 9544 1766
mp 2000 9521 9545
= 5218 1170
imp 9547 89
all 9548
imp 9549 89
+ 1175 267
= 17 9551
imp 9552 89
all 9553
imp 9554 89
imp 9555 89
imp 9550 9556
imp 9557 89
imp 8727 266
imp 1165 9559
all 9560
all 9561
imp 9562 89
imp 9558 9563
imp 9564 89
imp 9565 89
all 9566
imp 9567 89
imp 9568 89
all 9569
imp 9570 89
s 4925
= 634 9572
imp 9573 89
all 9574
imp 9575 89
* 1 9572
+ 9577 127
= 5 9578
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
imp 9576 9583
imp 9584 89
= 127 8374
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
imp 8372 9590
imp 9591 89
= 112 8374
imp 9593 89
all 9594
imp 9595 89
imp 9596 89
imp 8372 9597
imp 9598 89
imp 9592 9599
imp 996 9600
all 9601
all 9602
imp 9603 89
imp 9585 9604
imp 9605 89
imp 9606 89
all 9607
imp 2903 488
imp 317 9609
all 9610
= 8 584
imp 9612 89
all 9613
imp 9614 89
imp 9615 569
imp 317 9616
all 9617
* 861 127
s 9619
= 169 9620
imp 9621 89
all 9622
imp 9623 89
* 1 9620
+ 9625 17
= 5 9626
imp 9627 89
all 9628
imp 9629 89
imp 9630 89
imp 9624 9631
imp 9632 89
= 267 593
imp 9634 89
all 9635
imp 9636 89
imp 9637 89
imp 590 9638
imp 9639 89
imp 9640 607
imp 1165 9641
all 9642
all 9643
imp 9644 89
imp 9633 9645
imp 9646 89
imp 9647 89
all 9648
imp 9649 89
imp 352 9650
imp 9618 9651
imp 565 9652
imp 352 440
imp 317 9654
all 9655
= 5 7898
imp 9657 89
all 9658
imp 9659 89
imp 9660 89
imp 7897 9661
imp 9662 89
= 584 764
imp 9664 89
all 9665
imp 9666 89
imp 9667 89
imp 761 9668
imp 9669 89
= 112 764
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
imp 761 9675
imp 9676 89
imp 9670 9677
imp 583 9678
all 9679
all 9680
imp 9681 89
imp 9663 9682
imp 9683 89
imp 9684 89
all 9685
imp 9686 89
imp 436 9687
imp 9656 9688
imp 432 9689
all 9690
spec 623 1 1766
spec 622 5 9692
spec 9691 112 9693
spec 9653 17 9694
mp 313 9695 1766
mp 9611 9696 1766
= 9434 17
imp 9698 89
all 9699
imp 9700 89
= 113 9433
imp 9702 89
all 9703
imp 9704 89
+ 591 127
= 128 9706
imp 9707 89
all 9708
imp 9709 89
+ 9706 1
= 9711 5
imp 9712 89
all 9713
imp 9714 89
imp 9715 707
imp 9710 9716
imp 108 2000
imp 3172 9718
all 9719
spec 125 17 1766
spec 9720 9419 9721
spec 9717 5 9722
+ 17 267
= 9724 9419
spec 9703 267 1766
spec 6979 267 6980
mp 9725 9726 9727
intro 9728
mp 9705 9723 9729
mp 9701 9730 1766
mp 117 9697 9731
= 5229 1283
imp 9733 89
all 9734
imp 9735 89
+ 1288 584
= 17 9737
imp 9738 89
all 9739
imp 9740 89
imp 9741 89
imp 9736 9742
imp 9743 89
imp 8750 266
imp 1277 9745
all 9746
all 9747
imp 9748 89
imp 9744 9749
imp 9750 89
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
all 9755
imp 9756 89
spec 9755 1 1766
imp 804 9599
imp 996 9759
all 9760
all 9761
imp 9762 89
imp 9585 9763
imp 9764 89
spec 9566 17 1766
mp 9585 1766 1766
= 267 8654
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
imp 8652 9772
imp 9773 89
= 127 8654
imp 9775 89
all 9776
imp 9777 89
imp 9778 89
imp 8652 9779
imp 9780 89
imp 9774 9781
imp 7768 9782
= 267 764
imp 9784 89
all 9785
imp 9786 89
imp 9787 89
imp 761 9788
imp 9789 89
imp 9670 9790
imp 1277 9791
all 9792
spec 9793 5 1766
spec 9783 1 9794
mp 996 9795 1766
* 371 795
s 9797
= 7 9798
imp 9799 89
all 9800
imp 9801 89
* 1 9798
+ 9803 5
= 1234 9804
imp 9805 89
all 9806
imp 9807 89
imp 9808 89
imp 9802 9809
imp 9810 89
imp 9811 9774
imp 7768 9812
imp 8750 9670
imp 1277 9814
all 9815
spec 9816 5 1766
spec 9813 1 9817
mp 996 9818 1766
mp 804 9819 1766
mp 9592 9796 9820
intro 9821
intro 9822
gen 9823
gen 9824
mp 9762 9767 9825
intro 9826
mp 9765 9766 9827
intro 9828
mp 9568 9758 9829
intro 9830
intro 9831
mp 9603 1766 1766
intro 9833
intro 9834
mp 9605 1766 9835
intro 9836
dne 9837
mp 9603 9832 9838
intro 9839
intro 9767
intro 9841
mp 9605 1766 9842
intro 9843
dne 9844
mp 9585 9840 9845
intro 9846
mp 9606 9847 1766
mp 9757 1766 9848
intro 9849
gen 9850
mp 9608 9732 9851
intro 9852
dne 9853
mp 9571 1766 9854
intro 9855
gen 9856
mp 9468 9546 9857
intro 9858
dne 9859
intro 9860
mp 9424 1766 1766
intro 9862
intro 9863
mp 9426 1766 9864
intro 9865
dne 9866
mp 9424 9861 9867
intro 9868
mp 9418 1766 1766
intro 9870
intro 9871
mp 9426 1766 9872
intro 9873
dne 9874
mp 9418 9869 9875
intro 9876
mp 9427 1766 1766
intro 9878
intro 9879
mp 9429 1766 9880
intro 9881
dne 9882
mp 9427 9877 9883
intro 9884
mp 317 1766 1766
intro 9886
intro 9887
mp 9429 1766 9888
intro 9889
dne 9890
mp 317 9885 9891
intro 9892
mp 9430 9893 1766
mp 9462 1766 9894
intro 9895
gen 9896
mp 9432 9449 9897
intro 9898
dne 9899
gen 9900
gen 9901
gen 9902
gen 9903
mp 788 9415 9904
intro 9905
= 169 127
imp 9907 89
all 9908
imp 9909 89
imp 771 9599
imp 9910 9911
all 9912
all 9913
imp 9914 89
all 9915
imp 9916 89
imp 352 9917
all 9918
= 25 17
imp 9920 89
all 9921
imp 9922 89
spec 9918 5 1766
spec 92 5 1766
mp 9923 9924 9925
intro 9926
= 169 633
imp 9928 89
all 9929
imp 9930 89
imp 9931 9911
all 9932
all 9933
imp 9934 89
all 9935
imp 9936 89
imp 495 9937
imp 9918 9938
all 9939
= 2 17
imp 9941 89
all 9942
imp 9943 89
imp 251 723
all 9945
all 9946
imp 9947 89
all 9948
imp 9949 89
imp 9944 9950
ind 9918
= 0 259
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
imp 257 9957
imp 9958 89
imp 8381 9959
imp 251 9960
all 9961
all 9962
spec 9948 0 1766
= 169 17
imp 9965 89
all 9966
imp 9967 89
spec 181 5 1766
= 737 0
imp 9970 89
all 9971
imp 9972 89
imp 97 4042
imp 9973 9974
spec 7785 0 7786
spec 9975 5 9976
mp 251 9977 1766
spec 97 5 1766
mp 9944 9978 9979
mp 9968 9969 9980
intro 9981
dne 9982
intro 9983
intro 9984
gen 9985
gen 9986
mp 9963 9964 9987
intro 9988
intro 9989
mp 9951 9952 9990
mp 352 1766 1766
= 169 635
imp 9993 89
all 9994
imp 9995 89
imp 804 607
imp 9996 9997
all 9998
all 9999
imp 10000 89
all 10001
imp 10002 89
imp 8661 89
all 10004
imp 771 89
all 10006
imp 10007 89
= 795 259
imp 10009 89
all 10010
imp 10011 89
imp 10012 89
imp 257 10013
imp 10014 89
imp 10015 89
all 10016
imp 10017 89
all 10018
spec 408 267 1766
spec 10019 127 10020
spec 10008 5 10021
imp 8727 9677
imp 865 10023
all 10024
all 10025
imp 10026 89
all 10027
imp 10028 89
* 633 267
s 10030
= 169 10031
imp 10032 89
all 10033
imp 10034 89
* 1 10031
+ 10036 17
= 5 10037
imp 10038 89
all 10039
imp 10040 89
imp 10041 89
imp 10035 10042
imp 10043 89
imp 9790 9677
imp 755 10045
all 10046
all 10047
imp 10048 89
imp 10044 10049
imp 10050 89
imp 10051 89
all 10052
= 304 267
imp 10054 89
all 10055
imp 10056 89
imp 2903 1954
imp 317 10058
all 10059
* 635 584
s 10061
= 169 10062
imp 10063 89
all 10064
imp 10065 89
* 1 10062
+ 10067 17
= 5 10068
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
imp 10066 10073
imp 10074 89
= 584 797
imp 10076 89
all 10077
imp 10078 89
imp 10079 89
imp 794 10080
imp 10081 89
= 112 797
imp 10083 89
all 10084
imp 10085 89
imp 10086 89
imp 794 10087
imp 10088 89
imp 10082 10089
imp 996 10090
all 10091
all 10092
imp 10093 89
imp 10075 10094
imp 10095 89
imp 10096 89
all 10097
imp 10098 89
imp 2903 10099
imp 10060 10100
imp 10057 10101
= 304 584
imp 10103 89
all 10104
imp 10105 89
imp 352 2308
imp 317 10107
all 10108
= 5 9242
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
imp 9241 10114
imp 10115 89
= 591 8720
imp 10117 89
all 10118
imp 10119 89
imp 10120 89
imp 8718 10121
imp 10122 89
= 112 8720
imp 10124 89
all 10125
imp 10126 89
imp 10127 89
imp 8718 10128
imp 10129 89
imp 10123 10130
imp 583 10131
all 10132
all 10133
imp 10134 89
imp 10116 10135
imp 10136 89
imp 10137 89
all 10138
imp 10139 89
imp 9615 10140
imp 10109 10141
imp 10106 10142
all 10143
= 762 593
imp 10145 89
all 10146
imp 10147 89
imp 10148 89
imp 590 10149
imp 10150 89
imp 10151 607
imp 583 10152
all 10153
all 10154
imp 10155 89
imp 579 10156
imp 10157 89
imp 10158 89
all 10159
imp 10160 89
imp 352 10161
imp 572 10162
imp 565 10163
all 10164
all 10165
spec 623 5 1766
spec 10166 112 10167
spec 10144 17 10168
spec 10102 1 10169
mp 432 10170 1766
= 8 591
imp 10172 89
all 10173
imp 10174 89
imp 10175 1954
imp 317 10176
spec 10177 1 1766
mp 317 10178 1766
= 128 584
imp 10180 89
all 10181
imp 10182 89
= 25 267
imp 10184 89
all 10185
imp 10186 89
imp 2000 108
imp 10187 10188
spec 125 1 1766
spec 124 112 10190
spec 10189 267 10191
mp 436 10192 1766
mp 10183 10193 1766
mp 9615 10179 10194
intro 10195
intro 10196
gen 10197
mp 443 10171 10198
= 1842 127
imp 10200 89
all 10201
imp 10202 89
imp 7772 108
imp 8867 10204
spec 124 584 10190
spec 10205 112 10206
* 633 591
s 10208
= 7 10209
imp 10210 89
all 10211
imp 10212 89
* 1 10209
+ 10214 5
= 762 10215
imp 10216 89
all 10217
imp 10218 89
imp 10219 89
imp 10213 10220
imp 10221 89
= 8 762
imp 10223 89
all 10224
imp 10225 89
imp 10222 10226
= 8 795
imp 10228 89
all 10229
imp 10230 89
imp 804 10231
all 10232
= 8 1234
imp 10234 89
all 10235
imp 10236 89
imp 9230 10237
all 10238
all 10239
spec 628 584 1766
spec 10240 267 10241
spec 10233 17 10242
spec 10227 1 10243
mp 8661 10244 1766
mp 10175 10207 10245
mp 10203 10246 1766
mp 436 10199 10247
imp 8750 10089
imp 4513 10249
all 10250
all 10251
imp 10252 89
all 10253
imp 10254 89
spec 10253 1 1766
= 5 267
imp 10257 89
= 737 591
imp 10259 89
all 10260
imp 10261 89
= 584 9343
imp 10263 89
all 10264
imp 10265 89
imp 10266 89
imp 9342 10267
imp 10268 89
= 127 9343
imp 10270 89
all 10271
imp 10272 89
imp 10273 89
imp 9342 10274
imp 10275 89
imp 10269 10276
imp 10262 10277
= 267 8720
imp 10279 89
all 10280
imp 10281 89
imp 10282 89
imp 8718 10283
imp 10284 89
imp 10123 10285
imp 1165 10286
all 10287
spec 10288 5 1766
spec 10278 1 10289
mp 755 10290 1766
* 371 1234
s 10292
= 7 10293
imp 10294 89
all 10295
imp 10296 89
* 1 10293
+ 10298 5
= 1600 10299
imp 10300 89
all 10301
imp 10302 89
imp 10303 89
imp 10297 10304
imp 10305 89
imp 10306 10269
imp 10262 10307
imp 8774 10123
imp 1165 10309
all 10310
spec 10311 5 1766
spec 10308 1 10312
mp 755 10313 1766
mp 8727 10314 1766
mp 9790 10291 10315
intro 10316
= 25 584
imp 10318 89
all 10319
imp 10320 89
spec 8870 267 8871
spec 4897 267 4898
mp 865 10323 1766
mp 10321 10322 10324
mp 10258 10325 1766
mp 755 10317 10326
mp 9677 1766 10327
intro 10328
* 6 762
s 10330
= 169 10331
imp 10332 89
all 10333
imp 10334 89
* 1 10331
+ 10336 17
= 127 10337
imp 10338 89
all 10339
imp 10340 89
imp 10341 89
imp 10335 10342
imp 10343 89
subst 1509 5 267 1766 3298
* 861 795
s 10346
= 7 10347
imp 10348 89
all 10349
imp 10350 89
* 1 10347
+ 10352 5
= 1234 10353
imp 10354 89
all 10355
imp 10356 89
imp 10357 89
imp 10351 10358
imp 10359 89
* 1281 762
s 10361
= 7 10362
imp 10363 89
all 10364
imp 10365 89
* 1 10362
+ 10367 5
= 127 10368
imp 10369 89
all 10370
imp 10371 89
imp 10372 89
imp 10366 10373
imp 10374 89
= 634 10347
imp 10376 89
all 10377
imp 10378 89
+ 10352 127
= 1234 10380
imp 10381 89
all 10382
imp 10383 89
imp 10384 89
imp 10379 10385
imp 10386 89
* 1281 1234
s 10388
= 5218 10389
imp 10390 89
all 10391
imp 10392 89
* 1 10389
+ 10394 267
= 1600 10395
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
imp 10393 10400
imp 10401 89
= 7 10389
imp 10403 89
all 10404
imp 10405 89
+ 10394 5
= 1600 10407
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
imp 10406 10412
imp 10413 89
imp 10414 2904
imp 10402 10415
* 2392 1600
s 10417
= 169 10418
imp 10419 89
all 10420
imp 10421 89
* 1 10418
+ 10423 17
= 1848 10424
imp 10425 89
all 10426
imp 10427 89
imp 10428 89
imp 10422 10429
imp 10430 89
= 7 10418
imp 10432 89
all 10433
imp 10434 89
+ 10423 5
= 1848 10436
imp 10437 89
all 10438
imp 10439 89
imp 10440 89
imp 10435 10441
imp 10442 89
imp 10443 104
imp 10431 10444
all 10445
* 371 1848
s 10447
= 169 10448
imp 10449 89
all 10450
imp 10451 89
* 1 10448
+ 10453 17
= 2093 10454
imp 10455 89
all 10456
imp 10457 89
imp 10458 89
imp 10452 10459
imp 10460 89
= 7 10448
imp 10462 89
all 10463
imp 10464 89
+ 10453 5
= 2093 10466
imp 10467 89
all 10468
imp 10469 89
imp 10470 89
imp 10465 10471
imp 10472 89
imp 10473 104
imp 10461 10474
all 10475
all 10476
= 2197 534
imp 10478 89
all 10479
imp 10480 89
imp 10481 89
imp 532 10482
imp 10483 89
= 2197 689
imp 10485 89
all 10486
imp 10487 89
imp 10488 89
imp 688 10489
imp 10490 89
imp 10491 104
imp 10484 10492
all 10493
all 10494
all 10495
spec 702 795 1766
spec 10496 762 10497
spec 10477 267 10498
spec 10446 112 10499
spec 10416 1 10500
mp 10387 10501 1766
mp 10360 10502 1766
subst 10375 112 1 10503 1766
intro 10504
* 6 1234
s 10506
= 169 10507
imp 10508 89
all 10509
imp 10510 89
* 1 10507
+ 10512 17
= 1600 10513
imp 10514 89
all 10515
imp 10516 89
imp 10517 89
imp 10511 10518
imp 10519 89
refl 267
law 10521
subst 2309 267 5 10345 10522
subst 10520 5 267 10523 1766
mp 10360 10505 10524
subst 10344 267 5 10345 10525
mp 9677 1766 10526
intro 10527
mp 10258 10329 10528
intro 10529
dne 10530
intro 10531
intro 10532
gen 10533
gen 10534
mp 10026 10256 10535
intro 10536
intro 10537
mp 10048 1766 1766
intro 10539
intro 10540
mp 10050 1766 10541
intro 10542
dne 10543
mp 10048 10538 10544
intro 10545
mp 10044 1766 1766
intro 10547
intro 10548
mp 10050 1766 10549
intro 10550
dne 10551
mp 10044 10546 10552
intro 10553
mp 10051 10554 1766
mp 10255 1766 10555
intro 10556
gen 10557
mp 10053 10248 10558
intro 10559
dne 10560
mp 10029 1766 10561
intro 10562
gen 10563
mp 10005 10022 10564
intro 10565
dne 10566
mp 10003 1766 10567
intro 10568
gen 10569
mp 9916 9992 10570
intro 10571
dne 10572
intro 10573
= 25 168
imp 10575 89
all 10576
imp 10577 89
imp 186 108
imp 10578 10579
spec 124 193 10190
spec 10580 17 10581
spec 102 1 1766
mp 102 10582 10583
mp 495 10584 1766
mp 352 10574 10585
intro 10586
intro 10587
gen 10588
mp 9940 9991 10589
mp 9919 9927 10590
intro 10591
intro 10592
intro 10593
gen 10594
gen 10595
gen 10596
gen 10597
mp 736 9906 10598
intro 10599
+ 542 5
= 10601 267
imp 10602 89
all 10603
imp 10604 89
imp 10605 89
imp 688 10606
imp 10607 89
+ 542 17
= 10609 267
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
imp 532 10614
imp 10615 89
= 737 10031
imp 10617 89
all 10618
imp 10619 89
* 10031 1
+ 10621 112
= 10622 584
imp 10623 89
all 10624
imp 10625 89
imp 10626 89
imp 10620 10627
imp 10628 89
= 7 10031
imp 10630 89
all 10631
imp 10632 89
+ 10621 5
= 10634 584
imp 10635 89
all 10636
imp 10637 89
imp 10638 89
imp 10633 10639
imp 10640 89
imp 10641 4331
imp 10629 10642
* 10062 1
+ 10644 17
= 10645 591
imp 10646 89
all 10647
imp 10648 89
imp 10649 89
imp 10066 10650
imp 10651 89
= 7 10062
imp 10653 89
all 10654
imp 10655 89
+ 10644 5
= 10657 591
imp 10658 89
all 10659
imp 10660 89
imp 10661 89
imp 10656 10662
imp 10663 89
imp 10664 104
imp 10652 10665
all 10666
= 659 762
imp 10668 89
all 10669
imp 10670 89
imp 10671 89
imp 658 10672
imp 10673 89
= 377 762
imp 10675 89
all 10676
imp 10677 89
imp 10678 89
imp 375 10679
imp 10680 89
imp 10681 104
imp 10674 10682
all 10683
all 10684
spec 678 127 1766
spec 10685 252 10686
spec 10667 5 10687
spec 10643 1 10688
+ 10036 5
= 584 10690
imp 10691 89
all 10692
imp 10693 89
imp 10694 89
imp 10633 10695
imp 10696 89
imp 10697 10641
* 586 1
+ 10699 5
= 10700 591
imp 10701 89
all 10702
imp 10703 89
imp 10704 89
imp 590 10705
imp 10706 89
imp 600 10707
all 10708
= 762 259
imp 10710 89
all 10711
imp 10712 89
imp 10713 89
imp 257 10714
imp 10715 89
= 391 762
imp 10717 89
all 10718
imp 10719 89
imp 10720 89
imp 257 10721
imp 10722 89
imp 10716 10723
all 10724
all 10725
spec 683 127 1766
spec 10726 112 10727
spec 10709 17 10728
spec 10698 5 10729
mp 541 10730 1766
mp 10616 10689 10731
spec 10698 1 10729
mp 696 10733 1766
mp 10608 10732 10734
intro 10735
intro 10736
gen 10737
gen 10738
gen 10739
gen 10740
gen 10741
mp 703 10600 10742
intro 10743
mp 257 1766 1766
intro 10745
intro 10746
mp 265 1766 10747
intro 10748
dne 10749
mp 257 1766 10750
mp 263 1766 1766
intro 10752
intro 10753
mp 265 1766 10754
intro 10755
dne 10756
spec 10611 1 1766
* 500 5
+ 10759 17
= 10760 1
refl 127
law 10762
subst 1955 127 259 1766 10763
= 10760 42
= 542 533
spec 66 253 1766
spec 10766 1 10767
refl 391
law 10769
subst 10765 390 258 10768 10770
subst 10761 259 127 10764 10771
mp 392 10758 10772
intro 10773
mp 10613 1766 10774
intro 10775
gen 10776
mp 262 10757 10777
intro 10778
dne 10779
mp 395 10751 10780
intro 10781
intro 10782
gen 10783
gen 10784
gen 10785
gen 10786
mp 684 10744 10787
intro 10788
imp 645 89
all 10790
+ 640 17
= 641 10792
= 5177 6978
imp 10794 2475
= 6957 13
imp 10796 2560
all 10797
spec 46 112 1766
spec 10798 17 10799
spec 10795 640 10800
+ 7581 127
= 10802 1
= 584 1
* 635 1
+ 10805 112
+ 7581 112
= 10806 10807
imp 352 4331
imp 121 10809
spec 214 5 1766
spec 10810 1 10811
= 737 635
imp 10813 89
all 10814
imp 10815 89
= 634 861
imp 10817 89
all 10818
imp 10819 89
+ 1016 112
= 10821 584
+ 10805 127
= 10823 584
imp 10824 204
imp 10822 10825
imp 10820 10826
= 5218 1281
imp 10828 89
all 10829
imp 10830 89
+ 1169 127
= 10832 591
* 861 1
+ 10834 267
= 10835 591
imp 10836 204
imp 10833 10837
imp 10831 10838
all 10839
= 5229 2392
imp 10841 89
all 10842
imp 10843 89
+ 1282 267
= 10845 762
* 1281 1
+ 10847 17
= 10848 762
imp 10849 204
imp 10846 10850
imp 10844 10851
all 10852
all 10853
= 634 2488
imp 10855 89
all 10856
imp 10857 89
+ 2393 112
= 10859 795
* 2392 1
+ 10861 17
= 10862 795
imp 10863 204
imp 10860 10864
imp 10858 10865
all 10866
all 10867
all 10868
= 641 1234
= 644 1234
imp 10871 204
imp 10870 10872
imp 639 10873
all 10874
all 10875
all 10876
all 10877
spec 653 267 1766
spec 10878 127 10879
spec 10869 17 10880
spec 10854 112 10881
spec 10840 1 10882
spec 10827 5 10883
mp 10816 10884 1766
mp 645 10885 1766
mp 642 10886 1766
mp 108 10812 10887
= 5218 861
imp 10889 89
all 10890
imp 10891 89
= 10802 584
= 10806 584
imp 10894 352
imp 10893 10895
imp 10892 10896
= 5229 1281
imp 10898 89
all 10899
imp 10900 89
+ 1169 267
= 10902 591
+ 10834 127
= 10904 591
imp 10905 204
imp 10903 10906
imp 10901 10907
all 10908
= 5243 2392
imp 10910 89
all 10911
imp 10912 89
+ 1282 584
= 10914 762
imp 10915 10850
imp 10913 10916
all 10917
all 10918
spec 10869 112 10880
spec 10919 17 10920
spec 10909 5 10921
spec 10897 1 10922
mp 639 10923 1766
mp 642 10924 1766
mp 645 10925 1766
mp 204 10888 10926
subst 1509 5 1 10927 3298
subst 3622 1 5 10928 4334
refl 10792
law 10930
subst 10808 5 1 10929 10931
= 1 10821
refl 644
law 10934
subst 10933 644 267 1766 10935
subst 10804 644 10792 10932 10936
subst 10803 267 10792 10937 1766
mp 10793 10801 10938
mp 2359 1766 10939
intro 10940
gen 10941
mp 10791 1766 10942
intro 10943
dne 10944
mp 37 1766 10945
intro 10946
gen 10947
mp 662 1766 10948
intro 10949
dne 10950
intro 10951
mp 670 1766 1766
intro 10953
intro 10954
mp 672 1766 10955
intro 10956
dne 10957
mp 670 10952 10958
intro 10959
mp 375 1766 1766
intro 10961
intro 10962
mp 672 1766 10963
intro 10964
dne 10965
mp 375 10960 10966
intro 10967
mp 673 10968 1766
intro 10969
mp 663 1766 1766
intro 10971
intro 10972
mp 665 1766 10973
intro 10974
dne 10975
mp 663 10970 10976
intro 10977
mp 658 1766 1766
intro 10979
intro 10980
mp 665 1766 10981
intro 10982
dne 10983
mp 658 10978 10984
intro 10985
mp 666 10986 1766
intro 10987
intro 10988
gen 10989
gen 10990
gen 10991
gen 10992
mp 679 10789 10993
intro 10994
s 10802
+ 10996 1
= 10997 10802
imp 10998 89
all 10999
imp 11000 89
spec 181 641 1766
+ 10821 1
= 11003 10802
imp 11004 89
all 11005
imp 11006 89
= 10997 10821
imp 11008 89
all 11009
imp 11010 89
+ 7943 267
s 11012
+ 11013 1
+ 5234 127
= 11014 11015
imp 11016 89
all 11017
imp 11018 89
+ 11015 1
= 11020 5
imp 11021 89
all 11022
imp 11023 89
= 11014 5
imp 11025 89
all 11026
imp 11027 89
imp 11024 11028
imp 11019 11029
* 1281 127
+ 11031 584
s 11032
+ 11033 1
= 11034 17
imp 11035 89
all 11036
imp 11037 89
= 11034 5
imp 11039 89
all 11040
imp 11041 89
imp 108 11042
imp 11038 11043
all 11044
s 641
spec 125 11046 1766
spec 11045 644 11047
spec 11030 641 11048
+ 7581 635
+ 11050 1
= 11051 10821
imp 11052 89
all 11053
imp 11054 89
= 10997 11050
imp 11056 89
all 11057
imp 11058 89
+ 7943 861
= 11014 11060
imp 11061 89
all 11062
imp 11063 89
+ 11060 1
= 11065 5
imp 11066 89
all 11067
imp 11068 89
imp 11069 11028
imp 11064 11070
+ 640 633
spec 11045 11072 11047
spec 11071 644 11073
+ 7581 633
+ 11075 1
= 11076 11050
imp 11077 89
all 11078
imp 11079 89
= 10997 11075
imp 11081 89
all 11082
imp 11083 89
+ 7943 635
= 11014 11085
imp 11086 89
all 11087
imp 11088 89
+ 11085 1
= 11090 5
imp 11091 89
all 11092
imp 11093 89
imp 11094 11028
imp 11089 11095
+ 640 371
spec 11045 11097 11047
spec 11096 11072 11098
= 11046 11097
= 10996 1
imp 11101 11028
spec 110 11046 1766
spec 11102 11097 11103
= 1 11075
addS 640 112
law 11106
refl 11097
law 11108
subst 11105 11097 11046 11107 11109
mp 11100 11104 11110
mp 11084 11099 11111
+ 7581 1
= 11113 7581
imp 11114 89
all 11115
imp 11116 89
+ 7943 1
= 11118 7943
imp 11119 89
all 11120
imp 11121 89
= 5218 5
imp 11123 89
all 11124
imp 11125 89
+ 7943 5
= 11090 11127
imp 11128 89
all 11129
imp 11130 89
imp 11126 11131
imp 11122 11132
+ 11031 1
= 11134 11031
imp 11135 89
all 11136
imp 11137 89
+ 11031 17
+ 11139 1
+ 11031 5
= 11140 11141
imp 11142 89
all 11143
imp 11144 89
imp 108 11145
imp 11138 11146
all 11147
+ 9043 1
= 11149 112
imp 11150 89
all 11151
imp 11152 89
+ 9043 17
+ 11154 1
= 11155 135
imp 11156 89
all 11157
imp 11158 89
imp 108 11159
imp 11153 11160
all 11161
all 11162
spec 144 640 1766
spec 11163 640 11164
spec 11148 371 11165
spec 11133 633 11166
spec 92 640 1766
mp 11117 11167 11168
mp 639 11169 1766
mp 11080 11112 11170
mp 11059 11074 11171
+ 1016 1
= 11173 10821
imp 11174 89
all 11175
imp 11176 89
= 11051 1016
imp 11178 89
all 11179
imp 11180 89
= 11065 5234
imp 11182 89
all 11183
imp 11184 89
= 5235 5
imp 11186 89
all 11187
imp 11188 89
imp 11189 11069
imp 11185 11190
+ 11031 1281
+ 11192 1
= 11193 17
imp 11194 89
all 11195
imp 11196 89
= 11193 5
imp 11198 89
all 11199
imp 11200 89
imp 108 11201
imp 11197 11202
all 11203
spec 125 11072 1766
spec 11204 643 11205
spec 11191 644 11206
* 635 168
+ 11208 1
= 11209 1016
imp 11210 89
all 11211
imp 11212 89
= 11051 11208
imp 11214 89
all 11215
imp 11216 89
* 861 371
= 11065 11218
imp 11219 89
all 11220
imp 11221 89
+ 11218 1
= 11223 5
imp 11224 89
all 11225
imp 11226 89
imp 11227 11069
imp 11222 11228
* 633 6
spec 11204 11230 11205
spec 11229 643 11231
= 11072 11230
= 11050 1
imp 11234 11069
spec 110 11072 1766
spec 11235 11230 11236
= 1 11208
mulS 633 5
law 11239
refl 11230
law 11241
subst 11238 11230 11072 11240 11242
mp 11233 11237 11243
mp 11217 11232 11244
= 11223 1169
imp 11246 89
all 11247
imp 11248 89
imp 4042 11249
imp 7942 11250
= 5243 1281
imp 11252 89
all 11253
imp 11254 89
= 5249 1282
imp 11256 89
all 11257
imp 11258 89
imp 108 11259
imp 11255 11260
all 11261
= 8942 112
imp 11263 89
all 11264
imp 11265 89
* 2392 17
+ 11267 1
= 11268 148
imp 11269 89
all 11270
imp 11271 89
imp 108 11272
imp 11266 11273
all 11274
all 11275
spec 157 633 1766
spec 11276 633 11277
spec 11262 6 11278
spec 11251 1 11279
mp 7938 11280 7976
mp 186 11281 1766
mp 11213 11245 11282
mp 11181 11207 11283
= 644 644
spec 11175 17 1766
mp 11285 11286 10935
intro 11287
mp 11177 11284 11288
mp 11055 11172 11289
mp 11011 11049 11290
= 644 641
= 10821 1
imp 11293 11024
spec 110 644 1766
spec 11294 641 11295
= 1 10802
refl 641
law 11298
subst 11297 641 267 1766 11299
subst 11293 267 641 11300 1766
mp 11292 11296 11301
mp 11007 11291 11302
mp 11001 11002 11303
intro 11304
imp 204 89
spec 631 1 1766
spec 630 5 11307
mp 11306 11308 1766
mp 186 11305 11309
intro 11310
dne 11311
intro 11312
intro 11313
intro 11314
gen 11315
gen 11316
gen 11317
gen 11318
gen 11319
gen 11320
mp 654 10995 11321
intro 11322
imp 3622 89
spec 210 1 1766
spec 209 5 11325
imp 360 352
spec 206 5 1766
spec 11327 1 11328
mp 200 11329 1766
mp 204 11326 11330
imp 4331 121
spec 110 5 1766
spec 11332 1 11333
subst 3622 1 5 1766 4334
mp 104 11334 11335
mp 108 1766 11336
intro 11337
mp 11324 11331 11338
intro 11339
gen 11340
gen 11341
mp 632 11323 11342
intro 11343
+ 5 258
= 11345 127
spec 10185 258 1766
* 5 500
+ 17 11348
= 11349 1
= 25 42
spec 15 5 1766
spec 11351 258 11352
subst 11350 259 127 10764 11353
mp 11346 11347 11354
intro 11355
mp 10187 1766 11356
intro 11357
gen 11358
mp 262 10757 11359
intro 11360
dne 11361
intro 11362
gen 11363
gen 11364
gen 11365
gen 11366
mp 629 11344 11367
intro 11368
* 6 267
s 11370
* 11371 1
* 10031 17
s 11373
= 11372 11374
imp 11375 89
all 11376
imp 11377 89
imp 4885 11378
all 11379
imp 11380 89
all 11381
imp 204 440
imp 317 11383
all 11384
* 6 584
s 11386
* 11387 1
* 8648 17
s 11389
= 11388 11390
imp 11391 89
all 11392
imp 11393 89
imp 495 11394
all 11395
imp 11396 89
all 11397
imp 11398 89
imp 11385 11399
imp 432 11400
spec 514 17 1766
spec 11401 5 11402
mp 565 11403 1766
mp 572 11404 1766
+ 10036 112
= 5 11406
imp 11407 89
all 11408
imp 11409 89
imp 11410 89
imp 10620 11411
imp 11412 89
imp 771 9677
imp 755 11414
all 11415
all 11416
imp 11417 89
imp 11413 11418
imp 11419 89
imp 11420 89
all 11421
imp 11422 89
s 10759
* 499 267
+ 11425 17
* 11424 11426
+ 267 11427
= 11428 534
imp 11429 89
all 11430
imp 11431 89
imp 11432 89
imp 532 11433
imp 11434 89
* 10062 112
s 11436
* 10061 591
+ 11438 127
* 11437 11439
+ 591 11440
= 11441 593
imp 11442 89
all 11443
imp 11444 89
imp 11445 89
imp 590 11446
imp 11447 89
imp 600 11448
imp 583 11449
all 11450
all 11451
imp 11452 89
imp 11435 11453
imp 11454 89
s 390
* 252 127
+ 11457 5
* 11456 11458
+ 127 11459
spec 11421 11460 1766
= 25 499
imp 11462 89
all 11463
imp 11464 89
imp 121 4896
spec 175 5 1766
spec 11466 252 11467
= 128 499
imp 11469 89
all 11470
imp 11471 89
imp 2000 121
imp 3117 11473
imp 108 707
imp 1314 11475
all 11476
spec 125 5 1766
spec 11477 112 11478
spec 11474 252 11479
mp 2899 11480 1766
+ 8546 1
= 11482 499
imp 11483 89
all 11484
imp 11485 89
= 128 8546
imp 11487 89
all 11488
imp 11489 89
* 51 267
= 1329 11491
imp 11492 89
all 11493
imp 11494 89
+ 11491 1
= 11496 5
imp 11497 89
all 11498
imp 11499 89
imp 11500 2000
imp 11495 11501
imp 108 9475
imp 2945 11503
all 11504
spec 125 112 1766
spec 11505 4266 11506
spec 11502 252 11507
= 112 4266
imp 2904 2000
spec 110 112 1766
spec 11510 4266 11511
= 1 8546
spec 56 112 1766
refl 4266
law 11515
subst 11513 4266 112 11514 11516
mp 11509 11512 11517
mp 11490 11508 11518
= 128 127
imp 11520 89
all 11521
imp 11522 89
= 304 371
imp 11524 89
all 11525
imp 11526 89
= 304 633
imp 11528 89
all 11529
imp 11530 89
= 11496 640
imp 11532 89
all 11533
imp 11534 89
imp 2000 11535
imp 11531 11536
= 304 635
imp 11538 89
all 11539
imp 11540 89
+ 4188 1
= 11542 1016
imp 11543 89
all 11544
imp 11545 89
imp 108 11546
imp 11541 11547
all 11548
= 11542 148
imp 11550 89
all 11551
imp 11552 89
imp 108 11553
imp 565 11554
all 11555
all 11556
spec 157 51 1766
spec 11557 168 11558
spec 11549 112 11559
spec 11537 112 11560
spec 308 17 1766
mp 11527 11561 11562
spec 92 112 1766
mp 11523 11563 11564
mp 11486 11519 11565
mp 11472 11481 11566
mp 11465 11468 11567
mp 532 1766 11568
* 1 11458
+ 11570 127
* 11571 253
+ 11572 5
= 11460 11573
spec 11430 11571 1766
s 542
* 11576 11426
+ 267 11577
* 1 11426
+ 11579 267
* 11580 500
+ 11581 17
= 11578 11582
s 10621
* 10030 584
+ 11585 5
* 11584 11586
+ 584 11587
* 1 11586
+ 11589 584
* 11590 10031
+ 11591 5
= 11588 11592
all 11593
s 10644
* 10061 17
+ 11596 5
* 11595 11597
+ 17 11598
* 1 11597
+ 11600 17
* 11601 10062
+ 11602 5
= 11599 11603
all 11604
all 11605
spec 527 252 1766
spec 11606 127 11607
spec 11594 5 11608
spec 11583 1 11609
mp 11574 11575 11610
intro 11611
mp 11432 11569 11612
intro 11613
mp 11435 1766 11614
= 10699 11440
imp 11616 89
all 11617
imp 11618 89
* 9205 1
= 11620 5
imp 11621 89
all 11622
imp 11623 89
+ 762 5
= 11625 9242
imp 11626 89
all 11627
imp 11628 89
imp 11629 89
imp 9241 11630
imp 11631 89
imp 11624 11632
imp 9249 11633
+ 11585 112
* 11374 11635
= 169 9251
imp 11637 89
all 11638
imp 11639 89
+ 9256 17
= 795 11641
imp 11642 89
all 11643
imp 11644 89
imp 11645 89
imp 11640 11646
imp 11647 89
* 9251 1
= 11649 5
imp 11650 89
all 11651
imp 11652 89
+ 795 5
= 11654 11641
imp 11655 89
all 11656
imp 11657 89
imp 11658 89
imp 11640 11659
imp 11660 89
imp 11653 11661
imp 11648 11662
all 11663
= 169 9798
imp 11665 89
all 11666
imp 11667 89
+ 9803 17
= 1234 11669
imp 11670 89
all 11671
imp 11672 89
imp 11673 89
imp 11668 11674
imp 11675 89
* 9798 1
= 11677 5
imp 11678 89
all 11679
imp 11680 89
+ 1234 5
= 11682 11669
imp 11683 89
all 11684
imp 11685 89
imp 11686 89
imp 11668 11687
imp 11688 89
imp 11681 11689
imp 11676 11690
all 11691
all 11692
= 1600 534
imp 11694 89
all 11695
imp 11696 89
imp 11697 89
imp 532 11698
imp 11699 89
+ 1600 5
= 11701 534
imp 11702 89
all 11703
imp 11704 89
imp 11705 89
imp 532 11706
imp 11707 89
imp 546 11708
imp 11700 11709
all 11710
all 11711
all 11712
spec 560 584 1766
spec 11713 267 11714
spec 11693 5 11715
spec 11664 1 11716
spec 11634 11636 11717
mp 600 11718 1766
= 10699 11437
imp 11720 89
all 11721
imp 11722 89
* 861 591
s 11724
* 11725 127
s 11726
= 11620 11727
imp 11728 89
all 11729
imp 11730 89
* 11727 5
= 11620 11732
imp 11733 89
all 11734
imp 11735 89
imp 11731 11736
= 11649 17
imp 11738 89
all 11739
imp 11740 89
= 11649 69
imp 11742 89
all 11743
imp 11744 89
imp 11741 11745
all 11746
spec 337 11371 1766
spec 11747 11374 11748
spec 11737 11635 11749
= 7 584
imp 11751 89
all 11752
imp 11753 89
* 6 591
s 11755
* 11756 1
= 11757 11727
imp 11758 89
all 11759
imp 11760 89
imp 11754 11761
spec 11762 5 1766
mp 583 11763 1766
mp 11723 11750 11764
mp 11619 11719 11765
intro 11766
intro 11767
gen 11768
gen 11769
mp 11452 11615 11770
intro 11771
mp 11455 11461 11772
intro 11773
mp 11423 1766 11774
intro 11775
gen 11776
mp 11382 11405 11777
intro 11778
dne 11779
intro 11780
intro 11781
intro 11782
gen 11783
gen 11784
gen 11785
gen 11786
mp 624 11369 11787
intro 11788
mp 532 1766 1766
intro 11790
intro 11791
mp 540 1766 11792
intro 11793
dne 11794
mp 532 1766 11795
mp 538 1766 1766
intro 11797
intro 11798
mp 540 1766 11799
intro 11800
dne 11801
+ 584 17
= 11803 11406
imp 11804 89
all 11805
imp 11806 89
= 10621 17
imp 11808 89
all 11809
+ 591 112
+ 10067 127
= 11811 11812
imp 11813 89
all 11814
imp 11815 89
* 8 10031
+ 11817 112
= 11803 11818
spec 11814 8 1766
* 18 10062
+ 11821 127
= 6978 11822
* 5 10031
+ 11824 112
= 1 591
refl 584
law 11827
subst 11826 584 11825 1766 11828
* 17 10062
+ 11830 127
+ 11831 1
= 11832 11822
* 10062 5
= 1 11834
refl 10621
law 11836
subst 11835 10621 17 1766 11837
subst 1921 17 10621 11838 7467
+ 11831 11834
= 11840 1
* 1 6071
* 5 6071
+ 268 112
+ 11843 11844
+ 5 11845
+ 6062 11846
+ 11842 11847
+ 1 11848
= 1 11822
= 11822 1
+ 11843 268
+ 5 11852
+ 6062 11853
+ 11842 11854
+ 1 11855
+ 11856 112
* 267 584
* 5 11858
* 17 11858
+ 11860 7458
+ 17 11861
+ 922 11862
+ 11859 11863
+ 5 11864
+ 11865 127
= 11866 1
+ 11855 112
+ 1 11868
+ 11864 127
+ 5 11870
= 11871 8
= 11870 1
+ 11854 112
+ 11842 11874
+ 11863 127
+ 11859 11876
+ 11859 1
= 11877 11878
= 11876 1
+ 11853 112
+ 6062 11881
+ 11862 127
+ 922 11883
+ 922 1
= 11884 11885
= 11883 1
+ 11852 112
+ 5 11888
+ 11861 127
+ 17 11890
= 11891 25
+ 11861 1
+ 7458 1
+ 11860 11894
= 11893 11895
* 584 591
* 112 11897
+ 11898 5
+ 11899 1
+ 11898 8
= 11900 11901
all 11902
spec 23 11843 1766
spec 11903 268 11904
spec 11896 112 11905
refl 11889
law 11907
subst 11892 11888 11845 11906 11908
+ 11862 1
+ 17 11893
= 11910 11911
+ 112 8
= 159 11913
all 11914
spec 23 5 1766
spec 11915 11852 11916
spec 11912 112 11917
subst 11887 11889 11846 11909 11918
refl 11882
law 11920
subst 11886 11881 11846 11919 11921
+ 11863 1
+ 922 11910
= 11923 11924
+ 5520 5
+ 11926 1
+ 5520 8
= 11927 11928
all 11929
spec 23 6062 1766
spec 11930 11853 11931
spec 11925 112 11932
subst 11880 11882 11847 11922 11933
refl 11875
law 11935
subst 11879 11874 11847 11934 11936
+ 11864 1
+ 11859 11923
= 11938 11939
* 17 11897
+ 11941 5
+ 11942 1
+ 11941 8
= 11943 11944
all 11945
spec 23 11842 1766
spec 11946 11854 11947
spec 11940 112 11948
subst 11873 11875 11848 11937 11949
refl 11869
law 11951
subst 11872 11868 11848 11950 11952
+ 11865 1
+ 5 11938
= 11954 11955
spec 23 1 1766
spec 22 11855 11957
spec 11956 112 11958
subst 11867 11869 11849 11953 11959
= 11822 5177
= 11821 1
+ 6071 267
+ 51 11963
* 13 11964
+ 5 17
+ 11858 584
+ 51 11967
* 11966 11968
= 11969 1
+ 11842 6062
+ 1 11971
+ 11972 11853
+ 11859 922
+ 5 11974
+ 11975 11862
= 11976 1
+ 11971 11853
+ 1 11978
+ 11974 11862
+ 5 11980
= 11981 8
+ 11974 1
+ 11859 11885
= 11983 11984
spec 11946 6062 11947
spec 11985 11853 11986
refl 11979
law 11988
subst 11982 11978 11855 11987 11989
+ 11975 1
+ 5 11983
= 11991 11992
spec 22 11971 11957
spec 11993 11853 11994
subst 11977 11979 11856 11990 11995
* 1 11964
* 5 11964
+ 11997 11998
* 5 11968
* 17 11968
+ 12000 12001
= 12002 1
+ 11972 11998
+ 11975 12001
= 12005 11991
= 12001 1
* 5 51
* 5 11963
+ 12008 12009
* 17 51
* 17 11967
+ 12011 12012
= 12013 1
+ 5 12009
+ 17 12012
= 12016 25
+ 11858 1
* 17 12018
+ 11860 70
= 12019 12020
* 112 8
+ 148 326
= 12022 12023
all 12024
spec 74 5 1766
spec 12025 6071 12026
spec 12021 267 12027
refl 12015
law 12029
subst 12017 12009 11852 12028 12030
+ 1 12012
= 12013 12032
refl 12010
law 12034
subst 12033 12008 5 6688 12035
subst 12014 12015 11853 12031 12036
* 17 304
+ 12011 70
= 12038 12039
spec 12025 51 12026
spec 12040 11963 12041
subst 12007 12010 11853 12037 12042
refl 12004
law 12044
subst 12006 11998 11853 12043 12045
+ 1 12001
= 12002 12047
= 12000 1
* 1 11963
+ 52 12050
* 5 11967
+ 12008 12052
= 12053 1
+ 1 12050
+ 5 12052
= 12056 8
* 5 12018
+ 11859 59
= 12058 12059
spec 74 1 1766
spec 73 6071 12061
spec 12060 267 12062
refl 12055
law 12064
subst 12057 12050 11971 12063 12065
+ 1 12052
= 12053 12067
spec 53 1 1766
refl 12051
law 12070
subst 12068 52 1 12069 12071
subst 12054 12055 11972 12066 12072
* 5 304
+ 12008 59
= 12074 12075
spec 73 51 12061
spec 12076 11963 12077
subst 12049 12051 11972 12073 12078
refl 11999
law 12080
subst 12048 11997 11972 12079 12081
subst 12003 12004 11973 12046 12082
* 11966 1
+ 59 70
= 12084 12085
spec 80 1 1766
spec 79 5 12087
spec 12086 11964 12088
subst 11970 11999 11973 12083 12089
subst 11970 11973 11856 11996 12090
* 13 10031
* 11966 10062
= 12093 12084
= 10062 1
+ 11963 51
+ 11967 51
= 12097 1
+ 51 267
+ 6071 12099
+ 11858 304
+ 51 12018
= 12101 12102
+ 11897 8
+ 11897 1
+ 5 12105
= 12104 12106
all 12107
spec 34 6071 1766
spec 12108 51 12109
spec 12103 267 12110
+ 6071 7017
+ 584 51
+ 11858 12113
= 12114 12018
+ 1 584
= 1592 12116
spec 15 267 1766
spec 12117 51 12118
refl 12112
law 12120
subst 12115 7017 12099 12119 12121
+ 11967 1
+ 11858 1592
= 12123 12124
+ 11897 5
+ 12126 1
= 12127 12104
all 12128
spec 23 6071 1766
spec 12129 267 12130
spec 12125 51 12131
subst 12098 12112 12100 12122 12132
subst 12098 12100 11964 12111 12133
s 11963
= 1 12097
+ 11963 0
s 12137
+ 11967 0
s 12139
= 12140 193
add0 11963
law 12142
refl 12138
law 12144
subst 12141 12137 11963 12143 12145
addS 11963 0
law 12147
subst 12098 12138 12135 12146 12148
refl 12096
law 12150
subst 12136 12096 12135 12149 12151
= 10062 193
= 10061 1
* 5143 267
* 12099 584
= 12156 1
+ 267 6071
spec 12117 6071 12118
+ 11491 6071
* 51 584
+ 12161 11858
+ 1 11858
= 12162 12163
spec 56 267 1766
refl 12160
law 12166
subst 12164 11491 267 12165 12167
* 12099 1
+ 55 1268
= 12169 12170
spec 5169 127 5170
spec 12171 267 12172
subst 12157 12160 12158 12168 12173
subst 12157 12158 11963 12159 12174
= 10061 4548
= 635 1
= 1 7017
= 7017 1
= 6613 193
add0 127
law 12181
refl 5187
law 12183
subst 12180 5186 127 12182 12184
addS 127 0
law 12186
subst 12179 5187 633 12185 12187
refl 5181
law 12189
subst 12178 5181 633 12188 12190
subst 12177 5181 5143 7020 12191
refl 10030
law 12193
subst 12176 633 5143 12192 12194
subst 12154 12155 11963 12175 12195
refl 10031
law 12197
subst 12153 10030 11963 12196 12198
subst 12095 12135 12096 12152 12199
subst 12095 12096 11964 12134 12200
refl 12092
law 12202
subst 12094 10031 11964 12201 12203
= 11821 10067
spec 11351 1 11352
refl 11817
law 12207
subst 12205 8 13 12206 12208
subst 11962 12092 11965 12204 12209
subst 11962 11965 11856 12091 12210
refl 11818
law 12212
subst 11961 11817 11856 12211 12213
subst 11851 11857 11849 11960 12214
subst 11850 11818 11849 12215 12213
+ 11846 11972
+ 7458 127
+ 11860 12218
+ 17 12219
+ 12220 11975
= 12221 1
+ 6062 11845
+ 11842 12223
+ 1 12224
+ 5 12225
+ 922 12219
+ 11859 12227
+ 5 12228
+ 17 12229
= 12230 1
+ 5 12224
+ 1 12232
+ 17 12228
+ 5 12234
= 12235 8
= 12234 1
+ 5 12223
+ 11842 12238
+ 17 12227
+ 11859 12240
= 12241 11878
+ 17 11885
+ 922 25
= 12243 12244
+ 5 113
= 11913 12246
all 12247
spec 34 5 1766
spec 12248 6062 12249
spec 12245 11845 12250
refl 12239
law 12252
subst 12242 12238 11847 12251 12253
+ 17 11878
+ 11859 25
= 12255 12256
spec 12248 11842 12249
spec 12257 12223 12258
subst 12237 12239 11848 12254 12259
refl 12233
law 12261
subst 12236 12232 11848 12260 12262
spec 12248 1 12249
spec 32 12224 12264
subst 12231 12233 11849 12263 12265
+ 11845 11972
+ 5 12267
+ 12219 11975
+ 17 12269
= 12270 25
= 12269 1
+ 6062 11844
+ 11842 12273
+ 1 12274
+ 11843 12275
+ 922 12218
+ 11859 12277
+ 5 12278
+ 11860 12279
= 12280 1
+ 11843 12274
+ 1 12282
+ 11860 12278
+ 5 12284
= 12285 8
= 12284 1
+ 11843 12273
+ 11842 12288
+ 11860 12277
+ 11859 12290
= 12291 11878
+ 11860 11885
+ 11860 1
+ 922 12294
= 12293 12295
+ 11898 1
+ 5 12297
= 11901 12298
all 12299
spec 34 11843 1766
spec 12300 6062 12301
spec 12296 11844 12302
refl 12289
law 12304
subst 12292 12288 12223 12303 12305
+ 11860 11878
+ 11859 12294
= 12307 12308
spec 12300 11842 12301
spec 12309 12273 12310
subst 12287 12289 12224 12306 12311
refl 12283
law 12313
subst 12286 12282 12224 12312 12314
+ 11860 8
+ 5 12294
= 12316 12317
spec 12300 1 12301
spec 12318 12274 12319
subst 12281 12283 12225 12315 12320
+ 11844 11972
+ 11843 12322
+ 12218 11975
+ 11860 12324
= 12325 12294
= 12324 1
+ 6062 112
+ 11842 12328
+ 1 12329
+ 268 12330
+ 922 127
+ 11859 12332
+ 5 12333
+ 7458 12334
= 12335 1
+ 268 12329
+ 1 12337
+ 7458 12333
+ 5 12339
= 12340 8
= 12339 1
+ 268 12328
+ 11842 12343
+ 7458 12332
+ 11859 12345
= 12346 11878
+ 7458 11885
+ 922 11894
= 12348 12349
+ 8268 8
+ 8268 1
+ 5 12352
= 12351 12353
all 12354
spec 34 268 1766
spec 12355 6062 12356
spec 12350 112 12357
refl 12344
law 12359
subst 12347 12343 12273 12358 12360
+ 7458 11878
+ 11859 11894
= 12362 12363
spec 12355 11842 12356
spec 12364 12328 12365
subst 12342 12344 12274 12361 12366
refl 12338
law 12368
subst 12341 12337 12274 12367 12369
+ 7458 8
+ 5 11894
= 12371 12372
spec 12355 1 12356
spec 12373 12329 12374
subst 12336 12338 12275 12370 12375
+ 112 11972
+ 268 12377
+ 127 11975
+ 7458 12379
= 12380 11894
= 12379 1
+ 112 11971
+ 1 12383
+ 127 11974
+ 5 12385
= 12386 8
= 12385 1
+ 112 6062
+ 11842 12389
+ 127 922
+ 11859 12391
= 12392 11878
spec 5178 6062 5179
refl 12390
law 12395
subst 12393 12389 12328 12394 12396
+ 127 11878
+ 11859 128
= 12398 12399
+ 267 8
+ 5 1329
= 12401 12402
all 12403
spec 34 112 1766
spec 12404 11842 12405
spec 12400 6062 12406
subst 12388 12390 12329 12397 12407
refl 12384
law 12409
subst 12387 12383 12329 12408 12410
spec 12404 1 12405
spec 7011 11971 12412
subst 12382 12384 12330 12411 12413
refl 12378
law 12415
subst 12381 12377 12330 12414 12416
+ 12218 1
+ 7458 128
= 12418 12419
+ 8268 5
+ 12421 1
= 12422 12351
all 12423
spec 23 268 1766
spec 12424 112 12425
spec 12420 11972 12426
subst 12327 12378 12331 12417 12427
subst 12327 12331 12275 12376 12428
refl 12323
law 12430
subst 12326 12322 12275 12429 12431
+ 12219 1
+ 11860 12418
= 12433 12434
spec 11903 11844 11904
spec 12435 11972 12436
subst 12272 12323 12276 12432 12437
subst 12272 12276 12225 12321 12438
refl 12268
law 12440
subst 12271 12267 12225 12439 12441
+ 12220 1
+ 17 12433
= 12443 12444
spec 11915 11845 11916
spec 12445 11972 12446
subst 12222 12268 12226 12442 12447
subst 12222 12226 11849 12266 12448
+ 11846 10621
+ 12220 11834
= 12451 12443
= 11834 1
* 11964 1
* 11968 5
= 12455 1
* 11963 1
+ 55 12457
* 11967 5
+ 233 12459
= 12460 1
+ 1 12457
+ 5 12459
= 12463 8
= 12459 1
+ 6115 1268
* 11858 5
+ 12467 4291
= 12468 1
+ 11842 1268
+ 11859 4291
= 12471 11878
= 1643 4548
spec 66 267 1766
spec 12473 1 12474
refl 12470
law 12476
subst 12472 1268 6062 12475 12477
+ 1 4291
= 12468 12479
= 12467 1
* 127 6062
* 267 922
= 12483 1
* 2516 267
* 268 1
* 5 1268
= 12486 12487
spec 85 127 4662
spec 12488 267 12489
* 1413 267
* 4283 584
= 12492 4548
spec 6063 1 6064
refl 12491
law 12495
subst 12493 1413 2516 12494 12496
= 1 12492
spec 8195 1 8196
spec 6100 267 12499
subst 12498 12491 12482 12500 12496
subst 12484 12491 12485 12497 12501
subst 12484 12485 11842 12490 12502
* 267 4291
= 12504 1268
refl 6116
law 12506
subst 12505 1268 6062 12475 12507
* 11858 1
* 267 1643
= 12509 12510
spec 8195 267 8196
spec 12511 1 12512
subst 12481 6116 12482 12508 12513
subst 12481 12482 11842 12503 12514
refl 12466
law 12516
subst 12480 6115 11842 12515 12517
subst 12469 12470 11971 12478 12518
* 11967 1
+ 12509 1643
= 12520 12521
* 12126 1
* 11897 1
+ 12524 59
= 12523 12525
all 12526
spec 80 6071 1766
spec 12527 267 12528
spec 12522 1 12529
subst 12465 12466 11971 12519 12530
refl 12462
law 12532
subst 12464 12457 11971 12531 12533
+ 1 12459
= 12460 12535
refl 12458
law 12537
subst 12536 55 1 4152 12538
subst 12461 12462 11972 12534 12539
* 11968 1
+ 55 12520
= 12541 12542
spec 5169 11963 5170
spec 12543 1 12544
subst 12456 12458 11972 12540 12545
= 11834 64
subst 12547 10031 11964 12201 11837
subst 12453 12454 11972 12546 12548
refl 12450
law 12550
subst 12452 10621 11972 12549 12551
+ 1 11834
= 11840 12553
= 11831 1
= 11831 5177
= 11830 1
= 11830 70
refl 11824
law 12559
subst 12558 10031 11964 12201 12560
subst 12557 11998 11853 12043 12561
refl 11825
law 12563
subst 12556 11824 11853 12562 12564
subst 12555 11881 11846 11919 12565
+ 11825 10621
refl 12567
law 12568
subst 12554 11825 11846 12566 12569
subst 11841 12450 12217 12552 12570
subst 11841 12217 11849 12449 12571
subst 11841 11849 11818 12216 12572
subst 11833 10621 17 11839 12573
subst 11823 11825 584 11829 12574
mp 11819 11820 12575
intro 12576
mp 11816 1766 12577
intro 12578
gen 12579
mp 11810 1766 12580
intro 12581
dne 12582
mp 11807 1766 12583
intro 12584
gen 12585
mp 537 11802 12586
intro 12587
dne 12588
mp 551 11796 12589
intro 12590
intro 12591
intro 12592
gen 12593
gen 12594
gen 12595
gen 12596
gen 12597
mp 561 11789 12598
intro 12599
+ 6057 17
* 738 12601
+ 112 12602
= 12603 1
* 1 4990
* 1 5526
* 112 112
* 17 12607
* 1 12608
+ 17 5526
+ 5 12610
+ 12609 12611
+ 12606 12612
+ 12605 12613
+ 64 12614
* 5 12601
+ 12616 112
* 12617 633
+ 12618 17
= 1 12619
= 12619 1
+ 12609 12610
+ 12606 12622
+ 12605 12623
+ 64 12624
+ 12625 5
* 5 4995
* 127 127
* 112 12628
* 5 12629
+ 112 6067
+ 12630 12631
+ 6068 12632
+ 12627 12633
+ 4637 12634
+ 12635 17
= 12636 1
+ 12624 5
+ 64 12638
+ 12634 17
+ 4637 12640
+ 4637 1
= 12641 12642
= 12640 1
+ 12623 5
+ 12605 12645
+ 12633 17
+ 12627 12647
+ 12627 1
= 12648 12649
= 12647 1
+ 12622 5
+ 12606 12652
+ 12632 17
+ 6068 12654
+ 6068 1
= 12655 12656
= 12654 1
+ 12610 5
+ 12609 12659
+ 12631 17
+ 12630 12661
+ 12630 1
= 12662 12663
= 12661 1
+ 5 5526
+ 17 12666
+ 112 25
+ 17 113
= 12668 12669
spec 7012 5 7013
spec 12670 5526 12671
+ 5526 5
+ 17 12673
+ 6067 17
+ 112 12675
= 12676 113
+ 6067 1
+ 1 6067
= 12678 12679
spec 15 5526 1766
spec 12680 5 12681
refl 12674
law 12683
subst 12677 12673 12666 12682 12684
+ 12631 1
+ 112 12678
= 12686 12687
spec 7030 5526 7031
spec 12688 5 12689
subst 12665 12674 12667 12685 12690
subst 12665 12667 12611 12672 12691
refl 12660
law 12693
subst 12664 12659 12611 12692 12694
+ 12632 1
+ 12630 12686
= 12696 12697
* 267 267
* 127 12699
* 17 12700
+ 12701 5
+ 12702 1
+ 12701 8
= 12703 12704
all 12705
spec 23 12609 1766
spec 12706 12610 12707
spec 12698 5 12708
subst 12658 12660 12612 12695 12709
refl 12653
law 12711
subst 12657 12652 12612 12710 12712
+ 12633 1
+ 6068 12696
= 12714 12715
* 17 6071
+ 12717 5
+ 12718 1
+ 12717 8
= 12719 12720
all 12721
spec 23 12606 1766
spec 12722 12622 12723
spec 12716 5 12724
subst 12651 12653 12613 12713 12725
refl 12646
law 12727
subst 12650 12645 12613 12726 12728
+ 12634 1
+ 12627 12714
= 12730 12731
* 17 869
+ 12733 5
+ 12734 1
+ 12733 8
= 12735 12736
all 12737
spec 23 12605 1766
spec 12738 12623 12739
spec 12732 5 12740
subst 12644 12646 12614 12729 12741
refl 12639
law 12743
subst 12643 12638 12614 12742 12744
+ 12635 1
+ 4637 12730
= 12746 12747
+ 12673 1
+ 5526 8
= 12749 12750
all 12751
spec 23 64 1766
spec 12752 12624 12753
spec 12748 5 12754
subst 12637 12639 12615 12745 12755
= 12619 42
= 12618 1
+ 12606 17
+ 64 12759
* 12760 5141
+ 6068 112
+ 4637 12762
* 12763 5143
= 12764 1
+ 64 12605
+ 12766 12623
+ 4637 12627
+ 12768 1
+ 4637 12649
= 12769 12770
spec 12752 12605 12753
spec 12771 12623 12772
* 64 5141
* 12759 5141
+ 12774 12775
* 4637 5143
* 12762 5143
+ 12777 12778
= 12779 1
+ 12766 12775
+ 12768 12778
= 12782 12769
= 12778 1
+ 12606 12609
+ 12785 12610
+ 6068 12630
+ 12787 1
+ 6068 12663
= 12788 12789
spec 12722 12609 12723
spec 12790 12610 12791
* 12606 5141
* 17 5141
+ 12793 12794
* 6068 5143
* 112 5143
+ 12796 12797
= 12798 1
+ 12785 12794
+ 12787 12797
= 12801 12788
= 12797 1
+ 12011 5526
* 112 51
+ 12805 6067
= 12806 12679
spec 53 17 1766
refl 12804
law 12809
subst 12807 12011 17 12808 12810
* 112 304
+ 12805 326
= 12812 12813
* 127 8
+ 4244 1413
= 12815 12816
all 12817
spec 74 17 1766
spec 12818 51 12819
spec 12814 112 12820
subst 12803 12804 12610 12811 12821
refl 12800
law 12823
subst 12802 12794 12610 12822 12824
+ 1 12797
= 12798 12826
= 12796 1
* 12606 51
* 12606 112
+ 12829 12830
* 6068 51
* 6068 127
+ 12832 12833
= 12834 1
+ 12606 12830
+ 6068 12833
= 12837 12656
= 12833 1
* 5526 112
* 1 12840
* 6067 127
* 5 12842
= 12843 59
* 6067 1
* 112 1413
= 12845 12846
all 6900
spec 86 17 1766
spec 12848 112 12849
spec 12847 112 12850
refl 12841
law 12852
subst 12844 12840 12608 12851 12853
* 6068 1
* 5 12845
= 12855 12856
spec 85 5526 4662
spec 12857 112 12858
subst 12839 12841 12609 12854 12859
refl 12836
law 12861
subst 12838 12830 12609 12860 12862
+ 1 12833
= 12834 12864
spec 53 12606 1766
refl 12831
law 12867
subst 12865 12829 12606 12866 12868
subst 12835 12836 12785 12863 12869
* 6068 304
+ 12832 12855
= 12871 12872
* 12717 8
* 12717 5
* 12717 1
+ 12875 12876
= 12874 12877
all 12878
spec 74 12606 1766
spec 12879 51 12880
spec 12873 112 12881
subst 12828 12831 12785 12870 12882
refl 12795
law 12884
subst 12827 12793 12785 12883 12885
subst 12799 12800 12786 12825 12886
* 12762 1
+ 12855 326
= 12888 12889
* 12718 1
+ 12876 59
= 12891 12892
all 12893
spec 80 12606 1766
spec 12894 17 12895
spec 12890 5141 12896
subst 12784 12795 12786 12887 12897
subst 12784 12786 12623 12792 12898
refl 12781
law 12900
subst 12783 12775 12623 12899 12901
+ 1 12778
= 12779 12903
= 12777 1
* 64 51
* 64 112
+ 12906 12907
* 4637 51
* 4637 127
+ 12909 12910
= 12911 1
+ 64 12907
+ 4637 12910
= 12914 12642
* 4637 1
* 5 70
= 12916 12917
spec 85 5 4662
spec 12918 112 12919
refl 12913
law 12921
subst 12915 12907 12605 12920 12922
+ 1 12910
= 12911 12924
spec 53 64 1766
refl 12908
law 12927
subst 12925 12906 64 12926 12928
subst 12912 12913 12766 12923 12929
* 4637 304
+ 12909 12916
= 12931 12932
* 5526 8
* 5526 5
* 5526 1
+ 12935 12936
= 12934 12937
all 12938
spec 74 64 1766
spec 12939 51 12940
spec 12933 112 12941
subst 12905 12908 12766 12930 12942
refl 12776
law 12944
subst 12904 12774 12766 12943 12945
subst 12780 12781 12767 12902 12946
* 12763 1
+ 12916 12888
= 12948 12949
* 12673 1
+ 12936 59
= 12951 12952
all 12953
spec 80 64 1766
spec 12954 12759 12955
spec 12950 5141 12956
subst 12765 12776 12767 12947 12957
subst 12765 12767 12625 12773 12958
* 12760 371
* 12763 633
= 12961 12948
refl 12960
law 12963
subst 12962 371 5141 5200 12964
* 1 633
= 12618 12966
= 12617 1
+ 64 12606
+ 12969 17
+ 4637 6068
+ 12971 1
+ 4637 12656
= 12972 12973
spec 12752 12606 12753
spec 12974 17 12975
= 12617 6978
= 12616 1
* 1 12666
* 5 25
+ 4637 59
= 12980 12981
spec 73 5 12061
spec 12982 5526 12983
= 12616 59
= 12601 1
= 12601 42
spec 5002 17 5003
refl 517
law 12989
subst 12987 421 5526 12988 12990
subst 12986 12673 12666 12682 12991
refl 520
law 12993
subst 12985 517 12666 12992 12994
subst 12978 12979 12969 12984 12995
refl 521
law 12997
subst 12977 520 12969 12996 12998
subst 12968 12970 12760 12976 12999
refl 522
law 13001
subst 12967 521 12760 13000 13002
subst 12758 12960 12761 12965 13003
subst 12758 12761 12625 12959 13004
refl 523
law 13006
subst 12757 522 12625 13005 13007
subst 12621 12626 12615 12756 13008
subst 12620 523 12615 13009 13007
+ 12609 12666
+ 12606 13011
+ 12605 13012
+ 64 13013
+ 17 13014
+ 17 6067
+ 12630 13016
+ 6068 13017
+ 12627 13018
+ 4637 13019
+ 112 13020
= 13021 1
+ 17 13013
+ 64 13023
+ 112 13019
+ 4637 13025
= 13026 12642
= 13025 1
+ 17 13012
+ 12605 13029
+ 112 13018
+ 12627 13031
= 13032 12649
= 13031 1
+ 17 13011
+ 12606 13035
+ 112 13017
+ 6068 13037
= 13038 12656
= 13037 1
+ 12609 12667
+ 112 13016
+ 12630 13042
= 13043 12663
refl 13041
law 13045
subst 13044 12667 12611 12672 13046
+ 112 12663
+ 12630 113
= 13048 13049
spec 7012 12609 7013
spec 13050 12666 13051
subst 13040 13041 12612 13047 13052
refl 13036
law 13054
subst 13039 13035 12612 13053 13055
+ 112 12656
+ 6068 113
= 13057 13058
spec 7012 12606 7013
spec 13059 13011 13060
subst 13034 13036 12613 13056 13061
refl 13030
law 13063
subst 13033 13029 12613 13062 13064
+ 112 12649
+ 12627 113
= 13066 13067
spec 7012 12605 7013
spec 13068 13012 13069
subst 13028 13030 12614 13065 13070
refl 13024
law 13072
subst 13027 13023 12614 13071 13073
+ 112 12642
+ 4637 113
= 13075 13076
spec 7012 64 7013
spec 13077 13013 13078
subst 13022 13024 12615 13074 13079
= 12603 113
= 12602 1
+ 1 1043
+ 51 13083
* 13084 12666
+ 5 6074
+ 51 13086
* 13087 13016
= 13088 1
+ 12605 12785
+ 64 13090
+ 12666 13091
+ 12627 12787
+ 4637 13093
+ 13016 13094
= 13095 1
+ 12609 5526
+ 12606 13097
+ 12605 13098
+ 64 13099
+ 5 13100
+ 12630 6067
+ 6068 13102
+ 12627 13103
+ 4637 13104
+ 17 13105
= 13106 1
+ 5 13099
+ 64 13108
+ 17 13104
+ 4637 13110
= 13111 12642
= 13110 1
+ 5 13098
+ 12605 13114
+ 17 13103
+ 12627 13116
= 13117 12649
= 13116 1
+ 5 13097
+ 12606 13120
+ 17 13102
+ 6068 13122
= 13123 12656
+ 17 12663
+ 12630 25
= 13125 13126
spec 12248 12609 12249
spec 13127 5526 13128
refl 13121
law 13130
subst 13124 13120 13011 13129 13131
+ 17 12656
+ 6068 25
= 13133 13134
spec 12248 12606 12249
spec 13135 13097 13136
subst 13119 13121 13012 13132 13137
refl 13115
law 13139
subst 13118 13114 13012 13138 13140
+ 17 12649
+ 12627 25
= 13142 13143
spec 12248 12605 12249
spec 13144 13098 13145
subst 13113 13115 13013 13141 13146
refl 13109
law 13148
subst 13112 13108 13013 13147 13149
+ 17 12642
+ 4637 25
= 13151 13152
spec 12248 64 12249
spec 13153 13099 13154
subst 13107 13109 13014 13150 13155
+ 5526 13091
+ 5 13157
+ 6067 13094
+ 17 13159
= 13160 25
= 13159 1
+ 5526 13090
+ 64 13163
+ 6067 13093
+ 4637 13165
= 13166 12642
= 13165 1
+ 5526 12785
+ 12605 13169
+ 6067 12787
+ 12627 13171
= 13172 12649
= 13171 1
+ 5526 12609
+ 12606 13175
+ 6067 12630
+ 6068 13177
= 13178 12656
spec 12680 12609 12681
refl 13176
law 13181
subst 13179 13175 13097 13180 13182
+ 6067 12656
+ 6068 12678
= 13184 13185
+ 6071 8
+ 6071 1
+ 5 13188
= 13187 13189
all 13190
spec 34 5526 1766
spec 13191 12606 13192
spec 13186 12609 13193
subst 13174 13176 13098 13183 13194
refl 13170
law 13196
subst 13173 13169 13098 13195 13197
+ 6067 12649
+ 12627 12678
= 13199 13200
spec 13191 12605 13192
spec 13201 12785 13202
subst 13168 13170 13099 13198 13203
refl 13164
law 13205
subst 13167 13163 13099 13204 13206
+ 6067 12642
+ 4637 12678
= 13208 13209
spec 13191 64 13192
spec 13210 13090 13211
subst 13162 13164 13100 13207 13212
refl 13158
law 13214
subst 13161 13157 13100 13213 13215
+ 13016 1
+ 17 12678
= 13217 13218
spec 11915 5526 11916
spec 13219 13091 13220
subst 13096 13158 13101 13216 13221
subst 13096 13101 13014 13156 13222
* 51 12666
* 13083 12666
+ 13224 13225
* 51 13016
* 13086 13016
+ 13227 13228
= 13229 1
+ 12666 13225
+ 13016 13228
= 13232 13217
= 13228 1
+ 12605 12609
+ 12969 13235
+ 12627 12630
+ 12971 13237
= 13238 1
+ 12606 13235
+ 64 13240
+ 6068 13237
+ 4637 13242
= 13243 12642
+ 6068 12649
+ 12627 12656
= 13245 13246
+ 12717 1
+ 5 13248
= 12720 13249
all 13250
spec 34 12606 1766
spec 13251 12605 13252
spec 13247 12609 13253
refl 13241
law 13255
subst 13244 13240 13090 13254 13256
spec 12974 13235 12975
subst 13239 13241 13091 13257 13258
* 1043 12666
+ 12979 13260
* 5 13016
* 6074 13016
+ 13262 13263
= 13264 1
+ 12969 13260
+ 12971 13263
= 13267 12972
= 13263 1
* 1043 5
* 1043 5526
+ 13270 13271
* 6074 17
* 6074 6067
+ 13273 13274
= 13275 1
+ 12605 13271
+ 12627 13274
= 13278 12649
= 13274 1
* 112 5526
* 1 13281
* 127 6067
* 5 13283
= 13284 59
= 13283 1
* 421 112
* 6057 127
= 13288 2516
refl 13287
law 13290
subst 13289 421 5526 12988 13291
= 1 13288
* 6057 1
* 127 326
= 13294 13295
spec 6101 17 6102
spec 13296 112 13297
subst 13293 13287 13281 13298 13291
subst 13286 13287 12840 13292 13299
subst 13286 12840 12608 12851 13300
refl 13282
law 13302
subst 13285 13281 12608 13301 13303
spec 6889 5526 6890
subst 13280 13282 12609 13304 13305
refl 13277
law 13307
subst 13279 13271 12609 13306 13308
+ 1 13274
= 13275 13310
= 13273 1
* 1 148
* 5 146
= 13314 59
refl 13313
law 13316
subst 13315 148 4990 5004 13317
spec 6889 5 6890
subst 13312 13313 12605 13318 13319
refl 13272
law 13321
subst 13311 13270 12605 13320 13322
subst 13276 13277 13235 13309 13323
* 6074 25
+ 13273 6887
= 13325 13326
* 6076 8
* 6076 5
* 6076 1
+ 13329 13330
= 13328 13331
all 13332
spec 74 1043 1766
spec 13333 5 13334
spec 13327 5526 13335
subst 13269 13272 13235 13324 13336
refl 13266
law 13338
subst 13268 13260 13235 13337 13339
+ 1 13263
= 13264 13341
refl 13261
law 13343
subst 13342 12979 12969 12984 13344
subst 13265 13266 13236 13340 13345
* 13086 1
+ 59 6887
= 13347 13348
spec 79 1043 12087
spec 13349 12666 13350
subst 13234 13261 13236 13346 13351
subst 13234 13236 13091 13259 13352
refl 13231
law 13354
subst 13233 13225 13091 13353 13355
+ 1 13228
= 13229 13357
= 13227 1
* 51 5526
+ 233 13360
* 51 6067
+ 4188 13362
= 13363 1
+ 5 13360
+ 17 13362
= 13366 25
spec 56 5526 1766
refl 13365
law 13369
subst 13367 13360 5526 13368 13370
+ 1 13362
= 13363 13372
refl 13361
law 13374
subst 13373 233 5 5157 13375
subst 13364 13365 12666 13371 13376
* 51 25
+ 4188 55
= 13378 13379
* 51 8
+ 233 55
= 13381 13382
all 13383
spec 74 51 1766
spec 13384 5 13385
spec 13380 5526 13386
subst 13359 13361 12666 13377 13387
refl 13226
law 13389
subst 13358 13224 12666 13388 13390
subst 13230 13231 13092 13356 13391
* 13087 1
+ 55 13347
= 13393 13394
spec 5169 13083 5170
spec 13395 12666 13396
subst 13089 13226 13092 13392 13397
subst 13089 13092 13014 13223 13398
* 13084 517
* 13087 12601
= 13401 13393
refl 13400
law 13403
subst 13402 517 12666 12992 13404
* 1 12601
= 12602 13406
= 738 1
+ 13083 51
+ 13086 51
= 13410 1
+ 51 1043
+ 1 13412
+ 5 304
+ 51 8
= 13414 13415
spec 34 1 1766
spec 33 51 13417
spec 13416 1043 13418
+ 1043 51
+ 1 13420
+ 6074 51
+ 5 13422
= 13423 8
+ 6074 1
+ 1 6074
= 13425 13426
spec 15 1043 1766
spec 13427 51 13428
refl 13421
law 13430
subst 13424 13420 13412 13429 13431
+ 13086 1
+ 5 13425
= 13433 13434
spec 22 1043 11957
spec 13435 51 13436
subst 13411 13421 13413 13432 13437
subst 13411 13413 13084 13419 13438
s 13083
= 1 13410
+ 13083 0
s 13442
+ 13086 0
s 13444
= 13445 193
add0 13083
law 13447
refl 13443
law 13449
subst 13446 13442 13083 13448 13450
addS 13083 0
law 13452
subst 13411 13443 13440 13451 13453
refl 13409
law 13455
subst 13441 13409 13440 13454 13456
= 738 193
= 640 1
* 5141 1
* 5143 5
= 13461 1
+ 55 326
+ 233 4244
= 13464 1
+ 1 326
+ 5 4244
= 13467 8
refl 13466
law 13469
subst 13468 326 1043 6893 13470
+ 1 4244
= 13464 13472
refl 13463
law 13474
subst 13473 55 1 4152 13475
subst 13465 13466 13083 13471 13476
spec 5164 1 5171
subst 13462 13463 13083 13477 13478
= 640 64
refl 376
law 13481
subst 13480 371 5141 5200 13482
subst 13459 13460 13083 13479 13483
refl 516
law 13485
subst 13458 376 13083 13484 13486
subst 13408 13440 13409 13457 13487
subst 13408 13409 13084 13439 13488
refl 518
law 13490
subst 13407 516 13084 13489 13491
subst 13082 13400 13085 13405 13492
subst 13082 13085 13014 13399 13493
refl 519
law 13495
subst 13081 518 13014 13494 13496
subst 12604 13015 12615 13080 13497
subst 12604 12615 523 13010 13498
gen 13499
gen 13500
gen 13501
gen 13502
mp 528 12600 13503
intro 13504
imp 495 11378
all 13506
imp 13507 89
all 13508
imp 13509 89
imp 204 13510
all 13511
spec 13511 1 1766
mp 92 13513 4351
intro 13514
imp 375 11378
all 13516
imp 13517 89
all 13518
imp 13519 89
imp 451 13520
imp 13511 13521
all 13522
imp 4028 506
all 13524
imp 13525 89
all 13526
imp 13527 89
imp 97 13528
ind 13511
* 6 112
s 13531
* 13532 1
* 253 0
s 13534
= 13533 13535
imp 13536 89
all 13537
imp 13538 89
imp 4028 13539
all 13540
spec 13526 0 1766
mp 13541 13542 4056
intro 13543
intro 13544
mp 13529 13530 13545
spec 10580 5 10581
mp 102 13547 10583
mp 451 13548 1766
mp 204 1766 13549
= 7 633
imp 13551 89
all 13552
imp 13553 89
* 10062 17
s 13555
= 11388 13556
imp 13557 89
all 13558
imp 13559 89
imp 13554 13560
all 13561
imp 13562 89
all 13563
imp 13564 89
* 456 5
= 13566 11584
imp 13567 89
all 13568
imp 13569 89
imp 13570 89
all 13571
= 113 112
imp 13573 89
all 13574
imp 13575 89
* 586 5
= 13577 11595
imp 13578 89
all 13579
imp 13580 89
imp 13581 89
all 13582
imp 13583 89
imp 4885 13584
imp 11523 13585
imp 10060 13586
imp 10057 13587
imp 9615 2308
imp 317 13589
all 13590
* 757 5
s 11620
= 13592 13593
imp 13594 89
all 13595
imp 13596 89
imp 13597 89
all 13598
imp 13599 89
imp 451 13600
imp 10187 13601
imp 13591 13602
imp 10106 13603
all 13604
= 304 591
imp 13606 89
all 13607
imp 13608 89
imp 436 2939
imp 317 13610
all 13611
* 790 5
* 9325 1
s 13614
= 13613 13615
imp 13616 89
all 13617
imp 13618 89
imp 13619 89
all 13620
imp 13621 89
imp 451 13622
imp 447 13623
imp 13612 13624
imp 13609 13625
all 13626
all 13627
spec 472 112 1766
spec 13628 17 13629
spec 13605 17 13630
spec 13588 5 13631
mp 432 13632 1766
mp 443 13633 1766
spec 92 17 1766
mp 13576 13634 13635
mp 812 13636 1766
= 7 635
imp 13638 89
all 13639
imp 13640 89
* 11725 17
s 13642
= 11757 13643
imp 13644 89
all 13645
imp 13646 89
imp 13641 13647
all 13648
imp 13649 89
all 13650
imp 13651 89
= 7 861
imp 13653 89
all 13654
imp 13655 89
* 10331 1
* 10362 17
s 13658
= 13657 13659
imp 13660 89
all 13661
imp 13662 89
imp 13656 13663
all 13664
imp 13665 89
all 13666
imp 13667 89
* 127 13643
+ 13669 17
* 11725 13670
s 13671
= 11757 13672
imp 13673 89
all 13674
imp 13675 89
imp 13641 13676
all 13677
* 17 11584
+ 13679 1
spec 13666 13680 1766
* 790 1
= 13682 5
imp 13683 89
all 13684
imp 13685 89
s 11834
* 11437 13687
* 112 13687
+ 13689 5
* 10062 13690
s 13691
= 1 13672
* 11725 1
s 13694
* 127 13695
+ 13696 1
* 11725 13697
s 13698
* 11727 13695
= 13699 13700
* 10362 1
s 13702
* 5 13703
+ 13704 1
* 10362 13705
s 13706
* 10362 5
s 13708
* 13709 13703
= 13707 13710
all 13711
spec 483 10062 1766
spec 13712 112 13713
spec 13701 5 13714
refl 13692
law 13716
subst 13693 13692 13688 13715 13717
imp 1749 89
* 11727 13643
= 11757 13720
imp 13721 89
all 13722
imp 13723 89
* 10362 267
s 13725
= 13682 13726
imp 13727 89
all 13728
imp 13729 89
* 13726 5
= 13682 13731
imp 13732 89
all 13733
imp 13734 89
imp 13730 13735
= 11677 17
imp 13737 89
all 13738
imp 13739 89
= 11677 69
imp 13741 89
all 13742
imp 13743 89
imp 13740 13744
all 13745
* 193 584
s 13747
spec 337 13748 1766
spec 13746 11437 13749
spec 13736 13687 13750
= 13657 13726
imp 13752 89
all 13753
imp 13754 89
imp 11754 13755
spec 13756 1 1766
spec 209 127 11325
spec 340 1 1766
spec 339 127 13759
mp 13641 13760 1766
mp 2903 13758 13761
mp 13719 13762 1766
mp 4318 13757 13763
mp 11761 13751 13764
mp 13724 1766 13765
intro 13766
* 10362 112
s 13768
* 13726 13769
= 13657 13770
imp 13771 89
all 13772
imp 13773 89
subst 3622 1 127 1766 4334
* 861 762
s 13776
* 13777 1
= 13778 5
imp 13779 89
all 13780
imp 13781 89
* 13687 11437
= 1 13720
* 11727 1
* 1 11727
= 13785 13786
spec 66 11437 1766
spec 13787 13687 13788
refl 13688
law 13790
subst 13784 13688 13783 13789 13791
* 9295 1
= 13793 13643
imp 13794 89
all 13795
imp 13796 89
= 13778 13769
imp 13798 89
all 13799
imp 13800 89
* 13769 5
= 13778 13802
imp 13803 89
all 13804
imp 13805 89
imp 13801 13806
* 1281 795
s 13808
* 13809 1
= 13810 17
imp 13811 89
all 13812
imp 13813 89
= 13810 69
imp 13815 89
all 13816
imp 13817 89
imp 13814 13818
all 13819
spec 337 9266 1766
spec 13820 13687 13821
spec 13807 11437 13822
* 9266 17
= 13824 13687
spec 13795 17 1766
mp 13825 13826 1766
intro 13827
mp 13797 13823 13828
subst 13782 13783 13688 13792 13829
subst 13774 127 1 13775 13830
mp 13724 1766 13831
intro 13832
mp 13719 13767 13833
intro 13834
dne 13835
subst 13686 13688 13692 13718 13836
intro 13837
gen 13838
mp 13678 13681 13839
intro 13840
mp 13668 1766 13841
intro 13842
gen 13843
mp 13569 1766 13844
intro 13845
dne 13846
mp 13652 1766 13847
intro 13848
gen 13849
mp 13572 13637 13850
intro 13851
dne 13852
mp 13565 1766 13853
intro 13854
gen 13855
mp 13509 13550 13856
intro 13857
dne 13858
intro 13859
intro 13860
gen 13861
mp 13523 13546 13862
mp 13512 13515 13863
intro 13864
intro 13865
gen 13866
gen 13867
mp 515 13505 13868
intro 13869
* 17 4956
+ 13871 5
* 112 13872
s 13873
= 13874 1
* 17 17
* 5 13876
* 1 13877
+ 1364 4637
+ 13878 13879
+ 51 13880
s 421
* 13882 4956
= 1 13883
= 13883 1
+ 51 4637
+ 51 1364
* 13886 13887
+ 51 5526
* 13889 4991
= 13890 1
+ 13878 4637
+ 13887 13892
* 5 12608
+ 13894 5526
+ 4991 13895
= 13896 1
+ 1364 13892
+ 51 13898
+ 4990 13895
+ 51 13900
= 13901 304
+ 13894 1
+ 4990 13903
+ 4990 1
+ 13894 13905
= 13904 13906
+ 4995 8
+ 5 4996
= 13908 13909
all 13910
spec 34 1364 1766
spec 13911 13878 13912
spec 13907 4637 13913
refl 13899
law 13915
subst 13902 13898 13880 13914 13916
+ 4991 1
+ 51 13905
= 13918 13919
+ 5165 1
= 13921 13415
all 13922
spec 23 51 1766
spec 13923 1364 13924
spec 13920 13892 13925
subst 13897 13899 13881 13917 13926
* 51 13887
* 4637 13887
+ 13928 13929
* 51 4991
* 5526 4991
+ 13931 13932
= 13933 1
+ 13887 13929
+ 4991 13932
= 13936 13918
= 13932 1
+ 4637 13878
+ 5526 1
+ 1 5526
= 13940 13941
spec 15 4637 1766
spec 13942 13878 13943
* 4637 1364
+ 12909 13945
* 5526 51
* 5526 4990
+ 13947 13948
= 13949 1
+ 4637 13945
+ 5526 13948
= 13952 13940
= 13948 1
* 1 13876
* 5 13955
* 5 12607
* 17 13957
= 13958 1
* 64 13876
spec 12918 13876 12919
* 59 13876
* 69 12607
* 1 12607
= 13963 13964
= 70 1364
spec 66 5 1766
spec 13966 1 13967
refl 13962
law 13969
subst 13965 59 64 13968 13970
= 1 13963
spec 6086 1 6087
spec 84 13876 13973
subst 13972 13962 13956 13974 13970
subst 13959 13962 13960 13971 13975
subst 13959 13960 13878 13961 13976
* 17 1364
* 5 13978
* 112 4990
* 17 13980
= 13981 70
= 13980 1
* 1364 17
* 4990 1
* 5 326
= 13985 13986
spec 85 17 4662
spec 13987 17 13988
* 70 17
* 148 112
= 13991 1043
= 326 1043
spec 66 17 1766
spec 13993 1 13994
refl 13990
law 13996
subst 13992 70 1364 13995 13997
= 1 13991
spec 12848 1 12849
spec 6085 17 14000
subst 13999 13990 13978 14001 13997
subst 13983 13990 13984 13998 14002
subst 13983 13984 13955 13989 14003
refl 13979
law 14005
subst 13982 13978 13955 14004 14006
* 17 326
= 12936 14008
spec 6086 17 6087
spec 14009 1364 14010
subst 13954 13979 13956 14007 14011
subst 13954 13956 13878 13977 14012
refl 13951
law 14014
subst 13953 13945 13878 14013 14015
+ 1 13948
= 13949 14017
spec 53 4637 1766
refl 13946
law 14020
subst 14018 12909 4637 14019 14021
subst 13950 13951 13939 14016 14022
* 5526 304
+ 13947 12936
= 14024 14025
* 6067 8
+ 6070 12845
= 14027 14028
all 14029
spec 74 4637 1766
spec 14030 51 14031
spec 14026 1364 14032
subst 13938 13946 13939 14023 14033
subst 13938 13939 13892 13944 14034
refl 13935
law 14036
subst 13937 13929 13892 14035 14037
+ 1 13932
= 13933 14039
= 13931 1
* 51 51
* 51 1364
+ 14042 14043
* 51 4990
+ 14042 14045
= 14046 1
+ 51 14043
+ 51 14045
= 14049 304
spec 56 1364 1766
refl 14048
law 14052
subst 14050 14043 1364 14051 14053
+ 1 14045
= 14046 14055
spec 56 51 1766
refl 14044
law 14058
subst 14056 14042 51 14057 14059
subst 14047 14048 13887 14054 14060
* 51 304
+ 14042 55
= 14062 14063
spec 13384 51 13385
spec 14064 1364 14065
subst 14041 14044 13887 14061 14066
refl 13930
law 14068
subst 14040 13928 13887 14067 14069
subst 13934 13935 13893 14038 14070
* 13889 1
+ 55 12936
= 14072 14073
spec 5169 4637 5170
spec 14074 13887 14075
subst 13891 13930 13893 14071 14076
subst 13891 13893 13881 13927 14077
* 13886 474
* 13889 4956
= 14080 14072
= 4956 1
+ 1364 51
+ 1 4990
= 13905 14084
spec 15 1364 1766
spec 14085 51 14086
s 1364
= 1 4994
= 4994 1
+ 1364 0
s 14091
= 5015 193
add0 1364
law 14094
refl 14092
law 14096
subst 14093 14091 1364 14095 14097
addS 1364 0
law 14099
subst 14090 14092 14088 14098 14100
refl 14083
law 14102
subst 14089 14083 14088 14101 14103
= 4956 193
refl 474
law 14106
subst 14105 70 1364 13995 14107
subst 14082 14088 14083 14104 14108
subst 14082 14083 13887 14087 14109
refl 14079
law 14111
subst 14081 474 13887 14110 14112
* 1 4956
= 13883 14114
= 13882 1
+ 4637 51
spec 13942 51 13943
s 4637
+ 5526 51
= 1 14120
= 14120 1
+ 4637 0
s 14123
+ 5526 0
s 14125
= 14126 193
add0 4637
law 14128
refl 14124
law 14130
subst 14127 14123 4637 14129 14131
addS 4637 0
law 14133
subst 14122 14124 14119 14132 14134
refl 14117
law 14136
subst 14121 14117 14119 14135 14137
= 13882 193
spec 13993 5 13994
refl 479
law 14141
subst 14139 69 4637 14140 14142
subst 14116 14119 14117 14138 14143
subst 14116 14117 13886 14118 14144
refl 480
law 14146
subst 14115 479 13886 14145 14147
subst 13885 14079 13888 14113 14148
subst 13885 13888 13881 14078 14149
subst 13884 480 13881 14150 14147
+ 13880 51
+ 4990 5526
+ 13894 14153
+ 14154 51
= 14155 1
+ 51 13879
+ 13878 14157
+ 13894 304
+ 51 13903
= 14159 14160
* 17 12629
+ 14162 8
+ 14162 1
+ 5 14164
= 14163 14165
all 14166
spec 34 13878 1766
spec 14167 51 14168
spec 14161 13879 14169
+ 13879 51
+ 13878 14171
+ 14153 51
+ 13894 14173
= 14174 13903
= 14173 1
+ 1364 13886
+ 4990 304
= 14178 13919
spec 13911 51 13912
spec 14179 4637 14180
+ 1364 14117
+ 4990 14120
= 14183 13905
refl 14182
law 14185
subst 14184 14117 13886 14118 14186
+ 14153 1
+ 4990 13940
= 14188 14189
+ 4995 5
+ 14191 1
= 14192 13908
all 14193
spec 23 1364 1766
spec 14194 4637 14195
spec 14190 51 14196
subst 14176 14182 14177 14187 14197
subst 14176 14177 14157 14181 14198
refl 14172
law 14200
subst 14175 14171 14157 14199 14201
+ 14154 1
+ 13894 14188
= 14203 14204
+ 14162 5
+ 14206 1
= 14207 14163
all 14208
spec 23 13878 1766
spec 14209 13879 14210
spec 14205 51 14211
subst 14156 14172 14158 14202 14212
subst 14156 14158 13881 14170 14213
s 13880
= 1 14155
+ 13880 0
s 14217
+ 14154 0
s 14219
= 14220 193
add0 13880
law 14222
refl 14218
law 14224
subst 14221 14217 13880 14223 14225
addS 13880 0
law 14227
subst 14156 14218 14215 14226 14228
refl 14152
law 14230
subst 14216 14152 14215 14229 14231
= 13874 193
= 13873 1
* 1 4637
+ 14235 5
+ 1 14236
* 17 14237
* 5 5526
+ 14239 17
+ 5 14240
* 112 14241
= 14242 1
* 17 14236
+ 70 14244
* 112 14240
+ 148 14246
= 14247 1
+ 1364 14244
+ 4990 14246
= 14250 13905
= 14246 1
* 17 14235
+ 14253 69
* 112 14239
+ 14255 421
= 14256 1
+ 13878 69
+ 13894 421
= 14259 13903
refl 14258
law 14261
subst 14260 69 4637 14140 14262
+ 1 421
= 14256 14264
= 14255 1
* 17 4637
* 1 14267
* 5 13281
= 14269 59
= 13281 1
* 4637 17
spec 14009 17 14010
* 69 17
= 13287 1043
refl 14274
law 14276
subst 14275 69 4637 14140 14277
= 1 13287
* 112 70
= 1220 14280
spec 12848 5 12849
spec 14281 17 14282
subst 14279 14274 14267 14283 14277
subst 14271 14274 14272 14278 14284
subst 14271 14272 13877 14273 14285
refl 14268
law 14287
subst 14270 14267 13877 14286 14288
* 1364 4637
spec 13987 4637 13988
* 70 4637
* 148 5526
= 14293 12606
refl 14292
law 14295
subst 14294 70 1364 13995 14296
= 1 14293
spec 6085 4637 14000
subst 14298 14292 14253 14299 14296
subst 14266 14292 14290 14297 14300
subst 14266 14290 14268 14291 14301
subst 14266 14268 13878 14289 14302
refl 14254
law 14304
subst 14265 14253 13878 14303 14305
subst 14257 14258 13892 14263 14306
+ 14239 1
* 112 14308
+ 14255 326
= 14309 14310
spec 12818 14235 12819
spec 14311 5 14312
subst 14252 14254 13892 14307 14313
refl 14249
law 14315
subst 14251 14244 13892 14314 14316
+ 1 14246
= 14247 14318
refl 14245
law 14320
subst 14319 70 1364 13995 14321
subst 14248 14249 13898 14317 14322
spec 12818 1 12819
spec 12024 14236 14324
subst 14243 14245 13898 14323 14325
subst 14243 13898 13880 13914 14326
= 13873 326
= 13872 1
+ 14236 1
+ 14240 5
= 14331 1
+ 14235 13
+ 14239 8
+ 5 14308
= 14334 14335
* 17 6067
+ 14337 8
+ 14337 1
+ 5 14339
= 14338 14340
all 14341
spec 34 14235 1766
spec 14342 1 14343
spec 14336 5 14344
+ 14235 8
+ 14239 18
= 14347 14308
refl 14346
law 14349
subst 14348 8 13 12206 14350
+ 14240 1
+ 14239 25
= 14352 14353
+ 14337 5
+ 14355 1
= 14356 14338
all 14357
spec 23 14235 1766
spec 14358 5 14359
spec 14354 1 14360
subst 14332 14346 14333 14351 14361
subst 14332 14333 14237 14345 14362
= 13872 13
= 13871 1
* 5 13887
* 17 4991
= 14367 1
+ 5 14235
spec 11351 14235 11352
* 5 1364
+ 12008 14371
* 17 4990
+ 12011 14373
= 14374 1
+ 5 14371
+ 17 14373
= 14377 25
= 14373 1
* 64 17
spec 12918 17 12919
* 59 17
* 69 112
= 14383 1043
refl 14382
law 14385
subst 14384 59 64 13968 14386
= 1 14383
spec 84 17 13973
subst 14388 14382 14371 14389 14386
subst 14379 14382 14380 14387 14390
subst 14379 14380 14235 14381 14391
refl 14376
law 14393
subst 14378 14371 14235 14392 14394
+ 1 14373
= 14374 14396
refl 14372
law 14398
subst 14397 12008 5 6688 14399
subst 14375 14376 14369 14395 14400
spec 12040 1364 12041
subst 14368 14372 14369 14401 14402
subst 14368 14369 14236 14370 14403
= 13871 70
refl 475
law 14406
subst 14405 474 13887 14110 14407
subst 14365 14366 14236 14404 14408
refl 476
law 14410
subst 14364 475 14236 14409 14411
subst 14329 14330 14237 14363 14412
refl 477
law 14414
subst 14328 476 14237 14413 14415
subst 14234 14238 13880 14327 14416
refl 478
law 14418
subst 14233 477 13880 14417 14419
subst 13875 14215 14152 14232 14420
subst 13875 14152 13881 14214 14421
subst 13875 13881 480 14151 14422
gen 14423
gen 14424
gen 14425
mp 484 13870 14426
intro 14427
* 8648 5
* 9266 1
s 14430
= 14429 14431
imp 14432 89
all 14433
imp 14434 89
imp 14435 89
all 14436
imp 14437 89
= 58 267
imp 14439 89
all 14440
spec 10059 193 1766
spec 308 1 1766
mp 308 14442 14443
= 113 127
imp 14445 89
all 14446
imp 14447 89
imp 707 186
imp 9910 14449
spec 4045 17 4046
spec 14450 112 14451
+ 193 5
= 14453 17
spec 493 5 1766
+ 6 17
= 14456 1
+ 51 13
+ 168 5
= 1 14459
= 14459 1
+ 6950 5
= 14462 1
+ 51 18
= 14464 304
refl 13415
law 14466
subst 14465 8 13 12206 14467
+ 6950 1
+ 51 25
= 14469 14470
spec 13923 5 13924
spec 14471 1 14472
subst 14463 13415 14458 14468 14473
= 14459 13
= 168 1
spec 11351 51 11352
= 1 6977
= 6977 1
= 6984 193
add0 5
law 14481
refl 4220
law 14483
subst 14480 4219 5 14482 14484
addS 5 0
law 14486
subst 14479 4220 6 14485 14487
refl 4214
law 14489
subst 14478 4214 6 14488 14490
subst 14476 4214 5165 14477 14491
refl 7
law 14493
subst 14475 6 5165 14492 14494
subst 14461 13921 14458 14474 14495
subst 14460 7 14458 14496 14494
+ 304 5
spec 13923 1 13924
spec 13922 5 14499
= 14456 42
refl 14453
law 14502
subst 14501 193 304 4240 14503
subst 14457 14498 14458 14500 14504
subst 14457 14458 7 14497 14505
subst 14457 7 17 1766 14506
mp 14454 14455 14507
intro 14508
mp 495 14452 14509
mp 14448 14510 1766
mp 4885 14444 14511
* 10209 5
s 13793
= 14513 14514
imp 14515 89
all 14516
imp 14517 89
imp 14518 89
all 14519
imp 14520 89
* 8648 1
* 8647 8647
* 8647 14523
s 14524
= 14522 14525
imp 14526 89
all 14527
= 304 8647
imp 14529 89
all 14530
imp 14531 89
spec 419 452 1766
= 304 640
imp 14534 89
all 14535
imp 14536 89
imp 317 14537
imp 11531 14538
spec 324 168 1766
spec 14539 267 14540
mp 11527 14541 11562
mp 10106 14542 1766
mp 14532 14533 14543
* 635 762
s 14545
* 14546 5
s 13778
= 14547 14548
imp 14549 89
all 14550
imp 14551 89
imp 14552 89
all 14553
imp 14554 89
* 633 10208
* 4915 14556
+ 14557 5
* 10209 14558
= 14559 14514
imp 14560 89
all 14561
imp 14562 89
* 371 8647
* 4955 14564
+ 14565 1
spec 14553 14566 1766
* 8648 14566
* 9266 14565
s 14569
= 14568 14570
spec 14561 14565 1766
= 14559 1
* 8648 14565
+ 14574 14522
* 10209 14557
+ 14576 14513
= 14577 1
+ 14574 14525
* 10208 10208
* 10208 14580
s 14581
+ 14576 14582
= 14583 1
* 585 14565
s 14585
+ 14574 14586
* 9204 14557
s 14588
+ 14576 14589
= 14590 1
+ 8648 585
* 14592 14565
s 14593
+ 10209 9204
* 14595 14557
s 14596
* 1 14557
s 14598
= 14597 14599
= 1 9295
= 9295 1
+ 371 168
* 14603 584
s 14604
+ 633 371
* 14606 591
s 14607
= 14608 1
+ 8647 585
s 14610
= 1 14595
+ 10209 1
+ 10208 1
s 14614
= 14613 14615
spec 11 8647 1766
spec 14616 585 14617
refl 14592
law 14619
subst 14612 14592 14611 14618 14620
= 14608 193
* 14606 1
+ 643 376
= 14623 14624
+ 635 5
* 14626 1
+ 10805 59
= 14627 14628
all 14629
spec 80 371 1766
spec 14630 168 14631
spec 14625 584 14632
refl 14605
law 14634
subst 14622 14604 14610 14633 14635
subst 14609 14611 14592 14621 14636
s 4652
= 9295 14638
+ 371 17
s 14640
= 1 14606
addS 371 17
law 14643
refl 14603
law 14645
subst 14642 14603 14641 14644 14646
= 635 193
+ 633 112
= 1 14649
refl 14640
law 14651
subst 14650 14640 127 1766 14652
refl 633
law 14654
subst 14648 127 14640 14653 14655
subst 12177 14641 14603 14647 14656
refl 9266
law 14658
subst 14639 633 14603 14657 14659
subst 14602 14605 14592 14637 14660
subst 14601 9266 14592 14661 14659
refl 14594
law 14663
subst 14600 14592 9266 14662 14664
+ 14574 14585
s 14666
+ 14576 14588
s 14668
= 14669 193
= 1 14596
* 14595 1
* 10209 1
* 9204 1
+ 14673 14674
= 14672 14675
+ 14546 5
* 14677 1
* 14546 1
+ 14679 59
= 14678 14680
all 14681
spec 80 8648 1766
spec 14682 585 14683
spec 14676 14565 14684
refl 14593
law 14686
subst 14671 14593 14666 14685 14687
refl 14667
law 14689
subst 14670 14666 14593 14688 14690
addS 14574 14585
law 14692
subst 14591 14667 14594 14691 14693
subst 14591 14594 14570 14665 14694
+ 14576 193
= 14583 14696
= 1 14588
= 14588 1
* 168 4955
* 584 14564
* 14700 14701
* 591 14556
* 1 14703
= 14704 14581
* 371 4915
= 1 14706
= 14706 1
* 168 5
* 371 14709
* 371 17
* 633 14711
= 14712 643
refl 14710
law 14714
subst 14713 14709 584 1766 14715
+ 14239 4990
+ 4637 14717
+ 5 14718
= 1 14712
= 14712 1
+ 5 4637
* 5141 14722
* 5143 12610
= 14724 1
+ 14722 14717
+ 12610 1
+ 17 13940
= 14727 14728
spec 11915 4637 11916
spec 14729 14717 14730
* 51 14722
* 112 14722
+ 14732 14733
* 51 12610
* 127 12610
+ 14735 14736
= 14737 1
+ 14722 14733
+ 12610 14736
= 14740 14727
= 14736 1
+ 4990 14239
spec 4998 14239 4999
* 112 4637
+ 148 14745
* 127 5526
+ 146 14747
= 14748 1
+ 4990 14745
+ 4995 14747
= 14751 4996
= 14747 1
* 5 421
* 17 6057
= 14755 70
refl 14754
law 14757
subst 14756 421 5526 12988 14758
* 4990 17
spec 6082 17 6088
* 148 17
* 146 112
= 14763 1043
refl 14762
law 14765
subst 14764 148 4990 5004 14766
= 1 14763
spec 6097 17 6103
subst 14768 14762 14745 14769 14766
subst 14753 14762 14760 14767 14770
subst 14753 14760 14754 14761 14771
subst 14753 14754 14239 14759 14772
refl 14750
law 14774
subst 14752 14745 14239 14773 14775
+ 1 14747
= 14748 14777
refl 14746
law 14779
subst 14778 148 4990 5004 14780
subst 14749 14750 14743 14776 14781
* 127 25
+ 146 1413
= 14783 14784
* 267 8
+ 4283 1268
= 14786 14787
all 14788
spec 74 112 1766
spec 14789 5 14790
spec 14785 4637 14791
subst 14742 14746 14743 14782 14792
subst 14742 14743 14717 14744 14793
refl 14739
law 14795
subst 14741 14733 14717 14794 14796
+ 1 14736
= 14737 14798
= 14735 1
* 51 4637
+ 233 14801
+ 4188 13360
= 14803 1
+ 5 14801
+ 17 13360
= 14806 25
spec 56 4637 1766
refl 14805
law 14809
subst 14807 14801 4637 14808 14810
+ 1 13360
= 14803 14812
refl 14802
law 14814
subst 14813 233 5 5157 14815
subst 14804 14805 14722 14811 14816
spec 13380 4637 13386
subst 14800 14802 14722 14817 14818
refl 14734
law 14820
subst 14799 14732 14722 14819 14821
subst 14738 14739 14726 14797 14822
spec 5164 14722 5171
subst 14725 14734 14726 14823 14824
subst 14725 14726 14719 14731 14825
* 5141 14709
* 5143 14711
= 14828 5162
= 14711 1
* 6950 5
* 5141 17
= 14832 1
+ 233 69
+ 4188 421
= 14835 1
+ 5 69
+ 17 421
= 14838 25
refl 14837
law 14840
subst 14839 69 4637 14140 14841
= 14835 14264
refl 14834
law 14844
subst 14843 233 5 5157 14845
subst 14836 14837 14722 14842 14846
= 13460 13463
spec 5169 17 5170
spec 14848 5 14849
subst 14833 14834 14722 14847 14850
= 14711 1364
refl 14709
law 14853
subst 14852 168 6950 6995 14854
subst 14830 14831 14722 14851 14855
refl 14827
law 14857
subst 14829 14709 14722 14856 14858
* 1 14711
= 14712 14860
subst 14861 371 5141 5200 14715
subst 14721 14827 14723 14859 14862
subst 14721 14723 14719 14826 14863
subst 14720 14710 14719 14864 14715
* 6950 5138
+ 17 4995
* 5141 14867
= 14868 1
+ 4637 14239
+ 5138 14870
+ 5526 14337
+ 14867 14872
= 14873 1
+ 4990 14870
+ 5 14875
+ 4995 14872
+ 17 14877
= 14878 25
= 14877 1
+ 4637 14743
+ 4995 14337
+ 5526 14882
= 14883 13940
refl 14881
law 14885
subst 14884 14743 14717 14744 14886
+ 4995 13940
+ 5526 4996
= 14888 14889
+ 869 8
+ 869 1
+ 5 14892
= 14891 14893
all 14894
spec 34 4990 1766
spec 14895 4637 14896
spec 14890 14239 14897
subst 14880 14881 14718 14887 14898
refl 14876
law 14900
subst 14879 14875 14718 14899 14901
+ 14867 1
+ 17 4996
= 14903 14904
spec 11915 4990 11916
spec 14905 14870 14906
subst 14874 14876 14719 14902 14907
* 51 5138
* 17 5138
+ 14909 14910
* 51 14867
* 112 14867
+ 14912 14913
= 14914 1
+ 5138 14910
+ 14867 14913
= 14917 14903
= 14913 1
+ 69 14373
* 112 4995
+ 421 14921
= 14922 1
+ 4637 14373
+ 5526 14921
= 14925 13940
= 14921 1
* 4637 112
spec 14009 112 14010
* 421 127
= 14930 2516
refl 14383
law 14932
subst 14931 69 4637 14140 14933
= 1 14930
spec 14281 112 14282
subst 14935 14383 14373 14936 14933
subst 14927 14383 14928 14934 14937
subst 14927 14928 14239 14929 14938
refl 14924
law 14940
subst 14926 14373 14239 14939 14941
+ 1 14921
= 14922 14943
refl 14920
law 14945
subst 14944 69 4637 14140 14946
subst 14923 14924 14870 14942 14947
* 112 25
+ 421 326
= 14949 14950
spec 12818 5 12819
spec 14951 4990 14952
subst 14919 14920 14870 14948 14953
refl 14916
law 14955
subst 14918 14910 14870 14954 14956
+ 1 14913
= 14914 14958
= 14912 1
+ 233 14045
* 51 4995
+ 4188 14962
= 14963 1
+ 5 14045
+ 17 14962
= 14966 25
spec 56 4990 1766
refl 14965
law 14969
subst 14967 14045 4990 14968 14970
+ 1 14962
= 14963 14972
refl 14961
law 14974
subst 14973 233 5 5157 14975
subst 14964 14965 5138 14971 14976
spec 13380 4990 13386
subst 14960 14961 5138 14977 14978
refl 14911
law 14980
subst 14959 14909 5138 14979 14981
subst 14915 14916 14871 14957 14982
spec 14848 5138 14849
subst 14869 14911 14871 14983 14984
subst 14869 14871 14719 14908 14985
* 6950 4955
* 5141 4915
= 14988 13460
refl 14987
law 14990
subst 14989 4955 5138 5204 14991
* 1 4915
= 14706 14993
refl 14700
law 14995
subst 14994 168 6950 6995 14996
subst 14708 14987 14866 14992 14997
subst 14708 14866 14719 14986 14998
subst 14708 14719 14710 14865 14999
subst 14708 14710 8647 14716 15000
subst 14707 14700 8647 15001 14996
* 10208 1
= 15003 14581
= 1 14703
= 14703 1
* 584 371
* 15007 8647
* 591 633
* 15009 10208
* 1 10208
= 15010 15011
spec 4653 371 4654
refl 15008
law 15014
subst 15012 15007 8647 15013 15015
= 1 15010
* 15009 1
* 591 643
= 15018 15019
spec 4681 371 4682
spec 15020 8647 15021
subst 15017 15008 14701 15022 15015
subst 15006 15008 14523 15016 15023
refl 14701
law 15025
subst 15005 14701 14523 15024 15026
refl 14524
law 15028
subst 15004 14523 14701 15027 15029
subst 14705 8647 14700 15002 15030
* 4915 1
* 9204 15032
* 14706 1888
= 15033 15034
* 9250 59
* 640 2136
= 15036 15037
all 15038
* 7581 59
* 1016 70
= 15040 15041
all 15042
all 15043
spec 427 168 1766
spec 15044 584 15045
spec 15039 4955 15046
spec 15035 14564 15047
subst 14699 14702 14524 15031 15048
refl 14585
law 15050
subst 14698 14585 14524 15049 15051
refl 14579
law 15053
subst 14697 14524 14585 15052 15054
subst 14584 14587 14570 14695 15055
+ 14576 1
= 14577 15057
refl 14575
law 15059
subst 15058 14522 14525 1766 15060
subst 14578 14579 14570 15056 15061
+ 14557 1
* 10209 15063
+ 14576 14673
= 15064 15065
* 14546 8
+ 14547 14679
= 15067 15068
all 15069
spec 74 8648 1766
spec 15070 14565 15071
spec 15066 1 15072
subst 14573 14575 14570 15062 15073
mp 14571 14572 15074
intro 15075
mp 14563 14567 15076
intro 15077
mp 14555 1766 15078
intro 15079
gen 15080
mp 14528 14544 15081
intro 15082
dne 15083
mp 14521 1766 15084
intro 15085
gen 15086
mp 14441 14512 15087
intro 15088
dne 15089
mp 14438 1766 15090
intro 15091
gen 15092
mp 450 1766 15093
intro 15094
dne 15095
intro 15096
intro 15097
intro 15098
intro 15099
gen 15100
gen 15101
gen 15102
gen 15103
mp 473 14428 15104
intro 15105
* 6057 69
= 15107 1
* 112 83
* 112 69
* 127 15110
= 15111 1
* 112 12917
* 146 148
= 1 15114
spec 6097 70 6103
refl 423
law 15117
subst 15115 423 15113 15116 15118
= 15111 1413
= 15110 1
* 17 148
= 1 15122
= 15122 1
= 15122 70
refl 12917
law 15126
subst 15125 70 1364 13995 15127
subst 15124 14371 14235 14392 15128
subst 15123 12917 14235 15129 15127
* 17 64
= 14745 1
* 1 69
= 14754 59
refl 15133
law 15135
subst 15134 69 4637 14140 15136
* 1364 5
spec 13987 5 13988
* 70 5
= 14762 1364
refl 15140
law 15142
subst 15141 70 1364 13995 15143
= 1 14762
spec 6085 5 14000
subst 15145 15140 15131 15146 15143
subst 15132 15140 15138 15144 15147
subst 15132 15138 15133 15139 15148
subst 15132 15133 14235 15137 15149
= 15110 326
refl 83
law 15152
subst 15151 59 64 13968 15153
subst 15121 15131 14235 15150 15154
subst 15121 14235 12917 15130 15155
refl 15109
law 15157
subst 15120 83 12917 15156 15158
subst 15112 15113 423 15119 15159
spec 13296 59 13297
subst 15108 15109 423 15160 15161
gen 15162
gen 15163
gen 15164
gen 15165
mp 428 15106 15166
intro 15167
spec 410 1 1766
mp 317 15169 1766
* 168 1
* 17 13876
s 15172
= 15171 15173
imp 15174 89
all 15175
imp 15176 89
s 59
* 6 15178
= 15179 414
spec 15175 15178 1766
s 64
* 193 15182
* 1 1
* 1 15184
s 15185
= 15183 15186
subst 1509 5 193 1766 3298
* 6 5
s 15189
* 8883 15190
= 15191 1
+ 15184 15185
+ 15184 15193
+ 15184 15194
+ 1 15195
+ 1 15196
+ 1 15197
+ 51 15198
+ 51 15199
* 193 193
* 193 15201
s 15202
* 6 6
* 6 15204
s 15205
= 1 15206
= 15206 1
+ 15199 51
+ 412 413
+ 412 15210
+ 412 15211
+ 5 15212
+ 5 15213
+ 5 15214
+ 51 15215
+ 15216 51
= 15217 1
+ 15198 51
+ 51 15219
+ 15215 51
+ 51 15221
= 15222 304
= 15221 1
+ 51 15197
+ 1 15225
spec 13416 15197 13418
+ 15197 51
+ 1 15228
+ 15214 51
+ 5 15230
= 15231 8
= 15230 1
+ 51 15196
+ 1 15234
spec 13416 15196 13418
+ 15196 51
+ 1 15237
+ 15213 51
+ 5 15239
= 15240 8
= 15239 1
+ 51 15195
+ 1 15243
spec 13416 15195 13418
+ 15195 51
+ 1 15246
+ 15212 51
+ 5 15248
= 15249 8
= 15248 1
+ 51 15194
+ 15184 15252
+ 412 304
+ 412 1
+ 51 15255
= 15254 15256
+ 13876 8
+ 13876 1
+ 5 15259
= 15258 15260
all 15261
spec 34 15184 1766
spec 15262 51 15263
spec 15257 15194 15264
+ 15194 51
+ 15184 15266
+ 15211 51
+ 412 15268
= 15269 15255
= 15268 1
+ 51 15193
+ 15184 15272
spec 15257 15193 15264
+ 15193 51
+ 15184 15275
+ 15210 51
+ 412 15277
= 15278 15255
= 15277 1
+ 51 15185
+ 15184 15281
spec 15257 15185 15264
+ 15185 51
+ 15184 15284
+ 413 51
+ 412 15286
= 15287 15255
+ 413 1
+ 1 413
= 15289 15290
spec 15 15185 1766
spec 15291 51 15292
refl 15285
law 15294
subst 15288 15284 15281 15293 15295
+ 15210 1
+ 412 15289
= 15297 15298
+ 13876 5
+ 15300 1
= 15301 15258
all 15302
spec 23 15184 1766
spec 15303 15185 15304
spec 15299 51 15305
subst 15280 15285 15282 15296 15306
subst 15280 15282 15272 15283 15307
refl 15276
law 15309
subst 15279 15275 15272 15308 15310
+ 15211 1
+ 412 15297
= 15312 15313
spec 15303 15193 15304
spec 15314 51 15315
subst 15271 15276 15273 15311 15316
subst 15271 15273 15252 15274 15317
refl 15267
law 15319
subst 15270 15266 15252 15318 15320
+ 15212 1
+ 412 15312
= 15322 15323
spec 15303 15194 15304
spec 15324 51 15325
subst 15251 15267 15253 15321 15326
subst 15251 15253 15243 15265 15327
refl 15247
law 15329
subst 15250 15246 15243 15328 15330
+ 15213 1
+ 5 15322
= 15332 15333
spec 22 15195 11957
spec 15334 51 15335
subst 15242 15247 15244 15331 15336
subst 15242 15244 15234 15245 15337
refl 15238
law 15339
subst 15241 15237 15234 15338 15340
+ 15214 1
+ 5 15332
= 15342 15343
spec 22 15196 11957
spec 15344 51 15345
subst 15233 15238 15235 15341 15346
subst 15233 15235 15225 15236 15347
refl 15229
law 15349
subst 15232 15228 15225 15348 15350
+ 15215 1
+ 5 15342
= 15352 15353
spec 22 15197 11957
spec 15354 51 15355
subst 15224 15229 15226 15351 15356
subst 15224 15226 15199 15227 15357
refl 15220
law 15359
subst 15223 15219 15199 15358 15360
+ 15216 1
+ 51 15352
= 15362 15363
spec 13923 15198 13924
spec 15364 51 15365
subst 15218 15220 15200 15361 15366
s 15199
= 1 15217
+ 15199 0
s 15370
+ 15216 0
s 15372
= 15373 193
add0 15199
law 15375
refl 15371
law 15377
subst 15374 15370 15199 15376 15378
addS 15199 0
law 15380
subst 15218 15371 15368 15379 15381
refl 15209
law 15383
subst 15369 15209 15368 15382 15384
= 15206 193
= 15205 1
+ 1 15184
+ 1 15388
+ 51 15389
* 304 15390
+ 5 412
+ 5 15392
+ 51 15393
* 5165 15394
= 15395 1
+ 1 15194
+ 15390 15397
+ 5 15211
+ 15394 15399
= 15400 1
+ 15389 15397
+ 51 15402
+ 15393 15399
+ 51 15404
= 15405 304
= 15404 1
+ 15388 15397
+ 1 15408
+ 15392 15399
+ 5 15410
= 15411 8
= 15410 1
+ 15184 15397
+ 1 15414
+ 412 15399
+ 5 15416
= 15417 8
+ 412 8
+ 5 15255
= 15419 15420
spec 15262 1 15263
spec 15421 15194 15422
refl 15415
law 15424
subst 15418 15414 15196 15423 15425
+ 15392 1
= 15427 15420
spec 22 15184 11957
spec 15428 15397 15429
subst 15413 15415 15197 15426 15430
refl 15409
law 15432
subst 15412 15408 15197 15431 15433
+ 15393 1
+ 5 15427
= 15435 15436
spec 22 15388 11957
spec 15437 15397 15438
subst 15407 15409 15198 15434 15439
refl 15403
law 15441
subst 15406 15402 15198 15440 15442
+ 15394 1
+ 51 15435
= 15444 15445
spec 13923 15389 13924
spec 15446 15397 15447
subst 15401 15403 15199 15443 15448
* 51 15390
* 1 15390
+ 15450 15451
* 51 15394
* 5 15394
+ 15453 15454
= 15455 1
+ 15390 15451
+ 15394 15454
= 15458 15444
= 15454 1
* 1 15389
+ 52 15461
* 5 15393
+ 12008 15463
= 15464 1
+ 1 15461
+ 5 15463
= 15467 8
= 15463 1
* 1 15388
+ 15184 15470
* 5 15392
+ 412 15472
= 15473 15255
* 5 8
+ 412 59
= 15475 15476
spec 73 1 12061
spec 15477 15184 15478
refl 15471
law 15480
subst 15474 15470 15193 15479 15481
spec 15477 15388 15478
subst 15469 15471 15194 15482 15483
refl 15466
law 15485
subst 15468 15461 15194 15484 15486
+ 1 15463
= 15464 15488
refl 15462
law 15490
subst 15489 52 1 12069 15491
subst 15465 15466 15397 15487 15492
spec 12076 15389 12077
subst 15460 15462 15397 15493 15494
refl 15457
law 15496
subst 15459 15451 15397 15495 15497
+ 1 15454
= 15455 15499
= 15453 1
* 51 15389
+ 14042 15502
* 51 15393
+ 14042 15504
= 15505 1
+ 51 15502
+ 51 15504
= 15508 304
= 15504 1
* 51 15388
+ 55 15511
* 51 15392
+ 233 15513
= 15514 1
+ 1 15511
+ 5 15513
= 15517 8
= 15513 1
* 51 15184
+ 55 15520
* 51 412
+ 233 15522
= 15523 1
+ 1 15520
+ 5 15522
= 15526 8
spec 56 15184 1766
refl 15525
law 15529
subst 15527 15520 15184 15528 15530
+ 1 15522
= 15523 15532
refl 15521
law 15534
subst 15533 55 1 4152 15535
subst 15524 15525 15388 15531 15536
spec 13384 1 13385
spec 13383 15184 15538
subst 15519 15521 15388 15537 15539
refl 15516
law 15541
subst 15518 15511 15388 15540 15542
+ 1 15513
= 15514 15544
refl 15512
law 15546
subst 15545 55 1 4152 15547
subst 15515 15516 15389 15543 15548
spec 13383 15388 15538
subst 15510 15512 15389 15549 15550
refl 15507
law 15552
subst 15509 15502 15389 15551 15553
+ 1 15504
= 15505 15555
refl 15503
law 15557
subst 15556 14042 51 14057 15558
subst 15506 15507 15390 15554 15559
spec 14064 15389 14065
subst 15501 15503 15390 15560 15561
refl 15452
law 15563
subst 15500 15450 15390 15562 15564
subst 15456 15457 15398 15498 15565
spec 5169 1 5170
spec 5168 15390 15567
subst 15396 15452 15398 15566 15568
subst 15396 15398 15199 15449 15569
* 304 15201
* 5165 15204
= 15572 5166
= 15204 1
* 304 304
* 5165 5165
= 15576 1
+ 304 15388
spec 13922 15388 14499
* 1 304
+ 14062 15580
* 51 5165
* 5 5165
+ 15582 15583
= 15584 1
+ 304 15580
+ 5165 15583
= 15587 13921
= 15583 1
+ 52 15184
+ 12008 412
+ 1 412
= 15591 15592
refl 15590
law 15594
subst 15593 52 1 12069 15595
spec 12076 1 12077
subst 15589 15590 15388 15596 15597
refl 15586
law 15599
subst 15588 15580 15388 15598 15600
+ 1 15583
= 15584 15602
= 15582 1
+ 14042 233
= 15605 1
+ 51 55
+ 51 233
= 15608 304
refl 15607
law 15610
subst 15609 55 1 4152 15611
+ 1 233
= 15605 15613
refl 14063
law 15615
subst 15614 14042 51 14057 15616
subst 15606 15607 304 15612 15617
spec 14064 1 14065
subst 15604 14063 304 15618 15619
refl 15581
law 15621
subst 15603 14062 304 15620 15622
subst 15585 15586 15578 15601 15623
spec 5168 304 15567
subst 15577 15581 15578 15624 15625
subst 15577 15578 15390 15579 15626
* 304 193
* 5165 6
= 15629 5166
refl 15628
law 15631
subst 15630 193 304 4240 15632
* 1 6
= 15204 15634
refl 15201
law 15636
subst 15635 193 304 4240 15637
subst 15574 15628 15575 15633 15638
subst 15574 15575 15390 15627 15639
refl 15571
law 15641
subst 15573 15201 15390 15640 15642
* 1 15204
= 15205 15644
refl 15202
law 15646
subst 15645 193 304 4240 15647
subst 15387 15571 15391 15643 15648
subst 15387 15391 15199 15570 15649
refl 15203
law 15651
subst 15386 15202 15199 15650 15652
subst 15208 15368 15209 15385 15653
subst 15208 15209 15200 15367 15654
subst 15207 15203 15200 15655 15652
+ 51 304
+ 51 15388
* 15657 15658
+ 51 5165
+ 51 15392
* 15660 15661
= 15662 1
+ 1 15397
+ 51 15664
+ 15658 15665
+ 5 15399
+ 51 15667
+ 15661 15668
= 15669 1
+ 15388 15665
+ 51 15671
+ 15392 15668
+ 51 15673
= 15674 304
= 15673 1
+ 15184 15665
+ 1 15677
+ 412 15668
+ 5 15679
= 15680 8
= 15679 1
+ 15184 15664
+ 51 15683
+ 412 15667
+ 51 15685
= 15686 304
= 15685 1
spec 15421 15397 15422
subst 15688 15415 15197 15426 15689
refl 15684
law 15691
subst 15687 15683 15197 15690 15692
spec 15257 15664 15264
subst 15682 15684 15225 15693 15694
refl 15678
law 15696
subst 15681 15677 15225 15695 15697
spec 15428 15665 15429
subst 15676 15678 15226 15698 15699
subst 15676 15226 15199 15227 15700
refl 15672
law 15702
subst 15675 15671 15199 15701 15703
+ 15661 1
+ 51 15427
= 15705 15706
spec 13923 15388 13924
spec 15707 15665 15708
subst 15670 15672 15200 15704 15709
* 51 15658
* 304 15658
+ 15711 15712
* 51 15661
* 5165 15661
+ 15714 15715
= 15716 1
+ 15658 15712
+ 15661 15715
= 15719 15705
= 15715 1
+ 1 15193
+ 15658 15722
+ 5 15210
+ 15661 15724
= 15725 1
+ 15388 15722
+ 51 15727
+ 15392 15724
+ 51 15729
= 15730 304
= 15729 1
+ 15184 15722
+ 1 15733
+ 412 15724
+ 5 15735
= 15736 8
spec 15421 15193 15422
refl 15734
law 15739
subst 15737 15733 15397 15738 15740
spec 15428 15722 15429
subst 15732 15734 15664 15741 15742
refl 15728
law 15744
subst 15731 15727 15664 15743 15745
spec 15707 15722 15708
subst 15726 15728 15665 15746 15747
* 1 15658
+ 15711 15749
* 5 15661
+ 15714 15751
= 15752 1
+ 15658 15749
+ 15661 15751
= 15755 15705
= 15751 1
+ 52 15470
+ 12008 15472
= 15759 1
+ 1 15470
+ 5 15472
= 15762 8
refl 15761
law 15764
subst 15763 15470 15193 15479 15765
+ 1 15472
= 15759 15767
refl 15758
law 15769
subst 15768 52 1 12069 15770
subst 15760 15761 15722 15766 15771
spec 12076 15388 12077
subst 15757 15758 15722 15772 15773
refl 15754
law 15775
subst 15756 15749 15722 15774 15776
+ 1 15751
= 15752 15778
= 15714 1
+ 14042 15511
+ 14042 15513
= 15782 1
+ 51 15511
+ 51 15513
= 15785 304
refl 15784
law 15787
subst 15786 15511 15388 15540 15788
= 15782 15544
refl 15781
law 15791
subst 15790 14042 51 14057 15792
subst 15783 15784 15658 15789 15793
spec 14064 15388 14065
subst 15780 15781 15658 15794 15795
refl 15750
law 15797
subst 15779 15711 15658 15796 15798
subst 15753 15754 15723 15777 15799
spec 5168 15658 15567
subst 15721 15750 15723 15800 15801
subst 15721 15723 15665 15748 15802
refl 15718
law 15804
subst 15720 15712 15665 15803 15805
+ 1 15715
= 15716 15807
refl 15713
law 15809
subst 15808 15711 15658 15796 15810
subst 15717 15718 15666 15806 15811
* 15660 1
+ 55 5166
= 15813 15814
spec 5169 304 5170
spec 15815 15658 15816
subst 15663 15713 15666 15812 15817
subst 15663 15666 15200 15710 15818
* 193 1
s 15820
* 15657 15821
* 15660 15190
= 15823 15813
= 15190 1
+ 15388 51
+ 15392 51
= 15827 1
+ 51 15184
+ 1 15829
spec 13416 15184 13418
+ 15184 51
+ 1 15832
+ 412 51
+ 5 15834
= 15835 8
= 15255 15592
spec 15 15184 1766
spec 15837 51 15838
refl 15833
law 15840
subst 15836 15832 15829 15839 15841
spec 15428 51 15429
subst 15828 15833 15830 15842 15843
subst 15828 15830 15658 15831 15844
s 15388
= 1 15827
+ 15388 0
s 15848
+ 15392 0
s 15850
= 15851 193
add0 15388
law 15853
refl 15849
law 15855
subst 15852 15848 15388 15854 15856
addS 15388 0
law 15858
subst 15828 15849 15846 15857 15859
refl 15826
law 15861
subst 15847 15826 15846 15860 15862
= 15190 193
= 15189 1
* 304 1
* 5165 5
= 15867 1
+ 55 15184
+ 233 412
= 15870 15592
refl 15869
law 15872
subst 15871 55 1 4152 15873
spec 5168 1 15567
subst 15868 15869 15388 15874 15875
= 15189 64
refl 15820
law 15878
subst 15877 193 304 4240 15879
subst 15865 15866 15388 15876 15880
refl 15821
law 15882
subst 15864 15820 15388 15881 15883
subst 15825 15846 15826 15863 15884
subst 15825 15826 15658 15845 15885
refl 15822
law 15887
subst 15824 15821 15658 15886 15888
* 1 15190
= 15191 15890
s 193
= 8883 1
+ 304 51
+ 5165 51
= 15895 1
+ 51 4211
+ 51 4214
= 15898 304
refl 15897
law 15900
subst 15899 4211 304 4213 15901
spec 13922 51 14499
subst 15896 15897 15657 15902 15903
s 304
= 1 15895
+ 304 0
s 15907
+ 5165 0
s 15909
= 15910 193
add0 304
law 15912
refl 15908
law 15914
subst 15911 15907 304 15913 15915
addS 304 0
law 15917
subst 15896 15908 15905 15916 15918
refl 15894
law 15920
subst 15906 15894 15905 15919 15921
= 8883 193
refl 15892
law 15924
subst 15923 193 304 4240 15925
subst 15893 15905 15894 15922 15926
subst 15893 15894 15657 15904 15927
* 15892 15821
refl 15929
law 15930
subst 15891 15892 15657 15928 15931
subst 15192 15822 15659 15889 15932
subst 15192 15659 15200 15819 15933
subst 15192 15200 15203 15656 15934
subst 15187 193 5 15188 15935
mp 15180 15181 15936
intro 15937
mp 15177 1766 15938
intro 15939
gen 15940
mp 196 15170 15941
intro 15942
dne 15943
intro 15944
gen 15945
mp 420 15168 15946
intro 15947
spec 198 1 1766
imp 317 4325
spec 189 0 1766
spec 15950 1 15951
mp 317 15952 1766
mp 4324 15953 4335
intro 15954
mp 192 15949 15955
intro 15956
gen 15957
mp 411 15948 15958
intro 15959
imp 398 89
all 15961
= 10601 17
imp 15963 89
all 15964
imp 15965 89
imp 15966 89
imp 688 15967
imp 15968 89
imp 15969 89
all 15970
imp 15971 89
* 193 5
spec 388 15973 1766
spec 15972 17 15974
imp 696 89
all 15976
imp 15977 89
spec 15976 1 1766
imp 10608 696
* 453 1
+ 15981 5
= 15982 584
imp 15983 89
all 15984
imp 15985 89
imp 15986 89
imp 8372 15987
imp 15988 89
imp 15989 8381
all 15990
= 391 591
imp 15992 89
all 15993
imp 15994 89
imp 15995 89
imp 257 15996
imp 15997 89
= 591 259
imp 15999 89
all 16000
imp 16001 89
imp 16002 89
imp 257 16003
imp 16004 89
imp 15998 16005
all 16006
all 16007
spec 402 112 1766
spec 16008 17 16009
spec 15991 5 16010
spec 15980 1 16011
mp 398 16012 1766
mp 266 15979 16013
intro 16014
mp 15978 1766 16015
intro 16016
gen 16017
mp 15962 15975 16018
intro 16019
dne 16020
gen 16021
gen 16022
gen 16023
mp 409 15960 16024
intro 16025
mp 397 1766 10747
intro 16027
dne 16028
mp 257 1766 16029
mp 395 1766 1766
intro 16031
intro 16032
mp 397 1766 16033
intro 16034
dne 16035
spec 536 1 1766
= 1 10760
subst 16038 391 127 1766 10770
subst 4699 391 259 10771 16039
mp 260 16037 16040
intro 16041
mp 538 1766 16042
intro 16043
gen 16044
mp 394 16036 16045
intro 16046
dne 16047
mp 263 16030 16048
intro 16049
intro 16050
gen 16051
gen 16052
gen 16053
gen 16054
mp 403 16026 16055
intro 16056
= 377 168
imp 16058 89
all 16059
imp 16060 89
imp 16061 89
imp 375 16062
imp 16063 89
imp 16064 89
all 16065
imp 16066 89
imp 387 16067
all 16068
+ 15171 5
= 16070 0
imp 16071 89
all 16072
imp 16073 89
imp 16074 89
imp 4012 16075
imp 16076 89
imp 16077 89
all 16078
imp 16079 89
ind 387
+ 58 0
= 16082 0
imp 16083 89
all 16084
imp 16085 89
imp 16086 89
imp 308 16087
imp 16088 89
spec 16078 0 1766
mp 308 1766 14443
* 193 0
+ 16092 0
= 16093 0
spec 16084 0 1766
* 6 0
+ 16096 0
= 16097 1
mul0 193
law 16099
add0 16092
law 16101
subst 16098 16092 0 16100 16102
mp 16094 16095 16103
intro 16104
mp 16086 16091 16105
intro 16106
mp 16089 16090 16107
intro 16108
mp 16080 16081 16109
+ 643 5
= 16111 371
imp 16112 89
all 16113
imp 16114 89
imp 16115 89
imp 13554 16116
imp 16117 89
imp 16118 89
all 16119
imp 16120 89
mp 381 1766 1766
intro 16122
intro 16123
mp 383 1766 16124
intro 16125
dne 16126
+ 10805 5
= 16128 633
imp 16129 89
all 16130
imp 16131 89
imp 16132 89
imp 13641 16133
imp 16134 89
imp 16135 89
all 16136
imp 16137 89
= 6 371
imp 16139 89
= 8586 633
imp 16141 89
all 16142
imp 16143 89
+ 643 168
= 16145 371
imp 16146 89
all 16147
imp 16148 89
imp 16149 89
imp 16144 16150
imp 16151 89
spec 16136 6 1766
imp 14476 89
= 8591 5
imp 16155 89
all 16156
imp 16157 89
imp 16154 16158
imp 4042 16159
spec 210 6 1766
spec 16160 371 16161
mp 9931 16162 1766
mp 16140 16163 1766
mp 16144 1766 16164
+ 376 6
= 16166 168
spec 16147 1 1766
+ 640 168
= 16169 1
s 377
s 10792
= 16172 193
refl 16171
law 16174
subst 16173 377 17 1766 16175
addS 376 5
law 16177
subst 16170 16171 168 16176 16178
mp 16167 16168 16179
intro 16180
mp 16149 16165 16181
intro 16182
mp 16152 16153 16183
intro 16184
mp 16138 1766 16185
intro 16186
+ 643 0
= 16188 371
imp 16189 89
all 16190
imp 16191 89
imp 16192 89
imp 11531 16193
imp 16194 89
spec 16136 0 1766
spec 308 112 1766
mp 11531 1766 16197
* 371 193
+ 16199 0
= 16200 168
spec 16190 193 1766
+ 11230 0
= 16203 1
+ 376 371
= 11072 1
+ 64 1
+ 64 168
= 16207 16208
= 1 633
= 1 168
refl 6
law 16212
subst 16211 6 371 1766 16213
refl 371
law 16215
subst 16210 371 6 16214 16216
+ 58 6
refl 16218
law 16219
subst 16209 6 371 16217 16220
subst 16206 16166 168 16179 16221
mulS 371 1
law 16223
add0 16199
law 16225
subst 16204 16199 16205 16224 16226
subst 16204 16205 168 16222 16227
mp 16201 16202 16228
intro 16229
mp 16192 16198 16230
intro 16231
mp 16195 16196 16232
intro 16233
mp 16138 1766 16234
intro 16235
mp 16140 16187 16236
intro 16237
dne 16238
mp 16138 1766 16239
intro 16240
gen 16241
mp 380 16127 16242
intro 16243
dne 16244
intro 16245
mp 383 1766 10963
intro 16247
dne 16248
mp 375 16246 16249
mp 16121 1766 16250
intro 16251
gen 16252
mp 386 1766 16253
intro 16254
dne 16255
intro 16256
gen 16257
mp 16069 16110 16258
gen 16259
mp 389 16057 16260
intro 16261
= 8 371
imp 16263 89
all 16264
imp 16265 89
imp 16266 356
imp 317 16267
all 16268
imp 16269 360
imp 16270 89
imp 16271 89
imp 317 16272
imp 16273 89
imp 16274 89
all 16275
imp 16276 89
imp 368 16277
all 16278
imp 216 89
all 16280
imp 16281 89
imp 16282 356
imp 317 16283
all 16284
imp 16285 200
imp 16286 89
imp 16287 89
imp 317 16288
imp 16289 89
imp 16290 89
all 16291
imp 16292 89
ind 368
= 59 168
imp 16295 89
all 16296
imp 16297 89
imp 16282 16298
imp 317 16299
all 16300
imp 102 89
imp 16301 16302
imp 16303 89
imp 16304 89
imp 308 16305
imp 16306 89
spec 16291 193 1766
= 304 0
imp 16309 89
all 16310
imp 16311 89
spec 181 0 1766
imp 108 317
imp 313 16314
all 16315
spec 125 51 1766
spec 16316 1 16317
spec 16315 0 16318
mp 317 16319 1766
mp 16282 16320 1766
mp 16312 16313 16321
intro 16322
dne 16323
intro 16324
intro 16325
gen 16326
mp 16301 1766 16327
mp 102 16328 10583
intro 16329
mp 16304 16091 16330
intro 16331
mp 16307 16308 16332
intro 16333
mp 16293 16294 16334
= 8 633
imp 16336 89
all 16337
imp 16338 89
imp 16339 356
imp 317 16340
all 16341
imp 707 89
imp 16342 16343
imp 16344 89
imp 16345 89
imp 317 16346
imp 16347 89
imp 16348 89
all 16349
imp 16350 89
* 5 168
= 304 16352
imp 16353 89
all 16354
imp 16355 89
* 17 371
= 59 16357
imp 16358 89
all 16359
imp 16360 89
imp 16266 16361
imp 317 16362
all 16363
= 113 16352
imp 16365 89
all 16366
imp 16367 89
imp 16368 89
imp 16364 16369
imp 16370 89
imp 16371 89
imp 16356 16372
imp 16373 89
spec 16349 15634 1766
= 304 168
imp 16376 89
all 16377
imp 16378 89
spec 324 1 1766
spec 323 6 16380
mp 317 16381 1766
spec 308 5 1766
mp 16379 16382 16383
mp 16356 1766 16384
imp 16211 89
= 70 112
imp 16387 89
all 16388
imp 16389 89
= 70 148
imp 16391 89
all 16392
imp 16393 89
imp 16390 16394
spec 337 1 1766
spec 336 5 16396
spec 16395 168 16397
imp 436 488
imp 317 16399
spec 16400 1 1766
mp 317 16401 1766
spec 339 17 13759
spec 209 168 11325
mp 16266 16404 1766
mp 16386 16405 1766
mp 375 16403 16406
mp 352 16402 16407
mp 356 16398 16408
mp 16361 1766 16409
intro 16410
= 64 16352
spec 16359 5 1766
= 1364 16357
subst 3622 1 168 1766 4334
* 1 371
= 376 16416
spec 66 168 1766
spec 16417 5 16418
subst 16414 168 1 16415 16419
mp 16412 16413 16420
intro 16421
mp 16361 1766 16422
intro 16423
mp 16386 16411 16424
intro 16425
dne 16426
intro 16427
intro 16428
gen 16429
mp 16364 1766 16430
= 8 16352
imp 16432 89
all 16433
imp 16434 89
spec 9720 1 9721
spec 11476 15634 16436
mp 121 16437 1766
spec 347 1 1766
spec 346 6 16439
mp 16379 16440 16383
mp 16435 16438 16441
mp 16368 16431 16442
intro 16443
mp 16371 16385 16444
intro 16445
mp 16374 16375 16446
intro 16447
intro 16448
mp 121 1766 1766
intro 16450
intro 16451
mp 361 1766 16452
intro 16453
dne 16454
mp 121 16449 16455
intro 16456
mp 359 1766 1766
intro 16458
intro 16459
mp 361 1766 16460
intro 16461
dne 16462
mp 359 16457 16463
intro 16464
mp 362 1766 1766
intro 16466
intro 16467
mp 364 1766 16468
intro 16469
dne 16470
mp 362 16465 16471
intro 16472
mp 364 1766 9888
intro 16474
dne 16475
mp 317 16473 16476
intro 16477
mp 365 16478 1766
mp 16351 1766 16479
intro 16480
gen 16481
mp 367 1766 16482
intro 16483
dne 16484
intro 16485
gen 16486
mp 16279 16335 16487
gen 16488
mp 370 16262 16489
intro 16490
+ 12011 1
= 16492 69
imp 16493 89
all 16494
imp 16495 89
= 25 12011
imp 16497 89
all 16498
imp 16499 89
= 113 12805
imp 16501 89
all 16502
imp 16503 89
+ 12805 1
= 16505 5
imp 16506 89
all 16507
imp 16508 89
imp 16509 121
imp 16504 16510
spec 11477 12008 11478
spec 16511 59 16512
= 5 12008
spec 11332 12008 11333
= 1 12011
refl 12008
law 16517
subst 16516 12008 5 6688 16518
mp 16514 16515 16519
mp 16500 16513 16520
= 16505 148
imp 16522 89
all 16523
imp 16524 89
imp 317 16525
imp 13576 16526
= 147 4244
imp 16528 89
all 16529
imp 16530 89
imp 108 16531
imp 11523 16532
all 16533
= 4259 148
imp 16535 89
all 16536
imp 16537 89
imp 108 16538
imp 2924 16539
all 16540
all 16541
spec 157 5 1766
spec 16542 5 16543
spec 16534 51 16544
spec 16527 1 16545
mp 9923 16546 9925
mp 317 16547 1766
mp 16496 16521 16548
intro 16549
gen 16550
gen 16551
mp 348 16491 16552
intro 16553
+ 6977 1
= 16555 4214
imp 16556 89
all 16557
imp 16558 89
= 7028 18
imp 16560 89
all 16561
imp 16562 89
imp 16563 1314
all 16564
spec 166 5 1766
spec 16565 1 16566
spec 164 51 16567
= 169 4214
imp 16569 89
all 16570
imp 16571 89
= 16555 168
imp 16573 89
all 16574
imp 16575 89
+ 5176 1
= 16577 371
imp 16578 89
all 16579
imp 16580 89
= 16577 5
imp 16582 89
all 16583
imp 16584 89
imp 4042 16585
imp 16581 16586
+ 5181 1
= 16588 17
imp 16589 89
all 16590
imp 16591 89
= 16588 5
imp 16593 89
all 16594
imp 16595 89
imp 108 16596
imp 16592 16597
all 16598
spec 125 4214 1766
spec 16599 6 16600
spec 16587 4211 16601
= 4214 6
imp 14479 16585
spec 110 4214 1766
spec 16604 6 16605
subst 16211 6 5165 14492 16213
subst 14479 5165 6 16607 14477
mp 16603 16606 16608
mp 16576 16602 16609
= 7 4214
imp 16611 89
all 16612
imp 16613 89
= 737 168
imp 16615 89
all 16616
imp 16617 89
imp 186 4042
imp 16618 16619
spec 7785 193 7786
spec 16620 4211 16621
mp 173 16622 1766
= 193 4211
spec 4206 4211 4207
subst 4215 4211 304 4213 4231
subst 4205 304 4211 16626 4240
mp 16624 16625 16627
mp 16614 16623 16628
mp 16572 16610 16629
mp 16559 16568 16630
intro 16631
gen 16632
gen 16633
mp 341 16554 16634
intro 16635
= 1413 421
imp 16637 89
all 16638
imp 16639 89
* 112 64
= 16641 69
spec 16638 64 1766
* 127 4637
= 16644 1
* 326 5
* 4244 17
= 16647 1364
refl 16646
law 16649
subst 16648 326 17 1766 16650
= 1 16647
spec 6900 5 6901
subst 16652 16646 16641 16653 16650
subst 16645 16646 69 16651 16654
mp 16642 16643 16655
intro 16656
mp 16640 1766 16657
intro 16658
gen 16659
mp 329 1766 16660
intro 16661
dne 16662
intro 16663
gen 16664
gen 16665
gen 16666
mp 338 16636 16667
intro 16668
+ 14042 1
= 16670 69
imp 16671 89
all 16672
imp 16673 89
= 304 14042
imp 16675 89
all 16676
imp 16677 89
= 16670 5
imp 16679 89
all 16680
imp 16681 89
imp 16682 317
imp 16678 16683
spec 16316 14042 16317
spec 16684 59 16685
= 51 14042
= 51 1
imp 16688 317
spec 110 51 1766
spec 16689 14042 16690
= 1 14042
refl 14042
law 16693
subst 16692 14042 51 14057 16694
mp 16687 16691 16695
mp 16678 16686 16696
= 16670 148
imp 16698 89
all 16699
imp 16700 89
imp 317 16701
imp 565 16702
= 11542 4244
imp 16704 89
all 16705
imp 16706 89
imp 108 16707
imp 432 16708
all 16709
spec 11557 5 11558
spec 16710 51 16711
spec 16703 1 16712
mp 313 16713 1766
mp 317 16714 1766
mp 16674 16697 16715
intro 16716
intro 16717
gen 16718
gen 16719
mp 325 16669 16720
intro 16721
imp 97 308
spec 175 0 1766
spec 16723 1 16724
mp 97 16725 4050
gen 16726
mp 309 16722 16727
intro 16728
= 51 240
imp 16730 89
all 16731
imp 16732 89
imp 16733 89
imp 238 16734
imp 16735 89
= 51 259
imp 16737 89
all 16738
imp 16739 89
imp 16740 89
imp 257 16741
imp 16742 89
s 6074
+ 16744 1
= 16745 273
imp 16746 89
all 16747
imp 16748 89
+ 278 6074
= 51 16750
imp 16751 89
all 16752
imp 16753 89
imp 16754 89
imp 16749 16755
imp 16756 89
imp 16743 16757
imp 251 16758
all 16759
all 16760
imp 16736 89
imp 16761 16762
imp 16763 89
imp 16764 89
imp 16736 16765
imp 16766 89
imp 16767 89
all 16768
imp 16769 89
spec 300 51 1766
s 14042
= 232 16772
imp 16773 89
all 16774
imp 16775 89
* 1 16772
+ 16777 51
= 51 16778
imp 16779 89
all 16780
imp 16781 89
imp 16782 89
imp 16776 16783
imp 16784 89
* 168 51
s 16786
= 7 16787
imp 16788 89
all 16789
imp 16790 89
* 1 16787
+ 16792 5
= 51 16793
imp 16794 89
all 16795
imp 16796 89
imp 16797 89
imp 16791 16798
imp 16799 89
+ 5010 1
* 271 51
s 16802
= 16801 16803
imp 16804 89
all 16805
imp 16806 89
* 1 16803
+ 16808 4990
= 51 16809
imp 16810 89
all 16811
imp 16812 89
imp 16813 89
imp 16807 16814
imp 16815 89
imp 16800 16816
imp 251 16817
all 16818
all 16819
imp 16785 89
imp 16820 16821
imp 16822 89
imp 16823 89
imp 16785 16824
imp 16825 89
spec 16768 51 1766
+ 231 0
= 16828 16772
spec 16774 0 1766
= 16828 1
+ 51 51
= 1 16772
= 16772 1
= 1 16832
= 16832 1
+ 51 0
s 16837
= 16838 193
add0 51
law 16840
refl 16838
law 16842
subst 16839 16837 51 16841 16843
addS 51 0
law 16845
subst 16836 16838 231 16844 16846
refl 16832
law 16848
subst 16835 16832 231 16847 16849
= 16772 193
refl 16772
law 16852
subst 16851 14042 51 14057 16853
subst 16834 231 16832 16850 16854
subst 16833 16772 16832 16855 16853
+ 16832 0
add0 16832
law 16858
= 16828 4217
refl 16828
law 16861
subst 16860 231 16832 16850 16862
subst 16831 16857 16832 16859 16863
subst 16831 16832 16772 16856 16864
mp 16829 16830 16865
intro 16866
mp 16776 1766 16867
* 0 16772
+ 16869 51
= 51 16870
spec 16780 0 1766
= 1 16870
= 16870 1
+ 0 51
spec 3 51 1766
= 16870 4211
= 16869 1
* 0 16832
spec 49 16832 1766
= 16869 48
refl 16869
law 16882
subst 16881 16772 16832 16855 16883
subst 16878 16879 0 16880 16884
refl 16870
law 16886
subst 16877 16869 0 16885 16887
subst 16874 16875 51 16876 16888
subst 16873 16870 51 16889 16887
mp 16871 16872 16890
intro 16891
mp 16782 16868 16892
intro 16893
mp 16785 1766 16894
mp 16820 1766 9987
mp 16785 16896 16894
intro 16897
mp 16823 16895 16898
intro 16899
mp 16826 16827 16900
intro 16901
mp 16770 16771 16902
intro 16903
gen 16904
mp 303 16729 16905
intro 16906
imp 117 89
= 221 220
= 220 6042
= 17 112
imp 16910 16911
imp 14448 16912
= 6042 221
imp 16914 1699
imp 1314 16915
all 16916
spec 226 5 1766
spec 16917 17 16918
spec 16913 1 16919
imp 16343 436
spec 206 17 1766
spec 16921 5 16922
mp 16908 16923 1766
mp 447 16920 16924
* 112 6
= 1 16926
refl 220
law 16928
subst 16927 220 221 1766 16929
mp 16909 16925 16930
subst 1509 5 17 16931 3298
mp 37 1766 16932
intro 16933
= 6042 220
imp 16935 2359
imp 132 16936
* 127 193
= 16938 221
= 127 5
imp 16939 16940
imp 3172 16941
all 16942
spec 226 17 1766
spec 16943 5 16944
spec 16937 1 16945
mp 117 16946 1766
mp 222 16947 1766
mp 37 1766 16948
intro 16949
mp 16908 16934 16950
intro 16951
dne 16952
intro 16953
gen 16954
gen 16955
gen 16956
mp 230 16907 16957
intro 16958
= 15634 0
= 127 128
= 1 5186
refl 5184
law 16963
subst 16962 5184 112 5190 16964
subst 16961 0 1 4335 16965
subst 2904 113 17 1766 16966
intro 16967
= 16207 0
= 12642 0
imp 16970 191
spec 218 64 1766
spec 16971 1 16972
+ 4637 5
= 16974 1
= 1 16352
mulS 1 5
law 16977
refl 15634
law 16979
subst 16976 15634 16207 16978 16980
subst 16975 15634 0 1766 16981
mp 16969 16973 16982
mp 191 16968 16983
intro 16984
+ 16926 15634
+ 16926 0
= 16986 16987
+ 1 16352
= 16989 4217
= 16352 0
imp 16990 16991
+ 1 16357
= 16993 13
= 16357 5
imp 16994 16995
all 16996
spec 46 15634 1766
spec 16997 0 16998
spec 16992 16926 16999
* 127 168
+ 17001 16352
= 17002 1
* 113 6
* 7027 168
= 17005 1
* 17 6
* 112 168
= 17008 1
+ 17001 0
= 1 17010
add0 16926
law 17012
refl 16987
law 17014
subst 17011 16987 16926 17013 17015
= 1 17001
refl 16926
law 17018
subst 17017 16926 17007 1766 17019
subst 17009 16926 16987 17016 17020
* 1 168
= 17005 17022
refl 17004
law 17024
subst 17023 113 17 1766 17025
subst 17006 17007 16987 17021 17026
+ 4990 112
+ 64 17028
+ 1 17029
= 1 17005
* 6978 5165
+ 5 127
* 17033 6950
= 17034 1
+ 1 64
+ 17036 17028
+ 14722 1
+ 5 12642
= 17038 17039
spec 22 64 11957
spec 17040 17028 17041
* 1 5165
* 112 5165
+ 17043 17044
* 5 6950
* 127 6950
+ 17046 17047
= 17048 1
+ 17036 17044
+ 14722 17047
= 17051 17038
= 17047 1
+ 112 4990
spec 5178 4990 5179
+ 12805 148
* 127 51
+ 17057 146
= 17058 1
+ 112 148
+ 127 146
= 17061 128
refl 17060
law 17063
subst 17062 148 4990 5004 17064
= 17058 5155
spec 53 112 1766
refl 17056
law 17068
subst 17066 12805 112 17067 17069
subst 17059 17060 17054 17065 17070
* 127 304
+ 17057 1413
= 17072 17073
spec 14789 51 14790
spec 17074 5 17075
subst 17053 17056 17054 17071 17076
subst 17053 17054 17028 17055 17077
refl 17050
law 17079
subst 17052 17044 17028 17078 17080
+ 1 17047
= 17048 17082
= 17046 1
+ 52 64
+ 12008 4637
+ 1 4637
= 17086 17087
refl 17085
law 17089
subst 17088 52 1 12069 17090
spec 12076 5 12077
subst 17084 17085 17036 17091 17092
refl 17045
law 17094
subst 17083 17043 17036 17093 17095
subst 17049 17050 17037 17081 17096
* 17033 1
+ 59 1413
= 17098 17099
spec 79 112 12087
spec 17100 5165 17101
subst 17035 17045 17037 17097 17102
subst 17035 17037 17030 17042 17103
* 6978 6
* 17033 168
= 17106 17098
refl 17105
law 17108
subst 17107 6 5165 14492 17109
spec 5178 1 5179
subst 17023 113 6978 17111 17025
subst 17006 17105 17032 17110 17112
subst 17006 17032 17030 17104 17113
subst 17031 17004 17030 17114 17025
+ 17028 17036
+ 4995 127
+ 17117 14722
= 17118 1
+ 64 112
+ 1 17120
+ 4990 17121
+ 4637 127
+ 5 17123
+ 4995 17124
= 17125 1
+ 4990 17120
+ 1 17127
+ 4995 17123
+ 5 17129
= 17130 8
+ 4995 12642
+ 4637 4996
= 17132 17133
spec 14895 64 14896
spec 17134 112 17135
refl 17128
law 17137
subst 17131 17127 17029 17136 17138
spec 14895 1 14896
spec 13910 17120 17140
subst 17126 17128 17030 17139 17141
+ 112 17036
+ 4990 17143
+ 127 14722
+ 4995 17145
= 17146 4996
= 17145 1
+ 112 64
+ 1 17149
+ 127 4637
+ 5 17151
= 17152 8
spec 5178 64 5179
refl 17150
law 17155
subst 17153 17149 17120 17154 17156
spec 7011 64 12412
subst 17148 17150 17121 17157 17158
refl 17144
law 17160
subst 17147 17143 17121 17159 17161
+ 17117 1
+ 4995 128
= 17163 17164
+ 869 5
+ 17166 1
= 17167 14891
all 17168
spec 23 4990 1766
spec 17169 112 17170
spec 17165 17036 17171
subst 17119 17144 17122 17162 17172
subst 17119 17122 17030 17142 17173
+ 17028 15634
+ 17117 16352
= 17176 17163
= 16352 1
= 16352 59
subst 17179 6 5165 14492 16980
subst 17178 17043 17036 17093 17180
refl 17175
law 17182
subst 17177 15634 17036 17181 17183
= 17002 16989
= 17001 1
= 17001 1413
subst 17187 6 5165 14492 17019
subst 17186 17044 17028 17078 17188
refl 16986
law 17190
subst 17185 16926 17028 17189 17191
subst 17003 17175 17116 17184 17192
subst 17003 17116 17030 17174 17193
subst 17003 17030 17004 17115 17194
subst 17003 17004 16987 17027 17195
mp 16988 17000 17196
mp 16960 16985 17197
mp 2359 1766 17198
intro 17199
gen 17200
mp 116 1766 17201
intro 17202
dne 17203
intro 17204
intro 17205
gen 17206
gen 17207
gen 17208
mp 227 16959 17209
intro 17210
+ 5 193
= 17212 0
= 193 0
imp 17213 17214
imp 217 17215
all 17216
= 4217 0
imp 17218 1562
ind 217
mp 17219 17220 3681
= 9 0
nz 8
law 17223
s 18
= 17225 1
+ 17 6
= 1 17227
addS 5 1
law 17229
refl 17212
law 17231
subst 17228 17212 9 17230 17232
subst 17226 17212 0 1766 17233
mp 17222 17224 17234
intro 17235
dne 17236
intro 17237
intro 17238
gen 17239
mp 17217 17221 17240
gen 17241
mp 219 17211 17242
intro 17243
spec 7785 1 7786
spec 4044 5 17245
spec 8870 1 8871
mp 108 17247 1766
mp 187 17248 1766
mp 186 17246 17249
mp 204 17250 1766
mp 9968 9969 17251
intro 17252
dne 17253
intro 17254
intro 17255
gen 17256
gen 17257
mp 215 17244 17258
intro 17259
mp 192 15949 1766
spec 1442 1 1766
+ 633 5
= 17263 1
= 1 133
refl 135
law 17266
subst 17265 135 17 1766 17267
subst 1921 17 135 17268 7467
= 17263 128
+ 51 6978
+ 112 193
+ 127 6
= 1 17273
= 17273 1
+ 127 5165
= 17276 1
+ 51 7027
= 17278 304
refl 7007
law 17280
subst 17279 113 6978 17111 17281
+ 127 304
+ 51 128
= 17283 17284
spec 12404 51 12405
spec 17285 1 17286
subst 17277 7007 17271 17282 17287
= 17273 128
refl 17272
law 17290
subst 17289 193 304 4240 17291
subst 17275 7006 17271 17288 17292
subst 17274 17272 17271 17293 17291
+ 5141 1
+ 5143 5
= 17296 1
+ 5143 1
= 17298 17284
spec 13923 112 13924
spec 17299 1 17300
subst 17297 7007 17271 17282 17301
= 17263 13
refl 737
law 17304
subst 17303 371 5141 5200 17305
subst 17264 17295 17271 17302 17306
subst 17264 17271 17272 17294 17307
subst 17270 193 5 15188 17308
subst 17264 135 17 17269 17309
mp 4035 17262 17310
intro 17311
mp 1444 1766 17312
intro 17313
gen 17314
mp 196 17261 17315
intro 17316
dne 17317
mp 4038 1766 17318
intro 17319
= 112 113
subst 17321 0 1 4335 6726
subst 8068 25 5 1766 17322
mp 37 1766 17323
intro 17324
dne 17325
mp 4038 1766 17326
intro 17327
mp 192 17320 17328
intro 17329
dne 17330
mp 4038 1766 17331
intro 17332
gen 17333
mp 107 1766 17334
intro 17335
dne 17336
intro 17337
intro 17338
gen 17339
gen 17340
mp 211 17260 17341
intro 17342
imp 186 89
= 8 168
imp 17345 89
all 17346
imp 17347 89
imp 17344 17348
all 17349
imp 206 17350
all 17351
imp 97 89
imp 17353 16282
all 17354
ind 206
mp 97 1766 4050
intro 17357
dne 17358
intro 17359
gen 17360
mp 17355 17356 17361
= 25 371
imp 17363 89
all 17364
imp 17365 89
spec 175 1 1766
spec 174 17 17367
spec 16921 1 1766
= 634 6
imp 17370 89
all 17371
imp 17372 89
imp 707 17373
spec 175 17 1766
spec 17374 1 17375
mp 121 17376 1766
subst 7782 193 5 15188 17377
mp 4038 1766 17378
intro 17379
mp 360 17369 17380
mp 352 17368 17381
subst 16339 193 5 15188 17382
mp 17366 1766 17383
intro 17384
gen 17385
mp 196 17261 17386
intro 17387
dne 17388
mp 17348 1766 17389
intro 17390
spec 97 6 1766
subst 16266 0 1 4335 17392
mp 17348 1766 17393
intro 17394
mp 192 17391 17395
intro 17396
dne 17397
intro 17398
gen 17399
intro 17400
gen 17401
mp 17352 17362 17402
mp 207 17343 17403
intro 17404
imp 17214 89
= 6 193
imp 17407 89
all 17408
imp 17409 89
imp 17406 17410
imp 198 17411
all 17412
= 0 193
imp 17414 89
all 17415
imp 17416 89
imp 1571 17417
ind 198
dne 3466
intro 17420
mp 17418 17419 17421
= 193 193
spec 17408 1 1766
refl 193
law 17425
mp 17423 17424 17426
intro 17427
intro 17428
intro 17429
gen 17430
mp 17413 17422 17431
mp 199 17405 17432
intro 17433
mp 186 17246 1766
spec 110 1 1766
spec 109 5 17436
subst 1509 5 1 1766 3298
mp 3622 17437 17438
mp 204 17435 17439
mp 9968 9969 17440
intro 17441
intro 17442
gen 17443
gen 17444
mp 190 17434 17445
intro 17446
nz 1
law 17448
= 17212 4219
+ 1 6
= 17451 4217
= 6 0
imp 17452 17453
+ 1 168
= 17455 13
= 168 5
imp 17456 17457
all 17458
spec 46 193 1766
spec 17459 0 17460
spec 17454 5 17461
= 17227 1
= 1 6720
refl 4219
law 17465
subst 17464 4219 5 14482 17466
subst 14461 5 4219 17467 1766
+ 17 5165
= 17469 1
+ 17 304
= 17471 14470
spec 12248 51 12249
spec 17472 1 17473
subst 17470 13415 14458 14468 17474
= 17227 25
subst 17476 193 304 4240 17232
subst 17463 13414 14458 17475 17477
subst 17463 14458 7 14497 17478
subst 17463 7 4219 17468 17479
mp 17450 17462 17480
mp 17214 17449 17481
mp 89 1766 17482
intro 17483
gen 17484
mp 179 1766 17485
intro 17486
dne 17487
intro 17488
gen 17489
mp 182 17447 17490
intro 17491
spec 16616 1 1766
+ 371 5
= 17494 193
= 1 135
refl 25
law 17497
subst 17496 25 5 1766 17498
subst 1509 5 25 17499 3298
= 17494 1
+ 51 42
s 25
s 135
= 1 17504
= 17504 1
+ 42 51
+ 5 112
+ 17508 51
= 17509 1
+ 1 6950
spec 13416 17 13418
+ 1 6977
+ 5 5176
= 17514 8
refl 17513
law 17516
subst 17515 6977 6950 6981 17517
+ 17508 1
= 17519 12246
spec 22 17 11957
spec 17520 51 17521
subst 17510 17513 17511 17518 17522
subst 17510 17511 17502 17512 17523
s 42
= 1 17509
+ 42 0
s 17527
+ 17508 0
s 17529
= 17530 193
add0 42
law 17532
refl 17528
law 17534
subst 17531 17527 42 17533 17535
addS 42 0
law 17537
subst 17510 17528 17525 17536 17538
refl 17507
law 17540
subst 17526 17507 17525 17539 17541
= 17504 193
spec 6979 1 6980
refl 17503
law 17545
subst 17543 25 42 17544 17546
subst 17506 17525 17507 17542 17547
subst 17506 17507 17502 17524 17548
subst 17505 17503 17502 17549 17546
+ 5141 5
= 17551 1
+ 51 135
= 17553 304
refl 14470
law 17555
subst 17554 25 42 17544 17556
= 17295 7007
spec 13923 17 13924
spec 17558 1 17559
subst 17552 14470 17502 17557 17560
= 17494 13
refl 169
law 17563
subst 17562 168 6950 6995 17564
subst 17501 14469 17502 17561 17565
subst 17501 17502 17503 17550 17566
subst 17495 25 5 17500 17567
mp 170 17493 17568
intro 17569
mp 16618 1766 17570
intro 17571
gen 17572
mp 107 1766 17573
intro 17574
dne 17575
intro 17576
gen 17577
gen 17578
mp 176 17492 17579
intro 17580
spec 130 1 1766
+ 113 5
= 17583 18
= 7028 113
= 7027 112
imp 17585 17586
= 9420 8
= 9419 5
imp 17588 17589
all 17590
spec 40 113 1766
spec 17591 17 17592
spec 17587 5 17593
+ 7027 17
= 17595 1
+ 1 17508
+ 133 5
= 1 17598
= 17598 1
+ 6945 5
= 17601 1
+ 5 6978
spec 32 112 12264
+ 17 7027
= 17605 25
refl 12246
law 17607
subst 17606 113 6978 17111 17608
+ 6945 1
+ 17 128
= 17610 17611
spec 11915 112 11916
spec 17612 1 17613
subst 17602 12246 17603 17609 17614
subst 17602 17603 17597 17604 17615
= 17598 13
spec 5178 5 5179
refl 159
law 17619
subst 17617 135 17508 17618 17620
subst 17600 17519 17597 17616 17621
subst 17599 159 17597 17622 17620
+ 6978 5
+ 17033 17
= 17625 1
+ 1 135
+ 5 133
= 17628 8
refl 17627
law 17630
subst 17629 135 17508 17618 17631
+ 17033 1
= 17633 7010
spec 22 112 11957
spec 17634 5 17635
subst 17626 17627 17597 17632 17636
= 17595 42
refl 17583
law 17639
subst 17638 113 6978 17111 17640
subst 17596 17624 17597 17637 17641
subst 17596 17597 159 17623 17642
subst 17596 159 18 1766 17643
mp 17584 17594 17644
mp 114 17582 17645
intro 17646
mp 132 1766 17647
intro 17648
gen 17649
mp 162 1766 17650
intro 17651
dne 17652
intro 17653
gen 17654
gen 17655
gen 17656
mp 167 17581 17657
intro 17658
= 5082 146
imp 17660 89
all 17661
imp 17662 89
= 5094 1123
imp 17664 89
all 17665
imp 17666 89
+ 4990 1413
+ 1123 17668
= 17669 146
spec 17665 17668 1766
+ 4995 64
+ 4941 17672
= 17673 1043
= 1 11803
refl 547
law 17676
subst 17675 547 127 1766 17677
subst 1955 127 547 17678 10763
* 11803 5
+ 4995 17680
+ 4941 17681
* 11803 1
= 17682 17683
= 1 7027
refl 113
law 17686
subst 17685 113 17 1766 17687
subst 1921 17 113 17688 7467
= 17682 1
+ 4990 869
+ 6062 17691
+ 64 17692
* 547 113
* 11803 7027
= 1 17695
= 17695 1
+ 5 267
* 17698 6978
+ 17 584
* 17700 17033
= 17701 1
+ 64 4990
+ 6062 869
+ 17703 17704
+ 4637 4995
+ 922 8315
+ 17706 17707
= 17708 1
+ 4990 17704
+ 64 17710
+ 4995 17707
+ 4637 17712
= 17713 12642
+ 4995 11885
+ 922 4996
= 17715 17716
spec 14895 6062 14896
spec 17717 869 17718
refl 17711
law 17720
subst 17714 17710 17692 17719 17721
+ 17706 1
= 17723 17133
spec 12752 4990 12753
spec 17724 17704 17725
subst 17709 17711 17693 17722 17726
* 5 6978
* 267 6978
+ 17728 17729
* 17 17033
* 584 17033
+ 17731 17732
= 17733 1
+ 17703 17729
+ 17706 17732
= 17736 17723
= 17732 1
+ 1268 1123
+ 4291 4941
= 17740 1
+ 6062 1123
+ 922 4941
= 17743 11885
spec 12473 112 12474
refl 17742
law 17746
subst 17744 1123 869 17745 17747
+ 1 4941
= 17740 17749
refl 17739
law 17751
subst 17750 1268 6062 12475 17752
subst 17741 17742 17704 17748 17753
* 584 8
+ 4291 1643
= 17755 17756
* 591 8
+ 4666 1888
= 17758 17759
all 17760
spec 74 267 1766
spec 17761 1 17762
spec 17757 112 17763
subst 17738 17739 17704 17754 17764
refl 17735
law 17766
subst 17737 17729 17704 17765 17767
+ 1 17732
= 17733 17769
= 17731 1
+ 59 4990
+ 69 4995
= 17773 4997
refl 17772
law 17775
subst 17774 59 64 13968 17776
spec 12025 1 12026
spec 72 112 17778
subst 17771 17772 17703 17777 17779
refl 17730
law 17781
subst 17770 17728 17703 17780 17782
subst 17734 17735 17705 17768 17783
* 17700 1
+ 70 1643
= 17785 17786
* 135 1
+ 326 59
= 17788 17789
all 17790
spec 80 5 1766
spec 17791 267 17792
spec 17787 6978 17793
subst 17702 17730 17705 17784 17794
subst 17702 17705 17693 17727 17795
* 17698 113
* 17700 7027
= 17798 17785
refl 17797
law 17800
subst 17799 113 6978 17111 17801
* 1 7027
= 17695 17803
spec 12117 5 12118
refl 17694
law 17806
subst 17804 547 17698 17805 17807
subst 17697 17797 17699 17802 17808
subst 17697 17699 17693 17796 17809
subst 17696 17694 17693 17810 17807
+ 6062 4990
+ 64 17812
+ 869 17813
+ 922 4995
+ 4637 17815
+ 8315 17816
= 17817 1
+ 869 17812
+ 64 17819
+ 8315 17815
+ 4637 17821
= 17822 12642
= 17821 1
+ 869 4990
+ 6062 17825
+ 8315 4995
+ 922 17827
= 17828 11885
+ 8315 1
+ 1 8315
= 17830 17831
spec 15 869 1766
spec 17832 4990 17833
refl 17826
law 17835
subst 17829 17825 17691 17834 17836
+ 8315 11885
+ 922 17830
= 17838 17839
+ 8342 8
+ 8342 1
+ 5 17842
= 17841 17843
all 17844
spec 34 869 1766
spec 17845 6062 17846
spec 17840 4990 17847
subst 17824 17826 17692 17837 17848
refl 17820
law 17850
subst 17823 17819 17692 17849 17851
+ 8315 12642
+ 4637 17830
= 17853 17854
spec 17845 64 17846
spec 17855 17812 17856
subst 17818 17820 17693 17852 17857
* 547 1
+ 4990 17859
+ 869 17860
+ 8315 17681
= 17862 17830
= 17681 1
+ 64 6062
+ 4990 17865
+ 4637 922
+ 4995 17867
= 17868 1
+ 4990 6062
+ 64 17870
+ 4995 922
+ 4637 17872
= 17873 12642
spec 4998 6062 4999
refl 17871
law 17876
subst 17874 17870 17812 17875 17877
spec 17134 6062 17135
subst 17869 17871 17813 17878 17879
= 17681 4996
= 17680 1
* 17698 1
* 17700 5
= 17884 1
+ 59 1268
+ 69 4291
= 17887 1
+ 64 1268
+ 4637 4291
= 17890 12642
refl 17889
law 17892
subst 17891 1268 6062 12475 17893
= 17887 12479
refl 17886
law 17896
subst 17895 59 64 13968 17897
subst 17888 17889 17865 17894 17898
spec 17787 1 17793
subst 17885 17886 17865 17899 17900
= 17680 64
refl 17859
law 17903
subst 17902 547 17698 17805 17904
subst 17882 17883 17865 17901 17905
refl 17860
law 17907
subst 17881 17859 17865 17906 17908
subst 17864 17866 17813 17880 17909
refl 17861
law 17911
subst 17863 17860 17813 17910 17912
+ 1 17681
= 17682 17914
+ 1123 17860
refl 17916
law 17917
subst 17915 1123 869 17745 17918
subst 17690 17861 17814 17913 17919
subst 17690 17814 17693 17858 17920
subst 17690 17693 17694 17811 17921
subst 17684 113 17 17689 17922
subst 17674 547 127 17679 17923
mp 17670 17671 17924
intro 17925
mp 17667 1766 17926
intro 17927
gen 17928
mp 116 1766 17929
intro 17930
dne 17931
mp 17663 1766 17932
intro 17933
gen 17934
mp 131 1766 17935
intro 17936
dne 17937
intro 17938
intro 17939
gen 17940
gen 17941
gen 17942
gen 17943
mp 158 17659 17944
intro 17945
+ 6942 1
= 17947 133
imp 17948 89
all 17949
imp 17950 89
+ 1126 1
= 17952 6942
imp 17953 89
all 17954
imp 17955 89
+ 6942 8
= 17957 133
spec 17954 8 1766
+ 1126 18
= 17960 6978
+ 11803 1
= 17960 17962
= 17960 1
+ 5 7002
+ 1 17965
+ 547 113
+ 11803 7027
= 1 17968
= 17968 1
+ 17698 6978
+ 17700 17033
= 17972 1
+ 1 7002
+ 5 17974
spec 32 7002 12264
+ 267 6978
+ 5 17977
+ 584 17033
+ 17 17979
= 17980 25
= 17979 1
+ 1 6942
+ 5 1126
= 17984 8
spec 12117 112 12118
refl 17983
law 17987
subst 17985 6942 7002 17986 17988
+ 591 8
+ 5 1842
= 17990 17991
all 17992
spec 34 267 1766
spec 17993 1 17994
spec 6969 112 17995
subst 17982 17983 17974 17989 17996
refl 17978
law 17998
subst 17981 17977 17974 17997 17999
+ 17700 1
+ 17 1592
= 18001 18002
spec 11915 267 11916
spec 18003 6978 18004
subst 17973 17978 17975 18000 18005
subst 17973 17975 17966 17976 18006
+ 17698 113
+ 17700 7027
= 18009 18001
refl 18008
law 18011
subst 18010 113 6978 17111 18012
+ 1 7027
= 17968 18014
refl 17967
law 18016
subst 18015 547 17698 17805 18017
subst 17970 18008 17971 18013 18018
subst 17970 17971 17966 18007 18019
subst 17969 17967 17966 18020 18017
+ 7002 13
+ 127 584
+ 18023 11966
= 18024 1
+ 1 17698
+ 112 18026
+ 5 17700
+ 127 18028
= 18029 1
+ 112 17698
+ 1 18031
+ 127 17700
+ 5 18033
= 18034 8
+ 127 25
= 18036 17611
spec 12404 5 12405
spec 18037 267 18038
refl 18032
law 18040
subst 18035 18031 17965 18039 18041
spec 7011 17698 12412
subst 18030 18032 17966 18042 18043
+ 267 13
+ 112 18045
+ 584 11966
+ 127 18047
= 18048 128
= 18047 1
+ 1 547
+ 5 11803
= 18052 8
refl 18051
law 18054
subst 18053 547 17698 17805 18055
spec 6969 5 17995
subst 18050 18051 18026 18056 18057
refl 18046
law 18059
subst 18049 18045 18026 18058 18060
+ 18023 1
+ 127 1592
= 18062 18063
+ 547 1
= 18065 12401
all 18066
spec 23 112 1766
spec 18067 267 18068
spec 18064 13 18069
subst 18025 18046 18027 18061 18070
subst 18025 18027 17966 18044 18071
+ 7002 8
+ 18023 18
= 18074 18062
refl 18073
law 18076
subst 18075 8 13 12206 18077
+ 1 18
= 17960 18079
refl 17957
law 18081
subst 18080 6942 7002 17986 18082
subst 17964 18073 18022 18078 18083
subst 17964 18022 17966 18072 18084
subst 17964 17966 17967 18021 18085
subst 17963 113 17 17689 18086
subst 17961 547 127 17679 18087
mp 17958 17959 18088
intro 18089
mp 17956 1766 18090
intro 18091
gen 18092
mp 116 1766 18093
intro 18094
dne 18095
mp 17951 1766 18096
intro 18097
gen 18098
mp 131 1766 18099
intro 18100
dne 18101
intro 18102
intro 18103
gen 18104
gen 18105
gen 18106
gen 18107
mp 145 17946 18108
intro 18109
= 7009 17
spec 2922 8 1766
+ 267 18
= 18113 1
= 18113 13
= 1 9419
subst 18116 7027 112 1766 9541
subst 1749 112 7027 18117 4702
+ 1 17033
+ 9419 5
= 1 18120
= 18120 1
+ 9724 5
= 18123 1
+ 5 5177
spec 32 127 12264
+ 17 547
= 18127 25
spec 6958 1 6959
refl 7010
law 18130
subst 18128 128 5177 18129 18131
+ 9724 1
+ 17 1329
= 18133 18134
spec 11915 127 11916
spec 18135 1 18136
subst 18124 7010 18125 18132 18137
subst 18124 18125 18119 18126 18138
= 18120 13
spec 6958 5 6959
refl 7028
law 18142
subst 18140 7027 17033 18141 18143
subst 18122 17633 18119 18139 18144
subst 18121 7028 18119 18145 18143
+ 127 13
+ 267 11966
= 18148 1
+ 5 9419
= 18150 8
refl 18014
law 18152
subst 18151 7027 17033 18141 18153
spec 6970 1 6971
spec 12403 5 18155
subst 18149 18014 18119 18154 18156
= 18113 1329
refl 7009
law 18159
subst 18158 8 13 12206 18160
subst 18114 18147 18119 18157 18161
subst 18114 18119 7028 18146 18162
subst 18115 7027 112 18118 18163
subst 18114 113 17 17689 18164
mp 18111 18112 18165
intro 18166
mp 2924 1766 18167
intro 18168
gen 18169
mp 116 1766 18170
intro 18171
dne 18172
mp 1314 1766 18173
intro 18174
gen 18175
mp 116 1766 18176
intro 18177
dne 18178
intro 18179
intro 18180
gen 18181
gen 18182
gen 18183
mp 126 18110 18184
intro 18185
= 4219 1
spec 106 0 1766
= 6720 1
subst 18189 5 1 1766 14482
mp 18187 18188 18190
intro 18191
intro 18192
gen 18193
gen 18194
mp 111 18186 18195
intro 18196
= 4211 193
spec 100 51 1766
= 1 6
subst 18200 193 304 4240 17426
subst 4216 304 193 18201 4213
mp 18198 18199 18202
intro 18203
gen 18204
mp 103 18197 18205
intro 18206
spec 95 1 1766
spec 3 1 1766
mp 3 18208 18209
intro 18210
gen 18211
mp 98 18207 18212
intro 18213
= 4217 1
spec 90 0 1766
mp 18215 18216 4223
intro 18217
gen 18218
mp 93 18214 18219
intro 18220
* 69 193
* 17 221
= 18222 18223
imp 84 18224
all 18225
* 59 0
* 1 0
* 5 18228
= 18227 18229
ind 84
* 69 0
= 18232 1
* 5 0
* 17 0
= 18235 70
= 1 18234
mul0 1
law 18238
refl 18228
law 18240
subst 18237 18228 0 18239 18241
refl 18234
law 18243
subst 18236 0 18228 18242 18244
= 1 18235
mul0 5
law 18247
subst 18246 18234 0 18248 18244
subst 4324 18234 18229 18245 18249
mul0 59
law 18251
subst 18233 0 18229 18250 18252
mp 18230 18231 18253
* 421 6
= 18255 1
+ 82 69
* 421 5
+ 18258 421
= 18259 1
+ 83 69
+ 15110 421
= 18262 1
+ 59 5
* 17 18264
+ 69 17
* 112 18266
= 18267 326
= 1 17007
mulS 5 1
law 18270
refl 221
law 18272
subst 18269 221 18264 18271 18273
refl 18265
law 18275
subst 18268 18264 221 18274 18276
= 1 18267
+ 69 1
* 112 18279
+ 15110 326
= 18280 18281
spec 12818 59 12819
spec 18282 5 18283
subst 18278 18265 18261 18284 18276
subst 18263 18265 18223 18277 18285
= 18259 14264
refl 18257
law 18288
subst 18287 82 83 1766 18289
subst 18260 18261 18223 18286 18290
mulS 69 1
law 18292
subst 18256 18257 18223 18291 18293
intro 18294
gen 18295
mp 18226 18254 18296
gen 18297
gen 18298
mp 87 18221 18299
intro 18300
+ 112 17
* 18302 5
= 18303 1
* 1 18
* 5 18302
= 18306 1
+ 1364 64
+ 4990 4637
= 18309 1
+ 70 64
+ 148 4637
+ 148 1
= 18312 18313
spec 66 1 1766
spec 65 5 18315
refl 18311
law 18317
subst 18314 64 59 18316 18318
= 18309 17087
spec 65 17 18315
refl 18308
law 18322
subst 18320 1364 70 18321 18323
subst 18310 18311 77 18319 18324
* 5 113
+ 4990 59
= 18326 18327
spec 73 17 12061
spec 18328 5 18329
subst 18307 18308 77 18325 18330
* 18302 1
* 1 18302
= 18332 18333
spec 66 18 1766
spec 18334 1 18335
subst 18304 18305 77 18331 18336
gen 18337
gen 18338
gen 18339
mp 81 18301 18340
intro 18341
* 17 17212
+ 69 220
= 18343 18344
imp 72 18345
all 18346
* 5 4217
+ 59 18234
= 18348 18349
ind 72
* 17 4219
= 18352 1
= 69 1
+ 59 0
+ 69 0
= 18356 18279
refl 18355
law 18358
subst 18357 0 18234 18249 18359
= 1 18356
add0 59
law 18362
subst 18361 18355 59 18363 18359
subst 18354 18355 18349 18360 18364
= 18352 70
refl 18348
law 18367
subst 18366 4217 1 4223 18368
subst 18353 59 18349 18365 18369
mp 18350 18351 18370
* 112 17227
= 18372 1
* 17 9
* 112 17225
= 18375 1
+ 68 17
* 112 18
+ 18378 112
= 18379 1
+ 71 17
+ 421 148
+ 18382 112
= 18383 1
+ 70 17
+ 69 18385
+ 148 112
+ 421 18387
+ 421 1
= 18388 18389
mulS 17 1
law 18391
subst 16927 220 18385 18392 16929
refl 18386
law 18394
subst 18390 18385 220 18393 18395
+ 18382 1
+ 421 18313
= 18397 18398
+ 6057 5
+ 18400 1
+ 6057 8
= 18401 18402
all 18403
spec 23 69 1766
spec 18404 70 18405
spec 18399 17 18406
subst 18384 18386 18344 18396 18407
= 18379 6978
refl 18377
law 18410
subst 18409 68 71 1766 18411
subst 18380 18381 18344 18408 18412
mulS 17 8
law 18414
subst 18376 18377 18344 18413 18415
= 18372 326
refl 18343
law 18418
subst 18417 17212 9 17230 18419
subst 18373 18374 18344 18416 18420
intro 18421
gen 18422
mp 18347 18371 18423
gen 18424
gen 18425
mp 75 18342 18426
intro 18427
= 221 15973
imp 65 18429
all 18430
= 18228 48
ind 65
= 18234 1
* 0 5
= 1 18435
spec 49 1 1766
refl 48
law 18438
subst 18436 48 0 18437 18439
subst 18434 0 48 18440 18239
mp 18432 18433 18441
= 17007 1
= 18266 1
+ 64 5
* 6 17
= 1 18446
spec 62 1 1766
spec 61 5 18448
refl 15973
law 18450
subst 18447 15973 18445 18449 18451
= 18266 42
refl 18264
law 18454
subst 18453 59 64 1766 18455
subst 18444 18445 15973 18452 18456
subst 18443 18264 15973 18457 18271
intro 18458
gen 18459
mp 18431 18442 18460
gen 18461
mp 67 18428 18462
intro 18463
* 6 193
+ 221 193
= 18465 18466
imp 61 18467
all 18468
+ 18228 0
= 16092 18470
ind 61
= 16096 1
+ 18234 0
= 1 18474
add0 18228
law 18476
refl 18470
law 18478
subst 18475 18470 18228 18477 18479
subst 4324 18228 18470 18480 18242
subst 18473 0 18470 18481 16100
mp 18471 18472 18482
* 168 6
= 18484 1
+ 14709 168
= 18486 1
+ 60 6
+ 69 5
+ 18489 168
= 18490 1
+ 60 5
s 18492
+ 18489 17
s 18494
= 18495 1
+ 18264 1
s 18497
+ 18266 5
s 18499
= 18500 1
+ 18264 193
+ 18266 6
= 18503 17451
refl 18502
law 18505
subst 18504 18264 221 18274 18506
= 1 18503
addS 18264 1
law 18509
subst 18508 18502 18498 18510 18506
subst 18501 18502 18466 18507 18511
= 18495 193
+ 18489 1
+ 18279 5
= 18514 18515
+ 517 1
+ 18389 5
= 18517 18518
all 18519
spec 29 59 1766
spec 18520 1 18521
spec 18516 5 18522
refl 18493
law 18524
subst 18513 18492 18497 18523 18525
subst 18496 18498 18466 18512 18526
addS 60 5
law 18528
subst 18491 18493 18466 18527 18529
= 18486 17455
subst 18531 58 60 1766 16220
subst 18487 18488 18466 18530 18532
mulS 6 1
law 18534
subst 18485 16218 18466 18533 18535
intro 18536
gen 18537
mp 18469 18483 18538
gen 18539
mp 63 18464 18540
intro 18541
* 51 193
= 18543 193
imp 56 18544
all 18545
* 51 0
= 18547 0
ind 56
mul0 51
law 18550
mp 18548 18549 18551
* 51 6
= 18553 1
+ 55 51
+ 233 51
= 18556 1
+ 55 0
s 18558
+ 233 0
s 18560
= 18561 1
subst 4233 55 1 1766 4235
= 18561 193
add0 55
law 18565
refl 18559
law 18567
subst 18564 18558 55 18566 18568
subst 18562 4201 193 18563 18569
addS 55 0
law 18571
subst 18557 18559 193 18570 18572
mulS 51 1
law 18574
subst 18554 18555 193 18573 18575
intro 18576
gen 18577
mp 18546 18552 18578
mp 57 18542 18579
intro 18580
= 12008 1
+ 18228 1
+ 18234 5
= 18584 1
= 18584 13
refl 18583
law 18587
subst 18586 18228 0 18239 18588
subst 18585 2 1 18209 18589
mulS 1 0
law 18591
subst 18582 18583 1 18590 18592
gen 18593
mp 54 18581 18594
intro 18595
* 0 193
= 18597 0
imp 49 18598
all 18599
* 0 0
= 18601 0
ind 49
mul0 0
law 18604
mp 18602 18603 18605
* 0 6
= 18607 1
+ 48 0
+ 18435 0
= 18610 1
add0 48
law 18612
subst 18611 48 0 1766 18613
mulS 0 1
law 18615
subst 18608 18609 0 18614 18616
intro 18617
gen 18618
mp 18600 18606 18619
mp 50 18596 18620
intro 18621
= 113 25
imp 18623 2359
= 128 8
imp 18625 16940
all 18626
spec 40 17 1766
spec 18627 5 18628
spec 18624 1 18629
= 135 1
= 17508 1
spec 14 5 4212
subst 18632 13 8 18633 1766
subst 18631 42 8 18634 17544
mp 36 18630 18635
intro 18636
gen 18637
gen 18638
gen 18639
mp 47 18622 18640
intro 18641
+ 17 193
= 18643 17212
imp 18644 37
imp 38 18645
all 18646
= 4219 4217
imp 18648 104
ind 38
subst 18189 4217 1 4223 1766
subst 4331 4219 1 18651 17467
intro 18652
mp 18649 18650 18653
= 17503 9
inj 25 8
law 18656
+ 112 6
= 18658 1
subst 18659 17212 9 17230 1766
= 1 18658
addS 17 1
law 18662
refl 18643
law 18664
subst 18661 18643 17503 18663 18665
subst 17506 18643 9 18660 18666
mp 18655 18657 18667
mp 36 1766 18668
intro 18669
intro 18670
gen 18671
mp 18647 18654 18672
gen 18673
gen 18674
mp 41 18642 18675
intro 18676
+ 112 18
= 18678 1
+ 18302 5
= 18680 1
+ 11966 1
+ 17 112
+ 18683 1
= 18684 12669
spec 11915 17 11916
spec 18685 1 18686
= 18680 13
spec 6979 5 6980
refl 19
law 18690
subst 18688 18 11966 18689 18691
subst 18681 18682 31 18687 18692
= 1 18680
+ 18302 1
= 18695 12668
spec 7030 5 7031
spec 18696 1 18697
subst 18694 19 20 18698 18691
subst 18679 19 31 18693 18699
gen 18700
gen 18701
gen 18702
mp 35 18677 18703
intro 18704
+ 17 13
+ 135 17
= 1 18707
spec 7030 1 7031
spec 11914 5 18709
refl 26
law 18711
subst 18708 26 18706 18710 18712
= 18678 113
refl 20
law 18715
subst 18714 8 13 12206 18716
subst 18679 18706 26 18713 18717
subst 18681 20 26 18718 18698
gen 18719
gen 18720
gen 18721
mp 30 18705 18722
intro 18723
+ 18 193
+ 17 17212
= 18725 18726
imp 21 18727
all 18728
+ 8 0
+ 5 4217
= 18730 18731
ind 21
+ 18 0
= 18734 1
= 18 25
= 1 4219
refl 4217
law 18738
subst 18737 4217 1 4223 18739
refl 8
law 18741
subst 18736 1 4217 18740 18742
add0 8
law 18744
subst 18735 8 18731 18743 18745
mp 18732 18733 18746
+ 18302 6
= 18748 1
s 19
s 18680
= 18751 1
s 20
s 18678
= 18754 1
+ 17 9
+ 112 17225
= 18757 113
refl 18756
law 18759
subst 18758 9 17212 17233 18760
= 1 18757
addS 17 8
law 18763
subst 18762 18756 18753 18764 18760
subst 18755 18756 18726 18761 18765
= 18751 193
refl 18750
law 18768
subst 18767 19 20 1766 18769
subst 18752 18753 18726 18766 18770
addS 18 1
law 18772
subst 18749 18750 18726 18771 18773
intro 18774
gen 18775
mp 18729 18747 18776
gen 18777
gen 18778
mp 24 18724 18779
intro 18780
= 17212 14453
imp 14 18782
all 18783
= 4217 2
ind 14
+ 0 5
= 1 18787
refl 2
law 18789
subst 18788 2 1 18209 18790
subst 18187 1 2 18791 4223
mp 18785 18786 18792
s 13
= 1 14456
spec 11 1 1766
spec 10 5 18796
subst 18795 14453 18794 18797 14503
= 17225 193
refl 9
law 18800
subst 18799 8 13 1766 18801
subst 17226 18794 14453 18798 18802
subst 17463 9 14453 18803 17230
intro 18804
gen 18805
mp 18784 18793 18806
gen 18807
mp 16 18781 18808
intro 18809
+ 6 193
s 17212
= 18811 18812
imp 10 18813
all 18814
+ 193 0
= 18816 4218
ind 10
+ 6 0
= 18819 1
subst 17407 1 4217 18740 17426
add0 193
law 18822
subst 18820 193 4218 18821 18823
mp 18817 18818 18824
+ 168 6
= 18826 1
s 7
s 14459
= 18829 1
s 9
s 17225
= 18832 193
refl 18831
law 18834
subst 18833 9 17212 17233 18835
= 18829 193
refl 18828
law 18838
subst 18837 7 9 1766 18839
subst 18830 18831 18812 18836 18840
addS 6 1
law 18842
subst 18827 18828 18812 18841 18843
intro 18844
gen 18845
mp 18815 18825 18846
gen 18847
mp 12 18810 18848
intro 18849
+ 0 193
= 18851 193
imp 3 18852
all 18853
+ 0 0
= 18855 0
ind 3
add0 0
law 18858
mp 18856 18857 18859
+ 0 6
= 18861 1
s 2
s 18787
= 18864 193
refl 18863
law 18866
subst 18865 2 1 1766 18867
addS 0 1
law 18869
subst 18862 18863 193 18868 18870
intro 18871
gen 18872
mp 18854 18860 18873
mp 4 18850 18874"
open FactorDvdKernel.ReplayBlock
theorem goalOk : allowed FactorDvdKernel.Theory.pa target := by decide +kernel
noncomputable def part0 := take FactorDvdKernel.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take FactorDvdKernel.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take FactorDvdKernel.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take FactorDvdKernel.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take FactorDvdKernel.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take FactorDvdKernel.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take FactorDvdKernel.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take FactorDvdKernel.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take FactorDvdKernel.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take FactorDvdKernel.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take FactorDvdKernel.Theory.pa part9.rest 5
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take FactorDvdKernel.Theory.pa part10.rest 4
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done FactorDvdKernel.Theory.pa target part11.rest := by decide +kernel
theorem verified : FactorDvdKernel.accept FactorDvdKernel.Theory.pa target certificate := 
  finish FactorDvdKernel.Theory.pa target certificate goalOk
    (link FactorDvdKernel.Theory.pa target (start certificate) 23 result0
    (link FactorDvdKernel.Theory.pa target part0.rest 11 result1
    (link FactorDvdKernel.Theory.pa target part1.rest 11 result2
    (link FactorDvdKernel.Theory.pa target part2.rest 2 result3
    (link FactorDvdKernel.Theory.pa target part3.rest 2 result4
    (link FactorDvdKernel.Theory.pa target part4.rest 2 result5
    (link FactorDvdKernel.Theory.pa target part5.rest 5 result6
    (link FactorDvdKernel.Theory.pa target part6.rest 6 result7
    (link FactorDvdKernel.Theory.pa target part7.rest 7 result8
    (link FactorDvdKernel.Theory.pa target part8.rest 7 result9
    (link FactorDvdKernel.Theory.pa target part9.rest 5 result10
    (link FactorDvdKernel.Theory.pa target part10.rest 4 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → (((n2 = 0) → False) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False))) → (∀ n3 : Nat, ((((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → ((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n2) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False)))) → (((∀ n3 : Nat, ((((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → ((∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → (((((n2 = 0) → (n3 = 0)) → (((((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n5 * n4) = n2) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n2 = 0) → False) → (((∀ n5 : Nat, (((n0 * n5) = n4) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → False) → (n3 = 0)) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False)))) → False)) → False)))))) :=
  FactorDvdKernel.export_negative verified FactorDvdKernel.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (((n2 = 0) → False) → (((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 * n4) = n2)))) → (∀ n3 : Nat, (((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → (∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n2))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n2 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False)))))))) ∧ ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → False) → (n3 = 0))) → (∃ n4 : Nat, ((n1 + n4) = n3))))) ∧ ((∀ n3 : Nat, (((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → (∃ n4 : Nat, (((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((n2 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) ∧ ((n5 * n4) = n2))) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((n2 = 0) → False) → ((∃ n5 : Nat, ((n0 * n5) = n4)) → False)))))))) ∧ ((((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → False) → (n3 = 0))) → (∃ n4 : Nat, ((n1 + n4) = n3)))) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 * n4) = n2))))))))))) :=
  FactorDvdKernel.export_correct verified FactorDvdKernel.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end FactorDvdReplay

-- FactorDvdPA's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace FactorDvdReplay
open FactorDvdKernel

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

end FactorDvdReplay
