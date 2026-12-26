-- Self-contained PalInverseKernel certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace PalInverseKernel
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

end PalInverseKernel



namespace PalInverseKernel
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

end PalInverseKernel



namespace PalInverseKernel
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

end PalInverseKernel



namespace PalInverseKernel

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

end PalInverseKernel



namespace PalInverseKernel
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

end PalInverseKernel



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace PalInverseKernel.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``PalInverseKernel.Term.var
  | "z" => some ``PalInverseKernel.Term.zero
  | "s" => some ``PalInverseKernel.Term.succ
  | "+" => some ``PalInverseKernel.Term.add
  | "*" => some ``PalInverseKernel.Term.mul
  | "bot" => some ``PalInverseKernel.Form.bot
  | "=" => some ``PalInverseKernel.Form.eq
  | "in" => some ``PalInverseKernel.Form.mem
  | "imp" => some ``PalInverseKernel.Form.imp
  | "all" => some ``PalInverseKernel.Form.allN
  | "allS" => some ``PalInverseKernel.Form.allS
  | "refl" => some ``PalInverseKernel.Law.refl
  | "inj" => some ``PalInverseKernel.Law.injective
  | "nz" => some ``PalInverseKernel.Law.nonzero
  | "add0" => some ``PalInverseKernel.Law.addZero
  | "addS" => some ``PalInverseKernel.Law.addSucc
  | "mul0" => some ``PalInverseKernel.Law.mulZero
  | "mulS" => some ``PalInverseKernel.Law.mulSucc
  | "?" => some ``PalInverseKernel.Proof.hole
  | "hyp" => some ``PalInverseKernel.Proof.hyp
  | "law" => some ``PalInverseKernel.Proof.law
  | "intro" => some ``PalInverseKernel.Proof.intro
  | "mp" => some ``PalInverseKernel.Proof.app
  | "dne" => some ``PalInverseKernel.Proof.dne
  | "gen" => some ``PalInverseKernel.Proof.genN
  | "genS" => some ``PalInverseKernel.Proof.genS
  | "spec" => some ``PalInverseKernel.Proof.specN
  | "specS" => some ``PalInverseKernel.Proof.specS
  | "subst" => some ``PalInverseKernel.Proof.subst
  | "ind" => some ``PalInverseKernel.Proof.ind
  | "comp" => some ``PalInverseKernel.Proof.comp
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

end PalInverseKernel.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace PalInverseKernel.ReplayBlock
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

end PalInverseKernel.ReplayBlock


namespace PalInverseReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : PalInverseKernel.Form :=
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
+ 83 2
* 83 33
s 85
= 84 86
imp 87 10
all 88
imp 89 10
* 2 86
+ 91 82
= 40 92
imp 93 10
all 94
imp 95 10
imp 96 10
imp 90 97
imp 98 10
v n5
* 83 100
s 101
= 84 102
imp 103 10
all 104
imp 105 10
* 2 102
+ 107 82
= 26 108
imp 109 10
all 110
imp 111 10
imp 112 10
imp 106 113
imp 114 10
* 5 33
s 116
= 25 117
imp 118 10
all 119
imp 120 10
* 2 117
+ 122 14
= 40 123
imp 124 10
all 125
imp 126 10
imp 127 10
imp 121 128
imp 129 10
* 5 100
s 131
= 32 132
imp 133 10
all 134
imp 135 10
* 2 132
+ 137 6
= 26 138
imp 139 10
all 140
imp 141 10
imp 142 10
imp 136 143
imp 144 10
= 3 33
imp 146 10
all 147
imp 148 10
v n10
* 1 150
s 151
= 25 152
imp 153 10
all 154
imp 155 10
v n11
* 2 152
+ 158 14
= 157 159
imp 160 10
all 161
imp 162 10
imp 163 10
imp 156 164
imp 165 10
* 1 40
s 167
= 32 168
imp 169 10
all 170
imp 171 10
v n9
* 2 168
+ 174 6
= 173 175
imp 176 10
all 177
imp 178 10
imp 179 10
imp 172 180
imp 181 10
= 33 82
= 14 82
imp 183 184
= 84 40
imp 186 10
all 187
imp 188 10
= 32 173
imp 190 10
all 191
imp 192 10
* 40 0
+ 194 2
= 195 6
imp 196 10
imp 193 197
imp 198 10
imp 199 10
all 200
imp 201 10
imp 189 202
imp 203 10
imp 185 204
imp 205 10
= 6 2
imp 183 207
= 25 40
imp 209 10
all 210
imp 211 10
* 40 2
+ 213 14
= 214 6
imp 215 10
all 216
imp 217 10
imp 218 10
imp 212 219
imp 220 10
imp 189 221
imp 222 10
imp 208 223
imp 224 10
* 40 4
+ 14 226
s 227
+ 228 2
s 100
s 230
v n12
* 231 232
s 233
= 229 234
imp 235 10
all 236
imp 237 10
v n13
* 2 234
+ 240 227
= 239 241
imp 242 10
all 243
imp 244 10
imp 245 10
imp 238 246
imp 247 10
* 231 150
s 249
= 32 250
imp 251 10
all 252
imp 253 10
* 2 250
+ 255 6
= 157 256
imp 257 10
all 258
imp 259 10
imp 260 10
imp 254 261
imp 262 10
imp 263 10
imp 248 264
imp 265 10
imp 266 10
imp 225 267
imp 268 10
imp 269 10
imp 206 270
imp 271 10
imp 272 10
all 273
imp 274 10
imp 275 10
all 276
imp 277 10
imp 182 278
imp 166 279
imp 149 280
all 281
all 282
all 283
imp 284 207
imp 145 285
imp 130 286
imp 115 287
imp 99 288
all 289
all 290
all 291
all 292
all 293
all 294
all 295
all 296
* 83 0
s 298
= 84 299
imp 300 10
all 301
imp 302 10
* 2 299
+ 304 82
= 4 305
imp 306 10
all 307
imp 308 10
imp 309 10
imp 303 310
imp 311 10
= 25 4
imp 313 10
all 314
imp 315 10
* 24 100
s 317
= 32 318
imp 319 10
all 320
imp 321 10
* 2 318
+ 323 6
= 26 324
imp 325 10
all 326
imp 327 10
imp 328 10
imp 322 329
imp 330 10
* 83 6
+ 83 332
s 333
+ 334 2
s 24
* 336 100
s 337
= 335 338
imp 339 10
all 340
imp 341 10
* 2 338
+ 343 333
= 26 344
imp 345 10
all 346
imp 347 10
imp 348 10
imp 342 349
imp 350 10
imp 331 351
imp 316 352
all 353
all 354
= 2 6
imp 355 356
imp 64 357
imp 312 358
all 359
all 360
all 361
all 362
* 82 82
+ 2 364
= 365 2
all 366
imp 367 10
imp 363 368
imp 369 10
imp 370 10
imp 297 371
imp 372 10
imp 373 10
imp 81 374
imp 375 10"
noncomputable def certificate : PalInverseKernel.Proof :=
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
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
= 665 364
imp 717 89
all 718
imp 719 89
* 127 112
+ 721 17
= 722 364
imp 723 89
imp 720 724
imp 725 89
= 7 364
imp 727 89
all 728
imp 729 89
* 127 5
+ 731 1
= 732 364
imp 733 89
imp 730 734
imp 735 89
= 112 5
= 17 1
imp 738 89
imp 737 739
imp 740 89
imp 736 741
imp 726 742
all 743
all 744
all 745
all 746
all 747
all 748
= 17 0
= 5 0
imp 750 751
= 7 127
imp 753 89
all 754
imp 755 89
+ 348 1
= 757 127
imp 758 89
imp 756 759
imp 760 89
imp 761 89
all 762
imp 763 89
imp 493 764
imp 765 89
imp 752 766
imp 767 89
= 1 112
imp 750 769
+ 238 5
= 771 127
imp 772 89
all 773
imp 774 89
imp 775 89
imp 423 776
imp 777 89
imp 493 778
imp 779 89
imp 770 780
imp 781 89
+ 69 1
= 783 112
imp 784 89
imp 423 785
imp 786 89
imp 782 787
imp 768 788
imp 493 789
all 790
all 791
all 792
all 793
imp 782 784
imp 768 795
all 796
all 797
all 798
all 799
* 51 519
s 801
= 216 802
imp 803 89
all 804
imp 805 89
* 1 802
+ 807 0
= 690 808
imp 809 89
all 810
imp 811 89
imp 812 89
imp 806 813
imp 814 89
* 51 364
s 816
= 216 817
imp 818 89
all 819
imp 820 89
* 1 817
+ 822 0
= 512 823
imp 824 89
all 825
imp 826 89
imp 827 89
imp 821 828
imp 829 89
* 561 519
s 831
= 169 832
imp 833 89
all 834
imp 835 89
* 1 832
+ 837 17
= 690 838
imp 839 89
all 840
imp 841 89
imp 842 89
imp 836 843
imp 844 89
* 561 364
s 846
= 7 847
imp 848 89
all 849
imp 850 89
* 1 847
+ 852 5
= 512 853
imp 854 89
all 855
imp 856 89
imp 857 89
imp 851 858
imp 859 89
= 665 519
imp 861 89
all 862
imp 863 89
v n10
* 283 865
s 866
= 169 867
imp 868 89
all 869
imp 870 89
v n11
* 1 867
+ 873 17
= 872 874
imp 875 89
all 876
imp 877 89
imp 878 89
imp 871 879
imp 880 89
* 283 690
s 882
= 7 883
imp 884 89
all 885
imp 886 89
v n9
* 1 883
+ 889 5
= 888 890
imp 891 89
all 892
imp 893 89
imp 894 89
imp 887 895
imp 896 89
= 519 0
imp 898 750
= 216 690
imp 900 89
all 901
imp 902 89
= 7 888
imp 904 89
all 905
imp 906 89
* 690 112
+ 908 1
= 909 5
imp 910 89
imp 907 911
imp 912 89
imp 913 89
all 914
imp 915 89
imp 903 916
imp 917 89
imp 899 918
imp 919 89
imp 898 104
= 169 690
imp 922 89
all 923
imp 924 89
* 690 1
+ 926 17
= 927 5
imp 928 89
all 929
imp 930 89
imp 931 89
imp 925 932
imp 933 89
imp 903 934
imp 935 89
imp 921 936
imp 937 89
* 690 127
+ 17 939
s 940
+ 941 1
s 563
v n12
* 943 944
s 945
= 942 946
imp 947 89
all 948
imp 949 89
v n13
* 1 946
+ 952 940
= 951 953
imp 954 89
all 955
imp 956 89
imp 957 89
imp 950 958
imp 959 89
* 943 865
s 961
= 7 962
imp 963 89
all 964
imp 965 89
* 1 962
+ 967 5
= 872 968
imp 969 89
all 970
imp 971 89
imp 972 89
imp 966 973
imp 974 89
imp 975 89
imp 960 976
imp 977 89
imp 978 89
imp 938 979
imp 980 89
imp 981 89
imp 920 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
imp 897 990
imp 881 991
imp 864 992
all 993
all 994
all 995
imp 996 104
imp 860 997
imp 845 998
imp 830 999
imp 815 1000
all 1001
all 1002
all 1003
all 1004
all 1005
all 1006
all 1007
all 1008
* 51 112
s 1010
= 216 1011
imp 1012 89
all 1013
imp 1014 89
* 1 1011
+ 1016 0
= 127 1017
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
imp 1015 1022
imp 1023 89
= 169 127
imp 1025 89
all 1026
imp 1027 89
= 7 381
imp 1029 89
all 1030
imp 1031 89
* 1 381
+ 1033 5
= 512 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 1032 1039
imp 1040 89
* 51 5
+ 51 1042
s 1043
+ 1044 1
s 168
* 1046 364
s 1047
= 1045 1048
imp 1049 89
all 1050
imp 1051 89
* 1 1048
+ 1053 1043
= 512 1054
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
imp 1052 1059
imp 1060 89
imp 1041 1061
imp 1028 1062
all 1063
all 1064
= 1 5
imp 1065 1066
imp 325 1067
imp 1024 1068
all 1069
all 1070
all 1071
all 1072
* 0 0
+ 1 1074
= 1075 1
all 1076
imp 1077 89
imp 1073 1078
imp 1079 89
imp 1080 89
imp 1009 1081
imp 1082 89
hyp
mp 716 1084 1084
mp 1009 1084 1084
mp 1073 1084 1084
mp 1077 1087 1084
intro 1088
mp 1080 1086 1089
intro 1090
mp 1083 1085 1091
intro 1092
intro 1093
+ 5 1074
= 1095 1
+ 1 0
add0 1
law 1098
= 1095 8
mul0 0
law 1101
refl 1075
law 1103
subst 1100 1074 0 1102 1104
subst 1096 1097 1 1099 1105
gen 1106
mp 1077 1094 1107
intro 1108
= 7 425
imp 1110 89
all 1111
imp 1112 89
* 1 425
+ 1114 5
= 364 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
imp 1113 1120
imp 1121 89
imp 264 1122
all 1123
= 169 303
imp 1125 89
all 1126
imp 1127 89
+ 317 17
= 127 1129
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 1128 1134
imp 1135 89
= 169 847
imp 1137 89
all 1138
imp 1139 89
+ 852 17
= 512 1141
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
imp 1140 1146
imp 1147 89
imp 860 104
imp 1148 1149
all 1150
* 283 512
s 1152
= 169 1153
imp 1154 89
all 1155
imp 1156 89
* 1 1153
+ 1158 17
= 519 1159
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
imp 1157 1164
imp 1165 89
= 7 1153
imp 1167 89
all 1168
imp 1169 89
+ 1158 5
= 519 1171
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
imp 1170 1176
imp 1177 89
imp 1178 104
imp 1166 1179
all 1180
all 1181
= 690 462
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
imp 460 1187
imp 1188 89
= 690 617
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
imp 616 1194
imp 1195 89
imp 1196 104
imp 1189 1197
all 1198
all 1199
all 1200
spec 630 112 1084
spec 1201 17 1202
spec 1182 5 1203
spec 1151 1 1204
spec 626 5 1205
mp 325 1206 1084
= 25 17
imp 1208 89
all 1209
imp 1210 89
spec 1123 5 1084
spec 92 5 1084
mp 1211 1212 1213
mp 1136 1207 1214
intro 1215
s 6
+ 1217 1
* 1217 127
s 1219
= 1218 1220
imp 1221 89
all 1222
imp 1223 89
* 1 1220
+ 1225 6
= 364 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1224 1231
imp 1232 89
imp 423 1233
imp 1123 1234
all 1235
= 2 17
imp 1237 89
all 1238
imp 1239 89
imp 1240 1024
ind 1123
intro 1084
mp 1241 1242 1243
= 7 1048
imp 1245 89
all 1246
imp 1247 89
+ 1053 5
= 512 1249
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
imp 1248 1254
imp 1255 89
+ 51 55
= 1043 1
= 1 6
= 6 1
+ 1 51
spec 15 1 1084
spec 14 51 1262
+ 5 51
= 1 1264
= 1264 1
s 1097
+ 5 0
s 1268
= 1269 193
refl 1267
law 1271
subst 1270 1097 1 1099 1272
addS 1 0
law 1274
subst 1266 1267 193 1273 1275
refl 1261
law 1277
subst 1265 1261 193 1276 1278
subst 1260 1261 216 1263 1279
refl 193
law 1281
subst 1259 193 216 1280 1282
= 1043 216
spec 56 1 1084
refl 1257
law 1286
subst 1284 55 1 1285 1287
subst 1258 216 193 1283 1288
* 1046 512
s 1290
= 1045 1291
imp 1292 89
all 1293
imp 1294 89
* 1 1291
+ 1296 1043
= 519 1297
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
imp 1295 1302
imp 1303 89
imp 528 1304
imp 511 1305
all 1306
spec 1307 1 1084
spec 1063 1 1308
mp 423 1309 1084
= 25 168
imp 1311 89
all 1312
imp 1313 89
imp 186 108
imp 1314 1315
spec 125 1 1084
spec 124 193 1317
spec 1316 17 1318
spec 102 1 1084
mp 102 1319 1320
mp 423 1321 1084
mp 264 1084 1322
mp 1122 1310 1323
subst 1256 1257 193 1289 1324
intro 1325
intro 1326
gen 1327
mp 1236 1244 1328
mp 1124 1216 1329
intro 1330
intro 1331
intro 1332
gen 1333
gen 1334
gen 1335
gen 1336
mp 1073 1109 1337
intro 1338
= 8 364
imp 1340 89
all 1341
imp 1342 89
imp 897 104
imp 881 1344
all 1345
all 1346
imp 1343 1347
all 1348
* 563 690
s 1350
= 665 1351
imp 1352 89
all 1353
imp 1354 89
* 1 1351
+ 1356 112
= 888 1357
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
imp 1355 1362
imp 1363 89
* 563 512
s 1365
= 7 1366
imp 1367 89
all 1368
imp 1369 89
* 1 1366
+ 1371 5
= 519 1372
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
imp 1370 1377
imp 1378 89
imp 1379 738
imp 1364 1380
s 512
* 1382 888
s 1383
= 169 1384
imp 1385 89
all 1386
imp 1387 89
* 1 1384
+ 1389 17
= 865 1390
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
imp 1388 1395
imp 1396 89
* 1382 519
s 1398
= 7 1399
imp 1400 89
all 1401
imp 1402 89
* 1 1399
+ 1404 5
= 690 1405
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
imp 1403 1410
imp 1411 89
imp 1412 104
imp 1397 1413
all 1414
= 128 127
imp 1416 89
all 1417
imp 1418 89
spec 1348 112 1084
spec 92 112 1084
mp 1419 1420 1421
spec 1415 5 1422
spec 1381 1 1423
mp 845 1424 1084
mp 860 1425 1084
intro 1426
s 283
* 1428 865
s 1429
= 169 1430
imp 1431 89
all 1432
imp 1433 89
* 1 1430
+ 1435 17
= 872 1436
imp 1437 89
all 1438
imp 1439 89
imp 1440 89
imp 1434 1441
imp 1442 89
* 1428 690
s 1444
= 7 1445
imp 1446 89
all 1447
imp 1448 89
* 1 1445
+ 1450 5
= 888 1451
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
imp 1449 1456
imp 1457 89
imp 1458 104
imp 1443 1459
all 1460
all 1461
imp 730 1462
imp 1348 1463
all 1464
= 2 127
imp 1466 89
all 1467
imp 1468 89
* 51 888
s 1470
= 169 1471
imp 1472 89
all 1473
imp 1474 89
* 1 1471
+ 1476 17
= 865 1477
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
imp 1475 1482
imp 1483 89
= 7 802
imp 1485 89
all 1486
imp 1487 89
+ 807 5
= 690 1489
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
imp 1488 1494
imp 1495 89
imp 1496 104
imp 1484 1497
all 1498
all 1499
imp 1469 1500
ind 1348
* 51 690
s 1503
= 169 1504
imp 1505 89
all 1506
imp 1507 89
* 1 1504
+ 1509 17
= 888 1510
imp 1511 89
all 1512
imp 1513 89
imp 1514 89
imp 1508 1515
imp 1516 89
= 7 1504
imp 1518 89
all 1519
imp 1520 89
+ 1509 5
= 888 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
imp 1521 1527
imp 1528 89
imp 1529 104
imp 1517 1530
= 7 1471
imp 1532 89
all 1533
imp 1534 89
+ 1476 5
= 865 1536
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
imp 1535 1541
imp 1542 89
imp 1543 104
imp 1484 1544
all 1545
= 7 867
imp 1547 89
all 1548
imp 1549 89
+ 873 5
= 872 1551
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 1550 1556
imp 1557 89
imp 1558 104
imp 881 1559
all 1560
all 1561
= 944 462
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 460 1567
imp 1568 89
= 944 617
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 616 1574
imp 1575 89
imp 1576 104
imp 1569 1577
all 1578
all 1579
all 1580
spec 630 519 1084
spec 1581 512 1582
spec 1562 0 1583
spec 1546 1 1584
spec 1531 0 1585
mp 1496 1586 1084
mp 815 1587 1084
refl 1
law 1589
subst 1066 1 0 1588 1590
= 216 1471
imp 1592 89
all 1593
imp 1594 89
+ 1476 0
= 865 1596
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
imp 1595 1601
imp 1602 89
* 51 865
s 1604
= 665 1605
imp 1606 89
all 1607
imp 1608 89
* 1 1605
+ 1610 112
= 872 1611
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
imp 1609 1616
imp 1617 89
= 7 1605
imp 1619 89
all 1620
imp 1621 89
+ 1610 5
= 872 1623
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
imp 1622 1628
imp 1629 89
imp 1630 738
imp 1618 1631
* 51 872
s 1633
= 169 1634
imp 1635 89
all 1636
imp 1637 89
* 1 1634
+ 1639 17
= 944 1640
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
imp 1638 1645
imp 1646 89
= 7 1634
imp 1648 89
all 1649
imp 1650 89
+ 1639 5
= 944 1652
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
imp 1651 1657
imp 1658 89
imp 1659 104
imp 1647 1660
all 1661
* 283 944
s 1663
= 169 1664
imp 1665 89
all 1666
imp 1667 89
* 1 1664
+ 1669 17
= 951 1670
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
imp 1668 1675
imp 1676 89
= 7 1664
imp 1678 89
all 1679
imp 1680 89
+ 1669 5
= 951 1682
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
imp 1681 1687
imp 1688 89
imp 1689 104
imp 1677 1690
all 1691
all 1692
v n14
= 1694 462
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
imp 460 1699
imp 1700 89
= 1694 617
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
imp 616 1706
imp 1707 89
imp 1708 104
imp 1701 1709
all 1710
all 1711
all 1712
spec 630 888 1084
spec 1713 690 1714
spec 1693 0 1715
spec 1662 5 1716
spec 1632 0 1717
mp 1484 1718 1084
mp 1603 1719 1084
subst 738 0 1 1591 1720
intro 1721
intro 1722
gen 1723
gen 1724
intro 1725
mp 1501 1502 1726
* 561 872
s 1728
= 7 1729
imp 1730 89
all 1731
imp 1732 89
* 1 1729
+ 1734 5
= 944 1735
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
imp 1733 1740
imp 1741 89
imp 1742 89
all 1743
* 168 944
s 1745
= 7 1746
imp 1747 89
all 1748
imp 1749 89
* 1 1746
+ 1751 5
= 951 1752
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
imp 1750 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
= 1694 318
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
imp 307 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
all 1772
spec 335 865 1084
spec 1773 888 1774
spec 1762 17 1775
* 563 865
s 1777
= 7 1778
imp 1779 89
all 1780
imp 1781 89
* 1 1778
+ 1783 5
= 872 1784
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
imp 1782 1789
imp 1790 89
imp 1791 89
all 1792
* 168 872
s 1794
= 7 1795
imp 1796 89
all 1797
imp 1798 89
* 1 1795
+ 1800 5
= 944 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1799 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
= 951 318
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 307 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
all 1821
spec 335 888 1084
spec 1822 690 1823
spec 1811 112 1824
= 112 17
= 888 0
imp 1827 750
= 216 865
imp 1829 89
all 1830
imp 1831 89
= 7 872
imp 1833 89
all 1834
imp 1835 89
* 865 112
+ 1837 1
= 1838 5
imp 1839 89
imp 1836 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
imp 1832 1845
imp 1846 89
imp 1828 1847
imp 1848 89
imp 1827 104
= 169 865
imp 1851 89
all 1852
imp 1853 89
* 865 1
+ 1855 17
= 1856 5
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
imp 1854 1861
imp 1862 89
imp 1832 1863
imp 1864 89
imp 1850 1865
imp 1866 89
* 865 127
+ 17 1868
s 1869
+ 1870 1
s 519
s 1872
* 1873 1694
s 1874
= 1871 1875
imp 1876 89
all 1877
imp 1878 89
v n15
* 1 1875
+ 1881 1869
= 1880 1882
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
imp 1879 1887
imp 1888 89
* 1873 944
s 1890
= 7 1891
imp 1892 89
all 1893
imp 1894 89
* 1 1891
+ 1896 5
= 951 1897
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
imp 1895 1902
imp 1903 89
imp 1904 89
imp 1889 1905
imp 1906 89
imp 1907 89
imp 1867 1908
imp 1909 89
imp 1910 89
imp 1849 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
all 1917
* 563 944
s 1919
= 169 1920
imp 1921 89
all 1922
imp 1923 89
* 1 1920
+ 1925 17
= 951 1926
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
imp 1924 1931
imp 1932 89
+ 563 1
= 1934 888
imp 1935 89
all 1936
imp 1937 89
+ 1382 1
= 1939 865
imp 1940 89
all 1941
imp 1942 89
* 1382 951
s 1944
= 665 1945
imp 1946 89
all 1947
imp 1948 89
* 1 1945
+ 1950 112
= 1694 1951
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
imp 1949 1956
imp 1957 89
* 1382 872
s 1959
= 7 1960
imp 1961 89
all 1962
imp 1963 89
* 1 1960
+ 1965 5
= 944 1966
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
imp 1964 1971
imp 1972 89
= 865 0
imp 1974 750
= 216 872
imp 1976 89
all 1977
imp 1978 89
= 7 944
imp 1980 89
all 1981
imp 1982 89
* 872 112
+ 1984 1
= 1985 5
imp 1986 89
imp 1983 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1979 1992
imp 1993 89
imp 1975 1994
imp 1995 89
imp 1974 104
= 169 872
imp 1998 89
all 1999
imp 2000 89
* 872 1
+ 2002 17
= 2003 5
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
imp 2001 2008
imp 2009 89
imp 1979 2010
imp 2011 89
imp 1997 2012
imp 2013 89
* 872 364
+ 17 2015
s 2016
+ 2017 1
s 690
s 2019
* 2020 1880
s 2021
= 2018 2022
imp 2023 89
all 2024
imp 2025 89
v n16
* 1 2022
+ 2028 2016
= 2027 2029
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 2026 2034
imp 2035 89
* 2020 951
s 2037
= 7 2038
imp 2039 89
all 2040
imp 2041 89
* 1 2038
+ 2043 5
= 1694 2044
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
imp 2042 2049
imp 2050 89
imp 2051 89
imp 2036 2052
imp 2053 89
imp 2054 89
imp 2014 2055
imp 2056 89
imp 2057 89
imp 1996 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 1973 2066
imp 1958 2067
imp 1943 2068
+ 1872 1
= 2070 872
imp 2071 89
all 2072
imp 2073 89
* 1872 1694
s 2075
= 169 2076
imp 2077 89
all 2078
imp 2079 89
* 1 2076
+ 2081 17
= 1880 2082
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
imp 2080 2087
imp 2088 89
* 1872 944
s 2090
= 7 2091
imp 2092 89
all 2093
imp 2094 89
* 1 2091
+ 2096 5
= 951 2097
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
imp 2095 2102
imp 2103 89
= 872 0
imp 2105 750
= 216 944
imp 2107 89
all 2108
imp 2109 89
= 7 951
imp 2111 89
all 2112
imp 2113 89
* 944 112
+ 2115 1
= 2116 5
imp 2117 89
imp 2114 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2110 2123
imp 2124 89
imp 2106 2125
imp 2126 89
imp 2105 104
= 169 944
imp 2129 89
all 2130
imp 2131 89
* 944 1
+ 2133 17
= 2134 5
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
imp 2132 2139
imp 2140 89
imp 2110 2141
imp 2142 89
imp 2128 2143
imp 2144 89
* 944 127
+ 17 2146
s 2147
+ 2148 1
s 888
s 2150
* 2151 2027
s 2152
= 2149 2153
imp 2154 89
all 2155
imp 2156 89
v n17
* 1 2153
+ 2159 2147
= 2158 2160
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
imp 2157 2165
imp 2166 89
* 2151 1694
s 2168
= 7 2169
imp 2170 89
all 2171
imp 2172 89
* 1 2169
+ 2174 5
= 1880 2175
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
imp 2173 2180
imp 2181 89
imp 2182 89
imp 2167 2183
imp 2184 89
imp 2185 89
imp 2145 2186
imp 2187 89
imp 2188 89
imp 2127 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 2104 2197
imp 2089 2198
imp 2074 2199
all 2200
= 665 944
imp 2202 89
all 2203
imp 2204 89
* 283 1880
s 2206
= 169 2207
imp 2208 89
all 2209
imp 2210 89
* 1 2207
+ 2212 17
= 2027 2213
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
imp 2211 2218
imp 2219 89
* 283 951
s 2221
= 7 2222
imp 2223 89
all 2224
imp 2225 89
* 1 2222
+ 2227 5
= 1694 2228
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
imp 2226 2233
imp 2234 89
= 944 0
imp 2236 750
= 216 951
imp 2238 89
all 2239
imp 2240 89
= 7 1694
imp 2242 89
all 2243
imp 2244 89
* 951 112
+ 2246 1
= 2247 5
imp 2248 89
imp 2245 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2241 2254
imp 2255 89
imp 2237 2256
imp 2257 89
imp 2236 104
= 169 951
imp 2260 89
all 2261
imp 2262 89
* 951 1
+ 2264 17
= 2265 5
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
imp 2263 2270
imp 2271 89
imp 2241 2272
imp 2273 89
imp 2259 2274
imp 2275 89
* 951 127
+ 17 2277
s 2278
+ 2279 1
* 943 2158
s 2281
= 2280 2282
imp 2283 89
all 2284
imp 2285 89
v n18
* 1 2282
+ 2288 2278
= 2287 2289
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
imp 2286 2294
imp 2295 89
* 943 1880
s 2297
= 7 2298
imp 2299 89
all 2300
imp 2301 89
* 1 2298
+ 2303 5
= 2027 2304
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
imp 2302 2309
imp 2310 89
imp 2311 89
imp 2296 2312
imp 2313 89
imp 2314 89
imp 2276 2315
imp 2316 89
imp 2317 89
imp 2258 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2235 2326
imp 2220 2327
imp 2205 2328
all 2329
all 2330
spec 2331 127 1084
spec 2201 5 2332
spec 2069 1 2333
mp 1938 2334 1084
mp 1933 2335 1084
mp 1791 2336 1084
= 127 112
= 364 127
= 512 1
* 888 112
+ 5 2341
= 1869 1
* 888 17
+ 5 2344
+ 17 1837
= 2346 1
+ 2344 5
+ 1837 17
= 2349 1
= 1934 1891
imp 2351 89
all 2352
imp 2353 89
+ 1896 364
= 951 2355
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
imp 2354 2360
imp 2361 89
= 169 2038
imp 2363 89
all 2364
imp 2365 89
+ 2043 17
= 1694 2367
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
imp 2366 2372
imp 2373 89
imp 2051 104
imp 2374 2375
= 169 2169
imp 2377 89
all 2378
imp 2379 89
+ 2174 17
= 1880 2381
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
imp 2380 2386
imp 2387 89
imp 2182 104
imp 2388 2389
all 2390
= 7 2207
imp 2392 89
all 2393
imp 2394 89
+ 2212 5
= 2027 2396
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
imp 2395 2401
imp 2402 89
imp 2403 104
imp 2220 2404
all 2405
all 2406
= 2158 462
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
imp 460 2412
imp 2413 89
= 2158 617
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
imp 616 2419
imp 2420 89
imp 2421 104
imp 2414 2422
all 2423
all 2424
all 2425
spec 630 944 1084
spec 2426 872 2427
spec 2407 1382 2428
spec 2391 1 2429
spec 2376 127 2430
mp 1904 2431 1084
mp 2362 2432 1084
= 112 0
imp 1974 2434
* 872 127
+ 2436 1
= 2437 17
imp 2438 89
imp 1983 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 1979 2444
imp 2445 89
imp 2435 2446
imp 2447 89
imp 1974 1066
+ 2002 5
= 2450 17
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
imp 1836 2455
imp 2456 89
imp 1979 2457
imp 2458 89
imp 2449 2459
imp 2460 89
imp 2461 1839
imp 2448 2462
imp 2105 751
* 944 17
+ 2465 1
= 2466 112
imp 2467 89
imp 2114 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2110 2473
imp 2474 89
imp 2464 2475
imp 2476 89
= 1 17
imp 2105 2478
+ 2133 5
= 2480 112
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
imp 1983 2485
imp 2486 89
imp 2110 2487
imp 2488 89
imp 2479 2489
imp 2490 89
* 872 5
+ 2492 1
= 2493 17
imp 2491 2494
imp 2477 2495
all 2496
spec 799 1 1084
spec 798 888 2498
spec 2497 17 2499
spec 2463 5 2500
mp 1849 2501 1084
mp 1867 2502 1084
subst 2350 1 127 2433 2503
* 17 888
+ 5 2505
= 1 2349
+ 2505 5
* 112 865
+ 2509 1
+ 1 2509
= 2510 2511
spec 15 2505 1084
spec 2512 5 2513
= 2349 42
* 1 865
= 1855 2516
spec 66 888 1084
spec 2517 17 2518
refl 2348
law 2520
subst 2515 2344 2505 2519 2521
subst 2350 2508 2506 2514 2522
subst 2507 2348 2506 2523 2521
= 2346 25
refl 2345
law 2526
subst 2525 2344 2505 2519 2527
subst 2347 2506 2348 2524 2528
subst 2347 2348 127 2504 2529
+ 17 1855
= 2531 2346
= 1 127
= 665 2091
imp 2534 89
all 2535
imp 2536 89
+ 2096 112
= 951 2538
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
imp 2537 2543
imp 2544 89
= 562 2076
imp 2546 89
all 2547
imp 2548 89
+ 2081 127
= 1880 2550
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
imp 2549 2555
imp 2556 89
* 2019 1880
s 2558
= 1934 2559
imp 2560 89
all 2561
imp 2562 89
* 1 2559
+ 2564 364
= 2027 2565
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
imp 2563 2570
imp 2571 89
* 2019 951
s 2573
= 7 2574
imp 2575 89
all 2576
imp 2577 89
* 1 2574
+ 2579 5
= 1694 2580
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
imp 2578 2585
imp 2586 89
= 127 1
imp 2587 2588
imp 2572 2589
* 2150 2027
s 2591
= 169 2592
imp 2593 89
all 2594
imp 2595 89
* 1 2592
+ 2597 17
= 2158 2598
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 2596 2603
imp 2604 89
* 2150 1694
s 2606
= 7 2607
imp 2608 89
all 2609
imp 2610 89
* 1 2607
+ 2612 5
= 1880 2613
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
imp 2611 2618
imp 2619 89
imp 2620 104
imp 2605 2621
all 2622
+ 519 1
= 2624 872
imp 2625 89
all 2626
imp 2627 89
= 2624 1872
imp 2629 89
all 2630
imp 2631 89
+ 690 1
= 2633 2019
imp 2634 89
all 2635
imp 2636 89
+ 2019 1
= 2638 5
imp 2639 89
all 2640
imp 2641 89
= 2633 5
imp 2643 89
all 2644
imp 2645 89
imp 2642 2646
imp 2637 2647
+ 888 1
= 2649 17
imp 2650 89
all 2651
imp 2652 89
= 2649 5
imp 2654 89
all 2655
imp 2656 89
imp 108 2657
imp 2653 2658
all 2659
spec 125 512 1084
spec 2660 1382 2661
spec 2648 865 2662
spec 102 512 1084
mp 2632 2663 2664
mp 2074 2665 1084
mp 2628 1084 2666
spec 2623 112 2667
spec 2590 17 2668
mp 2557 2669 1084
mp 2545 2670 1084
refl 112
law 2672
subst 2533 112 17 2671 2673
subst 2532 17 112 2674 2527
subst 2343 2345 127 2530 2675
= 1939 1875
imp 2677 89
all 2678
imp 2679 89
+ 1881 512
= 1880 2681
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
imp 2680 2686
imp 2687 89
= 2070 2022
imp 2689 89
all 2690
imp 2691 89
+ 2028 519
= 2027 2693
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 2692 2698
imp 2699 89
= 7 2022
imp 2701 89
all 2702
imp 2703 89
+ 2028 5
= 2027 2705
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 2704 2710
imp 2711 89
imp 2712 2340
imp 2700 2713
= 169 2153
imp 2715 89
all 2716
imp 2717 89
+ 2159 17
= 2158 2719
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
imp 2718 2724
imp 2725 89
= 7 2153
imp 2727 89
all 2728
imp 2729 89
+ 2159 5
= 2158 2731
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
imp 2730 2736
imp 2737 89
imp 2738 104
imp 2726 2739
all 2740
* 283 2158
s 2742
= 169 2743
imp 2744 89
all 2745
imp 2746 89
* 1 2743
+ 2748 17
= 2287 2749
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
imp 2747 2754
imp 2755 89
= 7 2743
imp 2757 89
all 2758
imp 2759 89
+ 2748 5
= 2287 2761
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
imp 2760 2766
imp 2767 89
imp 2768 104
imp 2756 2769
all 2770
all 2771
v n19
= 2773 462
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
imp 460 2778
imp 2779 89
= 2773 617
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
imp 616 2785
imp 2786 89
imp 2787 104
imp 2780 2788
all 2789
all 2790
all 2791
spec 630 1694 1084
spec 2792 951 2793
spec 2772 1382 2794
spec 2741 364 2795
spec 2714 2342 2796
mp 2688 2797 1084
mp 1889 2798 1084
subst 2340 2342 127 2676 2799
intro 2800
mp 1904 1084 1084
intro 2802
intro 2803
mp 1906 1084 2804
intro 2805
dne 2806
mp 1904 2801 2807
intro 2808
mp 1889 1084 1084
intro 2810
intro 2811
mp 1906 1084 2812
intro 2813
dne 2814
mp 1889 2809 2815
intro 2816
mp 1907 1084 1084
intro 2818
intro 2819
mp 1909 1084 2820
intro 2821
dne 2822
mp 1907 2817 2823
intro 2824
mp 1867 1084 1084
intro 2826
intro 2827
mp 1909 1084 2828
intro 2829
dne 2830
mp 1867 2825 2831
intro 2832
mp 1910 1084 1084
intro 2834
intro 2835
mp 1912 1084 2836
intro 2837
dne 2838
mp 1910 2833 2839
intro 2840
mp 1849 1084 1084
intro 2842
intro 2843
mp 1912 1084 2844
intro 2845
dne 2846
mp 1849 2841 2847
intro 2848
mp 1913 2849 1084
mp 2339 1084 2850
intro 2851
gen 2852
mp 1915 1084 2853
intro 2854
dne 2855
mp 2338 1084 2856
intro 2857
gen 2858
mp 1918 2337 2859
intro 2860
dne 2861
mp 1826 1084 2862
intro 2863
gen 2864
mp 1793 1825 2865
intro 2866
dne 2867
mp 37 1084 2868
intro 2869
gen 2870
mp 1744 1776 2871
intro 2872
dne 2873
intro 2874
intro 2875
gen 2876
gen 2877
intro 2878
intro 2879
gen 2880
mp 1465 1727 2881
mp 1349 1427 2882
intro 2883
intro 2884
intro 2885
intro 2886
intro 2887
gen 2888
gen 2889
gen 2890
gen 2891
gen 2892
gen 2893
gen 2894
gen 2895
mp 1009 1339 2896
intro 2897
imp 750 89
imp 2434 750
+ 721 1
= 2901 364
imp 2902 89
imp 730 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 359 2908
imp 2909 89
imp 2900 2910
imp 2911 89
imp 2434 2533
* 127 1
+ 2914 5
= 2915 364
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
imp 756 2920
imp 2921 89
imp 359 2922
imp 2923 89
imp 2913 2924
imp 2925 89
imp 2926 761
imp 2912 2927
imp 359 2928
= 216 364
imp 2930 89
all 2931
imp 2932 89
= 127 0
imp 2934 751
= 7 512
imp 2936 89
all 2937
imp 2938 89
* 364 17
+ 2940 1
= 2941 512
imp 2942 89
imp 2939 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2933 2948
imp 2949 89
imp 2935 2950
imp 2951 89
= 1 364
imp 2934 2953
* 364 1
+ 2955 5
= 2956 512
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
imp 730 2961
imp 2962 89
imp 2933 2963
imp 2964 89
imp 2954 2965
imp 2966 89
imp 2967 736
imp 2952 2968
imp 2933 2969
all 2970
= 757 519
imp 2972 89
imp 756 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 493 2978
imp 2979 89
imp 752 2980
imp 2981 89
= 1 512
imp 750 2983
= 771 519
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
imp 423 2989
imp 2990 89
imp 493 2991
imp 2992 89
imp 2984 2993
imp 2994 89
= 783 512
imp 2996 89
imp 423 2997
imp 2998 89
imp 2995 2999
imp 2982 3000
imp 493 3001
all 3002
all 3003
spec 793 112 1084
spec 3004 17 3005
spec 2971 5 3006
spec 2929 1 3007
= 0 17
imp 3009 89
= 2 112
imp 3011 89
all 3012
imp 3013 89
= 0 1
imp 3015 89
imp 3016 229
imp 97 3017
spec 210 0 1084
spec 3018 17 3019
spec 97 17 1084
mp 3014 3020 3021
refl 0
law 3023
subst 191 0 17 1084 3024
mp 750 1084 3025
intro 3026
mp 3010 3022 3027
mp 493 3008 3028
mp 768 3029 1084
mp 782 3030 1084
mp 784 1084 1084
intro 3032
intro 3033
mp 786 3031 3034
intro 3035
dne 3036
mp 784 1084 3037
intro 3038
= 445 1
mp 770 1084 1084
intro 3041
intro 3042
mp 781 1084 3043
intro 3044
dne 3045
mp 750 3046 1084
spec 3 1 1084
= 445 13
= 348 1
* 0 5
spec 49 5 1084
* 1 17
= 348 3053
refl 69
law 3055
subst 3054 17 0 1084 3056
subst 3050 3051 0 3052 3057
refl 783
law 3059
subst 3049 69 0 3058 3060
subst 3040 2 1 3048 3061
subst 3040 1 112 3047 3062
mp 784 1084 3063
intro 3064
mp 2899 3039 3065
intro 3066
dne 3067
intro 3068
intro 3069
gen 3070
gen 3071
gen 3072
gen 3073
mp 800 2898 3074
intro 3075
mp 765 1084 1084
intro 3077
intro 3078
mp 767 1084 3079
intro 3080
dne 3081
mp 493 3082 1084
= 445 127
imp 3084 89
imp 1028 3085
imp 3086 89
+ 2914 17
= 3088 364
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
imp 1028 3093
imp 3094 89
imp 720 3090
imp 3096 89
* 364 127
+ 3098 1
= 3099 512
imp 3100 89
imp 2939 3101
imp 3102 89
= 112 1
= 5 17
imp 3105 89
imp 3104 3106
+ 721 5
= 3108 364
imp 3109 89
imp 511 3110
imp 3111 89
= 665 512
imp 3113 89
all 3114
imp 3115 89
+ 3098 17
= 3117 512
imp 3118 89
imp 3116 3119
imp 3120 89
* 364 5
+ 3122 1
= 3123 512
imp 3124 89
imp 2939 3125
imp 3126 89
= 127 5
imp 3128 739
imp 3129 89
imp 3127 3130
imp 3121 3131
= 562 519
imp 3133 89
all 3134
imp 3135 89
* 512 364
+ 3137 112
= 3138 519
imp 3139 89
imp 3136 3140
imp 3141 89
= 7 519
imp 3143 89
all 3144
imp 3145 89
* 512 5
+ 3147 1
= 3148 519
imp 3149 89
imp 3146 3150
imp 3151 89
= 364 5
imp 3104 89
imp 3153 3154
imp 3155 89
imp 3152 3156
imp 3142 3157
all 3158
= 665 690
imp 3160 89
all 3161
imp 3162 89
* 519 512
+ 3164 17
= 3165 690
imp 3166 89
imp 3163 3167
imp 3168 89
= 7 690
imp 3170 89
all 3171
imp 3172 89
* 519 5
+ 3174 1
= 3175 690
imp 3176 89
imp 3173 3177
imp 3178 89
= 512 5
imp 3180 739
imp 3181 89
imp 3179 3182
imp 3169 3183
all 3184
all 3185
= 665 888
imp 3187 89
all 3188
imp 3189 89
+ 908 17
= 3191 888
imp 3192 89
imp 3190 3193
imp 3194 89
* 690 5
+ 3196 1
= 3197 888
imp 3198 89
imp 907 3199
imp 3200 89
imp 3201 741
imp 3195 3202
all 3203
all 3204
all 3205
= 722 865
imp 3207 89
imp 720 3208
imp 3209 89
= 732 865
imp 3211 89
imp 730 3212
imp 3213 89
imp 3214 741
imp 3210 3215
all 3216
all 3217
all 3218
all 3219
spec 748 364 1084
spec 3220 127 3221
spec 3206 112 3222
spec 3186 5 3223
spec 3159 1 3224
spec 3132 17 3225
mp 3112 3226 1084
mp 3097 3227 1084
mp 3105 1084 1084
intro 3229
intro 3230
mp 3107 3228 3231
intro 3232
dne 3233
subst 3103 5 17 3234 1084
intro 3235
mp 720 1084 1084
mp 3089 3237 1084
intro 3238
mp 3097 3236 3239
mp 726 1084 3240
intro 3241
gen 3242
mp 3091 1084 3243
intro 3244
dne 3245
intro 3246
mp 3092 1084 1084
intro 3248
intro 3249
mp 3094 1084 3250
intro 3251
dne 3252
mp 3092 3247 3253
intro 3254
mp 1028 1084 1084
intro 3256
intro 3257
mp 3094 1084 3258
intro 3259
dne 3260
mp 1028 3255 3261
intro 3262
= 5 127
imp 2434 3264
imp 359 3095
imp 3266 89
imp 3265 3267
mp 3266 1084 1084
intro 3269
intro 3270
mp 3268 1084 3271
intro 3272
dne 3273
mp 359 3274 1084
mp 3095 3263 3275
intro 3276
mp 758 1084 1084
intro 3278
intro 3279
mp 760 1084 3280
intro 3281
dne 3282
mp 758 3277 3283
intro 3284
mp 756 1084 1084
intro 3286
intro 3287
mp 760 1084 3288
intro 3289
dne 3290
mp 756 3285 3291
intro 3292
mp 761 3293 1084
mp 3087 1084 3294
intro 3295
gen 3296
mp 763 3083 3297
intro 3298
dne 3299
intro 3300
intro 3301
intro 3302
gen 3303
gen 3304
gen 3305
gen 3306
mp 794 3076 3307
intro 3308
= 364 193
imp 3310 89
all 3311
spec 337 127 1084
= 216 283
imp 3314 89
all 3315
imp 3316 89
= 216 561
imp 3318 89
all 3319
imp 3320 89
= 562 5
imp 3322 89
all 3323
imp 3324 89
imp 3325 229
imp 3321 3326
imp 108 229
imp 225 3328
all 3329
spec 125 51 1084
spec 3330 168 3331
spec 3327 127 3332
imp 97 220
spec 175 0 1084
spec 3334 17 3335
mp 3014 3336 3021
mp 3317 3333 3337
intro 3237
intro 3339
mp 725 1084 3340
intro 3341
dne 3342
mp 720 3338 3343
mp 2933 3313 3344
= 127 17
imp 737 89
imp 3346 3347
imp 3348 89
= 562 6
imp 3350 89
all 3351
imp 3352 89
* 193 127
+ 3354 112
= 3355 512
imp 3356 89
imp 3353 3357
imp 3358 89
* 193 17
+ 3360 5
= 3361 512
imp 3362 89
imp 173 3363
imp 3364 89
= 113 364
imp 3366 89
all 3367
imp 3368 89
+ 364 1
= 3370 112
imp 3371 89
all 3372
imp 3373 89
+ 512 1
= 3375 5
imp 3376 89
all 3377
imp 3378 89
= 8 512
imp 3380 89
all 3381
imp 3382 89
= 364 1
imp 3383 3384
imp 3379 3385
spec 214 127 1084
spec 3386 17 3387
= 665 168
imp 3389 89
all 3390
imp 3391 89
* 6 112
+ 3393 17
= 3394 519
+ 58 127
= 3396 519
imp 3397 363
imp 3395 3398
imp 3392 3399
= 562 283
imp 3401 89
all 3402
imp 3403 89
* 168 5
+ 3405 112
= 3406 690
* 168 1
+ 3408 364
= 3409 690
imp 3410 204
imp 3407 3411
imp 3404 3412
all 3413
= 1934 561
imp 3415 89
all 3416
imp 3417 89
* 283 5
+ 3419 127
= 3420 888
= 587 888
imp 3422 204
imp 3421 3423
imp 3418 3424
all 3425
all 3426
= 569 865
= 572 865
imp 3429 204
imp 3428 3430
imp 567 3431
all 3432
all 3433
all 3434
= 569 872
= 572 872
imp 3437 204
imp 3436 3438
imp 567 3439
all 3440
all 3441
all 3442
all 3443
spec 581 512 1084
spec 3444 1 3445
spec 3435 5 3446
spec 3427 112 3447
spec 3414 17 3448
spec 3400 127 3449
mp 173 3450 1084
mp 3362 3451 1084
mp 3356 3452 1084
mp 3374 3388 3453
= 1934 168
imp 3455 89
all 3456
imp 3457 89
* 6 364
+ 3459 127
= 3460 519
+ 58 17
= 3462 519
imp 3463 3383
imp 3461 3464
imp 3458 3465
= 1939 283
imp 3467 89
all 3468
imp 3469 89
+ 3405 364
= 3471 690
+ 3408 112
= 3473 690
imp 3474 204
imp 3472 3475
imp 3470 3476
all 3477
= 2070 561
imp 3479 89
all 3480
imp 3481 89
+ 3419 512
= 3483 888
imp 3484 3423
imp 3482 3485
all 3486
all 3487
spec 3435 112 3446
spec 3488 5 3489
spec 3478 127 3490
spec 3466 17 3491
mp 3353 3492 1084
mp 3356 3493 1084
mp 3362 3494 1084
mp 3369 3454 3495
mp 3346 1084 3496
+ 3354 5
= 3355 3498
+ 1 127
= 3500 42
imp 3501 3346
+ 1 364
= 3503 13
imp 3504 3153
all 3505
spec 46 112 1084
spec 3506 5 3507
spec 3502 3354 3508
= 3460 1
= 519 1
= 3394 3462
refl 127
law 3513
subst 2953 127 17 3496 3514
refl 3361
law 3516
subst 3512 17 127 3515 3517
= 1 3394
subst 3519 3361 512 1084 3517
subst 3511 3361 3498 3518 3520
subst 3510 512 3498 3521 1084
mp 3499 3509 3522
mp 737 3497 3523
intro 3524
intro 3525
mp 3362 1084 1084
intro 3527
intro 3528
mp 3364 1084 3529
intro 3530
dne 3531
mp 3362 3526 3532
intro 3533
mp 173 1084 1084
intro 3535
intro 3536
mp 3364 1084 3537
intro 3538
dne 3539
mp 173 3534 3540
intro 3541
= 665 5
imp 3543 89
all 3544
imp 3545 89
* 1 112
+ 3547 17
= 3548 519
imp 3549 89
imp 3546 3550
imp 3551 89
subst 3552 364 193 1084 1084
mp 3365 3542 3553
intro 3554
mp 3356 1084 1084
intro 3556
intro 3557
mp 3358 1084 3558
intro 3559
dne 3560
mp 3356 3555 3561
intro 3562
mp 3353 1084 1084
intro 3564
intro 3565
mp 3358 1084 3566
intro 3567
dne 3568
mp 3353 3563 3569
intro 3570
= 1934 5
imp 3572 89
all 3573
imp 3574 89
* 1 364
+ 3576 127
= 3577 519
imp 3578 89
imp 3575 3579
imp 3580 89
subst 3581 364 193 1084 1084
mp 3359 3571 3582
mp 3349 1084 3583
intro 3584
gen 3585
mp 3312 3345 3586
intro 3587
dne 3588
intro 3589
intro 3590
gen 3591
gen 3592
gen 3593
gen 3594
gen 3595
gen 3596
mp 749 3309 3597
intro 3598
imp 363 268
imp 229 3600
all 3601
+ 364 17
+ 3603 1
= 3604 5
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
imp 3602 3609
imp 3610 89
imp 3611 89
imp 229 3612
imp 3613 89
imp 3614 89
all 3615
+ 512 112
+ 3617 1
= 3618 5
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
imp 271 3623
imp 3624 89
imp 3625 89
imp 229 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
spec 281 113 1084
spec 3631 5 3632
* 563 5
s 3634
= 562 3635
imp 3636 89
all 3637
imp 3638 89
* 1 3635
+ 3640 127
= 17 3641
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
imp 3639 3646
imp 3647 89
= 169 519
imp 3649 89
all 3650
imp 3651 89
* 168 690
s 3653
= 7 3654
imp 3655 89
all 3656
imp 3657 89
* 1 3654
+ 3659 5
= 888 3660
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
imp 3658 3665
imp 3666 89
imp 3667 325
imp 3652 3668
all 3669
all 3670
imp 3671 89
imp 3648 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 699 650
imp 683 3681
all 3682
all 3683
imp 3684 89
all 3685
= 3370 5
imp 3687 89
all 3688
imp 3689 89
imp 1343 268
imp 229 3691
all 3692
imp 3667 650
imp 3652 3694
all 3695
all 3696
imp 3697 89
all 3698
imp 3699 89
imp 3379 3700
imp 3693 3701
imp 229 3702
= 2624 5
imp 3704 89
all 3705
imp 3706 89
* 168 888
s 3708
= 7 3709
imp 3710 89
all 3711
imp 3712 89
* 1 3709
+ 3714 5
= 865 3715
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
imp 3713 3720
imp 3721 89
imp 3722 650
imp 511 3723
all 3724
all 3725
imp 3726 89
all 3727
imp 3728 89
imp 3707 3729
imp 271 3730
imp 229 3731
all 3732
= 872 521
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
imp 518 3738
imp 3739 89
imp 3740 650
imp 511 3741
all 3742
all 3743
imp 3744 89
all 3745
imp 3746 89
imp 2646 3747
imp 271 3748
imp 229 3749
all 3750
all 3751
spec 663 127 1084
spec 3752 112 3753
spec 3733 17 3754
spec 3703 1 3755
mp 229 3756 1084
mp 3602 3757 1084
= 3370 3603
imp 3759 89
all 3760
imp 3761 89
= 3375 3617
imp 3763 89
all 3764
imp 3765 89
imp 3622 3379
imp 3766 3767
= 2624 17
imp 3769 89
all 3770
imp 3771 89
imp 108 3707
imp 3772 3773
all 3774
+ 127 5
spec 125 127 1084
spec 3775 3776 3777
spec 3768 1 3778
= 3776 3776
spec 3760 5 1084
refl 3776
law 3782
mp 3780 3781 3783
intro 3784
mp 3762 3779 3785
mp 3608 3786 1084
mp 3690 3758 3787
* 1382 5
s 3789
= 1934 3790
imp 3791 89
all 3792
imp 3793 89
* 1 3790
+ 3795 364
= 17 3796
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
imp 3794 3801
imp 3802 89
imp 3722 325
imp 925 3804
all 3805
all 3806
imp 3807 89
imp 3803 3808
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
* 563 112
s 3817
= 562 3818
imp 3819 89
all 3820
imp 3821 89
* 1 3818
+ 3823 127
= 5 3824
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
imp 3822 3829
imp 3830 89
= 127 1034
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
imp 1032 3836
imp 3837 89
= 112 1034
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
imp 1032 3843
imp 3844 89
imp 3838 3845
imp 3652 3846
all 3847
all 3848
imp 3849 89
imp 3831 3850
imp 3851 89
imp 3852 89
all 3853
imp 1343 416
imp 229 3855
all 3856
imp 3383 497
imp 229 3858
all 3859
* 1382 127
s 3861
= 169 3862
imp 3863 89
all 3864
imp 3865 89
* 1 3862
+ 3867 17
= 5 3868
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
imp 3866 3873
imp 3874 89
= 364 521
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
imp 518 3880
imp 3881 89
imp 3882 535
imp 925 3883
all 3884
all 3885
imp 3886 89
imp 3875 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 264 3892
imp 3860 3893
imp 493 3894
imp 264 368
imp 229 3896
all 3897
= 169 384
imp 3899 89
all 3900
imp 3901 89
* 1 384
+ 3903 17
= 5 3904
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
imp 3902 3909
imp 3910 89
= 512 692
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
imp 689 3916
imp 3917 89
= 112 692
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
imp 689 3923
imp 3924 89
imp 3918 3925
imp 511 3926
all 3927
all 3928
imp 3929 89
imp 3911 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 363 3935
imp 3898 3936
imp 359 3937
all 3938
spec 551 1 1084
spec 550 5 3940
spec 3939 112 3941
spec 3895 17 3942
mp 225 3943 1084
mp 3857 3944 1084
= 3618 17
imp 3946 89
all 3947
imp 3948 89
= 113 3617
imp 3950 89
all 3951
imp 3952 89
+ 519 127
= 128 3954
imp 3955 89
all 3956
imp 3957 89
+ 3954 1
= 3959 5
imp 3960 89
all 3961
imp 3962 89
imp 3963 635
imp 3958 3964
= 3370 17
imp 3966 89
all 3967
imp 3968 89
imp 108 3690
imp 3969 3970
all 3971
spec 125 17 1084
spec 3972 3603 3973
spec 3965 5 3974
+ 17 364
= 3976 3603
spec 3951 364 1084
+ 1 112
= 113 3979
spec 15 17 1084
spec 3980 364 3981
mp 3977 3978 3982
intro 3983
mp 3953 3975 3984
mp 3949 3985 1084
mp 117 3945 3986
* 1872 5
s 3988
= 1939 3989
imp 3990 89
all 3991
imp 3992 89
* 1 3989
+ 3994 512
= 17 3995
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
imp 3993 4000
imp 4001 89
= 169 888
imp 4003 89
all 4004
imp 4005 89
* 168 865
s 4007
= 7 4008
imp 4009 89
all 4010
imp 4011 89
* 1 4008
+ 4013 5
= 872 4014
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
imp 4012 4019
imp 4020 89
imp 4021 325
imp 4006 4022
all 4023
all 4024
imp 4025 89
imp 4002 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
spec 4032 1 1084
imp 3667 3845
imp 3652 4036
all 4037
all 4038
imp 4039 89
imp 3831 4040
imp 4041 89
spec 3811 17 1084
mp 3831 1084 1084
= 364 1171
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
imp 1170 4049
imp 4050 89
= 127 1171
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
imp 1170 4056
imp 4057 89
imp 4051 4058
imp 3163 4059
= 364 692
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
imp 689 4065
imp 4066 89
imp 3918 4067
imp 4006 4068
all 4069
spec 4070 5 1084
spec 4060 1 4071
mp 3652 4072 1084
* 283 888
s 4074
= 7 4075
imp 4076 89
all 4077
imp 4078 89
* 1 4075
+ 4080 5
= 865 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
imp 4079 4086
imp 4087 89
imp 4088 4051
imp 3163 4089
imp 4021 3918
imp 4006 4091
all 4092
spec 4093 5 1084
spec 4090 1 4094
mp 3652 4095 1084
mp 3667 4096 1084
mp 3838 4073 4097
intro 4098
intro 4099
gen 4100
gen 4101
mp 4039 4044 4102
intro 4103
mp 4042 4043 4104
intro 4105
mp 3813 4035 4106
intro 4107
intro 4108
mp 3849 1084 1084
intro 4110
intro 4111
mp 3851 1084 4112
intro 4113
dne 4114
mp 3849 4109 4115
intro 4116
intro 4044
intro 4118
mp 3851 1084 4119
intro 4120
dne 4121
mp 3831 4117 4122
intro 4123
mp 3852 4124 1084
mp 4034 1084 4125
intro 4126
gen 4127
mp 3854 3987 4128
intro 4129
dne 4130
mp 3816 1084 4131
intro 4132
gen 4133
mp 3686 3788 4134
intro 4135
dne 4136
intro 4137
mp 3608 1084 1084
intro 4139
intro 4140
mp 3610 1084 4141
intro 4142
dne 4143
mp 3608 4138 4144
intro 4145
mp 3602 1084 1084
intro 4147
intro 4148
mp 3610 1084 4149
intro 4150
dne 4151
mp 3602 4146 4152
intro 4153
mp 3611 1084 1084
intro 4155
intro 4156
mp 3613 1084 4157
intro 4158
dne 4159
mp 3611 4154 4160
intro 4161
mp 229 1084 1084
intro 4163
intro 4164
mp 3613 1084 4165
intro 4166
dne 4167
mp 229 4162 4168
intro 4169
mp 3614 4170 1084
mp 3680 1084 4171
intro 4172
gen 4173
mp 3616 3633 4174
intro 4175
dne 4176
gen 4177
gen 4178
gen 4179
gen 4180
mp 716 3599 4181
intro 4182
imp 699 3845
imp 1028 4184
all 4185
all 4186
imp 4187 89
all 4188
imp 4189 89
imp 264 4190
all 4191
spec 4191 5 1084
mp 1211 4193 1213
intro 4194
= 169 561
imp 4196 89
all 4197
imp 4198 89
imp 4199 4184
all 4200
all 4201
imp 4202 89
all 4203
imp 4204 89
imp 423 4205
imp 4191 4206
all 4207
= 169 0
imp 4209 89
all 4210
imp 4211 89
imp 4212 651
all 4213
all 4214
imp 4215 89
all 4216
imp 4217 89
imp 1240 4218
ind 4191
= 0 318
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
imp 307 4225
imp 4226 89
imp 1041 4227
imp 4212 4228
all 4229
all 4230
spec 4216 0 1084
= 169 17
imp 4233 89
all 4234
imp 4235 89
spec 181 5 1084
= 665 0
imp 4238 89
all 4239
imp 4240 89
imp 97 3546
imp 4241 4242
= 562 17
imp 4244 89
all 4245
imp 4246 89
imp 108 3325
imp 4247 4248
all 4249
spec 125 6 1084
spec 4250 0 4251
spec 4243 5 4252
mp 4212 4253 1084
spec 97 5 1084
mp 1240 4254 4255
mp 4236 4237 4256
intro 4257
dne 4258
intro 4259
intro 4260
gen 4261
gen 4262
mp 4231 4232 4263
intro 4264
intro 4265
mp 4219 4220 4266
mp 264 1084 1084
= 169 563
imp 4269 89
all 4270
imp 4271 89
imp 3667 535
imp 4272 4273
all 4274
all 4275
imp 4276 89
all 4277
imp 4278 89
imp 1178 89
all 4280
imp 699 89
all 4282
imp 4283 89
= 888 318
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
imp 307 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
all 4294
spec 335 364 1084
spec 4295 127 4296
spec 4284 5 4297
= 169 1382
imp 4299 89
all 4300
imp 4301 89
imp 3722 3925
imp 4302 4303
all 4304
all 4305
imp 4306 89
all 4307
imp 4308 89
= 5 1141
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
imp 1140 4314
imp 4315 89
imp 4067 3925
imp 683 4317
all 4318
all 4319
imp 4320 89
imp 4316 4321
imp 4322 89
imp 4323 89
all 4324
= 59 512
imp 4326 89
all 4327
imp 4328 89
imp 1343 4329
imp 229 4330
all 4331
= 169 1366
imp 4333 89
all 4334
imp 4335 89
+ 1371 17
= 5 4337
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
imp 4336 4342
imp 4343 89
= 512 3660
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
imp 3658 4349
imp 4350 89
= 112 3660
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
imp 3658 4356
imp 4357 89
imp 4351 4358
imp 3652 4359
all 4360
all 4361
imp 4362 89
imp 4344 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
imp 1343 4368
imp 4332 4369
imp 2933 4370
= 216 512
imp 4372 89
all 4373
imp 4374 89
= 59 519
imp 4376 89
all 4377
imp 4378 89
imp 264 4379
imp 229 4380
all 4381
* 283 519
s 4383
= 169 4384
imp 4385 89
all 4386
imp 4387 89
* 1 4384
+ 4389 17
= 5 4390
imp 4391 89
all 4392
imp 4393 89
imp 4394 89
imp 4388 4395
imp 4396 89
= 519 3715
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
imp 3713 4402
imp 4403 89
= 112 3715
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
imp 3713 4409
imp 4410 89
imp 4404 4411
imp 511 4412
all 4413
all 4414
imp 4415 89
imp 4397 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 3383 4421
imp 4382 4422
imp 4375 4423
all 4424
= 690 521
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
imp 518 4430
imp 4431 89
imp 4432 535
imp 511 4433
all 4434
all 4435
imp 4436 89
imp 507 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 264 4442
imp 500 4443
imp 493 4444
all 4445
all 4446
spec 551 5 1084
spec 4447 112 4448
spec 4425 17 4449
spec 4371 1 4450
mp 359 4451 1084
= 8 519
imp 4453 89
all 4454
imp 4455 89
imp 4456 4329
imp 229 4457
spec 4458 1 1084
mp 229 4459 1084
= 128 512
imp 4461 89
all 4462
imp 4463 89
= 25 364
imp 4465 89
all 4466
imp 4467 89
imp 3690 108
imp 4468 4469
spec 124 112 1317
spec 4470 364 4471
mp 363 4472 1084
mp 4464 4473 1084
mp 3383 4460 4474
intro 4475
intro 4476
gen 4477
mp 371 4452 4478
= 2624 127
imp 4480 89
all 4481
imp 4482 89
= 25 690
imp 4484 89
all 4485
imp 4486 89
imp 2646 108
imp 4487 4488
spec 124 512 1317
spec 4489 112 4490
= 7 832
imp 4492 89
all 4493
imp 4494 89
+ 837 5
= 690 4496
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
imp 4495 4501
imp 4502 89
= 8 690
imp 4504 89
all 4505
imp 4506 89
imp 4503 4507
= 8 888
imp 4509 89
all 4510
imp 4511 89
imp 3667 4512
all 4513
= 865 318
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
imp 307 4519
imp 4520 89
= 8 865
imp 4522 89
all 4523
imp 4524 89
imp 4521 4525
all 4526
all 4527
spec 556 512 1084
spec 4528 364 4529
spec 4514 17 4530
spec 4508 1 4531
mp 1178 4532 1084
mp 4456 4491 4533
mp 4483 4534 1084
mp 363 4479 4535
= 169 1872
imp 4537 89
all 4538
imp 4539 89
imp 4021 4358
imp 4540 4541
all 4542
all 4543
imp 4544 89
all 4545
imp 4546 89
spec 4545 1 1084
= 5 364
imp 4549 89
= 512 890
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
imp 887 4555
imp 4556 89
= 127 890
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
imp 887 4562
imp 4563 89
imp 4557 4564
imp 864 4565
= 364 3715
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
imp 3713 4571
imp 4572 89
imp 4404 4573
imp 925 4574
all 4575
spec 4576 5 1084
spec 4566 1 4577
mp 683 4578 1084
imp 1558 4557
imp 864 4580
imp 1808 4404
imp 925 4582
all 4583
spec 4584 5 1084
spec 4581 1 4585
mp 683 4586 1084
mp 3722 4587 1084
mp 4067 4579 4588
intro 4589
= 25 512
imp 4591 89
all 4592
imp 4593 89
imp 739 3546
imp 121 4595
spec 210 5 1084
spec 4596 364 4597
= 665 6
imp 4599 89
all 4600
imp 4601 89
imp 4602 121
spec 252 5 1084
spec 4603 364 4604
mp 4302 4605 1084
mp 4594 4598 4606
mp 4550 4607 1084
mp 683 4590 4608
mp 3925 1084 4609
intro 4610
* 6 690
s 4612
= 169 4613
imp 4614 89
all 4615
imp 4616 89
* 1 4613
+ 4618 17
= 127 4619
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
imp 4617 4624
imp 4625 89
refl 5
law 4627
subst 2478 5 364 1084 4628
= 7 1384
imp 4630 89
all 4631
imp 4632 89
+ 1389 5
= 865 4634
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
imp 4633 4639
imp 4640 89
* 1872 690
s 4642
= 7 4643
imp 4644 89
all 4645
imp 4646 89
* 1 4643
+ 4648 5
= 127 4649
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
imp 4647 4654
imp 4655 89
= 562 1384
imp 4657 89
all 4658
imp 4659 89
+ 1389 127
= 865 4661
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
imp 4660 4666
imp 4667 89
* 1872 865
s 4669
= 1934 4670
imp 4671 89
all 4672
imp 4673 89
* 1 4670
+ 4675 364
= 872 4676
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
imp 4674 4681
imp 4682 89
= 7 4670
imp 4684 89
all 4685
imp 4686 89
+ 4675 5
= 872 4688
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
imp 4687 4693
imp 4694 89
imp 4695 2588
imp 4683 4696
* 2019 872
s 4698
= 169 4699
imp 4700 89
all 4701
imp 4702 89
* 1 4699
+ 4704 17
= 944 4705
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
imp 4703 4710
imp 4711 89
= 7 4699
imp 4713 89
all 4714
imp 4715 89
+ 4704 5
= 944 4717
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
imp 4716 4722
imp 4723 89
imp 4724 104
imp 4712 4725
all 4726
spec 1693 364 1715
spec 4727 112 4728
spec 4697 1 4729
mp 4668 4730 1084
mp 4641 4731 1084
subst 4656 112 1 4732 1084
intro 4733
* 6 865
s 4735
= 169 4736
imp 4737 89
all 4738
imp 4739 89
* 1 4736
+ 4741 17
= 872 4742
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
imp 4740 4747
imp 4748 89
refl 364
law 4750
subst 2983 364 5 4629 4751
subst 4749 5 364 4752 1084
mp 4641 4734 4753
subst 4626 364 5 4629 4754
mp 3925 1084 4755
intro 4756
mp 4550 4611 4757
intro 4758
dne 4759
intro 4760
intro 4761
gen 4762
gen 4763
mp 4306 4548 4764
intro 4765
intro 4766
mp 4320 1084 1084
intro 4768
intro 4769
mp 4322 1084 4770
intro 4771
dne 4772
mp 4320 4767 4773
intro 4774
mp 4316 1084 1084
intro 4776
intro 4777
mp 4322 1084 4778
intro 4779
dne 4780
mp 4316 4775 4781
intro 4782
mp 4323 4783 1084
mp 4547 1084 4784
intro 4785
gen 4786
mp 4325 4536 4787
intro 4788
dne 4789
mp 4309 1084 4790
intro 4791
gen 4792
mp 4281 4298 4793
intro 4794
dne 4795
mp 4279 1084 4796
intro 4797
gen 4798
mp 4189 4268 4799
intro 4800
dne 4801
intro 4802
mp 264 4803 1322
intro 4804
intro 4805
gen 4806
mp 4208 4267 4807
mp 4192 4195 4808
intro 4809
intro 4810
intro 4811
gen 4812
gen 4813
gen 4814
gen 4815
mp 664 4183 4816
intro 4817
+ 470 5
= 4819 364
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
imp 616 4824
imp 4825 89
+ 470 17
= 4827 364
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
imp 460 4832
imp 4833 89
= 665 847
imp 4835 89
all 4836
imp 4837 89
* 847 1
+ 4839 112
= 4840 512
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
imp 4838 4845
imp 4846 89
+ 4839 5
= 4848 512
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
imp 851 4853
imp 4854 89
imp 4855 738
imp 4847 4856
* 1366 1
+ 4858 17
= 4859 519
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
imp 4336 4864
imp 4865 89
+ 4858 5
= 4867 519
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
imp 1370 4872
imp 4873 89
imp 4874 104
imp 4866 4875
all 4876
= 587 690
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
imp 586 4882
imp 4883 89
= 289 690
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
imp 287 4889
imp 4890 89
imp 4891 104
imp 4884 4892
all 4893
all 4894
spec 606 127 1084
spec 4895 302 4896
spec 4877 5 4897
spec 4857 1 4898
imp 860 4855
* 514 1
+ 4901 5
= 4902 519
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
imp 518 4907
imp 4908 89
imp 528 4909
all 4910
= 690 318
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
imp 307 4916
imp 4917 89
= 309 690
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
imp 307 4923
imp 4924 89
imp 4918 4925
all 4926
all 4927
spec 611 127 1084
spec 4928 112 4929
spec 4911 17 4930
spec 4900 5 4931
mp 469 4932 1084
mp 4834 4899 4933
spec 4900 1 4931
mp 624 4935 1084
mp 4826 4934 4936
intro 4937
intro 4938
gen 4939
gen 4940
gen 4941
gen 4942
gen 4943
mp 631 4818 4944
intro 4945
mp 307 1084 1084
intro 4947
intro 4948
mp 324 1084 4949
intro 4950
dne 4951
mp 307 1084 4952
mp 322 1084 1084
intro 4954
intro 4955
mp 324 1084 4956
intro 4957
dne 4958
spec 4829 1 1084
* 428 5
+ 4961 17
= 4962 1
subst 2953 127 318 1084 3514
= 4962 42
= 470 461
spec 66 303 1084
spec 4966 1 4967
refl 309
law 4969
subst 4965 308 317 4968 4970
subst 4963 318 127 4964 4971
mp 310 4960 4972
intro 4973
mp 4831 1084 4974
intro 4975
gen 4976
mp 321 4959 4977
intro 4978
dne 4979
mp 313 4953 4980
intro 4981
intro 4982
gen 4983
gen 4984
gen 4985
gen 4986
mp 612 4946 4987
intro 4988
imp 573 89
all 4990
+ 568 17
= 569 4992
= 3500 3979
imp 4994 2338
spec 3506 17 3507
spec 4995 568 4996
* 563 17
+ 4998 127
= 4999 1
* 563 1
+ 5001 112
+ 4998 112
= 5002 5003
imp 264 738
imp 121 5005
spec 214 5 1084
spec 5006 1 5007
= 665 563
imp 5009 89
all 5010
imp 5011 89
= 562 1382
imp 5013 89
all 5014
imp 5015 89
+ 3634 112
= 5017 512
+ 5001 127
= 5019 512
imp 5020 204
imp 5018 5021
imp 5016 5022
= 1934 1872
imp 5024 89
all 5025
imp 5026 89
+ 3789 127
= 5028 519
* 1382 1
+ 5030 364
= 5031 519
imp 5032 204
imp 5029 5033
imp 5027 5034
all 5035
= 1939 2019
imp 5037 89
all 5038
imp 5039 89
+ 3988 364
= 5041 690
* 1872 1
+ 5043 17
= 5044 690
imp 5045 204
imp 5042 5046
imp 5040 5047
all 5048
all 5049
= 562 2150
imp 5051 89
all 5052
imp 5053 89
* 2019 5
+ 5055 112
= 5056 888
* 2019 1
+ 5058 17
= 5059 888
imp 5060 204
imp 5057 5061
imp 5054 5062
all 5063
all 5064
all 5065
all 3435
spec 581 364 1084
spec 5067 127 5068
spec 5066 17 5069
spec 5050 112 5070
spec 5036 1 5071
spec 5023 5 5072
mp 5012 5073 1084
mp 573 5074 1084
mp 570 5075 1084
mp 108 5008 5076
= 1934 1382
imp 5078 89
all 5079
imp 5080 89
= 4999 512
= 5002 512
imp 5083 264
imp 5082 5084
imp 5081 5085
= 1939 1872
imp 5087 89
all 5088
imp 5089 89
+ 3789 364
= 5091 519
+ 5030 127
= 5093 519
imp 5094 204
imp 5092 5095
imp 5090 5096
all 5097
= 2070 2019
imp 5099 89
all 5100
imp 5101 89
+ 3988 512
= 5103 690
imp 5104 5046
imp 5102 5105
all 5106
all 5107
spec 5066 112 5069
spec 5108 17 5109
spec 5098 5 5110
spec 5086 1 5111
mp 567 5112 1084
mp 570 5113 1084
mp 573 5114 1084
mp 204 5077 5115
subst 2478 5 1 5116 4628
subst 1066 1 5 5117 1590
refl 4992
law 5119
subst 5004 5 1 5118 5120
= 1 5017
refl 572
law 5123
subst 5122 572 364 1084 5124
subst 2340 572 4992 5121 5125
subst 5000 364 4992 5126 1084
mp 4993 4997 5127
mp 1826 1084 5128
intro 5129
gen 5130
mp 4991 1084 5131
intro 5132
dne 5133
mp 37 1084 5134
intro 5135
gen 5136
mp 590 1084 5137
intro 5138
dne 5139
intro 5140
mp 598 1084 1084
intro 5142
intro 5143
mp 600 1084 5144
intro 5145
dne 5146
mp 598 5141 5147
intro 5148
mp 287 1084 1084
intro 5150
intro 5151
mp 600 1084 5152
intro 5153
dne 5154
mp 287 5149 5155
intro 5156
mp 601 5157 1084
intro 5158
mp 591 1084 1084
intro 5160
intro 5161
mp 593 1084 5162
intro 5163
dne 5164
mp 591 5159 5165
intro 5166
mp 586 1084 1084
intro 5168
intro 5169
mp 593 1084 5170
intro 5171
dne 5172
mp 586 5167 5173
intro 5174
mp 594 5175 1084
intro 5176
intro 5177
gen 5178
gen 5179
gen 5180
gen 5181
mp 607 4989 5182
intro 5183
s 4999
+ 5185 1
= 5186 4999
imp 5187 89
all 5188
imp 5189 89
spec 181 569 1084
+ 5017 1
= 5192 4999
imp 5193 89
all 5194
imp 5195 89
= 5186 5017
imp 5197 89
all 5198
imp 5199 89
* 1382 112
+ 5201 364
s 5202
+ 5203 1
* 1382 17
+ 5205 127
= 5204 5206
imp 5207 89
all 5208
imp 5209 89
+ 5206 1
= 5211 5
imp 5212 89
all 5213
imp 5214 89
= 5204 5
imp 5216 89
all 5217
imp 5218 89
imp 5215 5219
imp 5210 5220
* 1872 127
+ 5222 512
s 5223
+ 5224 1
= 5225 17
imp 5226 89
all 5227
imp 5228 89
= 5225 5
imp 5230 89
all 5231
imp 5232 89
imp 108 5233
imp 5229 5234
all 5235
s 569
spec 125 5237 1084
spec 5236 572 5238
spec 5221 569 5239
+ 4998 563
+ 5241 1
= 5242 5017
imp 5243 89
all 5244
imp 5245 89
= 5186 5241
imp 5247 89
all 5248
imp 5249 89
+ 5201 1382
= 5204 5251
imp 5252 89
all 5253
imp 5254 89
+ 5251 1
= 5256 5
imp 5257 89
all 5258
imp 5259 89
imp 5260 5219
imp 5255 5261
+ 568 561
spec 5236 5263 5238
spec 5262 572 5264
+ 4998 561
+ 5266 1
= 5267 5241
imp 5268 89
all 5269
imp 5270 89
= 5186 5266
imp 5272 89
all 5273
imp 5274 89
+ 5201 563
= 5204 5276
imp 5277 89
all 5278
imp 5279 89
+ 5276 1
= 5281 5
imp 5282 89
all 5283
imp 5284 89
imp 5285 5219
imp 5280 5286
+ 568 283
spec 5236 5288 5238
spec 5287 5263 5289
= 5237 5288
= 5185 1
imp 5292 5219
spec 110 5237 1084
spec 5293 5288 5294
= 1 5266
addS 568 112
law 5297
refl 5288
law 5299
subst 5296 5288 5237 5298 5300
mp 5291 5295 5301
mp 5275 5290 5302
+ 4998 1
= 5304 4998
imp 5305 89
all 5306
imp 5307 89
+ 5201 1
= 5309 5201
imp 5310 89
all 5311
imp 5312 89
+ 5201 5
= 5281 5314
imp 5315 89
all 5316
imp 5317 89
imp 3575 5318
imp 5313 5319
+ 5222 1
= 5321 5222
imp 5322 89
all 5323
imp 5324 89
+ 5222 17
+ 5326 1
+ 5222 5
= 5327 5328
imp 5329 89
all 5330
imp 5331 89
imp 108 5332
imp 5325 5333
all 5334
* 2019 364
+ 5336 1
= 5337 112
imp 5338 89
all 5339
imp 5340 89
+ 5336 17
+ 5342 1
= 5343 135
imp 5344 89
all 5345
imp 5346 89
imp 108 5347
imp 5341 5348
all 5349
all 5350
spec 144 568 1084
spec 5351 568 5352
spec 5335 283 5353
spec 5320 561 5354
spec 92 568 1084
mp 5308 5355 5356
mp 567 5357 1084
mp 5271 5303 5358
mp 5250 5265 5359
+ 3634 1
= 5361 5017
imp 5362 89
all 5363
imp 5364 89
= 5242 3634
imp 5366 89
all 5367
imp 5368 89
= 5256 5205
imp 5370 89
all 5371
imp 5372 89
+ 5205 1
= 5374 5
imp 5375 89
all 5376
imp 5377 89
imp 5378 5260
imp 5373 5379
+ 5222 1872
+ 5381 1
= 5382 17
imp 5383 89
all 5384
imp 5385 89
= 5382 5
imp 5387 89
all 5388
imp 5389 89
imp 108 5390
imp 5386 5391
all 5392
spec 125 5263 1084
spec 5393 571 5394
spec 5380 572 5395
* 563 168
+ 5397 1
= 5398 3634
imp 5399 89
all 5400
imp 5401 89
= 5242 5397
imp 5403 89
all 5404
imp 5405 89
* 1382 283
= 5256 5407
imp 5408 89
all 5409
imp 5410 89
+ 5407 1
= 5412 5
imp 5413 89
all 5414
imp 5415 89
imp 5416 5260
imp 5411 5417
* 561 6
spec 5393 5419 5394
spec 5418 571 5420
= 5263 5419
= 5241 1
imp 5423 5260
spec 110 5263 1084
spec 5424 5419 5425
= 1 5397
mulS 561 5
law 5428
refl 5419
law 5430
subst 5427 5419 5263 5429 5431
mp 5422 5426 5432
mp 5406 5421 5433
= 1934 563
imp 5435 89
all 5436
imp 5437 89
= 1939 1382
imp 5439 89
all 5440
imp 5441 89
= 5412 3789
imp 5443 89
all 5444
imp 5445 89
imp 3546 5446
imp 5442 5447
= 2070 1872
imp 5449 89
all 5450
imp 5451 89
* 1872 17
+ 5453 1
= 5454 3988
imp 5455 89
all 5456
imp 5457 89
imp 108 5458
imp 5452 5459
all 5460
= 2638 112
imp 5462 89
all 5463
imp 5464 89
* 2019 17
+ 5466 1
= 5467 148
imp 5468 89
all 5469
imp 5470 89
imp 108 5471
imp 5465 5472
all 5473
all 5474
spec 157 561 1084
spec 5475 561 5476
spec 5461 6 5477
spec 5448 1 5478
spec 92 561 1084
mp 5438 5479 5480
mp 186 5481 1084
mp 5402 5434 5482
mp 5369 5396 5483
= 572 572
spec 5363 17 1084
mp 5485 5486 5124
intro 5487
mp 5365 5484 5488
mp 5246 5360 5489
mp 5200 5240 5490
= 572 569
= 5017 1
imp 5493 5215
spec 110 572 1084
spec 5494 569 5495
= 1 4999
refl 569
law 5498
subst 5497 569 364 1084 5499
subst 5493 364 569 5500 1084
mp 5492 5496 5501
mp 5196 5491 5502
mp 5190 5191 5503
intro 5504
imp 204 89
spec 559 1 1084
spec 558 5 5507
mp 5506 5508 1084
mp 186 5505 5509
intro 5510
dne 5511
intro 5512
intro 5513
intro 5514
gen 5515
gen 5516
gen 5517
gen 5518
gen 5519
gen 5520
mp 582 5184 5521
intro 5522
imp 1066 89
spec 210 1 1084
spec 209 5 5525
imp 272 264
spec 206 5 1084
spec 5527 1 5528
mp 200 5529 1084
mp 204 5526 5530
imp 738 121
spec 110 5 1084
spec 5532 1 5533
subst 1066 1 5 1084 1590
mp 104 5534 5535
mp 108 1084 5536
intro 5537
mp 5524 5531 5538
intro 5539
gen 5540
gen 5541
mp 560 5523 5542
intro 5543
+ 5 317
= 5545 127
spec 4466 317 1084
* 5 428
+ 17 5548
= 5549 1
= 25 42
spec 15 5 1084
spec 5551 317 5552
subst 5550 318 127 4964 5553
mp 5546 5547 5554
intro 5555
mp 4468 1084 5556
intro 5557
gen 5558
mp 321 4959 5559
intro 5560
dne 5561
intro 5562
gen 5563
gen 5564
gen 5565
gen 5566
mp 557 5544 5567
intro 5568
s 3459
* 5570 1
* 847 17
s 5572
= 5571 5573
imp 5574 89
all 5575
imp 5576 89
imp 756 5577
all 5578
imp 5579 89
all 5580
imp 204 368
imp 229 5582
all 5583
* 6 512
s 5585
* 5586 1
* 1153 17
s 5588
= 5587 5589
imp 5590 89
all 5591
imp 5592 89
imp 423 5593
all 5594
imp 5595 89
all 5596
imp 5597 89
imp 5584 5598
imp 359 5599
spec 442 17 1084
spec 5600 5 5601
mp 493 5602 1084
mp 500 5603 1084
+ 852 112
= 5 5605
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
imp 4838 5610
imp 5611 89
imp 699 3925
imp 683 5613
all 5614
all 5615
imp 5616 89
imp 5612 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
s 4961
* 427 364
+ 5624 17
* 5623 5625
+ 364 5626
= 5627 462
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
imp 460 5632
imp 5633 89
* 1366 112
s 5635
* 1365 519
+ 5637 127
* 5636 5638
+ 519 5639
= 5640 521
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
imp 518 5645
imp 5646 89
imp 528 5647
imp 511 5648
all 5649
all 5650
imp 5651 89
imp 5634 5652
imp 5653 89
s 308
* 302 127
+ 5656 5
* 5655 5657
+ 127 5658
spec 5620 5659 1084
= 25 427
imp 5661 89
all 5662
imp 5663 89
imp 121 4602
spec 175 5 1084
spec 5665 302 5666
= 128 427
imp 5668 89
all 5669
imp 5670 89
= 25 127
imp 5672 89
all 5673
imp 5674 89
imp 3690 121
imp 3369 5676
= 128 17
imp 5678 89
all 5679
imp 5680 89
imp 108 635
imp 5681 5682
all 5683
spec 125 5 1084
spec 5684 112 5685
spec 5677 302 5686
mp 5675 5687 1084
* 51 127
+ 5689 1
= 5690 427
imp 5691 89
all 5692
imp 5693 89
= 128 5689
imp 5695 89
all 5696
imp 5697 89
= 3370 816
imp 5699 89
all 5700
imp 5701 89
+ 816 1
= 5703 5
imp 5704 89
all 5705
imp 5706 89
imp 5707 3690
imp 5702 5708
= 3375 17
imp 5710 89
all 5711
imp 5712 89
imp 108 3379
imp 5713 5714
all 5715
spec 125 112 1084
spec 5716 1010 5717
spec 5709 302 5718
= 112 1010
imp 2588 3690
spec 110 112 1084
spec 5721 1010 5722
= 1 5689
spec 56 112 1084
refl 1010
law 5726
subst 5724 1010 112 5725 5727
mp 5720 5723 5728
mp 5698 5719 5729
= 5703 568
imp 5731 89
all 5732
imp 5733 89
imp 3690 5734
imp 3321 5735
= 216 563
imp 5737 89
all 5738
imp 5739 89
* 51 17
+ 5741 1
= 5742 3634
imp 5743 89
all 5744
imp 5745 89
imp 108 5746
imp 5740 5747
all 5748
= 5742 148
imp 5750 89
all 5751
imp 5752 89
imp 108 5753
imp 493 5754
all 5755
all 5756
spec 157 51 1084
spec 5757 168 5758
spec 5749 112 5759
spec 5736 112 5760
spec 220 17 1084
mp 3317 5761 5762
mp 1419 5763 1421
mp 5694 5730 5764
mp 5671 5688 5765
mp 5664 5667 5766
mp 460 1084 5767
* 1 5657
+ 5769 127
* 5770 303
+ 5771 5
= 5659 5772
spec 5629 5770 1084
s 470
* 5775 5625
+ 364 5776
* 1 5625
+ 5778 364
* 5779 428
+ 5780 17
= 5777 5781
s 4839
* 846 512
+ 5784 5
* 5783 5785
+ 512 5786
* 1 5785
+ 5788 512
* 5789 847
+ 5790 5
= 5787 5791
all 5792
s 4858
* 1365 17
+ 5795 5
* 5794 5796
+ 17 5797
* 1 5796
+ 5799 17
* 5800 1366
+ 5801 5
= 5798 5802
all 5803
all 5804
spec 455 302 1084
spec 5805 127 5806
spec 5793 5 5807
spec 5782 1 5808
mp 5773 5774 5809
intro 5810
mp 5631 5768 5811
intro 5812
mp 5634 1084 5813
= 4901 5639
imp 5815 89
all 5816
imp 5817 89
= 690 4390
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
imp 4388 5823
imp 5824 89
* 4384 1
= 5826 5
imp 5827 89
all 5828
imp 5829 89
+ 690 5
= 5831 4390
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
imp 4388 5836
imp 5837 89
imp 5830 5838
imp 5825 5839
+ 5784 112
* 5573 5841
* 561 690
s 5843
= 169 5844
imp 5845 89
all 5846
imp 5847 89
* 1 5844
+ 5849 17
= 888 5850
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
imp 5848 5855
imp 5856 89
* 5844 1
= 5858 5
imp 5859 89
all 5860
imp 5861 89
+ 888 5
= 5863 5850
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
imp 5848 5868
imp 5869 89
imp 5862 5870
imp 5857 5871
all 5872
= 169 4075
imp 5874 89
all 5875
imp 5876 89
+ 4080 17
= 865 5878
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
imp 5877 5883
imp 5884 89
* 4075 1
= 5886 5
imp 5887 89
all 5888
imp 5889 89
+ 865 5
= 5891 5878
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
imp 5877 5896
imp 5897 89
imp 5890 5898
imp 5885 5899
all 5900
all 5901
= 872 462
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
imp 460 5907
imp 5908 89
+ 872 5
= 5910 462
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
imp 460 5915
imp 5916 89
imp 474 5917
imp 5909 5918
all 5919
all 5920
all 5921
spec 488 512 1084
spec 5922 364 5923
spec 5902 5 5924
spec 5873 1 5925
spec 5840 5842 5926
mp 528 5927 1084
= 4901 5636
imp 5929 89
all 5930
imp 5931 89
* 1399 127
s 5933
= 5826 5934
imp 5935 89
all 5936
imp 5937 89
* 5934 5
= 5826 5939
imp 5940 89
all 5941
imp 5942 89
imp 5938 5943
= 5858 17
imp 5945 89
all 5946
imp 5947 89
= 5858 69
imp 5949 89
all 5950
imp 5951 89
imp 5948 5952
all 5953
spec 249 5570 1084
spec 5954 5573 5955
spec 5944 5841 5956
* 6 519
s 5958
* 5959 1
= 5960 5934
imp 5961 89
all 5962
imp 5963 89
imp 2939 5964
spec 5965 5 1084
mp 511 5966 1084
mp 5932 5957 5967
mp 5818 5928 5968
intro 5969
intro 5970
gen 5971
gen 5972
mp 5651 5814 5973
intro 5974
mp 5654 5660 5975
intro 5976
mp 5622 1084 5977
intro 5978
gen 5979
mp 5581 5604 5980
intro 5981
dne 5982
intro 5983
intro 5984
intro 5985
gen 5986
gen 5987
gen 5988
gen 5989
mp 552 5569 5990
intro 5991
mp 460 1084 1084
intro 5993
intro 5994
mp 468 1084 5995
intro 5996
dne 5997
mp 460 1084 5998
mp 466 1084 1084
intro 6000
intro 6001
mp 468 1084 6002
intro 6003
dne 6004
+ 512 17
= 6006 5605
imp 6007 89
all 6008
imp 6009 89
= 4839 17
imp 6011 89
all 6012
+ 519 112
+ 1371 127
= 6014 6015
imp 6016 89
all 6017
imp 6018 89
* 8 847
+ 6020 112
= 6006 6021
spec 6017 8 1084
* 18 1366
+ 6024 127
= 3979 6025
* 5 847
+ 6027 112
= 1 519
refl 512
law 6030
subst 6029 512 6028 1084 6031
* 17 1366
+ 6033 127
+ 6034 1
= 6035 6025
* 1366 5
= 1 6037
refl 4839
law 6039
subst 6038 4839 17 1084 6040
refl 17
law 6042
subst 769 17 4839 6041 6043
+ 6034 6037
= 6045 1
* 127 364
* 1 6047
* 5 6047
* 5 364
+ 6050 112
+ 6049 6051
+ 5 6052
+ 3576 6053
+ 6048 6054
+ 1 6055
= 1 6025
= 6025 1
+ 6049 6050
+ 5 6059
+ 3576 6060
+ 6048 6061
+ 1 6062
+ 6063 112
* 364 512
* 5 6065
* 5 512
* 17 6065
* 17 512
+ 6068 6069
+ 17 6070
+ 6067 6071
+ 6066 6072
+ 5 6073
+ 6074 127
= 6075 1
+ 6062 112
+ 1 6077
+ 6073 127
+ 5 6079
= 6080 8
= 6079 1
+ 6061 112
+ 6048 6083
+ 6072 127
+ 6066 6085
+ 6066 1
= 6086 6087
= 6085 1
+ 6060 112
+ 3576 6090
+ 6071 127
+ 6067 6092
+ 6067 1
= 6093 6094
= 6092 1
+ 6059 112
+ 5 6097
+ 6070 127
+ 17 6099
= 6100 25
+ 6070 1
+ 6069 1
+ 6068 6103
= 6102 6104
* 512 519
* 112 6106
+ 6107 5
+ 6108 1
+ 6107 8
= 6109 6110
all 6111
spec 23 6049 1084
spec 6112 6050 6113
spec 6105 112 6114
refl 6098
law 6116
subst 6101 6097 6052 6115 6117
+ 6071 1
+ 17 6102
= 6119 6120
+ 112 8
= 159 6122
all 6123
spec 23 5 1084
spec 6124 6059 6125
spec 6121 112 6126
subst 6096 6098 6053 6118 6127
refl 6091
law 6129
subst 6095 6090 6053 6128 6130
+ 6072 1
+ 6067 6119
= 6132 6133
* 17 519
+ 6135 5
+ 6136 1
+ 6135 8
= 6137 6138
all 6139
spec 23 3576 1084
spec 6140 6060 6141
spec 6134 112 6142
subst 6089 6091 6054 6131 6143
refl 6084
law 6145
subst 6088 6083 6054 6144 6146
+ 6073 1
+ 6066 6132
= 6148 6149
* 17 6106
+ 6151 5
+ 6152 1
+ 6151 8
= 6153 6154
all 6155
spec 23 6048 1084
spec 6156 6061 6157
spec 6150 112 6158
subst 6082 6084 6055 6147 6159
refl 6078
law 6161
subst 6081 6077 6055 6160 6162
+ 6074 1
+ 5 6148
= 6164 6165
spec 23 1 1084
spec 22 6062 6167
spec 6166 112 6168
subst 6076 6078 6056 6163 6169
= 6025 3500
= 6024 1
+ 6047 364
+ 51 6173
* 13 6174
+ 5 17
+ 6065 512
+ 51 6177
* 6176 6178
= 6179 1
+ 6048 3576
+ 1 6181
+ 6182 6060
+ 6066 6067
+ 5 6184
+ 6185 6071
= 6186 1
+ 6181 6060
+ 1 6188
+ 6184 6071
+ 5 6190
= 6191 8
+ 6184 1
+ 6066 6094
= 6193 6194
spec 6156 3576 6157
spec 6195 6060 6196
refl 6189
law 6198
subst 6192 6188 6062 6197 6199
+ 6185 1
+ 5 6193
= 6201 6202
spec 22 6181 6167
spec 6203 6060 6204
subst 6187 6189 6063 6200 6205
* 1 6174
* 5 6174
+ 6207 6208
* 5 6178
* 17 6178
+ 6210 6211
= 6212 1
+ 6182 6208
+ 6185 6211
= 6215 6201
= 6211 1
* 5 51
* 5 6173
+ 6218 6219
* 17 51
* 17 6177
+ 6221 6222
= 6223 1
+ 5 6219
+ 17 6222
= 6226 25
+ 6065 1
* 17 6228
+ 6068 70
= 6229 6230
* 112 8
+ 148 238
= 6232 6233
all 6234
spec 74 5 1084
spec 6235 6047 6236
spec 6231 364 6237
refl 6225
law 6239
subst 6227 6219 6059 6238 6240
+ 1 6222
= 6223 6242
spec 53 5 1084
refl 6220
law 6245
subst 6243 6218 5 6244 6246
subst 6224 6225 6060 6241 6247
* 17 216
+ 6221 70
= 6249 6250
spec 6235 51 6236
spec 6251 6173 6252
subst 6217 6220 6060 6248 6253
refl 6214
law 6255
subst 6216 6208 6060 6254 6256
+ 1 6211
= 6212 6258
= 6210 1
* 1 6173
+ 52 6261
* 5 6177
+ 6218 6263
= 6264 1
+ 1 6261
+ 5 6263
= 6267 8
* 5 6228
+ 6066 59
= 6269 6270
spec 74 1 1084
spec 73 6047 6272
spec 6271 364 6273
refl 6266
law 6275
subst 6268 6261 6181 6274 6276
+ 1 6263
= 6264 6278
spec 53 1 1084
refl 6262
law 6281
subst 6279 52 1 6280 6282
subst 6265 6266 6182 6277 6283
* 5 216
+ 6218 59
= 6285 6286
spec 73 51 6272
spec 6287 6173 6288
subst 6260 6262 6182 6284 6289
refl 6209
law 6291
subst 6259 6207 6182 6290 6292
subst 6213 6214 6183 6257 6293
* 6176 1
+ 59 70
= 6295 6296
spec 80 1 1084
spec 79 5 6298
spec 6297 6174 6299
subst 6180 6209 6183 6294 6300
subst 6180 6183 6063 6206 6301
* 13 847
* 6176 1366
= 6304 6295
= 1366 1
+ 6173 51
+ 6177 51
= 6308 1
+ 51 364
+ 6047 6310
+ 6065 216
+ 51 6228
= 6312 6313
+ 6106 8
+ 6106 1
+ 5 6316
= 6315 6317
all 6318
spec 34 6047 1084
spec 6319 51 6320
spec 6314 364 6321
+ 364 51
+ 6047 6323
+ 512 51
+ 6065 6325
= 6326 6228
+ 1 512
= 3375 6328
spec 15 364 1084
spec 6329 51 6330
refl 6324
law 6332
subst 6327 6323 6310 6331 6333
+ 6177 1
+ 6065 3375
= 6335 6336
+ 6106 5
+ 6338 1
= 6339 6315
all 6340
spec 23 6047 1084
spec 6341 364 6342
spec 6337 51 6343
subst 6309 6324 6311 6334 6344
subst 6309 6311 6174 6322 6345
s 6173
= 1 6308
+ 6173 0
s 6349
+ 6177 0
s 6351
= 6352 193
add0 6173
law 6354
refl 6350
law 6356
subst 6353 6349 6173 6355 6357
addS 6173 0
law 6359
subst 6309 6350 6347 6358 6360
refl 6307
law 6362
subst 6348 6307 6347 6361 6363
= 1366 193
= 1365 1
+ 51 127
* 6367 364
* 6310 512
= 6369 1
+ 364 6047
spec 6329 6047 6330
+ 816 6047
* 51 512
+ 6374 6065
+ 1 6065
= 6375 6376
spec 56 364 1084
refl 6373
law 6379
subst 6377 816 364 6378 6380
* 6310 1
+ 55 2955
= 6382 6383
+ 51 5
* 6385 1
+ 55 59
= 6386 6387
all 6388
spec 80 51 1084
spec 6389 127 6390
spec 6384 364 6391
subst 6370 6373 6371 6381 6392
subst 6370 6371 6173 6372 6393
* 1 512
= 1365 6395
= 563 1
+ 127 51
= 3370 3503
spec 15 127 1084
spec 6399 51 6400
= 1 6323
= 6323 1
+ 127 0
s 6404
+ 364 0
s 6406
= 6407 193
add0 127
law 6409
refl 6405
law 6411
subst 6408 6404 127 6410 6412
addS 127 0
law 6414
subst 6403 6405 561 6413 6415
refl 6398
law 6417
subst 6402 6398 561 6416 6418
subst 6397 6398 6367 6401 6419
refl 846
law 6421
subst 6396 561 6367 6420 6422
subst 6366 6368 6173 6394 6423
refl 847
law 6425
subst 6365 846 6173 6424 6426
subst 6306 6347 6307 6364 6427
subst 6306 6307 6174 6346 6428
refl 6303
law 6430
subst 6305 847 6174 6429 6431
= 6024 1371
spec 5551 1 5552
refl 6020
law 6435
subst 6433 8 13 6434 6436
subst 6172 6303 6175 6432 6437
subst 6172 6175 6063 6302 6438
refl 6021
law 6440
subst 6171 6020 6063 6439 6441
subst 6058 6064 6056 6170 6442
subst 6057 6021 6056 6443 6441
+ 6053 6182
+ 6069 127
+ 6068 6446
+ 17 6447
+ 6448 6185
= 6449 1
+ 3576 6052
+ 6048 6451
+ 1 6452
+ 5 6453
+ 6067 6447
+ 6066 6455
+ 5 6456
+ 17 6457
= 6458 1
+ 5 6452
+ 1 6460
+ 17 6456
+ 5 6462
= 6463 8
= 6462 1
+ 5 6451
+ 6048 6466
+ 17 6455
+ 6066 6468
= 6469 6087
+ 17 6094
+ 6067 25
= 6471 6472
+ 5 113
= 6122 6474
all 6475
spec 34 5 1084
spec 6476 3576 6477
spec 6473 6052 6478
refl 6467
law 6480
subst 6470 6466 6054 6479 6481
+ 17 6087
+ 6066 25
= 6483 6484
spec 6476 6048 6477
spec 6485 6451 6486
subst 6465 6467 6055 6482 6487
refl 6461
law 6489
subst 6464 6460 6055 6488 6490
spec 6476 1 6477
spec 32 6452 6492
subst 6459 6461 6056 6491 6493
+ 6052 6182
+ 5 6495
+ 6447 6185
+ 17 6497
= 6498 25
= 6497 1
+ 3576 6051
+ 6048 6501
+ 1 6502
+ 6049 6503
+ 6067 6446
+ 6066 6505
+ 5 6506
+ 6068 6507
= 6508 1
+ 6049 6502
+ 1 6510
+ 6068 6506
+ 5 6512
= 6513 8
= 6512 1
+ 6049 6501
+ 6048 6516
+ 6068 6505
+ 6066 6518
= 6519 6087
+ 6068 6094
+ 6068 1
+ 6067 6522
= 6521 6523
+ 6107 1
+ 5 6525
= 6110 6526
all 6527
spec 34 6049 1084
spec 6528 3576 6529
spec 6524 6051 6530
refl 6517
law 6532
subst 6520 6516 6451 6531 6533
+ 6068 6087
+ 6066 6522
= 6535 6536
spec 6528 6048 6529
spec 6537 6501 6538
subst 6515 6517 6452 6534 6539
refl 6511
law 6541
subst 6514 6510 6452 6540 6542
+ 6068 8
+ 5 6522
= 6544 6545
spec 6528 1 6529
spec 6546 6502 6547
subst 6509 6511 6453 6543 6548
+ 6051 6182
+ 6049 6550
+ 6446 6185
+ 6068 6552
= 6553 6522
= 6552 1
+ 3576 112
+ 6048 6556
+ 1 6557
+ 6050 6558
+ 6067 127
+ 6066 6560
+ 5 6561
+ 6069 6562
= 6563 1
+ 6050 6557
+ 1 6565
+ 6069 6561
+ 5 6567
= 6568 8
= 6567 1
+ 6050 6556
+ 6048 6571
+ 6069 6560
+ 6066 6573
= 6574 6087
+ 6069 6094
+ 6067 6103
= 6576 6577
* 112 519
+ 6579 8
+ 6579 1
+ 5 6581
= 6580 6582
all 6583
spec 34 6050 1084
spec 6584 3576 6585
spec 6578 112 6586
refl 6572
law 6588
subst 6575 6571 6501 6587 6589
+ 6069 6087
+ 6066 6103
= 6591 6592
spec 6584 6048 6585
spec 6593 6556 6594
subst 6570 6572 6502 6590 6595
refl 6566
law 6597
subst 6569 6565 6502 6596 6598
+ 6069 8
+ 5 6103
= 6600 6601
spec 6584 1 6585
spec 6602 6557 6603
subst 6564 6566 6503 6599 6604
+ 112 6182
+ 6050 6606
+ 127 6185
+ 6069 6608
= 6609 6103
= 6608 1
+ 112 6181
+ 1 6612
+ 127 6184
+ 5 6614
= 6615 8
= 6614 1
+ 112 3576
+ 6048 6618
+ 127 6067
+ 6066 6620
= 6621 6087
= 128 3500
spec 15 112 1084
spec 6623 3576 6624
refl 6619
law 6626
subst 6622 6618 6556 6625 6627
+ 127 6087
+ 6066 128
= 6629 6630
+ 364 8
+ 5 3370
= 6632 6633
all 6634
spec 34 112 1084
spec 6635 6048 6636
spec 6631 3576 6637
subst 6617 6619 6557 6628 6638
refl 6613
law 6640
subst 6616 6612 6557 6639 6641
+ 127 8
+ 5 128
= 6643 6644
spec 6635 1 6636
spec 6645 6181 6646
subst 6611 6613 6558 6642 6647
refl 6607
law 6649
subst 6610 6606 6558 6648 6650
+ 6446 1
+ 6069 128
= 6652 6653
+ 6579 5
+ 6655 1
= 6656 6580
all 6657
spec 23 6050 1084
spec 6658 112 6659
spec 6654 6182 6660
subst 6555 6607 6559 6651 6661
subst 6555 6559 6503 6605 6662
refl 6551
law 6664
subst 6554 6550 6503 6663 6665
+ 6447 1
+ 6068 6652
= 6667 6668
spec 6112 6051 6113
spec 6669 6182 6670
subst 6500 6551 6504 6666 6671
subst 6500 6504 6453 6549 6672
refl 6496
law 6674
subst 6499 6495 6453 6673 6675
+ 6448 1
+ 17 6667
= 6677 6678
spec 6124 6052 6125
spec 6679 6182 6680
subst 6450 6496 6454 6676 6681
subst 6450 6454 6056 6494 6682
+ 6053 4839
+ 6448 6037
= 6685 6677
= 6037 1
* 6174 1
* 6178 5
= 6689 1
* 6173 1
+ 55 6691
* 6177 5
+ 1042 6693
= 6694 1
+ 1 6691
+ 5 6693
= 6697 8
= 6693 1
* 6047 1
+ 6700 2955
* 6065 5
+ 6702 3147
= 6703 1
+ 6048 2955
+ 6066 3147
= 6706 6087
* 512 1
= 6708 6395
spec 66 364 1084
spec 6709 1 6710
refl 6705
law 6712
subst 6707 2955 3576 6711 6713
+ 1 3147
= 6703 6715
= 6702 1
* 127 3576
* 364 6067
= 6719 1
* 1 127
* 6721 364
* 6050 1
* 5 2955
= 6723 6724
spec 86 1 1084
spec 85 127 6726
spec 6725 364 6727
* 2914 364
* 3122 512
= 6730 6395
= 2955 3576
spec 66 127 1084
spec 6732 1 6733
refl 6729
law 6735
subst 6731 2914 6721 6734 6736
= 1 6730
* 3122 1
* 364 59
= 6739 6740
* 3147 1
* 512 59
= 6742 6743
all 6744
spec 86 127 1084
spec 6745 1 6746
spec 6741 364 6747
subst 6738 6729 6718 6748 6736
subst 6720 6729 6722 6737 6749
subst 6720 6722 6048 6728 6750
* 127 2955
* 364 3147
= 6753 2955
refl 6752
law 6755
subst 6754 2955 3576 6711 6756
* 6065 1
* 364 6708
= 6758 6759
spec 6745 364 6746
spec 6760 1 6761
subst 6717 6752 6718 6757 6762
subst 6717 6718 6048 6751 6763
refl 6701
law 6765
subst 6716 6700 6048 6764 6766
subst 6704 6705 6181 6714 6767
* 6177 1
+ 6758 6708
= 6769 6770
* 6338 1
* 6106 1
+ 6773 59
= 6772 6774
all 6775
spec 80 6047 1084
spec 6776 364 6777
spec 6771 1 6778
subst 6699 6701 6181 6768 6779
refl 6696
law 6781
subst 6698 6691 6181 6780 6782
+ 1 6693
= 6694 6784
refl 6692
law 6786
subst 6785 55 1 1285 6787
subst 6695 6696 6182 6783 6788
* 6178 1
+ 55 6769
= 6790 6791
spec 6389 6173 6390
spec 6792 1 6793
subst 6690 6692 6182 6789 6794
= 6037 64
subst 6796 847 6174 6429 6040
subst 6687 6688 6182 6795 6797
refl 6684
law 6799
subst 6686 4839 6182 6798 6800
+ 1 6037
= 6045 6802
= 6034 1
= 6034 3500
= 6033 1
= 6033 70
refl 6027
law 6808
subst 6807 847 6174 6429 6809
subst 6806 6208 6060 6254 6810
refl 6028
law 6812
subst 6805 6027 6060 6811 6813
subst 6804 6090 6053 6128 6814
+ 6028 4839
refl 6816
law 6817
subst 6803 6028 6053 6815 6818
subst 6046 6684 6445 6801 6819
subst 6046 6445 6056 6683 6820
subst 6046 6056 6021 6444 6821
subst 6036 4839 17 6044 6822
subst 6026 6028 512 6032 6823
mp 6022 6023 6824
intro 6825
mp 6019 1084 6826
intro 6827
gen 6828
mp 6013 1084 6829
intro 6830
dne 6831
mp 6010 1084 6832
intro 6833
gen 6834
mp 465 6005 6835
intro 6836
dne 6837
mp 479 5999 6838
intro 6839
intro 6840
intro 6841
gen 6842
gen 6843
gen 6844
gen 6845
gen 6846
mp 489 5992 6847
intro 6848
* 666 722
+ 112 6850
= 6851 1
* 5 112
* 1 6853
* 17 112
* 1 6855
* 112 112
* 17 6857
* 1 6858
+ 17 6855
+ 5 6860
+ 6859 6861
+ 6856 6862
+ 6854 6863
+ 64 6864
* 5 722
+ 6866 112
* 6867 561
+ 6868 17
= 1 6869
= 6869 1
+ 6859 6860
+ 6856 6872
+ 6854 6873
+ 64 6874
+ 6875 5
* 5 17
* 17 127
* 5 6878
* 112 127
* 5 6880
* 127 127
* 112 6882
* 5 6883
+ 112 6880
+ 6884 6885
+ 6881 6886
+ 6879 6887
+ 6877 6888
+ 6889 17
= 6890 1
+ 6874 5
+ 64 6892
+ 6888 17
+ 6877 6894
+ 6877 1
= 6895 6896
= 6894 1
+ 6873 5
+ 6854 6899
+ 6887 17
+ 6879 6901
+ 6879 1
= 6902 6903
= 6901 1
+ 6872 5
+ 6856 6906
+ 6886 17
+ 6881 6908
+ 6881 1
= 6909 6910
= 6908 1
+ 6860 5
+ 6859 6913
+ 6885 17
+ 6884 6915
+ 6884 1
= 6916 6917
= 6915 1
+ 5 6855
+ 17 6920
+ 112 25
+ 17 113
= 6922 6923
all 6645
spec 34 17 1084
spec 6925 5 6926
spec 6924 6855 6927
+ 6855 5
+ 17 6929
+ 6880 17
+ 112 6931
= 6932 113
+ 6880 1
+ 1 6880
= 6934 6935
spec 15 6855 1084
spec 6936 5 6937
refl 6930
law 6939
subst 6933 6929 6920 6938 6940
+ 6885 1
+ 112 6934
= 6942 6943
+ 3776 1
= 6945 6643
all 6946
spec 23 17 1084
spec 6947 6855 6948
spec 6944 5 6949
subst 6919 6930 6921 6941 6950
subst 6919 6921 6861 6928 6951
refl 6914
law 6953
subst 6918 6913 6861 6952 6954
+ 6886 1
+ 6884 6942
= 6956 6957
* 364 364
* 127 6959
* 17 6960
+ 6961 5
+ 6962 1
+ 6961 8
= 6963 6964
all 6965
spec 23 6859 1084
spec 6966 6860 6967
spec 6958 5 6968
subst 6912 6914 6862 6955 6969
refl 6907
law 6971
subst 6911 6906 6862 6970 6972
+ 6887 1
+ 6881 6956
= 6974 6975
* 17 6047
+ 6977 5
+ 6978 1
+ 6977 8
= 6979 6980
all 6981
spec 23 6856 1084
spec 6982 6872 6983
spec 6976 5 6984
subst 6905 6907 6863 6973 6985
refl 6900
law 6987
subst 6904 6899 6863 6986 6988
+ 6888 1
+ 6879 6974
= 6990 6991
* 112 364
* 17 6993
+ 6994 5
+ 6995 1
+ 6994 8
= 6996 6997
all 6998
spec 23 6854 1084
spec 6999 6873 7000
spec 6992 5 7001
subst 6898 6900 6864 6989 7002
refl 6893
law 7004
subst 6897 6892 6864 7003 7005
+ 6889 1
+ 6877 6990
= 7007 7008
+ 6929 1
+ 6855 8
= 7010 7011
all 7012
spec 23 64 1084
spec 7013 6874 7014
spec 7009 5 7015
subst 6891 6893 6865 7006 7016
= 6869 42
= 6868 1
+ 6856 17
+ 64 7020
+ 51 112
* 7021 7022
+ 6881 112
+ 6877 7024
* 7025 6367
= 7026 1
+ 64 6854
+ 7028 6873
+ 6877 6879
+ 7030 1
+ 6877 6903
= 7031 7032
spec 7013 6854 7014
spec 7033 6873 7034
* 64 7022
* 7020 7022
+ 7036 7037
* 6877 6367
* 7024 6367
+ 7039 7040
= 7041 1
+ 7028 7037
+ 7030 7040
= 7044 7031
= 7040 1
+ 6856 6859
+ 7047 6860
+ 6881 6884
+ 7049 1
+ 6881 6917
= 7050 7051
spec 6982 6859 6983
spec 7052 6860 7053
* 6856 7022
* 17 7022
+ 7055 7056
* 6881 6367
* 112 6367
+ 7058 7059
= 7060 1
+ 7047 7056
+ 7049 7059
= 7063 7050
= 7059 1
+ 6221 6855
* 112 51
+ 7067 6880
= 7068 6935
spec 53 17 1084
refl 7066
law 7071
subst 7069 6221 17 7070 7072
* 112 216
+ 7067 238
= 7074 7075
* 127 8
+ 731 2914
= 7077 7078
all 7079
spec 74 17 1084
spec 7080 51 7081
spec 7076 112 7082
subst 7065 7066 6860 7073 7083
refl 7062
law 7085
subst 7064 7056 6860 7084 7086
+ 1 7059
= 7060 7088
= 7058 1
* 6856 51
* 6856 112
+ 7091 7092
* 6881 51
* 6881 127
+ 7094 7095
= 7096 1
+ 6856 7092
+ 6881 7095
= 7099 6910
= 7095 1
* 6855 112
* 1 7102
* 6880 127
* 5 7104
= 7105 59
* 6880 1
* 112 2914
= 7107 7108
* 731 1
* 127 59
= 7110 7111
all 7112
spec 86 17 1084
spec 7113 112 7114
spec 7109 112 7115
refl 7103
law 7117
subst 7106 7102 6858 7116 7118
* 6881 1
* 5 7107
= 7120 7121
spec 85 6855 6726
spec 7122 112 7123
subst 7101 7103 6859 7119 7124
refl 7098
law 7126
subst 7100 7092 6859 7125 7127
+ 1 7095
= 7096 7129
spec 53 6856 1084
refl 7093
law 7132
subst 7130 7091 6856 7131 7133
subst 7097 7098 7047 7128 7134
* 6881 216
+ 7094 7120
= 7136 7137
* 6977 8
* 6977 5
* 6977 1
+ 7140 7141
= 7139 7142
all 7143
spec 74 6856 1084
spec 7144 51 7145
spec 7138 112 7146
subst 7090 7093 7047 7135 7147
refl 7057
law 7149
subst 7089 7055 7047 7148 7150
subst 7061 7062 7048 7087 7151
* 7024 1
+ 7120 238
= 7153 7154
* 6978 1
+ 7141 59
= 7156 7157
all 7158
spec 80 6856 1084
spec 7159 17 7160
spec 7155 7022 7161
subst 7046 7057 7048 7152 7162
subst 7046 7048 6873 7054 7163
refl 7043
law 7165
subst 7045 7037 6873 7164 7166
+ 1 7040
= 7041 7168
= 7039 1
* 64 51
* 64 112
+ 7171 7172
* 6877 51
* 6877 127
+ 7174 7175
= 7176 1
+ 64 7172
+ 6877 7175
= 7179 6896
* 6877 1
* 5 70
= 7181 7182
spec 85 5 6726
spec 7183 112 7184
refl 7178
law 7186
subst 7180 7172 6854 7185 7187
+ 1 7175
= 7176 7189
spec 53 64 1084
refl 7173
law 7192
subst 7190 7171 64 7191 7193
subst 7177 7178 7028 7188 7194
* 6877 216
+ 7174 7181
= 7196 7197
* 6855 8
* 6855 5
* 6855 1
+ 7200 7201
= 7199 7202
all 7203
spec 74 64 1084
spec 7204 51 7205
spec 7198 112 7206
subst 7170 7173 7028 7195 7207
refl 7038
law 7209
subst 7169 7036 7028 7208 7210
subst 7042 7043 7029 7167 7211
* 7025 1
+ 7181 7153
= 7213 7214
* 6929 1
+ 7201 59
= 7216 7217
all 7218
spec 80 64 1084
spec 7219 7020 7220
spec 7215 7022 7221
subst 7027 7038 7029 7212 7222
subst 7027 7029 6875 7035 7223
* 7021 283
* 7025 561
= 7226 7213
= 561 1
+ 112 51
spec 6623 51 6624
= 1 6398
= 6398 1
+ 112 0
s 7233
= 6405 193
add0 112
law 7236
refl 7234
law 7238
subst 7235 7233 112 7237 7239
addS 112 0
law 7241
subst 7232 7234 283 7240 7242
refl 7229
law 7244
subst 7231 7229 283 7243 7245
subst 7228 7229 7022 7230 7246
refl 7225
law 7248
subst 7227 283 7022 7247 7249
* 1 561
= 6868 7251
= 6867 1
+ 64 6856
+ 7254 17
+ 6877 6881
+ 7256 1
+ 6877 6910
= 7257 7258
spec 7013 6856 7014
spec 7259 17 7260
= 6867 3979
= 6866 1
* 1 6920
* 5 25
+ 6877 59
= 7265 7266
spec 73 5 6272
spec 7267 6855 7268
= 6866 59
= 722 1
= 722 42
= 2914 6721
spec 66 112 1084
spec 7273 17 7274
refl 445
law 7276
subst 7272 348 6855 7275 7277
subst 7271 6929 6920 6938 7278
refl 448
law 7280
subst 7270 445 6920 7279 7281
subst 7263 7264 7254 7269 7282
refl 449
law 7284
subst 7262 448 7254 7283 7285
subst 7253 7255 7021 7261 7286
refl 450
law 7288
subst 7252 449 7021 7287 7289
subst 7019 7225 7023 7250 7290
subst 7019 7023 6875 7224 7291
refl 451
law 7293
subst 7018 450 6875 7292 7294
subst 6871 6876 6865 7017 7295
subst 6870 451 6865 7296 7294
+ 6859 6920
+ 6856 7298
+ 6854 7299
+ 64 7300
+ 17 7301
+ 17 6880
+ 6884 7303
+ 6881 7304
+ 6879 7305
+ 6877 7306
+ 112 7307
= 7308 1
+ 17 7300
+ 64 7310
+ 112 7306
+ 6877 7312
= 7313 6896
= 7312 1
+ 17 7299
+ 6854 7316
+ 112 7305
+ 6879 7318
= 7319 6903
= 7318 1
+ 17 7298
+ 6856 7322
+ 112 7304
+ 6881 7324
= 7325 6910
= 7324 1
+ 6859 6921
+ 112 7303
+ 6884 7329
= 7330 6917
refl 7328
law 7332
subst 7331 6921 6861 6928 7333
+ 112 6917
+ 6884 113
= 7335 7336
spec 6925 6859 6926
spec 7337 6920 7338
subst 7327 7328 6862 7334 7339
refl 7323
law 7341
subst 7326 7322 6862 7340 7342
+ 112 6910
+ 6881 113
= 7344 7345
spec 6925 6856 6926
spec 7346 7298 7347
subst 7321 7323 6863 7343 7348
refl 7317
law 7350
subst 7320 7316 6863 7349 7351
+ 112 6903
+ 6879 113
= 7353 7354
spec 6925 6854 6926
spec 7355 7299 7356
subst 7315 7317 6864 7352 7357
refl 7311
law 7359
subst 7314 7310 6864 7358 7360
+ 112 6896
+ 6877 113
= 7362 7363
spec 6925 64 6926
spec 7364 7300 7365
subst 7309 7311 6865 7361 7366
= 6851 113
= 6850 1
+ 1 3547
+ 51 7370
* 7371 6920
* 5 127
+ 5 7373
+ 51 7374
* 7375 7303
= 7376 1
+ 6854 7047
+ 64 7378
+ 6920 7379
+ 6879 7049
+ 6877 7381
+ 7303 7382
= 7383 1
+ 6859 6855
+ 6856 7385
+ 6854 7386
+ 64 7387
+ 5 7388
+ 6884 6880
+ 6881 7390
+ 6879 7391
+ 6877 7392
+ 17 7393
= 7394 1
+ 5 7387
+ 64 7396
+ 17 7392
+ 6877 7398
= 7399 6896
= 7398 1
+ 5 7386
+ 6854 7402
+ 17 7391
+ 6879 7404
= 7405 6903
= 7404 1
+ 5 7385
+ 6856 7408
+ 17 7390
+ 6881 7410
= 7411 6910
+ 17 6917
+ 6884 25
= 7413 7414
spec 6476 6859 6477
spec 7415 6855 7416
refl 7409
law 7418
subst 7412 7408 7298 7417 7419
+ 17 6910
+ 6881 25
= 7421 7422
spec 6476 6856 6477
spec 7423 7385 7424
subst 7407 7409 7299 7420 7425
refl 7403
law 7427
subst 7406 7402 7299 7426 7428
+ 17 6903
+ 6879 25
= 7430 7431
spec 6476 6854 6477
spec 7432 7386 7433
subst 7401 7403 7300 7429 7434
refl 7397
law 7436
subst 7400 7396 7300 7435 7437
+ 17 6896
+ 6877 25
= 7439 7440
spec 6476 64 6477
spec 7441 7387 7442
subst 7395 7397 7301 7438 7443
+ 6855 7379
+ 5 7445
+ 6880 7382
+ 17 7447
= 7448 25
= 7447 1
+ 6855 7378
+ 64 7451
+ 6880 7381
+ 6877 7453
= 7454 6896
= 7453 1
+ 6855 7047
+ 6854 7457
+ 6880 7049
+ 6879 7459
= 7460 6903
= 7459 1
+ 6855 6859
+ 6856 7463
+ 6880 6884
+ 6881 7465
= 7466 6910
spec 6936 6859 6937
refl 7464
law 7469
subst 7467 7463 7385 7468 7470
+ 6880 6910
+ 6881 6934
= 7472 7473
+ 6047 8
+ 6047 1
+ 5 7476
= 7475 7477
all 7478
spec 34 6855 1084
spec 7479 6856 7480
spec 7474 6859 7481
subst 7462 7464 7386 7471 7482
refl 7458
law 7484
subst 7461 7457 7386 7483 7485
+ 6880 6903
+ 6879 6934
= 7487 7488
spec 7479 6854 7480
spec 7489 7047 7490
subst 7456 7458 7387 7486 7491
refl 7452
law 7493
subst 7455 7451 7387 7492 7494
+ 6880 6896
+ 6877 6934
= 7496 7497
spec 7479 64 7480
spec 7498 7378 7499
subst 7450 7452 7388 7495 7500
refl 7446
law 7502
subst 7449 7445 7388 7501 7503
+ 7303 1
+ 17 6934
= 7505 7506
spec 6124 6855 6125
spec 7507 7379 7508
subst 7384 7446 7389 7504 7509
subst 7384 7389 7301 7444 7510
* 51 6920
* 7370 6920
+ 7512 7513
* 51 7303
* 7374 7303
+ 7515 7516
= 7517 1
+ 6920 7513
+ 7303 7516
= 7520 7505
= 7516 1
+ 6854 6859
+ 7254 7523
+ 6879 6884
+ 7256 7525
= 7526 1
+ 6856 7523
+ 64 7528
+ 6881 7525
+ 6877 7530
= 7531 6896
+ 6881 6903
+ 6879 6910
= 7533 7534
+ 6977 1
+ 5 7536
= 6980 7537
all 7538
spec 34 6856 1084
spec 7539 6854 7540
spec 7535 6859 7541
refl 7529
law 7543
subst 7532 7528 7378 7542 7544
spec 7259 7523 7260
subst 7527 7529 7379 7545 7546
* 3547 6920
+ 7264 7548
* 5 7303
* 7373 7303
+ 7550 7551
= 7552 1
+ 7254 7548
+ 7256 7551
= 7555 7257
= 7551 1
* 3547 5
* 3547 6855
+ 7558 7559
* 7373 17
* 7373 6880
+ 7561 7562
= 7563 1
+ 6854 7559
+ 6879 7562
= 7566 6903
= 7562 1
* 112 6855
* 1 7569
* 127 6880
* 5 7571
= 7572 59
= 7571 1
* 348 112
* 721 127
= 7576 6721
refl 7575
law 7578
subst 7577 348 6855 7275 7579
= 1 7576
* 721 1
* 127 238
= 7582 7583
all 6741
spec 86 112 1084
spec 7585 17 7586
spec 7584 112 7587
subst 7581 7575 7569 7588 7579
subst 7574 7575 7102 7580 7589
subst 7574 7102 6858 7116 7590
refl 7570
law 7592
subst 7573 7569 6858 7591 7593
* 7373 1
* 5 2914
= 7595 7596
spec 85 112 6726
spec 7597 6855 7598
subst 7568 7570 6859 7594 7599
refl 7565
law 7601
subst 7567 7559 6859 7600 7602
+ 1 7562
= 7563 7604
= 7561 1
* 1 148
* 5 146
= 7608 59
spec 7273 5 7274
refl 7607
law 7611
subst 7609 148 6853 7610 7612
spec 7597 5 7598
subst 7606 7607 6854 7613 7614
refl 7560
law 7616
subst 7605 7558 6854 7615 7617
subst 7564 7565 7523 7603 7618
* 7373 25
+ 7561 7595
= 7620 7621
* 17 364
* 7623 8
* 7623 5
* 7623 1
+ 7625 7626
= 7624 7627
all 7628
spec 74 3547 1084
spec 7629 5 7630
spec 7622 6855 7631
subst 7557 7560 7523 7619 7632
refl 7554
law 7634
subst 7556 7548 7523 7633 7635
+ 1 7551
= 7552 7637
refl 7549
law 7639
subst 7638 7264 7254 7269 7640
subst 7553 7554 7524 7636 7641
* 7374 1
+ 59 7595
= 7643 7644
spec 79 3547 6298
spec 7645 6920 7646
subst 7522 7549 7524 7642 7647
subst 7522 7524 7379 7547 7648
refl 7519
law 7650
subst 7521 7513 7379 7649 7651
+ 1 7516
= 7517 7653
= 7515 1
* 51 6855
+ 1042 7656
* 51 6880
+ 5741 7658
= 7659 1
+ 5 7656
+ 17 7658
= 7662 25
spec 56 6855 1084
refl 7661
law 7665
subst 7663 7656 6855 7664 7666
+ 1 7658
= 7659 7668
spec 56 5 1084
refl 7657
law 7671
subst 7669 1042 5 7670 7672
subst 7660 7661 6920 7667 7673
* 51 25
+ 5741 55
= 7675 7676
* 51 8
+ 1042 55
= 7678 7679
all 7680
spec 74 51 1084
spec 7681 5 7682
spec 7677 6855 7683
subst 7655 7657 6920 7674 7684
refl 7514
law 7686
subst 7654 7512 6920 7685 7687
subst 7518 7519 7380 7652 7688
* 7375 1
+ 55 7643
= 7690 7691
spec 6389 7370 6390
spec 7692 6920 7693
subst 7377 7514 7380 7689 7694
subst 7377 7380 7301 7511 7695
* 7371 445
* 7375 722
= 7698 7690
refl 7697
law 7700
subst 7699 445 6920 7279 7701
* 1 722
= 6850 7703
= 666 1
+ 7370 51
+ 7374 51
= 7707 1
+ 51 3547
+ 1 7709
+ 5 216
+ 51 8
= 7711 7712
spec 34 1 1084
spec 33 51 7714
spec 7713 3547 7715
+ 3547 51
+ 1 7717
+ 7373 51
+ 5 7719
= 7720 8
+ 7373 1
+ 1 7373
= 7722 7723
spec 15 3547 1084
spec 7724 51 7725
refl 7718
law 7727
subst 7721 7717 7709 7726 7728
+ 7374 1
+ 5 7722
= 7730 7731
spec 22 3547 6167
spec 7732 51 7733
subst 7708 7718 7710 7729 7734
subst 7708 7710 7371 7716 7735
s 7370
= 1 7707
+ 7370 0
s 7739
+ 7374 0
s 7741
= 7742 193
add0 7370
law 7744
refl 7740
law 7746
subst 7743 7739 7370 7745 7747
addS 7370 0
law 7749
subst 7708 7740 7737 7748 7750
refl 7706
law 7752
subst 7738 7706 7737 7751 7753
= 666 193
= 568 1
* 7022 1
* 6367 5
= 7758 1
+ 55 238
+ 1042 731
= 7761 1
+ 1 238
+ 5 731
= 7764 8
spec 7273 1 7274
refl 7763
law 7767
subst 7765 238 3547 7766 7768
+ 1 731
= 7761 7770
refl 7760
law 7772
subst 7771 55 1 1285 7773
subst 7762 7763 7370 7769 7774
* 6367 1
+ 55 2914
= 7776 7777
spec 6389 112 6390
spec 7778 1 7779
subst 7759 7760 7370 7775 7780
= 568 64
refl 288
law 7783
subst 7782 283 7022 7247 7784
subst 7756 7757 7370 7781 7785
refl 444
law 7787
subst 7755 288 7370 7786 7788
subst 7705 7737 7706 7754 7789
subst 7705 7706 7371 7736 7790
refl 446
law 7792
subst 7704 444 7371 7791 7793
subst 7369 7697 7372 7702 7794
subst 7369 7372 7301 7696 7795
refl 447
law 7797
subst 7368 446 7301 7796 7798
subst 6852 7302 6865 7367 7799
subst 6852 6865 451 7297 7800
gen 7801
gen 7802
gen 7803
gen 7804
mp 456 6849 7805
intro 7806
imp 423 5577
all 7808
imp 7809 89
all 7810
imp 7811 89
imp 204 7812
all 7813
spec 7813 1 1084
spec 92 1 1084
mp 92 7815 7816
intro 7817
imp 287 5577
all 7819
imp 7820 89
all 7821
imp 7822 89
imp 379 7823
imp 7813 7824
all 7825
= 7 0
imp 7827 89
all 7828
imp 7829 89
imp 7830 434
all 7831
imp 7832 89
all 7833
imp 7834 89
imp 97 7835
ind 7813
s 3393
* 7838 1
* 303 0
s 7840
= 7839 7841
imp 7842 89
all 7843
imp 7844 89
imp 7830 7845
all 7846
spec 7833 0 1084
spec 181 1 1084
imp 97 186
imp 4212 7850
= 665 17
imp 7852 89
all 7853
imp 7854 89
imp 108 3546
imp 7855 7856
all 7857
spec 125 193 1084
spec 7858 0 7859
spec 7851 1 7860
mp 7830 7861 1084
spec 97 1 1084
mp 97 7862 7863
mp 180 7849 7864
intro 7865
dne 7866
intro 7867
gen 7868
mp 7847 7848 7869
intro 7870
intro 7871
mp 7836 7837 7872
spec 1316 5 1318
mp 102 7874 1320
mp 379 7875 1084
mp 204 1084 7876
= 7 561
imp 7878 89
all 7879
imp 7880 89
* 1366 17
s 7882
= 5587 7883
imp 7884 89
all 7885
imp 7886 89
imp 7881 7887
all 7888
imp 7889 89
all 7890
imp 7891 89
* 384 5
= 7893 5783
imp 7894 89
all 7895
imp 7896 89
imp 7897 89
all 7898
= 169 112
imp 7900 89
all 7901
imp 7902 89
= 113 112
imp 7904 89
all 7905
imp 7906 89
* 514 5
= 7908 5794
imp 7909 89
all 7910
imp 7911 89
imp 7912 89
all 7913
imp 7914 89
imp 756 7915
imp 1419 7916
imp 4332 7917
imp 2933 7918
imp 3383 4379
imp 229 7920
all 7921
* 685 5
s 5826
= 7923 7924
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
imp 379 7931
imp 4468 7932
imp 7922 7933
imp 4375 7934
all 7935
= 216 519
imp 7937 89
all 7938
imp 7939 89
= 59 690
imp 7941 89
all 7942
imp 7943 89
imp 363 7944
imp 229 7945
all 7946
* 3654 5
* 883 1
s 7949
= 7948 7950
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
imp 379 7957
imp 375 7958
imp 7947 7959
imp 7940 7960
all 7961
all 7962
spec 400 112 1084
spec 7963 17 7964
spec 7936 17 7965
spec 7919 5 7966
mp 359 7967 1084
mp 371 7968 1084
spec 92 17 1084
mp 7907 7969 7970
mp 7903 7971 1084
= 7 563
imp 7973 89
all 7974
imp 7975 89
* 1399 17
s 7977
= 5960 7978
imp 7979 89
all 7980
imp 7981 89
imp 7976 7982
all 7983
imp 7984 89
all 7985
imp 7986 89
= 7 1382
imp 7988 89
all 7989
imp 7990 89
* 4613 1
* 4643 17
s 7993
= 7992 7994
imp 7995 89
all 7996
imp 7997 89
imp 7991 7998
all 7999
imp 8000 89
all 8001
imp 8002 89
* 127 7978
+ 8004 17
* 1399 8005
s 8006
= 5960 8007
imp 8008 89
all 8009
imp 8010 89
imp 7976 8011
all 8012
* 17 5783
+ 8014 1
spec 8001 8015 1084
* 3654 1
= 8017 5
imp 8018 89
all 8019
imp 8020 89
s 6037
* 5636 8022
* 112 8022
+ 8024 5
* 1366 8025
s 8026
= 1 8007
* 1399 1
s 8029
* 127 8030
+ 8031 1
* 1399 8032
s 8033
* 5934 8030
= 8034 8035
* 4643 1
s 8037
* 5 8038
+ 8039 1
* 4643 8040
s 8041
* 4643 5
s 8043
* 8044 8038
= 8042 8045
all 8046
spec 411 1366 1084
spec 8047 112 8048
spec 8036 5 8049
refl 8027
law 8051
subst 8028 8027 8023 8050 8052
imp 2533 89
* 5934 7978
= 5960 8055
imp 8056 89
all 8057
imp 8058 89
* 4643 364
s 8060
= 8017 8061
imp 8062 89
all 8063
imp 8064 89
* 8061 5
= 8017 8066
imp 8067 89
all 8068
imp 8069 89
imp 8065 8070
= 5886 17
imp 8072 89
all 8073
imp 8074 89
= 5886 69
imp 8076 89
all 8077
imp 8078 89
imp 8075 8079
all 8080
* 193 512
s 8082
spec 249 8083 1084
spec 8081 5636 8084
spec 8071 8022 8085
= 7992 8061
imp 8087 89
all 8088
imp 8089 89
imp 2939 8090
spec 8091 1 1084
spec 209 127 5525
spec 252 1 1084
spec 251 127 8094
mp 7976 8095 1084
mp 1343 8093 8096
mp 8054 8097 1084
mp 730 8092 8098
mp 5964 8086 8099
mp 8059 1084 8100
intro 8101
* 4643 112
s 8103
* 8061 8104
= 7992 8105
imp 8106 89
all 8107
imp 8108 89
subst 1066 1 127 1084 1590
* 1382 690
s 8111
* 8112 1
= 8113 5
imp 8114 89
all 8115
imp 8116 89
* 8022 5636
= 1 8055
* 5934 1
* 1 5934
= 8120 8121
spec 66 5636 1084
spec 8122 8022 8123
refl 8023
law 8125
subst 8119 8023 8118 8124 8126
* 563 519
s 8128
* 8129 1
= 8130 7978
imp 8131 89
all 8132
imp 8133 89
= 8113 8104
imp 8135 89
all 8136
imp 8137 89
* 8104 5
= 8113 8139
imp 8140 89
all 8141
imp 8142 89
imp 8138 8143
* 1872 888
s 8145
* 8146 1
= 8147 17
imp 8148 89
all 8149
imp 8150 89
= 8147 69
imp 8152 89
all 8153
imp 8154 89
imp 8151 8155
all 8156
* 561 512
s 8158
spec 249 8159 1084
spec 8157 8022 8160
spec 8144 5636 8161
* 8159 17
= 8163 8022
spec 8132 17 1084
mp 8164 8165 1084
intro 8166
mp 8134 8162 8167
subst 8117 8118 8023 8127 8168
subst 8109 127 1 8110 8169
mp 8059 1084 8170
intro 8171
mp 8054 8102 8172
intro 8173
dne 8174
subst 8021 8023 8027 8053 8175
intro 8176
gen 8177
mp 8013 8016 8178
intro 8179
mp 8003 1084 8180
intro 8181
gen 8182
mp 7896 1084 8183
intro 8184
dne 8185
mp 7987 1084 8186
intro 8187
gen 8188
mp 7899 7972 8189
intro 8190
dne 8191
mp 7892 1084 8192
intro 8193
gen 8194
mp 7811 7877 8195
intro 8196
dne 8197
intro 8198
intro 8199
gen 8200
mp 7826 7873 8201
mp 7814 7818 8202
intro 8203
intro 8204
gen 8205
gen 8206
mp 443 7807 8207
intro 8208
s 148
* 17 8210
+ 8211 5
* 112 8212
s 8213
= 8214 1
* 17 17
* 5 8216
* 1 8217
+ 3053 6877
+ 8218 8219
+ 51 8220
s 348
* 8222 8210
= 1 8223
= 8223 1
+ 51 6877
+ 51 3053
* 8226 8227
+ 51 6855
+ 51 6853
* 8229 8230
= 8231 1
+ 8218 6877
+ 8227 8233
* 5 6858
+ 8235 6855
+ 8230 8236
= 8237 1
+ 3053 8233
+ 51 8239
+ 6853 8236
+ 51 8241
= 8242 216
+ 8235 1
+ 6853 8244
+ 6853 1
+ 8235 8246
= 8245 8247
+ 6878 8
+ 6878 1
+ 5 8250
= 8249 8251
all 8252
spec 34 3053 1084
spec 8253 8218 8254
spec 8248 6877 8255
refl 8240
law 8257
subst 8243 8239 8220 8256 8258
+ 8230 1
+ 51 8246
= 8260 8261
+ 6385 1
= 8263 7712
all 8264
spec 23 51 1084
spec 8265 3053 8266
spec 8262 8233 8267
subst 8238 8240 8221 8259 8268
* 51 8227
* 6877 8227
+ 8270 8271
* 51 8230
* 6855 8230
+ 8273 8274
= 8275 1
+ 8227 8271
+ 8230 8274
= 8278 8260
= 8274 1
+ 6877 8218
+ 6855 1
+ 1 6855
= 8282 8283
spec 15 6877 1084
spec 8284 8218 8285
* 6877 3053
+ 7174 8287
* 6855 51
* 6855 6853
+ 8289 8290
= 8291 1
+ 6877 8287
+ 6855 8290
= 8294 8282
= 8290 1
* 1 8216
* 5 8297
* 5 6857
* 17 8299
= 8300 1
* 64 8216
spec 7183 8216 7184
* 59 8216
* 69 6857
* 1 6857
= 8305 8306
= 70 3053
spec 66 5 1084
spec 8308 1 8309
refl 8304
law 8311
subst 8307 59 64 8310 8312
= 1 8305
* 148 1
* 112 59
= 8315 8316
all 8317
spec 86 5 1084
spec 8318 1 8319
spec 84 8216 8320
subst 8314 8304 8298 8321 8312
subst 8301 8304 8302 8313 8322
subst 8301 8302 8218 8303 8323
* 17 3053
* 5 8325
* 112 6853
* 17 8327
= 8328 70
= 8327 1
* 3053 17
* 6853 1
* 5 238
= 8332 8333
spec 85 17 6726
spec 8334 17 8335
* 70 17
* 148 112
= 8338 3547
= 238 3547
spec 66 17 1084
spec 8340 1 8341
refl 8337
law 8343
subst 8339 70 3053 8342 8344
= 1 8338
spec 7113 1 7114
spec 8317 17 8347
subst 8346 8337 8325 8348 8344
subst 8330 8337 8331 8345 8349
subst 8330 8331 8297 8336 8350
refl 8326
law 8352
subst 8329 8325 8297 8351 8353
* 17 238
= 7201 8355
spec 8318 17 8319
spec 8356 3053 8357
subst 8296 8326 8298 8354 8358
subst 8296 8298 8218 8324 8359
refl 8293
law 8361
subst 8295 8287 8218 8360 8362
+ 1 8290
= 8291 8364
spec 53 6877 1084
refl 8288
law 8367
subst 8365 7174 6877 8366 8368
subst 8292 8293 8281 8363 8369
* 6855 216
+ 8289 7201
= 8371 8372
* 6880 8
* 6880 5
+ 8375 7107
= 8374 8376
all 8377
spec 74 6877 1084
spec 8378 51 8379
spec 8373 3053 8380
subst 8280 8288 8281 8370 8381
subst 8280 8281 8233 8286 8382
refl 8277
law 8384
subst 8279 8271 8233 8383 8385
+ 1 8274
= 8275 8387
= 8273 1
* 51 51
* 51 3053
+ 8390 8391
* 51 6853
+ 8390 8393
= 8394 1
+ 51 8391
+ 51 8393
= 8397 216
spec 56 3053 1084
refl 8396
law 8400
subst 8398 8391 3053 8399 8401
+ 1 8393
= 8394 8403
spec 56 51 1084
refl 8392
law 8406
subst 8404 8390 51 8405 8407
subst 8395 8396 8227 8402 8408
* 51 216
+ 8390 55
= 8410 8411
spec 7681 51 7682
spec 8412 3053 8413
subst 8389 8392 8227 8409 8414
refl 8272
law 8416
subst 8388 8270 8227 8415 8417
subst 8276 8277 8234 8386 8418
* 8229 1
+ 55 7201
= 8420 8421
spec 6389 6877 6390
spec 8422 8227 8423
subst 8232 8272 8234 8419 8424
subst 8232 8234 8221 8269 8425
* 8226 402
* 8229 8210
= 8428 8420
= 8210 1
+ 3053 51
+ 1 6853
= 8246 8432
spec 15 3053 1084
spec 8433 51 8434
s 3053
+ 6853 51
= 1 8437
= 8437 1
+ 3053 0
s 8440
+ 6853 0
s 8442
= 8443 193
add0 3053
law 8445
refl 8441
law 8447
subst 8444 8440 3053 8446 8448
addS 3053 0
law 8450
subst 8439 8441 8436 8449 8451
refl 8431
law 8453
subst 8438 8431 8436 8452 8454
= 8210 193
refl 402
law 8457
subst 8456 70 3053 8342 8458
subst 8430 8436 8431 8455 8459
subst 8430 8431 8227 8435 8460
refl 8427
law 8462
subst 8429 402 8227 8461 8463
* 1 8210
= 8223 8465
= 8222 1
+ 6877 51
spec 8284 51 8285
s 6877
+ 6855 51
= 1 8471
= 8471 1
+ 6877 0
s 8474
+ 6855 0
s 8476
= 8477 193
add0 6877
law 8479
refl 8475
law 8481
subst 8478 8474 6877 8480 8482
addS 6877 0
law 8484
subst 8473 8475 8470 8483 8485
refl 8468
law 8487
subst 8472 8468 8470 8486 8488
= 8222 193
spec 8340 5 8341
refl 407
law 8492
subst 8490 69 6877 8491 8493
subst 8467 8470 8468 8489 8494
subst 8467 8468 8226 8469 8495
refl 408
law 8497
subst 8466 407 8226 8496 8498
subst 8225 8427 8228 8464 8499
subst 8225 8228 8221 8426 8500
subst 8224 408 8221 8501 8498
+ 8220 51
+ 6853 6855
+ 8235 8504
+ 8505 51
= 8506 1
+ 51 8219
+ 8218 8508
+ 8235 216
+ 51 8244
= 8510 8511
* 17 6883
+ 8513 8
+ 8513 1
+ 5 8515
= 8514 8516
all 8517
spec 34 8218 1084
spec 8518 51 8519
spec 8512 8219 8520
+ 8219 51
+ 8218 8522
+ 8504 51
+ 8235 8524
= 8525 8244
= 8524 1
+ 3053 8226
+ 6853 216
= 8529 8261
spec 8253 51 8254
spec 8530 6877 8531
+ 3053 8468
+ 6853 8471
= 8534 8246
refl 8533
law 8536
subst 8535 8468 8226 8469 8537
+ 8504 1
+ 6853 8282
= 8539 8540
+ 6878 5
+ 8542 1
= 8543 8249
all 8544
spec 23 3053 1084
spec 8545 6877 8546
spec 8541 51 8547
subst 8527 8533 8528 8538 8548
subst 8527 8528 8508 8532 8549
refl 8523
law 8551
subst 8526 8522 8508 8550 8552
+ 8505 1
+ 8235 8539
= 8554 8555
+ 8513 5
+ 8557 1
= 8558 8514
all 8559
spec 23 8218 1084
spec 8560 8219 8561
spec 8556 51 8562
subst 8507 8523 8509 8553 8563
subst 8507 8509 8221 8521 8564
s 8220
= 1 8506
+ 8220 0
s 8568
+ 8505 0
s 8570
= 8571 193
add0 8220
law 8573
refl 8569
law 8575
subst 8572 8568 8220 8574 8576
addS 8220 0
law 8578
subst 8507 8569 8566 8577 8579
refl 8503
law 8581
subst 8567 8503 8566 8580 8582
= 8214 193
= 8213 1
* 1 6877
+ 8586 5
+ 1 8587
* 17 8588
* 5 6855
+ 8590 17
+ 5 8591
* 112 8592
= 8593 1
* 17 8587
+ 70 8595
* 112 8591
+ 148 8597
= 8598 1
+ 3053 8595
+ 6853 8597
= 8601 8246
= 8597 1
* 17 8586
+ 8604 69
* 112 8590
+ 8606 348
= 8607 1
+ 8218 69
+ 8235 348
= 8610 8244
refl 8609
law 8612
subst 8611 69 6877 8491 8613
+ 1 348
= 8607 8615
= 8606 1
* 17 6877
* 1 8618
* 5 7569
= 8620 59
= 7569 1
* 6877 17
spec 8356 17 8357
* 69 17
= 7575 3547
refl 8625
law 8627
subst 8626 69 6877 8491 8628
= 1 7575
* 348 1
* 112 70
= 8631 8632
spec 7113 5 7114
spec 8633 17 8634
subst 8630 8625 8618 8635 8628
subst 8622 8625 8623 8629 8636
subst 8622 8623 8217 8624 8637
refl 8619
law 8639
subst 8621 8618 8217 8638 8640
* 3053 6877
spec 8334 6877 8335
* 70 6877
* 148 6855
= 8645 6856
refl 8644
law 8647
subst 8646 70 3053 8342 8648
= 1 8645
spec 8317 6877 8347
subst 8650 8644 8604 8651 8648
subst 8617 8644 8642 8649 8652
subst 8617 8642 8619 8643 8653
subst 8617 8619 8218 8641 8654
refl 8605
law 8656
subst 8616 8604 8218 8655 8657
subst 8608 8609 8233 8614 8658
+ 8590 1
* 112 8660
+ 8606 238
= 8661 8662
spec 7080 8586 7081
spec 8663 5 8664
subst 8603 8605 8233 8659 8665
refl 8600
law 8667
subst 8602 8595 8233 8666 8668
+ 1 8597
= 8598 8670
refl 8596
law 8672
subst 8671 70 3053 8342 8673
subst 8599 8600 8239 8669 8674
spec 7080 1 7081
spec 6234 8587 8676
subst 8594 8596 8239 8675 8677
subst 8594 8239 8220 8256 8678
= 8213 238
= 8212 1
+ 8587 1
+ 8591 5
= 8683 1
+ 8586 13
+ 8590 8
+ 5 8660
= 8686 8687
* 17 6880
+ 8689 8
+ 8689 1
+ 5 8691
= 8690 8692
all 8693
spec 34 8586 1084
spec 8694 1 8695
spec 8688 5 8696
+ 8586 8
+ 8590 18
= 8699 8660
refl 8698
law 8701
subst 8700 8 13 6434 8702
+ 8591 1
+ 8590 25
= 8704 8705
+ 8689 5
+ 8707 1
= 8708 8690
all 8709
spec 23 8586 1084
spec 8710 5 8711
spec 8706 1 8712
subst 8684 8698 8685 8703 8713
subst 8684 8685 8588 8697 8714
= 8212 13
= 8211 1
* 5 8227
* 17 8230
= 8719 1
+ 5 8586
spec 5551 8586 5552
* 5 3053
+ 6218 8723
* 17 6853
+ 6221 8725
= 8726 1
+ 5 8723
+ 17 8725
= 8729 25
= 8725 1
* 64 17
spec 7183 17 7184
* 59 17
* 69 112
= 8735 3547
refl 8734
law 8737
subst 8736 59 64 8310 8738
= 1 8735
spec 84 17 8320
subst 8740 8734 8723 8741 8738
subst 8731 8734 8732 8739 8742
subst 8731 8732 8586 8733 8743
refl 8728
law 8745
subst 8730 8723 8586 8744 8746
+ 1 8725
= 8726 8748
refl 8724
law 8750
subst 8749 6218 5 6244 8751
subst 8727 8728 8721 8747 8752
spec 6251 3053 6252
subst 8720 8724 8721 8753 8754
subst 8720 8721 8587 8722 8755
= 8211 70
refl 403
law 8758
subst 8757 402 8227 8461 8759
subst 8717 8718 8587 8756 8760
refl 404
law 8762
subst 8716 403 8587 8761 8763
subst 8681 8682 8588 8715 8764
refl 405
law 8766
subst 8680 404 8588 8765 8767
subst 8585 8589 8220 8679 8768
refl 406
law 8770
subst 8584 405 8220 8769 8771
subst 8215 8566 8503 8583 8772
subst 8215 8503 8221 8565 8773
subst 8215 8221 408 8502 8774
gen 8775
gen 8776
gen 8777
mp 412 8209 8778
intro 8779
* 1153 5
* 8159 1
s 8782
= 8781 8783
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
all 8788
imp 8789 89
= 58 364
imp 8791 89
all 8792
spec 4331 193 1084
spec 220 1 1084
mp 220 8794 8795
= 113 127
imp 8797 89
all 8798
imp 8799 89
imp 635 186
imp 1028 8801
spec 7858 17 7859
spec 8802 112 8803
+ 193 5
= 8805 17
spec 421 5 1084
+ 6 17
= 8808 1
+ 51 13
+ 168 5
= 1 8811
= 8811 1
+ 51 17
+ 8814 5
= 8815 1
+ 51 18
= 8817 216
refl 7712
law 8819
subst 8818 8 13 6434 8820
+ 8814 1
+ 51 25
= 8822 8823
spec 8265 5 8266
spec 8824 1 8825
subst 8816 7712 8810 8821 8826
= 8811 13
= 168 1
spec 5551 51 5552
+ 17 51
= 1 8831
= 8831 1
+ 17 0
s 8834
= 8835 193
add0 5
law 8837
refl 1269
law 8839
subst 8836 1268 5 8838 8840
addS 5 0
law 8842
subst 8833 1269 6 8841 8843
refl 1264
law 8845
subst 8832 1264 6 8844 8846
subst 8829 1264 6385 8830 8847
refl 7
law 8849
subst 8828 6 6385 8848 8850
subst 8813 8263 8810 8827 8851
subst 8812 7 8810 8852 8850
+ 216 5
spec 8265 1 8266
spec 8264 5 8855
= 8808 42
refl 8805
law 8858
subst 8857 193 216 1280 8859
subst 8809 8854 8810 8856 8860
subst 8809 8810 7 8853 8861
subst 8809 7 17 1084 8862
mp 8806 8807 8863
intro 8864
mp 423 8804 8865
mp 8800 8866 1084
mp 756 8796 8867
* 832 5
s 8130
= 8869 8870
imp 8871 89
all 8872
imp 8873 89
imp 8874 89
all 8875
imp 8876 89
* 1153 1
* 1152 1152
* 1152 8879
s 8880
= 8878 8881
imp 8882 89
all 8883
= 216 1152
imp 8885 89
all 8886
imp 8887 89
spec 346 380 1084
= 216 568
imp 8890 89
all 8891
imp 8892 89
imp 229 8893
imp 3321 8894
spec 236 168 1084
spec 8895 364 8896
mp 3317 8897 5762
mp 4375 8898 1084
mp 8888 8889 8899
* 1351 5
s 8113
= 8901 8902
imp 8903 89
all 8904
imp 8905 89
imp 8906 89
all 8907
imp 8908 89
* 561 17
* 561 831
* 8910 8911
+ 8912 5
* 832 8913
= 8914 8870
imp 8915 89
all 8916
imp 8917 89
* 283 1152
* 3419 8919
+ 8920 1
spec 8907 8921 1084
* 1153 8921
* 8159 8920
s 8924
= 8923 8925
spec 8916 8920 1084
= 8914 1
* 1153 8920
+ 8929 8878
* 832 8912
+ 8931 8869
= 8932 1
+ 8929 8881
* 831 831
* 831 8935
s 8936
+ 8931 8937
= 8938 1
* 513 8920
s 8940
+ 8929 8941
* 4383 8912
s 8943
+ 8931 8944
= 8945 1
+ 1153 513
* 8947 8920
s 8948
+ 832 4383
* 8950 8912
s 8951
* 1 8912
s 8953
= 8952 8954
= 1 8129
= 8129 1
+ 283 168
* 8958 512
s 8959
+ 561 283
* 8961 519
s 8962
= 8963 1
+ 1152 513
s 8965
= 1 8950
+ 832 1
+ 831 1
s 8969
= 8968 8970
spec 11 1152 1084
spec 8971 513 8972
refl 8947
law 8974
subst 8967 8947 8966 8973 8975
= 8963 193
* 8961 1
+ 571 288
= 8978 8979
+ 563 5
* 8981 1
+ 5001 59
= 8982 8983
all 8984
spec 80 283 1084
spec 8985 168 8986
spec 8980 512 8987
refl 8960
law 8989
subst 8977 8959 8965 8988 8990
subst 8964 8966 8947 8976 8991
* 1 519
s 8993
= 8129 8994
+ 283 17
s 8996
= 1 8961
addS 283 17
law 8999
refl 8958
law 9001
subst 8998 8958 8997 9000 9002
= 563 193
+ 561 112
= 1 9005
refl 8996
law 9007
subst 9006 8996 127 1084 9008
refl 561
law 9010
subst 9004 127 8996 9009 9011
subst 6397 8997 8958 9003 9012
refl 8159
law 9014
subst 8995 561 8958 9013 9015
subst 8957 8960 8947 8992 9016
subst 8956 8159 8947 9017 9015
refl 8949
law 9019
subst 8955 8947 8159 9018 9020
+ 8929 8940
s 9022
+ 8931 8943
s 9024
= 9025 193
= 1 8951
* 8950 1
* 832 1
* 4383 1
+ 9029 9030
= 9028 9031
+ 1351 5
* 9033 1
* 1351 1
+ 9035 59
= 9034 9036
all 9037
spec 80 1153 1084
spec 9038 513 9039
spec 9032 8920 9040
refl 8948
law 9042
subst 9027 8948 9022 9041 9043
refl 9023
law 9045
subst 9026 9022 8948 9044 9046
addS 8929 8940
law 9048
subst 8946 9023 8949 9047 9049
subst 8946 8949 8925 9021 9050
+ 8931 193
= 8938 9052
= 1 8943
= 8943 1
* 168 3419
* 512 8919
* 9056 9057
* 519 8911
* 1 9059
= 9060 8936
* 283 8910
= 1 9062
= 9062 1
* 283 3405
* 283 17
* 561 9066
= 9067 571
refl 9065
law 9069
subst 9068 3405 512 1084 9070
+ 8590 6853
+ 6877 9072
+ 5 9073
= 1 9067
= 9067 1
+ 5 6877
* 7022 9077
* 6367 6860
= 9079 1
+ 9077 9072
+ 6860 1
+ 17 8282
= 9082 9083
spec 6124 6877 6125
spec 9084 9072 9085
* 51 9077
* 112 9077
+ 9087 9088
* 51 6860
* 127 6860
+ 9090 9091
= 9092 1
+ 9077 9088
+ 6860 9091
= 9095 9082
= 9091 1
+ 6853 8590
+ 1 6878
= 8250 9099
spec 15 6853 1084
spec 9100 8590 9101
* 112 6877
+ 148 9103
* 127 6855
+ 146 9105
= 9106 1
+ 6853 9103
+ 6878 9105
= 9109 8250
= 9105 1
* 5 348
* 17 721
= 9113 70
refl 9112
law 9115
subst 9114 348 6855 7275 9116
* 6853 17
* 6878 1
* 17 2914
= 9119 9120
spec 8318 112 8319
spec 9121 17 9122
* 148 17
* 146 112
= 9125 3547
refl 9124
law 9127
subst 9126 148 6853 7610 9128
= 1 9125
* 146 1
* 127 70
= 9131 9132
spec 7585 5 7586
spec 9133 17 9134
subst 9130 9124 9103 9135 9128
subst 9111 9124 9118 9129 9136
subst 9111 9118 9112 9123 9137
subst 9111 9112 8590 9117 9138
refl 9108
law 9140
subst 9110 9103 8590 9139 9141
+ 1 9105
= 9106 9143
refl 9104
law 9145
subst 9144 148 6853 7610 9146
subst 9107 9108 9098 9142 9147
* 127 25
+ 146 2914
= 9149 9150
* 364 8
+ 3122 2955
= 9152 9153
all 9154
spec 74 112 1084
spec 9155 5 9156
spec 9151 6877 9157
subst 9097 9104 9098 9148 9158
subst 9097 9098 9072 9102 9159
refl 9094
law 9161
subst 9096 9088 9072 9160 9162
+ 1 9091
= 9092 9164
= 9090 1
* 51 6877
+ 1042 9167
+ 5741 7656
= 9169 1
+ 5 9167
+ 17 7656
= 9172 25
spec 56 6877 1084
refl 9171
law 9175
subst 9173 9167 6877 9174 9176
+ 1 7656
= 9169 9178
refl 9168
law 9180
subst 9179 1042 5 7670 9181
subst 9170 9171 9077 9177 9182
spec 7677 6877 7683
subst 9166 9168 9077 9183 9184
refl 9089
law 9186
subst 9165 9087 9077 9185 9187
subst 9093 9094 9081 9163 9188
spec 7778 9077 7779
subst 9080 9089 9081 9189 9190
subst 9080 9081 9074 9086 9191
* 7022 3405
* 6367 9066
= 9194 7776
= 9066 1
* 8814 5
* 7022 17
= 9198 1
+ 1042 69
+ 5741 348
= 9201 1
+ 5 69
+ 17 348
= 9204 25
refl 9203
law 9206
subst 9205 69 6877 8491 9207
= 9201 8615
refl 9200
law 9210
subst 9209 1042 5 7670 9211
subst 9202 9203 9077 9208 9212
= 7757 7760
spec 6389 17 6390
spec 9214 5 9215
subst 9199 9200 9077 9213 9216
= 9066 3053
= 283 1
spec 3980 51 3981
= 1 7229
= 7229 1
= 7234 193
add0 17
law 9224
refl 8835
law 9226
subst 9223 8834 17 9225 9227
addS 17 0
law 9229
subst 9222 8835 168 9228 9230
refl 8831
law 9232
subst 9221 8831 168 9231 9233
subst 9219 8831 8814 9220 9234
refl 3405
law 9236
subst 9218 168 8814 9235 9237
subst 9196 9197 9077 9217 9238
refl 9193
law 9240
subst 9195 3405 9077 9239 9241
* 1 9066
= 9067 9243
subst 9244 283 7022 7247 9070
subst 9076 9193 9078 9242 9245
subst 9076 9078 9074 9192 9246
subst 9075 9065 9074 9247 9070
+ 5 6853
* 8814 9249
+ 17 6878
* 7022 9251
= 9252 1
+ 6877 8590
+ 9249 9254
+ 6855 8689
+ 9251 9256
= 9257 1
+ 6853 9254
+ 5 9259
+ 6878 9256
+ 17 9261
= 9262 25
= 9261 1
+ 6877 9098
+ 6878 8689
+ 6855 9266
= 9267 8282
refl 9265
law 9269
subst 9268 9098 9072 9102 9270
+ 6878 8282
+ 6855 8250
= 9272 9273
+ 6993 8
+ 6993 1
+ 5 9276
= 9275 9277
all 9278
spec 34 6853 1084
spec 9279 6877 9280
spec 9274 8590 9281
subst 9264 9265 9073 9271 9282
refl 9260
law 9284
subst 9263 9259 9073 9283 9285
+ 9251 1
+ 17 8250
= 9287 9288
spec 6124 6853 6125
spec 9289 9254 9290
subst 9258 9260 9074 9286 9291
* 51 9249
* 17 9249
+ 9293 9294
* 51 9251
* 112 9251
+ 9296 9297
= 9298 1
+ 9249 9294
+ 9251 9297
= 9301 9287
= 9297 1
+ 69 8725
* 112 6878
+ 348 9305
= 9306 1
+ 6877 8725
+ 6855 9305
= 9309 8282
= 9305 1
* 6877 112
spec 8356 112 8357
* 348 127
= 9314 6721
refl 8735
law 9316
subst 9315 69 6877 8491 9317
= 1 9314
spec 8633 112 8634
subst 9319 8735 8725 9320 9317
subst 9311 8735 9312 9318 9321
subst 9311 9312 8590 9313 9322
refl 9308
law 9324
subst 9310 8725 8590 9323 9325
+ 1 9305
= 9306 9327
refl 9304
law 9329
subst 9328 69 6877 8491 9330
subst 9307 9308 9254 9326 9331
* 112 25
+ 348 238
= 9333 9334
spec 7080 5 7081
spec 9335 6853 9336
subst 9303 9304 9254 9332 9337
refl 9300
law 9339
subst 9302 9294 9254 9338 9340
+ 1 9297
= 9298 9342
= 9296 1
+ 1042 8393
* 51 6878
+ 5741 9346
= 9347 1
+ 5 8393
+ 17 9346
= 9350 25
spec 56 6853 1084
refl 9349
law 9353
subst 9351 8393 6853 9352 9354
+ 1 9346
= 9347 9356
refl 9345
law 9358
subst 9357 1042 5 7670 9359
subst 9348 9349 9249 9355 9360
spec 7677 6853 7683
subst 9344 9345 9249 9361 9362
refl 9295
law 9364
subst 9343 9293 9249 9363 9365
subst 9299 9300 9255 9341 9366
spec 9214 9249 9215
subst 9253 9295 9255 9367 9368
subst 9253 9255 9074 9292 9369
* 8814 3419
* 7022 8910
= 9372 7757
= 8910 1
* 7022 5
* 6367 17
= 9376 1
+ 1042 148
+ 5741 146
= 9379 1
+ 5 148
+ 17 146
= 9382 25
refl 9381
law 9384
subst 9383 148 6853 7610 9385
+ 1 146
= 9379 9387
refl 9378
law 9389
subst 9388 1042 5 7670 9390
subst 9380 9381 9249 9386 9391
spec 7778 5 7779
subst 9377 9378 9249 9392 9393
= 8910 3053
refl 3419
law 9396
subst 9395 283 7022 7247 9397
subst 9374 9375 9249 9394 9398
refl 9371
law 9400
subst 9373 3419 9249 9399 9401
* 1 8910
= 9062 9403
refl 9056
law 9405
subst 9404 168 8814 9235 9406
subst 9064 9371 9250 9402 9407
subst 9064 9250 9074 9370 9408
subst 9064 9074 9065 9248 9409
subst 9064 9065 1152 9071 9410
subst 9063 9056 1152 9411 9406
* 831 1
= 9413 8936
= 1 9059
= 9059 1
* 512 283
* 9417 1152
* 519 561
* 9419 831
* 1 831
= 9420 9421
* 519 1
= 9423 8993
spec 66 512 1084
spec 9424 283 9425
refl 9418
law 9427
subst 9422 9417 1152 9426 9428
= 1 9420
* 9419 1
* 519 571
= 9431 9432
* 3196 1
* 690 59
= 9434 9435
all 9436
spec 86 512 1084
spec 9437 283 9438
spec 9433 1152 9439
subst 9430 9418 9057 9440 9428
subst 9416 9418 8879 9429 9441
refl 9057
law 9443
subst 9415 9057 8879 9442 9444
refl 8880
law 9446
subst 9414 8879 9057 9445 9447
subst 9061 1152 9056 9412 9448
* 8910 1
* 4383 9450
* 9062 9423
= 9451 9452
* 5843 59
* 568 926
= 9454 9455
all 9456
* 4998 59
* 3634 70
= 9458 9459
all 9460
all 9461
spec 354 168 1084
spec 9462 512 9463
spec 9457 3419 9464
spec 9453 8919 9465
subst 9055 9058 8880 9449 9466
refl 8940
law 9468
subst 9054 8940 8880 9467 9469
refl 8934
law 9471
subst 9053 8880 8940 9470 9472
subst 8939 8942 8925 9051 9473
+ 8931 1
= 8932 9475
refl 8930
law 9477
subst 9476 8878 8881 1084 9478
subst 8933 8934 8925 9474 9479
+ 8912 1
* 832 9481
+ 8931 9029
= 9482 9483
* 1351 8
+ 8901 9035
= 9485 9486
all 9487
spec 74 1153 1084
spec 9488 8920 9489
spec 9484 1 9490
subst 8928 8930 8925 9480 9491
mp 8926 8927 9492
intro 9493
mp 8918 8922 9494
intro 9495
mp 8909 1084 9496
intro 9497
gen 9498
mp 8884 8900 9499
intro 9500
dne 9501
mp 8877 1084 9502
intro 9503
gen 9504
mp 8793 8868 9505
intro 9506
dne 9507
mp 8790 1084 9508
intro 9509
gen 9510
mp 378 1084 9511
intro 9512
dne 9513
intro 9514
intro 9515
intro 9516
intro 9517
gen 9518
gen 9519
gen 9520
gen 9521
mp 401 8780 9522
intro 9523
* 721 69
= 9525 1
* 112 83
* 112 69
* 127 9528
= 9529 1
* 112 7182
* 146 148
= 1 9532
spec 9133 70 9134
refl 350
law 9535
subst 9533 350 9531 9534 9536
= 9529 2914
= 9528 1
* 17 148
= 1 9540
= 9540 1
= 9540 70
refl 7182
law 9544
subst 9543 70 3053 8342 9545
subst 9542 8723 8586 8744 9546
subst 9541 7182 8586 9547 9545
* 17 64
= 9103 1
* 1 69
= 9112 59
refl 9551
law 9553
subst 9552 69 6877 8491 9554
* 3053 5
spec 8334 5 8335
* 70 5
= 9124 3053
refl 9558
law 9560
subst 9559 70 3053 8342 9561
= 1 9124
spec 8317 5 8347
subst 9563 9558 9549 9564 9561
subst 9550 9558 9556 9562 9565
subst 9550 9556 9551 9557 9566
subst 9550 9551 8586 9555 9567
= 9528 238
refl 83
law 9570
subst 9569 59 64 8310 9571
subst 9539 9549 8586 9568 9572
subst 9539 8586 7182 9548 9573
refl 9527
law 9575
subst 9538 83 7182 9574 9576
subst 9530 9531 350 9537 9577
spec 7584 59 7587
subst 9526 9527 350 9578 9579
gen 9580
gen 9581
gen 9582
gen 9583
mp 355 9524 9584
intro 9585
spec 337 1 1084
mp 229 9587 1084
* 17 8216
s 9589
= 3408 9590
imp 9591 89
all 9592
imp 9593 89
s 59
* 6 9595
= 9596 341
spec 9592 9595 1084
s 64
* 193 9599
* 1 1
* 1 9601
s 9602
= 9600 9603
subst 2478 5 193 1084 4628
* 6 5
s 9606
* 1217 9607
= 9608 1
+ 9601 9602
+ 9601 9610
+ 9601 9611
+ 1 9612
+ 1 9613
+ 1 9614
+ 51 9615
+ 51 9616
* 193 193
* 193 9618
s 9619
* 6 6
* 6 9621
s 9622
= 1 9623
= 9623 1
+ 9616 51
+ 339 340
+ 339 9627
+ 339 9628
+ 5 9629
+ 5 9630
+ 5 9631
+ 51 9632
+ 9633 51
= 9634 1
+ 9615 51
+ 51 9636
+ 9632 51
+ 51 9638
= 9639 216
= 9638 1
+ 51 9614
+ 1 9642
spec 7713 9614 7715
+ 9614 51
+ 1 9645
+ 9631 51
+ 5 9647
= 9648 8
= 9647 1
+ 51 9613
+ 1 9651
spec 7713 9613 7715
+ 9613 51
+ 1 9654
+ 9630 51
+ 5 9656
= 9657 8
= 9656 1
+ 51 9612
+ 1 9660
spec 7713 9612 7715
+ 9612 51
+ 1 9663
+ 9629 51
+ 5 9665
= 9666 8
= 9665 1
+ 51 9611
+ 9601 9669
+ 339 216
+ 339 1
+ 51 9672
= 9671 9673
+ 8216 8
+ 8216 1
+ 5 9676
= 9675 9677
all 9678
spec 34 9601 1084
spec 9679 51 9680
spec 9674 9611 9681
+ 9611 51
+ 9601 9683
+ 9628 51
+ 339 9685
= 9686 9672
= 9685 1
+ 51 9610
+ 9601 9689
spec 9674 9610 9681
+ 9610 51
+ 9601 9692
+ 9627 51
+ 339 9694
= 9695 9672
= 9694 1
+ 51 9602
+ 9601 9698
spec 9674 9602 9681
+ 9602 51
+ 9601 9701
+ 340 51
+ 339 9703
= 9704 9672
+ 340 1
+ 1 340
= 9706 9707
spec 15 9602 1084
spec 9708 51 9709
refl 9702
law 9711
subst 9705 9701 9698 9710 9712
+ 9627 1
+ 339 9706
= 9714 9715
+ 8216 5
+ 9717 1
= 9718 9675
all 9719
spec 23 9601 1084
spec 9720 9602 9721
spec 9716 51 9722
subst 9697 9702 9699 9713 9723
subst 9697 9699 9689 9700 9724
refl 9693
law 9726
subst 9696 9692 9689 9725 9727
+ 9628 1
+ 339 9714
= 9729 9730
spec 9720 9610 9721
spec 9731 51 9732
subst 9688 9693 9690 9728 9733
subst 9688 9690 9669 9691 9734
refl 9684
law 9736
subst 9687 9683 9669 9735 9737
+ 9629 1
+ 339 9729
= 9739 9740
spec 9720 9611 9721
spec 9741 51 9742
subst 9668 9684 9670 9738 9743
subst 9668 9670 9660 9682 9744
refl 9664
law 9746
subst 9667 9663 9660 9745 9747
+ 9630 1
+ 5 9739
= 9749 9750
spec 22 9612 6167
spec 9751 51 9752
subst 9659 9664 9661 9748 9753
subst 9659 9661 9651 9662 9754
refl 9655
law 9756
subst 9658 9654 9651 9755 9757
+ 9631 1
+ 5 9749
= 9759 9760
spec 22 9613 6167
spec 9761 51 9762
subst 9650 9655 9652 9758 9763
subst 9650 9652 9642 9653 9764
refl 9646
law 9766
subst 9649 9645 9642 9765 9767
+ 9632 1
+ 5 9759
= 9769 9770
spec 22 9614 6167
spec 9771 51 9772
subst 9641 9646 9643 9768 9773
subst 9641 9643 9616 9644 9774
refl 9637
law 9776
subst 9640 9636 9616 9775 9777
+ 9633 1
+ 51 9769
= 9779 9780
spec 8265 9615 8266
spec 9781 51 9782
subst 9635 9637 9617 9778 9783
s 9616
= 1 9634
+ 9616 0
s 9787
+ 9633 0
s 9789
= 9790 193
add0 9616
law 9792
refl 9788
law 9794
subst 9791 9787 9616 9793 9795
addS 9616 0
law 9797
subst 9635 9788 9785 9796 9798
refl 9626
law 9800
subst 9786 9626 9785 9799 9801
= 9623 193
= 9622 1
+ 1 9601
+ 1 9805
+ 51 9806
* 216 9807
+ 5 339
+ 5 9809
+ 51 9810
* 6385 9811
= 9812 1
+ 1 9611
+ 9807 9814
+ 5 9628
+ 9811 9816
= 9817 1
+ 9806 9814
+ 51 9819
+ 9810 9816
+ 51 9821
= 9822 216
= 9821 1
+ 9805 9814
+ 1 9825
+ 9809 9816
+ 5 9827
= 9828 8
= 9827 1
+ 9601 9814
+ 1 9831
+ 339 9816
+ 5 9833
= 9834 8
+ 339 8
+ 5 9672
= 9836 9837
spec 9679 1 9680
spec 9838 9611 9839
refl 9832
law 9841
subst 9835 9831 9613 9840 9842
+ 9809 1
= 9844 9837
spec 22 9601 6167
spec 9845 9814 9846
subst 9830 9832 9614 9843 9847
refl 9826
law 9849
subst 9829 9825 9614 9848 9850
+ 9810 1
+ 5 9844
= 9852 9853
spec 22 9805 6167
spec 9854 9814 9855
subst 9824 9826 9615 9851 9856
refl 9820
law 9858
subst 9823 9819 9615 9857 9859
+ 9811 1
+ 51 9852
= 9861 9862
spec 8265 9806 8266
spec 9863 9814 9864
subst 9818 9820 9616 9860 9865
* 51 9807
* 1 9807
+ 9867 9868
* 51 9811
* 5 9811
+ 9870 9871
= 9872 1
+ 9807 9868
+ 9811 9871
= 9875 9861
= 9871 1
* 1 9806
+ 52 9878
* 5 9810
+ 6218 9880
= 9881 1
+ 1 9878
+ 5 9880
= 9884 8
= 9880 1
* 1 9805
+ 9601 9887
* 5 9809
+ 339 9889
= 9890 9672
* 5 8
+ 339 59
= 9892 9893
spec 73 1 6272
spec 9894 9601 9895
refl 9888
law 9897
subst 9891 9887 9610 9896 9898
spec 9894 9805 9895
subst 9886 9888 9611 9899 9900
refl 9883
law 9902
subst 9885 9878 9611 9901 9903
+ 1 9880
= 9881 9905
refl 9879
law 9907
subst 9906 52 1 6280 9908
subst 9882 9883 9814 9904 9909
spec 6287 9806 6288
subst 9877 9879 9814 9910 9911
refl 9874
law 9913
subst 9876 9868 9814 9912 9914
+ 1 9871
= 9872 9916
= 9870 1
* 51 9806
+ 8390 9919
* 51 9810
+ 8390 9921
= 9922 1
+ 51 9919
+ 51 9921
= 9925 216
= 9921 1
* 51 9805
+ 55 9928
* 51 9809
+ 1042 9930
= 9931 1
+ 1 9928
+ 5 9930
= 9934 8
= 9930 1
* 51 9601
+ 55 9937
* 51 339
+ 1042 9939
= 9940 1
+ 1 9937
+ 5 9939
= 9943 8
spec 56 9601 1084
refl 9942
law 9946
subst 9944 9937 9601 9945 9947
+ 1 9939
= 9940 9949
refl 9938
law 9951
subst 9950 55 1 1285 9952
subst 9941 9942 9805 9948 9953
spec 7681 1 7682
spec 7680 9601 9955
subst 9936 9938 9805 9954 9956
refl 9933
law 9958
subst 9935 9928 9805 9957 9959
+ 1 9930
= 9931 9961
refl 9929
law 9963
subst 9962 55 1 1285 9964
subst 9932 9933 9806 9960 9965
spec 7680 9805 9955
subst 9927 9929 9806 9966 9967
refl 9924
law 9969
subst 9926 9919 9806 9968 9970
+ 1 9921
= 9922 9972
refl 9920
law 9974
subst 9973 8390 51 8405 9975
subst 9923 9924 9807 9971 9976
spec 8412 9806 8413
subst 9918 9920 9807 9977 9978
refl 9869
law 9980
subst 9917 9867 9807 9979 9981
subst 9873 9874 9815 9915 9982
spec 6389 1 6390
spec 6388 9807 9984
subst 9813 9869 9815 9983 9985
subst 9813 9815 9616 9866 9986
* 216 9618
* 6385 9621
= 9989 6386
= 9621 1
* 216 216
* 6385 6385
= 9993 1
+ 216 9805
spec 8264 9805 8855
* 1 216
+ 8410 9997
* 51 6385
* 5 6385
+ 9999 10000
= 10001 1
+ 216 9997
+ 6385 10000
= 10004 8263
= 10000 1
+ 52 9601
+ 6218 339
+ 1 339
= 10008 10009
refl 10007
law 10011
subst 10010 52 1 6280 10012
spec 6287 1 6288
subst 10006 10007 9805 10013 10014
refl 10003
law 10016
subst 10005 9997 9805 10015 10017
+ 1 10000
= 10001 10019
= 9999 1
+ 8390 1042
= 10022 1
+ 1 1042
= 10022 10024
refl 8411
law 10026
subst 10025 8390 51 8405 10027
subst 10023 1257 216 1288 10028
spec 8412 1 8413
subst 10021 8411 216 10029 10030
refl 9998
law 10032
subst 10020 8410 216 10031 10033
subst 10002 10003 9995 10018 10034
spec 6388 216 9984
subst 9994 9998 9995 10035 10036
subst 9994 9995 9807 9996 10037
* 216 193
* 6385 6
= 10040 6386
refl 10039
law 10042
subst 10041 193 216 1280 10043
* 1 6
= 9621 10045
refl 9618
law 10047
subst 10046 193 216 1280 10048
subst 9991 10039 9992 10044 10049
subst 9991 9992 9807 10038 10050
refl 9988
law 10052
subst 9990 9618 9807 10051 10053
* 1 9621
= 9622 10055
refl 9619
law 10057
subst 10056 193 216 1280 10058
subst 9804 9988 9808 10054 10059
subst 9804 9808 9616 9987 10060
refl 9620
law 10062
subst 9803 9619 9616 10061 10063
subst 9625 9785 9626 9802 10064
subst 9625 9626 9617 9784 10065
subst 9624 9620 9617 10066 10063
+ 51 216
+ 51 9805
* 10068 10069
+ 51 6385
+ 51 9809
* 10071 10072
= 10073 1
+ 1 9814
+ 51 10075
+ 10069 10076
+ 5 9816
+ 51 10078
+ 10072 10079
= 10080 1
+ 9805 10076
+ 51 10082
+ 9809 10079
+ 51 10084
= 10085 216
= 10084 1
+ 9601 10076
+ 1 10088
+ 339 10079
+ 5 10090
= 10091 8
= 10090 1
+ 9601 10075
+ 51 10094
+ 339 10078
+ 51 10096
= 10097 216
= 10096 1
spec 9838 9814 9839
subst 10099 9832 9614 9843 10100
refl 10095
law 10102
subst 10098 10094 9614 10101 10103
spec 9674 10075 9681
subst 10093 10095 9642 10104 10105
refl 10089
law 10107
subst 10092 10088 9642 10106 10108
spec 9845 10076 9846
subst 10087 10089 9643 10109 10110
subst 10087 9643 9616 9644 10111
refl 10083
law 10113
subst 10086 10082 9616 10112 10114
+ 10072 1
+ 51 9844
= 10116 10117
spec 8265 9805 8266
spec 10118 10076 10119
subst 10081 10083 9617 10115 10120
* 51 10069
* 216 10069
+ 10122 10123
* 51 10072
* 6385 10072
+ 10125 10126
= 10127 1
+ 10069 10123
+ 10072 10126
= 10130 10116
= 10126 1
+ 1 9610
+ 10069 10133
+ 5 9627
+ 10072 10135
= 10136 1
+ 9805 10133
+ 51 10138
+ 9809 10135
+ 51 10140
= 10141 216
= 10140 1
+ 9601 10133
+ 1 10144
+ 339 10135
+ 5 10146
= 10147 8
spec 9838 9610 9839
refl 10145
law 10150
subst 10148 10144 9814 10149 10151
spec 9845 10133 9846
subst 10143 10145 10075 10152 10153
refl 10139
law 10155
subst 10142 10138 10075 10154 10156
spec 10118 10133 10119
subst 10137 10139 10076 10157 10158
* 1 10069
+ 10122 10160
* 5 10072
+ 10125 10162
= 10163 1
+ 10069 10160
+ 10072 10162
= 10166 10116
= 10162 1
+ 52 9887
+ 6218 9889
= 10170 1
+ 1 9887
+ 5 9889
= 10173 8
refl 10172
law 10175
subst 10174 9887 9610 9896 10176
+ 1 9889
= 10170 10178
refl 10169
law 10180
subst 10179 52 1 6280 10181
subst 10171 10172 10133 10177 10182
spec 6287 9805 6288
subst 10168 10169 10133 10183 10184
refl 10165
law 10186
subst 10167 10160 10133 10185 10187
+ 1 10162
= 10163 10189
= 10125 1
+ 8390 9928
+ 8390 9930
= 10193 1
+ 51 9928
+ 51 9930
= 10196 216
refl 10195
law 10198
subst 10197 9928 9805 9957 10199
= 10193 9961
refl 10192
law 10202
subst 10201 8390 51 8405 10203
subst 10194 10195 10069 10200 10204
spec 8412 9805 8413
subst 10191 10192 10069 10205 10206
refl 10161
law 10208
subst 10190 10122 10069 10207 10209
subst 10164 10165 10134 10188 10210
spec 6388 10069 9984
subst 10132 10161 10134 10211 10212
subst 10132 10134 10076 10159 10213
refl 10129
law 10215
subst 10131 10123 10076 10214 10216
+ 1 10126
= 10127 10218
refl 10124
law 10220
subst 10219 10122 10069 10207 10221
subst 10128 10129 10077 10217 10222
* 10071 1
+ 55 6386
= 10224 10225
spec 6389 216 6390
spec 10226 10069 10227
subst 10074 10124 10077 10223 10228
subst 10074 10077 9617 10121 10229
* 193 1
s 10231
* 10068 10232
* 10071 9607
= 10234 10224
= 9607 1
+ 9805 51
+ 9809 51
= 10238 1
+ 51 9601
+ 1 10240
spec 7713 9601 7715
+ 9601 51
+ 1 10243
+ 339 51
+ 5 10245
= 10246 8
= 9672 10009
spec 15 9601 1084
spec 10248 51 10249
refl 10244
law 10251
subst 10247 10243 10240 10250 10252
spec 9845 51 9846
subst 10239 10244 10241 10253 10254
subst 10239 10241 10069 10242 10255
s 9805
= 1 10238
+ 9805 0
s 10259
+ 9809 0
s 10261
= 10262 193
add0 9805
law 10264
refl 10260
law 10266
subst 10263 10259 9805 10265 10267
addS 9805 0
law 10269
subst 10239 10260 10257 10268 10270
refl 10237
law 10272
subst 10258 10237 10257 10271 10273
= 9607 193
= 9606 1
* 216 1
* 6385 5
= 10278 1
+ 55 9601
+ 1042 339
= 10281 10009
refl 10280
law 10283
subst 10282 55 1 1285 10284
spec 6388 1 9984
subst 10279 10280 9805 10285 10286
= 9606 64
refl 10231
law 10289
subst 10288 193 216 1280 10290
subst 10276 10277 9805 10287 10291
refl 10232
law 10293
subst 10275 10231 9805 10292 10294
subst 10236 10257 10237 10274 10295
subst 10236 10237 10069 10256 10296
refl 10233
law 10298
subst 10235 10232 10069 10297 10299
* 1 9607
= 9608 10301
s 193
= 1217 1
+ 216 51
+ 6385 51
= 10306 1
+ 51 1261
+ 51 1264
= 10309 216
refl 10308
law 10311
subst 10310 1261 216 1263 10312
spec 8264 51 8855
subst 10307 10308 10068 10313 10314
s 216
= 1 10306
+ 216 0
s 10318
+ 6385 0
s 10320
= 10321 193
add0 216
law 10323
refl 10319
law 10325
subst 10322 10318 216 10324 10326
addS 216 0
law 10328
subst 10307 10319 10316 10327 10329
refl 10305
law 10331
subst 10317 10305 10316 10330 10332
= 1217 193
refl 10303
law 10335
subst 10334 193 216 1280 10336
subst 10304 10316 10305 10333 10337
subst 10304 10305 10068 10315 10338
* 10303 10232
refl 10340
law 10341
subst 10302 10303 10068 10339 10342
subst 9609 10233 10070 10300 10343
subst 9609 10070 9617 10230 10344
subst 9609 9617 9620 10067 10345
subst 9604 193 5 9605 10346
mp 9597 9598 10347
intro 10348
mp 9594 1084 10349
intro 10350
gen 10351
mp 196 9588 10352
intro 10353
dne 10354
intro 10355
gen 10356
mp 347 9586 10357
intro 10358
spec 198 1 1084
imp 229 3016
spec 189 0 1084
spec 10361 1 10362
mp 229 10363 1084
subst 1066 1 0 1084 1590
mp 3015 10364 10365
intro 10366
mp 192 10360 10367
intro 10368
gen 10369
mp 338 10359 10370
intro 10371
imp 316 89
all 10373
= 4819 17
imp 10375 89
all 10376
imp 10377 89
imp 10378 89
imp 616 10379
imp 10380 89
imp 10381 89
all 10382
imp 10383 89
* 193 5
spec 300 10385 1084
spec 10384 17 10386
imp 624 89
all 10388
imp 10389 89
spec 10388 1 1084
imp 4826 624
* 381 1
+ 10393 5
= 10394 512
imp 10395 89
all 10396
imp 10397 89
imp 10398 89
imp 1032 10399
imp 10400 89
imp 10401 1041
all 10402
= 309 519
imp 10404 89
all 10405
imp 10406 89
imp 10407 89
imp 307 10408
imp 10409 89
= 519 318
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
imp 307 10415
imp 10416 89
imp 10410 10417
all 10418
all 10419
spec 329 112 1084
spec 10420 17 10421
spec 10403 5 10422
spec 10392 1 10423
mp 316 10424 1084
mp 325 10391 10425
intro 10426
mp 10390 1084 10427
intro 10428
gen 10429
mp 10374 10387 10430
intro 10431
dne 10432
gen 10433
gen 10434
gen 10435
mp 336 10372 10436
intro 10437
mp 315 1084 4949
intro 10439
dne 10440
mp 307 1084 10441
mp 313 1084 1084
intro 10443
intro 10444
mp 315 1084 10445
intro 10446
dne 10447
spec 464 1 1084
= 1 4962
subst 10450 309 127 1084 4970
subst 3384 309 318 4971 10451
mp 319 10449 10452
intro 10453
mp 466 1084 10454
intro 10455
gen 10456
mp 312 10448 10457
intro 10458
dne 10459
mp 322 10442 10460
intro 10461
intro 10462
gen 10463
gen 10464
gen 10465
gen 10466
mp 330 10438 10467
intro 10468
= 289 168
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
imp 287 10474
imp 10475 89
imp 10476 89
all 10477
imp 10478 89
imp 299 10479
all 10480
= 7 168
imp 10482 89
all 10483
imp 10484 89
+ 3408 5
= 10486 0
imp 10487 89
all 10488
imp 10489 89
imp 10490 89
imp 10485 10491
imp 10492 89
imp 10493 89
all 10494
imp 10495 89
ind 299
+ 58 0
= 10498 0
imp 10499 89
all 10500
imp 10501 89
imp 10502 89
imp 220 10503
imp 10504 89
spec 10494 0 1084
mp 220 1084 8795
* 193 0
+ 10508 0
= 10509 0
spec 10500 0 1084
* 6 0
+ 10512 0
= 10513 1
mul0 193
law 10515
add0 10508
law 10517
subst 10514 10508 0 10516 10518
mp 10510 10511 10519
intro 10520
mp 10502 10507 10521
intro 10522
mp 10505 10506 10523
intro 10524
mp 10496 10497 10525
+ 571 5
= 10527 283
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
imp 7881 10532
imp 10533 89
imp 10534 89
all 10535
imp 10536 89
mp 293 1084 1084
intro 10538
intro 10539
mp 295 1084 10540
intro 10541
dne 10542
+ 5001 5
= 10544 561
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
imp 7976 10549
imp 10550 89
imp 10551 89
all 10552
imp 10553 89
= 6 283
imp 10555 89
+ 1046 1
= 10557 561
imp 10558 89
all 10559
imp 10560 89
+ 571 168
= 10562 283
imp 10563 89
all 10564
imp 10565 89
imp 10566 89
imp 10561 10567
imp 10568 89
spec 10552 6 1084
imp 8829 89
+ 1428 1
= 10572 5
imp 10573 89
all 10574
imp 10575 89
imp 10571 10576
imp 3546 10577
spec 210 6 1084
spec 10578 283 10579
mp 4199 10580 1084
mp 10556 10581 1084
mp 10561 1084 10582
+ 288 6
= 10584 168
spec 10564 1 1084
+ 568 168
= 10587 1
s 289
s 4992
= 10590 193
refl 10589
law 10592
subst 10591 289 17 1084 10593
addS 288 5
law 10595
subst 10588 10589 168 10594 10596
mp 10585 10586 10597
intro 10598
mp 10566 10583 10599
intro 10600
mp 10569 10570 10601
intro 10602
mp 10554 1084 10603
intro 10604
+ 571 0
= 10606 283
imp 10607 89
all 10608
imp 10609 89
imp 10610 89
imp 3321 10611
imp 10612 89
spec 10552 0 1084
spec 220 112 1084
mp 3321 1084 10615
* 283 193
+ 10617 0
= 10618 168
spec 10608 193 1084
+ 5419 0
= 10621 1
+ 288 283
= 5263 1
+ 64 1
+ 64 168
= 10625 10626
= 1 561
= 1 168
refl 6
law 10630
subst 10629 6 283 1084 10631
refl 283
law 10633
subst 10628 283 6 10632 10634
+ 58 6
refl 10636
law 10637
subst 10627 6 283 10635 10638
subst 10624 10584 168 10597 10639
mulS 283 1
law 10641
add0 10617
law 10643
subst 10622 10617 10623 10642 10644
subst 10622 10623 168 10640 10645
mp 10619 10620 10646
intro 10647
mp 10610 10616 10648
intro 10649
mp 10613 10614 10650
intro 10651
mp 10554 1084 10652
intro 10653
mp 10556 10605 10654
intro 10655
dne 10656
mp 10554 1084 10657
intro 10658
gen 10659
mp 292 10543 10660
intro 10661
dne 10662
intro 10663
mp 295 1084 5152
intro 10665
dne 10666
mp 287 10664 10667
mp 10537 1084 10668
intro 10669
gen 10670
mp 298 1084 10671
intro 10672
dne 10673
intro 10674
gen 10675
mp 10481 10526 10676
gen 10677
mp 301 10469 10678
intro 10679
= 8 283
imp 10681 89
all 10682
imp 10683 89
imp 10684 268
imp 229 10685
all 10686
imp 10687 272
imp 10688 89
imp 10689 89
imp 229 10690
imp 10691 89
imp 10692 89
all 10693
imp 10694 89
imp 280 10695
all 10696
= 8 0
imp 10698 89
all 10699
imp 10700 89
imp 10701 268
imp 229 10702
all 10703
imp 10704 200
imp 10705 89
imp 10706 89
imp 229 10707
imp 10708 89
imp 10709 89
all 10710
imp 10711 89
ind 280
= 59 168
imp 10714 89
all 10715
imp 10716 89
imp 10701 10717
imp 229 10718
all 10719
imp 102 89
imp 10720 10721
imp 10722 89
imp 10723 89
imp 220 10724
imp 10725 89
spec 10710 193 1084
= 216 0
imp 10728 89
all 10729
imp 10730 89
spec 181 0 1084
spec 3330 1 3331
spec 3329 0 10733
mp 229 10734 1084
mp 10701 10735 1084
mp 10731 10732 10736
intro 10737
dne 10738
intro 10739
intro 10740
gen 10741
mp 10720 1084 10742
mp 102 10743 1320
intro 10744
mp 10723 10507 10745
intro 10746
mp 10726 10727 10747
intro 10748
mp 10712 10713 10749
= 8 561
imp 10751 89
all 10752
imp 10753 89
imp 10754 268
imp 229 10755
all 10756
imp 635 89
imp 10757 10758
imp 10759 89
imp 10760 89
imp 229 10761
imp 10762 89
imp 10763 89
all 10764
imp 10765 89
* 5 168
= 216 10767
imp 10768 89
all 10769
imp 10770 89
* 17 283
= 59 10772
imp 10773 89
all 10774
imp 10775 89
imp 10684 10776
imp 229 10777
all 10778
= 113 10767
imp 10780 89
all 10781
imp 10782 89
imp 10783 89
imp 10779 10784
imp 10785 89
imp 10786 89
imp 10771 10787
imp 10788 89
spec 10764 10045 1084
= 216 168
imp 10791 89
all 10792
imp 10793 89
spec 236 1 1084
spec 235 6 10795
mp 229 10796 1084
spec 220 5 1084
mp 10794 10797 10798
mp 10771 1084 10799
imp 10629 89
= 70 112
imp 10802 89
all 10803
imp 10804 89
= 70 148
imp 10806 89
all 10807
imp 10808 89
imp 10805 10809
spec 249 1 1084
spec 248 5 10811
spec 10810 168 10812
imp 363 416
imp 229 10814
spec 10815 1 1084
mp 229 10816 1084
spec 251 17 8094
spec 209 168 5525
mp 10684 10819 1084
mp 10801 10820 1084
mp 287 10818 10821
mp 264 10817 10822
mp 268 10813 10823
mp 10776 1084 10824
intro 10825
= 64 10767
spec 10774 5 1084
= 3053 10772
subst 1066 1 168 1084 1590
* 1 283
= 288 10831
spec 66 168 1084
spec 10832 5 10833
subst 10829 168 1 10830 10834
mp 10827 10828 10835
intro 10836
mp 10776 1084 10837
intro 10838
mp 10801 10826 10839
intro 10840
dne 10841
intro 10842
intro 10843
gen 10844
mp 10779 1084 10845
= 8 10767
imp 10847 89
all 10848
imp 10849 89
spec 3972 1 3973
spec 5683 10045 10851
mp 121 10852 1084
spec 259 1 1084
spec 258 6 10854
mp 10794 10855 10798
mp 10850 10853 10856
mp 10783 10846 10857
intro 10858
mp 10786 10800 10859
intro 10860
mp 10789 10790 10861
intro 10862
intro 10863
mp 121 1084 1084
intro 10865
intro 10866
mp 273 1084 10867
intro 10868
dne 10869
mp 121 10864 10870
intro 10871
mp 271 1084 1084
intro 10873
intro 10874
mp 273 1084 10875
intro 10876
dne 10877
mp 271 10872 10878
intro 10879
mp 274 1084 1084
intro 10881
intro 10882
mp 276 1084 10883
intro 10884
dne 10885
mp 274 10880 10886
intro 10887
mp 276 1084 4165
intro 10889
dne 10890
mp 229 10888 10891
intro 10892
mp 277 10893 1084
mp 10766 1084 10894
intro 10895
gen 10896
mp 279 1084 10897
intro 10898
dne 10899
intro 10900
gen 10901
mp 10697 10750 10902
gen 10903
mp 282 10680 10904
intro 10905
+ 6221 1
= 10907 69
imp 10908 89
all 10909
imp 10910 89
= 25 6221
imp 10912 89
all 10913
imp 10914 89
= 113 7067
imp 10916 89
all 10917
imp 10918 89
+ 7067 1
= 10920 5
imp 10921 89
all 10922
imp 10923 89
imp 10924 121
imp 10919 10925
spec 5684 6218 5685
spec 10926 59 10927
= 5 6218
spec 5532 6218 5533
= 1 6221
refl 6218
law 10932
subst 10931 6218 5 6244 10933
mp 10929 10930 10934
mp 10915 10928 10935
= 10920 148
imp 10937 89
all 10938
imp 10939 89
imp 229 10940
imp 7907 10941
= 147 731
imp 10943 89
all 10944
imp 10945 89
imp 108 10946
imp 1419 10947
all 10948
= 2941 148
imp 10950 89
all 10951
imp 10952 89
imp 108 10953
imp 3374 10954
all 10955
all 10956
spec 157 5 1084
spec 10957 5 10958
spec 10949 51 10959
spec 10942 1 10960
mp 1211 10961 1213
mp 229 10962 1084
mp 10911 10936 10963
intro 10964
gen 10965
gen 10966
mp 260 10906 10967
intro 10968
+ 8831 1
= 10970 1264
imp 10971 89
all 10972
imp 10973 89
= 6945 18
imp 10975 89
all 10976
imp 10977 89
imp 10978 5681
all 10979
spec 166 5 1084
spec 10980 1 10981
spec 164 51 10982
= 169 1264
imp 10984 89
all 10985
imp 10986 89
= 10970 168
imp 10988 89
all 10989
imp 10990 89
+ 7229 1
= 10992 283
imp 10993 89
all 10994
imp 10995 89
= 10992 5
imp 10997 89
all 10998
imp 10999 89
imp 3546 11000
imp 10996 11001
+ 6398 1
= 11003 17
imp 11004 89
all 11005
imp 11006 89
= 11003 5
imp 11008 89
all 11009
imp 11010 89
imp 108 11011
imp 11007 11012
all 11013
spec 125 1264 1084
spec 11014 6 11015
spec 11002 1261 11016
= 1264 6
imp 8833 11000
spec 110 1264 1084
spec 11019 6 11020
subst 10629 6 6385 8848 10631
subst 8833 6385 6 11022 8830
mp 11018 11021 11023
mp 10991 11017 11024
= 7 1264
imp 11026 89
all 11027
imp 11028 89
imp 186 3546
imp 3392 11030
spec 4250 193 4251
spec 11031 1261 11032
mp 173 11033 1084
= 193 1261
imp 1260 186
spec 110 193 1084
spec 11036 1261 11037
subst 1265 1261 216 1263 1278
subst 1260 216 1261 11039 1280
mp 11035 11038 11040
mp 11029 11034 11041
mp 10987 11025 11042
mp 10974 10983 11043
intro 11044
gen 11045
gen 11046
mp 253 10969 11047
intro 11048
= 2914 348
imp 11050 89
all 11051
imp 11052 89
* 112 64
= 11054 69
spec 11051 64 1084
* 127 6877
= 11057 1
* 238 5
* 731 17
= 11060 3053
refl 11059
law 11062
subst 11061 238 17 1084 11063
= 1 11060
spec 7585 1 7586
spec 7112 5 11066
subst 11065 11059 11054 11067 11063
subst 11058 11059 69 11064 11068
mp 11055 11056 11069
intro 11070
mp 11053 1084 11071
intro 11072
gen 11073
mp 241 1084 11074
intro 11075
dne 11076
intro 11077
gen 11078
gen 11079
gen 11080
mp 250 11049 11081
intro 11082
+ 8390 1
= 11084 69
imp 11085 89
all 11086
imp 11087 89
= 216 8390
imp 11089 89
all 11090
imp 11091 89
= 11084 5
imp 11093 89
all 11094
imp 11095 89
imp 11096 229
imp 11092 11097
spec 3330 8390 3331
spec 11098 59 11099
= 51 8390
= 51 1
imp 11102 229
spec 110 51 1084
spec 11103 8390 11104
= 1 8390
refl 8390
law 11107
subst 11106 8390 51 8405 11108
mp 11101 11105 11109
mp 11092 11100 11110
= 11084 148
imp 11112 89
all 11113
imp 11114 89
imp 229 11115
imp 493 11116
= 5742 731
imp 11118 89
all 11119
imp 11120 89
imp 108 11121
imp 359 11122
all 11123
spec 5757 5 5758
spec 11124 51 11125
spec 11117 1 11126
mp 225 11127 1084
mp 229 11128 1084
mp 11088 11111 11129
intro 11130
intro 11131
gen 11132
gen 11133
mp 237 11083 11134
intro 11135
spec 3334 1 3335
mp 97 11137 7863
gen 11138
mp 221 11136 11139
intro 11140
spec 4250 1 4251
spec 7857 5 11142
spec 4596 1 4597
mp 108 11144 1084
mp 187 11145 1084
mp 186 11143 11146
mp 204 11147 1084
mp 4236 4237 11148
intro 11149
dne 11150
intro 11151
intro 11152
gen 11153
gen 11154
mp 215 11141 11155
intro 11156
mp 192 10360 1084
= 562 112
imp 11159 89
all 11160
imp 11161 89
spec 11160 1 1084
+ 561 5
= 11164 1
= 1 133
refl 135
law 11167
subst 11166 135 17 1084 11168
subst 769 17 135 11169 6043
= 11164 128
+ 51 3979
+ 112 193
+ 127 6
= 1 11174
= 11174 1
+ 112 216
+ 127 6385
= 11178 1
+ 51 113
+ 51 3776
= 11181 216
spec 6623 1 6624
refl 11180
law 11184
subst 11182 113 3979 11183 11185
+ 127 216
+ 51 128
= 11187 11188
spec 6635 51 6636
spec 11189 1 11190
subst 11179 11180 11172 11186 11191
= 11174 128
refl 11173
law 11194
subst 11193 193 216 1280 11195
subst 11176 11177 11172 11192 11196
subst 11175 11173 11172 11197 11195
+ 7022 1
+ 6367 5
= 11200 1
+ 6367 1
= 11202 11188
spec 8265 112 8266
spec 11203 1 11204
subst 11201 11180 11172 11186 11205
= 11164 13
refl 665
law 11208
subst 11207 283 7022 7247 11209
subst 11165 11199 11172 11206 11210
subst 11165 11172 11173 11198 11211
subst 11171 193 5 9605 11212
subst 11165 135 17 11170 11213
mp 7852 11163 11214
intro 11215
mp 11162 1084 11216
intro 11217
gen 11218
mp 196 11158 11219
intro 11220
dne 11221
mp 7855 1084 11222
intro 11223
= 112 113
= 1 7233
refl 8834
law 11227
subst 11226 8834 17 9225 11228
subst 11225 0 1 10365 11229
subst 3104 25 5 1084 11230
mp 37 1084 11231
intro 11232
dne 11233
mp 7855 1084 11234
intro 11235
mp 192 11224 11236
intro 11237
dne 11238
mp 7855 1084 11239
intro 11240
gen 11241
mp 107 1084 11242
intro 11243
dne 11244
intro 11245
intro 11246
gen 11247
gen 11248
mp 211 11157 11249
intro 11250
imp 186 89
= 8 168
imp 11253 89
all 11254
imp 11255 89
imp 11252 11256
all 11257
imp 206 11258
all 11259
imp 97 89
imp 11261 10701
all 11262
ind 206
mp 97 1084 7863
intro 11265
dne 11266
intro 11267
gen 11268
mp 11263 11264 11269
= 25 283
imp 11271 89
all 11272
imp 11273 89
spec 175 1 1084
spec 174 17 11275
imp 10758 363
spec 11277 1 1084
imp 635 3353
spec 175 17 1084
spec 11279 1 11280
mp 121 11281 1084
subst 3325 193 5 9605 11282
mp 7855 1084 11283
intro 11284
mp 272 11278 11285
mp 264 11276 11286
subst 10754 193 5 9605 11287
mp 11274 1084 11288
intro 11289
gen 11290
mp 196 11158 11291
intro 11292
dne 11293
mp 11256 1084 11294
intro 11295
spec 97 6 1084
subst 10684 0 1 10365 11297
mp 11256 1084 11298
intro 11299
mp 192 11296 11300
intro 11301
dne 11302
intro 11303
gen 11304
intro 11305
gen 11306
mp 11260 11270 11307
mp 207 11251 11308
intro 11309
= 193 0
imp 11311 89
= 6 193
imp 11313 89
all 11314
imp 11315 89
imp 11312 11316
imp 198 11317
all 11318
= 0 0
imp 11320 89
= 0 193
imp 11322 89
all 11323
imp 11324 89
imp 11321 11325
ind 198
mp 11320 1084 3024
intro 11328
dne 11329
intro 11330
mp 11326 11327 11331
= 193 193
spec 11314 1 1084
mp 11333 11334 1282
intro 11335
intro 11336
intro 11337
gen 11338
mp 11319 11332 11339
mp 199 11310 11340
intro 11341
mp 186 11143 1084
spec 110 1 1084
spec 109 5 11344
subst 2478 5 1 1084 4628
mp 1066 11345 11346
mp 204 11343 11347
mp 4236 4237 11348
intro 11349
intro 11350
gen 11351
gen 11352
mp 190 11342 11353
intro 11354
nz 1
law 11356
+ 5 193
= 11358 1268
+ 1 6
= 11360 1097
= 6 0
imp 11361 11362
+ 1 168
= 11364 13
= 168 5
imp 11365 11366
all 11367
spec 46 193 1084
spec 11368 0 11369
spec 11363 5 11370
+ 17 6
= 11372 1
= 1 8834
refl 1268
law 11375
subst 11374 1268 5 8838 11376
subst 8813 5 1268 11377 1084
+ 17 6385
= 11379 1
+ 17 216
= 11381 8823
spec 6476 51 6477
spec 11382 1 11383
subst 11380 7712 8810 8821 11384
= 11372 25
refl 11358
law 11387
subst 11386 193 216 1280 11388
subst 11373 7711 8810 11385 11389
subst 11373 8810 7 8853 11390
subst 11373 7 1268 11378 11391
mp 11359 11371 11392
mp 11311 11357 11393
mp 89 1084 11394
intro 11395
gen 11396
mp 179 1084 11397
intro 11398
dne 11399
intro 11400
gen 11401
mp 182 11355 11402
intro 11403
spec 3390 1 1084
+ 283 5
= 11406 193
= 1 135
refl 25
law 11409
subst 11408 25 5 1084 11410
subst 2478 5 25 11411 4628
= 11406 1
+ 51 42
s 25
s 135
= 1 11416
= 11416 1
+ 42 51
+ 5 112
+ 11420 51
= 11421 1
+ 1 8814
spec 7713 17 7715
+ 1 8831
+ 5 7229
= 11426 8
refl 11425
law 11428
subst 11427 8831 8814 9220 11429
+ 11420 1
= 11431 6474
spec 22 17 6167
spec 11432 51 11433
subst 11422 11425 11423 11430 11434
subst 11422 11423 11414 11424 11435
s 42
= 1 11421
+ 42 0
s 11439
+ 11420 0
s 11441
= 11442 193
add0 42
law 11444
refl 11440
law 11446
subst 11443 11439 42 11445 11447
addS 42 0
law 11449
subst 11422 11440 11437 11448 11450
refl 11419
law 11452
subst 11438 11419 11437 11451 11453
= 11416 193
spec 3980 1 3981
refl 11415
law 11457
subst 11455 25 42 11456 11458
subst 11418 11437 11419 11454 11459
subst 11418 11419 11414 11436 11460
subst 11417 11415 11414 11461 11458
+ 7022 5
= 11463 1
+ 51 135
= 11465 216
refl 8823
law 11467
subst 11466 25 42 11456 11468
= 11199 11180
spec 8265 17 8266
spec 11470 1 11471
subst 11464 8823 11414 11469 11472
= 11406 13
refl 169
law 11475
subst 11474 168 8814 9235 11476
subst 11413 8822 11414 11473 11477
subst 11413 11414 11415 11462 11478
subst 11407 25 5 11412 11479
mp 170 11405 11480
intro 11481
mp 3392 1084 11482
intro 11483
gen 11484
mp 107 1084 11485
intro 11486
dne 11487
intro 11488
gen 11489
gen 11490
mp 176 11404 11491
intro 11492
spec 130 1 1084
+ 113 5
= 11495 18
= 6945 113
= 3776 112
imp 11497 11498
= 3604 8
= 3603 5
imp 11500 11501
all 11502
spec 40 113 1084
spec 11503 17 11504
spec 11499 5 11505
+ 3776 17
= 11507 1
+ 1 11420
+ 133 5
= 1 11510
= 11510 1
+ 17 127
+ 11513 5
= 11514 1
+ 5 3979
spec 32 112 6492
+ 17 3776
= 11518 25
refl 6474
law 11520
subst 11519 113 3979 11183 11521
+ 11513 1
+ 17 128
= 11523 11524
spec 6124 112 6125
spec 11525 1 11526
subst 11515 6474 11516 11522 11527
subst 11515 11516 11509 11517 11528
= 11510 13
spec 6623 5 6624
refl 159
law 11532
subst 11530 135 11420 11531 11533
subst 11512 11431 11509 11529 11534
subst 11511 159 11509 11535 11533
+ 3979 5
+ 5 127
+ 11538 17
= 11539 1
+ 1 135
+ 5 133
= 11542 8
refl 11541
law 11544
subst 11543 135 11420 11531 11545
+ 11538 1
= 11547 6644
spec 22 112 6167
spec 11548 5 11549
subst 11540 11541 11509 11546 11550
= 11507 42
refl 11495
law 11553
subst 11552 113 3979 11183 11554
subst 11508 11537 11509 11551 11555
subst 11508 11509 159 11536 11556
subst 11508 159 18 1084 11557
mp 11496 11506 11558
mp 114 11494 11559
intro 11560
mp 132 1084 11561
intro 11562
gen 11563
mp 162 1084 11564
intro 11565
dne 11566
intro 11567
gen 11568
gen 11569
gen 11570
mp 167 11493 11571
intro 11572
* 364 112
+ 11574 1
= 11575 146
imp 11576 89
all 11577
imp 11578 89
* 512 127
+ 11580 1
= 11581 11574
imp 11582 89
all 11583
imp 11584 89
+ 6853 2914
+ 11574 11586
= 11587 146
spec 11583 11586 1084
+ 6878 64
+ 11580 11590
= 11591 3547
= 1 6006
refl 475
law 11594
subst 11593 475 127 1084 11595
subst 2953 127 475 11596 3514
* 6006 5
+ 6878 11598
+ 11580 11599
* 6006 1
= 11600 11601
= 1 3776
refl 113
law 11604
subst 11603 113 17 1084 11605
subst 769 17 113 11606 6043
= 11600 1
+ 6853 6993
+ 3576 11609
+ 64 11610
* 475 113
* 6006 3776
= 1 11613
= 11613 1
+ 5 364
* 11616 3979
+ 17 512
* 11618 11538
= 11619 1
+ 64 6853
+ 3576 6993
+ 11621 11622
+ 6877 6878
* 127 512
+ 6067 11625
+ 11624 11626
= 11627 1
+ 6853 11622
+ 64 11629
+ 6878 11626
+ 6877 11631
= 11632 6896
+ 6878 6094
+ 6067 8250
= 11634 11635
spec 9279 3576 9280
spec 11636 6993 11637
refl 11630
law 11639
subst 11633 11629 11610 11638 11640
+ 11624 1
+ 6877 8250
= 11642 11643
spec 7013 6853 7014
spec 11644 11622 11645
subst 11628 11630 11611 11641 11646
* 5 3979
* 364 3979
+ 11648 11649
* 17 11538
* 512 11538
+ 11651 11652
= 11653 1
+ 11621 11649
+ 11624 11652
= 11656 11642
= 11652 1
+ 2955 11574
+ 3147 11580
= 11660 1
+ 3576 11574
+ 6067 11580
= 11663 6094
spec 6709 112 6710
refl 11662
law 11666
subst 11664 11574 6993 11665 11667
+ 1 11580
= 11660 11669
refl 11659
law 11671
subst 11670 2955 3576 6711 11672
subst 11661 11662 11622 11668 11673
* 512 8
+ 3147 6708
= 11675 11676
* 519 8
+ 3174 9423
= 11678 11679
all 11680
spec 74 364 1084
spec 11681 1 11682
spec 11677 112 11683
subst 11658 11659 11622 11674 11684
refl 11655
law 11686
subst 11657 11649 11622 11685 11687
+ 1 11652
= 11653 11689
= 11651 1
+ 59 6853
+ 69 6878
= 11693 9099
refl 11692
law 11695
subst 11694 59 64 8310 11696
spec 6235 1 6236
spec 72 112 11698
subst 11691 11692 11621 11697 11699
refl 11650
law 11701
subst 11690 11648 11621 11700 11702
subst 11654 11655 11623 11688 11703
* 11618 1
+ 70 6708
= 11705 11706
* 135 1
+ 238 59
= 11708 11709
all 11710
spec 80 5 1084
spec 11711 364 11712
spec 11707 3979 11713
subst 11620 11650 11623 11704 11714
subst 11620 11623 11611 11647 11715
* 11616 113
* 11618 3776
= 11718 11705
refl 11717
law 11720
subst 11719 113 3979 11183 11721
* 1 3776
= 11613 11723
spec 6329 5 6330
refl 11612
law 11726
subst 11724 475 11616 11725 11727
subst 11615 11717 11617 11722 11728
subst 11615 11617 11611 11716 11729
subst 11614 11612 11611 11730 11727
+ 3576 6853
+ 64 11732
+ 6993 11733
+ 6067 6878
+ 6877 11735
+ 11625 11736
= 11737 1
+ 6993 11732
+ 64 11739
+ 11625 11735
+ 6877 11741
= 11742 6896
= 11741 1
+ 6993 6853
+ 3576 11745
+ 11625 6878
+ 6067 11747
= 11748 6094
+ 11625 1
+ 1 11625
= 11750 11751
spec 15 6993 1084
spec 11752 6853 11753
refl 11746
law 11755
subst 11749 11745 11609 11754 11756
+ 11625 6094
+ 6067 11750
= 11758 11759
* 364 519
+ 11761 8
+ 11761 1
+ 5 11763
= 11762 11764
all 11765
spec 34 6993 1084
spec 11766 3576 11767
spec 11760 6853 11768
subst 11744 11746 11610 11757 11769
refl 11740
law 11771
subst 11743 11739 11610 11770 11772
+ 11625 6896
+ 6877 11750
= 11774 11775
spec 11766 64 11767
spec 11776 11732 11777
subst 11738 11740 11611 11773 11778
* 475 1
+ 6853 11780
+ 6993 11781
+ 11625 11599
= 11783 11750
= 11599 1
+ 64 3576
+ 6853 11786
+ 6877 6067
+ 6878 11788
= 11789 1
+ 6853 3576
+ 64 11791
+ 6878 6067
+ 6877 11793
= 11794 6896
spec 9100 3576 9101
refl 11792
law 11797
subst 11795 11791 11732 11796 11798
+ 6878 6896
= 11800 11643
spec 9279 64 9280
spec 11801 3576 11802
subst 11790 11792 11733 11799 11803
= 11599 8250
= 11598 1
* 11616 1
* 11618 5
= 11808 1
+ 59 2955
+ 69 3147
= 11811 1
+ 64 2955
+ 6877 3147
= 11814 6896
refl 11813
law 11816
subst 11815 2955 3576 6711 11817
= 11811 6715
refl 11810
law 11820
subst 11819 59 64 8310 11821
subst 11812 11813 11786 11818 11822
spec 11707 1 11713
subst 11809 11810 11786 11823 11824
= 11598 64
refl 11780
law 11827
subst 11826 475 11616 11725 11828
subst 11806 11807 11786 11825 11829
refl 11781
law 11831
subst 11805 11780 11786 11830 11832
subst 11785 11787 11733 11804 11833
refl 11782
law 11835
subst 11784 11781 11733 11834 11836
+ 1 11599
= 11600 11838
+ 11574 11781
refl 11840
law 11841
subst 11839 11574 6993 11665 11842
subst 11608 11782 11734 11837 11843
subst 11608 11734 11611 11779 11844
subst 11608 11611 11612 11731 11845
subst 11602 113 17 11607 11846
subst 11592 475 127 11597 11847
mp 11588 11589 11848
intro 11849
mp 11585 1084 11850
intro 11851
gen 11852
mp 116 1084 11853
intro 11854
dne 11855
mp 11579 1084 11856
intro 11857
gen 11858
mp 131 1084 11859
intro 11860
dne 11861
intro 11862
intro 11863
gen 11864
gen 11865
gen 11866
gen 11867
mp 158 11573 11868
intro 11869
+ 364 112
+ 11871 1
= 11872 133
imp 11873 89
all 11874
imp 11875 89
+ 512 127
+ 11877 1
= 11878 11871
imp 11879 89
all 11880
imp 11881 89
+ 11871 8
= 11883 133
spec 11880 8 1084
+ 11877 18
= 11886 3979
+ 6006 1
= 11886 11888
= 11886 1
+ 112 364
+ 5 11891
+ 1 11892
+ 475 113
+ 6006 3776
= 1 11895
= 11895 1
+ 11616 3979
+ 11618 11538
= 11899 1
+ 1 11891
+ 5 11901
spec 32 11891 6492
+ 364 3979
+ 5 11904
+ 512 11538
+ 17 11906
= 11907 25
= 11906 1
+ 1 11871
+ 5 11877
= 11911 8
spec 6329 112 6330
refl 11910
law 11914
subst 11912 11871 11891 11913 11915
+ 512 8
+ 5 3375
= 11917 11918
+ 519 8
+ 5 2624
= 11920 11921
all 11922
spec 34 364 1084
spec 11923 1 11924
spec 11919 112 11925
subst 11909 11910 11901 11916 11926
refl 11905
law 11928
subst 11908 11904 11901 11927 11929
+ 11618 1
+ 17 3375
= 11931 11932
spec 6124 364 6125
spec 11933 3979 11934
subst 11900 11905 11902 11930 11935
subst 11900 11902 11893 11903 11936
+ 11616 113
+ 11618 3776
= 11939 11931
refl 11938
law 11941
subst 11940 113 3979 11183 11942
+ 1 3776
= 11895 11944
refl 11894
law 11946
subst 11945 475 11616 11725 11947
subst 11897 11938 11898 11943 11948
subst 11897 11898 11893 11937 11949
subst 11896 11894 11893 11950 11947
+ 11891 13
+ 127 512
+ 11953 6176
= 11954 1
+ 1 11616
+ 112 11956
+ 5 11618
+ 127 11958
= 11959 1
+ 112 11616
+ 1 11961
+ 127 11618
+ 5 11963
= 11964 8
+ 127 25
= 11966 11524
spec 6635 5 6636
spec 11967 364 11968
refl 11962
law 11970
subst 11965 11961 11892 11969 11971
spec 6645 11616 6646
subst 11960 11962 11893 11972 11973
+ 364 13
+ 112 11975
+ 512 6176
+ 127 11977
= 11978 128
= 11977 1
+ 1 475
+ 5 6006
= 11982 8
refl 11981
law 11984
subst 11983 475 11616 11725 11985
spec 11919 5 11925
subst 11980 11981 11956 11986 11987
refl 11976
law 11989
subst 11979 11975 11956 11988 11990
+ 11953 1
+ 127 3375
= 11992 11993
+ 475 1
= 11995 6632
all 11996
spec 23 112 1084
spec 11997 364 11998
spec 11994 13 11999
subst 11955 11976 11957 11991 12000
subst 11955 11957 11893 11974 12001
+ 11891 8
+ 11953 18
= 12004 11992
refl 12003
law 12006
subst 12005 8 13 6434 12007
+ 1 18
= 11886 12009
refl 11883
law 12011
subst 12010 11871 11891 11913 12012
subst 11890 12003 11952 12008 12013
subst 11890 11952 11893 12002 12014
subst 11890 11893 11894 11951 12015
subst 11889 113 17 11607 12016
subst 11887 475 127 11597 12017
mp 11884 11885 12018
intro 12019
mp 11882 1084 12020
intro 12021
gen 12022
mp 116 1084 12023
intro 12024
dne 12025
mp 11876 1084 12026
intro 12027
gen 12028
mp 131 1084 12029
intro 12030
dne 12031
intro 12032
intro 12033
gen 12034
gen 12035
gen 12036
gen 12037
mp 145 11870 12038
intro 12039
= 6643 17
spec 3372 8 1084
+ 364 18
= 12043 1
= 12043 13
= 1 3603
subst 12046 3776 112 1084 3783
subst 2533 112 3776 12047 2673
+ 1 11538
+ 3603 5
= 1 12050
= 12050 1
+ 3976 5
= 12053 1
+ 5 3500
spec 32 127 6492
+ 17 475
= 12057 25
spec 6399 1 6400
refl 6644
law 12060
subst 12058 128 3500 12059 12061
+ 3976 1
+ 17 3370
= 12063 12064
spec 6124 127 6125
spec 12065 1 12066
subst 12054 6644 12055 12062 12067
subst 12054 12055 12049 12056 12068
= 12050 13
spec 6399 5 6400
refl 6945
law 12072
subst 12070 3776 11538 12071 12073
subst 12052 11547 12049 12069 12074
subst 12051 6945 12049 12075 12073
+ 127 13
+ 364 6176
= 12078 1
+ 5 3603
= 12080 8
refl 11944
law 12082
subst 12081 3776 11538 12071 12083
all 11919
spec 34 127 1084
spec 12085 1 12086
spec 6634 5 12087
subst 12079 11944 12049 12084 12088
= 12043 3370
refl 6643
law 12091
subst 12090 8 13 6434 12092
subst 12044 12077 12049 12089 12093
subst 12044 12049 6945 12076 12094
subst 12045 3776 112 12048 12095
subst 12044 113 17 11607 12096
mp 12041 12042 12097
intro 12098
mp 3374 1084 12099
intro 12100
gen 12101
mp 116 1084 12102
intro 12103
dne 12104
mp 5681 1084 12105
intro 12106
gen 12107
mp 116 1084 12108
intro 12109
dne 12110
intro 12111
intro 12112
gen 12113
gen 12114
gen 12115
mp 126 12040 12116
intro 12117
= 1268 1
spec 106 0 1084
= 8834 1
subst 12121 5 1 1084 8838
mp 12119 12120 12122
intro 12123
intro 12124
gen 12125
gen 12126
mp 111 12118 12127
intro 12128
= 1261 193
spec 100 51 1084
subst 1266 216 193 1283 1263
mp 12130 12131 12132
intro 12133
gen 12134
mp 103 12129 12135
intro 12136
spec 95 1 1084
mp 3 12138 3048
intro 12139
gen 12140
mp 98 12137 12141
intro 12142
= 1097 1
spec 90 0 1084
mp 12144 12145 1099
intro 12146
gen 12147
mp 93 12143 12148
intro 12149
* 69 193
* 5 193
* 17 12152
= 12151 12153
imp 84 12154
all 12155
* 59 0
* 1 0
* 5 12158
= 12157 12159
ind 84
* 69 0
= 12162 1
* 5 0
* 17 0
= 12165 70
= 1 12164
mul0 1
law 12168
refl 12158
law 12170
subst 12167 12158 0 12169 12171
refl 12164
law 12173
subst 12166 0 12158 12172 12174
= 1 12165
mul0 5
law 12177
subst 12176 12164 0 12178 12174
subst 3015 12164 12159 12175 12179
mul0 59
law 12181
subst 12163 0 12159 12180 12182
mp 12160 12161 12183
* 348 6
= 12185 1
+ 82 69
* 348 5
+ 12188 348
= 12189 1
+ 83 69
+ 9528 348
= 12192 1
+ 59 5
* 17 12194
+ 69 17
* 112 12196
= 12197 238
* 17 6
= 1 12199
mulS 5 1
law 12201
refl 12152
law 12203
subst 12200 12152 12194 12202 12204
refl 12195
law 12206
subst 12198 12194 12152 12205 12207
= 1 12197
* 112 783
+ 9528 238
= 12210 12211
spec 7080 59 7081
spec 12212 5 12213
subst 12209 12195 12191 12214 12207
subst 12193 12195 12153 12208 12215
= 12189 8615
refl 12187
law 12218
subst 12217 82 83 1084 12219
subst 12190 12191 12153 12216 12220
mulS 69 1
law 12222
subst 12186 12187 12153 12221 12223
intro 12224
gen 12225
mp 12156 12184 12226
gen 12227
gen 12228
mp 87 12150 12229
intro 12230
+ 112 17
* 12232 5
= 12233 1
* 1 18
* 5 12232
= 12236 1
+ 3053 64
+ 6853 6877
= 12239 1
+ 70 64
+ 148 6877
+ 148 1
= 12242 12243
spec 66 1 1084
spec 65 5 12245
refl 12241
law 12247
subst 12244 64 59 12246 12248
+ 1 6877
= 12239 12250
spec 65 17 12245
refl 12238
law 12253
subst 12251 3053 70 12252 12254
subst 12240 12241 77 12249 12255
* 5 113
+ 6853 59
= 12257 12258
spec 73 17 6272
spec 12259 5 12260
subst 12237 12238 77 12256 12261
* 12232 1
* 1 12232
= 12263 12264
spec 66 18 1084
spec 12265 1 12266
subst 12234 12235 77 12262 12267
gen 12268
gen 12269
gen 12270
mp 81 12231 12271
intro 12272
* 17 11358
* 17 193
+ 69 12275
= 12274 12276
imp 72 12277
all 12278
* 5 1097
+ 59 12164
= 12280 12281
ind 72
* 17 1268
= 12284 1
= 69 1
+ 59 0
+ 69 0
= 12288 783
refl 12287
law 12290
subst 12289 0 12164 12179 12291
= 1 12288
add0 59
law 12294
subst 12293 12287 59 12295 12291
subst 12286 12287 12281 12292 12296
= 12284 70
refl 12280
law 12299
subst 12298 1097 1 1099 12300
subst 12285 59 12281 12297 12301
mp 12282 12283 12302
* 112 11372
= 12304 1
* 17 9
s 18
* 112 12307
= 12308 1
+ 68 17
* 112 18
+ 12311 112
= 12312 1
+ 71 17
+ 348 148
+ 12315 112
= 12316 1
+ 70 17
+ 69 12318
+ 148 112
+ 348 12320
= 12321 757
* 112 6
= 1 12323
mulS 17 1
law 12325
refl 12275
law 12327
subst 12324 12275 12318 12326 12328
refl 12319
law 12330
subst 12322 12318 12275 12329 12331
+ 12315 1
+ 348 12243
= 12333 12334
+ 3108 1
+ 721 8
= 12336 12337
all 12338
spec 23 69 1084
spec 12339 70 12340
spec 12335 17 12341
subst 12317 12319 12276 12332 12342
= 12312 3979
refl 12310
law 12345
subst 12344 68 71 1084 12346
subst 12313 12314 12276 12343 12347
mulS 17 8
law 12349
subst 12309 12310 12276 12348 12350
= 12304 238
addS 5 1
law 12353
refl 12274
law 12355
subst 12352 11358 9 12354 12356
subst 12305 12306 12276 12351 12357
intro 12358
gen 12359
mp 12279 12303 12360
gen 12361
gen 12362
mp 75 12273 12363
intro 12364
= 12152 10385
imp 65 12366
all 12367
= 12158 48
ind 65
= 12164 1
= 1 3051
spec 49 1 1084
refl 48
law 12374
subst 12372 48 0 12373 12375
subst 12371 0 48 12376 12169
mp 12369 12370 12377
= 12199 1
= 12196 1
+ 64 5
* 6 17
= 1 12382
spec 62 1 1084
spec 61 5 12384
refl 10385
law 12386
subst 12383 10385 12381 12385 12387
= 12196 42
refl 12194
law 12390
subst 12389 59 64 1084 12391
subst 12380 12381 10385 12388 12392
subst 12379 12194 10385 12393 12202
intro 12394
gen 12395
mp 12368 12378 12396
gen 12397
mp 67 12365 12398
intro 12399
* 6 193
+ 12152 193
= 12401 12402
imp 61 12403
all 12404
+ 12158 0
= 10508 12406
ind 61
= 10512 1
+ 12164 0
= 1 12410
add0 12158
law 12412
refl 12406
law 12414
subst 12411 12406 12158 12413 12415
subst 3015 12158 12406 12416 12172
subst 12409 0 12406 12417 10516
mp 12407 12408 12418
* 168 6
= 12420 1
+ 3405 168
= 12422 1
+ 60 6
+ 69 5
+ 12425 168
= 12426 1
+ 60 5
s 12428
+ 12425 17
s 12430
= 12431 1
+ 12194 1
s 12433
+ 12196 5
s 12435
= 12436 1
+ 12194 193
+ 12196 6
= 12439 11360
refl 12438
law 12441
subst 12440 12194 12152 12205 12442
= 1 12439
addS 12194 1
law 12445
subst 12444 12438 12434 12446 12442
subst 12437 12438 12402 12443 12447
= 12431 193
+ 12425 1
+ 783 5
= 12450 12451
+ 445 1
+ 757 5
= 12453 12454
all 12455
spec 29 59 1084
spec 12456 1 12457
spec 12452 5 12458
refl 12429
law 12460
subst 12449 12428 12433 12459 12461
subst 12432 12434 12402 12448 12462
addS 60 5
law 12464
subst 12427 12429 12402 12463 12465
= 12422 11364
subst 12467 58 60 1084 10638
subst 12423 12424 12402 12466 12468
mulS 6 1
law 12470
subst 12421 10636 12402 12469 12471
intro 12472
gen 12473
mp 12405 12419 12474
gen 12475
mp 63 12400 12476
intro 12477
* 51 193
= 12479 193
imp 56 12480
all 12481
* 51 0
= 12483 0
ind 56
mul0 51
law 12486
mp 12484 12485 12487
* 51 6
= 12489 1
+ 55 51
+ 1042 51
= 12492 1
+ 55 0
s 12494
+ 1042 0
s 12496
= 12497 1
s 55
s 1042
= 12500 193
refl 12499
law 12502
subst 12501 55 1 1084 12503
= 12497 193
add0 55
law 12506
refl 12495
law 12508
subst 12505 12494 55 12507 12509
subst 12498 12499 193 12504 12510
addS 55 0
law 12512
subst 12493 12495 193 12511 12513
mulS 51 1
law 12515
subst 12490 12491 193 12514 12516
intro 12517
gen 12518
mp 12482 12488 12519
mp 57 12478 12520
intro 12521
= 6218 1
+ 12158 1
+ 12164 5
= 12525 1
= 12525 13
refl 12524
law 12528
subst 12527 12158 0 12169 12529
subst 12526 2 1 3048 12530
mulS 1 0
law 12532
subst 12523 12524 1 12531 12533
gen 12534
mp 54 12522 12535
intro 12536
* 0 193
= 12538 0
imp 49 12539
all 12540
= 1074 0
ind 49
mp 12542 12543 1102
* 0 6
= 12545 1
+ 48 0
+ 3051 0
= 12548 1
add0 48
law 12550
subst 12549 48 0 1084 12551
mulS 0 1
law 12553
subst 12546 12547 0 12552 12554
intro 12555
gen 12556
mp 12541 12544 12557
mp 50 12537 12558
intro 12559
= 113 25
imp 12561 1826
= 128 8
imp 12563 3128
all 12564
spec 40 17 1084
spec 12565 5 12566
spec 12562 1 12567
= 135 1
= 11420 1
spec 14 5 1262
subst 12570 13 8 12571 1084
subst 12569 42 8 12572 11456
mp 36 12568 12573
intro 12574
gen 12575
gen 12576
gen 12577
mp 47 12560 12578
intro 12579
+ 17 193
= 12581 11358
imp 12582 37
imp 38 12583
all 12584
= 1268 1097
imp 12586 104
ind 38
subst 12121 1097 1 1099 1084
subst 738 1268 1 12589 11377
intro 12590
mp 12587 12588 12591
= 11415 9
inj 25 8
law 12594
+ 112 6
= 12596 1
subst 12597 11358 9 12354 1084
= 1 12596
addS 17 1
law 12600
refl 12581
law 12602
subst 12599 12581 11415 12601 12603
subst 11418 12581 9 12598 12604
mp 12593 12595 12605
mp 36 1084 12606
intro 12607
intro 12608
gen 12609
mp 12585 12592 12610
gen 12611
gen 12612
mp 41 12580 12613
intro 12614
+ 112 18
= 12616 1
+ 12232 5
= 12618 1
+ 6176 1
+ 17 112
+ 12621 1
= 12622 6923
spec 6124 17 6125
spec 12623 1 12624
= 12618 13
spec 3980 5 3981
refl 19
law 12628
subst 12626 18 6176 12627 12629
subst 12619 12620 31 12625 12630
= 1 12618
+ 12232 1
= 12633 6922
spec 6947 5 6948
spec 12634 1 12635
subst 12632 19 20 12636 12629
subst 12617 19 31 12631 12637
gen 12638
gen 12639
gen 12640
mp 35 12615 12641
intro 12642
+ 17 13
+ 135 17
= 1 12645
spec 6947 1 6948
spec 6123 5 12647
refl 26
law 12649
subst 12646 26 12644 12648 12650
= 12616 113
refl 20
law 12653
subst 12652 8 13 6434 12654
subst 12617 12644 26 12651 12655
subst 12619 20 26 12656 12636
gen 12657
gen 12658
gen 12659
mp 30 12643 12660
intro 12661
+ 18 193
+ 17 11358
= 12663 12664
imp 21 12665
all 12666
+ 8 0
+ 5 1097
= 12668 12669
ind 21
+ 18 0
= 12672 1
= 18 25
= 1 1268
refl 1097
law 12676
subst 12675 1097 1 1099 12677
refl 8
law 12679
subst 12674 1 1097 12678 12680
add0 8
law 12682
subst 12673 8 12669 12681 12683
mp 12670 12671 12684
+ 12232 6
= 12686 1
s 19
s 12618
= 12689 1
s 20
s 12616
= 12692 1
+ 17 9
+ 112 12307
= 12695 113
= 1 11372
subst 12697 11358 9 12354 11388
refl 12694
law 12699
subst 12696 9 11358 12698 12700
= 1 12695
addS 17 8
law 12703
subst 12702 12694 12691 12704 12700
subst 12693 12694 12664 12701 12705
= 12689 193
refl 12688
law 12708
subst 12707 19 20 1084 12709
subst 12690 12691 12664 12706 12710
addS 18 1
law 12712
subst 12687 12688 12664 12711 12713
intro 12714
gen 12715
mp 12667 12685 12716
gen 12717
gen 12718
mp 24 12662 12719
intro 12720
= 11358 8805
imp 14 12722
all 12723
= 1097 2
ind 14
+ 0 5
= 1 12727
refl 2
law 12729
subst 12728 2 1 3048 12730
subst 12119 1 2 12731 1099
mp 12725 12726 12732
= 12307 1
s 13
= 1 8808
spec 11 1 1084
spec 10 5 12737
subst 12736 8805 12735 12738 8859
= 12307 193
refl 9
law 12741
subst 12740 8 13 1084 12742
subst 12734 12735 8805 12739 12743
subst 11373 9 8805 12744 12354
intro 12745
gen 12746
mp 12724 12733 12747
gen 12748
mp 16 12721 12749
intro 12750
+ 6 193
s 11358
= 12752 12753
imp 10 12754
all 12755
+ 193 0
= 12757 1267
ind 10
+ 6 0
= 12760 1
subst 11313 1 1097 12678 1282
add0 193
law 12763
subst 12761 193 1267 12762 12764
mp 12758 12759 12765
+ 168 6
= 12767 1
s 7
s 8811
= 12770 1
s 9
s 12307
= 12773 193
refl 12772
law 12775
subst 12774 9 11358 12698 12776
= 12770 193
refl 12769
law 12779
subst 12778 7 9 1084 12780
subst 12771 12772 12753 12777 12781
addS 6 1
law 12783
subst 12768 12769 12753 12782 12784
intro 12785
gen 12786
mp 12756 12766 12787
gen 12788
mp 12 12751 12789
intro 12790
+ 0 193
= 12792 193
imp 3 12793
all 12794
+ 0 0
= 12796 0
ind 3
add0 0
law 12799
mp 12797 12798 12800
+ 0 6
= 12802 1
s 2
s 12727
= 12805 193
refl 12804
law 12807
subst 12806 2 1 1084 12808
addS 0 1
law 12810
subst 12803 12804 193 12809 12811
intro 12812
gen 12813
mp 12795 12801 12814
mp 4 12791 12815"
open PalInverseKernel.ReplayBlock
theorem goalOk : allowed PalInverseKernel.Theory.pa target := by decide +kernel
noncomputable def part0 := take PalInverseKernel.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take PalInverseKernel.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take PalInverseKernel.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take PalInverseKernel.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take PalInverseKernel.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take PalInverseKernel.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take PalInverseKernel.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take PalInverseKernel.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take PalInverseKernel.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done PalInverseKernel.Theory.pa target part8.rest := by decide +kernel
theorem verified : PalInverseKernel.accept PalInverseKernel.Theory.pa target certificate := 
  finish PalInverseKernel.Theory.pa target certificate goalOk
    (link PalInverseKernel.Theory.pa target (start certificate) 23 result0
    (link PalInverseKernel.Theory.pa target part0.rest 14 result1
    (link PalInverseKernel.Theory.pa target part1.rest 5 result2
    (link PalInverseKernel.Theory.pa target part2.rest 2 result3
    (link PalInverseKernel.Theory.pa target part3.rest 2 result4
    (link PalInverseKernel.Theory.pa target part4.rest 1 result5
    (link PalInverseKernel.Theory.pa target part5.rest 5 result6
    (link PalInverseKernel.Theory.pa target part6.rest 6 result7
    (link PalInverseKernel.Theory.pa target part7.rest 5 result8 bodyOk)))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n8 : Nat, ((n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n8) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n11 : Nat, ((n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((n5 = 0) → (n10 = 0)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n5) → False)) → False) → ((∀ n13 : Nat, (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n5) → False)) → False) → ((((n5 * n10) + n13) = n12) → False)) → False) → False)) → False)) → False)) → False) → (((((((n5 = 0) → (n11 = n12)) → ((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = n5) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((∀ n13 : Nat, ((((n5 * n13) + n11) = n12) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ (n11 + (n5 * n9))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n11 + (n5 * n9)))) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → (n6 = n7)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + 0)) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ 0) + ((Nat.succ 0) * n5))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + ((Nat.succ 0) + ((Nat.succ 0) * n5)))) → False)) → False) → False)) → False))))) → (n3 = n2)))))))) → ((∀ n0 : Nat, ((n0 + (0 * 0)) = n0)) → False)) → False) → False)) → False) → False)) → False) :=
  PalInverseKernel.export_negative verified PalInverseKernel.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n8 : Nat, (n2 = ((n8 * (Nat.succ ((Nat.succ n4) * n3))) + n7)))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n8) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n11 : Nat, (n2 = ((n11 * (Nat.succ ((Nat.succ n8) * n3))) + n10)))) → (∃ n11 : Nat, (∃ n12 : Nat, ((((n5 = 0) → (n10 = 0)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n5)) → (∃ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n5)) ∧ (((n5 * n10) + n13) = n12))))) ∧ ((((n5 = 0) → (n11 = n12)) ∧ ((∃ n13 : Nat, (((Nat.succ 0) + n13) = n5)) → ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) ∧ (∃ n13 : Nat, (((n5 * n13) + n11) = n12))))) ∧ (((∃ n13 : Nat, (((Nat.succ (n11 + (n5 * n9))) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n1))) + (n11 + (n5 * n9)))))) ∧ ((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n3))) + n12))))))))))))))) → (n6 = n7)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + 0)))) → (((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ 0) + ((Nat.succ 0) * n5))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n1))) + ((Nat.succ 0) + ((Nat.succ 0) * n5)))))))))) → (n3 = n2)))))))) ∧ (∀ n0 : Nat, ((n0 + (0 * 0)) = n0))))) :=
  PalInverseKernel.export_correct verified PalInverseKernel.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end PalInverseReplay

-- PalInversePA's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace PalInverseReplay
open PalInverseKernel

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

end PalInverseReplay
